module

public import Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.BCSH
public import Heilbronn.Ten.SixBoundary.OppositeCaps.SignGeometry
public import Heilbronn.Ten.SixBoundary.OppositeCaps.ExtremeSigns
public import Heilbronn.Ten.SixBoundary.OppositeCaps.LineOrder
public import Heilbronn.Ten.SixBoundary.OppositeCaps.ScalarModel
public import Heilbronn.Ten.SixBoundary.OppositeCaps.SpreadFactors
public import Heilbronn.Ten.SixBoundary.OppositeCaps.Separation
public import Heilbronn.Ten.SixBoundary.OppositeCaps.CaseTree
public import Heilbronn.Ten.OneCorner.CentralPairThreeCaps.PhysicalTerminal
public import Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.BCSHBoundsRpmmpmpmp

/-! The scalar contradiction of the BC/SH route Rpmmpmpmpm. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.BC_SH.Rpmmpmpmpm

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

open MixedSigns.BC_SH (base)

namespace Stage0

def facts : List SFact := [Bracket.fact (5,2,7) false, Bracket.fact (7,9,0) true, Bracket.fact (6,9,2) true, Bracket.fact (7,8,9) true, Bracket.fact (6,8,1) true, Bracket.fact (6,8,9) true, Bracket.fact (5,7,8) true, Bracket.fact (5,6,8) true, Bracket.fact (4,7,9) false, Bracket.fact (4,6,9) false, Bracket.fact (4,1,6) true, Bracket.fact (3,5,7) true, Bracket.fact (3,5,6) true, Bracket.fact (2,7,8) false, Bracket.fact (2,6,8) false, Bracket.fact (2,4,7) true, Bracket.fact (0,7,8) false, Bracket.fact (0,6,9) true, Bracket.fact (0,3,7) true, Bracket.fact (4,1,7) true, Bracket.fact (0,5,6) false, Bracket.fact (0,5,7) false, Bracket.fact (0,3,6) true, Bracket.fact (0,4,6) false, Bracket.fact (0,4,7) true, Bracket.fact (0,6,8) false, Bracket.fact (2,4,6) true, Bracket.fact (2,5,6) false] ++ base

theorem signs_hold (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 1 6)
    (hbox : BoundsRpmmpmpmp.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds false (Bracket.eval W (0,5,7)))
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAEQ : OrientHolds true (Bracket.eval W (0,4,7)))
    (hAPR : OrientHolds false (Bracket.eval W (0,6,8)))
    (hBEP : OrientHolds true (Bracket.eval W (2,4,6)))
    (hBFP : OrientHolds false (Bracket.eval W (2,5,6))) : AllHold (SFact.Holds W) facts := by
  have hP := p.lower_in_radial_octagon
  have hQ := p.upper_in_radial_octagon
  let tb0 := Bracket.fact (4,1,7) true :: Bracket.fact (0,5,6) false :: Bracket.fact (0,5,7) false :: Bracket.fact (0,3,6) true :: Bracket.fact (0,4,6) false :: Bracket.fact (0,4,7) true :: Bracket.fact (0,6,8) false :: Bracket.fact (2,4,6) true :: Bracket.fact (2,5,6) false :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) true hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) false hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,7) false hAFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,3,6) true hACP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,6) false hAEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,7) true hAEQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,8) false hAPR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,4,6) true hBEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,5,6) false hBFP, base_holds p hc⟩⟩⟩⟩⟩⟩⟩⟩⟩
  have hf0 : SFact.Holds W (Bracket.fact (0,3,7) true) := by
    apply Bracket.fact_intro (0,3,7) true
    have hl := p.domain.abs_clearance (a := 0) (b := 3) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmpmp.Stage1.terminalBox 0 3 7 false
            [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((-2110086457/20000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmpmp.Stage1.terminalBox 0 6 9 false
            [(-1,[6, 13]), (1,[0, 6]), (1,[7, 12]), (-1,[0, 12])] ((-43726591589/550000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmpmp.Stage1.terminalBox 0 7 8 true
            [(1,[8, 11]), (-1,[0, 8]), (-1,[9, 10]), (1,[0, 10])] ((-603685443/250000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmpmp.Stage1.terminalBox 2 4 7 false
            [(-1,[9]), (1,[1, 9]), (1,[3, 8]), (-1,[1, 3])] ((-65667058879/500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb4 := (Bracket.fact (2,4,7) true) :: tb3
  have ht4 : AllHold (SFact.Holds W) tb4 :=
    List.forall_mem_cons.mpr ⟨hf3,ht3⟩
  have hf4 : SFact.Holds W (Bracket.fact (2,6,8) false) := by
    apply Bracket.fact_intro (2,6,8) false
    have hl := p.domain.abs_clearance (a := 2) (b := 6) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmpmp.Stage1.terminalBox 2 6 8 true
            [(1,[6, 11]), (-1,[1, 11]), (-1,[7, 10]), (1,[1, 7])] ((9452393527/250000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb5 := (Bracket.fact (2,6,8) false) :: tb4
  have ht5 : AllHold (SFact.Holds W) tb5 :=
    List.forall_mem_cons.mpr ⟨hf4,ht4⟩
  have hf5 : SFact.Holds W (Bracket.fact (2,7,8) false) := by
    apply Bracket.fact_intro (2,7,8) false
    have hl := p.domain.abs_clearance (a := 2) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmpmp.Stage1.terminalBox 2 7 8 true
            [(1,[8, 11]), (-1,[1, 11]), (-1,[9, 10]), (1,[1, 9])] ((-94403290209/500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb6 := (Bracket.fact (2,7,8) false) :: tb5
  have ht6 : AllHold (SFact.Holds W) tb6 :=
    List.forall_mem_cons.mpr ⟨hf5,ht5⟩
  have hf6 : SFact.Holds W (Bracket.fact (3,5,6) true) := by
    apply Bracket.fact_intro (3,5,6) true
    have hl := p.domain.abs_clearance (a := 3) (b := 5) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmpmp.Stage1.terminalBox 3 5 6 false
            [(-1,[4, 7]), (1,[2, 7]), (1,[6]), (-1,[2])] ((-4002401251/62500000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb7 := (Bracket.fact (3,5,6) true) :: tb6
  have ht7 : AllHold (SFact.Holds W) tb7 :=
    List.forall_mem_cons.mpr ⟨hf6,ht6⟩
  have hf7 : SFact.Holds W (Bracket.fact (3,5,7) true) := by
    apply Bracket.fact_intro (3,5,7) true
    have hl := p.domain.abs_clearance (a := 3) (b := 5) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmpmp.Stage1.terminalBox 3 5 7 false
            [(-1,[4, 9]), (1,[2, 9]), (1,[8]), (-1,[2])] ((-18244262203/250000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb8 := (Bracket.fact (3,5,7) true) :: tb7
  have ht8 : AllHold (SFact.Holds W) tb8 :=
    List.forall_mem_cons.mpr ⟨hf7,ht7⟩
  have hf8 : SFact.Holds W (Bracket.fact (4,1,6) true) := by
    apply Bracket.fact_intro (4,1,6) true
    have hl := p.domain.abs_clearance (a := 4) (b := 1) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmpmp.Stage1.terminalBox 4 1 6 false
            [(1,[7]), (1,[5, 6]), (-1,[5]), (-1,[3, 6])] ((-22503025399/250000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb9 := (Bracket.fact (4,1,6) true) :: tb8
  have ht9 : AllHold (SFact.Holds W) tb9 :=
    List.forall_mem_cons.mpr ⟨hf8,ht8⟩
  have hf9 : SFact.Holds W (Bracket.fact (4,6,9) false) := by
    apply Bracket.fact_intro (4,6,9) false
    have hl := p.domain.abs_clearance (a := 4) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmpmp.Stage1.terminalBox 4 6 9 true
            [(1,[6, 13]), (-1,[3, 6]), (-1,[13]), (-1,[7, 12]), (1,[7]), (1,[3, 12])] ((-1925202388931/11000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb10 := (Bracket.fact (4,6,9) false) :: tb9
  have ht10 : AllHold (SFact.Holds W) tb10 :=
    List.forall_mem_cons.mpr ⟨hf9,ht9⟩
  have hf10 : SFact.Holds W (Bracket.fact (4,7,9) false) := by
    apply Bracket.fact_intro (4,7,9) false
    have hl := p.domain.abs_clearance (a := 4) (b := 7) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmpmp.Stage1.terminalBox 4 7 9 true
            [(1,[8, 13]), (-1,[3, 8]), (-1,[13]), (-1,[9, 12]), (1,[9]), (1,[3, 12])] ((13580275613/500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb11 := (Bracket.fact (4,7,9) false) :: tb10
  have ht11 : AllHold (SFact.Holds W) tb11 :=
    List.forall_mem_cons.mpr ⟨hf10,ht10⟩
  have hf11 : SFact.Holds W (Bracket.fact (5,6,8) true) := by
    apply Bracket.fact_intro (5,6,8) true
    have hl := p.domain.abs_clearance (a := 5) (b := 6) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmpmp.Stage1.terminalBox 5 6 8 false
            [(-1,[6, 11]), (1,[6]), (1,[4, 11]), (1,[7, 10]), (-1,[4, 7]), (-1,[10])] ((-162370706143/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb12 := (Bracket.fact (5,6,8) true) :: tb11
  have ht12 : AllHold (SFact.Holds W) tb12 :=
    List.forall_mem_cons.mpr ⟨hf11,ht11⟩
  have hf12 : SFact.Holds W (Bracket.fact (5,7,8) true) := by
    apply Bracket.fact_intro (5,7,8) true
    have hl := p.domain.abs_clearance (a := 5) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmpmp.Stage1.terminalBox 5 7 8 false
            [(-1,[8, 11]), (1,[8]), (1,[4, 11]), (1,[9, 10]), (-1,[4, 9]), (-1,[10])] ((-25364557217/250000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb13 := (Bracket.fact (5,7,8) true) :: tb12
  have ht13 : AllHold (SFact.Holds W) tb13 :=
    List.forall_mem_cons.mpr ⟨hf12,ht12⟩
  have hf13 : SFact.Holds W (Bracket.fact (6,8,9) true) := by
    apply Bracket.fact_intro (6,8,9) true
    have hl := p.domain.abs_clearance (a := 6) (b := 8) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmpmp.Stage1.terminalBox 6 8 9 false
            [(-1,[10, 13]), (1,[7, 10]), (1,[6, 13]), (1,[11, 12]), (-1,[6, 11]), (-1,[7, 12])] ((-42626638063/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb14 := (Bracket.fact (6,8,9) true) :: tb13
  have ht14 : AllHold (SFact.Holds W) tb14 :=
    List.forall_mem_cons.mpr ⟨hf13,ht13⟩
  let tb18 := (Bracket.fact (7,9,0) true) :: (Bracket.fact (6,9,2) true) :: (Bracket.fact (7,8,9) true) :: (Bracket.fact (6,8,1) true) :: tb14
  have ht18 : AllHold (SFact.Holds W) tb18 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨7, .hull 4, .central false, .hull 3, false, true⟩, ⟨6, .hull 5, .central true, .hull 4, false, true⟩, ⟨1, .hull 5, .central false, .hull 4, false, true⟩, ⟨0, .hull 6, .central true, .hull 5, false, true⟩]) ht14 (by rfl)
  have hf18 : SFact.Holds W (Bracket.fact (5,2,7) false) := by
    have hp : InTriangle (W 6) (W 5) (W 2) (W 4) := ⟨Bracket.read_sound (b := (5,2,6)) (sg := true) ht18 (by decide), Bracket.read_sound (b := (2,4,6)) (sg := true) ht18 (by decide), Bracket.read_sound (b := (4,5,6)) (sg := true) ht18 (by decide)⟩
    have hout : ¬ InTriangle (W 7) (W 5) (W 2) (W 4) := by
      intro hq
      have hc := p.two_triangle_cost (i := 5) (j := 1) (k := 4) (by decide) (by decide) (by decide) hp hq
      have hcap := p.long_triangle_caps.2.1
      rw [← sarea_cycle (V 5) (V 1) (V 4)] at hc
      exact (hcap.trans (by norm_num : (69/100:ℝ) < 347/500)).not_ge hc
    have h := negative_of_triangle_outside hout
      (p.actual_noncollinear 5 2 7 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (2,4,7)) (sg := true) ht18 (by decide)) (Bracket.read_sound (b := (4,5,7)) (sg := true) ht18 (by decide))
    apply Bracket.fact_intro (5,2,7) false
    exact h
  let tb19 := (Bracket.fact (5,2,7) false) :: tb18
  have ht19 : AllHold (SFact.Holds W) tb19 :=
    List.forall_mem_cons.mpr ⟨hf18,ht18⟩
  exact ht19

def seeds : List Endpoint := [⟨189, false, (69/100)⟩, ⟨149, false, (13724004939/27500000000)⟩, ⟨146, false, (31929/50000)⟩, ⟨145, false, (65813852973/125000000000)⟩, ⟨369, false, (159162817657/343750000000)⟩, ⟨139, false, (69/100)⟩, ⟨124, false, (214019/250000)⟩, ⟨245, false, (69/100)⟩, ⟨239, false, (373029/500000)⟩, ⟨236, false, (9649141143/31250000000)⟩, ⟨123, false, (79835293551/125000000000)⟩, ⟨89, false, (875407/1000000)⟩, ⟨69, false, (45489033581/100000000000)⟩, ⟨18, false, (731483/1000000)⟩, ⟨58, false, (875407/1000000)⟩, ⟨56, false, (62693458053/125000000000)⟩, ⟨48, false, (731483/1000000)⟩, ⟨14, false, (731483/1000000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (2299317229673/2750000000000)⟩, ⟨13, false, (159682007417/250000000000)⟩, ⟨35, false, (218299/250000)⟩, ⟨34, false, (12568477721/15625000000)⟩, ⟨23, false, (41817669987/125000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨169, true, (279/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨569, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨156, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨456, true, (15217751899/125000000000)⟩, ⟨145, true, (35981/250000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨139, true, (279/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (124408710107/250000000000)⟩, ⟨349, true, (15221040123/62500000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (59186147027/125000000000)⟩, ⟨345, true, (31701/250000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨125, true, (62510164277/200000000000)⟩, ⟨247, true, (279/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (279/1000)⟩, ⟨89, true, (347/500)⟩, ⟨78, true, (279/1000)⟩, ⟨69, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨59, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨56, true, (279/1000)⟩, ⟨48, true, (279/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨39, true, (347/500)⟩, ⟨38, true, (1292614119/12500000000)⟩, ⟨37, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : MixedPlacement a h b c e f X) (hbox : BoundsRpmmpmpmp.Stage1.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (1,8,9) true (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.2.2.2.2.2.2
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cap_seed hs (4,1,9) false (13724004939/27500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmpmp.Stage1.terminalBox 4 1 9 false
              [(1,[13]), (1,[5, 12]), (-1,[5]), (-1,[3, 12])] ((13724004939/27500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,1,6) true (31929/50000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmpmp.Stage1.terminalBox 4 1 6 true
              [(-1,[7]), (-1,[5, 6]), (1,[5]), (1,[3, 6])] ((31929/50000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,5,1) true (65813852973/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmpmp.Stage1.terminalBox 4 5 1 true
              [(1,[4, 5]), (-1,[3, 4]), (-1,[5]), (1,[])] ((65813852973/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,6,9) false (159162817657/343750000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmpmp.Stage1.terminalBox 3 6 9 false
              [(-1,[6, 13]), (1,[2, 13]), (1,[7, 12]), (-1,[2, 7])] ((159162817657/343750000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,1,9) false (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.2.2.2.2.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cap_seed hs (2,4,1) true (214019/250000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmpmp.Stage1.terminalBox 2 4 1 true
              [(1,[5]), (-1,[1, 5]), (1,[1, 3])] ((214019/250000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,5) true (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cap_seed hs (2,3,9) true (373029/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmpmp.Stage1.terminalBox 2 3 9 true
              [(1,[2, 13]), (-1,[1, 13])] ((373029/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,6) true (9649141143/31250000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmpmp.Stage1.terminalBox 2 3 6 true
              [(1,[2, 7]), (-1,[1, 7])] ((9649141143/31250000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,1) true (79835293551/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmpmp.Stage1.terminalBox 2 3 1 true
              [(1,[2, 5]), (-1,[1, 5])] ((79835293551/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,8,9) true (875407/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmpmp.Stage1.terminalBox 0 8 9 true
              [(1,[10, 13]), (-1,[0, 10]), (-1,[11, 12]), (1,[0, 12])] ((875407/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,6,9) true (45489033581/100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmpmp.Stage1.terminalBox 0 6 9 true
              [(1,[6, 13]), (-1,[0, 6]), (-1,[7, 12]), (1,[0, 12])] ((45489033581/100000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,1,8) false (731483/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmpmp.Stage1.terminalBox 0 1 8 false
              [(1,[5, 10]), (-1,[0, 10])] ((731483/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,8) false (875407/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmpmp.Stage1.terminalBox 0 5 8 false
              [(-1,[4, 11]), (1,[0, 4]), (1,[10]), (-1,[0, 10])] ((875407/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,6) false (62693458053/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmpmp.Stage1.terminalBox 0 5 6 false
              [(-1,[4, 7]), (1,[0, 4]), (1,[6]), (-1,[0, 6])] ((62693458053/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,8) false (731483/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmpmp.Stage1.terminalBox 0 4 8 false
              [(-1,[11]), (1,[0]), (1,[3, 10]), (-1,[0, 10])] ((731483/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,1) true (731483/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmpmp.Stage1.terminalBox 0 4 1 true
              [(1,[5]), (-1,[0])] ((731483/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,5) true (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cap_seed hs (0,3,9) true (2299317229673/2750000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmpmp.Stage1.terminalBox 0 3 9 true
              [(1,[2, 13]), (-1,[0, 2]), (1,[0, 12])] ((2299317229673/2750000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,1) true (159682007417/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmpmp.Stage1.terminalBox 0 3 1 true
              [(1,[2, 5]), (-1,[0, 2])] ((159682007417/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,5) true (218299/250000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmpmp.Stage1.terminalBox 0 3 5 true
              [(1,[2]), (-1,[0, 2]), (1,[0, 4])] ((218299/250000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,4) true (12568477721/15625000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmpmp.Stage1.terminalBox 0 3 4 true
              [(1,[2, 3]), (-1,[0, 2]), (1,[0])] ((12568477721/15625000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,3) true (41817669987/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmpmp.Stage1.terminalBox 0 2 3 true
              [(-1,[0, 1]), (1,[0, 2])] ((41817669987/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cost_seed p.domain hs (6,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (6,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,6) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (4,5,6) true (15217751899/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmpmp.Stage1.terminalBox 4 5 6 false
              [(-1,[4, 7]), (1,[3, 4]), (1,[7]), (1,[6]), (-1,[]), (-1,[3, 6])] ((-15217751899/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (4,5,1) true (35981/250000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmpmp.Stage1.terminalBox 4 5 1 false
              [(-1,[4, 5]), (1,[3, 4]), (1,[5]), (-1,[])] ((-35981/250000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,5,1) true (124408710107/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmpmp.Stage1.terminalBox 3 5 1 false
              [(-1,[4, 5]), (1,[2, 5]), (-1,[2])] ((-124408710107/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,4,9) true (15221040123/62500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmpmp.Stage1.terminalBox 3 4 9 false
              [(-1,[13]), (1,[2, 13]), (1,[3, 12]), (-1,[2, 3])] ((-15221040123/62500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,4,1) true (59186147027/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmpmp.Stage1.terminalBox 3 4 1 false
              [(-1,[5]), (1,[2, 5]), (-1,[2, 3])] ((-59186147027/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,4,5) true (31701/250000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmpmp.Stage1.terminalBox 3 4 5 false
              [(-1,[]), (1,[2]), (1,[3, 4]), (-1,[2, 3])] ((-31701/250000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,5,1) true (62510164277/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmpmp.Stage1.terminalBox 2 5 1 false
              [(-1,[4, 5]), (1,[1, 5]), (-1,[1])] ((-62510164277/200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,4,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,1) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,8,9) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,7,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,8) false [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,6) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,9) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,3,8) true (1292614119/12500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmpmp.Stage1.terminalBox 0 3 8 false
              [(-1,[2, 11]), (1,[0, 2]), (-1,[0, 10])] ((-1292614119/12500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,3,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,5) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
def rel : Relation := Relation.plucker ⟨0,3,5,6,8⟩
def clause : Clause := [[(-1,[35, 68]), (1,[36, 58]), (-1,[38, 56])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.plucker ⟨0,3,5,7,9⟩
def clause : Clause := [[(1,[35, 79]), (-1,[37, 59]), (-1,[39, 57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨2,4,5,1,6⟩
def clause : Clause := [[(1,[245, 126]), (-1,[124, 256]), (-1,[246, 125])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨3,0,4,5,8⟩
def clause : Clause := [[(1,[34, 358]), (-1,[35, 348]), (-1,[38, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨3,0,4,8,9⟩
def clause : Clause := [[(1,[34, 389]), (-1,[38, 349]), (-1,[39, 348])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨3,0,1,6,9⟩
def clause : Clause := [[(1,[13, 369]), (-1,[36, 139]), (-1,[39, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨3,5,1,6,8⟩
def clause : Clause := [[(-1,[135, 368]), (1,[356, 138]), (-1,[358, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨5,0,3,4,9⟩
def clause : Clause := [[(-1,[35, 459]), (1,[45, 359]), (-1,[59, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨5,0,4,8,9⟩
def clause : Clause := [[(1,[45, 589]), (-1,[58, 459]), (-1,[59, 458])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.plucker ⟨1,2,4,6,7⟩
def clause : Clause := [[(-1,[124, 167]), (-1,[126, 147]), (1,[127, 146])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.plucker ⟨6,0,3,1,9⟩
def clause : Clause := [[(-1,[36, 169]), (1,[16, 369]), (-1,[69, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.plucker ⟨8,0,3,4,5⟩
def clause : Clause := [[(-1,[38, 458]), (1,[48, 358]), (-1,[58, 348])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.plucker ⟨9,0,3,5,1⟩
def clause : Clause := [[(-1,[39, 159]), (1,[59, 139]), (-1,[19, 359])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.six 0 5 3 6 8 9
def clause : Clause := [[(-1,[368, 59]), (1,[689, 35]), (-1,[389, 56]), (-1,[369, 58])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.six 0 5 6 7 8 9
def clause : Clause := [[(-1,[678, 59]), (1,[789, 56]), (-1,[689, 57]), (-1,[679, 58])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.six 0 8 3 5 1 6
def clause : Clause := [[(-1,[135, 68]), (-1,[156, 38]), (-1,[136, 58]), (1,[356, 18])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.six 0 8 3 1 6 9
def clause : Clause := [[(-1,[136, 89]), (-1,[169, 38]), (1,[369, 18]), (-1,[139, 68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.six 3 1 0 4 6 8
def clause : Clause := [[(-1,[46, 138]), (1,[468, 13]), (-1,[68, 134]), (-1,[48, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.six 3 1 0 6 8 9
def clause : Clause := [[(-1,[68, 139]), (1,[689, 13]), (-1,[89, 136]), (-1,[69, 138])]]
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
def rel : Relation := Relation.six 5 7 0 1 6 9
def clause : Clause := [[(-1,[16, 579]), (-1,[169, 57]), (1,[69, 157]), (-1,[19, 567])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.six 6 7 0 3 5 9
def clause : Clause := [[(-1,[35, 679]), (-1,[359, 67]), (-1,[59, 367]), (1,[39, 567])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.six 6 7 0 3 8 9
def clause : Clause := [[(-1,[38, 679]), (-1,[389, 67]), (-1,[89, 367]), (1,[39, 678])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.six 6 9 0 3 5 7
def clause : Clause := [[(-1,[35, 679]), (1,[357, 69]), (-1,[57, 369]), (-1,[37, 569])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.six 6 9 0 5 7 8
def clause : Clause := [[(-1,[57, 689]), (1,[578, 69]), (-1,[78, 569]), (-1,[58, 679])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.affine (0,3,5,7)
def clause : Clause := [[(1,[35]), (-1,[57]), (-1,[37]), (-1,[357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.affine (0,3,1,6)
def clause : Clause := [[(1,[13]), (-1,[16]), (-1,[36]), (-1,[136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.affine (0,3,6,7)
def clause : Clause := [[(-1,[36]), (-1,[67]), (1,[37]), (-1,[367])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.affine (0,4,6,8)
def clause : Clause := [[(-1,[46]), (-1,[68]), (1,[48]), (-1,[468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.affine (0,5,6,7)
def clause : Clause := [[(1,[56]), (-1,[67]), (-1,[57]), (-1,[567])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.affine (0,6,7,9)
def clause : Clause := [[(-1,[67]), (-1,[79]), (1,[69]), (-1,[679])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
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
def rel : Relation := Relation.affine (2,5,1,7)
def clause : Clause := [[(1,[125]), (-1,[127]), (-1,[257]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.affine (5,1,6,7)
def clause : Clause := [[(1,[156]), (-1,[567]), (-1,[157]), (-1,[167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C37

namespace C38
def terms : SignedPoly := [((-10137/20000),[]), (1,[(0,3,5)]), (1,[(3,6,7)]), (1,[(5,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C38

namespace C39
def terms : SignedPoly := [((-10137/20000),[]), (1,[(0,8,5)]), (1,[(8,6,7)]), (1,[(5,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C39

namespace C40
def terms : SignedPoly := [((-10137/20000),[]), (1,[(0,8,9)]), (1,[(8,6,7)]), (1,[(9,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C40

namespace C41
def rel : Relation := Relation.fan (0,3,5) 7
def clause : Clause := [[(1,[35]), (-1,[37]), (-1,[357]), (-1,[57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C41

namespace C42
def rel : Relation := Relation.fan (0,3,1) 6
def clause : Clause := [[(1,[13]), (-1,[36]), (-1,[136]), (-1,[16])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C42

namespace C43
def rel : Relation := Relation.fan (0,3,7) 6
def clause : Clause := [[(1,[37]), (-1,[36]), (-1,[367]), (-1,[67])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C43

namespace C44
def rel : Relation := Relation.fan (0,4,8) 6
def clause : Clause := [[(1,[48]), (-1,[46]), (-1,[468]), (-1,[68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C44

namespace C45
def rel : Relation := Relation.fan (0,6,9) 7
def clause : Clause := [[(1,[69]), (-1,[67]), (-1,[679]), (-1,[79])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C45

namespace C46
def rel : Relation := Relation.fan (2,3,7) 6
def clause : Clause := [[(1,[237]), (-1,[236]), (-1,[367]), (-1,[267])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C46

namespace C47
def rel : Relation := Relation.fan (2,5,1) 7
def clause : Clause := [[(1,[125]), (-1,[257]), (-1,[157]), (-1,[127])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C47

namespace C48
def rel : Relation := Relation.fan (3,1,9) 7
def clause : Clause := [[(1,[139]), (-1,[137]), (-1,[179]), (-1,[379])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C48

namespace C49
def rel : Relation := Relation.fan (1,6,9) 7
def clause : Clause := [[(1,[169]), (-1,[167]), (-1,[679]), (-1,[179])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C49

namespace C50
def rel : Relation := Relation.plucker ⟨0,3,6,8,9⟩
def clause : Clause := [[(1,[36, 89]), (-1,[38, 69]), (-1,[39, 68])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C50

namespace C51
def rel : Relation := Relation.plucker ⟨5,2,4,1,9⟩
def clause : Clause := [[(-1,[245, 159]), (-1,[125, 459]), (1,[259, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C51

namespace C52
def rel : Relation := Relation.plucker ⟨8,0,4,5,9⟩
def clause : Clause := [[(-1,[48, 589]), (1,[58, 489]), (-1,[89, 458])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C52

namespace C53
def rel : Relation := Relation.plucker ⟨9,0,5,1,8⟩
def clause : Clause := [[(1,[59, 189]), (-1,[19, 589]), (-1,[89, 159])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C53

namespace C54
def rel : Relation := Relation.plucker ⟨9,3,4,5,1⟩
def clause : Clause := [[(-1,[349, 159]), (1,[359, 149]), (-1,[139, 459])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C54

namespace C55
def rel : Relation := Relation.six 3 1 0 6 7 9
def clause : Clause := [[(1,[67, 139]), (-1,[679, 13]), (-1,[79, 136]), (-1,[69, 137])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C55

namespace C56
def rel : Relation := Relation.six 0 8 3 5 6 7
def clause : Clause := [[(1,[356, 78]), (-1,[567, 38]), (-1,[367, 58]), (-1,[357, 68])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C56

namespace C57
def rel : Relation := Relation.fan (2,3,1) 6
def clause : Clause := [[(1,[123]), (-1,[236]), (-1,[136]), (-1,[126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C57

namespace C58
def rel : Relation := Relation.affine (2,3,5,6)
def clause : Clause := [[(1,[235]), (-1,[256]), (-1,[236]), (-1,[356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C58

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause]
theorem clauses_hold (p : MixedPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel true (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel true (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel true (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel true (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel false (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel true (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel false (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel true (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel true (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel true (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel false (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel false (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel true (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel false (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel true (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel true (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel true (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel false (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel false (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel false (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel false (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel false (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel true (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel false (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel true (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel true (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel false (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel false (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel true (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel true (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel false (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel true (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel false (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel false (by decide) (by decide +kernel)),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel true (by decide) (by decide +kernel)),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel false (by decide) (by decide +kernel)),
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel true (by decide) (by decide +kernel)),
    (by rw [← C37.index_eq]; exact equation_clause hs C37.rel true (by decide) (by decide +kernel)),
    signed_clause hs C38.terms (by
      have hS := p.triangle_spread (i := 0) (j := 2) (k := 5) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 0) (b := 3) (c := 5) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 0) (b := 3) (c := 5) (x := 7) hs (by decide +kernel)) (Or.inl ⟨Bracket.read_sound (b := (6,7,0)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,3)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,5)) (sg := false) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 3)|+|sarea (W 6) (W 7) (W 5)| ≤ sarea (W 0) (W 3) (W 5) at hS
      have hb : sarea (W 6) (W 7) (W 3) < 0 := Bracket.read_sound (b := (6,7,3)) (sg := false) hs (by decide +kernel)
      have hc : sarea (W 6) (W 7) (W 5) < 0 := Bracket.read_sound (b := (6,7,5)) (sg := false) hs (by decide +kernel)
      rw [abs_of_neg hb,abs_of_neg hc] at hS
      norm_num [C38.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 3) (W 6) (W 7),sarea_cycle (W 5) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    signed_clause hs C39.terms (by
      have hS := p.triangle_spread (i := 0) (j := 3) (k := 5) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 0) (b := 8) (c := 5) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 0) (b := 8) (c := 5) (x := 7) hs (by decide +kernel)) (Or.inl ⟨Bracket.read_sound (b := (6,7,0)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,8)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,5)) (sg := false) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 8)|+|sarea (W 6) (W 7) (W 5)| ≤ sarea (W 0) (W 8) (W 5) at hS
      have hb : sarea (W 6) (W 7) (W 8) < 0 := Bracket.read_sound (b := (6,7,8)) (sg := false) hs (by decide +kernel)
      have hc : sarea (W 6) (W 7) (W 5) < 0 := Bracket.read_sound (b := (6,7,5)) (sg := false) hs (by decide +kernel)
      rw [abs_of_neg hb,abs_of_neg hc] at hS
      norm_num [C39.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 8) (W 6) (W 7),sarea_cycle (W 5) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    signed_clause hs C40.terms (by
      have hS := p.triangle_spread (i := 0) (j := 3) (k := 6) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 0) (b := 8) (c := 9) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 0) (b := 8) (c := 9) (x := 7) hs (by decide +kernel)) (Or.inl ⟨Bracket.read_sound (b := (6,7,0)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,8)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,9)) (sg := false) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 8)|+|sarea (W 6) (W 7) (W 9)| ≤ sarea (W 0) (W 8) (W 9) at hS
      have hb : sarea (W 6) (W 7) (W 8) < 0 := Bracket.read_sound (b := (6,7,8)) (sg := false) hs (by decide +kernel)
      have hc : sarea (W 6) (W 7) (W 9) < 0 := Bracket.read_sound (b := (6,7,9)) (sg := false) hs (by decide +kernel)
      rw [abs_of_neg hb,abs_of_neg hc] at hS
      norm_num [C40.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 8) (W 6) (W 7),sarea_cycle (W 9) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    (by rw [← C41.index_eq]; exact equation_clause hs C41.rel true (by decide) (by decide +kernel)),
    (by rw [← C42.index_eq]; exact equation_clause hs C42.rel true (by decide) (by decide +kernel)),
    (by rw [← C43.index_eq]; exact equation_clause hs C43.rel true (by decide) (by decide +kernel)),
    (by rw [← C44.index_eq]; exact equation_clause hs C44.rel false (by decide) (by decide +kernel)),
    (by rw [← C45.index_eq]; exact equation_clause hs C45.rel true (by decide) (by decide +kernel)),
    (by rw [← C46.index_eq]; exact equation_clause hs C46.rel true (by decide) (by decide +kernel)),
    (by rw [← C47.index_eq]; exact equation_clause hs C47.rel true (by decide) (by decide +kernel)),
    (by rw [← C48.index_eq]; exact equation_clause hs C48.rel false (by decide) (by decide +kernel)),
    (by rw [← C49.index_eq]; exact equation_clause hs C49.rel true (by decide) (by decide +kernel)),
    (by rw [← C50.index_eq]; exact equation_clause hs C50.rel true (by decide) (by decide +kernel)),
    (by rw [← C51.index_eq]; exact equation_clause hs C51.rel true (by decide) (by decide +kernel)),
    (by rw [← C52.index_eq]; exact equation_clause hs C52.rel true (by decide) (by decide +kernel)),
    (by rw [← C53.index_eq]; exact equation_clause hs C53.rel true (by decide) (by decide +kernel)),
    (by rw [← C54.index_eq]; exact equation_clause hs C54.rel true (by decide) (by decide +kernel)),
    (by rw [← C55.index_eq]; exact equation_clause hs C55.rel false (by decide) (by decide +kernel)),
    (by rw [← C56.index_eq]; exact equation_clause hs C56.rel true (by decide) (by decide +kernel)),
    (by rw [← C57.index_eq]; exact equation_clause hs C57.rel true (by decide) (by decide +kernel)),
    (by rw [← C58.index_eq]; exact equation_clause hs C58.rel true (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [21, 74, 67], ⟨356, false, (125299/250000)⟩⟩, ⟨.polynomial 1, [54, 51, 37], ⟨245, true, (153871/500000)⟩⟩, ⟨.polynomial 2, [77, 62, 74, 69, 16], ⟨36, true, (21337/200000)⟩⟩, ⟨.polynomial 3, [76, 67, 74, 69, 24], ⟨79, true, (103629/1000000)⟩⟩, ⟨.polynomial 4, [58, 54, 57, 55, 11], ⟨126, true, (27133/200000)⟩⟩, ⟨.polynomial 5, [80, 50, 77, 52, 27], ⟨358, true, (96539/1000000)⟩⟩, ⟨.polynomial 6, [78, 50, 77, 51, 28], ⟨389, true, (55773/500000)⟩⟩, ⟨.polynomial 7, [4, 47, 78, 49, 27], ⟨369, true, (2307/15625)⟩⟩]
def state0 : List Endpoint := [⟨369, true, (2307/15625)⟩, ⟨389, true, (55773/500000)⟩, ⟨358, true, (96539/1000000)⟩, ⟨126, true, (27133/200000)⟩, ⟨79, true, (103629/1000000)⟩, ⟨36, true, (21337/200000)⟩, ⟨245, true, (153871/500000)⟩, ⟨356, false, (125299/250000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [51, 46, 2, 50, 7], ⟨138, true, (27563/250000)⟩⟩, ⟨.polynomial 9, [84, 43, 73, 56, 27], ⟨359, true, (11063/100000)⟩⟩, ⟨.polynomial 10, [75, 44, 74, 45, 28], ⟨589, true, (106073/1000000)⟩⟩, ⟨.polynomial 11, [65, 38, 6, 44, 13], ⟨127, true, (30207/250000)⟩⟩, ⟨.polynomial 12, [9, 38, 71, 54, 16], ⟨16, true, (120323/1000000)⟩⟩, ⟨.polynomial 13, [85, 48, 78, 58, 29], ⟨358, true, (101381/1000000)⟩⟩, ⟨.polynomial 14, [85, 45, 76, 4, 19], ⟨59, true, (2169/20000)⟩⟩, ⟨.polynomial 15, [53, 0, 8, 82, 7, 80, 36], ⟨689, true, (164539/1000000)⟩⟩]
def state1 : List Endpoint := [⟨689, true, (164539/1000000)⟩, ⟨59, true, (2169/20000)⟩, ⟨358, true, (101381/1000000)⟩, ⟨16, true, (120323/1000000)⟩, ⟨127, true, (30207/250000)⟩, ⟨589, true, (106073/1000000)⟩, ⟨359, true, (11063/100000)⟩, ⟨138, true, (27563/250000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 16, [41, 1, 0, 82, 40, 81, 31], ⟨789, true, (22413/125000)⟩⟩, ⟨.polynomial 17, [60, 77, 49, 89, 59, 82, 30], ⟨356, true, (38189/200000)⟩⟩, ⟨.polynomial 18, [60, 75, 44, 90, 58, 78, 31], ⟨369, true, (40787/250000)⟩⟩, ⟨.polynomial 19, [89, 10, 79, 65, 87, 61, 39], ⟨468, true, (7851/62500)⟩⟩, ⟨.polynomial 20, [80, 60, 77, 62, 79, 11, 40], ⟨689, true, (189829/1000000)⟩⟩, ⟨.polynomial 21, [19, 63, 71, 67, 74, 64, 31], ⟨456, true, (93109/500000)⟩⟩, ⟨.polynomial 22, [75, 63, 70, 68, 74, 64, 32], ⟨467, true, (123113/1000000)⟩⟩, ⟨.polynomial 23, [10, 51, 49, 89, 85, 53, 35], ⟨157, true, (25163/250000)⟩⟩]
def state2 : List Endpoint := [⟨157, true, (25163/250000)⟩, ⟨467, true, (123113/1000000)⟩, ⟨456, true, (93109/500000)⟩, ⟨689, true, (189829/1000000)⟩, ⟨468, true, (7851/62500)⟩, ⟨369, true, (40787/250000)⟩, ⟨356, true, (38189/200000)⟩, ⟨789, true, (22413/125000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 24, [99, 48, 14, 85, 9, 63, 43], ⟨567, true, (2539/25000)⟩⟩, ⟨.polynomial 25, [97, 49, 18, 86, 82, 64, 44], ⟨678, true, (101101/1000000)⟩⟩, ⟨.polynomial 26, [101, 50, 92, 7, 99, 55, 38], ⟨357, true, (232279/1000000)⟩⟩, ⟨.polynomial 27, [93, 6, 85, 56, 92, 51, 39], ⟨578, true, (118867/500000)⟩⟩, ⟨.polynomial 28, [49, 94, 1], ⟨37, false, (547917/1000000)⟩⟩, ⟨.polynomial 29, [26, 16, 71], ⟨13, true, (40001/125000)⟩⟩, ⟨.polynomial 30, [27, 91, 69], ⟨37, true, (58537/200000)⟩⟩, ⟨.polynomial 31, [101, 91, 11], ⟨48, true, (4869/15625)⟩⟩]
def state3 : List Endpoint := [⟨48, true, (4869/15625)⟩, ⟨37, true, (58537/200000)⟩, ⟨13, true, (40001/125000)⟩, ⟨37, false, (547917/1000000)⟩, ⟨578, true, (118867/500000)⟩, ⟨357, true, (232279/1000000)⟩, ⟨678, true, (101101/1000000)⟩, ⟨567, true, (2539/25000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def kept4 : List Endpoint := [⟨48, true, (4869/15625)⟩, ⟨37, true, (58537/200000)⟩, ⟨13, true, (40001/125000)⟩, ⟨37, false, (547917/1000000)⟩, ⟨578, true, (118867/500000)⟩, ⟨357, true, (232279/1000000)⟩, ⟨678, true, (101101/1000000)⟩, ⟨567, true, (2539/25000)⟩, ⟨157, true, (25163/250000)⟩, ⟨467, true, (123113/1000000)⟩, ⟨456, true, (93109/500000)⟩, ⟨369, true, (40787/250000)⟩, ⟨356, true, (38189/200000)⟩, ⟨789, true, (22413/125000)⟩, ⟨59, true, (2169/20000)⟩, ⟨358, true, (101381/1000000)⟩, ⟨127, true, (30207/250000)⟩, ⟨589, true, (106073/1000000)⟩, ⟨359, true, (11063/100000)⟩, ⟨389, true, (55773/500000)⟩, ⟨79, true, (103629/1000000)⟩, ⟨36, true, (21337/200000)⟩, ⟨189, false, (69/100)⟩, ⟨149, false, (13724004939/27500000000)⟩, ⟨145, false, (65813852973/125000000000)⟩, ⟨139, false, (69/100)⟩, ⟨124, false, (214019/250000)⟩, ⟨245, false, (69/100)⟩, ⟨239, false, (373029/500000)⟩, ⟨236, false, (9649141143/31250000000)⟩, ⟨123, false, (79835293551/125000000000)⟩, ⟨89, false, (875407/1000000)⟩, ⟨69, false, (45489033581/100000000000)⟩, ⟨18, false, (731483/1000000)⟩, ⟨58, false, (875407/1000000)⟩, ⟨56, false, (62693458053/125000000000)⟩, ⟨48, false, (731483/1000000)⟩, ⟨14, false, (731483/1000000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (2299317229673/2750000000000)⟩, ⟨35, false, (218299/250000)⟩, ⟨23, false, (41817669987/125000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨169, true, (279/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (35981/250000)⟩, ⟨367, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (124408710107/250000000000)⟩, ⟨349, true, (15221040123/62500000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (59186147027/125000000000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (279/1000)⟩, ⟨89, true, (347/500)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨39, true, (347/500)⟩, ⟨38, true, (1292614119/12500000000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked4 : references state3 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 13, 14, 15, 17, 18, 20, 21, 22, 25, 28, 29, 32, 33, 35, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 53, 55, 56, 58, 59, 63, 65, 66, 67, 69, 71, 73, 74, 75, 76, 77, 78, 80, 81, 82, 85, 86, 87, 88, 89, 92, 93, 94, 95, 97, 98, 101, 102, 103, 104, 107, 108, 109] = some kept4 := by decide +kernel

def steps4 : List Step := [⟨.polynomial 32, [70, 66, 7], ⟨56, true, (7189/25000)⟩⟩, ⟨.polynomial 33, [67, 21, 43], ⟨69, true, (289629/1000000)⟩⟩, ⟨.polynomial 34, [62, 61, 12], ⟨245, true, (186109/500000)⟩⟩, ⟨.polynomial 35, [63, 60, 12], ⟨247, true, (309113/1000000)⟩⟩, ⟨.polynomial 36, [62, 20, 12], ⟨125, true, (3931/12500)⟩⟩, ⟨.polynomial 37, [13, 12, 49], ⟨156, true, (73803/250000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 0,8, true⟩, [46, 11, 76, 7, 80, 40], ⟨78, false, (538291/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 0,9, true⟩, [47, 12, 77, 8, 80, 21], ⟨79, true, (22053/200000)⟩⟩]
def state4 : List Endpoint := [⟨79, true, (22053/200000)⟩, ⟨78, false, (538291/1000000)⟩, ⟨156, true, (73803/250000)⟩, ⟨125, true, (3931/12500)⟩, ⟨247, true, (309113/1000000)⟩, ⟨245, true, (186109/500000)⟩, ⟨69, true, (289629/1000000)⟩, ⟨56, true, (7189/25000)⟩] ++ kept4
theorem checked4 : replayWithCorners facts clauses kept4 steps4 = some state4 := by
  decide +kernel

def steps5 : List Step := [⟨.barycentric ⟨(0,3,5), 7, 4,8, true⟩, [48, 13, 78, 9, 8, 63, 56], ⟨478, true, (75577/500000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 4,8, true⟩, [12, 59, 75, 30, 9, 64, 0], ⟨468, true, (141429/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 5,8, true⟩, [13, 60, 76, 31, 79, 25, 14], ⟨568, true, (228517/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 8,9, false⟩, [14, 61, 77, 32, 75, 30, 24], ⟨689, true, (223601/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 5,9, false⟩, [49, 58, 80, 83, 26, 59, 57], ⟨579, true, (23741/250000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 1,9, true⟩, [48, 20, 79, 83, 80, 58, 56], ⟨179, true, (127489/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 3,9, true⟩, [48, 3, 79, 13, 53, 32, 33], ⟨369, false, (424243/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 2,3, true⟩, [47, 57, 7, 81, 56, 44, 43], ⟨237, false, (69491/125000)⟩⟩]
def state5 : List Endpoint := [⟨237, false, (69491/125000)⟩, ⟨369, false, (424243/1000000)⟩, ⟨179, true, (127489/1000000)⟩, ⟨579, true, (23741/250000)⟩, ⟨689, true, (223601/1000000)⟩, ⟨568, true, (228517/1000000)⟩, ⟨468, true, (141429/1000000)⟩, ⟨478, true, (75577/500000)⟩] ++ state4
theorem checked5 : replayWithCorners facts clauses state4 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.barycentric ⟨(0,6,9), 7, 3,5, false⟩, [48, 58, 8, 82, 91, 28, 34], ⟨357, true, (49873/200000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 3,9, false⟩, [49, 59, 9, 83, 90, 28], ⟨379, true, (181431/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 5,8, true⟩, [50, 60, 10, 84, 87, 7, 35], ⟨578, true, (255951/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 2,3, false⟩, [12, 25, 84, 85, 96, 82, 81], ⟨236, true, (25027/200000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 0,3, false⟩, [51, 8, 18, 85, 94, 93], ⟨36, true, (5397/50000)⟩⟩, ⟨.barycentric ⟨(2,3,7), 6, 0,1, true⟩, [5, 71, 78, 1, 97, 23, 89], ⟨16, true, (5239/40000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 2,1, true⟩, [49, 32, 81, 82, 83, 17], ⟨126, true, (5437/40000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 4,1, true⟩, [50, 33, 82, 83, 49, 72], ⟨146, false, (60591/100000)⟩⟩]
def state6 : List Endpoint := [⟨146, false, (60591/100000)⟩, ⟨126, true, (5437/40000)⟩, ⟨16, true, (5239/40000)⟩, ⟨36, true, (5397/50000)⟩, ⟨236, true, (25027/200000)⟩, ⟨578, true, (255951/1000000)⟩, ⟨379, true, (181431/1000000)⟩, ⟨357, true, (49873/200000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def kept7 : List Endpoint := [⟨146, false, (60591/100000)⟩, ⟨126, true, (5437/40000)⟩, ⟨16, true, (5239/40000)⟩, ⟨36, true, (5397/50000)⟩, ⟨236, true, (25027/200000)⟩, ⟨578, true, (255951/1000000)⟩, ⟨379, true, (181431/1000000)⟩, ⟨357, true, (49873/200000)⟩, ⟨369, false, (424243/1000000)⟩, ⟨179, true, (127489/1000000)⟩, ⟨579, true, (23741/250000)⟩, ⟨468, true, (141429/1000000)⟩, ⟨79, true, (22053/200000)⟩, ⟨156, true, (73803/250000)⟩, ⟨247, true, (309113/1000000)⟩, ⟨245, true, (186109/500000)⟩, ⟨678, true, (101101/1000000)⟩, ⟨567, true, (2539/25000)⟩, ⟨157, true, (25163/250000)⟩, ⟨467, true, (123113/1000000)⟩, ⟨59, true, (2169/20000)⟩, ⟨389, true, (55773/500000)⟩, ⟨189, false, (69/100)⟩, ⟨149, false, (13724004939/27500000000)⟩, ⟨145, false, (65813852973/125000000000)⟩, ⟨139, false, (69/100)⟩, ⟨124, false, (214019/250000)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (79835293551/125000000000)⟩, ⟨89, false, (875407/1000000)⟩, ⟨69, false, (45489033581/100000000000)⟩, ⟨18, false, (731483/1000000)⟩, ⟨58, false, (875407/1000000)⟩, ⟨56, false, (62693458053/125000000000)⟩, ⟨48, false, (731483/1000000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (2299317229673/2750000000000)⟩, ⟨35, false, (218299/250000)⟩, ⟨679, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (124408710107/250000000000)⟩, ⟨349, true, (15221040123/62500000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (59186147027/125000000000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨39, true, (347/500)⟩, ⟨38, true, (1292614119/12500000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked7 : references state6 [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 14, 16, 18, 20, 21, 30, 31, 32, 33, 38, 43, 46, 47, 48, 49, 50, 51, 54, 55, 56, 57, 58, 59, 60, 62, 63, 64, 66, 68, 69, 70, 71, 72, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 89, 90, 91, 94, 96, 97, 98, 100, 101] = some kept7 := by decide +kernel

def steps7 : List Step := [⟨.barycentric ⟨(4,1,6), 7, 2,1, true⟩, [0, 39, 19, 41, 55, 1], ⟨127, true, (127383/1000000)⟩⟩, ⟨.polynomial 38, [45, 18], ⟨35, true, (70141/100000)⟩⟩, ⟨.polynomial 39, [19, 18], ⟨58, true, (709511/1000000)⟩⟩, ⟨.polynomial 40, [19, 41], ⟨89, true, (700951/1000000)⟩⟩, ⟨.polynomial 41, [41, 64, 11], ⟨37, false, (530831/1000000)⟩⟩, ⟨.polynomial 42, [8, 7, 51], ⟨13, true, (66383/200000)⟩⟩, ⟨.polynomial 43, [9, 64, 50], ⟨37, true, (14697/50000)⟩⟩, ⟨.polynomial 44, [68, 64, 18], ⟨48, true, (327429/1000000)⟩⟩]
def state7 : List Endpoint := [⟨48, true, (327429/1000000)⟩, ⟨37, true, (14697/50000)⟩, ⟨13, true, (66383/200000)⟩, ⟨37, false, (530831/1000000)⟩, ⟨89, true, (700951/1000000)⟩, ⟨58, true, (709511/1000000)⟩, ⟨35, true, (70141/100000)⟩, ⟨127, true, (127383/1000000)⟩] ++ kept7
theorem checked7 : replayWithCorners facts clauses kept7 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.polynomial 45, [66, 20, 46], ⟨69, true, (59253/200000)⟩⟩, ⟨.polynomial 46, [13, 60, 53], ⟨237, true, (62227/200000)⟩⟩, ⟨.polynomial 47, [62, 9, 28], ⟨125, true, (64207/200000)⟩⟩, ⟨.polynomial 48, [56, 17, 20], ⟨139, true, (1256/3125)⟩⟩, ⟨.polynomial 49, [51, 21, 50], ⟨169, true, (313489/1000000)⟩⟩, ⟨.polynomial 3, [6, 33, 75, 73, 50], ⟨79, true, (110421/1000000)⟩⟩, ⟨.polynomial 50, [77, 5, 76, 71, 43], ⟨36, true, (27181/250000)⟩⟩, ⟨.polynomial 4, [70, 68, 69, 4, 42], ⟨126, true, (136809/1000000)⟩⟩]
def state8 : List Endpoint := [⟨126, true, (136809/1000000)⟩, ⟨36, true, (27181/250000)⟩, ⟨79, true, (110421/1000000)⟩, ⟨169, true, (313489/1000000)⟩, ⟨139, true, (1256/3125)⟩, ⟨125, true, (64207/200000)⟩, ⟨237, true, (62227/200000)⟩, ⟨69, true, (59253/200000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def steps9 : List Step := [⟨.polynomial 10, [13, 58, 36, 59, 51], ⟨589, true, (55123/500000)⟩⟩, ⟨.polynomial 51, [32, 57, 6, 59, 41], ⟨259, true, (30613/250000)⟩⟩, ⟨.polynomial 11, [73, 57, 2, 59, 18], ⟨127, true, (127519/1000000)⟩⟩, ⟨.polynomial 12, [4, 6, 10, 65, 27], ⟨16, true, (29057/200000)⟩⟩, ⟨.polynomial 13, [83, 63, 17, 69, 54], ⟨358, true, (103353/1000000)⟩⟩, ⟨.polynomial 52, [13, 4, 17, 64, 53], ⟨489, true, (115701/1000000)⟩⟩, ⟨.polynomial 53, [81, 5, 18, 62, 44], ⟨59, true, (21867/200000)⟩⟩, ⟨.polynomial 54, [71, 63, 11, 65, 46], ⟨359, true, (60141/500000)⟩⟩]
def state9 : List Endpoint := [⟨359, true, (60141/500000)⟩, ⟨59, true, (21867/200000)⟩, ⟨489, true, (115701/1000000)⟩, ⟨358, true, (103353/1000000)⟩, ⟨16, true, (29057/200000)⟩, ⟨127, true, (127519/1000000)⟩, ⟨259, true, (30613/250000)⟩, ⟨589, true, (55123/500000)⟩] ++ state8
theorem checked9 : replayWithCorners facts clauses state8 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.polynomial 17, [71, 81, 37, 87, 70, 21, 55], ⟨356, true, (195209/1000000)⟩⟩, ⟨.polynomial 18, [71, 21, 12, 88, 13, 82, 56], ⟨369, true, (36907/200000)⟩⟩, ⟨.polynomial 55, [64, 20, 12, 72, 17, 71, 51], ⟨67, true, (1991/20000)⟩⟩, ⟨.polynomial 21, [42, 73, 80, 77, 81, 74, 55], ⟨456, true, (195607/1000000)⟩⟩, ⟨.polynomial 22, [82, 73, 79, 78, 42, 74, 56], ⟨467, true, (63749/500000)⟩⟩, ⟨.polynomial 23, [9, 39, 16, 89, 88, 46, 59], ⟨157, true, (7199/62500)⟩⟩, ⟨.polynomial 24, [28, 68, 6, 3, 7, 74, 66], ⟨567, true, (104499/1000000)⟩⟩, ⟨.polynomial 25, [94, 69, 52, 4, 27, 75, 67], ⟨678, true, (25687/250000)⟩⟩]
def state10 : List Endpoint := [⟨678, true, (25687/250000)⟩, ⟨567, true, (104499/1000000)⟩, ⟨157, true, (7199/62500)⟩, ⟨467, true, (63749/500000)⟩, ⟨456, true, (195607/1000000)⟩, ⟨67, true, (1991/20000)⟩, ⟨369, true, (36907/200000)⟩, ⟨356, true, (195209/1000000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.polynomial 30, [17, 5, 76], ⟨37, true, (150637/500000)⟩⟩, ⟨.polynomial 32, [93, 6, 2], ⟨56, true, (297049/1000000)⟩⟩, ⟨.polynomial 34, [88, 87, 6], ⟨245, true, (381607/1000000)⟩⟩, ⟨.polynomial 35, [89, 86, 6], ⟨247, true, (156749/500000)⟩⟩, ⟨.polynomial 36, [88, 17, 6], ⟨125, true, (335703/1000000)⟩⟩, ⟨.polynomial 37, [7, 6, 76], ⟨156, true, (312683/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 0,8, true⟩, [75, 45, 98, 5, 101, 70], ⟨78, false, (260581/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 0,9, true⟩, [76, 46, 99, 6, 101, 16], ⟨79, true, (111637/1000000)⟩⟩]
def state11 : List Endpoint := [⟨79, true, (111637/1000000)⟩, ⟨78, false, (260581/500000)⟩, ⟨156, true, (312683/1000000)⟩, ⟨125, true, (335703/1000000)⟩, ⟨247, true, (156749/500000)⟩, ⟨245, true, (381607/1000000)⟩, ⟨56, true, (297049/1000000)⟩, ⟨37, true, (150637/500000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.barycentric ⟨(0,3,5), 7, 4,8, true⟩, [77, 47, 100, 7, 32, 89, 83], ⟨478, true, (159947/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 4,8, true⟩, [36, 85, 14, 26, 33, 90, 0], ⟨468, true, (147783/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 5,8, true⟩, [37, 86, 15, 27, 39, 21, 47], ⟨568, true, (60201/250000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 1,9, true⟩, [76, 12, 16, 103, 102, 83, 30], ⟨179, true, (33471/250000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 0,3, false⟩, [76, 1, 101, 10, 42, 107], ⟨36, true, (27401/250000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 3,9, true⟩, [77, 2, 102, 11, 81, 21, 66], ⟨369, false, (82589/200000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 3,5, false⟩, [76, 84, 6, 19, 44, 21, 22], ⟨357, true, (128739/500000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 3,9, false⟩, [77, 85, 7, 20, 109, 21], ⟨379, true, (46793/250000)⟩⟩]
def state12 : List Endpoint := [⟨379, true, (46793/250000)⟩, ⟨357, true, (128739/500000)⟩, ⟨369, false, (82589/200000)⟩, ⟨36, true, (27401/250000)⟩, ⟨179, true, (33471/250000)⟩, ⟨568, true, (60201/250000)⟩, ⟨468, true, (147783/1000000)⟩, ⟨478, true, (159947/1000000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def kept13 : List Endpoint := [⟨379, true, (46793/250000)⟩, ⟨357, true, (128739/500000)⟩, ⟨369, false, (82589/200000)⟩, ⟨36, true, (27401/250000)⟩, ⟨179, true, (33471/250000)⟩, ⟨568, true, (60201/250000)⟩, ⟨468, true, (147783/1000000)⟩, ⟨79, true, (111637/1000000)⟩, ⟨78, false, (260581/500000)⟩, ⟨156, true, (312683/1000000)⟩, ⟨125, true, (335703/1000000)⟩, ⟨247, true, (156749/500000)⟩, ⟨245, true, (381607/1000000)⟩, ⟨56, true, (297049/1000000)⟩, ⟨678, true, (25687/250000)⟩, ⟨567, true, (104499/1000000)⟩, ⟨157, true, (7199/62500)⟩, ⟨467, true, (63749/500000)⟩, ⟨456, true, (195607/1000000)⟩, ⟨67, true, (1991/20000)⟩, ⟨359, true, (60141/500000)⟩, ⟨59, true, (21867/200000)⟩, ⟨489, true, (115701/1000000)⟩, ⟨16, true, (29057/200000)⟩, ⟨127, true, (127519/1000000)⟩, ⟨259, true, (30613/250000)⟩, ⟨589, true, (55123/500000)⟩, ⟨237, true, (62227/200000)⟩, ⟨48, true, (327429/1000000)⟩, ⟨58, true, (709511/1000000)⟩, ⟨146, false, (60591/100000)⟩, ⟨389, true, (55773/500000)⟩, ⟨149, false, (13724004939/27500000000)⟩, ⟨145, false, (65813852973/125000000000)⟩, ⟨139, false, (69/100)⟩, ⟨124, false, (214019/250000)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (79835293551/125000000000)⟩, ⟨69, false, (45489033581/100000000000)⟩, ⟨18, false, (731483/1000000)⟩, ⟨58, false, (875407/1000000)⟩, ⟨56, false, (62693458053/125000000000)⟩, ⟨48, false, (731483/1000000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (2299317229673/2750000000000)⟩, ⟨35, false, (218299/250000)⟩, ⟨679, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (124408710107/250000000000)⟩, ⟨349, true, (15221040123/62500000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (59186147027/125000000000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨39, true, (347/500)⟩, ⟨38, true, (1292614119/12500000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked13 : references state12 [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 12, 13, 14, 16, 17, 18, 19, 20, 21, 24, 25, 26, 28, 29, 30, 31, 38, 40, 45, 48, 69, 71, 72, 73, 74, 75, 76, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 107, 108, 109, 110, 111, 112, 113] = some kept13 := by decide +kernel

def steps13 : List Step := [⟨.barycentric ⟨(0,6,9), 7, 4,8, true⟩, [38, 46, 7, 19, 28, 6, 22], ⟨478, true, (166861/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 5,8, true⟩, [39, 47, 8, 20, 30, 6, 27], ⟨578, true, (264803/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 2,3, false⟩, [10, 16, 67, 21, 74, 29, 66], ⟨236, true, (5277/40000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 2,1, true⟩, [39, 21, 64, 65, 66, 13], ⟨126, true, (69393/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 5,9, false⟩, [39, 53, 28, 15, 29, 54, 52], ⟨579, true, (96199/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 2,1, true⟩, [35, 52, 22, 54, 68, 1], ⟨127, true, (63911/500000)⟩⟩, ⟨.polynomial 38, [58, 21], ⟨35, true, (704349/1000000)⟩⟩, ⟨.polynomial 39, [22, 21], ⟨58, true, (714097/1000000)⟩⟩]
def state13 : List Endpoint := [⟨58, true, (714097/1000000)⟩, ⟨35, true, (704349/1000000)⟩, ⟨127, true, (63911/500000)⟩, ⟨579, true, (96199/1000000)⟩, ⟨126, true, (69393/500000)⟩, ⟨236, true, (5277/40000)⟩, ⟨578, true, (264803/1000000)⟩, ⟨478, true, (166861/1000000)⟩] ++ kept13
theorem checked13 : replayWithCorners facts clauses kept13 steps13 = some state13 := by
  decide +kernel

def steps14 : List Step := [⟨.polynomial 40, [22, 54], ⟨89, true, (351299/500000)⟩⟩, ⟨.polynomial 41, [54, 76, 10], ⟨37, false, (261359/500000)⟩⟩, ⟨.polynomial 42, [13, 33, 64], ⟨13, true, (347889/1000000)⟩⟩, ⟨.polynomial 43, [14, 30, 63], ⟨37, true, (151077/500000)⟩⟩, ⟨.polynomial 44, [80, 77, 18], ⟨48, true, (333783/1000000)⟩⟩, ⟨.polynomial 45, [32, 20, 59], ⟨69, true, (304187/1000000)⟩⟩, ⟨.polynomial 46, [11, 73, 66], ⟨237, true, (12717/40000)⟩⟩, ⟨.polynomial 47, [75, 9, 31], ⟨125, true, (168003/500000)⟩⟩]
def state14 : List Endpoint := [⟨125, true, (168003/500000)⟩, ⟨237, true, (12717/40000)⟩, ⟨69, true, (304187/1000000)⟩, ⟨48, true, (333783/1000000)⟩, ⟨37, true, (151077/500000)⟩, ⟨13, true, (347889/1000000)⟩, ⟨37, false, (261359/500000)⟩, ⟨89, true, (351299/500000)⟩] ++ state13
theorem checked14 : replayWithCorners facts clauses state13 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.polynomial 48, [69, 16, 20], ⟨139, true, (51757/125000)⟩⟩, ⟨.polynomial 49, [64, 21, 63], ⟨169, true, (79971/250000)⟩⟩, ⟨.polynomial 2, [11, 83, 88, 31, 58], ⟨36, true, (27479/250000)⟩⟩, ⟨.polynomial 3, [7, 40, 88, 86, 64], ⟨79, true, (27937/250000)⟩⟩, ⟨.polynomial 4, [83, 81, 82, 4, 56], ⟨126, true, (69413/500000)⟩⟩, ⟨.polynomial 10, [13, 71, 42, 72, 64], ⟨589, true, (13873/125000)⟩⟩, ⟨.polynomial 51, [34, 70, 6, 72, 55], ⟨259, true, (25351/200000)⟩⟩, ⟨.polynomial 11, [86, 70, 2, 72, 53], ⟨127, true, (31957/250000)⟩⟩]
def state15 : List Endpoint := [⟨127, true, (31957/250000)⟩, ⟨259, true, (25351/200000)⟩, ⟨589, true, (13873/125000)⟩, ⟨126, true, (69413/500000)⟩, ⟨79, true, (27937/250000)⟩, ⟨36, true, (27479/250000)⟩, ⟨169, true, (79971/250000)⟩, ⟨139, true, (51757/125000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.polynomial 12, [5, 6, 10, 78, 26], ⟨16, true, (153651/1000000)⟩⟩, ⟨.polynomial 13, [95, 76, 17, 82, 67], ⟨358, true, (1624/15625)⟩⟩, ⟨.polynomial 52, [13, 4, 17, 77, 66], ⟨489, true, (58479/500000)⟩⟩, ⟨.polynomial 14, [96, 75, 93, 47, 61], ⟨59, true, (109751/1000000)⟩⟩, ⟨.polynomial 54, [84, 76, 11, 78, 60], ⟨359, true, (122543/1000000)⟩⟩, ⟨.polynomial 17, [84, 94, 38, 99, 83, 21, 68], ⟨356, true, (99131/500000)⟩⟩, ⟨.polynomial 18, [84, 21, 12, 100, 13, 95, 69], ⟨369, true, (187191/1000000)⟩⟩, ⟨.polynomial 55, [77, 20, 11, 85, 17, 84, 65], ⟨67, true, (2059/20000)⟩⟩]
def state16 : List Endpoint := [⟨67, true, (2059/20000)⟩, ⟨369, true, (187191/1000000)⟩, ⟨356, true, (99131/500000)⟩, ⟨359, true, (122543/1000000)⟩, ⟨59, true, (109751/1000000)⟩, ⟨489, true, (58479/500000)⟩, ⟨358, true, (1624/15625)⟩, ⟨16, true, (153651/1000000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def kept17 : List Endpoint := [⟨67, true, (2059/20000)⟩, ⟨369, true, (187191/1000000)⟩, ⟨356, true, (99131/500000)⟩, ⟨359, true, (122543/1000000)⟩, ⟨59, true, (109751/1000000)⟩, ⟨489, true, (58479/500000)⟩, ⟨358, true, (1624/15625)⟩, ⟨16, true, (153651/1000000)⟩, ⟨127, true, (31957/250000)⟩, ⟨259, true, (25351/200000)⟩, ⟨589, true, (13873/125000)⟩, ⟨36, true, (27479/250000)⟩, ⟨169, true, (79971/250000)⟩, ⟨237, true, (12717/40000)⟩, ⟨48, true, (333783/1000000)⟩, ⟨37, false, (261359/500000)⟩, ⟨89, true, (351299/500000)⟩, ⟨58, true, (714097/1000000)⟩, ⟨35, true, (704349/1000000)⟩, ⟨579, true, (96199/1000000)⟩, ⟨578, true, (264803/1000000)⟩, ⟨478, true, (166861/1000000)⟩, ⟨357, true, (128739/500000)⟩, ⟨247, true, (156749/500000)⟩, ⟨245, true, (381607/1000000)⟩, ⟨567, true, (104499/1000000)⟩, ⟨146, false, (60591/100000)⟩, ⟨389, true, (55773/500000)⟩, ⟨149, false, (13724004939/27500000000)⟩, ⟨145, false, (65813852973/125000000000)⟩, ⟨139, false, (69/100)⟩, ⟨124, false, (214019/250000)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (79835293551/125000000000)⟩, ⟨69, false, (45489033581/100000000000)⟩, ⟨18, false, (731483/1000000)⟩, ⟨58, false, (875407/1000000)⟩, ⟨56, false, (62693458053/125000000000)⟩, ⟨48, false, (731483/1000000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (2299317229673/2750000000000)⟩, ⟨35, false, (218299/250000)⟩, ⟨679, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (124408710107/250000000000)⟩, ⟨349, true, (15221040123/62500000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (59186147027/125000000000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨39, true, (347/500)⟩, ⟨38, true, (1292614119/12500000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked17 : references state16 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 13, 14, 17, 19, 22, 23, 24, 25, 27, 30, 31, 33, 43, 44, 47, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104] = some kept17 := by decide +kernel

def steps17 : List Step := [⟨.polynomial 21, [24, 50, 57, 54, 58, 51, 33], ⟨456, true, (98487/500000)⟩⟩, ⟨.polynomial 22, [59, 50, 56, 55, 24, 51, 34], ⟨467, true, (16017/125000)⟩⟩, ⟨.polynomial 23, [9, 21, 14, 65, 64, 27, 36], ⟨157, true, (14907/125000)⟩⟩, ⟨.polynomial 24, [21, 45, 6, 3, 7, 51, 43], ⟨567, true, (105639/1000000)⟩⟩, ⟨.polynomial 25, [70, 46, 31, 4, 20, 52, 44], ⟨678, true, (20677/200000)⟩⟩, ⟨.polynomial 30, [16, 5, 53], ⟨37, true, (152933/500000)⟩⟩, ⟨.polynomial 32, [69, 6, 2], ⟨56, true, (301589/1000000)⟩⟩, ⟨.polynomial 34, [65, 64, 6], ⟨245, true, (191487/500000)⟩⟩]
def state17 : List Endpoint := [⟨245, true, (191487/500000)⟩, ⟨56, true, (301589/1000000)⟩, ⟨37, true, (152933/500000)⟩, ⟨678, true, (20677/200000)⟩, ⟨567, true, (105639/1000000)⟩, ⟨157, true, (14907/125000)⟩, ⟨467, true, (16017/125000)⟩, ⟨456, true, (98487/500000)⟩] ++ kept17
theorem checked17 : replayWithCorners facts clauses kept17 steps17 = some state17 := by
  decide +kernel

def steps18 : List Step := [⟨.polynomial 35, [66, 63, 6], ⟨247, true, (39267/125000)⟩⟩, ⟨.polynomial 36, [65, 17, 6], ⟨125, true, (85021/250000)⟩⟩, ⟨.polynomial 37, [7, 6, 53], ⟨156, true, (63579/200000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 0,8, true⟩, [52, 33, 74, 5, 77, 47], ⟨78, false, (128257/250000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 0,9, true⟩, [53, 34, 75, 6, 77, 16], ⟨79, true, (56179/500000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 4,8, true⟩, [28, 61, 13, 24, 27, 66, 34], ⟨468, true, (15137/100000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 5,8, true⟩, [29, 62, 14, 25, 31, 20, 34], ⟨568, true, (3079/12500)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 1,9, true⟩, [52, 11, 15, 78, 77, 59, 27], ⟨179, true, (13507/100000)⟩⟩]
def state18 : List Endpoint := [⟨179, true, (13507/100000)⟩, ⟨568, true, (3079/12500)⟩, ⟨468, true, (15137/100000)⟩, ⟨79, true, (56179/500000)⟩, ⟨78, false, (128257/250000)⟩, ⟨156, true, (63579/200000)⟩, ⟨125, true, (85021/250000)⟩, ⟨247, true, (39267/125000)⟩] ++ state17
theorem checked18 : replayWithCorners facts clauses state17 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.barycentric ⟨(0,8,5), 6, 0,3, false⟩, [52, 1, 77, 9, 34, 82], ⟨36, true, (110453/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 3,9, true⟩, [53, 2, 78, 10, 57, 20, 44], ⟨369, false, (40779/100000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 3,5, false⟩, [52, 60, 5, 18, 36, 20, 21], ⟨357, true, (8131/31250)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 3,9, false⟩, [53, 61, 6, 19, 84, 20], ⟨379, true, (4703/25000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 4,8, true⟩, [54, 62, 7, 20, 34, 6, 25], ⟨478, true, (84893/500000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 5,8, true⟩, [55, 63, 8, 21, 38, 6, 31], ⟨578, true, (53543/200000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 2,3, false⟩, [10, 17, 83, 22, 90, 35, 82], ⟨236, true, (133773/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 2,1, true⟩, [55, 22, 80, 81, 82, 13], ⟨126, true, (8711/62500)⟩⟩]
def state19 : List Endpoint := [⟨126, true, (8711/62500)⟩, ⟨236, true, (133773/1000000)⟩, ⟨578, true, (53543/200000)⟩, ⟨478, true, (84893/500000)⟩, ⟨379, true, (4703/25000)⟩, ⟨357, true, (8131/31250)⟩, ⟨369, false, (40779/100000)⟩, ⟨36, true, (110453/1000000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.barycentric ⟨(2,4,1), 7, 5,9, false⟩, [55, 69, 32, 15, 33, 70, 68], ⟨579, true, (48333/500000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 2,1, true⟩, [51, 68, 23, 70, 84, 1], ⟨127, true, (127913/1000000)⟩⟩, ⟨.polynomial 38, [74, 22], ⟨35, true, (705489/1000000)⟩⟩, ⟨.polynomial 39, [23, 22], ⟨58, true, (357937/500000)⟩⟩, ⟨.polynomial 40, [23, 70], ⟨89, true, (140647/200000)⟩⟩, ⟨.polynomial 41, [70, 92, 10], ⟨37, false, (130001/250000)⟩⟩, ⟨.polynomial 42, [13, 37, 80], ⟨13, true, (22319/62500)⟩⟩, ⟨.polynomial 43, [14, 31, 79], ⟨37, true, (306403/1000000)⟩⟩]
def state20 : List Endpoint := [⟨37, true, (306403/1000000)⟩, ⟨13, true, (22319/62500)⟩, ⟨37, false, (130001/250000)⟩, ⟨89, true, (140647/200000)⟩, ⟨58, true, (357937/500000)⟩, ⟨35, true, (705489/1000000)⟩, ⟨127, true, (127913/1000000)⟩, ⟨579, true, (48333/500000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def kept21 : List Endpoint := [⟨37, true, (306403/1000000)⟩, ⟨13, true, (22319/62500)⟩, ⟨37, false, (130001/250000)⟩, ⟨89, true, (140647/200000)⟩, ⟨58, true, (357937/500000)⟩, ⟨35, true, (705489/1000000)⟩, ⟨127, true, (127913/1000000)⟩, ⟨579, true, (48333/500000)⟩, ⟨236, true, (133773/1000000)⟩, ⟨578, true, (53543/200000)⟩, ⟨478, true, (84893/500000)⟩, ⟨379, true, (4703/25000)⟩, ⟨357, true, (8131/31250)⟩, ⟨369, false, (40779/100000)⟩, ⟨179, true, (13507/100000)⟩, ⟨468, true, (15137/100000)⟩, ⟨79, true, (56179/500000)⟩, ⟨156, true, (63579/200000)⟩, ⟨247, true, (39267/125000)⟩, ⟨245, true, (191487/500000)⟩, ⟨56, true, (301589/1000000)⟩, ⟨567, true, (105639/1000000)⟩, ⟨157, true, (14907/125000)⟩, ⟨67, true, (2059/20000)⟩, ⟨359, true, (122543/1000000)⟩, ⟨59, true, (109751/1000000)⟩, ⟨146, false, (60591/100000)⟩, ⟨389, true, (55773/500000)⟩, ⟨149, false, (13724004939/27500000000)⟩, ⟨145, false, (65813852973/125000000000)⟩, ⟨139, false, (69/100)⟩, ⟨124, false, (214019/250000)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (79835293551/125000000000)⟩, ⟨69, false, (45489033581/100000000000)⟩, ⟨18, false, (731483/1000000)⟩, ⟨58, false, (875407/1000000)⟩, ⟨56, false, (62693458053/125000000000)⟩, ⟨48, false, (731483/1000000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (2299317229673/2750000000000)⟩, ⟨35, false, (218299/250000)⟩, ⟨679, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (124408710107/250000000000)⟩, ⟨349, true, (15221040123/62500000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (59186147027/125000000000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨39, true, (347/500)⟩, ⟨38, true, (1292614119/12500000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked21 : references state20 [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 12, 13, 14, 16, 18, 19, 21, 23, 24, 25, 28, 29, 32, 35, 36, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100] = some kept21 := by decide +kernel

def steps21 : List Step := [⟨.polynomial 44, [64, 61, 15], ⟨48, true, (33737/100000)⟩⟩, ⟨.polynomial 45, [24, 17, 43], ⟨69, true, (77077/250000)⟩⟩, ⟨.polynomial 46, [10, 57, 50], ⟨237, true, (319773/1000000)⟩⟩, ⟨.polynomial 47, [59, 9, 25], ⟨125, true, (340169/1000000)⟩⟩, ⟨.polynomial 48, [53, 15, 18], ⟨139, true, (41619/100000)⟩⟩, ⟨.polynomial 49, [48, 19, 47], ⟨169, true, (32107/100000)⟩⟩, ⟨.polynomial 2, [11, 67, 72, 26, 42], ⟨36, true, (55287/500000)⟩⟩, ⟨.polynomial 3, [7, 32, 72, 70, 48], ⟨79, true, (56213/500000)⟩⟩]
def state21 : List Endpoint := [⟨79, true, (56213/500000)⟩, ⟨36, true, (55287/500000)⟩, ⟨169, true, (32107/100000)⟩, ⟨139, true, (41619/100000)⟩, ⟨125, true, (340169/1000000)⟩, ⟨237, true, (319773/1000000)⟩, ⟨69, true, (77077/250000)⟩, ⟨48, true, (33737/100000)⟩] ++ kept21
theorem checked21 : replayWithCorners facts clauses kept21 steps21 = some state21 := by
  decide +kernel

def steps22 : List Step := [⟨.polynomial 4, [67, 65, 66, 4, 40], ⟨126, true, (139387/1000000)⟩⟩, ⟨.polynomial 10, [13, 55, 34, 56, 48], ⟨589, true, (111279/1000000)⟩⟩, ⟨.polynomial 51, [29, 54, 6, 56, 39], ⟨259, true, (31933/250000)⟩⟩, ⟨.polynomial 11, [70, 54, 2, 56, 37], ⟨127, true, (25583/200000)⟩⟩, ⟨.polynomial 12, [5, 6, 10, 62, 25], ⟨16, true, (157371/1000000)⟩⟩, ⟨.polynomial 13, [79, 60, 17, 66, 51], ⟨358, true, (52081/500000)⟩⟩, ⟨.polynomial 52, [13, 4, 17, 61, 50], ⟨489, true, (58797/500000)⟩⟩, ⟨.polynomial 14, [80, 59, 77, 39, 45], ⟨59, true, (22011/200000)⟩⟩]
def state22 : List Endpoint := [⟨59, true, (22011/200000)⟩, ⟨489, true, (58797/500000)⟩, ⟨358, true, (52081/500000)⟩, ⟨16, true, (157371/1000000)⟩, ⟨127, true, (25583/200000)⟩, ⟨259, true, (31933/250000)⟩, ⟨589, true, (111279/1000000)⟩, ⟨126, true, (139387/1000000)⟩] ++ state21
theorem checked22 : replayWithCorners facts clauses state21 steps22 = some state22 := by
  decide +kernel

def steps23 : List Step := [⟨.polynomial 54, [68, 60, 11, 62, 44], ⟨359, true, (122941/1000000)⟩⟩, ⟨.polynomial 17, [68, 78, 34, 83, 67, 21, 52], ⟨356, true, (24903/125000)⟩⟩, ⟨.polynomial 18, [68, 21, 12, 84, 13, 79, 53], ⟨369, true, (187711/1000000)⟩⟩, ⟨.polynomial 55, [61, 20, 11, 69, 17, 68, 49], ⟨67, true, (104839/1000000)⟩⟩, ⟨.polynomial 21, [39, 70, 77, 74, 78, 71, 53], ⟨456, true, (197173/1000000)⟩⟩, ⟨.polynomial 22, [79, 70, 76, 75, 39, 71, 54], ⟨467, true, (128229/1000000)⟩⟩, ⟨.polynomial 23, [9, 29, 16, 85, 84, 43, 56], ⟨157, true, (3017/25000)⟩⟩, ⟨.polynomial 24, [28, 65, 6, 3, 7, 71, 63], ⟨567, true, (106127/1000000)⟩⟩]
def state23 : List Endpoint := [⟨567, true, (106127/1000000)⟩, ⟨157, true, (3017/25000)⟩, ⟨467, true, (128229/1000000)⟩, ⟨456, true, (197173/1000000)⟩, ⟨67, true, (104839/1000000)⟩, ⟨369, true, (187711/1000000)⟩, ⟨356, true, (24903/125000)⟩, ⟨359, true, (122941/1000000)⟩] ++ state22
theorem checked23 : replayWithCorners facts clauses state22 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.polynomial 25, [90, 66, 51, 4, 27, 72, 64], ⟨678, true, (25927/250000)⟩⟩, ⟨.polynomial 30, [18, 5, 73], ⟨37, true, (308413/1000000)⟩⟩, ⟨.polynomial 32, [89, 6, 2], ⟨56, true, (151983/500000)⟩⟩, ⟨.polynomial 34, [85, 84, 6], ⟨245, true, (383173/1000000)⟩⟩, ⟨.polynomial 35, [86, 83, 6], ⟨247, true, (314229/1000000)⟩⟩, ⟨.polynomial 36, [85, 17, 6], ⟨125, true, (68319/200000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 0,8, true⟩, [71, 42, 93, 4, 96, 66], ⟨78, false, (127577/250000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 0,9, true⟩, [72, 43, 94, 5, 96, 15], ⟨79, true, (56393/500000)⟩⟩]
def state24 : List Endpoint := [⟨79, true, (56393/500000)⟩, ⟨78, false, (127577/250000)⟩, ⟨125, true, (68319/200000)⟩, ⟨247, true, (314229/1000000)⟩, ⟨245, true, (383173/1000000)⟩, ⟨56, true, (151983/500000)⟩, ⟨37, true, (308413/1000000)⟩, ⟨678, true, (25927/250000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.barycentric ⟨(0,3,7), 6, 4,8, true⟩, [34, 80, 12, 25, 31, 85, 42], ⟨468, true, (19129/125000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 5,8, true⟩, [35, 81, 13, 26, 37, 19, 42], ⟨568, true, (248341/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 1,9, true⟩, [71, 10, 14, 97, 96, 78, 28], ⟨179, true, (13529/100000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 0,3, false⟩, [71, 1, 96, 8, 40, 101], ⟨36, true, (22171/200000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 3,9, true⟩, [72, 2, 97, 9, 76, 19, 63], ⟨369, false, (16207/40000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 3,5, false⟩, [71, 79, 5, 17, 42, 19, 20], ⟨357, true, (260953/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 3,9, false⟩, [72, 80, 6, 18, 103, 19], ⟨379, true, (94213/500000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 4,8, true⟩, [73, 81, 7, 19, 38, 6, 24], ⟨478, true, (10707/62500)⟩⟩]
def state25 : List Endpoint := [⟨478, true, (10707/62500)⟩, ⟨379, true, (94213/500000)⟩, ⟨357, true, (260953/1000000)⟩, ⟨369, false, (16207/40000)⟩, ⟨36, true, (22171/200000)⟩, ⟨179, true, (13529/100000)⟩, ⟨568, true, (248341/1000000)⟩, ⟨468, true, (19129/125000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def kept26 : List Endpoint := [⟨478, true, (10707/62500)⟩, ⟨379, true, (94213/500000)⟩, ⟨357, true, (260953/1000000)⟩, ⟨369, false, (16207/40000)⟩, ⟨36, true, (22171/200000)⟩, ⟨179, true, (13529/100000)⟩, ⟨568, true, (248341/1000000)⟩, ⟨468, true, (19129/125000)⟩, ⟨79, true, (56393/500000)⟩, ⟨78, false, (127577/250000)⟩, ⟨125, true, (68319/200000)⟩, ⟨247, true, (314229/1000000)⟩, ⟨245, true, (383173/1000000)⟩, ⟨56, true, (151983/500000)⟩, ⟨678, true, (25927/250000)⟩, ⟨567, true, (106127/1000000)⟩, ⟨157, true, (3017/25000)⟩, ⟨467, true, (128229/1000000)⟩, ⟨456, true, (197173/1000000)⟩, ⟨67, true, (104839/1000000)⟩, ⟨359, true, (122941/1000000)⟩, ⟨59, true, (22011/200000)⟩, ⟨16, true, (157371/1000000)⟩, ⟨127, true, (25583/200000)⟩, ⟨259, true, (31933/250000)⟩, ⟨589, true, (111279/1000000)⟩, ⟨237, true, (319773/1000000)⟩, ⟨58, true, (357937/500000)⟩, ⟨146, false, (60591/100000)⟩, ⟨389, true, (55773/500000)⟩, ⟨149, false, (13724004939/27500000000)⟩, ⟨145, false, (65813852973/125000000000)⟩, ⟨139, false, (69/100)⟩, ⟨124, false, (214019/250000)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (79835293551/125000000000)⟩, ⟨69, false, (45489033581/100000000000)⟩, ⟨18, false, (731483/1000000)⟩, ⟨58, false, (875407/1000000)⟩, ⟨56, false, (62693458053/125000000000)⟩, ⟨48, false, (731483/1000000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (2299317229673/2750000000000)⟩, ⟨35, false, (218299/250000)⟩, ⟨679, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (124408710107/250000000000)⟩, ⟨349, true, (15221040123/62500000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (59186147027/125000000000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨39, true, (347/500)⟩, ⟨38, true, (1292614119/12500000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked26 : references state25 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 16, 17, 18, 19, 20, 23, 24, 27, 28, 29, 30, 37, 44, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108] = some kept26 := by decide +kernel

def steps26 : List Step := [⟨.barycentric ⟨(0,6,9), 7, 5,8, true⟩, [36, 44, 8, 19, 27, 6, 25], ⟨578, true, (67217/250000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 2,3, false⟩, [10, 15, 64, 20, 71, 27, 63], ⟨236, true, (134327/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 2,1, true⟩, [36, 20, 61, 62, 63, 12], ⟨126, true, (6979/50000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 5,9, false⟩, [36, 50, 26, 14, 27, 51, 49], ⟨579, true, (96773/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 2,1, true⟩, [32, 49, 21, 51, 65, 1], ⟨127, true, (15993/125000)⟩⟩, ⟨.polynomial 38, [55, 20], ⟨35, true, (705977/1000000)⟩⟩, ⟨.polynomial 39, [21, 20], ⟨58, true, (143337/200000)⟩⟩, ⟨.polynomial 40, [21, 51], ⟨89, true, (351779/500000)⟩⟩]
def state26 : List Endpoint := [⟨89, true, (351779/500000)⟩, ⟨58, true, (143337/200000)⟩, ⟨35, true, (705977/1000000)⟩, ⟨127, true, (15993/125000)⟩, ⟨579, true, (96773/1000000)⟩, ⟨126, true, (6979/50000)⟩, ⟨236, true, (134327/1000000)⟩, ⟨578, true, (67217/250000)⟩] ++ kept26
theorem checked26 : replayWithCorners facts clauses kept26 steps26 = some state26 := by
  decide +kernel

def steps27 : List Step := [⟨.polynomial 41, [51, 73, 10], ⟨37, false, (519243/1000000)⟩⟩, ⟨.polynomial 42, [13, 31, 61], ⟨13, true, (180613/500000)⟩⟩, ⟨.polynomial 43, [14, 29, 60], ⟨37, true, (154347/500000)⟩⟩, ⟨.polynomial 44, [77, 74, 18], ⟨48, true, (42379/125000)⟩⟩, ⟨.polynomial 45, [31, 20, 56], ⟨69, true, (497/1600)⟩⟩, ⟨.polynomial 46, [11, 70, 63], ⟨237, true, (320327/1000000)⟩⟩, ⟨.polynomial 47, [72, 9, 30], ⟨125, true, (42703/125000)⟩⟩, ⟨.polynomial 48, [66, 16, 20], ⟨139, true, (104179/250000)⟩⟩]
def state27 : List Endpoint := [⟨139, true, (104179/250000)⟩, ⟨125, true, (42703/125000)⟩, ⟨237, true, (320327/1000000)⟩, ⟨69, true, (497/1600)⟩, ⟨48, true, (42379/125000)⟩, ⟨37, true, (154347/500000)⟩, ⟨13, true, (180613/500000)⟩, ⟨37, false, (519243/1000000)⟩] ++ state26
theorem checked27 : replayWithCorners facts clauses state26 steps27 = some state27 := by
  decide +kernel

def steps28 : List Step := [⟨.polynomial 49, [61, 21, 60], ⟨169, true, (32129/100000)⟩⟩, ⟨.polynomial 2, [11, 80, 85, 30, 55], ⟨36, true, (55453/500000)⟩⟩, ⟨.polynomial 3, [7, 39, 85, 83, 61], ⟨79, true, (112821/1000000)⟩⟩, ⟨.polynomial 4, [80, 78, 79, 4, 53], ⟨126, true, (2181/15625)⟩⟩, ⟨.polynomial 10, [13, 68, 41, 69, 61], ⟨589, true, (11143/100000)⟩⟩, ⟨.polynomial 51, [33, 67, 6, 69, 52], ⟨259, true, (16003/125000)⟩⟩, ⟨.polynomial 11, [83, 67, 2, 69, 50], ⟨127, true, (25589/200000)⟩⟩, ⟨.polynomial 12, [5, 6, 10, 75, 26], ⟨16, true, (79621/500000)⟩⟩]
def state28 : List Endpoint := [⟨16, true, (79621/500000)⟩, ⟨127, true, (25589/200000)⟩, ⟨259, true, (16003/125000)⟩, ⟨589, true, (11143/100000)⟩, ⟨126, true, (2181/15625)⟩, ⟨79, true, (112821/1000000)⟩, ⟨36, true, (55453/500000)⟩, ⟨169, true, (32129/100000)⟩] ++ state27
theorem checked28 : replayWithCorners facts clauses state27 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.polynomial 13, [92, 73, 17, 79, 64], ⟨358, true, (20853/200000)⟩⟩, ⟨.polynomial 52, [13, 4, 17, 74, 63], ⟨489, true, (58949/500000)⟩⟩, ⟨.polynomial 14, [93, 72, 90, 46, 58], ⟨59, true, (110109/1000000)⟩⟩, ⟨.polynomial 54, [81, 73, 11, 75, 57], ⟨359, true, (123039/1000000)⟩⟩, ⟨.polynomial 56, [43, 96, 78, 21, 30, 91, 37], ⟨356, true, (199673/1000000)⟩⟩, ⟨.polynomial 18, [81, 21, 12, 97, 13, 92, 66], ⟨369, true, (3757/20000)⟩⟩, ⟨.polynomial 55, [74, 20, 11, 82, 17, 81, 62], ⟨67, true, (661/6250)⟩⟩, ⟨.polynomial 21, [43, 83, 90, 87, 91, 84, 66], ⟨456, true, (98601/500000)⟩⟩]
def state29 : List Endpoint := [⟨456, true, (98601/500000)⟩, ⟨67, true, (661/6250)⟩, ⟨369, true, (3757/20000)⟩, ⟨356, true, (199673/1000000)⟩, ⟨359, true, (123039/1000000)⟩, ⟨59, true, (110109/1000000)⟩, ⟨489, true, (58949/500000)⟩, ⟨358, true, (20853/200000)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def kept30 : List Endpoint := [⟨456, true, (98601/500000)⟩, ⟨67, true, (661/6250)⟩, ⟨369, true, (3757/20000)⟩, ⟨356, true, (199673/1000000)⟩, ⟨359, true, (123039/1000000)⟩, ⟨59, true, (110109/1000000)⟩, ⟨489, true, (58949/500000)⟩, ⟨358, true, (20853/200000)⟩, ⟨16, true, (79621/500000)⟩, ⟨127, true, (25589/200000)⟩, ⟨259, true, (16003/125000)⟩, ⟨589, true, (11143/100000)⟩, ⟨36, true, (55453/500000)⟩, ⟨169, true, (32129/100000)⟩, ⟨237, true, (320327/1000000)⟩, ⟨48, true, (42379/125000)⟩, ⟨37, false, (519243/1000000)⟩, ⟨89, true, (351779/500000)⟩, ⟨58, true, (143337/200000)⟩, ⟨35, true, (705977/1000000)⟩, ⟨579, true, (96773/1000000)⟩, ⟨578, true, (67217/250000)⟩, ⟨478, true, (10707/62500)⟩, ⟨357, true, (260953/1000000)⟩, ⟨247, true, (314229/1000000)⟩, ⟨567, true, (106127/1000000)⟩, ⟨146, false, (60591/100000)⟩, ⟨389, true, (55773/500000)⟩, ⟨149, false, (13724004939/27500000000)⟩, ⟨145, false, (65813852973/125000000000)⟩, ⟨139, false, (69/100)⟩, ⟨124, false, (214019/250000)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (79835293551/125000000000)⟩, ⟨69, false, (45489033581/100000000000)⟩, ⟨18, false, (731483/1000000)⟩, ⟨58, false, (875407/1000000)⟩, ⟨56, false, (62693458053/125000000000)⟩, ⟨48, false, (731483/1000000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (2299317229673/2750000000000)⟩, ⟨35, false, (218299/250000)⟩, ⟨679, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (124408710107/250000000000)⟩, ⟨349, true, (15221040123/62500000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (59186147027/125000000000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨39, true, (347/500)⟩, ⟨38, true, (1292614119/12500000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked30 : references state29 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 14, 15, 18, 20, 23, 24, 25, 26, 28, 31, 32, 34, 43, 47, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102] = some kept30 := by decide +kernel

def steps30 : List Step := [⟨.polynomial 22, [58, 49, 55, 54, 24, 50, 33], ⟨467, true, (128243/1000000)⟩⟩, ⟨.polynomial 23, [9, 21, 14, 64, 63, 26, 35], ⟨157, true, (6063/50000)⟩⟩, ⟨.polynomial 24, [21, 44, 6, 3, 7, 50, 42], ⟨567, true, (21267/200000)⟩⟩, ⟨.polynomial 25, [69, 45, 30, 4, 20, 51, 43], ⟨678, true, (103867/1000000)⟩⟩, ⟨.polynomial 30, [16, 5, 52], ⟨37, true, (154833/500000)⟩⟩, ⟨.polynomial 32, [68, 6, 2], ⟨56, true, (61019/200000)⟩⟩, ⟨.polynomial 34, [64, 63, 6], ⟨245, true, (191601/500000)⟩⟩, ⟨.polynomial 35, [65, 62, 6], ⟨247, true, (314243/1000000)⟩⟩]
def state30 : List Endpoint := [⟨247, true, (314243/1000000)⟩, ⟨245, true, (191601/500000)⟩, ⟨56, true, (61019/200000)⟩, ⟨37, true, (154833/500000)⟩, ⟨678, true, (103867/1000000)⟩, ⟨567, true, (21267/200000)⟩, ⟨157, true, (6063/50000)⟩, ⟨467, true, (128243/1000000)⟩] ++ kept30
theorem checked30 : replayWithCorners facts clauses kept30 steps30 = some state30 := by
  decide +kernel

def steps31 : List Step := [⟨.polynomial 36, [64, 17, 6], ⟨125, true, (68441/200000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 0,8, true⟩, [50, 32, 72, 4, 75, 45], ⟨78, false, (101909/200000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 0,9, true⟩, [51, 33, 73, 5, 75, 15], ⟨79, true, (112963/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 4,8, true⟩, [27, 59, 12, 23, 26, 64, 33], ⟨468, true, (2403/15625)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 5,8, true⟩, [28, 60, 13, 24, 30, 19, 33], ⟨568, true, (249111/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 1,9, true⟩, [50, 10, 14, 76, 75, 57, 26], ⟨179, true, (13533/100000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 0,3, false⟩, [50, 1, 75, 8, 33, 80], ⟨36, true, (347/3125)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 3,9, true⟩, [51, 2, 76, 9, 55, 19, 42], ⟨369, false, (201971/500000)⟩⟩]
def state31 : List Endpoint := [⟨369, false, (201971/500000)⟩, ⟨36, true, (347/3125)⟩, ⟨179, true, (13533/100000)⟩, ⟨568, true, (249111/1000000)⟩, ⟨468, true, (2403/15625)⟩, ⟨79, true, (112963/1000000)⟩, ⟨78, false, (101909/200000)⟩, ⟨125, true, (68441/200000)⟩] ++ state30
theorem checked31 : replayWithCorners facts clauses state30 steps31 = some state31 := by
  decide +kernel

def steps32 : List Step := [⟨.barycentric ⟨(0,6,9), 7, 3,5, false⟩, [50, 58, 5, 17, 35, 19, 20], ⟨357, true, (4082/15625)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 3,9, false⟩, [51, 59, 6, 18, 82, 19], ⟨379, true, (188533/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 4,8, true⟩, [52, 60, 7, 19, 33, 6, 24], ⟨478, true, (172021/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 5,8, true⟩, [53, 61, 8, 20, 37, 6, 30], ⟨578, true, (269361/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 2,3, false⟩, [10, 16, 81, 21, 88, 34, 80], ⟨236, true, (13449/100000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 2,1, true⟩, [53, 21, 78, 79, 80, 12], ⟨126, true, (69831/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 5,9, false⟩, [53, 67, 31, 14, 32, 68, 66], ⟨579, true, (24201/250000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 2,1, true⟩, [49, 66, 22, 68, 82, 1], ⟨127, true, (127957/1000000)⟩⟩]
def state32 : List Endpoint := [⟨127, true, (127957/1000000)⟩, ⟨579, true, (24201/250000)⟩, ⟨126, true, (69831/500000)⟩, ⟨236, true, (13449/100000)⟩, ⟨578, true, (269361/1000000)⟩, ⟨478, true, (172021/1000000)⟩, ⟨379, true, (188533/1000000)⟩, ⟨357, true, (4082/15625)⟩] ++ state31
theorem checked32 : replayWithCorners facts clauses state31 steps32 = some state32 := by
  decide +kernel

def steps33 : List Step := [⟨.polynomial 38, [72, 21], ⟨35, true, (141237/200000)⟩⟩, ⟨.polynomial 39, [22, 21], ⟨58, true, (179263/250000)⟩⟩, ⟨.polynomial 40, [22, 68], ⟨89, true, (703717/1000000)⟩⟩, ⟨.polynomial 41, [68, 90, 10], ⟨37, false, (129737/250000)⟩⟩, ⟨.polynomial 42, [13, 36, 78], ⟨13, true, (181641/500000)⟩⟩, ⟨.polynomial 43, [14, 30, 77], ⟨37, true, (1549/5000)⟩⟩, ⟨.polynomial 44, [94, 91, 18], ⟨48, true, (21237/62500)⟩⟩, ⟨.polynomial 45, [32, 20, 73], ⟨69, true, (311723/1000000)⟩⟩]
def state33 : List Endpoint := [⟨69, true, (311723/1000000)⟩, ⟨48, true, (21237/62500)⟩, ⟨37, true, (1549/5000)⟩, ⟨13, true, (181641/500000)⟩, ⟨37, false, (129737/250000)⟩, ⟨89, true, (703717/1000000)⟩, ⟨58, true, (179263/250000)⟩, ⟨35, true, (141237/200000)⟩] ++ state32
theorem checked33 : replayWithCorners facts clauses state32 steps33 = some state33 := by
  decide +kernel

def kept34 : List Endpoint := [⟨69, true, (311723/1000000)⟩, ⟨48, true, (21237/62500)⟩, ⟨37, true, (1549/5000)⟩, ⟨13, true, (181641/500000)⟩, ⟨37, false, (129737/250000)⟩, ⟨89, true, (703717/1000000)⟩, ⟨58, true, (179263/250000)⟩, ⟨35, true, (141237/200000)⟩, ⟨127, true, (127957/1000000)⟩, ⟨579, true, (24201/250000)⟩, ⟨236, true, (13449/100000)⟩, ⟨578, true, (269361/1000000)⟩, ⟨478, true, (172021/1000000)⟩, ⟨379, true, (188533/1000000)⟩, ⟨357, true, (4082/15625)⟩, ⟨369, false, (201971/500000)⟩, ⟨179, true, (13533/100000)⟩, ⟨78, false, (101909/200000)⟩, ⟨247, true, (314243/1000000)⟩, ⟨245, true, (191601/500000)⟩, ⟨56, true, (61019/200000)⟩, ⟨567, true, (21267/200000)⟩, ⟨157, true, (6063/50000)⟩, ⟨359, true, (123039/1000000)⟩, ⟨59, true, (110109/1000000)⟩, ⟨146, false, (60591/100000)⟩, ⟨389, true, (55773/500000)⟩, ⟨149, false, (13724004939/27500000000)⟩, ⟨145, false, (65813852973/125000000000)⟩, ⟨139, false, (69/100)⟩, ⟨124, false, (214019/250000)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (79835293551/125000000000)⟩, ⟨69, false, (45489033581/100000000000)⟩, ⟨18, false, (731483/1000000)⟩, ⟨58, false, (875407/1000000)⟩, ⟨56, false, (62693458053/125000000000)⟩, ⟨48, false, (731483/1000000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (2299317229673/2750000000000)⟩, ⟨35, false, (218299/250000)⟩, ⟨679, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (124408710107/250000000000)⟩, ⟨349, true, (15221040123/62500000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (59186147027/125000000000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨39, true, (347/500)⟩, ⟨38, true, (1292614119/12500000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked34 : references state33 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 14, 15, 16, 18, 22, 24, 25, 26, 29, 30, 36, 37, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100] = some kept34 := by decide +kernel

def steps34 : List Step := [⟨.polynomial 46, [10, 54, 47], ⟨237, true, (32049/100000)⟩⟩, ⟨.polynomial 47, [56, 9, 23], ⟨125, true, (342217/1000000)⟩⟩, ⟨.polynomial 48, [50, 15, 18], ⟨139, true, (416863/1000000)⟩⟩, ⟨.polynomial 49, [45, 19, 44], ⟨169, true, (32133/100000)⟩⟩, ⟨.polynomial 2, [11, 64, 69, 24, 39], ⟨36, true, (55531/500000)⟩⟩, ⟨.polynomial 3, [7, 29, 69, 67, 45], ⟨79, true, (5649/50000)⟩⟩, ⟨.polynomial 10, [12, 51, 30, 52, 44], ⟨589, true, (55743/500000)⟩⟩, ⟨.polynomial 51, [26, 50, 5, 52, 35], ⟨259, true, (64067/500000)⟩⟩]
def state34 : List Endpoint := [⟨259, true, (64067/500000)⟩, ⟨589, true, (55743/500000)⟩, ⟨79, true, (5649/50000)⟩, ⟨36, true, (55531/500000)⟩, ⟨169, true, (32133/100000)⟩, ⟨139, true, (416863/1000000)⟩, ⟨125, true, (342217/1000000)⟩, ⟨237, true, (32049/100000)⟩] ++ kept34
theorem checked34 : replayWithCorners facts clauses kept34 steps34 = some state34 := by
  decide +kernel

def steps35 : List Step := [⟨.polynomial 12, [3, 4, 8, 57, 23], ⟨16, true, (40029/250000)⟩⟩, ⟨.polynomial 13, [74, 55, 15, 61, 46], ⟨358, true, (13039/125000)⟩⟩, ⟨.polynomial 52, [11, 3, 15, 56, 45], ⟨489, true, (118033/1000000)⟩⟩, ⟨.polynomial 14, [75, 54, 72, 34, 40], ⟨59, true, (55061/500000)⟩⟩, ⟨.polynomial 54, [63, 55, 9, 57, 39], ⟨359, true, (61533/500000)⟩⟩, ⟨.polynomial 56, [34, 78, 60, 19, 27, 73, 30], ⟨356, true, (40027/200000)⟩⟩, ⟨.polynomial 18, [63, 19, 10, 79, 11, 74, 48], ⟨369, true, (37579/200000)⟩⟩, ⟨.polynomial 55, [56, 18, 9, 64, 15, 63, 44], ⟨67, true, (53103/500000)⟩⟩]
def state35 : List Endpoint := [⟨67, true, (53103/500000)⟩, ⟨369, true, (37579/200000)⟩, ⟨356, true, (40027/200000)⟩, ⟨359, true, (61533/500000)⟩, ⟨59, true, (55061/500000)⟩, ⟨489, true, (118033/1000000)⟩, ⟨358, true, (13039/125000)⟩, ⟨16, true, (40029/250000)⟩] ++ state34
theorem checked35 : replayWithCorners facts clauses state34 steps35 = some state35 := by
  decide +kernel

def steps36 : List Step := [⟨.polynomial 21, [35, 65, 72, 69, 73, 66, 48], ⟨456, true, (98603/500000)⟩⟩, ⟨.polynomial 22, [74, 65, 71, 70, 35, 66, 49], ⟨467, true, (25649/200000)⟩⟩, ⟨.polynomial 23, [9, 27, 14, 80, 79, 39, 51], ⟨157, true, (121507/1000000)⟩⟩, ⟨.polynomial 24, [26, 60, 6, 3, 7, 66, 58], ⟨567, true, (26607/250000)⟩⟩, ⟨.polynomial 25, [85, 61, 46, 4, 25, 67, 59], ⟨678, true, (12993/125000)⟩⟩, ⟨.polynomial 30, [16, 5, 68], ⟨37, true, (77567/250000)⟩⟩, ⟨.polynomial 32, [84, 6, 2], ⟨56, true, (152817/500000)⟩⟩, ⟨.polynomial 34, [80, 79, 6], ⟨245, true, (191603/500000)⟩⟩]
def state36 : List Endpoint := [⟨245, true, (191603/500000)⟩, ⟨56, true, (152817/500000)⟩, ⟨37, true, (77567/250000)⟩, ⟨678, true, (12993/125000)⟩, ⟨567, true, (26607/250000)⟩, ⟨157, true, (121507/1000000)⟩, ⟨467, true, (25649/200000)⟩, ⟨456, true, (98603/500000)⟩] ++ state35
theorem checked36 : replayWithCorners facts clauses state35 steps36 = some state36 := by
  decide +kernel

def steps37 : List Step := [⟨.polynomial 35, [81, 78, 6], ⟨247, true, (62849/200000)⟩⟩, ⟨.polynomial 36, [80, 33, 6], ⟨125, true, (5351/15625)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 0,8, true⟩, [66, 40, 88, 4, 91, 61], ⟨78, false, (509249/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 0,9, true⟩, [67, 41, 89, 5, 91, 15], ⟨79, true, (113043/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 4,8, true⟩, [32, 75, 12, 23, 29, 80, 40], ⟨468, true, (77069/500000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 5,8, true⟩, [33, 76, 13, 24, 35, 19, 40], ⟨568, true, (249443/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 1,9, true⟩, [66, 10, 14, 92, 91, 73, 26], ⟨179, true, (67669/500000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 0,3, false⟩, [66, 1, 91, 8, 38, 96], ⟨36, true, (55563/500000)⟩⟩]
def state37 : List Endpoint := [⟨36, true, (55563/500000)⟩, ⟨179, true, (67669/500000)⟩, ⟨568, true, (249443/1000000)⟩, ⟨468, true, (77069/500000)⟩, ⟨79, true, (113043/1000000)⟩, ⟨78, false, (509249/1000000)⟩, ⟨125, true, (5351/15625)⟩, ⟨247, true, (62849/200000)⟩] ++ state36
theorem checked37 : replayWithCorners facts clauses state36 steps37 = some state37 := by
  decide +kernel

def steps38 : List Step := [⟨.barycentric ⟨(0,8,5), 6, 3,9, true⟩, [67, 2, 92, 9, 71, 19, 58], ⟨369, false, (100839/250000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 3,5, false⟩, [66, 74, 5, 17, 40, 19, 20], ⟨357, true, (261433/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 3,9, false⟩, [67, 75, 6, 18, 98, 19], ⟨379, true, (188577/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 4,8, true⟩, [68, 76, 7, 19, 36, 6, 24], ⟨478, true, (86171/500000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 5,8, true⟩, [69, 77, 8, 20, 42, 6, 29], ⟨578, true, (134787/500000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 2,3, false⟩, [10, 16, 97, 21, 104, 36, 96], ⟨236, true, (8409/62500)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 2,1, true⟩, [69, 21, 94, 95, 96, 12], ⟨126, true, (139697/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 5,9, false⟩, [69, 83, 47, 14, 31, 84, 82], ⟨579, true, (6051/62500)⟩⟩]
def state38 : List Endpoint := [⟨579, true, (6051/62500)⟩, ⟨126, true, (139697/1000000)⟩, ⟨236, true, (8409/62500)⟩, ⟨578, true, (134787/500000)⟩, ⟨478, true, (86171/500000)⟩, ⟨379, true, (188577/1000000)⟩, ⟨357, true, (261433/1000000)⟩, ⟨369, false, (100839/250000)⟩] ++ state37
theorem checked38 : replayWithCorners facts clauses state37 steps38 = some state38 := by
  decide +kernel

def kept39 : List Endpoint := [⟨579, true, (6051/62500)⟩, ⟨126, true, (139697/1000000)⟩, ⟨236, true, (8409/62500)⟩, ⟨578, true, (134787/500000)⟩, ⟨478, true, (86171/500000)⟩, ⟨379, true, (188577/1000000)⟩, ⟨357, true, (261433/1000000)⟩, ⟨369, false, (100839/250000)⟩, ⟨36, true, (55563/500000)⟩, ⟨179, true, (67669/500000)⟩, ⟨468, true, (77069/500000)⟩, ⟨79, true, (113043/1000000)⟩, ⟨78, false, (509249/1000000)⟩, ⟨247, true, (62849/200000)⟩, ⟨245, true, (191603/500000)⟩, ⟨56, true, (152817/500000)⟩, ⟨678, true, (12993/125000)⟩, ⟨567, true, (26607/250000)⟩, ⟨157, true, (121507/1000000)⟩, ⟨467, true, (25649/200000)⟩, ⟨67, true, (53103/500000)⟩, ⟨359, true, (61533/500000)⟩, ⟨59, true, (55061/500000)⟩, ⟨16, true, (40029/250000)⟩, ⟨146, false, (60591/100000)⟩, ⟨389, true, (55773/500000)⟩, ⟨149, false, (13724004939/27500000000)⟩, ⟨145, false, (65813852973/125000000000)⟩, ⟨139, false, (69/100)⟩, ⟨124, false, (214019/250000)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (79835293551/125000000000)⟩, ⟨69, false, (45489033581/100000000000)⟩, ⟨18, false, (731483/1000000)⟩, ⟨58, false, (875407/1000000)⟩, ⟨56, false, (62693458053/125000000000)⟩, ⟨48, false, (731483/1000000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (2299317229673/2750000000000)⟩, ⟨35, false, (218299/250000)⟩, ⟨679, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (124408710107/250000000000)⟩, ⟨349, true, (15221040123/62500000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (59186147027/125000000000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨39, true, (347/500)⟩, ⟨38, true, (1292614119/12500000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked39 : references state38 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 15, 16, 17, 19, 20, 21, 22, 24, 27, 28, 31, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107] = some kept39 := by decide +kernel

def steps39 : List Step := [⟨.barycentric ⟨(4,1,6), 7, 2,1, true⟩, [24, 41, 19, 43, 57, 1], ⟨127, true, (63981/500000)⟩⟩, ⟨.polynomial 38, [47, 18], ⟨35, true, (353139/500000)⟩⟩, ⟨.polynomial 39, [19, 18], ⟨58, true, (358611/500000)⟩⟩, ⟨.polynomial 40, [19, 43], ⟨89, true, (351897/500000)⟩⟩, ⟨.polynomial 41, [43, 65, 10], ⟨37, false, (518763/1000000)⟩⟩, ⟨.polynomial 42, [13, 28, 53], ⟨13, true, (182121/500000)⟩⟩, ⟨.polynomial 43, [14, 26, 52], ⟨37, true, (77583/250000)⟩⟩, ⟨.polynomial 44, [69, 66, 17], ⟨48, true, (170069/500000)⟩⟩]
def state39 : List Endpoint := [⟨48, true, (170069/500000)⟩, ⟨37, true, (77583/250000)⟩, ⟨13, true, (182121/500000)⟩, ⟨37, false, (518763/1000000)⟩, ⟨89, true, (351897/500000)⟩, ⟨58, true, (358611/500000)⟩, ⟨35, true, (353139/500000)⟩, ⟨127, true, (63981/500000)⟩] ++ kept39
theorem checked39 : replayWithCorners facts clauses kept39 steps39 = some state39 := by
  decide +kernel

def steps40 : List Step := [⟨.polynomial 45, [28, 19, 48], ⟨69, true, (312249/1000000)⟩⟩, ⟨.polynomial 46, [11, 62, 55], ⟨237, true, (10017/31250)⟩⟩, ⟨.polynomial 47, [64, 9, 28], ⟨125, true, (342469/1000000)⟩⟩, ⟨.polynomial 48, [58, 16, 20], ⟨139, true, (83383/200000)⟩⟩, ⟨.polynomial 49, [53, 21, 52], ⟨169, true, (160669/500000)⟩⟩, ⟨.polynomial 2, [11, 72, 77, 28, 47], ⟨36, true, (22227/200000)⟩⟩, ⟨.polynomial 3, [7, 36, 77, 75, 53], ⟨79, true, (113051/1000000)⟩⟩, ⟨.polynomial 10, [12, 59, 37, 60, 52], ⟨589, true, (111511/1000000)⟩⟩]
def state40 : List Endpoint := [⟨589, true, (111511/1000000)⟩, ⟨79, true, (113051/1000000)⟩, ⟨36, true, (22227/200000)⟩, ⟨169, true, (160669/500000)⟩, ⟨139, true, (83383/200000)⟩, ⟨125, true, (342469/1000000)⟩, ⟨237, true, (10017/31250)⟩, ⟨69, true, (312249/1000000)⟩] ++ state39
theorem checked40 : replayWithCorners facts clauses state39 steps40 = some state40 := by
  decide +kernel

def steps41 : List Step := [⟨.polynomial 51, [30, 58, 5, 60, 43], ⟨259, true, (128179/1000000)⟩⟩, ⟨.polynomial 12, [3, 4, 8, 65, 24], ⟨16, true, (16053/100000)⟩⟩, ⟨.polynomial 13, [82, 63, 15, 69, 54], ⟨358, true, (52167/500000)⟩⟩, ⟨.polynomial 52, [11, 3, 15, 64, 53], ⟨489, true, (23619/200000)⟩⟩, ⟨.polynomial 14, [83, 62, 80, 41, 48], ⟨59, true, (55063/500000)⟩⟩, ⟨.polynomial 54, [71, 63, 9, 65, 47], ⟨359, true, (30769/250000)⟩⟩, ⟨.polynomial 56, [39, 86, 68, 19, 28, 81, 34], ⟨356, true, (40067/200000)⟩⟩, ⟨.polynomial 18, [71, 19, 10, 87, 11, 82, 56], ⟨369, true, (187913/1000000)⟩⟩]
def state41 : List Endpoint := [⟨369, true, (187913/1000000)⟩, ⟨356, true, (40067/200000)⟩, ⟨359, true, (30769/250000)⟩, ⟨59, true, (55063/500000)⟩, ⟨489, true, (23619/200000)⟩, ⟨358, true, (52167/500000)⟩, ⟨16, true, (16053/100000)⟩, ⟨259, true, (128179/1000000)⟩] ++ state40
theorem checked41 : replayWithCorners facts clauses state40 steps41 = some state41 := by
  decide +kernel

def steps42 : List Step := [⟨.polynomial 55, [64, 18, 9, 72, 15, 71, 52], ⟨67, true, (6651/62500)⟩⟩, ⟨.polynomial 21, [39, 73, 80, 77, 81, 74, 56], ⟨456, true, (197207/1000000)⟩⟩, ⟨.polynomial 23, [8, 26, 13, 87, 86, 43, 58], ⟨157, true, (6081/50000)⟩⟩, ⟨.polynomial 24, [25, 67, 5, 2, 6, 73, 65], ⟨567, true, (106471/1000000)⟩⟩, ⟨.polynomial 25, [92, 68, 53, 3, 24, 74, 66], ⟨678, true, (103981/1000000)⟩⟩, ⟨.polynomial 30, [15, 4, 75], ⟨37, true, (310551/1000000)⟩⟩, ⟨.polynomial 32, [91, 5, 2], ⟨56, true, (305887/1000000)⟩⟩, ⟨.polynomial 34, [87, 86, 5], ⟨245, true, (383207/1000000)⟩⟩]
def state42 : List Endpoint := [⟨245, true, (383207/1000000)⟩, ⟨56, true, (305887/1000000)⟩, ⟨37, true, (310551/1000000)⟩, ⟨678, true, (103981/1000000)⟩, ⟨567, true, (106471/1000000)⟩, ⟨157, true, (6081/50000)⟩, ⟨456, true, (197207/1000000)⟩, ⟨67, true, (6651/62500)⟩] ++ state41
theorem checked42 : replayWithCorners facts clauses state41 steps42 = some state42 := by
  decide +kernel

def steps43 : List Step := [⟨.polynomial 36, [86, 31, 5], ⟨125, true, (171291/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 0,8, true⟩, [72, 39, 94, 3, 97, 67], ⟨78, false, (509063/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 0,9, true⟩, [73, 40, 95, 4, 97, 13], ⟨79, true, (2827/25000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 4,8, true⟩, [30, 81, 10, 21, 27, 86, 39], ⟨468, true, (77151/500000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 5,8, true⟩, [31, 82, 11, 22, 33, 17, 39], ⟨568, true, (249607/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 1,9, true⟩, [72, 9, 12, 98, 97, 79, 24], ⟨179, true, (135339/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 0,3, false⟩, [72, 1, 97, 7, 36, 102], ⟨36, true, (22233/200000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 3,9, true⟩, [73, 2, 98, 8, 77, 17, 64], ⟨369, false, (403081/1000000)⟩⟩]
def state43 : List Endpoint := [⟨369, false, (403081/1000000)⟩, ⟨36, true, (22233/200000)⟩, ⟨179, true, (135339/1000000)⟩, ⟨568, true, (249607/1000000)⟩, ⟨468, true, (77151/500000)⟩, ⟨79, true, (2827/25000)⟩, ⟨78, false, (509063/1000000)⟩, ⟨125, true, (171291/500000)⟩] ++ state42
theorem checked43 : replayWithCorners facts clauses state42 steps43 = some state43 := by
  decide +kernel

def kept44 : List Endpoint := [⟨369, false, (403081/1000000)⟩, ⟨36, true, (22233/200000)⟩, ⟨179, true, (135339/1000000)⟩, ⟨568, true, (249607/1000000)⟩, ⟨468, true, (77151/500000)⟩, ⟨79, true, (2827/25000)⟩, ⟨78, false, (509063/1000000)⟩, ⟨125, true, (171291/500000)⟩, ⟨245, true, (383207/1000000)⟩, ⟨56, true, (305887/1000000)⟩, ⟨678, true, (103981/1000000)⟩, ⟨567, true, (106471/1000000)⟩, ⟨157, true, (6081/50000)⟩, ⟨456, true, (197207/1000000)⟩, ⟨67, true, (6651/62500)⟩, ⟨369, true, (187913/1000000)⟩, ⟨356, true, (40067/200000)⟩, ⟨359, true, (30769/250000)⟩, ⟨59, true, (55063/500000)⟩, ⟨489, true, (23619/200000)⟩, ⟨16, true, (16053/100000)⟩, ⟨259, true, (128179/1000000)⟩, ⟨589, true, (111511/1000000)⟩, ⟨237, true, (10017/31250)⟩, ⟨48, true, (170069/500000)⟩, ⟨58, true, (358611/500000)⟩, ⟨35, true, (353139/500000)⟩, ⟨127, true, (63981/500000)⟩, ⟨247, true, (62849/200000)⟩, ⟨467, true, (25649/200000)⟩, ⟨146, false, (60591/100000)⟩, ⟨389, true, (55773/500000)⟩, ⟨149, false, (13724004939/27500000000)⟩, ⟨145, false, (65813852973/125000000000)⟩, ⟨139, false, (69/100)⟩, ⟨124, false, (214019/250000)⟩, ⟨245, false, (69/100)⟩, ⟨69, false, (45489033581/100000000000)⟩, ⟨18, false, (731483/1000000)⟩, ⟨58, false, (875407/1000000)⟩, ⟨48, false, (731483/1000000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (2299317229673/2750000000000)⟩, ⟨35, false, (218299/250000)⟩, ⟨679, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨349, true, (15221040123/62500000000)⟩, ⟨348, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨39, true, (347/500)⟩, ⟨38, true, (1292614119/12500000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked44 : references state43 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 22, 23, 24, 30, 32, 37, 38, 39, 53, 59, 64, 65, 66, 67, 68, 69, 70, 72, 73, 74, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 90, 91, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106] = some kept44 := by decide +kernel

def steps44 : List Step := [⟨.barycentric ⟨(0,6,9), 7, 3,5, false⟩, [37, 44, 5, 14, 26, 16, 17], ⟨357, true, (130757/500000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 3,9, false⟩, [38, 45, 6, 15, 66, 16], ⟨379, true, (188597/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 4,8, true⟩, [39, 46, 7, 16, 26, 6, 21], ⟨478, true, (172491/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 5,8, true⟩, [40, 47, 8, 17, 28, 6, 25], ⟨578, true, (134837/500000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 2,3, false⟩, [10, 14, 65, 18, 72, 27, 64], ⟨236, true, (134569/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 2,1, true⟩, [41, 18, 62, 63, 64, 12], ⟨126, true, (139713/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 5,9, false⟩, [41, 53, 33, 34, 27, 54, 52], ⟨579, true, (96821/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 2,1, true⟩, [37, 52, 36, 54, 66, 1], ⟨127, true, (25593/200000)⟩⟩]
def state44 : List Endpoint := [⟨127, true, (25593/200000)⟩, ⟨579, true, (96821/1000000)⟩, ⟨126, true, (139713/1000000)⟩, ⟨236, true, (134569/1000000)⟩, ⟨578, true, (134837/500000)⟩, ⟨478, true, (172491/1000000)⟩, ⟨379, true, (188597/1000000)⟩, ⟨357, true, (130757/500000)⟩] ++ kept44
theorem checked44 : replayWithCorners facts clauses kept44 steps44 = some state44 := by
  decide +kernel

def steps45 : List Step := [⟨.polynomial 38, [58, 19], ⟨35, true, (706321/1000000)⟩⟩, ⟨.polynomial 39, [20, 19], ⟨58, true, (358651/500000)⟩⟩, ⟨.polynomial 40, [20, 54], ⟨89, true, (703831/1000000)⟩⟩, ⟨.polynomial 41, [54, 74, 10], ⟨37, false, (259341/500000)⟩⟩, ⟨.polynomial 42, [13, 32, 64], ⟨13, true, (72939/200000)⟩⟩, ⟨.polynomial 43, [14, 27, 63], ⟨37, true, (310581/1000000)⟩⟩, ⟨.polynomial 44, [78, 75, 18], ⟨48, true, (170151/500000)⟩⟩, ⟨.polynomial 45, [29, 20, 59], ⟨69, true, (19531/62500)⟩⟩]
def state45 : List Endpoint := [⟨69, true, (19531/62500)⟩, ⟨48, true, (170151/500000)⟩, ⟨37, true, (310581/1000000)⟩, ⟨13, true, (72939/200000)⟩, ⟨37, false, (259341/500000)⟩, ⟨89, true, (703831/1000000)⟩, ⟨58, true, (358651/500000)⟩, ⟨35, true, (706321/1000000)⟩] ++ state44
theorem checked45 : replayWithCorners facts clauses state44 steps45 = some state45 := by
  decide +kernel

def steps46 : List Step := [⟨.polynomial 46, [11, 71, 66], ⟨237, true, (320569/1000000)⟩⟩, ⟨.polynomial 47, [73, 9, 29], ⟨125, true, (68517/200000)⟩⟩, ⟨.polynomial 48, [69, 16, 20], ⟨139, true, (52117/125000)⟩⟩, ⟨.polynomial 49, [64, 21, 63], ⟨169, true, (321339/1000000)⟩⟩, ⟨.polynomial 2, [11, 81, 86, 29, 59], ⟨36, true, (11117/100000)⟩⟩, ⟨.polynomial 3, [7, 39, 86, 84, 64], ⟨79, true, (28271/250000)⟩⟩, ⟨.polynomial 10, [12, 70, 40, 71, 63], ⟨589, true, (55761/500000)⟩⟩, ⟨.polynomial 51, [31, 69, 5, 71, 56], ⟨259, true, (128199/1000000)⟩⟩]
def state46 : List Endpoint := [⟨259, true, (128199/1000000)⟩, ⟨589, true, (55761/500000)⟩, ⟨79, true, (28271/250000)⟩, ⟨36, true, (11117/100000)⟩, ⟨169, true, (321339/1000000)⟩, ⟨139, true, (52117/125000)⟩, ⟨125, true, (68517/200000)⟩, ⟨237, true, (320569/1000000)⟩] ++ state45
theorem checked46 : replayWithCorners facts clauses state45 steps46 = some state46 := by
  decide +kernel

def steps47 : List Step := [⟨.polynomial 12, [3, 4, 8, 76, 24], ⟨16, true, (6429/40000)⟩⟩, ⟨.polynomial 13, [91, 74, 15, 79, 65], ⟨358, true, (13043/125000)⟩⟩, ⟨.polynomial 52, [11, 3, 15, 75, 65], ⟨489, true, (29531/250000)⟩⟩, ⟨.polynomial 14, [92, 73, 89, 44, 61], ⟨59, true, (110127/1000000)⟩⟩, ⟨.polynomial 54, [81, 74, 9, 76, 60], ⟨359, true, (3077/25000)⟩⟩, ⟨.polynomial 56, [40, 95, 79, 19, 28, 90, 35], ⟨356, true, (100223/500000)⟩⟩, ⟨.polynomial 18, [82, 19, 10, 96, 11, 91, 68], ⟨369, true, (2349/12500)⟩⟩, ⟨.polynomial 55, [75, 18, 9, 83, 15, 82, 65], ⟨67, true, (21303/200000)⟩⟩]
def state47 : List Endpoint := [⟨67, true, (21303/200000)⟩, ⟨369, true, (2349/12500)⟩, ⟨356, true, (100223/500000)⟩, ⟨359, true, (3077/25000)⟩, ⟨59, true, (110127/1000000)⟩, ⟨489, true, (29531/250000)⟩, ⟨358, true, (13043/125000)⟩, ⟨16, true, (6429/40000)⟩] ++ state46
theorem checked47 : replayWithCorners facts clauses state46 steps47 = some state47 := by
  decide +kernel

def kept48 : List Endpoint := [⟨67, true, (21303/200000)⟩, ⟨369, true, (2349/12500)⟩, ⟨356, true, (100223/500000)⟩, ⟨359, true, (3077/25000)⟩, ⟨59, true, (110127/1000000)⟩, ⟨489, true, (29531/250000)⟩, ⟨358, true, (13043/125000)⟩, ⟨16, true, (6429/40000)⟩, ⟨259, true, (128199/1000000)⟩, ⟨589, true, (55761/500000)⟩, ⟨36, true, (11117/100000)⟩, ⟨169, true, (321339/1000000)⟩, ⟨237, true, (320569/1000000)⟩, ⟨48, true, (170151/500000)⟩, ⟨37, false, (259341/500000)⟩, ⟨89, true, (703831/1000000)⟩, ⟨58, true, (358651/500000)⟩, ⟨35, true, (706321/1000000)⟩, ⟨127, true, (25593/200000)⟩, ⟨579, true, (96821/1000000)⟩, ⟨578, true, (134837/500000)⟩, ⟨478, true, (172491/1000000)⟩, ⟨357, true, (130757/500000)⟩, ⟨179, true, (135339/1000000)⟩, ⟨567, true, (106471/1000000)⟩, ⟨456, true, (197207/1000000)⟩, ⟨247, true, (62849/200000)⟩, ⟨467, true, (25649/200000)⟩, ⟨146, false, (60591/100000)⟩, ⟨389, true, (55773/500000)⟩, ⟨149, false, (13724004939/27500000000)⟩, ⟨139, false, (69/100)⟩, ⟨124, false, (214019/250000)⟩, ⟨245, false, (69/100)⟩, ⟨69, false, (45489033581/100000000000)⟩, ⟨58, false, (875407/1000000)⟩, ⟨48, false, (731483/1000000)⟩, ⟨39, false, (2299317229673/2750000000000)⟩, ⟨35, false, (218299/250000)⟩, ⟨679, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨349, true, (15221040123/62500000000)⟩, ⟨348, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨39, true, (347/500)⟩, ⟨38, true, (1292614119/12500000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked48 : references state47 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 15, 17, 20, 21, 22, 23, 24, 25, 28, 29, 31, 34, 43, 45, 60, 61, 62, 63, 64, 66, 67, 68, 69, 71, 72, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100] = some kept48 := by decide +kernel

def steps48 : List Step := [⟨.polynomial 23, [7, 19, 11, 58, 57, 24, 34], ⟨157, true, (121673/1000000)⟩⟩, ⟨.polynomial 24, [18, 40, 4, 1, 5, 46, 38], ⟨567, true, (106491/1000000)⟩⟩, ⟨.polynomial 25, [63, 41, 31, 2, 17, 47, 39], ⟨678, true, (51999/500000)⟩⟩, ⟨.polynomial 30, [13, 3, 48], ⟨37, true, (62137/200000)⟩⟩, ⟨.polynomial 32, [62, 4, 2], ⟨56, true, (153003/500000)⟩⟩, ⟨.polynomial 36, [56, 23, 4], ⟨125, true, (171319/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 0,8, true⟩, [44, 28, 64, 2, 67, 41], ⟨78, false, (254491/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 0,9, true⟩, [45, 29, 65, 3, 67, 11], ⟨79, true, (56549/500000)⟩⟩]
def state48 : List Endpoint := [⟨79, true, (56549/500000)⟩, ⟨78, false, (254491/500000)⟩, ⟨125, true, (171319/500000)⟩, ⟨56, true, (153003/500000)⟩, ⟨37, true, (62137/200000)⟩, ⟨678, true, (51999/500000)⟩, ⟨567, true, (106491/1000000)⟩, ⟨157, true, (121673/1000000)⟩] ++ kept48
theorem checked48 : replayWithCorners facts clauses kept48 steps48 = some state48 := by
  decide +kernel

def steps49 : List Step := [⟨.barycentric ⟨(0,3,7), 6, 4,8, true⟩, [22, 53, 8, 18, 21, 57, 29], ⟨468, true, (77189/500000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 5,8, true⟩, [23, 54, 9, 19, 25, 15, 29], ⟨568, true, (249683/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 0,3, false⟩, [45, 0, 66, 5, 27, 71], ⟨36, true, (6949/62500)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 3,9, true⟩, [46, 1, 67, 6, 48, 14, 40], ⟨369, false, (402951/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 3,5, false⟩, [46, 51, 4, 12, 29, 14, 15], ⟨357, true, (52311/200000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 3,9, false⟩, [47, 52, 5, 13, 73, 14], ⟨379, true, (94303/500000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 4,8, true⟩, [48, 53, 6, 14, 27, 5, 19], ⟨478, true, (2157/12500)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 5,8, true⟩, [49, 54, 7, 15, 31, 5, 24], ⟨578, true, (269721/1000000)⟩⟩]
def state49 : List Endpoint := [⟨578, true, (269721/1000000)⟩, ⟨478, true, (2157/12500)⟩, ⟨379, true, (94303/500000)⟩, ⟨357, true, (52311/200000)⟩, ⟨369, false, (402951/1000000)⟩, ⟨36, true, (6949/62500)⟩, ⟨568, true, (249683/1000000)⟩, ⟨468, true, (77189/500000)⟩] ++ state48
theorem checked49 : replayWithCorners facts clauses state48 steps49 = some state49 := by
  decide +kernel

def steps50 : List Step := [⟨.barycentric ⟨(0,8,7), 6, 2,3, false⟩, [9, 13, 72, 16, 79, 28, 71], ⟨236, true, (6729/50000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 2,1, true⟩, [50, 42, 69, 70, 71, 11], ⟨126, true, (3493/25000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 5,9, false⟩, [50, 60, 36, 44, 26, 61, 59], ⟨579, true, (96823/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 2,1, true⟩, [47, 59, 46, 61, 73, 1], ⟨127, true, (63983/500000)⟩⟩, ⟨.polynomial 38, [65, 18], ⟨35, true, (706341/1000000)⟩⟩, ⟨.polynomial 39, [19, 18], ⟨58, true, (717339/1000000)⟩⟩, ⟨.polynomial 40, [19, 61], ⟨89, true, (87981/125000)⟩⟩, ⟨.polynomial 41, [61, 81, 10], ⟨37, false, (518641/1000000)⟩⟩]
def state50 : List Endpoint := [⟨37, false, (518641/1000000)⟩, ⟨89, true, (87981/125000)⟩, ⟨58, true, (717339/1000000)⟩, ⟨35, true, (706341/1000000)⟩, ⟨127, true, (63983/500000)⟩, ⟨579, true, (96823/1000000)⟩, ⟨126, true, (3493/25000)⟩, ⟨236, true, (6729/50000)⟩] ++ state49
theorem checked50 : replayWithCorners facts clauses state49 steps50 = some state50 := by
  decide +kernel

def steps51 : List Step := [⟨.polynomial 42, [13, 31, 71], ⟨13, true, (364909/1000000)⟩⟩, ⟨.polynomial 43, [14, 25, 70], ⟨37, true, (310699/1000000)⟩⟩, ⟨.polynomial 44, [85, 82, 17], ⟨48, true, (170189/500000)⟩⟩, ⟨.polynomial 45, [27, 19, 66], ⟨69, true, (312613/1000000)⟩⟩, ⟨.polynomial 46, [11, 78, 73], ⟨237, true, (16029/50000)⟩⟩, ⟨.polynomial 48, [75, 15, 52], ⟨139, true, (83389/200000)⟩⟩, ⟨.polynomial 2, [9, 86, 91, 25, 65], ⟨36, true, (55593/500000)⟩⟩, ⟨.polynomial 3, [5, 35, 91, 89, 69], ⟨79, true, (113099/1000000)⟩⟩]
def state51 : List Endpoint := [⟨79, true, (113099/1000000)⟩, ⟨36, true, (55593/500000)⟩, ⟨139, true, (83389/200000)⟩, ⟨237, true, (16029/50000)⟩, ⟨69, true, (312613/1000000)⟩, ⟨48, true, (170189/500000)⟩, ⟨37, true, (310699/1000000)⟩, ⟨13, true, (364909/1000000)⟩] ++ state50
theorem checked51 : replayWithCorners facts clauses state50 steps51 = some state51 := by
  decide +kernel

def kept52 : List Endpoint := [⟨79, true, (113099/1000000)⟩, ⟨36, true, (55593/500000)⟩, ⟨139, true, (83389/200000)⟩, ⟨237, true, (16029/50000)⟩, ⟨69, true, (312613/1000000)⟩, ⟨48, true, (170189/500000)⟩, ⟨13, true, (364909/1000000)⟩, ⟨37, false, (518641/1000000)⟩, ⟨89, true, (87981/125000)⟩, ⟨58, true, (717339/1000000)⟩, ⟨35, true, (706341/1000000)⟩, ⟨127, true, (63983/500000)⟩, ⟨579, true, (96823/1000000)⟩, ⟨578, true, (269721/1000000)⟩, ⟨478, true, (2157/12500)⟩, ⟨357, true, (52311/200000)⟩, ⟨369, false, (402951/1000000)⟩, ⟨78, false, (254491/500000)⟩, ⟨567, true, (106491/1000000)⟩, ⟨359, true, (3077/25000)⟩, ⟨169, true, (321339/1000000)⟩, ⟨456, true, (197207/1000000)⟩, ⟨389, true, (55773/500000)⟩, ⟨149, false, (13724004939/27500000000)⟩, ⟨139, false, (69/100)⟩, ⟨245, false, (69/100)⟩, ⟨69, false, (45489033581/100000000000)⟩, ⟨58, false, (875407/1000000)⟩, ⟨48, false, (731483/1000000)⟩, ⟨39, false, (2299317229673/2750000000000)⟩, ⟨35, false, (218299/250000)⟩, ⟨679, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨349, true, (15221040123/62500000000)⟩, ⟨348, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨39, true, (347/500)⟩, ⟨38, true, (1292614119/12500000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked52 : references state51 [0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 11, 12, 13, 16, 17, 19, 20, 25, 30, 35, 43, 57, 61, 62, 63, 65, 66, 67, 68, 69, 70, 71, 73, 74, 75, 76, 77, 78, 79, 80, 81, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95] = some kept52 := by decide +kernel

def steps52 : List Step := [⟨.polynomial 12, [1, 20, 4, 38, 16], ⟨16, true, (160817/1000000)⟩⟩, ⟨.polynomial 13, [52, 36, 10, 41, 29], ⟨358, true, (104349/1000000)⟩⟩, ⟨.polynomial 14, [52, 34, 49, 21, 26], ⟨59, true, (6883/62500)⟩⟩, ⟨.polynomial 54, [42, 35, 5, 37, 26], ⟨359, true, (61541/500000)⟩⟩, ⟨.polynomial 56, [22, 55, 40, 13, 19, 50, 21], ⟨356, true, (12531/62500)⟩⟩, ⟨.polynomial 55, [36, 11, 5, 43, 9, 42, 29], ⟨67, true, (106561/1000000)⟩⟩, ⟨.polynomial 23, [5, 18, 26, 54, 53, 24, 32], ⟨157, true, (121697/1000000)⟩⟩, ⟨.polynomial 24, [17, 38, 3, 1, 4, 43, 36], ⟨567, true, (106501/1000000)⟩⟩]
def state52 : List Endpoint := [⟨567, true, (106501/1000000)⟩, ⟨157, true, (121697/1000000)⟩, ⟨67, true, (106561/1000000)⟩, ⟨356, true, (12531/62500)⟩, ⟨359, true, (61541/500000)⟩, ⟨59, true, (6883/62500)⟩, ⟨358, true, (104349/1000000)⟩, ⟨16, true, (160817/1000000)⟩] ++ kept52
theorem checked52 : replayWithCorners facts clauses kept52 steps52 = some state52 := by
  decide +kernel

def steps53 : List Step := [⟨.polynomial 25, [59, 39, 30, 2, 16, 44, 37], ⟨678, true, (52003/500000)⟩⟩, ⟨.polynomial 30, [10, 3, 45], ⟨37, true, (310747/1000000)⟩⟩, ⟨.polynomial 32, [58, 4, 2], ⟨56, true, (153031/500000)⟩⟩, ⟨.polynomial 36, [52, 22, 4], ⟨125, true, (342663/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 0,8, true⟩, [42, 27, 60, 2, 63, 39], ⟨78, false, (508941/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 0,9, true⟩, [43, 28, 61, 3, 63, 10], ⟨79, true, (56553/500000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 4,8, true⟩, [21, 50, 8, 15, 19, 54, 28], ⟨468, true, (77207/500000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 5,8, true⟩, [22, 51, 9, 16, 24, 13, 28], ⟨568, true, (249719/1000000)⟩⟩]
def state53 : List Endpoint := [⟨568, true, (249719/1000000)⟩, ⟨468, true, (77207/500000)⟩, ⟨79, true, (56553/500000)⟩, ⟨78, false, (508941/1000000)⟩, ⟨125, true, (342663/1000000)⟩, ⟨56, true, (153031/500000)⟩, ⟨37, true, (310747/1000000)⟩, ⟨678, true, (52003/500000)⟩] ++ state52
theorem checked53 : replayWithCorners facts clauses state52 steps53 = some state53 := by
  decide +kernel

def steps54 : List Step := [⟨.barycentric ⟨(0,8,5), 6, 0,3, false⟩, [43, 0, 62, 5, 26, 67], ⟨36, true, (111193/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 3,9, true⟩, [44, 1, 63, 6, 46, 13, 39], ⟨369, false, (402891/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 3,5, false⟩, [44, 49, 4, 12, 28, 13, 14], ⟨357, true, (130787/500000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 2,3, false⟩, [6, 10, 65, 13, 72, 22, 64], ⟨236, true, (67293/500000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 2,1, true⟩, [45, 41, 62, 63, 64, 8], ⟨126, true, (34931/250000)⟩⟩, ⟨.polynomial 38, [57, 13], ⟨35, true, (706351/1000000)⟩⟩, ⟨.polynomial 39, [14, 13], ⟨58, true, (717357/1000000)⟩⟩, ⟨.polynomial 42, [6, 22, 61], ⟨13, true, (36501/100000)⟩⟩]
def state54 : List Endpoint := [⟨13, true, (36501/100000)⟩, ⟨58, true, (717357/1000000)⟩, ⟨35, true, (706351/1000000)⟩, ⟨126, true, (34931/250000)⟩, ⟨236, true, (67293/500000)⟩, ⟨357, true, (130787/500000)⟩, ⟨369, false, (402891/1000000)⟩, ⟨36, true, (111193/1000000)⟩] ++ state53
theorem checked54 : replayWithCorners facts clauses state53 steps54 = some state54 := by
  decide +kernel

def kept55 : List Endpoint := [⟨13, true, (36501/100000)⟩, ⟨58, true, (717357/1000000)⟩, ⟨35, true, (706351/1000000)⟩, ⟨126, true, (34931/250000)⟩, ⟨236, true, (67293/500000)⟩, ⟨357, true, (130787/500000)⟩, ⟨369, false, (402891/1000000)⟩, ⟨36, true, (111193/1000000)⟩, ⟨468, true, (77207/500000)⟩, ⟨79, true, (56553/500000)⟩, ⟨78, false, (508941/1000000)⟩, ⟨56, true, (153031/500000)⟩, ⟨567, true, (106501/1000000)⟩, ⟨67, true, (106561/1000000)⟩, ⟨59, true, (6883/62500)⟩, ⟨169, true, (321339/1000000)⟩, ⟨139, false, (69/100)⟩, ⟨58, false, (875407/1000000)⟩, ⟨35, false, (218299/250000)⟩, ⟨679, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨39, true, (347/500)⟩, ⟨38, true, (1292614119/12500000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked55 : references state54 [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 13, 16, 18, 21, 44, 48, 51, 54, 55, 56, 57, 60, 61, 62, 64, 66, 68, 69, 70, 72, 73, 74, 75, 76, 77] = some kept55 := by decide +kernel

def steps55 : List Step := [⟨.polynomial 43, [7, 13, 22], ⟨37, true, (155377/500000)⟩⟩, ⟨.polynomial 44, [32, 30, 9], ⟨48, true, (170207/500000)⟩⟩, ⟨.polynomial 45, [15, 11, 21], ⟨69, true, (312667/1000000)⟩⟩, ⟨.polynomial 57, [7, 6, 27], ⟨123, true, (36731/100000)⟩⟩, ⟨.polynomial 2, [6, 33, 37, 15, 21], ⟨36, true, (55597/500000)⟩⟩, ⟨.polynomial 3, [4, 19, 37, 35, 23], ⟨79, true, (113107/1000000)⟩⟩, ⟨.polynomial 12, [1, 21, 3, 30, 12], ⟨16, true, (160859/1000000)⟩⟩, ⟨.polynomial 56, [19, 40, 29, 8, 12, 36, 17], ⟨356, true, (200521/1000000)⟩⟩]
def state55 : List Endpoint := [⟨356, true, (200521/1000000)⟩, ⟨16, true, (160859/1000000)⟩, ⟨79, true, (113107/1000000)⟩, ⟨36, true, (55597/500000)⟩, ⟨123, true, (36731/100000)⟩, ⟨69, true, (312667/1000000)⟩, ⟨48, true, (170207/500000)⟩, ⟨37, true, (155377/500000)⟩] ++ kept55
theorem checked55 : replayWithCorners facts clauses kept55 steps55 = some state55 := by
  decide +kernel

def steps56 : List Step := [⟨.polynomial 55, [27, 8, 2, 32, 5, 31, 24], ⟨67, true, (106583/1000000)⟩⟩, ⟨.polynomial 29, [4, 2, 33], ⟨13, true, (365053/1000000)⟩⟩, ⟨.polynomial 30, [5, 1, 32], ⟨37, true, (310777/1000000)⟩⟩, ⟨.polynomial 58, [15, 37, 3], ⟨235, true, (428107/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 0,9, true⟩, [30, 17, 42, 1, 44, 26], ⟨79, true, (11311/100000)⟩⟩]
def state56 : List Endpoint := [⟨79, true, (11311/100000)⟩, ⟨235, true, (428107/1000000)⟩, ⟨37, true, (310777/1000000)⟩, ⟨13, true, (365053/1000000)⟩, ⟨67, true, (106583/1000000)⟩] ++ state55
theorem checked56 : replayWithCorners facts clauses state55 steps56 = some state56 := by
  decide +kernel

def factor0 : Polynomial := [(-1,[0, 1]), (1,[0, 2]), ((-93/1000),[])]
def factor1 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor2 : Polynomial := [(1,[2, 13]), (-1,[0, 2]), (1,[0, 12]), ((-347/500),[])]
def factor3 : Polynomial := [(1,[2, 5]), (-1,[0, 2]), ((-365053/1000000),[])]
def factor4 : Polynomial := [(-1,[11]), (1,[0]), (1,[3, 10]), (-1,[0, 10]), ((-170207/500000),[])]
def factor5 : Polynomial := [(-1,[4, 11]), (1,[0, 4]), (1,[10]), (-1,[0, 10]), ((-717357/1000000),[])]
def factor6 : Polynomial := [(1,[2, 11]), (-1,[1, 11]), ((-93/1000),[])]
def factor7 : Polynomial := [(1,[2]), (-1,[1]), ((-428107/1000000),[])]
def factor8 : Polynomial := [(1,[2, 5]), (-1,[1, 5]), ((-36731/100000),[])]
def factor9 : Polynomial := [(1,[5]), (-1,[1, 5]), (1,[1, 3]), ((-347/500),[])]
def factor10 : Polynomial := [(-1,[11]), (1,[2, 11]), (1,[3, 10]), (-1,[2, 3]), ((-93/1000),[])]
def factor11 : Polynomial := [(1,[6, 13]), (-1,[5, 6]), (-1,[7, 12]), (1,[5, 12]), ((-321339/1000000),[])]
def factor12 : Polynomial := [(-1,[2, 7]), (-1,[5, 6]), (1,[2, 5]), ((-93/1000),[])]
def factor13 : Polynomial := [(-1,[8, 13]), (1,[7, 8]), (1,[6, 13]), (1,[9, 12]), (-1,[6, 9]), (-1,[7, 12]), ((-93/1000),[])]
def factor14 : Polynomial := [(-1,[9]), (-1,[5, 8]), (1,[5]), (1,[3, 8]), ((-93/1000),[])]
def factor15 : Polynomial := [(-1,[6, 11]), (1,[0, 6]), (1,[7, 10]), (-1,[0, 10]), ((-93/1000),[])]
def factor16 : Polynomial := [(1,[8, 13]), (-1,[0, 8]), (-1,[9, 12]), (1,[0, 12]), ((-11311/100000),[])]
def factor17 : Polynomial := [(1,[2]),(-1,[4])]
def factor18 : Polynomial := [(1,[0, 2]), (-1,[0, 1]), ((-93/1000),[])]
def factor19 : Polynomial := [(1,[2, 11]), (-1,[1, 11]), ((-93/1000),[])]
def factor20 : Polynomial := [(1,[3]), (-1,[11]), (-1,[2, 3]), (1,[2, 11]), ((-93/1000),[])]
def factor21 : Polynomial := [(1,[3]), (-1,[11]), (-1,[3, 4]), (1,[4, 11]), ((-93/1000),[])]
def factor22 : Polynomial := [(1,[4]), (-1,[12]), (-1,[3, 4]), (1,[3, 12]), ((-93/1000),[])]
def factor23 : Polynomial := [(1,[4]), (-1,[12]), (-1,[4, 5]), (1,[5, 12]), ((-93/1000),[])]
def factor24 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor25 : Polynomial := [(1,[9]), (-1,[7]), ((-62/251),[])]
def factor26 : Polynomial := [(1,[4]),(-1,[3])]
namespace CoordinateRelation27
def rel : Relation := Relation.quad (0,2,6,9) [7] false
end CoordinateRelation27
def factor27 : Polynomial := [(1,[1, 7]), (-1,[0, 1]), (1,[6, 13]), (-1,[7, 12]), (1,[0, 12]), ((-449/1000),[])]
def factor28 : Polynomial := [(1,[4, 13]), (1,[5, 12]), (-1,[4, 5]), (-1,[12]), ((-93/1000),[])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13, factor14, factor15, factor16, factor17, factor18, factor19, factor20, factor21, factor22, factor23, factor24, factor25, factor26, factor27, factor28]
theorem coordinateFactors_hold (p : MixedPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state56, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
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
  · have he := hb (⟨39, true, (347/500)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,9) true hs (by decide) (by decide +kernel)
    change (((347/500):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,9)) at he
    rw [← hsg] at he
    unfold factor2
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨13, true, (365053/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,1) true hs (by decide) (by decide +kernel)
    change (((365053/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,1)) at he
    rw [← hsg] at he
    unfold factor3
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨48, true, (170207/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,8) false hs (by decide) (by decide +kernel)
    change (((170207/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,8)) at he
    rw [← hsg] at he
    unfold factor4
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨58, true, (717357/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,5,8) false hs (by decide) (by decide +kernel)
    change (((717357/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,5,8)) at he
    rw [← hsg] at he
    unfold factor5
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨238, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,8) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,8)) at he
    rw [← hsg] at he
    unfold factor6
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨235, true, (428107/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,5) true hs (by decide) (by decide +kernel)
    change (((428107/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,5)) at he
    rw [← hsg] at he
    unfold factor7
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨123, true, (36731/100000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,1) true hs (by decide) (by decide +kernel)
    change (((36731/100000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,1)) at he
    rw [← hsg] at he
    unfold factor8
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨124, true, (347/500)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,1) true hs (by decide) (by decide +kernel)
    change (((347/500):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,1)) at he
    rw [← hsg] at he
    unfold factor9
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨348, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,8) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,8)) at he
    rw [← hsg] at he
    unfold factor10
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨169, true, (321339/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (1,6,9) true hs (by decide) (by decide +kernel)
    change (((321339/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (1,6,9)) at he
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
  · have he := hb (⟨679, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (6,7,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (6,7,9)) at he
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
    have hsg := signed_areaVars_index (0,6,8) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,6,8)) at he
    rw [← hsg] at he
    unfold factor15
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨79, true, (11311/100000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,7,9) true hs (by decide) (by decide +kernel)
    change (((11311/100000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,7,9)) at he
    rw [← hsg] at he
    unfold factor16
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.2.2
    unfold factor17
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.projected_budgets.2.t2
    unfold factor18
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t3
    unfold factor19
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t4
    unfold factor20
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t5
    unfold factor21
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t6
    unfold factor22
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t7
    unfold factor23
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t1
    unfold factor24
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.bc_separation.1 (Bracket.read_sound (b := (6,7,2)) (sg := true) hs (by decide +kernel)) (Bracket.read_sound (b := (6,7,3)) (sg := false) hs (by decide +kernel))
    unfold factor25
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical] at he ⊢
    nlinarith only [he]
  · have he := p.contact_order
    unfold factor26
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have hr := quad_cost_clause p.domain hs (0,2,6,9) [7] false (by decide +kernel)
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
  · have he := hb (⟨159, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,1,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,1,9)) at he
    rw [← hsg] at he
    unfold factor28
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]

def terminalBox : Box := [((62523/500000),(432177/1000000)), ((64173/500000),(55047/125000)), ((710917/1000000),(435929/500000)), ((232683/500000),(169929/200000)), ((18797/40000),(435929/500000)), ((142661/250000),(169929/200000)), ((353213/1000000),(53931/100000)), ((109001/500000),(400321/1000000)), ((53443/250000),(89103/200000)), ((465013/1000000),(378879/500000)), ((431353/500000),1), ((62523/500000),(231961/500000)), ((126661/500000),(31657/55000)), ((167653/200000),1)]

def box0 : Box := [((24931/200000),(438011/1000000)), ((127149/1000000),(228713/500000)), ((710863/1000000),(218299/250000)), ((465007/1000000),(214019/250000)), ((461791/1000000),(218299/250000)), ((110809/200000),(214019/250000)), ((345447/1000000),(271863/500000)), ((27187/125000),(25867/62500)), ((20977/100000),(447339/1000000)), ((464507/1000000),(191251/250000)), ((861187/1000000),1), ((124657/1000000),(58347/125000)), ((14189/62500),(31657/55000)), ((209317/250000),1)]
def cutGroup0 : List Cut := [⟨0,0,true,(24931/200000)⟩, ⟨1,1,true,(127149/1000000)⟩, ⟨2,2,true,(710863/1000000)⟩, ⟨2,13,true,(209317/250000)⟩, ⟨3,0,false,(438011/1000000)⟩, ⟨4,3,true,(465007/1000000)⟩, ⟨5,11,false,(58347/125000)⟩, ⟨6,11,true,(124657/1000000)⟩]
theorem cutCheck0 : refineBox coordinateFactors BoundsRpmmpmpmp.Stage1.terminalBox cutGroup0 = some box0 := by
  decide +kernel

def box1 : Box := [((24931/200000),(438011/1000000)), ((127149/1000000),(222067/500000)), ((710863/1000000),(17457/20000)), ((465007/1000000),(214019/250000)), ((461791/1000000),(218299/250000)), ((282251/500000),(214019/250000)), ((345447/1000000),(271229/500000)), ((27187/125000),(410721/1000000)), ((20977/100000),(447339/1000000)), ((464507/1000000),(191251/250000)), ((1077/1250),1), ((124657/1000000),(58347/125000)), ((3807/15625),(31657/55000)), ((209317/250000),1)]
def cutGroup1 : List Cut := [⟨7,1,false,(445089/1000000)⟩, ⟨8,1,false,(222067/500000)⟩, ⟨9,5,true,(282251/500000)⟩, ⟨10,2,false,(17457/20000)⟩, ⟨10,10,true,(1077/1250)⟩, ⟨11,12,true,(3807/15625)⟩, ⟨12,6,false,(271229/500000)⟩, ⟨12,7,false,(410721/1000000)⟩]
theorem cutCheck1 : refineBox coordinateFactors box0 cutGroup1 = some box1 := by
  decide +kernel

def box2 : Box := [((62357/500000),(438011/1000000)), ((127149/1000000),(222067/500000)), ((710863/1000000),(21821/25000)), ((465007/1000000),(214019/250000)), ((461791/1000000),(17457/20000)), ((282251/500000),(214019/250000)), ((345447/1000000),(271229/500000)), ((43531/200000),(410721/1000000)), ((106377/500000),(223393/500000)), ((464507/1000000),(190769/250000)), ((1077/1250),1), ((62357/500000),(58347/125000)), ((3807/15625),(31657/55000)), ((209317/250000),1)]
def cutGroup2 : List Cut := [⟨13,8,false,(223393/500000)⟩, ⟨14,9,false,(190769/250000)⟩, ⟨15,7,true,(43531/200000)⟩, ⟨16,8,true,(106377/500000)⟩, ⟨17,4,false,(17457/20000)⟩, ⟨18,0,true,(62357/500000)⟩, ⟨19,11,true,(62357/500000)⟩, ⟨20,2,false,(21821/25000)⟩]
theorem cutCheck2 : refineBox coordinateFactors box1 cutGroup2 = some box2 := by
  decide +kernel

def box3 : Box := [((124831/1000000),(438011/1000000)), ((63919/500000),(222067/500000)), ((710863/1000000),(21821/25000)), ((465007/1000000),(26631/31250)), ((465007/1000000),(21821/25000)), ((282251/500000),(26631/31250)), ((5474/15625),(271229/500000)), ((43531/200000),(410721/1000000)), ((106377/500000),(223393/500000)), ((232333/500000),(190769/250000)), ((1077/1250),1), ((62357/500000),(58347/125000)), ((3807/15625),(31657/55000)), ((209317/250000),1)]
def cutGroup3 : List Cut := [⟨21,4,false,(21821/25000)⟩, ⟨22,3,false,(26631/31250)⟩, ⟨23,5,false,(26631/31250)⟩, ⟨24,1,true,(63919/500000)⟩, ⟨25,9,true,(232333/500000)⟩, ⟨26,4,true,(465007/1000000)⟩, ⟨27,6,true,(5474/15625)⟩, ⟨0,0,true,(124831/1000000)⟩]
theorem cutCheck3 : refineBox coordinateFactors box2 cutGroup3 = some box3 := by
  decide +kernel

def box4 : Box := [((124831/1000000),(433957/1000000)), ((127859/1000000),(441823/1000000)), ((71089/100000),(21821/25000)), ((58141/125000),(26631/31250)), ((465007/1000000),(21821/25000)), ((282251/500000),(26631/31250)), ((5474/15625),(271229/500000)), ((43531/200000),(410721/1000000)), ((106377/500000),(223393/500000)), ((232333/500000),(190769/250000)), ((1077/1250),1), ((24967/200000),(464207/1000000)), ((3807/15625),(31657/55000)), ((418809/500000),1)]
def cutGroup4 : List Cut := [⟨1,1,true,(127859/1000000)⟩, ⟨2,2,true,(71089/100000)⟩, ⟨2,13,true,(418809/500000)⟩, ⟨3,0,false,(433957/1000000)⟩, ⟨4,3,true,(58141/125000)⟩, ⟨5,11,false,(464207/1000000)⟩, ⟨6,11,true,(24967/200000)⟩, ⟨8,1,false,(441823/1000000)⟩]
theorem cutCheck4 : refineBox coordinateFactors box3 cutGroup4 = some box4 := by
  decide +kernel

def box5 : Box := [((124831/1000000),(433957/1000000)), ((127859/1000000),(441823/1000000)), ((71089/100000),(43607/50000)), ((58141/125000),(26631/31250)), ((465007/1000000),(21821/25000)), ((568783/1000000),(26631/31250)), ((5474/15625),(27013/50000)), ((43531/200000),(80647/200000)), ((106377/500000),(111503/250000)), ((232333/500000),(94899/125000)), ((862371/1000000),1), ((24967/200000),(464207/1000000)), ((124487/500000),(31657/55000)), ((418809/500000),1)]
def cutGroup5 : List Cut := [⟨9,5,true,(568783/1000000)⟩, ⟨10,2,false,(43607/50000)⟩, ⟨10,10,true,(862371/1000000)⟩, ⟨11,12,true,(124487/500000)⟩, ⟨12,6,false,(27013/50000)⟩, ⟨12,7,false,(80647/200000)⟩, ⟨13,8,false,(111503/250000)⟩, ⟨14,9,false,(94899/125000)⟩]
theorem cutCheck5 : refineBox coordinateFactors box4 cutGroup5 = some box5 := by
  decide +kernel

def box6 : Box := [((15619/125000),(433957/1000000)), ((127859/1000000),(441823/1000000)), ((71089/100000),(21803/25000)), ((58141/125000),(425379/500000)), ((465007/1000000),(21803/25000)), ((568783/1000000),(26631/31250)), ((5474/15625),(27013/50000)), ((27229/125000),(80647/200000)), ((213333/1000000),(111503/250000)), ((232333/500000),(94899/125000)), ((862371/1000000),1), ((15619/125000),(464207/1000000)), ((124487/500000),(31657/55000)), ((418809/500000),1)]
def cutGroup6 : List Cut := [⟨15,7,true,(27229/125000)⟩, ⟨16,8,true,(213333/1000000)⟩, ⟨17,4,false,(43607/50000)⟩, ⟨18,0,true,(15619/125000)⟩, ⟨19,11,true,(15619/125000)⟩, ⟨20,2,false,(21803/25000)⟩, ⟨21,4,false,(21803/25000)⟩, ⟨22,3,false,(425379/500000)⟩]
theorem cutCheck6 : refineBox coordinateFactors box5 cutGroup6 = some box6 := by
  decide +kernel

def box7 : Box := [((62501/500000),(433957/1000000)), ((128133/1000000),(441823/1000000)), ((710917/1000000),(21803/25000)), ((58141/125000),(425379/500000)), ((58141/125000),(21803/25000)), ((568783/1000000),(425379/500000)), ((70459/200000),(27013/50000)), ((27229/125000),(80647/200000)), ((213333/1000000),(111503/250000)), ((464843/1000000),(94899/125000)), ((862371/1000000),1), ((15619/125000),(464207/1000000)), ((124487/500000),(31657/55000)), ((167653/200000),1)]
def cutGroup7 : List Cut := [⟨23,5,false,(425379/500000)⟩, ⟨24,1,true,(128133/1000000)⟩, ⟨25,9,true,(464843/1000000)⟩, ⟨26,4,true,(58141/125000)⟩, ⟨27,6,true,(70459/200000)⟩, ⟨0,0,true,(62501/500000)⟩, ⟨2,2,true,(710917/1000000)⟩, ⟨2,13,true,(167653/200000)⟩]
theorem cutCheck7 : refineBox coordinateFactors box6 cutGroup7 = some box7 := by
  decide +kernel

def box8 : Box := [((62501/500000),(432177/1000000)), ((128133/1000000),(55047/125000)), ((710917/1000000),(435929/500000)), ((232683/500000),(425379/500000)), ((58141/125000),(21803/25000)), ((142661/250000),(425379/500000)), ((70459/200000),(27013/50000)), ((27229/125000),(80647/200000)), ((213333/1000000),(111503/250000)), ((464843/1000000),(94899/125000)), ((431353/500000),1), ((62501/500000),(231961/500000)), ((124487/500000),(31657/55000)), ((167653/200000),1)]
def cutGroup8 : List Cut := [⟨3,0,false,(432177/1000000)⟩, ⟨4,3,true,(232683/500000)⟩, ⟨5,11,false,(231961/500000)⟩, ⟨6,11,true,(62501/500000)⟩, ⟨8,1,false,(55047/125000)⟩, ⟨9,5,true,(142661/250000)⟩, ⟨10,2,false,(435929/500000)⟩, ⟨10,10,true,(431353/500000)⟩]
theorem cutCheck8 : refineBox coordinateFactors box7 cutGroup8 = some box8 := by
  decide +kernel

def box9 : Box := [((62501/500000),(432177/1000000)), ((128133/1000000),(55047/125000)), ((710917/1000000),(435929/500000)), ((232683/500000),(425379/500000)), ((465577/1000000),(21803/25000)), ((142661/250000),(425379/500000)), ((70459/200000),(53931/100000)), ((109001/500000),(400321/1000000)), ((53443/250000),(89103/200000)), ((464843/1000000),(378879/500000)), ((431353/500000),1), ((62501/500000),(231961/500000)), ((126661/500000),(31657/55000)), ((167653/200000),1)]
def cutGroup9 : List Cut := [⟨28,4,true,(465577/1000000)⟩, ⟨11,12,true,(126661/500000)⟩, ⟨12,6,false,(53931/100000)⟩, ⟨12,7,false,(400321/1000000)⟩, ⟨13,8,false,(89103/200000)⟩, ⟨14,9,false,(378879/500000)⟩, ⟨15,7,true,(109001/500000)⟩, ⟨16,8,true,(53443/250000)⟩]
theorem cutCheck9 : refineBox coordinateFactors box8 cutGroup9 = some box9 := by
  decide +kernel

def box10 : Box := [((62523/500000),(432177/1000000)), ((64173/500000),(55047/125000)), ((710917/1000000),(435929/500000)), ((232683/500000),(169929/200000)), ((18797/40000),(435929/500000)), ((142661/250000),(169929/200000)), ((70459/200000),(53931/100000)), ((109001/500000),(400321/1000000)), ((53443/250000),(89103/200000)), ((465013/1000000),(378879/500000)), ((431353/500000),1), ((62523/500000),(231961/500000)), ((126661/500000),(31657/55000)), ((167653/200000),1)]
def cutGroup10 : List Cut := [⟨17,4,false,(435929/500000)⟩, ⟨18,0,true,(62523/500000)⟩, ⟨19,11,true,(62523/500000)⟩, ⟨22,3,false,(169929/200000)⟩, ⟨23,4,true,(18797/40000)⟩, ⟨23,5,false,(169929/200000)⟩, ⟨24,1,true,(64173/500000)⟩, ⟨25,9,true,(465013/1000000)⟩]
theorem cutCheck10 : refineBox coordinateFactors box9 cutGroup10 = some box10 := by
  decide +kernel

def cutGroup11 : List Cut := [⟨27,6,true,(353213/1000000)⟩]
theorem cutCheck11 : refineBox coordinateFactors box10 cutGroup11 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : MixedPlacement a h b c e f X) (hbox : BoundsRpmmpmpmp.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state56, e.Holds (areaVars W)) :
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

theorem phaseOne_box (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 1 6)
    (hbox : BoundsRpmmpmpmp.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds false (Bracket.eval W (0,5,7)))
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAEQ : OrientHolds true (Bracket.eval W (0,4,7)))
    (hAPR : OrientHolds false (Bracket.eval W (0,6,8)))
    (hBEP : OrientHolds true (Bracket.eval W (2,4,6)))
    (hBFP : OrientHolds false (Bracket.eval W (2,5,6))) : terminalBox.Holds (coords a h b c e f X) := by
  have hs := signs_hold p hc hbox hEHQ hAFP hAFQ hACP hAEP hAEQ hAPR hBEP hBFP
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
  have hkept7 := retain_endpoints hstate6 retainChecked7
  have hstate7 := replayWithCorners_sound hs hx hr hkept7 checked7
  have hstate8 := replayWithCorners_sound hs hx hr hstate7 checked8
  have hstate9 := replayWithCorners_sound hs hx hr hstate8 checked9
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
  have hkept21 := retain_endpoints hstate20 retainChecked21
  have hstate21 := replayWithCorners_sound hs hx hr hkept21 checked21
  have hstate22 := replayWithCorners_sound hs hx hr hstate21 checked22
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
  have hkept34 := retain_endpoints hstate33 retainChecked34
  have hstate34 := replayWithCorners_sound hs hx hr hkept34 checked34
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
  have hkept48 := retain_endpoints hstate47 retainChecked48
  have hstate48 := replayWithCorners_sound hs hx hr hkept48 checked48
  have hstate49 := replayWithCorners_sound hs hx hr hstate48 checked49
  have hstate50 := replayWithCorners_sound hs hx hr hstate49 checked50
  have hstate51 := replayWithCorners_sound hs hx hr hstate50 checked51
  have hkept52 := retain_endpoints hstate51 retainChecked52
  have hstate52 := replayWithCorners_sound hs hx hr hkept52 checked52
  have hstate53 := replayWithCorners_sound hs hx hr hstate52 checked53
  have hstate54 := replayWithCorners_sound hs hx hr hstate53 checked54
  have hkept55 := retain_endpoints hstate54 retainChecked55
  have hstate55 := replayWithCorners_sound hs hx hr hkept55 checked55
  have hstate56 := replayWithCorners_sound hs hx hr hstate55 checked56
  exact coordinate_bounds p hbox hs hstate56


end Stage0

namespace Stage1

def facts : List SFact := [Bracket.fact (5,2,7) false, Bracket.fact (7,9,0) true, Bracket.fact (6,9,2) true, Bracket.fact (6,8,1) true, Bracket.fact (7,8,9) true, Bracket.fact (6,8,9) true, Bracket.fact (5,7,8) true, Bracket.fact (5,6,8) true, Bracket.fact (4,7,9) false, Bracket.fact (4,6,9) false, Bracket.fact (4,1,6) true, Bracket.fact (3,5,7) true, Bracket.fact (3,5,6) true, Bracket.fact (2,7,8) false, Bracket.fact (2,6,8) false, Bracket.fact (2,4,7) true, Bracket.fact (0,7,8) false, Bracket.fact (0,6,9) true, Bracket.fact (0,3,7) true, Bracket.fact (4,1,7) true, Bracket.fact (0,5,6) false, Bracket.fact (0,5,7) false, Bracket.fact (0,3,6) true, Bracket.fact (0,4,6) false, Bracket.fact (0,4,7) true, Bracket.fact (0,6,8) false, Bracket.fact (2,4,6) true, Bracket.fact (2,5,6) false] ++ base

theorem signs_hold (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 1 6)
    (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds false (Bracket.eval W (0,5,7)))
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAEQ : OrientHolds true (Bracket.eval W (0,4,7)))
    (hAPR : OrientHolds false (Bracket.eval W (0,6,8)))
    (hBEP : OrientHolds true (Bracket.eval W (2,4,6)))
    (hBFP : OrientHolds false (Bracket.eval W (2,5,6))) : AllHold (SFact.Holds W) facts := by
  have hP := p.lower_in_radial_octagon
  have hQ := p.upper_in_radial_octagon
  let tb0 := Bracket.fact (4,1,7) true :: Bracket.fact (0,5,6) false :: Bracket.fact (0,5,7) false :: Bracket.fact (0,3,6) true :: Bracket.fact (0,4,6) false :: Bracket.fact (0,4,7) true :: Bracket.fact (0,6,8) false :: Bracket.fact (2,4,6) true :: Bracket.fact (2,5,6) false :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) true hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) false hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,7) false hAFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,3,6) true hACP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,6) false hAEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,7) true hAEQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,8) false hAPR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,4,6) true hBEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,5,6) false hBFP, base_holds p hc⟩⟩⟩⟩⟩⟩⟩⟩⟩
  have hf0 : SFact.Holds W (Bracket.fact (0,3,7) true) := by
    apply Bracket.fact_intro (0,3,7) true
    have hl := p.domain.abs_clearance (a := 0) (b := 3) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 7 false
            [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((-3616594133/31250000000))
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
            [(-1,[6, 13]), (1,[0, 6]), (1,[7, 12]), (-1,[0, 12])] ((-93474937647/1000000000000))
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
            [(1,[8, 11]), (-1,[0, 8]), (-1,[9, 10]), (1,[0, 10])] ((-14184940541/1000000000000))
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
            [(-1,[9]), (1,[1, 9]), (1,[3, 8]), (-1,[1, 3])] ((-135849386497/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb4 := (Bracket.fact (2,4,7) true) :: tb3
  have ht4 : AllHold (SFact.Holds W) tb4 :=
    List.forall_mem_cons.mpr ⟨hf3,ht3⟩
  have hf4 : SFact.Holds W (Bracket.fact (2,6,8) false) := by
    apply Bracket.fact_intro (2,6,8) false
    have hl := p.domain.abs_clearance (a := 2) (b := 6) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 6 8 true
            [(1,[6, 11]), (-1,[1, 11]), (-1,[7, 10]), (1,[1, 7])] ((3820411511/125000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb5 := (Bracket.fact (2,6,8) false) :: tb4
  have ht5 : AllHold (SFact.Holds W) tb5 :=
    List.forall_mem_cons.mpr ⟨hf4,ht4⟩
  have hf5 : SFact.Holds W (Bracket.fact (2,7,8) false) := by
    apply Bracket.fact_intro (2,7,8) false
    have hl := p.domain.abs_clearance (a := 2) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 7 8 true
            [(1,[8, 11]), (-1,[1, 11]), (-1,[9, 10]), (1,[1, 9])] ((-48501211283/250000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb6 := (Bracket.fact (2,7,8) false) :: tb5
  have ht6 : AllHold (SFact.Holds W) tb6 :=
    List.forall_mem_cons.mpr ⟨hf5,ht5⟩
  have hf6 : SFact.Holds W (Bracket.fact (3,5,6) true) := by
    apply Bracket.fact_intro (3,5,6) true
    have hl := p.domain.abs_clearance (a := 3) (b := 5) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 6 false
            [(-1,[4, 7]), (1,[2, 7]), (1,[6]), (-1,[2])] ((-2347901299/31250000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb7 := (Bracket.fact (3,5,6) true) :: tb6
  have ht7 : AllHold (SFact.Holds W) tb7 :=
    List.forall_mem_cons.mpr ⟨hf6,ht6⟩
  have hf7 : SFact.Holds W (Bracket.fact (3,5,7) true) := by
    apply Bracket.fact_intro (3,5,7) true
    have hl := p.domain.abs_clearance (a := 3) (b := 5) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 7 false
            [(-1,[4, 9]), (1,[2, 9]), (1,[8]), (-1,[2])] ((-1293568501/15625000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb8 := (Bracket.fact (3,5,7) true) :: tb7
  have ht8 : AllHold (SFact.Holds W) tb8 :=
    List.forall_mem_cons.mpr ⟨hf7,ht7⟩
  have hf8 : SFact.Holds W (Bracket.fact (4,1,6) true) := by
    apply Bracket.fact_intro (4,1,6) true
    have hl := p.domain.abs_clearance (a := 4) (b := 1) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 1 6 false
            [(1,[7]), (1,[5, 6]), (-1,[5]), (-1,[3, 6])] ((-5677276091/50000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb9 := (Bracket.fact (4,1,6) true) :: tb8
  have ht9 : AllHold (SFact.Holds W) tb9 :=
    List.forall_mem_cons.mpr ⟨hf8,ht8⟩
  have hf9 : SFact.Holds W (Bracket.fact (4,6,9) false) := by
    apply Bracket.fact_intro (4,6,9) false
    have hl := p.domain.abs_clearance (a := 4) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 6 9 true
            [(1,[6, 13]), (-1,[3, 6]), (-1,[13]), (-1,[7, 12]), (1,[7]), (1,[3, 12])] ((-100837461487/550000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb10 := (Bracket.fact (4,6,9) false) :: tb9
  have ht10 : AllHold (SFact.Holds W) tb10 :=
    List.forall_mem_cons.mpr ⟨hf9,ht9⟩
  have hf10 : SFact.Holds W (Bracket.fact (4,7,9) false) := by
    apply Bracket.fact_intro (4,7,9) false
    have hl := p.domain.abs_clearance (a := 4) (b := 7) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 7 9 true
            [(1,[8, 13]), (-1,[3, 8]), (-1,[13]), (-1,[9, 12]), (1,[9]), (1,[3, 12])] ((11555771761/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb11 := (Bracket.fact (4,7,9) false) :: tb10
  have ht11 : AllHold (SFact.Holds W) tb11 :=
    List.forall_mem_cons.mpr ⟨hf10,ht10⟩
  have hf11 : SFact.Holds W (Bracket.fact (5,6,8) true) := by
    apply Bracket.fact_intro (5,6,8) true
    have hl := p.domain.abs_clearance (a := 5) (b := 6) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 6 8 false
            [(-1,[6, 11]), (1,[6]), (1,[4, 11]), (1,[7, 10]), (-1,[4, 7]), (-1,[10])] ((-21389352631/125000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb12 := (Bracket.fact (5,6,8) true) :: tb11
  have ht12 : AllHold (SFact.Holds W) tb12 :=
    List.forall_mem_cons.mpr ⟨hf11,ht11⟩
  have hf12 : SFact.Holds W (Bracket.fact (5,7,8) true) := by
    apply Bracket.fact_intro (5,7,8) true
    have hl := p.domain.abs_clearance (a := 5) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 7 8 false
            [(-1,[8, 11]), (1,[8]), (1,[4, 11]), (1,[9, 10]), (-1,[4, 9]), (-1,[10])] ((-54116859491/500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb13 := (Bracket.fact (5,7,8) true) :: tb12
  have ht13 : AllHold (SFact.Holds W) tb13 :=
    List.forall_mem_cons.mpr ⟨hf12,ht12⟩
  have hf13 : SFact.Holds W (Bracket.fact (6,8,9) true) := by
    apply Bracket.fact_intro (6,8,9) true
    have hl := p.domain.abs_clearance (a := 6) (b := 8) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 6 8 9 false
            [(-1,[10, 13]), (1,[7, 10]), (1,[6, 13]), (1,[11, 12]), (-1,[6, 11]), (-1,[7, 12])] ((-15725997781/250000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb14 := (Bracket.fact (6,8,9) true) :: tb13
  have ht14 : AllHold (SFact.Holds W) tb14 :=
    List.forall_mem_cons.mpr ⟨hf13,ht13⟩
  have hf14 : SFact.Holds W (Bracket.fact (7,8,9) true) := by
    apply Bracket.fact_intro (7,8,9) true
    have hl := p.domain.abs_clearance (a := 7) (b := 8) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 7 8 9 false
            [(-1,[10, 13]), (1,[9, 10]), (1,[8, 13]), (1,[11, 12]), (-1,[8, 11]), (-1,[9, 12])] ((88016021579/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb15 := (Bracket.fact (7,8,9) true) :: tb14
  have ht15 : AllHold (SFact.Holds W) tb15 :=
    List.forall_mem_cons.mpr ⟨hf14,ht14⟩
  let tb18 := (Bracket.fact (7,9,0) true) :: (Bracket.fact (6,9,2) true) :: (Bracket.fact (6,8,1) true) :: tb15
  have ht18 : AllHold (SFact.Holds W) tb18 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨7, .hull 4, .central false, .hull 3, false, true⟩, ⟨1, .hull 5, .central false, .hull 4, false, true⟩, ⟨0, .hull 6, .central true, .hull 5, false, true⟩]) ht15 (by rfl)
  have hf18 : SFact.Holds W (Bracket.fact (5,2,7) false) := by
    have hp : InTriangle (W 6) (W 5) (W 2) (W 4) := ⟨Bracket.read_sound (b := (5,2,6)) (sg := true) ht18 (by decide), Bracket.read_sound (b := (2,4,6)) (sg := true) ht18 (by decide), Bracket.read_sound (b := (4,5,6)) (sg := true) ht18 (by decide)⟩
    have hout : ¬ InTriangle (W 7) (W 5) (W 2) (W 4) := by
      intro hq
      have hc := p.two_triangle_cost (i := 5) (j := 1) (k := 4) (by decide) (by decide) (by decide) hp hq
      have hcap := p.long_triangle_caps.2.1
      rw [← sarea_cycle (V 5) (V 1) (V 4)] at hc
      exact (hcap.trans (by norm_num : (69/100:ℝ) < 347/500)).not_ge hc
    have h := negative_of_triangle_outside hout
      (p.actual_noncollinear 5 2 7 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (2,4,7)) (sg := true) ht18 (by decide)) (Bracket.read_sound (b := (4,5,7)) (sg := true) ht18 (by decide))
    apply Bracket.fact_intro (5,2,7) false
    exact h
  let tb19 := (Bracket.fact (5,2,7) false) :: tb18
  have ht19 : AllHold (SFact.Holds W) tb19 :=
    List.forall_mem_cons.mpr ⟨hf18,ht18⟩
  exact ht19

def seeds : List Endpoint := [⟨189, false, (18860437943/27500000000)⟩, ⟨149, false, (13473682823/27500000000)⟩, ⟨146, false, (631643/1000000)⟩, ⟨145, false, (130285866631/250000000000)⟩, ⟨369, false, (1248654549481/2750000000000)⟩, ⟨139, false, (69/100)⟩, ⟨124, false, (169929/200000)⟩, ⟨245, false, (69/100)⟩, ⟨239, false, (92939/125000)⟩, ⟨236, false, (37205433419/125000000000)⟩, ⟨123, false, (15793031331/25000000000)⟩, ⟨89, false, (437477/500000)⟩, ⟨69, false, (112080910477/250000000000)⟩, ⟨18, false, (724599/1000000)⟩, ⟨58, false, (437477/500000)⟩, ⟨56, false, (1540508779/3125000000)⟩, ⟨48, false, (724599/1000000)⟩, ⟨14, false, (724599/1000000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (2295727083563/2750000000000)⟩, ⟨13, false, (315873717471/500000000000)⟩, ⟨35, false, (435929/500000)⟩, ⟨34, false, (99518726943/125000000000)⟩, ⟨23, false, (40166098203/125000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨169, true, (279/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨569, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨156, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨456, true, (63422160479/500000000000)⟩, ⟨145, true, (30071/200000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨139, true, (279/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (3163495951/6250000000)⟩, ⟨349, true, (122646907629/500000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (119714133369/250000000000)⟩, ⟨345, true, (64071/500000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨125, true, (80816501719/250000000000)⟩, ⟨247, true, (279/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (279/1000)⟩, ⟨89, true, (347/500)⟩, ⟨78, true, (279/1000)⟩, ⟨69, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨59, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨56, true, (279/1000)⟩, ⟨48, true, (279/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨39, true, (347/500)⟩, ⟨38, true, (26266767891/250000000000)⟩, ⟨37, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : MixedPlacement a h b c e f X) (hbox : Stage0.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (1,8,9) true (18860437943/27500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 1 8 9 true
              [(1,[10, 13]), (-1,[5, 10]), (-1,[11, 12]), (1,[5, 12])] ((18860437943/27500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,1,9) false (13473682823/27500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 1 9 false
              [(1,[13]), (1,[5, 12]), (-1,[5]), (-1,[3, 12])] ((13473682823/27500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,1,6) true (631643/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 1 6 true
              [(-1,[7]), (-1,[5, 6]), (1,[5]), (1,[3, 6])] ((631643/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,5,1) true (130285866631/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 5 1 true
              [(1,[4, 5]), (-1,[3, 4]), (-1,[5]), (1,[])] ((130285866631/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,6,9) false (1248654549481/2750000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 6 9 false
              [(-1,[6, 13]), (1,[2, 13]), (1,[7, 12]), (-1,[2, 7])] ((1248654549481/2750000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,1,9) false (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.2.2.2.2.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cap_seed hs (2,4,1) true (169929/200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 1 true
              [(1,[5]), (-1,[1, 5]), (1,[1, 3])] ((169929/200000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,5) true (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cap_seed hs (2,3,9) true (92939/125000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 3 9 true
              [(1,[2, 13]), (-1,[1, 13])] ((92939/125000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,6) true (37205433419/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 3 6 true
              [(1,[2, 7]), (-1,[1, 7])] ((37205433419/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,1) true (15793031331/25000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 3 1 true
              [(1,[2, 5]), (-1,[1, 5])] ((15793031331/25000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,8,9) true (437477/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 8 9 true
              [(1,[10, 13]), (-1,[0, 10]), (-1,[11, 12]), (1,[0, 12])] ((437477/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,6,9) true (112080910477/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 6 9 true
              [(1,[6, 13]), (-1,[0, 6]), (-1,[7, 12]), (1,[0, 12])] ((112080910477/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,1,8) false (724599/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 1 8 false
              [(1,[5, 10]), (-1,[0, 10])] ((724599/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,8) false (437477/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 5 8 false
              [(-1,[4, 11]), (1,[0, 4]), (1,[10]), (-1,[0, 10])] ((437477/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,6) false (1540508779/3125000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 5 6 false
              [(-1,[4, 7]), (1,[0, 4]), (1,[6]), (-1,[0, 6])] ((1540508779/3125000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,8) false (724599/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 4 8 false
              [(-1,[11]), (1,[0]), (1,[3, 10]), (-1,[0, 10])] ((724599/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,1) true (724599/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 4 1 true
              [(1,[5]), (-1,[0])] ((724599/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,5) true (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cap_seed hs (0,3,9) true (2295727083563/2750000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 9 true
              [(1,[2, 13]), (-1,[0, 2]), (1,[0, 12])] ((2295727083563/2750000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,1) true (315873717471/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 1 true
              [(1,[2, 5]), (-1,[0, 2])] ((315873717471/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,5) true (435929/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 5 true
              [(1,[2]), (-1,[0, 2]), (1,[0, 4])] ((435929/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,4) true (99518726943/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 4 true
              [(1,[2, 3]), (-1,[0, 2]), (1,[0])] ((99518726943/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,3) true (40166098203/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 3 true
              [(-1,[0, 1]), (1,[0, 2])] ((40166098203/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cost_seed p.domain hs (6,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (6,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,6) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (4,5,6) true (63422160479/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 5 6 false
              [(-1,[4, 7]), (1,[3, 4]), (1,[7]), (1,[6]), (-1,[]), (-1,[3, 6])] ((-63422160479/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (4,5,1) true (30071/200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 5 1 false
              [(-1,[4, 5]), (1,[3, 4]), (1,[5]), (-1,[])] ((-30071/200000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,5,1) true (3163495951/6250000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 1 false
              [(-1,[4, 5]), (1,[2, 5]), (-1,[2])] ((-3163495951/6250000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,4,9) true (122646907629/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 9 false
              [(-1,[13]), (1,[2, 13]), (1,[3, 12]), (-1,[2, 3])] ((-122646907629/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,4,1) true (119714133369/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 1 false
              [(-1,[5]), (1,[2, 5]), (-1,[2, 3])] ((-119714133369/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,4,5) true (64071/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 5 false
              [(-1,[]), (1,[2]), (1,[3, 4]), (-1,[2, 3])] ((-64071/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,5,1) true (80816501719/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 5 1 false
              [(-1,[4, 5]), (1,[1, 5]), (-1,[1])] ((-80816501719/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,4,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,1) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,8,9) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,7,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,8) false [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,6) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,9) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,3,8) true (26266767891/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 8 false
              [(-1,[2, 11]), (1,[0, 2]), (-1,[0, 10])] ((-26266767891/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,3,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,1) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,5) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
def rel : Relation := Relation.plucker ⟨0,3,5,1,9⟩
def clause : Clause := [[(-1,[35, 19]), (-1,[13, 59]), (1,[39, 15])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.plucker ⟨0,3,5,6,8⟩
def clause : Clause := [[(-1,[35, 68]), (1,[36, 58]), (-1,[38, 56])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨0,3,5,7,9⟩
def clause : Clause := [[(1,[35, 79]), (-1,[37, 59]), (-1,[39, 57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨2,4,5,1,6⟩
def clause : Clause := [[(1,[245, 126]), (-1,[124, 256]), (-1,[246, 125])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨3,0,4,5,8⟩
def clause : Clause := [[(1,[34, 358]), (-1,[35, 348]), (-1,[38, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨3,0,4,8,9⟩
def clause : Clause := [[(1,[34, 389]), (-1,[38, 349]), (-1,[39, 348])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨3,0,1,6,9⟩
def clause : Clause := [[(1,[13, 369]), (-1,[36, 139]), (-1,[39, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨3,5,1,6,8⟩
def clause : Clause := [[(-1,[135, 368]), (1,[356, 138]), (-1,[358, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨5,2,4,1,9⟩
def clause : Clause := [[(-1,[245, 159]), (-1,[125, 459]), (1,[259, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.plucker ⟨5,3,4,1,9⟩
def clause : Clause := [[(-1,[345, 159]), (-1,[135, 459]), (1,[359, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.plucker ⟨1,2,4,6,7⟩
def clause : Clause := [[(-1,[124, 167]), (-1,[126, 147]), (1,[127, 146])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.plucker ⟨6,0,3,1,9⟩
def clause : Clause := [[(-1,[36, 169]), (1,[16, 369]), (-1,[69, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.plucker ⟨8,0,3,4,5⟩
def clause : Clause := [[(-1,[38, 458]), (1,[48, 358]), (-1,[58, 348])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.plucker ⟨9,0,3,5,1⟩
def clause : Clause := [[(-1,[39, 159]), (1,[59, 139]), (-1,[19, 359])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.six 0 5 3 6 8 9
def clause : Clause := [[(-1,[368, 59]), (1,[689, 35]), (-1,[389, 56]), (-1,[369, 58])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.six 0 5 1 6 7 9
def clause : Clause := [[(-1,[167, 59]), (-1,[679, 15]), (1,[179, 56]), (-1,[169, 57])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.six 0 5 6 7 8 9
def clause : Clause := [[(-1,[678, 59]), (1,[789, 56]), (-1,[689, 57]), (-1,[679, 58])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.six 0 8 3 5 1 6
def clause : Clause := [[(-1,[135, 68]), (-1,[156, 38]), (-1,[136, 58]), (1,[356, 18])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.six 0 8 3 1 6 9
def clause : Clause := [[(-1,[136, 89]), (-1,[169, 38]), (1,[369, 18]), (-1,[139, 68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.six 3 1 0 4 6 8
def clause : Clause := [[(-1,[46, 138]), (1,[468, 13]), (-1,[68, 134]), (-1,[48, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.six 3 1 0 6 8 9
def clause : Clause := [[(-1,[68, 139]), (1,[689, 13]), (-1,[89, 136]), (-1,[69, 138])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.six 3 1 2 4 5 6
def clause : Clause := [[(-1,[245, 136]), (1,[456, 123]), (-1,[256, 134]), (-1,[246, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.six 3 1 2 4 6 7
def clause : Clause := [[(-1,[246, 137]), (1,[467, 123]), (-1,[267, 134]), (-1,[247, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.six 3 1 5 6 7 9
def clause : Clause := [[(1,[567, 139]), (-1,[679, 135]), (-1,[579, 136]), (-1,[569, 137])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.six 5 7 0 1 6 9
def clause : Clause := [[(-1,[16, 579]), (-1,[169, 57]), (1,[69, 157]), (-1,[19, 567])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.six 6 7 0 3 5 9
def clause : Clause := [[(-1,[35, 679]), (-1,[359, 67]), (-1,[59, 367]), (1,[39, 567])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.six 6 7 0 3 8 9
def clause : Clause := [[(-1,[38, 679]), (-1,[389, 67]), (-1,[89, 367]), (1,[39, 678])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.six 6 9 0 3 5 7
def clause : Clause := [[(-1,[35, 679]), (1,[357, 69]), (-1,[57, 369]), (-1,[37, 569])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.six 6 9 0 5 7 8
def clause : Clause := [[(-1,[57, 689]), (1,[578, 69]), (-1,[78, 569]), (-1,[58, 679])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.affine (0,3,5,7)
def clause : Clause := [[(1,[35]), (-1,[57]), (-1,[37]), (-1,[357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.affine (0,3,1,6)
def clause : Clause := [[(1,[13]), (-1,[16]), (-1,[36]), (-1,[136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.affine (0,3,6,7)
def clause : Clause := [[(-1,[36]), (-1,[67]), (1,[37]), (-1,[367])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.affine (0,4,6,8)
def clause : Clause := [[(-1,[46]), (-1,[68]), (1,[48]), (-1,[468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.affine (0,5,6,7)
def clause : Clause := [[(1,[56]), (-1,[67]), (-1,[57]), (-1,[567])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.affine (0,6,7,8)
def clause : Clause := [[(-1,[67]), (1,[78]), (-1,[68]), (-1,[678])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.affine (0,6,7,9)
def clause : Clause := [[(-1,[67]), (-1,[79]), (1,[69]), (-1,[679])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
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
def rel : Relation := Relation.affine (5,1,6,7)
def clause : Clause := [[(1,[156]), (-1,[567]), (-1,[157]), (-1,[167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C40

namespace C41
def rel : Relation := Relation.affine (1,6,7,9)
def clause : Clause := [[(-1,[167]), (-1,[179]), (1,[169]), (-1,[679])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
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
def terms : SignedPoly := [((-10137/20000),[]), (1,[(0,8,9)]), (1,[(8,6,7)]), (1,[(9,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C44

namespace C45
def rel : Relation := Relation.fan (0,3,5) 7
def clause : Clause := [[(1,[35]), (-1,[37]), (-1,[357]), (-1,[57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C45

namespace C46
def rel : Relation := Relation.fan (0,3,1) 6
def clause : Clause := [[(1,[13]), (-1,[36]), (-1,[136]), (-1,[16])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C46

namespace C47
def rel : Relation := Relation.fan (0,3,7) 6
def clause : Clause := [[(1,[37]), (-1,[36]), (-1,[367]), (-1,[67])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C47

namespace C48
def rel : Relation := Relation.fan (0,4,8) 6
def clause : Clause := [[(1,[48]), (-1,[46]), (-1,[468]), (-1,[68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C48

namespace C49
def rel : Relation := Relation.fan (0,6,9) 7
def clause : Clause := [[(1,[69]), (-1,[67]), (-1,[679]), (-1,[79])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C49

namespace C50
def rel : Relation := Relation.fan (2,3,7) 6
def clause : Clause := [[(1,[237]), (-1,[236]), (-1,[367]), (-1,[267])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C50

namespace C51
def rel : Relation := Relation.fan (2,5,1) 7
def clause : Clause := [[(1,[125]), (-1,[257]), (-1,[157]), (-1,[127])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C51

namespace C52
def rel : Relation := Relation.fan (3,1,9) 7
def clause : Clause := [[(1,[139]), (-1,[137]), (-1,[179]), (-1,[379])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C52

namespace C53
def rel : Relation := Relation.fan (1,6,9) 7
def clause : Clause := [[(1,[169]), (-1,[167]), (-1,[679]), (-1,[179])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C53

namespace C54
def rel : Relation := Relation.plucker ⟨0,3,6,8,9⟩
def clause : Clause := [[(1,[36, 89]), (-1,[38, 69]), (-1,[39, 68])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C54

namespace C55
def rel : Relation := Relation.plucker ⟨5,0,4,8,9⟩
def clause : Clause := [[(1,[45, 589]), (-1,[58, 459]), (-1,[59, 458])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C55

namespace C56
def rel : Relation := Relation.plucker ⟨8,0,4,5,9⟩
def clause : Clause := [[(-1,[48, 589]), (1,[58, 489]), (-1,[89, 458])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C56

namespace C57
def rel : Relation := Relation.plucker ⟨9,0,5,1,8⟩
def clause : Clause := [[(1,[59, 189]), (-1,[19, 589]), (-1,[89, 159])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C57

namespace C58
def rel : Relation := Relation.plucker ⟨9,3,4,5,1⟩
def clause : Clause := [[(-1,[349, 159]), (1,[359, 149]), (-1,[139, 459])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C58

namespace C59
def rel : Relation := Relation.six 3 1 0 6 7 9
def clause : Clause := [[(1,[67, 139]), (-1,[679, 13]), (-1,[79, 136]), (-1,[69, 137])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C59

namespace C60
def rel : Relation := Relation.affine (2,5,1,7)
def clause : Clause := [[(1,[125]), (-1,[127]), (-1,[257]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C60

namespace C61
def rel : Relation := Relation.six 0 8 3 5 6 7
def clause : Clause := [[(1,[356, 78]), (-1,[567, 38]), (-1,[367, 58]), (-1,[357, 68])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C61

namespace C62
def rel : Relation := Relation.fan (2,3,1) 6
def clause : Clause := [[(1,[123]), (-1,[236]), (-1,[136]), (-1,[126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C62

namespace C63
def rel : Relation := Relation.affine (2,3,5,6)
def clause : Clause := [[(1,[235]), (-1,[256]), (-1,[236]), (-1,[356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C63

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause, C63.clause]
theorem clauses_hold (p : MixedPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel true (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel true (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel true (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel true (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel true (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel false (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel true (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel false (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel true (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel true (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel true (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel true (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel false (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel true (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel false (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel true (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel true (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel false (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel true (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel false (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel false (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel false (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel false (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel false (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel true (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel true (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel false (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel true (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel true (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel false (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel false (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel true (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel true (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel false (by decide) (by decide +kernel)),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel true (by decide) (by decide +kernel)),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel false (by decide) (by decide +kernel)),
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel false (by decide) (by decide +kernel)),
    (by rw [← C37.index_eq]; exact equation_clause hs C37.rel false (by decide) (by decide +kernel)),
    (by rw [← C38.index_eq]; exact equation_clause hs C38.rel true (by decide) (by decide +kernel)),
    (by rw [← C39.index_eq]; exact equation_clause hs C39.rel false (by decide) (by decide +kernel)),
    (by rw [← C40.index_eq]; exact equation_clause hs C40.rel true (by decide) (by decide +kernel)),
    (by rw [← C41.index_eq]; exact equation_clause hs C41.rel false (by decide) (by decide +kernel)),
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
      have hS := p.triangle_spread (i := 0) (j := 3) (k := 6) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 0) (b := 8) (c := 9) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 0) (b := 8) (c := 9) (x := 7) hs (by decide +kernel)) (Or.inl ⟨Bracket.read_sound (b := (6,7,0)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,8)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,9)) (sg := false) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 8)|+|sarea (W 6) (W 7) (W 9)| ≤ sarea (W 0) (W 8) (W 9) at hS
      have hb : sarea (W 6) (W 7) (W 8) < 0 := Bracket.read_sound (b := (6,7,8)) (sg := false) hs (by decide +kernel)
      have hc : sarea (W 6) (W 7) (W 9) < 0 := Bracket.read_sound (b := (6,7,9)) (sg := false) hs (by decide +kernel)
      rw [abs_of_neg hb,abs_of_neg hc] at hS
      norm_num [C44.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 8) (W 6) (W 7),sarea_cycle (W 9) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    (by rw [← C45.index_eq]; exact equation_clause hs C45.rel true (by decide) (by decide +kernel)),
    (by rw [← C46.index_eq]; exact equation_clause hs C46.rel true (by decide) (by decide +kernel)),
    (by rw [← C47.index_eq]; exact equation_clause hs C47.rel true (by decide) (by decide +kernel)),
    (by rw [← C48.index_eq]; exact equation_clause hs C48.rel false (by decide) (by decide +kernel)),
    (by rw [← C49.index_eq]; exact equation_clause hs C49.rel true (by decide) (by decide +kernel)),
    (by rw [← C50.index_eq]; exact equation_clause hs C50.rel true (by decide) (by decide +kernel)),
    (by rw [← C51.index_eq]; exact equation_clause hs C51.rel true (by decide) (by decide +kernel)),
    (by rw [← C52.index_eq]; exact equation_clause hs C52.rel false (by decide) (by decide +kernel)),
    (by rw [← C53.index_eq]; exact equation_clause hs C53.rel true (by decide) (by decide +kernel)),
    (by rw [← C54.index_eq]; exact equation_clause hs C54.rel true (by decide) (by decide +kernel)),
    (by rw [← C55.index_eq]; exact equation_clause hs C55.rel false (by decide) (by decide +kernel)),
    (by rw [← C56.index_eq]; exact equation_clause hs C56.rel true (by decide) (by decide +kernel)),
    (by rw [← C57.index_eq]; exact equation_clause hs C57.rel true (by decide) (by decide +kernel)),
    (by rw [← C58.index_eq]; exact equation_clause hs C58.rel true (by decide) (by decide +kernel)),
    (by rw [← C59.index_eq]; exact equation_clause hs C59.rel false (by decide) (by decide +kernel)),
    (by rw [← C60.index_eq]; exact equation_clause hs C60.rel true (by decide) (by decide +kernel)),
    (by rw [← C61.index_eq]; exact equation_clause hs C61.rel true (by decide) (by decide +kernel)),
    (by rw [← C62.index_eq]; exact equation_clause hs C62.rel true (by decide) (by decide +kernel)),
    (by rw [← C63.index_eq]; exact equation_clause hs C63.rel true (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [21, 73, 66], ⟨356, false, (249929/500000)⟩⟩, ⟨.polynomial 1, [53, 50, 36], ⟨245, true, (78211/250000)⟩⟩, ⟨.polynomial 2, [77, 63, 76, 65, 21], ⟨15, true, (54197/500000)⟩⟩, ⟨.polynomial 3, [78, 62, 74, 69, 17], ⟨36, true, (107269/1000000)⟩⟩, ⟨.polynomial 4, [76, 67, 74, 69, 25], ⟨79, true, (25947/250000)⟩⟩, ⟨.polynomial 5, [58, 54, 57, 55, 12], ⟨126, true, (137109/1000000)⟩⟩, ⟨.polynomial 6, [81, 50, 77, 52, 28], ⟨358, true, (48989/500000)⟩⟩, ⟨.polynomial 7, [78, 50, 77, 51, 29], ⟨389, true, (56719/500000)⟩⟩]
def state0 : List Endpoint := [⟨389, true, (56719/500000)⟩, ⟨358, true, (48989/500000)⟩, ⟨126, true, (137109/1000000)⟩, ⟨79, true, (25947/250000)⟩, ⟨36, true, (107269/1000000)⟩, ⟨15, true, (54197/500000)⟩, ⟨245, true, (78211/250000)⟩, ⟨356, false, (249929/500000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [4, 47, 78, 49, 28], ⟨369, true, (149537/1000000)⟩⟩, ⟨.polynomial 9, [51, 46, 2, 50, 8], ⟨138, true, (112401/1000000)⟩⟩, ⟨.polynomial 10, [8, 40, 60, 43, 13], ⟨259, true, (28379/250000)⟩⟩, ⟨.polynomial 11, [57, 41, 53, 44, 14], ⟨359, true, (113193/1000000)⟩⟩, ⟨.polynomial 12, [65, 39, 6, 44, 14], ⟨127, true, (1912/15625)⟩⟩, ⟨.polynomial 13, [9, 39, 71, 54, 17], ⟨16, true, (123057/1000000)⟩⟩, ⟨.polynomial 14, [85, 48, 78, 58, 30], ⟨358, true, (102557/1000000)⟩⟩, ⟨.polynomial 15, [85, 45, 76, 3, 20], ⟨59, true, (21759/200000)⟩⟩]
def state1 : List Endpoint := [⟨59, true, (21759/200000)⟩, ⟨358, true, (102557/1000000)⟩, ⟨16, true, (123057/1000000)⟩, ⟨127, true, (1912/15625)⟩, ⟨359, true, (113193/1000000)⟩, ⟨259, true, (28379/250000)⟩, ⟨138, true, (112401/1000000)⟩, ⟨369, true, (149537/1000000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 16, [53, 0, 8, 82, 7, 80, 37], ⟨689, true, (166937/1000000)⟩⟩, ⟨.polynomial 17, [44, 1, 41, 14, 43, 82, 32], ⟨179, true, (11701/125000)⟩⟩, ⟨.polynomial 18, [43, 2, 1, 83, 42, 82, 33], ⟨789, true, (5717/31250)⟩⟩, ⟨.polynomial 19, [61, 78, 50, 90, 60, 83, 32], ⟨356, true, (194491/1000000)⟩⟩, ⟨.polynomial 20, [61, 76, 46, 91, 59, 79, 33], ⟨369, true, (20667/125000)⟩⟩, ⟨.polynomial 21, [90, 11, 80, 66, 88, 62, 41], ⟨468, true, (128111/1000000)⟩⟩, ⟨.polynomial 22, [81, 61, 78, 63, 80, 12, 42], ⟨689, true, (1543/8000)⟩⟩, ⟨.polynomial 23, [21, 64, 72, 68, 75, 65, 33], ⟨456, true, (95533/500000)⟩⟩]
def state2 : List Endpoint := [⟨456, true, (95533/500000)⟩, ⟨689, true, (1543/8000)⟩, ⟨468, true, (128111/1000000)⟩, ⟨369, true, (20667/125000)⟩, ⟨356, true, (194491/1000000)⟩, ⟨789, true, (5717/31250)⟩, ⟨179, true, (11701/125000)⟩, ⟨689, true, (166937/1000000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 24, [76, 64, 71, 69, 75, 65, 34], ⟨467, true, (6263/50000)⟩⟩, ⟨.polynomial 25, [49, 67, 53, 66, 54, 65, 30], ⟨567, true, (93291/1000000)⟩⟩, ⟨.polynomial 26, [12, 54, 52, 91, 87, 0, 38], ⟨157, true, (51377/500000)⟩⟩, ⟨.polynomial 27, [102, 51, 15, 87, 11, 65, 46], ⟨567, true, (102043/1000000)⟩⟩, ⟨.polynomial 28, [99, 52, 20, 88, 84, 66, 47], ⟨678, true, (20331/200000)⟩⟩, ⟨.polynomial 29, [104, 53, 94, 8, 101, 58, 41], ⟨357, true, (47227/200000)⟩⟩, ⟨.polynomial 30, [95, 7, 87, 59, 94, 54, 42], ⟨578, true, (30231/125000)⟩⟩, ⟨.polynomial 31, [52, 96, 1], ⟨37, false, (542723/1000000)⟩⟩]
def state3 : List Endpoint := [⟨37, false, (542723/1000000)⟩, ⟨578, true, (30231/125000)⟩, ⟨357, true, (47227/200000)⟩, ⟨678, true, (20331/200000)⟩, ⟨567, true, (102043/1000000)⟩, ⟨157, true, (51377/500000)⟩, ⟨567, true, (93291/1000000)⟩, ⟨467, true, (6263/50000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def kept4 : List Endpoint := [⟨37, false, (542723/1000000)⟩, ⟨578, true, (30231/125000)⟩, ⟨357, true, (47227/200000)⟩, ⟨678, true, (20331/200000)⟩, ⟨567, true, (102043/1000000)⟩, ⟨157, true, (51377/500000)⟩, ⟨467, true, (6263/50000)⟩, ⟨456, true, (95533/500000)⟩, ⟨468, true, (128111/1000000)⟩, ⟨369, true, (20667/125000)⟩, ⟨356, true, (194491/1000000)⟩, ⟨789, true, (5717/31250)⟩, ⟨179, true, (11701/125000)⟩, ⟨59, true, (21759/200000)⟩, ⟨358, true, (102557/1000000)⟩, ⟨16, true, (123057/1000000)⟩, ⟨127, true, (1912/15625)⟩, ⟨359, true, (113193/1000000)⟩, ⟨259, true, (28379/250000)⟩, ⟨389, true, (56719/500000)⟩, ⟨126, true, (137109/1000000)⟩, ⟨79, true, (25947/250000)⟩, ⟨36, true, (107269/1000000)⟩, ⟨189, false, (18860437943/27500000000)⟩, ⟨149, false, (13473682823/27500000000)⟩, ⟨145, false, (130285866631/250000000000)⟩, ⟨139, false, (69/100)⟩, ⟨124, false, (169929/200000)⟩, ⟨245, false, (69/100)⟩, ⟨239, false, (92939/125000)⟩, ⟨236, false, (37205433419/125000000000)⟩, ⟨123, false, (15793031331/25000000000)⟩, ⟨89, false, (437477/500000)⟩, ⟨69, false, (112080910477/250000000000)⟩, ⟨18, false, (724599/1000000)⟩, ⟨58, false, (437477/500000)⟩, ⟨56, false, (1540508779/3125000000)⟩, ⟨48, false, (724599/1000000)⟩, ⟨14, false, (724599/1000000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (2295727083563/2750000000000)⟩, ⟨35, false, (435929/500000)⟩, ⟨23, false, (40166098203/125000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (30071/200000)⟩, ⟨367, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (3163495951/6250000000)⟩, ⟨349, true, (122646907629/500000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (119714133369/250000000000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (279/1000)⟩, ⟨89, true, (347/500)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨39, true, (347/500)⟩, ⟨38, true, (26266767891/250000000000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked4 : references state3 [0, 1, 2, 3, 4, 5, 7, 8, 10, 11, 12, 13, 14, 16, 17, 18, 19, 20, 21, 24, 26, 27, 28, 32, 33, 35, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 53, 55, 56, 59, 62, 64, 65, 66, 68, 70, 72, 73, 74, 75, 76, 77, 79, 80, 81, 84, 85, 86, 87, 88, 91, 92, 93, 94, 96, 97, 100, 101, 102, 103, 107, 108, 109] = some kept4 := by decide +kernel

def steps4 : List Step := [⟨.polynomial 32, [22, 15, 52], ⟨13, true, (161663/500000)⟩⟩, ⟨.polynomial 33, [23, 67, 51], ⟨37, true, (293269/1000000)⟩⟩, ⟨.polynomial 34, [74, 67, 10], ⟨48, true, (314111/1000000)⟩⟩, ⟨.polynomial 35, [73, 69, 7], ⟨56, true, (288043/1000000)⟩⟩, ⟨.polynomial 36, [70, 69, 7], ⟨78, true, (57531/200000)⟩⟩, ⟨.polynomial 37, [71, 26, 48], ⟨69, true, (72447/250000)⟩⟩, ⟨.polynomial 38, [66, 65, 13], ⟨245, true, (188533/500000)⟩⟩, ⟨.polynomial 39, [67, 64, 13], ⟨247, true, (15563/50000)⟩⟩]
def state4 : List Endpoint := [⟨247, true, (15563/50000)⟩, ⟨245, true, (188533/500000)⟩, ⟨69, true, (72447/250000)⟩, ⟨78, true, (57531/200000)⟩, ⟨56, true, (288043/1000000)⟩, ⟨48, true, (314111/1000000)⟩, ⟨37, true, (293269/1000000)⟩, ⟨13, true, (161663/500000)⟩] ++ kept4
theorem checked4 : replayWithCorners facts clauses kept4 steps4 = some state4 := by
  decide +kernel

def steps5 : List Step := [⟨.polynomial 40, [13, 12, 52], ⟨156, true, (297797/1000000)⟩⟩, ⟨.polynomial 41, [53, 21, 52], ⟨169, true, (34951/125000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 0,8, true⟩, [51, 12, 80, 8, 84, 45], ⟨78, false, (533443/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 0,9, true⟩, [52, 13, 81, 9, 84, 24], ⟨79, true, (110623/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 4,8, true⟩, [53, 14, 82, 10, 9, 67, 60], ⟨478, true, (30577/200000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 4,8, true⟩, [13, 63, 79, 35, 10, 68, 0], ⟨468, true, (5709/40000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 5,8, true⟩, [14, 64, 80, 36, 83, 28, 15], ⟨568, true, (57859/250000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 8,9, false⟩, [15, 65, 81, 37, 79, 34, 26], ⟨689, true, (226659/1000000)⟩⟩]
def state5 : List Endpoint := [⟨689, true, (226659/1000000)⟩, ⟨568, true, (57859/250000)⟩, ⟨468, true, (5709/40000)⟩, ⟨478, true, (30577/200000)⟩, ⟨79, true, (110623/1000000)⟩, ⟨78, false, (533443/1000000)⟩, ⟨169, true, (34951/125000)⟩, ⟨156, true, (297797/1000000)⟩] ++ state4
theorem checked5 : replayWithCorners facts clauses state4 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.barycentric ⟨(0,4,1), 7, 5,9, false⟩, [54, 62, 84, 87, 29, 63, 61], ⟨579, true, (95027/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 1,9, true⟩, [53, 21, 83, 87, 84, 62, 7], ⟨179, true, (32051/250000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 3,9, true⟩, [53, 3, 83, 14, 58, 35, 37], ⟨369, false, (210937/500000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 2,3, true⟩, [52, 62, 7, 85, 61, 49, 48], ⟨237, false, (272959/500000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 3,5, false⟩, [53, 63, 8, 86, 95, 30, 37], ⟨357, true, (50747/200000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 3,9, false⟩, [54, 64, 9, 87, 94, 30], ⟨379, true, (184759/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 2,3, false⟩, [11, 25, 87, 88, 99, 85, 84], ⟨236, true, (125427/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 0,3, false⟩, [55, 7, 17, 88, 97, 96], ⟨36, true, (27141/250000)⟩⟩]
def state6 : List Endpoint := [⟨36, true, (27141/250000)⟩, ⟨236, true, (125427/1000000)⟩, ⟨379, true, (184759/1000000)⟩, ⟨357, true, (50747/200000)⟩, ⟨237, false, (272959/500000)⟩, ⟨369, false, (210937/500000)⟩, ⟨179, true, (32051/250000)⟩, ⟨579, true, (95027/1000000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.barycentric ⟨(2,3,7), 6, 0,1, true⟩, [4, 74, 81, 1, 100, 23, 92], ⟨16, true, (132237/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,7), 6, 5,9, false⟩, [5, 75, 82, 2, 43, 42, 8], ⟨569, true, (101271/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 4,1, true⟩, [54, 33, 85, 86, 53, 75], ⟨146, false, (300173/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 5,9, false⟩, [54, 73, 43, 19, 45, 74, 72], ⟨579, true, (19049/200000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 2,1, true⟩, [1, 72, 34, 74, 89, 48], ⟨127, true, (128747/1000000)⟩⟩, ⟨.polynomial 42, [79, 33], ⟨35, true, (701893/1000000)⟩⟩, ⟨.polynomial 43, [34, 33], ⟨58, true, (177637/250000)⟩⟩, ⟨.polynomial 44, [34, 74], ⟨89, true, (140301/200000)⟩⟩]
def state7 : List Endpoint := [⟨89, true, (140301/200000)⟩, ⟨58, true, (177637/250000)⟩, ⟨35, true, (701893/1000000)⟩, ⟨127, true, (128747/1000000)⟩, ⟨579, true, (19049/200000)⟩, ⟨146, false, (300173/500000)⟩, ⟨569, true, (101271/1000000)⟩, ⟨16, true, (132237/1000000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def kept8 : List Endpoint := [⟨89, true, (140301/200000)⟩, ⟨58, true, (177637/250000)⟩, ⟨35, true, (701893/1000000)⟩, ⟨127, true, (128747/1000000)⟩, ⟨579, true, (19049/200000)⟩, ⟨146, false, (300173/500000)⟩, ⟨569, true, (101271/1000000)⟩, ⟨16, true, (132237/1000000)⟩, ⟨36, true, (27141/250000)⟩, ⟨236, true, (125427/1000000)⟩, ⟨379, true, (184759/1000000)⟩, ⟨357, true, (50747/200000)⟩, ⟨369, false, (210937/500000)⟩, ⟨179, true, (32051/250000)⟩, ⟨689, true, (226659/1000000)⟩, ⟨468, true, (5709/40000)⟩, ⟨79, true, (110623/1000000)⟩, ⟨156, true, (297797/1000000)⟩, ⟨247, true, (15563/50000)⟩, ⟨245, true, (188533/500000)⟩, ⟨78, true, (57531/200000)⟩, ⟨567, true, (102043/1000000)⟩, ⟨157, true, (51377/500000)⟩, ⟨59, true, (21759/200000)⟩, ⟨389, true, (56719/500000)⟩, ⟨189, false, (18860437943/27500000000)⟩, ⟨149, false, (13473682823/27500000000)⟩, ⟨145, false, (130285866631/250000000000)⟩, ⟨139, false, (69/100)⟩, ⟨124, false, (169929/200000)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (15793031331/25000000000)⟩, ⟨89, false, (437477/500000)⟩, ⟨69, false, (112080910477/250000000000)⟩, ⟨18, false, (724599/1000000)⟩, ⟨58, false, (437477/500000)⟩, ⟨56, false, (1540508779/3125000000)⟩, ⟨48, false, (724599/1000000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (2295727083563/2750000000000)⟩, ⟨35, false, (435929/500000)⟩, ⟨679, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (3163495951/6250000000)⟩, ⟨349, true, (122646907629/500000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (119714133369/250000000000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨39, true, (347/500)⟩, ⟨38, true, (26266767891/250000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked8 : references state7 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 14, 16, 18, 20, 23, 24, 25, 27, 36, 37, 45, 51, 55, 56, 57, 58, 59, 60, 63, 64, 65, 66, 67, 68, 69, 71, 72, 73, 75, 76, 77, 78, 79, 80, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 97, 98, 99, 102, 104, 105, 106, 109] = some kept8 := by decide +kernel

def steps8 : List Step := [⟨.polynomial 45, [40, 63, 11], ⟨37, false, (525123/1000000)⟩⟩, ⟨.polynomial 46, [9, 8, 50], ⟨13, true, (333801/1000000)⟩⟩, ⟨.polynomial 47, [10, 63, 49], ⟨37, true, (73641/250000)⟩⟩, ⟨.polynomial 48, [67, 63, 18], ⟨48, true, (13149/40000)⟩⟩, ⟨.polynomial 49, [65, 20, 45], ⟨69, true, (296623/1000000)⟩⟩, ⟨.polynomial 50, [14, 59, 52], ⟨237, true, (311427/1000000)⟩⟩, ⟨.polynomial 51, [61, 9, 28], ⟨125, true, (324501/1000000)⟩⟩, ⟨.polynomial 52, [55, 17, 20], ⟨139, true, (405963/1000000)⟩⟩]
def state8 : List Endpoint := [⟨139, true, (405963/1000000)⟩, ⟨125, true, (324501/1000000)⟩, ⟨237, true, (311427/1000000)⟩, ⟨69, true, (296623/1000000)⟩, ⟨48, true, (13149/40000)⟩, ⟨37, true, (73641/250000)⟩, ⟨13, true, (333801/1000000)⟩, ⟨37, false, (525123/1000000)⟩] ++ kept8
theorem checked8 : replayWithCorners facts clauses kept8 steps8 = some state8 := by
  decide +kernel

def steps9 : List Step := [⟨.polynomial 53, [50, 21, 49], ⟨169, true, (78551/250000)⟩⟩, ⟨.polynomial 4, [6, 32, 74, 72, 49], ⟨79, true, (22157/200000)⟩⟩, ⟨.polynomial 54, [76, 5, 75, 70, 42], ⟨36, true, (21877/200000)⟩⟩, ⟨.polynomial 5, [69, 67, 68, 4, 41], ⟨126, true, (34319/250000)⟩⟩, ⟨.polynomial 55, [13, 57, 35, 58, 50], ⟨589, true, (110433/1000000)⟩⟩, ⟨.polynomial 10, [32, 56, 6, 58, 40], ⟨259, true, (125197/1000000)⟩⟩, ⟨.polynomial 12, [72, 56, 2, 58, 19], ⟨127, true, (128773/1000000)⟩⟩, ⟨.polynomial 13, [4, 6, 10, 64, 27], ⟨16, true, (18357/125000)⟩⟩]
def state9 : List Endpoint := [⟨16, true, (18357/125000)⟩, ⟨127, true, (128773/1000000)⟩, ⟨259, true, (125197/1000000)⟩, ⟨589, true, (110433/1000000)⟩, ⟨126, true, (34319/250000)⟩, ⟨36, true, (21877/200000)⟩, ⟨79, true, (22157/200000)⟩, ⟨169, true, (78551/250000)⟩] ++ state8
theorem checked9 : replayWithCorners facts clauses state8 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.polynomial 14, [82, 62, 17, 68, 53], ⟨358, true, (104681/1000000)⟩⟩, ⟨.polynomial 56, [13, 4, 17, 63, 52], ⟨489, true, (58027/500000)⟩⟩, ⟨.polynomial 57, [80, 5, 18, 61, 43], ⟨59, true, (110099/1000000)⟩⟩, ⟨.polynomial 58, [70, 62, 11, 64, 45], ⟨359, true, (123617/1000000)⟩⟩, ⟨.polynomial 19, [70, 80, 37, 86, 69, 21, 54], ⟨356, true, (199341/1000000)⟩⟩, ⟨.polynomial 20, [70, 21, 12, 87, 13, 81, 55], ⟨369, true, (187699/1000000)⟩⟩, ⟨.polynomial 59, [63, 20, 12, 71, 17, 70, 50], ⟨67, true, (49951/500000)⟩⟩, ⟨.polynomial 23, [42, 72, 79, 76, 80, 73, 54], ⟨456, true, (200521/1000000)⟩⟩]
def state10 : List Endpoint := [⟨456, true, (200521/1000000)⟩, ⟨67, true, (49951/500000)⟩, ⟨369, true, (187699/1000000)⟩, ⟨356, true, (199341/1000000)⟩, ⟨359, true, (123617/1000000)⟩, ⟨59, true, (110099/1000000)⟩, ⟨489, true, (58027/500000)⟩, ⟨358, true, (104681/1000000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.polynomial 24, [81, 72, 78, 77, 42, 73, 55], ⟨467, true, (130009/1000000)⟩⟩, ⟨.polynomial 26, [9, 29, 16, 88, 87, 46, 58], ⟨157, true, (23509/200000)⟩⟩, ⟨.polynomial 27, [28, 67, 6, 3, 7, 73, 65], ⟨567, true, (105251/1000000)⟩⟩, ⟨.polynomial 28, [93, 68, 51, 4, 27, 74, 66], ⟨678, true, (103429/1000000)⟩⟩, ⟨.polynomial 30, [91, 42, 48, 34, 29, 69, 61], ⟨578, true, (259391/1000000)⟩⟩, ⟨.polynomial 33, [18, 6, 76], ⟨37, true, (302287/1000000)⟩⟩, ⟨.polynomial 35, [93, 7, 3], ⟨56, true, (298153/1000000)⟩⟩, ⟨.polynomial 38, [88, 87, 7], ⟨245, true, (386521/1000000)⟩⟩]
def state11 : List Endpoint := [⟨245, true, (386521/1000000)⟩, ⟨56, true, (298153/1000000)⟩, ⟨37, true, (302287/1000000)⟩, ⟨578, true, (259391/1000000)⟩, ⟨678, true, (103429/1000000)⟩, ⟨567, true, (105251/1000000)⟩, ⟨157, true, (23509/200000)⟩, ⟨467, true, (130009/1000000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.polynomial 39, [89, 86, 7], ⟨247, true, (316009/1000000)⟩⟩, ⟨.polynomial 60, [88, 18, 7], ⟨125, true, (169659/500000)⟩⟩, ⟨.polynomial 40, [8, 7, 76], ⟨156, true, (78949/250000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 0,8, true⟩, [75, 46, 98, 5, 101, 70], ⟨78, false, (515781/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 0,9, true⟩, [76, 47, 99, 6, 101, 17], ⟨79, true, (112201/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 4,8, true⟩, [77, 48, 100, 7, 33, 89, 83], ⟨478, true, (80801/500000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 4,8, true⟩, [37, 85, 15, 27, 34, 90, 0], ⟨468, true, (149037/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 5,8, true⟩, [38, 86, 16, 28, 40, 22, 10], ⟨568, true, (244207/1000000)⟩⟩]
def state12 : List Endpoint := [⟨568, true, (244207/1000000)⟩, ⟨468, true, (149037/1000000)⟩, ⟨478, true, (80801/500000)⟩, ⟨79, true, (112201/1000000)⟩, ⟨78, false, (515781/1000000)⟩, ⟨156, true, (78949/250000)⟩, ⟨125, true, (169659/500000)⟩, ⟨247, true, (316009/1000000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def kept13 : List Endpoint := [⟨568, true, (244207/1000000)⟩, ⟨468, true, (149037/1000000)⟩, ⟨79, true, (112201/1000000)⟩, ⟨78, false, (515781/1000000)⟩, ⟨156, true, (78949/250000)⟩, ⟨125, true, (169659/500000)⟩, ⟨247, true, (316009/1000000)⟩, ⟨245, true, (386521/1000000)⟩, ⟨56, true, (298153/1000000)⟩, ⟨678, true, (103429/1000000)⟩, ⟨567, true, (105251/1000000)⟩, ⟨157, true, (23509/200000)⟩, ⟨467, true, (130009/1000000)⟩, ⟨456, true, (200521/1000000)⟩, ⟨67, true, (49951/500000)⟩, ⟨369, true, (187699/1000000)⟩, ⟨356, true, (199341/1000000)⟩, ⟨359, true, (123617/1000000)⟩, ⟨59, true, (110099/1000000)⟩, ⟨489, true, (58027/500000)⟩, ⟨16, true, (18357/125000)⟩, ⟨127, true, (128773/1000000)⟩, ⟨259, true, (125197/1000000)⟩, ⟨589, true, (110433/1000000)⟩, ⟨169, true, (78551/250000)⟩, ⟨237, true, (311427/1000000)⟩, ⟨48, true, (13149/40000)⟩, ⟨58, true, (177637/250000)⟩, ⟨35, true, (701893/1000000)⟩, ⟨146, false, (300173/500000)⟩, ⟨389, true, (56719/500000)⟩, ⟨189, false, (18860437943/27500000000)⟩, ⟨149, false, (13473682823/27500000000)⟩, ⟨145, false, (130285866631/250000000000)⟩, ⟨139, false, (69/100)⟩, ⟨124, false, (169929/200000)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (15793031331/25000000000)⟩, ⟨69, false, (112080910477/250000000000)⟩, ⟨18, false, (724599/1000000)⟩, ⟨58, false, (437477/500000)⟩, ⟨56, false, (1540508779/3125000000)⟩, ⟨48, false, (724599/1000000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (2295727083563/2750000000000)⟩, ⟨35, false, (435929/500000)⟩, ⟨679, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (3163495951/6250000000)⟩, ⟨349, true, (122646907629/500000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (119714133369/250000000000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨39, true, (347/500)⟩, ⟨38, true, (26266767891/250000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked13 : references state12 [0, 1, 3, 4, 5, 6, 7, 8, 9, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 24, 25, 26, 27, 31, 34, 36, 41, 42, 45, 64, 65, 66, 67, 68, 69, 70, 71, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 102, 103, 104, 105, 106, 107] = some kept13 := by decide +kernel

def steps13 : List Step := [⟨.barycentric ⟨(0,6,5), 7, 1,9, true⟩, [41, 10, 14, 67, 66, 48, 24], ⟨179, true, (134731/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 0,3, false⟩, [41, 1, 66, 9, 29, 71], ⟨36, true, (13801/125000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 3,9, true⟩, [42, 2, 67, 10, 46, 19, 32], ⟨369, false, (409809/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 3,5, false⟩, [41, 49, 5, 17, 31, 19, 20], ⟨357, true, (10501/40000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 3,9, false⟩, [42, 50, 6, 18, 73, 19], ⟨379, true, (190937/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 4,8, true⟩, [43, 51, 7, 19, 31, 6, 24], ⟨478, true, (21053/125000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 5,8, true⟩, [44, 52, 8, 20, 33, 6, 29], ⟨578, true, (268399/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 2,3, false⟩, [10, 16, 72, 21, 78, 32, 71], ⟨236, true, (4137/31250)⟩⟩]
def state13 : List Endpoint := [⟨236, true, (4137/31250)⟩, ⟨578, true, (268399/1000000)⟩, ⟨478, true, (21053/125000)⟩, ⟨379, true, (190937/1000000)⟩, ⟨357, true, (10501/40000)⟩, ⟨369, false, (409809/1000000)⟩, ⟨36, true, (13801/125000)⟩, ⟨179, true, (134731/1000000)⟩] ++ kept13
theorem checked13 : replayWithCorners facts clauses kept13 steps13 = some state13 := by
  decide +kernel

def steps14 : List Step := [⟨.barycentric ⟨(2,4,5), 6, 2,1, true⟩, [44, 21, 69, 70, 71, 13], ⟨126, true, (139273/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 5,9, false⟩, [44, 58, 30, 15, 31, 59, 57], ⟨579, true, (24131/250000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 2,1, true⟩, [39, 57, 22, 59, 73, 1], ⟨127, true, (64541/500000)⟩⟩, ⟨.polynomial 42, [63, 21], ⟨35, true, (705101/1000000)⟩⟩, ⟨.polynomial 43, [22, 21], ⟨58, true, (71553/100000)⟩⟩, ⟨.polynomial 44, [22, 59], ⟨89, true, (703279/1000000)⟩⟩, ⟨.polynomial 45, [59, 81, 10], ⟨37, false, (516333/1000000)⟩⟩, ⟨.polynomial 46, [13, 35, 69], ⟨13, true, (43783/125000)⟩⟩]
def state14 : List Endpoint := [⟨13, true, (43783/125000)⟩, ⟨37, false, (516333/1000000)⟩, ⟨89, true, (703279/1000000)⟩, ⟨58, true, (71553/100000)⟩, ⟨35, true, (705101/1000000)⟩, ⟨127, true, (64541/500000)⟩, ⟨579, true, (24131/250000)⟩, ⟨126, true, (139273/1000000)⟩] ++ state13
theorem checked14 : replayWithCorners facts clauses state13 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.polynomial 47, [14, 30, 68], ⟨37, true, (30331/100000)⟩⟩, ⟨.polynomial 48, [85, 82, 18], ⟨48, true, (335037/1000000)⟩⟩, ⟨.polynomial 49, [32, 20, 64], ⟨69, true, (305103/1000000)⟩⟩, ⟨.polynomial 50, [11, 78, 71], ⟨237, true, (19899/62500)⟩⟩, ⟨.polynomial 51, [80, 9, 31], ⟨125, true, (339627/1000000)⟩⟩, ⟨.polynomial 52, [74, 16, 20], ⟨139, true, (104667/250000)⟩⟩, ⟨.polynomial 53, [69, 21, 68], ⟨169, true, (320731/1000000)⟩⟩, ⟨.polynomial 3, [11, 88, 93, 31, 63], ⟨36, true, (110749/1000000)⟩⟩]
def state15 : List Endpoint := [⟨36, true, (110749/1000000)⟩, ⟨169, true, (320731/1000000)⟩, ⟨139, true, (104667/250000)⟩, ⟨125, true, (339627/1000000)⟩, ⟨237, true, (19899/62500)⟩, ⟨69, true, (305103/1000000)⟩, ⟨48, true, (335037/1000000)⟩, ⟨37, true, (30331/100000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.polynomial 4, [7, 42, 93, 91, 69], ⟨79, true, (11233/100000)⟩⟩, ⟨.polynomial 5, [88, 86, 87, 4, 61], ⟨126, true, (69657/500000)⟩⟩, ⟨.polynomial 55, [13, 76, 44, 77, 69], ⟨589, true, (1391/12500)⟩⟩, ⟨.polynomial 10, [34, 75, 6, 77, 60], ⟨259, true, (129583/1000000)⟩⟩, ⟨.polynomial 12, [91, 75, 2, 77, 57], ⟨127, true, (129089/1000000)⟩⟩, ⟨.polynomial 13, [5, 6, 10, 83, 26], ⟨16, true, (77957/500000)⟩⟩, ⟨.polynomial 14, [100, 81, 17, 87, 72], ⟨358, true, (105321/1000000)⟩⟩, ⟨.polynomial 56, [13, 4, 17, 82, 71], ⟨489, true, (117363/1000000)⟩⟩]
def state16 : List Endpoint := [⟨489, true, (117363/1000000)⟩, ⟨358, true, (105321/1000000)⟩, ⟨16, true, (77957/500000)⟩, ⟨127, true, (129089/1000000)⟩, ⟨259, true, (129583/1000000)⟩, ⟨589, true, (1391/12500)⟩, ⟨126, true, (69657/500000)⟩, ⟨79, true, (11233/100000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def kept17 : List Endpoint := [⟨489, true, (117363/1000000)⟩, ⟨358, true, (105321/1000000)⟩, ⟨16, true, (77957/500000)⟩, ⟨127, true, (129089/1000000)⟩, ⟨259, true, (129583/1000000)⟩, ⟨589, true, (1391/12500)⟩, ⟨79, true, (11233/100000)⟩, ⟨36, true, (110749/1000000)⟩, ⟨169, true, (320731/1000000)⟩, ⟨139, true, (104667/250000)⟩, ⟨237, true, (19899/62500)⟩, ⟨69, true, (305103/1000000)⟩, ⟨48, true, (335037/1000000)⟩, ⟨13, true, (43783/125000)⟩, ⟨37, false, (516333/1000000)⟩, ⟨89, true, (703279/1000000)⟩, ⟨58, true, (71553/100000)⟩, ⟨35, true, (705101/1000000)⟩, ⟨579, true, (24131/250000)⟩, ⟨578, true, (268399/1000000)⟩, ⟨478, true, (21053/125000)⟩, ⟨357, true, (10501/40000)⟩, ⟨156, true, (78949/250000)⟩, ⟨247, true, (316009/1000000)⟩, ⟨245, true, (386521/1000000)⟩, ⟨567, true, (105251/1000000)⟩, ⟨146, false, (300173/500000)⟩, ⟨389, true, (56719/500000)⟩, ⟨189, false, (18860437943/27500000000)⟩, ⟨149, false, (13473682823/27500000000)⟩, ⟨145, false, (130285866631/250000000000)⟩, ⟨139, false, (69/100)⟩, ⟨124, false, (169929/200000)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (15793031331/25000000000)⟩, ⟨69, false, (112080910477/250000000000)⟩, ⟨18, false, (724599/1000000)⟩, ⟨58, false, (437477/500000)⟩, ⟨56, false, (1540508779/3125000000)⟩, ⟨48, false, (724599/1000000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (2295727083563/2750000000000)⟩, ⟨35, false, (435929/500000)⟩, ⟨679, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (3163495951/6250000000)⟩, ⟨349, true, (122646907629/500000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (119714133369/250000000000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨39, true, (347/500)⟩, ⟨38, true, (26266767891/250000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked17 : references state16 [0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 12, 13, 14, 16, 17, 18, 19, 20, 22, 25, 26, 28, 36, 38, 39, 42, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103] = some kept17 := by decide +kernel

def steps17 : List Step := [⟨.polynomial 57, [63, 5, 15, 45, 28], ⟨59, true, (22091/200000)⟩⟩, ⟨.polynomial 58, [54, 46, 10, 48, 30], ⟨359, true, (126029/1000000)⟩⟩, ⟨.polynomial 19, [54, 64, 24, 69, 53, 18, 38], ⟨356, true, (20259/100000)⟩⟩, ⟨.polynomial 20, [54, 18, 11, 70, 12, 65, 39], ⟨369, true, (23813/125000)⟩⟩, ⟨.polynomial 59, [47, 17, 10, 55, 15, 54, 35], ⟨67, true, (6467/62500)⟩⟩, ⟨.polynomial 23, [29, 56, 63, 60, 64, 57, 39], ⟨456, true, (201913/1000000)⟩⟩, ⟨.polynomial 24, [65, 56, 62, 61, 29, 57, 40], ⟨467, true, (32677/250000)⟩⟩, ⟨.polynomial 26, [9, 25, 15, 71, 70, 32, 42], ⟨157, true, (121933/1000000)⟩⟩]
def state17 : List Endpoint := [⟨157, true, (121933/1000000)⟩, ⟨467, true, (32677/250000)⟩, ⟨456, true, (201913/1000000)⟩, ⟨67, true, (6467/62500)⟩, ⟨369, true, (23813/125000)⟩, ⟨356, true, (20259/100000)⟩, ⟨359, true, (126029/1000000)⟩, ⟨59, true, (22091/200000)⟩] ++ kept17
theorem checked17 : replayWithCorners facts clauses kept17 steps17 = some state17 := by
  decide +kernel

def steps18 : List Step := [⟨.polynomial 27, [25, 51, 6, 3, 7, 57, 49], ⟨567, true, (4259/40000)⟩⟩, ⟨.polynomial 28, [76, 52, 36, 4, 24, 58, 50], ⟨678, true, (6507/62500)⟩⟩, ⟨.polynomial 33, [17, 5, 59], ⟨37, true, (307221/1000000)⟩⟩, ⟨.polynomial 35, [75, 6, 2], ⟨56, true, (302947/1000000)⟩⟩, ⟨.polynomial 38, [71, 70, 6], ⟨245, true, (387913/1000000)⟩⟩, ⟨.polynomial 39, [72, 69, 6], ⟨247, true, (79177/250000)⟩⟩, ⟨.polynomial 60, [71, 17, 6], ⟨125, true, (172011/500000)⟩⟩, ⟨.polynomial 40, [7, 6, 59], ⟨156, true, (5022/15625)⟩⟩]
def state18 : List Endpoint := [⟨156, true, (5022/15625)⟩, ⟨125, true, (172011/500000)⟩, ⟨247, true, (79177/250000)⟩, ⟨245, true, (387913/1000000)⟩, ⟨56, true, (302947/1000000)⟩, ⟨37, true, (307221/1000000)⟩, ⟨678, true, (6507/62500)⟩, ⟨567, true, (4259/40000)⟩] ++ state17
theorem checked18 : replayWithCorners facts clauses state17 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.barycentric ⟨(0,3,5), 7, 0,8, true⟩, [58, 37, 80, 5, 83, 53], ⟨78, false, (6337/12500)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 0,9, true⟩, [59, 38, 81, 6, 83, 16], ⟨79, true, (112949/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 4,8, true⟩, [32, 67, 13, 25, 30, 72, 38], ⟨468, true, (38193/250000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 5,8, true⟩, [33, 68, 14, 26, 35, 20, 38], ⟨568, true, (7819/31250)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 1,9, true⟩, [58, 11, 15, 84, 83, 65, 28], ⟨179, true, (67981/500000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 0,3, false⟩, [58, 1, 83, 9, 38, 88], ⟨36, true, (27831/250000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 3,9, true⟩, [59, 2, 84, 10, 63, 20, 49], ⟨369, false, (404357/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 3,5, false⟩, [58, 66, 5, 18, 40, 20, 21], ⟨357, true, (265439/1000000)⟩⟩]
def state19 : List Endpoint := [⟨357, true, (265439/1000000)⟩, ⟨369, false, (404357/1000000)⟩, ⟨36, true, (27831/250000)⟩, ⟨179, true, (67981/500000)⟩, ⟨568, true, (7819/31250)⟩, ⟨468, true, (38193/250000)⟩, ⟨79, true, (112949/1000000)⟩, ⟨78, false, (6337/12500)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.barycentric ⟨(0,6,9), 7, 3,9, false⟩, [59, 67, 6, 19, 90, 20], ⟨379, true, (191957/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 4,8, true⟩, [60, 68, 7, 20, 37, 6, 25], ⟨478, true, (171437/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 5,8, true⟩, [61, 69, 8, 21, 42, 6, 31], ⟨578, true, (135813/500000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 2,3, false⟩, [10, 17, 89, 22, 95, 37, 88], ⟨236, true, (26869/200000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 2,1, true⟩, [61, 22, 86, 87, 88, 13], ⟨126, true, (139907/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 5,9, false⟩, [61, 75, 32, 15, 33, 76, 74], ⟨579, true, (24251/250000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 2,1, true⟩, [56, 74, 23, 76, 90, 1], ⟨127, true, (129181/1000000)⟩⟩, ⟨.polynomial 42, [80, 22], ⟨35, true, (28253/40000)⟩⟩]
def state20 : List Endpoint := [⟨35, true, (28253/40000)⟩, ⟨127, true, (129181/1000000)⟩, ⟨579, true, (24251/250000)⟩, ⟨126, true, (139907/1000000)⟩, ⟨236, true, (26869/200000)⟩, ⟨578, true, (135813/500000)⟩, ⟨478, true, (171437/1000000)⟩, ⟨379, true, (191957/1000000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def kept21 : List Endpoint := [⟨35, true, (28253/40000)⟩, ⟨127, true, (129181/1000000)⟩, ⟨579, true, (24251/250000)⟩, ⟨236, true, (26869/200000)⟩, ⟨578, true, (135813/500000)⟩, ⟨478, true, (171437/1000000)⟩, ⟨379, true, (191957/1000000)⟩, ⟨357, true, (265439/1000000)⟩, ⟨369, false, (404357/1000000)⟩, ⟨36, true, (27831/250000)⟩, ⟨179, true, (67981/500000)⟩, ⟨468, true, (38193/250000)⟩, ⟨79, true, (112949/1000000)⟩, ⟨156, true, (5022/15625)⟩, ⟨247, true, (79177/250000)⟩, ⟨245, true, (387913/1000000)⟩, ⟨56, true, (302947/1000000)⟩, ⟨678, true, (6507/62500)⟩, ⟨567, true, (4259/40000)⟩, ⟨157, true, (121933/1000000)⟩, ⟨67, true, (6467/62500)⟩, ⟨59, true, (22091/200000)⟩, ⟨16, true, (77957/500000)⟩, ⟨146, false, (300173/500000)⟩, ⟨389, true, (56719/500000)⟩, ⟨189, false, (18860437943/27500000000)⟩, ⟨149, false, (13473682823/27500000000)⟩, ⟨145, false, (130285866631/250000000000)⟩, ⟨139, false, (69/100)⟩, ⟨124, false, (169929/200000)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (15793031331/25000000000)⟩, ⟨69, false, (112080910477/250000000000)⟩, ⟨18, false, (724599/1000000)⟩, ⟨58, false, (437477/500000)⟩, ⟨56, false, (1540508779/3125000000)⟩, ⟨48, false, (724599/1000000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (2295727083563/2750000000000)⟩, ⟨35, false, (435929/500000)⟩, ⟨679, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (3163495951/6250000000)⟩, ⟨349, true, (122646907629/500000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (119714133369/250000000000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨39, true, (347/500)⟩, ⟨38, true, (26266767891/250000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked21 : references state20 [0, 1, 2, 4, 5, 6, 7, 8, 9, 10, 11, 13, 14, 16, 18, 19, 20, 22, 23, 24, 27, 31, 34, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100] = some kept21 := by decide +kernel

def steps21 : List Step := [⟨.polynomial 43, [18, 17], ⟨58, true, (717437/1000000)⟩⟩, ⟨.polynomial 44, [18, 41], ⟨89, true, (351981/500000)⟩⟩, ⟨.polynomial 45, [41, 63, 9], ⟨37, false, (513419/1000000)⟩⟩, ⟨.polynomial 46, [12, 25, 51], ⟨13, true, (180119/500000)⟩⟩, ⟨.polynomial 47, [13, 24, 50], ⟨37, true, (76949/250000)⟩⟩, ⟨.polynomial 48, [67, 64, 16], ⟨48, true, (84693/250000)⟩⟩, ⟨.polynomial 49, [26, 18, 46], ⟨69, true, (309421/1000000)⟩⟩, ⟨.polynomial 50, [10, 60, 53], ⟨237, true, (64069/200000)⟩⟩]
def state21 : List Endpoint := [⟨237, true, (64069/200000)⟩, ⟨69, true, (309421/1000000)⟩, ⟨48, true, (84693/250000)⟩, ⟨37, true, (76949/250000)⟩, ⟨13, true, (180119/500000)⟩, ⟨37, false, (513419/1000000)⟩, ⟨89, true, (351981/500000)⟩, ⟨58, true, (717437/1000000)⟩] ++ kept21
theorem checked21 : replayWithCorners facts clauses kept21 steps21 = some state21 := by
  decide +kernel

def steps22 : List Step := [⟨.polynomial 51, [62, 9, 27], ⟨125, true, (172057/500000)⟩⟩, ⟨.polynomial 52, [56, 15, 19], ⟨139, true, (420919/1000000)⟩⟩, ⟨.polynomial 53, [51, 20, 50], ⟨169, true, (160981/500000)⟩⟩, ⟨.polynomial 3, [11, 70, 75, 27, 45], ⟨36, true, (55727/500000)⟩⟩, ⟨.polynomial 4, [7, 33, 75, 73, 51], ⟨79, true, (56511/500000)⟩⟩, ⟨.polynomial 5, [70, 68, 69, 4, 43], ⟨126, true, (139919/1000000)⟩⟩, ⟨.polynomial 55, [13, 58, 35, 59, 51], ⟨589, true, (22317/200000)⟩⟩, ⟨.polynomial 10, [30, 57, 6, 59, 42], ⟨259, true, (16329/125000)⟩⟩]
def state22 : List Endpoint := [⟨259, true, (16329/125000)⟩, ⟨589, true, (22317/200000)⟩, ⟨126, true, (139919/1000000)⟩, ⟨79, true, (56511/500000)⟩, ⟨36, true, (55727/500000)⟩, ⟨169, true, (160981/500000)⟩, ⟨139, true, (420919/1000000)⟩, ⟨125, true, (172057/500000)⟩] ++ state21
theorem checked22 : replayWithCorners facts clauses state21 steps22 = some state22 := by
  decide +kernel

def steps23 : List Step := [⟨.polynomial 12, [73, 57, 2, 59, 39], ⟨127, true, (64591/500000)⟩⟩, ⟨.polynomial 13, [5, 6, 10, 65, 25], ⟨16, true, (39977/250000)⟩⟩, ⟨.polynomial 14, [82, 63, 17, 69, 54], ⟨358, true, (21113/200000)⟩⟩, ⟨.polynomial 56, [13, 4, 17, 64, 53], ⟨489, true, (118029/1000000)⟩⟩, ⟨.polynomial 57, [80, 5, 18, 62, 45], ⟨59, true, (110589/1000000)⟩⟩, ⟨.polynomial 58, [71, 63, 11, 65, 47], ⟨359, true, (15807/125000)⟩⟩, ⟨.polynomial 19, [71, 81, 35, 86, 70, 21, 55], ⟨356, true, (3182/15625)⟩⟩, ⟨.polynomial 20, [71, 21, 12, 87, 13, 82, 56], ⟨369, true, (191059/1000000)⟩⟩]
def state23 : List Endpoint := [⟨369, true, (191059/1000000)⟩, ⟨356, true, (3182/15625)⟩, ⟨359, true, (15807/125000)⟩, ⟨59, true, (110589/1000000)⟩, ⟨489, true, (118029/1000000)⟩, ⟨358, true, (21113/200000)⟩, ⟨16, true, (39977/250000)⟩, ⟨127, true, (64591/500000)⟩] ++ state22
theorem checked23 : replayWithCorners facts clauses state22 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.polynomial 59, [64, 20, 11, 72, 17, 71, 52], ⟨67, true, (105491/1000000)⟩⟩, ⟨.polynomial 23, [40, 73, 80, 77, 81, 74, 56], ⟨456, true, (101059/500000)⟩⟩, ⟨.polynomial 24, [82, 73, 79, 78, 40, 74, 57], ⟨467, true, (130811/1000000)⟩⟩, ⟨.polynomial 26, [9, 29, 16, 88, 87, 45, 59], ⟨157, true, (61737/500000)⟩⟩, ⟨.polynomial 27, [28, 68, 6, 3, 7, 74, 66], ⟨567, true, (53493/500000)⟩⟩, ⟨.polynomial 28, [93, 69, 53, 4, 27, 75, 67], ⟨678, true, (52231/500000)⟩⟩, ⟨.polynomial 33, [18, 5, 76], ⟨37, true, (61989/200000)⟩⟩, ⟨.polynomial 35, [92, 6, 2], ⟨56, true, (305477/1000000)⟩⟩]
def state24 : List Endpoint := [⟨56, true, (305477/1000000)⟩, ⟨37, true, (61989/200000)⟩, ⟨678, true, (52231/500000)⟩, ⟨567, true, (53493/500000)⟩, ⟨157, true, (61737/500000)⟩, ⟨467, true, (130811/1000000)⟩, ⟨456, true, (101059/500000)⟩, ⟨67, true, (105491/1000000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.polynomial 38, [88, 87, 6], ⟨245, true, (194059/500000)⟩⟩, ⟨.polynomial 39, [89, 86, 6], ⟨247, true, (316811/1000000)⟩⟩, ⟨.polynomial 60, [88, 17, 6], ⟨125, true, (43207/125000)⟩⟩, ⟨.polynomial 40, [7, 6, 76], ⟨156, true, (16173/50000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 0,8, true⟩, [75, 43, 97, 5, 100, 70], ⟨78, false, (100807/200000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 0,9, true⟩, [76, 44, 98, 6, 100, 16], ⟨79, true, (56671/500000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 4,8, true⟩, [35, 84, 13, 26, 32, 89, 43], ⟨468, true, (77273/500000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 5,8, true⟩, [36, 85, 14, 27, 38, 20, 43], ⟨568, true, (252447/1000000)⟩⟩]
def state25 : List Endpoint := [⟨568, true, (252447/1000000)⟩, ⟨468, true, (77273/500000)⟩, ⟨79, true, (56671/500000)⟩, ⟨78, false, (100807/200000)⟩, ⟨156, true, (16173/50000)⟩, ⟨125, true, (43207/125000)⟩, ⟨247, true, (316811/1000000)⟩, ⟨245, true, (194059/500000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def kept26 : List Endpoint := [⟨568, true, (252447/1000000)⟩, ⟨468, true, (77273/500000)⟩, ⟨79, true, (56671/500000)⟩, ⟨78, false, (100807/200000)⟩, ⟨156, true, (16173/50000)⟩, ⟨125, true, (43207/125000)⟩, ⟨247, true, (316811/1000000)⟩, ⟨245, true, (194059/500000)⟩, ⟨56, true, (305477/1000000)⟩, ⟨678, true, (52231/500000)⟩, ⟨567, true, (53493/500000)⟩, ⟨157, true, (61737/500000)⟩, ⟨467, true, (130811/1000000)⟩, ⟨456, true, (101059/500000)⟩, ⟨67, true, (105491/1000000)⟩, ⟨369, true, (191059/1000000)⟩, ⟨356, true, (3182/15625)⟩, ⟨359, true, (15807/125000)⟩, ⟨59, true, (110589/1000000)⟩, ⟨489, true, (118029/1000000)⟩, ⟨16, true, (39977/250000)⟩, ⟨127, true, (64591/500000)⟩, ⟨259, true, (16329/125000)⟩, ⟨589, true, (22317/200000)⟩, ⟨169, true, (160981/500000)⟩, ⟨237, true, (64069/200000)⟩, ⟨48, true, (84693/250000)⟩, ⟨58, true, (717437/1000000)⟩, ⟨35, true, (28253/40000)⟩, ⟨146, false, (300173/500000)⟩, ⟨389, true, (56719/500000)⟩, ⟨189, false, (18860437943/27500000000)⟩, ⟨149, false, (13473682823/27500000000)⟩, ⟨145, false, (130285866631/250000000000)⟩, ⟨139, false, (69/100)⟩, ⟨124, false, (169929/200000)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (15793031331/25000000000)⟩, ⟨69, false, (112080910477/250000000000)⟩, ⟨18, false, (724599/1000000)⟩, ⟨58, false, (437477/500000)⟩, ⟨56, false, (1540508779/3125000000)⟩, ⟨48, false, (724599/1000000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (2295727083563/2750000000000)⟩, ⟨35, false, (435929/500000)⟩, ⟨679, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (3163495951/6250000000)⟩, ⟨349, true, (122646907629/500000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (119714133369/250000000000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨39, true, (347/500)⟩, ⟨38, true, (26266767891/250000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked26 : references state25 [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 22, 23, 24, 25, 29, 32, 34, 39, 40, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105] = some kept26 := by decide +kernel

def steps26 : List Step := [⟨.barycentric ⟨(0,6,5), 7, 1,9, true⟩, [41, 10, 14, 67, 66, 48, 24], ⟨179, true, (68097/500000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 0,3, false⟩, [41, 1, 66, 9, 29, 71], ⟨36, true, (55879/500000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 3,9, true⟩, [42, 2, 67, 10, 46, 19, 32], ⟨369, false, (40157/100000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 3,5, false⟩, [41, 49, 5, 17, 31, 19, 20], ⟨357, true, (133129/500000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 3,9, false⟩, [42, 50, 6, 18, 73, 19], ⟨379, true, (38453/200000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 4,8, true⟩, [43, 51, 7, 19, 31, 6, 24], ⟨478, true, (173051/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 5,8, true⟩, [44, 52, 8, 20, 33, 6, 29], ⟨578, true, (136437/500000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 2,3, false⟩, [10, 16, 72, 21, 78, 32, 71], ⟨236, true, (134947/1000000)⟩⟩]
def state26 : List Endpoint := [⟨236, true, (134947/1000000)⟩, ⟨578, true, (136437/500000)⟩, ⟨478, true, (173051/1000000)⟩, ⟨379, true, (38453/200000)⟩, ⟨357, true, (133129/500000)⟩, ⟨369, false, (40157/100000)⟩, ⟨36, true, (55879/500000)⟩, ⟨179, true, (68097/500000)⟩] ++ kept26
theorem checked26 : replayWithCorners facts clauses kept26 steps26 = some state26 := by
  decide +kernel

def steps27 : List Step := [⟨.barycentric ⟨(2,4,5), 6, 2,1, true⟩, [44, 21, 69, 70, 71, 13], ⟨126, true, (140127/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 5,9, false⟩, [44, 58, 30, 15, 31, 59, 57], ⟨579, true, (97119/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 2,1, true⟩, [39, 57, 22, 59, 73, 1], ⟨127, true, (25843/200000)⟩⟩, ⟨.polynomial 42, [63, 21], ⟨35, true, (176709/250000)⟩⟩, ⟨.polynomial 43, [22, 21], ⟨58, true, (359149/500000)⟩⟩, ⟨.polynomial 44, [22, 59], ⟨89, true, (88039/125000)⟩⟩, ⟨.polynomial 45, [59, 81, 10], ⟨37, false, (2563/5000)⟩⟩, ⟨.polynomial 46, [13, 35, 69], ⟨13, true, (182333/500000)⟩⟩]
def state27 : List Endpoint := [⟨13, true, (182333/500000)⟩, ⟨37, false, (2563/5000)⟩, ⟨89, true, (88039/125000)⟩, ⟨58, true, (359149/500000)⟩, ⟨35, true, (176709/250000)⟩, ⟨127, true, (25843/200000)⟩, ⟨579, true, (97119/1000000)⟩, ⟨126, true, (140127/1000000)⟩] ++ state26
theorem checked27 : replayWithCorners facts clauses state26 steps27 = some state27 := by
  decide +kernel

def steps28 : List Step := [⟨.polynomial 47, [14, 30, 68], ⟨37, true, (310249/1000000)⟩⟩, ⟨.polynomial 48, [85, 82, 18], ⟨48, true, (170273/500000)⟩⟩, ⟨.polynomial 49, [32, 20, 64], ⟨69, true, (311833/1000000)⟩⟩, ⟨.polynomial 50, [11, 78, 71], ⟨237, true, (320947/1000000)⟩⟩, ⟨.polynomial 51, [80, 9, 31], ⟨125, true, (345689/1000000)⟩⟩, ⟨.polynomial 52, [74, 16, 20], ⟨139, true, (421459/1000000)⟩⟩, ⟨.polynomial 53, [69, 21, 68], ⟨169, true, (161097/500000)⟩⟩, ⟨.polynomial 3, [11, 88, 93, 31, 63], ⟨36, true, (111813/1000000)⟩⟩]
def state28 : List Endpoint := [⟨36, true, (111813/1000000)⟩, ⟨169, true, (161097/500000)⟩, ⟨139, true, (421459/1000000)⟩, ⟨125, true, (345689/1000000)⟩, ⟨237, true, (320947/1000000)⟩, ⟨69, true, (311833/1000000)⟩, ⟨48, true, (170273/500000)⟩, ⟨37, true, (310249/1000000)⟩] ++ state27
theorem checked28 : replayWithCorners facts clauses state27 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.polynomial 4, [7, 42, 93, 91, 69], ⟨79, true, (5669/50000)⟩⟩, ⟨.polynomial 55, [12, 75, 43, 76, 68], ⟨589, true, (111719/1000000)⟩⟩, ⟨.polynomial 10, [33, 74, 5, 76, 59], ⟨259, true, (2619/20000)⟩⟩, ⟨.polynomial 13, [3, 4, 8, 81, 24], ⟨16, true, (161929/1000000)⟩⟩, ⟨.polynomial 14, [98, 79, 15, 85, 70], ⟨358, true, (26419/250000)⟩⟩, ⟨.polynomial 56, [11, 3, 15, 80, 69], ⟨489, true, (23669/200000)⟩⟩, ⟨.polynomial 57, [96, 4, 16, 78, 61], ⟨59, true, (55327/500000)⟩⟩, ⟨.polynomial 58, [87, 79, 9, 81, 63], ⟨359, true, (126559/1000000)⟩⟩]
def state29 : List Endpoint := [⟨359, true, (126559/1000000)⟩, ⟨59, true, (55327/500000)⟩, ⟨489, true, (23669/200000)⟩, ⟨358, true, (26419/250000)⟩, ⟨16, true, (161929/1000000)⟩, ⟨259, true, (2619/20000)⟩, ⟨589, true, (111719/1000000)⟩, ⟨79, true, (5669/50000)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def kept30 : List Endpoint := [⟨359, true, (126559/1000000)⟩, ⟨59, true, (55327/500000)⟩, ⟨489, true, (23669/200000)⟩, ⟨358, true, (26419/250000)⟩, ⟨16, true, (161929/1000000)⟩, ⟨259, true, (2619/20000)⟩, ⟨589, true, (111719/1000000)⟩, ⟨79, true, (5669/50000)⟩, ⟨36, true, (111813/1000000)⟩, ⟨169, true, (161097/500000)⟩, ⟨139, true, (421459/1000000)⟩, ⟨237, true, (320947/1000000)⟩, ⟨69, true, (311833/1000000)⟩, ⟨48, true, (170273/500000)⟩, ⟨13, true, (182333/500000)⟩, ⟨37, false, (2563/5000)⟩, ⟨89, true, (88039/125000)⟩, ⟨58, true, (359149/500000)⟩, ⟨35, true, (176709/250000)⟩, ⟨127, true, (25843/200000)⟩, ⟨579, true, (97119/1000000)⟩, ⟨578, true, (136437/500000)⟩, ⟨478, true, (173051/1000000)⟩, ⟨357, true, (133129/500000)⟩, ⟨156, true, (16173/50000)⟩, ⟨247, true, (316811/1000000)⟩, ⟨245, true, (194059/500000)⟩, ⟨567, true, (53493/500000)⟩, ⟨146, false, (300173/500000)⟩, ⟨389, true, (56719/500000)⟩, ⟨189, false, (18860437943/27500000000)⟩, ⟨149, false, (13473682823/27500000000)⟩, ⟨145, false, (130285866631/250000000000)⟩, ⟨139, false, (69/100)⟩, ⟨124, false, (169929/200000)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (15793031331/25000000000)⟩, ⟨69, false, (112080910477/250000000000)⟩, ⟨18, false, (724599/1000000)⟩, ⟨58, false, (437477/500000)⟩, ⟨56, false, (1540508779/3125000000)⟩, ⟨48, false, (724599/1000000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (2295727083563/2750000000000)⟩, ⟨35, false, (435929/500000)⟩, ⟨679, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (3163495951/6250000000)⟩, ⟨349, true, (122646907629/500000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (119714133369/250000000000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨39, true, (347/500)⟩, ⟨38, true, (26266767891/250000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked30 : references state29 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 14, 16, 17, 18, 19, 20, 21, 22, 25, 26, 28, 36, 38, 39, 42, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103] = some kept30 := by decide +kernel

def steps30 : List Step := [⟨.polynomial 19, [54, 64, 24, 69, 53, 17, 38], ⟨356, true, (204057/1000000)⟩⟩, ⟨.polynomial 20, [54, 17, 10, 70, 11, 65, 39], ⟨369, true, (191207/1000000)⟩⟩, ⟨.polynomial 59, [47, 16, 9, 55, 14, 54, 35], ⟨67, true, (106461/1000000)⟩⟩, ⟨.polynomial 23, [29, 56, 63, 60, 64, 57, 39], ⟨456, true, (50537/250000)⟩⟩, ⟨.polynomial 24, [65, 56, 62, 61, 29, 57, 40], ⟨467, true, (65413/500000)⟩⟩, ⟨.polynomial 26, [9, 25, 14, 71, 70, 32, 42], ⟨157, true, (124107/1000000)⟩⟩, ⟨.polynomial 27, [24, 51, 6, 3, 7, 57, 49], ⟨567, true, (10721/100000)⟩⟩, ⟨.polynomial 28, [76, 52, 36, 4, 23, 58, 50], ⟨678, true, (104633/1000000)⟩⟩]
def state30 : List Endpoint := [⟨678, true, (104633/1000000)⟩, ⟨567, true, (10721/100000)⟩, ⟨157, true, (124107/1000000)⟩, ⟨467, true, (65413/500000)⟩, ⟨456, true, (50537/250000)⟩, ⟨67, true, (106461/1000000)⟩, ⟨369, true, (191207/1000000)⟩, ⟨356, true, (204057/1000000)⟩] ++ kept30
theorem checked30 : replayWithCorners facts clauses kept30 steps30 = some state30 := by
  decide +kernel

def steps31 : List Step := [⟨.polynomial 33, [16, 5, 59], ⟨37, true, (155637/500000)⟩⟩, ⟨.polynomial 35, [75, 6, 2], ⟨56, true, (306671/1000000)⟩⟩, ⟨.polynomial 38, [71, 70, 6], ⟨245, true, (97037/250000)⟩⟩, ⟨.polynomial 39, [72, 69, 6], ⟨247, true, (158413/500000)⟩⟩, ⟨.polynomial 60, [71, 31, 6], ⟨125, true, (173161/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 0,8, true⟩, [57, 36, 79, 4, 82, 52], ⟨78, false, (503213/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 0,9, true⟩, [58, 37, 80, 5, 82, 15], ⟨79, true, (56767/500000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 4,8, true⟩, [30, 66, 12, 23, 28, 71, 37], ⟨468, true, (155373/1000000)⟩⟩]
def state31 : List Endpoint := [⟨468, true, (155373/1000000)⟩, ⟨79, true, (56767/500000)⟩, ⟨78, false, (503213/1000000)⟩, ⟨125, true, (173161/500000)⟩, ⟨247, true, (158413/500000)⟩, ⟨245, true, (97037/250000)⟩, ⟨56, true, (306671/1000000)⟩, ⟨37, true, (155637/500000)⟩] ++ state30
theorem checked31 : replayWithCorners facts clauses state30 steps31 = some state31 := by
  decide +kernel

def steps32 : List Step := [⟨.barycentric ⟨(0,3,7), 6, 5,8, true⟩, [31, 67, 13, 24, 33, 19, 37], ⟨568, true, (253293/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 1,9, true⟩, [57, 10, 14, 83, 82, 64, 26], ⟨179, true, (68119/500000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 0,3, false⟩, [57, 1, 82, 8, 36, 87], ⟨36, true, (27989/250000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 3,9, true⟩, [58, 2, 83, 9, 62, 19, 48], ⟨369, false, (80053/200000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 3,5, false⟩, [57, 65, 5, 17, 38, 19, 20], ⟨357, true, (266557/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 3,9, false⟩, [58, 66, 6, 18, 89, 19], ⟨379, true, (3006/15625)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 4,8, true⟩, [59, 67, 7, 19, 35, 6, 24], ⟨478, true, (34763/200000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 5,8, true⟩, [60, 68, 8, 20, 40, 6, 29], ⟨578, true, (273399/1000000)⟩⟩]
def state32 : List Endpoint := [⟨578, true, (273399/1000000)⟩, ⟨478, true, (34763/200000)⟩, ⟨379, true, (3006/15625)⟩, ⟨357, true, (266557/1000000)⟩, ⟨369, false, (80053/200000)⟩, ⟨36, true, (27989/250000)⟩, ⟨179, true, (68119/500000)⟩, ⟨568, true, (253293/1000000)⟩] ++ state31
theorem checked32 : replayWithCorners facts clauses state31 steps32 = some state32 := by
  decide +kernel

def steps33 : List Step := [⟨.barycentric ⟨(0,8,7), 6, 2,3, false⟩, [10, 16, 88, 21, 94, 35, 87], ⟨236, true, (135127/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 2,1, true⟩, [60, 21, 85, 86, 87, 12], ⟨126, true, (140217/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 5,9, false⟩, [60, 74, 45, 14, 31, 75, 73], ⟨579, true, (97153/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 2,1, true⟩, [55, 73, 22, 75, 89, 1], ⟨127, true, (129229/1000000)⟩⟩, ⟨.polynomial 42, [79, 21], ⟨35, true, (35353/50000)⟩⟩, ⟨.polynomial 43, [22, 21], ⟨58, true, (718693/1000000)⟩⟩, ⟨.polynomial 44, [22, 75], ⟨89, true, (704483/1000000)⟩⟩, ⟨.polynomial 45, [75, 97, 10], ⟨37, false, (512301/1000000)⟩⟩]
def state33 : List Endpoint := [⟨37, false, (512301/1000000)⟩, ⟨89, true, (704483/1000000)⟩, ⟨58, true, (718693/1000000)⟩, ⟨35, true, (35353/50000)⟩, ⟨127, true, (129229/1000000)⟩, ⟨579, true, (97153/1000000)⟩, ⟨126, true, (140217/1000000)⟩, ⟨236, true, (135127/1000000)⟩] ++ state32
theorem checked33 : replayWithCorners facts clauses state32 steps33 = some state33 := by
  decide +kernel

def kept34 : List Endpoint := [⟨37, false, (512301/1000000)⟩, ⟨89, true, (704483/1000000)⟩, ⟨58, true, (718693/1000000)⟩, ⟨35, true, (35353/50000)⟩, ⟨127, true, (129229/1000000)⟩, ⟨579, true, (97153/1000000)⟩, ⟨236, true, (135127/1000000)⟩, ⟨578, true, (273399/1000000)⟩, ⟨478, true, (34763/200000)⟩, ⟨379, true, (3006/15625)⟩, ⟨357, true, (266557/1000000)⟩, ⟨369, false, (80053/200000)⟩, ⟨36, true, (27989/250000)⟩, ⟨179, true, (68119/500000)⟩, ⟨468, true, (155373/1000000)⟩, ⟨79, true, (56767/500000)⟩, ⟨78, false, (503213/1000000)⟩, ⟨247, true, (158413/500000)⟩, ⟨245, true, (97037/250000)⟩, ⟨56, true, (306671/1000000)⟩, ⟨567, true, (10721/100000)⟩, ⟨157, true, (124107/1000000)⟩, ⟨67, true, (106461/1000000)⟩, ⟨59, true, (55327/500000)⟩, ⟨16, true, (161929/1000000)⟩, ⟨146, false, (300173/500000)⟩, ⟨389, true, (56719/500000)⟩, ⟨189, false, (18860437943/27500000000)⟩, ⟨149, false, (13473682823/27500000000)⟩, ⟨145, false, (130285866631/250000000000)⟩, ⟨139, false, (69/100)⟩, ⟨124, false, (169929/200000)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (15793031331/25000000000)⟩, ⟨69, false, (112080910477/250000000000)⟩, ⟨18, false, (724599/1000000)⟩, ⟨58, false, (437477/500000)⟩, ⟨56, false, (1540508779/3125000000)⟩, ⟨48, false, (724599/1000000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (2295727083563/2750000000000)⟩, ⟨35, false, (435929/500000)⟩, ⟨679, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (3163495951/6250000000)⟩, ⟨349, true, (122646907629/500000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (119714133369/250000000000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨39, true, (347/500)⟩, ⟨38, true, (26266767891/250000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked34 : references state33 [0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 11, 12, 13, 14, 16, 17, 18, 20, 21, 22, 25, 26, 29, 33, 36, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102] = some kept34 := by decide +kernel

def steps34 : List Step := [⟨.polynomial 46, [12, 24, 50], ⟨13, true, (73377/200000)⟩⟩, ⟨.polynomial 47, [13, 23, 49], ⟨37, true, (311417/1000000)⟩⟩, ⟨.polynomial 48, [66, 63, 16], ⟨48, true, (341373/1000000)⟩⟩, ⟨.polynomial 49, [25, 18, 45], ⟨69, true, (62599/200000)⟩⟩, ⟨.polynomial 50, [10, 59, 52], ⟨237, true, (321127/1000000)⟩⟩, ⟨.polynomial 51, [61, 9, 26], ⟨125, true, (10823/31250)⟩⟩, ⟨.polynomial 52, [55, 15, 19], ⟨139, true, (210811/500000)⟩⟩, ⟨.polynomial 53, [50, 20, 49], ⟨169, true, (161119/500000)⟩⟩]
def state34 : List Endpoint := [⟨169, true, (161119/500000)⟩, ⟨139, true, (210811/500000)⟩, ⟨125, true, (10823/31250)⟩, ⟨237, true, (321127/1000000)⟩, ⟨69, true, (62599/200000)⟩, ⟨48, true, (341373/1000000)⟩, ⟨37, true, (311417/1000000)⟩, ⟨13, true, (73377/200000)⟩] ++ kept34
theorem checked34 : replayWithCorners facts clauses kept34 steps34 = some state34 := by
  decide +kernel

def steps35 : List Step := [⟨.polynomial 3, [11, 69, 74, 27, 44], ⟨36, true, (5599/50000)⟩⟩, ⟨.polynomial 4, [7, 32, 74, 72, 50], ⟨79, true, (7097/62500)⟩⟩, ⟨.polynomial 55, [12, 56, 33, 57, 49], ⟨589, true, (111781/1000000)⟩⟩, ⟨.polynomial 10, [29, 55, 5, 57, 40], ⟨259, true, (131071/1000000)⟩⟩, ⟨.polynomial 13, [3, 4, 8, 62, 23], ⟨16, true, (162873/1000000)⟩⟩, ⟨.polynomial 14, [79, 60, 15, 66, 51], ⟨358, true, (105727/1000000)⟩⟩, ⟨.polynomial 56, [11, 3, 15, 61, 50], ⟨489, true, (118493/1000000)⟩⟩, ⟨.polynomial 57, [77, 4, 16, 59, 42], ⟨59, true, (55343/500000)⟩⟩]
def state35 : List Endpoint := [⟨59, true, (55343/500000)⟩, ⟨489, true, (118493/1000000)⟩, ⟨358, true, (105727/1000000)⟩, ⟨16, true, (162873/1000000)⟩, ⟨259, true, (131071/1000000)⟩, ⟨589, true, (111781/1000000)⟩, ⟨79, true, (7097/62500)⟩, ⟨36, true, (5599/50000)⟩] ++ state34
theorem checked35 : replayWithCorners facts clauses state34 steps35 = some state35 := by
  decide +kernel

def steps36 : List Step := [⟨.polynomial 58, [68, 60, 9, 62, 44], ⟨359, true, (12659/100000)⟩⟩, ⟨.polynomial 61, [37, 83, 65, 19, 27, 78, 33], ⟨356, true, (204471/1000000)⟩⟩, ⟨.polynomial 20, [68, 19, 10, 84, 11, 79, 53], ⟨369, true, (23907/125000)⟩⟩, ⟨.polynomial 59, [61, 18, 9, 69, 15, 68, 49], ⟨67, true, (5347/50000)⟩⟩, ⟨.polynomial 23, [38, 70, 77, 74, 78, 71, 53], ⟨456, true, (25269/125000)⟩⟩, ⟨.polynomial 24, [79, 70, 76, 75, 38, 71, 54], ⟨467, true, (130829/1000000)⟩⟩, ⟨.polynomial 26, [9, 27, 14, 85, 84, 42, 56], ⟨157, true, (124379/1000000)⟩⟩, ⟨.polynomial 27, [26, 65, 6, 3, 7, 71, 63], ⟨567, true, (21463/200000)⟩⟩]
def state36 : List Endpoint := [⟨567, true, (21463/200000)⟩, ⟨157, true, (124379/1000000)⟩, ⟨467, true, (130829/1000000)⟩, ⟨456, true, (25269/125000)⟩, ⟨67, true, (5347/50000)⟩, ⟨369, true, (23907/125000)⟩, ⟨356, true, (204471/1000000)⟩, ⟨359, true, (12659/100000)⟩] ++ state35
theorem checked36 : replayWithCorners facts clauses state35 steps36 = some state36 := by
  decide +kernel

def steps37 : List Step := [⟨.polynomial 28, [90, 66, 50, 4, 25, 72, 64], ⟨678, true, (104717/1000000)⟩⟩, ⟨.polynomial 33, [16, 5, 73], ⟨37, true, (3899/12500)⟩⟩, ⟨.polynomial 35, [89, 6, 2], ⟨56, true, (61451/200000)⟩⟩, ⟨.polynomial 38, [85, 84, 6], ⟨245, true, (48519/125000)⟩⟩, ⟨.polynomial 39, [86, 83, 6], ⟨247, true, (316829/1000000)⟩⟩, ⟨.polynomial 60, [85, 33, 6], ⟨125, true, (21663/62500)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 0,8, true⟩, [71, 40, 93, 4, 96, 66], ⟨78, false, (502913/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 0,9, true⟩, [72, 41, 94, 5, 96, 15], ⟨79, true, (113627/1000000)⟩⟩]
def state37 : List Endpoint := [⟨79, true, (113627/1000000)⟩, ⟨78, false, (502913/1000000)⟩, ⟨125, true, (21663/62500)⟩, ⟨247, true, (316829/1000000)⟩, ⟨245, true, (48519/125000)⟩, ⟨56, true, (61451/200000)⟩, ⟨37, true, (3899/12500)⟩, ⟨678, true, (104717/1000000)⟩] ++ state36
theorem checked37 : replayWithCorners facts clauses state36 steps37 = some state37 := by
  decide +kernel

def steps38 : List Step := [⟨.barycentric ⟨(0,3,7), 6, 4,8, true⟩, [32, 80, 12, 23, 29, 85, 40], ⟨468, true, (19469/125000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 5,8, true⟩, [33, 81, 13, 24, 35, 19, 40], ⟨568, true, (253651/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 1,9, true⟩, [71, 10, 14, 97, 96, 78, 26], ⟨179, true, (68123/500000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 0,3, false⟩, [71, 1, 96, 8, 38, 101], ⟨36, true, (2241/20000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 3,9, true⟩, [72, 2, 97, 9, 76, 19, 62], ⟨369, false, (399629/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 3,5, false⟩, [71, 79, 5, 17, 40, 19, 20], ⟨357, true, (266741/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 3,9, false⟩, [72, 80, 6, 18, 103, 19], ⟨379, true, (48109/250000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 4,8, true⟩, [73, 81, 7, 19, 36, 6, 24], ⟨478, true, (17417/100000)⟩⟩]
def state38 : List Endpoint := [⟨478, true, (17417/100000)⟩, ⟨379, true, (48109/250000)⟩, ⟨357, true, (266741/1000000)⟩, ⟨369, false, (399629/1000000)⟩, ⟨36, true, (2241/20000)⟩, ⟨179, true, (68123/500000)⟩, ⟨568, true, (253651/1000000)⟩, ⟨468, true, (19469/125000)⟩] ++ state37
theorem checked38 : replayWithCorners facts clauses state37 steps38 = some state38 := by
  decide +kernel

def kept39 : List Endpoint := [⟨478, true, (17417/100000)⟩, ⟨379, true, (48109/250000)⟩, ⟨357, true, (266741/1000000)⟩, ⟨369, false, (399629/1000000)⟩, ⟨36, true, (2241/20000)⟩, ⟨179, true, (68123/500000)⟩, ⟨568, true, (253651/1000000)⟩, ⟨468, true, (19469/125000)⟩, ⟨79, true, (113627/1000000)⟩, ⟨78, false, (502913/1000000)⟩, ⟨125, true, (21663/62500)⟩, ⟨247, true, (316829/1000000)⟩, ⟨245, true, (48519/125000)⟩, ⟨56, true, (61451/200000)⟩, ⟨678, true, (104717/1000000)⟩, ⟨567, true, (21463/200000)⟩, ⟨157, true, (124379/1000000)⟩, ⟨467, true, (130829/1000000)⟩, ⟨456, true, (25269/125000)⟩, ⟨67, true, (5347/50000)⟩, ⟨59, true, (55343/500000)⟩, ⟨16, true, (162873/1000000)⟩, ⟨259, true, (131071/1000000)⟩, ⟨589, true, (111781/1000000)⟩, ⟨237, true, (321127/1000000)⟩, ⟨58, true, (718693/1000000)⟩, ⟨127, true, (129229/1000000)⟩, ⟨146, false, (300173/500000)⟩, ⟨389, true, (56719/500000)⟩, ⟨189, false, (18860437943/27500000000)⟩, ⟨149, false, (13473682823/27500000000)⟩, ⟨145, false, (130285866631/250000000000)⟩, ⟨139, false, (69/100)⟩, ⟨124, false, (169929/200000)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (15793031331/25000000000)⟩, ⟨69, false, (112080910477/250000000000)⟩, ⟨18, false, (724599/1000000)⟩, ⟨58, false, (437477/500000)⟩, ⟨56, false, (1540508779/3125000000)⟩, ⟨48, false, (724599/1000000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (2295727083563/2750000000000)⟩, ⟨35, false, (435929/500000)⟩, ⟨679, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (3163495951/6250000000)⟩, ⟨349, true, (122646907629/500000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (119714133369/250000000000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨39, true, (347/500)⟩, ⟨38, true, (26266767891/250000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked39 : references state38 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 16, 17, 18, 19, 20, 24, 27, 28, 29, 35, 42, 44, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107] = some kept39 := by decide +kernel

def steps39 : List Step := [⟨.barycentric ⟨(0,6,9), 7, 5,8, true⟩, [36, 44, 8, 19, 25, 6, 23], ⟨578, true, (54727/200000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 2,3, false⟩, [10, 15, 64, 20, 70, 25, 63], ⟨236, true, (27037/200000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 2,1, true⟩, [36, 20, 61, 62, 63, 12], ⟨126, true, (28051/200000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 5,9, false⟩, [36, 50, 29, 14, 25, 51, 49], ⟨579, true, (97167/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 2,1, true⟩, [31, 49, 21, 51, 65, 1], ⟨127, true, (64617/500000)⟩⟩, ⟨.polynomial 42, [55, 20], ⟨35, true, (141433/200000)⟩⟩, ⟨.polynomial 43, [21, 20], ⟨58, true, (359441/500000)⟩⟩, ⟨.polynomial 44, [21, 51], ⟨89, true, (704567/1000000)⟩⟩]
def state39 : List Endpoint := [⟨89, true, (704567/1000000)⟩, ⟨58, true, (359441/500000)⟩, ⟨35, true, (141433/200000)⟩, ⟨127, true, (64617/500000)⟩, ⟨579, true, (97167/1000000)⟩, ⟨126, true, (28051/200000)⟩, ⟨236, true, (27037/200000)⟩, ⟨578, true, (54727/200000)⟩] ++ kept39
theorem checked39 : replayWithCorners facts clauses kept39 steps39 = some state39 := by
  decide +kernel

def steps40 : List Step := [⟨.polynomial 45, [51, 73, 10], ⟨37, false, (512117/1000000)⟩⟩, ⟨.polynomial 46, [13, 30, 61], ⟨13, true, (367923/1000000)⟩⟩, ⟨.polynomial 47, [14, 29, 60], ⟨37, true, (31199/100000)⟩⟩, ⟨.polynomial 48, [77, 74, 18], ⟨48, true, (42719/125000)⟩⟩, ⟨.polynomial 49, [31, 20, 56], ⟨69, true, (313567/1000000)⟩⟩, ⟨.polynomial 50, [11, 70, 63], ⟨237, true, (64237/200000)⟩⟩, ⟨.polynomial 51, [72, 9, 30], ⟨125, true, (346613/1000000)⟩⟩, ⟨.polynomial 52, [66, 16, 20], ⟨139, true, (210841/500000)⟩⟩]
def state40 : List Endpoint := [⟨139, true, (210841/500000)⟩, ⟨125, true, (346613/1000000)⟩, ⟨237, true, (64237/200000)⟩, ⟨69, true, (313567/1000000)⟩, ⟨48, true, (42719/125000)⟩, ⟨37, true, (31199/100000)⟩, ⟨13, true, (367923/1000000)⟩, ⟨37, false, (512117/1000000)⟩] ++ state39
theorem checked40 : replayWithCorners facts clauses state39 steps40 = some state40 := by
  decide +kernel

def steps41 : List Step := [⟨.polynomial 53, [61, 21, 60], ⟨169, true, (161123/500000)⟩⟩, ⟨.polynomial 3, [11, 80, 85, 30, 55], ⟨36, true, (112061/1000000)⟩⟩, ⟨.polynomial 4, [7, 38, 85, 83, 61], ⟨79, true, (28409/250000)⟩⟩, ⟨.polynomial 5, [80, 78, 79, 4, 53], ⟨126, true, (4383/31250)⟩⟩, ⟨.polynomial 55, [13, 68, 40, 69, 61], ⟨589, true, (111811/1000000)⟩⟩, ⟨.polynomial 10, [33, 67, 6, 69, 52], ⟨259, true, (131121/1000000)⟩⟩, ⟨.polynomial 12, [83, 67, 2, 69, 49], ⟨127, true, (25847/200000)⟩⟩, ⟨.polynomial 13, [5, 6, 10, 75, 26], ⟨16, true, (163333/1000000)⟩⟩]
def state41 : List Endpoint := [⟨16, true, (163333/1000000)⟩, ⟨127, true, (25847/200000)⟩, ⟨259, true, (131121/1000000)⟩, ⟨589, true, (111811/1000000)⟩, ⟨126, true, (4383/31250)⟩, ⟨79, true, (28409/250000)⟩, ⟨36, true, (112061/1000000)⟩, ⟨169, true, (161123/500000)⟩] ++ state40
theorem checked41 : replayWithCorners facts clauses state40 steps41 = some state41 := by
  decide +kernel

def steps42 : List Step := [⟨.polynomial 14, [92, 73, 17, 79, 64], ⟨358, true, (105751/1000000)⟩⟩, ⟨.polynomial 56, [13, 4, 17, 74, 63], ⟨489, true, (59281/500000)⟩⟩, ⟨.polynomial 57, [90, 5, 18, 72, 55], ⟨59, true, (110701/1000000)⟩⟩, ⟨.polynomial 58, [81, 73, 11, 75, 57], ⟨359, true, (126601/1000000)⟩⟩, ⟨.polynomial 61, [43, 96, 78, 21, 30, 91, 37], ⟨356, true, (204683/1000000)⟩⟩, ⟨.polynomial 20, [81, 21, 12, 97, 13, 92, 66], ⟨369, true, (47819/250000)⟩⟩, ⟨.polynomial 59, [74, 20, 11, 82, 17, 81, 62], ⟨67, true, (107169/1000000)⟩⟩, ⟨.polynomial 23, [43, 83, 90, 87, 91, 84, 66], ⟨456, true, (202153/1000000)⟩⟩]
def state42 : List Endpoint := [⟨456, true, (202153/1000000)⟩, ⟨67, true, (107169/1000000)⟩, ⟨369, true, (47819/250000)⟩, ⟨356, true, (204683/1000000)⟩, ⟨359, true, (126601/1000000)⟩, ⟨59, true, (110701/1000000)⟩, ⟨489, true, (59281/500000)⟩, ⟨358, true, (105751/1000000)⟩] ++ state41
theorem checked42 : replayWithCorners facts clauses state41 steps42 = some state42 := by
  decide +kernel

def kept43 : List Endpoint := [⟨456, true, (202153/1000000)⟩, ⟨67, true, (107169/1000000)⟩, ⟨369, true, (47819/250000)⟩, ⟨356, true, (204683/1000000)⟩, ⟨359, true, (126601/1000000)⟩, ⟨59, true, (110701/1000000)⟩, ⟨489, true, (59281/500000)⟩, ⟨358, true, (105751/1000000)⟩, ⟨16, true, (163333/1000000)⟩, ⟨127, true, (25847/200000)⟩, ⟨259, true, (131121/1000000)⟩, ⟨589, true, (111811/1000000)⟩, ⟨36, true, (112061/1000000)⟩, ⟨169, true, (161123/500000)⟩, ⟨237, true, (64237/200000)⟩, ⟨48, true, (42719/125000)⟩, ⟨37, false, (512117/1000000)⟩, ⟨89, true, (704567/1000000)⟩, ⟨58, true, (359441/500000)⟩, ⟨35, true, (141433/200000)⟩, ⟨579, true, (97167/1000000)⟩, ⟨578, true, (54727/200000)⟩, ⟨478, true, (17417/100000)⟩, ⟨357, true, (266741/1000000)⟩, ⟨247, true, (316829/1000000)⟩, ⟨567, true, (21463/200000)⟩, ⟨467, true, (130829/1000000)⟩, ⟨146, false, (300173/500000)⟩, ⟨389, true, (56719/500000)⟩, ⟨189, false, (18860437943/27500000000)⟩, ⟨149, false, (13473682823/27500000000)⟩, ⟨145, false, (130285866631/250000000000)⟩, ⟨139, false, (69/100)⟩, ⟨124, false, (169929/200000)⟩, ⟨245, false, (69/100)⟩, ⟨69, false, (112080910477/250000000000)⟩, ⟨18, false, (724599/1000000)⟩, ⟨58, false, (437477/500000)⟩, ⟨56, false, (1540508779/3125000000)⟩, ⟨48, false, (724599/1000000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (2295727083563/2750000000000)⟩, ⟨35, false, (435929/500000)⟩, ⟨679, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨349, true, (122646907629/500000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨39, true, (347/500)⟩, ⟨38, true, (26266767891/250000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked43 : references state42 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 14, 15, 18, 20, 23, 24, 25, 26, 28, 31, 32, 34, 43, 47, 49, 59, 60, 61, 62, 63, 64, 65, 66, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 86, 87, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101] = some kept43 := by decide +kernel

def steps43 : List Step := [⟨.polynomial 26, [8, 20, 13, 62, 61, 25, 35], ⟨157, true, (124507/1000000)⟩⟩, ⟨.polynomial 27, [20, 44, 5, 2, 6, 50, 42], ⟨567, true, (26841/250000)⟩⟩, ⟨.polynomial 28, [67, 45, 30, 3, 19, 51, 43], ⟨678, true, (104757/1000000)⟩⟩, ⟨.polynomial 33, [15, 4, 52], ⟨37, true, (31223/100000)⟩⟩, ⟨.polynomial 35, [66, 5, 2], ⟨56, true, (307533/1000000)⟩⟩, ⟨.polynomial 38, [62, 61, 5], ⟨245, true, (388153/1000000)⟩⟩, ⟨.polynomial 60, [61, 15, 5], ⟨125, true, (173371/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 0,8, true⟩, [49, 30, 69, 3, 72, 44], ⟨78, false, (502729/1000000)⟩⟩]
def state43 : List Endpoint := [⟨78, false, (502729/1000000)⟩, ⟨125, true, (173371/500000)⟩, ⟨245, true, (388153/1000000)⟩, ⟨56, true, (307533/1000000)⟩, ⟨37, true, (31223/100000)⟩, ⟨678, true, (104757/1000000)⟩, ⟨567, true, (26841/250000)⟩, ⟨157, true, (124507/1000000)⟩] ++ kept43
theorem checked43 : replayWithCorners facts clauses kept43 steps43 = some state43 := by
  decide +kernel

def steps44 : List Step := [⟨.barycentric ⟨(0,3,5), 7, 0,9, true⟩, [50, 31, 70, 4, 72, 13], ⟨79, true, (14209/125000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 4,8, true⟩, [25, 58, 10, 21, 24, 62, 31], ⟨468, true, (77967/500000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 5,8, true⟩, [26, 59, 11, 22, 28, 17, 31], ⟨568, true, (253831/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 1,9, true⟩, [49, 9, 12, 73, 72, 56, 24], ⟨179, true, (17031/125000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 0,3, false⟩, [49, 1, 72, 7, 31, 77], ⟨36, true, (56047/500000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 3,9, true⟩, [50, 2, 73, 8, 54, 17, 41], ⟨369, false, (199663/500000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 3,5, false⟩, [49, 57, 5, 15, 33, 17, 18], ⟨357, true, (26683/100000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 3,9, false⟩, [50, 58, 6, 16, 79, 17], ⟨379, true, (9623/50000)⟩⟩]
def state44 : List Endpoint := [⟨379, true, (9623/50000)⟩, ⟨357, true, (26683/100000)⟩, ⟨369, false, (199663/500000)⟩, ⟨36, true, (56047/500000)⟩, ⟨179, true, (17031/125000)⟩, ⟨568, true, (253831/1000000)⟩, ⟨468, true, (77967/500000)⟩, ⟨79, true, (14209/125000)⟩] ++ state43
theorem checked44 : replayWithCorners facts clauses state43 steps44 = some state44 := by
  decide +kernel

def steps45 : List Step := [⟨.barycentric ⟨(0,6,9), 7, 4,8, true⟩, [51, 59, 7, 17, 31, 6, 22], ⟨478, true, (2724/15625)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 5,8, true⟩, [52, 60, 8, 18, 35, 6, 28], ⟨578, true, (219/800)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 2,3, false⟩, [10, 15, 78, 19, 84, 32, 77], ⟨236, true, (33803/250000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 2,1, true⟩, [53, 19, 75, 76, 77, 12], ⟨126, true, (140273/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 5,9, false⟩, [53, 66, 29, 44, 30, 67, 65], ⟨579, true, (24293/250000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 2,1, true⟩, [48, 65, 47, 67, 79, 1], ⟨127, true, (129237/1000000)⟩⟩, ⟨.polynomial 42, [71, 20], ⟨35, true, (353607/500000)⟩⟩, ⟨.polynomial 43, [21, 20], ⟨58, true, (718971/1000000)⟩⟩]
def state45 : List Endpoint := [⟨58, true, (718971/1000000)⟩, ⟨35, true, (353607/500000)⟩, ⟨127, true, (129237/1000000)⟩, ⟨579, true, (24293/250000)⟩, ⟨126, true, (140273/1000000)⟩, ⟨236, true, (33803/250000)⟩, ⟨578, true, (219/800)⟩, ⟨478, true, (2724/15625)⟩] ++ state44
theorem checked45 : replayWithCorners facts clauses state44 steps45 = some state45 := by
  decide +kernel

def steps46 : List Step := [⟨.polynomial 44, [21, 67], ⟨89, true, (704607/1000000)⟩⟩, ⟨.polynomial 45, [67, 87, 10], ⟨37, false, (128007/250000)⟩⟩, ⟨.polynomial 46, [13, 34, 77], ⟨13, true, (368427/1000000)⟩⟩, ⟨.polynomial 47, [14, 28, 76], ⟨37, true, (312263/1000000)⟩⟩, ⟨.polynomial 48, [91, 88, 18], ⟨48, true, (170967/500000)⟩⟩, ⟨.polynomial 49, [30, 20, 72], ⟨69, true, (313841/1000000)⟩⟩, ⟨.polynomial 50, [11, 84, 79], ⟨237, true, (80303/250000)⟩⟩, ⟨.polynomial 51, [86, 9, 30], ⟨125, true, (43343/125000)⟩⟩]
def state46 : List Endpoint := [⟨125, true, (43343/125000)⟩, ⟨237, true, (80303/250000)⟩, ⟨69, true, (313841/1000000)⟩, ⟨48, true, (170967/500000)⟩, ⟨37, true, (312263/1000000)⟩, ⟨13, true, (368427/1000000)⟩, ⟨37, false, (128007/250000)⟩, ⟨89, true, (704607/1000000)⟩] ++ state45
theorem checked46 : replayWithCorners facts clauses state45 steps46 = some state46 := by
  decide +kernel

def kept47 : List Endpoint := [⟨125, true, (43343/125000)⟩, ⟨237, true, (80303/250000)⟩, ⟨69, true, (313841/1000000)⟩, ⟨48, true, (170967/500000)⟩, ⟨37, true, (312263/1000000)⟩, ⟨13, true, (368427/1000000)⟩, ⟨37, false, (128007/250000)⟩, ⟨89, true, (704607/1000000)⟩, ⟨58, true, (718971/1000000)⟩, ⟨35, true, (353607/500000)⟩, ⟨127, true, (129237/1000000)⟩, ⟨579, true, (24293/250000)⟩, ⟨578, true, (219/800)⟩, ⟨478, true, (2724/15625)⟩, ⟨379, true, (9623/50000)⟩, ⟨357, true, (26683/100000)⟩, ⟨369, false, (199663/500000)⟩, ⟨179, true, (17031/125000)⟩, ⟨78, false, (502729/1000000)⟩, ⟨245, true, (388153/1000000)⟩, ⟨56, true, (307533/1000000)⟩, ⟨567, true, (26841/250000)⟩, ⟨456, true, (202153/1000000)⟩, ⟨59, true, (110701/1000000)⟩, ⟨247, true, (316829/1000000)⟩, ⟨467, true, (130829/1000000)⟩, ⟨146, false, (300173/500000)⟩, ⟨389, true, (56719/500000)⟩, ⟨189, false, (18860437943/27500000000)⟩, ⟨149, false, (13473682823/27500000000)⟩, ⟨145, false, (130285866631/250000000000)⟩, ⟨139, false, (69/100)⟩, ⟨124, false, (169929/200000)⟩, ⟨245, false, (69/100)⟩, ⟨69, false, (112080910477/250000000000)⟩, ⟨18, false, (724599/1000000)⟩, ⟨58, false, (437477/500000)⟩, ⟨48, false, (724599/1000000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (2295727083563/2750000000000)⟩, ⟨35, false, (435929/500000)⟩, ⟨679, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨349, true, (122646907629/500000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨39, true, (347/500)⟩, ⟨38, true, (26266767891/250000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked47 : references state46 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 14, 15, 16, 17, 18, 20, 24, 26, 27, 30, 32, 37, 56, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98] = some kept47 := by decide +kernel

def steps47 : List Step := [⟨.polynomial 52, [48, 14, 17], ⟨139, true, (105427/250000)⟩⟩, ⟨.polynomial 53, [43, 18, 42], ⟨169, true, (40281/125000)⟩⟩, ⟨.polynomial 3, [11, 60, 65, 22, 38], ⟨36, true, (1121/10000)⟩⟩, ⟨.polynomial 4, [7, 26, 65, 63, 43], ⟨79, true, (28419/250000)⟩⟩, ⟨.polynomial 55, [12, 49, 27, 50, 42], ⟨589, true, (4473/40000)⟩⟩, ⟨.polynomial 10, [24, 48, 5, 50, 35], ⟨259, true, (26229/200000)⟩⟩, ⟨.polynomial 13, [3, 4, 8, 55, 22], ⟨16, true, (163553/1000000)⟩⟩, ⟨.polynomial 14, [70, 53, 15, 58, 44], ⟨358, true, (52881/500000)⟩⟩]
def state47 : List Endpoint := [⟨358, true, (52881/500000)⟩, ⟨16, true, (163553/1000000)⟩, ⟨259, true, (26229/200000)⟩, ⟨589, true, (4473/40000)⟩, ⟨79, true, (28419/250000)⟩, ⟨36, true, (1121/10000)⟩, ⟨169, true, (40281/125000)⟩, ⟨139, true, (105427/250000)⟩] ++ kept47
theorem checked47 : replayWithCorners facts clauses kept47 steps47 = some state47 := by
  decide +kernel

def steps48 : List Step := [⟨.polynomial 56, [11, 3, 15, 54, 44], ⟨489, true, (23719/200000)⟩⟩, ⟨.polynomial 57, [68, 4, 16, 52, 37], ⟨59, true, (110709/1000000)⟩⟩, ⟨.polynomial 58, [60, 53, 9, 55, 39], ⟨359, true, (63303/500000)⟩⟩, ⟨.polynomial 61, [32, 74, 58, 19, 26, 69, 29], ⟨356, true, (102401/500000)⟩⟩, ⟨.polynomial 20, [61, 19, 10, 75, 11, 70, 47], ⟨369, true, (38257/200000)⟩⟩, ⟨.polynomial 59, [54, 18, 9, 62, 15, 61, 44], ⟨67, true, (107279/1000000)⟩⟩, ⟨.polynomial 26, [7, 25, 12, 74, 73, 35, 48], ⟨157, true, (124567/1000000)⟩⟩, ⟨.polynomial 27, [24, 56, 4, 1, 5, 62, 54], ⟨567, true, (26847/250000)⟩⟩]
def state48 : List Endpoint := [⟨567, true, (26847/250000)⟩, ⟨157, true, (124567/1000000)⟩, ⟨67, true, (107279/1000000)⟩, ⟨369, true, (38257/200000)⟩, ⟨356, true, (102401/500000)⟩, ⟨359, true, (63303/500000)⟩, ⟨59, true, (110709/1000000)⟩, ⟨489, true, (23719/200000)⟩] ++ state47
theorem checked48 : replayWithCorners facts clauses state47 steps48 = some state48 := by
  decide +kernel

def steps49 : List Step := [⟨.polynomial 28, [79, 57, 43, 2, 23, 63, 55], ⟨678, true, (104777/1000000)⟩⟩, ⟨.polynomial 33, [14, 3, 64], ⟨37, true, (312379/1000000)⟩⟩, ⟨.polynomial 35, [78, 4, 2], ⟨56, true, (307667/1000000)⟩⟩, ⟨.polynomial 60, [72, 29, 4], ⟨125, true, (86701/250000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 0,8, true⟩, [60, 35, 80, 2, 83, 56], ⟨78, false, (502639/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 0,9, true⟩, [61, 36, 81, 3, 83, 11], ⟨79, true, (56847/500000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 4,8, true⟩, [28, 69, 8, 19, 25, 73, 35], ⟨468, true, (156021/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 5,8, true⟩, [29, 70, 9, 20, 31, 15, 35], ⟨568, true, (253917/1000000)⟩⟩]
def state49 : List Endpoint := [⟨568, true, (253917/1000000)⟩, ⟨468, true, (156021/1000000)⟩, ⟨79, true, (56847/500000)⟩, ⟨78, false, (502639/1000000)⟩, ⟨125, true, (86701/250000)⟩, ⟨56, true, (307667/1000000)⟩, ⟨37, true, (312379/1000000)⟩, ⟨678, true, (104777/1000000)⟩] ++ state48
theorem checked49 : replayWithCorners facts clauses state48 steps49 = some state49 := by
  decide +kernel

def steps50 : List Step := [⟨.barycentric ⟨(0,8,5), 6, 0,3, false⟩, [60, 0, 82, 5, 33, 87], ⟨36, true, (28029/250000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 3,9, true⟩, [61, 1, 83, 6, 64, 14, 52], ⟨369, false, (19959/50000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 3,5, false⟩, [60, 67, 4, 12, 35, 14, 15], ⟨357, true, (266877/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 3,9, false⟩, [61, 68, 5, 13, 89, 14], ⟨379, true, (24059/125000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 4,8, true⟩, [62, 69, 6, 14, 31, 5, 19], ⟨478, true, (34883/200000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 5,8, true⟩, [63, 70, 7, 15, 37, 5, 24], ⟨578, true, (54761/200000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 2,3, false⟩, [9, 13, 88, 16, 94, 31, 87], ⟨236, true, (16903/125000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 2,1, true⟩, [64, 53, 85, 86, 87, 11], ⟨126, true, (70141/500000)⟩⟩]
def state50 : List Endpoint := [⟨126, true, (70141/500000)⟩, ⟨236, true, (16903/125000)⟩, ⟨578, true, (54761/200000)⟩, ⟨478, true, (34883/200000)⟩, ⟨379, true, (24059/125000)⟩, ⟨357, true, (266877/1000000)⟩, ⟨369, false, (19959/50000)⟩, ⟨36, true, (28029/250000)⟩] ++ state49
theorem checked50 : replayWithCorners facts clauses state49 steps50 = some state50 := by
  decide +kernel

def kept51 : List Endpoint := [⟨126, true, (70141/500000)⟩, ⟨236, true, (16903/125000)⟩, ⟨578, true, (54761/200000)⟩, ⟨478, true, (34883/200000)⟩, ⟨379, true, (24059/125000)⟩, ⟨357, true, (266877/1000000)⟩, ⟨369, false, (19959/50000)⟩, ⟨36, true, (28029/250000)⟩, ⟨468, true, (156021/1000000)⟩, ⟨79, true, (56847/500000)⟩, ⟨78, false, (502639/1000000)⟩, ⟨56, true, (307667/1000000)⟩, ⟨678, true, (104777/1000000)⟩, ⟨567, true, (26847/250000)⟩, ⟨67, true, (107279/1000000)⟩, ⟨59, true, (110709/1000000)⟩, ⟨16, true, (163553/1000000)⟩, ⟨259, true, (26229/200000)⟩, ⟨169, true, (40281/125000)⟩, ⟨127, true, (129237/1000000)⟩, ⟨179, true, (17031/125000)⟩, ⟨456, true, (202153/1000000)⟩, ⟨247, true, (316829/1000000)⟩, ⟨467, true, (130829/1000000)⟩, ⟨146, false, (300173/500000)⟩, ⟨389, true, (56719/500000)⟩, ⟨189, false, (18860437943/27500000000)⟩, ⟨149, false, (13473682823/27500000000)⟩, ⟨139, false, (69/100)⟩, ⟨124, false, (169929/200000)⟩, ⟨245, false, (69/100)⟩, ⟨69, false, (112080910477/250000000000)⟩, ⟨58, false, (437477/500000)⟩, ⟨48, false, (724599/1000000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (2295727083563/2750000000000)⟩, ⟨35, false, (435929/500000)⟩, ⟨679, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨349, true, (122646907629/500000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨39, true, (347/500)⟩, ⟨38, true, (26266767891/250000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked51 : references state50 [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 13, 15, 16, 18, 22, 25, 26, 30, 42, 49, 54, 56, 57, 58, 59, 60, 61, 63, 64, 65, 66, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96] = some kept51 := by decide +kernel

def steps51 : List Step := [⟨.barycentric ⟨(2,4,1), 7, 5,9, false⟩, [29, 40, 19, 22, 17, 41, 39], ⟨579, true, (3887/40000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 2,1, true⟩, [25, 39, 24, 41, 53, 1], ⟨127, true, (129239/1000000)⟩⟩, ⟨.polynomial 42, [45, 15], ⟨35, true, (353619/500000)⟩⟩, ⟨.polynomial 43, [16, 15], ⟨58, true, (143803/200000)⟩⟩, ⟨.polynomial 44, [16, 41], ⟨89, true, (704627/1000000)⟩⟩, ⟨.polynomial 45, [41, 61, 10], ⟨37, false, (511981/1000000)⟩⟩, ⟨.polynomial 46, [13, 22, 51], ⟨13, true, (368669/1000000)⟩⟩, ⟨.polynomial 47, [14, 21, 50], ⟨37, true, (62479/200000)⟩⟩]
def state51 : List Endpoint := [⟨37, true, (62479/200000)⟩, ⟨13, true, (368669/1000000)⟩, ⟨37, false, (511981/1000000)⟩, ⟨89, true, (704627/1000000)⟩, ⟨58, true, (143803/200000)⟩, ⟨35, true, (353619/500000)⟩, ⟨127, true, (129239/1000000)⟩, ⟨579, true, (3887/40000)⟩] ++ kept51
theorem checked51 : replayWithCorners facts clauses kept51 steps51 = some state51 := by
  decide +kernel

def steps52 : List Step := [⟨.polynomial 48, [65, 62, 16], ⟨48, true, (342021/1000000)⟩⟩, ⟨.polynomial 49, [23, 18, 46], ⟨69, true, (313973/1000000)⟩⟩, ⟨.polynomial 50, [11, 58, 53], ⟨237, true, (40153/125000)⟩⟩, ⟨.polynomial 52, [55, 15, 31], ⟨139, true, (10543/25000)⟩⟩, ⟨.polynomial 3, [9, 66, 71, 23, 44], ⟨36, true, (56059/500000)⟩⟩, ⟨.polynomial 4, [5, 28, 71, 69, 49], ⟨79, true, (3553/31250)⟩⟩, ⟨.polynomial 55, [10, 55, 29, 56, 48], ⟨589, true, (13979/125000)⟩⟩, ⟨.polynomial 13, [2, 33, 5, 60, 21], ⟨16, true, (81829/500000)⟩⟩]
def state52 : List Endpoint := [⟨16, true, (81829/500000)⟩, ⟨589, true, (13979/125000)⟩, ⟨79, true, (3553/31250)⟩, ⟨36, true, (56059/500000)⟩, ⟨139, true, (10543/25000)⟩, ⟨237, true, (40153/125000)⟩, ⟨69, true, (313973/1000000)⟩, ⟨48, true, (342021/1000000)⟩] ++ state51
theorem checked52 : replayWithCorners facts clauses state51 steps52 = some state52 := by
  decide +kernel

def steps53 : List Step := [⟨.polynomial 14, [75, 58, 12, 63, 49], ⟨358, true, (13221/125000)⟩⟩, ⟨.polynomial 57, [72, 2, 12, 56, 43], ⟨59, true, (13839/125000)⟩⟩, ⟨.polynomial 58, [64, 57, 6, 59, 45], ⟨359, true, (7913/62500)⟩⟩, ⟨.polynomial 61, [32, 78, 62, 15, 24, 73, 29], ⟨356, true, (10243/50000)⟩⟩, ⟨.polynomial 59, [57, 13, 6, 65, 10, 64, 48], ⟨67, true, (26833/250000)⟩⟩, ⟨.polynomial 26, [5, 20, 39, 77, 76, 34, 52], ⟨157, true, (31149/250000)⟩⟩, ⟨.polynomial 27, [19, 59, 3, 1, 4, 65, 57], ⟨567, true, (107399/1000000)⟩⟩, ⟨.polynomial 28, [82, 60, 48, 2, 18, 66, 58], ⟨678, true, (52393/500000)⟩⟩]
def state53 : List Endpoint := [⟨678, true, (52393/500000)⟩, ⟨567, true, (107399/1000000)⟩, ⟨157, true, (31149/250000)⟩, ⟨67, true, (26833/250000)⟩, ⟨356, true, (10243/50000)⟩, ⟨359, true, (7913/62500)⟩, ⟨59, true, (13839/125000)⟩, ⟨358, true, (13221/125000)⟩] ++ state52
theorem checked53 : replayWithCorners facts clauses state52 steps53 = some state53 := by
  decide +kernel

def kept54 : List Endpoint := [⟨678, true, (52393/500000)⟩, ⟨567, true, (107399/1000000)⟩, ⟨157, true, (31149/250000)⟩, ⟨67, true, (26833/250000)⟩, ⟨356, true, (10243/50000)⟩, ⟨359, true, (7913/62500)⟩, ⟨59, true, (13839/125000)⟩, ⟨358, true, (13221/125000)⟩, ⟨16, true, (81829/500000)⟩, ⟨36, true, (56059/500000)⟩, ⟨237, true, (40153/125000)⟩, ⟨48, true, (342021/1000000)⟩, ⟨37, false, (511981/1000000)⟩, ⟨58, true, (143803/200000)⟩, ⟨35, true, (353619/500000)⟩, ⟨127, true, (129239/1000000)⟩, ⟨578, true, (54761/200000)⟩, ⟨478, true, (34883/200000)⟩, ⟨357, true, (266877/1000000)⟩, ⟨169, true, (40281/125000)⟩, ⟨456, true, (202153/1000000)⟩, ⟨389, true, (56719/500000)⟩, ⟨189, false, (18860437943/27500000000)⟩, ⟨139, false, (69/100)⟩, ⟨245, false, (69/100)⟩, ⟨69, false, (112080910477/250000000000)⟩, ⟨58, false, (437477/500000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (2295727083563/2750000000000)⟩, ⟨35, false, (435929/500000)⟩, ⟨679, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨39, true, (347/500)⟩, ⟨38, true, (26266767891/250000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked54 : references state53 [0, 1, 2, 3, 4, 5, 6, 7, 8, 11, 13, 15, 18, 20, 21, 22, 26, 27, 29, 42, 45, 49, 50, 52, 54, 55, 56, 58, 59, 60, 61, 63, 64, 65, 66, 67, 68, 69, 71, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84] = some kept54 := by decide +kernel

def steps54 : List Step := [⟨.polynomial 33, [9, 3, 35], ⟨37, true, (6249/20000)⟩⟩, ⟨.polynomial 35, [47, 4, 2], ⟨56, true, (307731/1000000)⟩⟩, ⟨.polynomial 60, [41, 17, 4], ⟨125, true, (69367/200000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 0,8, true⟩, [32, 21, 49, 2, 52, 29], ⟨78, false, (7853/15625)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 0,9, true⟩, [33, 22, 50, 3, 52, 10], ⟨79, true, (14213/125000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 4,8, true⟩, [17, 40, 8, 14, 16, 43, 22], ⟨468, true, (78031/500000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 5,8, true⟩, [18, 41, 9, 15, 19, 13, 22], ⟨568, true, (6349/25000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 0,3, false⟩, [33, 0, 51, 5, 21, 56], ⟨36, true, (56063/500000)⟩⟩]
def state54 : List Endpoint := [⟨36, true, (56063/500000)⟩, ⟨568, true, (6349/25000)⟩, ⟨468, true, (78031/500000)⟩, ⟨79, true, (14213/125000)⟩, ⟨78, false, (7853/15625)⟩, ⟨125, true, (69367/200000)⟩, ⟨56, true, (307731/1000000)⟩, ⟨37, true, (6249/20000)⟩] ++ kept54
theorem checked54 : replayWithCorners facts clauses kept54 steps54 = some state54 := by
  decide +kernel

def steps55 : List Step := [⟨.barycentric ⟨(0,8,5), 6, 3,9, true⟩, [34, 1, 52, 6, 36, 13, 29], ⟨369, false, (399111/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 3,5, false⟩, [34, 39, 4, 12, 23, 13, 14], ⟨357, true, (266899/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 2,3, false⟩, [6, 10, 54, 13, 60, 20, 53], ⟨236, true, (13523/100000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 2,1, true⟩, [35, 31, 51, 52, 53, 8], ⟨126, true, (70143/500000)⟩⟩, ⟨.polynomial 42, [47, 13], ⟨35, true, (707249/1000000)⟩⟩, ⟨.polynomial 43, [14, 13], ⟨58, true, (143807/200000)⟩⟩, ⟨.polynomial 44, [14, 44], ⟨89, true, (176159/250000)⟩⟩, ⟨.polynomial 46, [7, 23, 52], ⟨13, true, (23049/62500)⟩⟩]
def state55 : List Endpoint := [⟨13, true, (23049/62500)⟩, ⟨89, true, (176159/250000)⟩, ⟨58, true, (143807/200000)⟩, ⟨35, true, (707249/1000000)⟩, ⟨126, true, (70143/500000)⟩, ⟨236, true, (13523/100000)⟩, ⟨357, true, (266899/1000000)⟩, ⟨369, false, (399111/1000000)⟩] ++ state54
theorem checked55 : replayWithCorners facts clauses state54 steps55 = some state55 := by
  decide +kernel

def steps56 : List Step := [⟨.polynomial 47, [8, 19, 51], ⟨37, true, (156229/500000)⟩⟩, ⟨.polynomial 48, [64, 61, 11], ⟨48, true, (171031/500000)⟩⟩, ⟨.polynomial 49, [21, 13, 48], ⟨69, true, (78509/250000)⟩⟩, ⟨.polynomial 62, [8, 7, 56], ⟨123, true, (92129/250000)⟩⟩, ⟨.polynomial 3, [7, 64, 69, 18, 46], ⟨36, true, (112127/1000000)⟩⟩, ⟨.polynomial 4, [4, 27, 69, 67, 50], ⟨79, true, (22741/200000)⟩⟩, ⟨.polynomial 55, [8, 55, 28, 56, 49], ⟨589, true, (22367/200000)⟩⟩, ⟨.polynomial 13, [2, 42, 4, 60, 14], ⟨16, true, (40927/250000)⟩⟩]
def state56 : List Endpoint := [⟨16, true, (40927/250000)⟩, ⟨589, true, (22367/200000)⟩, ⟨79, true, (22741/200000)⟩, ⟨36, true, (112127/1000000)⟩, ⟨123, true, (92129/250000)⟩, ⟨69, true, (78509/250000)⟩, ⟨48, true, (171031/500000)⟩, ⟨37, true, (156229/500000)⟩] ++ state55
theorem checked56 : replayWithCorners facts clauses state55 steps56 = some state56 := by
  decide +kernel

def kept57 : List Endpoint := [⟨16, true, (40927/250000)⟩, ⟨589, true, (22367/200000)⟩, ⟨79, true, (22741/200000)⟩, ⟨36, true, (112127/1000000)⟩, ⟨123, true, (92129/250000)⟩, ⟨69, true, (78509/250000)⟩, ⟨48, true, (171031/500000)⟩, ⟨13, true, (23049/62500)⟩, ⟨89, true, (176159/250000)⟩, ⟨58, true, (143807/200000)⟩, ⟨236, true, (13523/100000)⟩, ⟨357, true, (266899/1000000)⟩, ⟨78, false, (7853/15625)⟩, ⟨567, true, (107399/1000000)⟩, ⟨169, true, (40281/125000)⟩, ⟨189, false, (18860437943/27500000000)⟩, ⟨139, false, (69/100)⟩, ⟨35, false, (435929/500000)⟩, ⟨679, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨39, true, (347/500)⟩, ⟨38, true, (26266767891/250000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked57 : references state56 [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 13, 14, 20, 25, 43, 46, 47, 53, 54, 55, 56, 59, 60, 61, 62, 64, 66, 67, 68, 69, 70, 72, 73, 74] = some kept57 := by decide +kernel

def steps57 : List Step := [⟨.polynomial 57, [29, 1, 8, 19, 15], ⟨59, true, (55357/500000)⟩⟩, ⟨.polynomial 61, [14, 33, 22, 10, 12, 29, 13], ⟨356, true, (204889/1000000)⟩⟩, ⟨.polynomial 59, [20, 9, 4, 25, 7, 24, 18], ⟨67, true, (107357/1000000)⟩⟩, ⟨.polynomial 32, [6, 3, 26], ⟨13, true, (73767/200000)⟩⟩, ⟨.polynomial 33, [7, 1, 25], ⟨37, true, (78121/250000)⟩⟩, ⟨.polynomial 63, [15, 30, 3], ⟨235, true, (433119/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 0,9, true⟩, [23, 17, 36, 1, 37, 5], ⟨79, true, (113709/1000000)⟩⟩]
def state57 : List Endpoint := [⟨79, true, (113709/1000000)⟩, ⟨235, true, (433119/1000000)⟩, ⟨37, true, (78121/250000)⟩, ⟨13, true, (73767/200000)⟩, ⟨67, true, (107357/1000000)⟩, ⟨356, true, (204889/1000000)⟩, ⟨59, true, (55357/500000)⟩] ++ kept57
theorem checked57 : replayWithCorners facts clauses kept57 steps57 = some state57 := by
  decide +kernel

def factor0 : Polynomial := [(-1,[0, 1]), (1,[0, 2]), ((-93/1000),[])]
def factor1 : Polynomial := [(1,[2, 13]), (-1,[0, 2]), (1,[0, 12]), ((-347/500),[])]
def factor2 : Polynomial := [(1,[2, 5]), (-1,[0, 2]), ((-73767/200000),[])]
def factor3 : Polynomial := [(-1,[11]), (1,[0]), (1,[3, 10]), (-1,[0, 10]), ((-171031/500000),[])]
def factor4 : Polynomial := [(-1,[4, 11]), (1,[0, 4]), (1,[10]), (-1,[0, 10]), ((-143807/200000),[])]
def factor5 : Polynomial := [(1,[2, 11]), (-1,[1, 11]), ((-93/1000),[])]
def factor6 : Polynomial := [(1,[2]), (-1,[1]), ((-433119/1000000),[])]
def factor7 : Polynomial := [(1,[2, 5]), (-1,[1, 5]), ((-92129/250000),[])]
def factor8 : Polynomial := [(1,[5]), (-1,[1, 5]), (1,[1, 3]), ((-347/500),[])]
def factor9 : Polynomial := [(-1,[11]), (1,[2, 11]), (1,[3, 10]), (-1,[2, 3]), ((-93/1000),[])]
def factor10 : Polynomial := [(1,[4, 13]), (1,[5, 12]), (-1,[4, 5]), (-1,[12]), ((-93/1000),[])]
def factor11 : Polynomial := [(1,[6, 13]), (-1,[5, 6]), (-1,[7, 12]), (1,[5, 12]), ((-40281/125000),[])]
def factor12 : Polynomial := [(-1,[2, 7]), (-1,[5, 6]), (1,[2, 5]), ((-93/1000),[])]
def factor13 : Polynomial := [(-1,[8, 13]), (1,[7, 8]), (1,[6, 13]), (1,[9, 12]), (-1,[6, 9]), (-1,[7, 12]), ((-93/1000),[])]
def factor14 : Polynomial := [(-1,[9]), (-1,[5, 8]), (1,[5]), (1,[3, 8]), ((-93/1000),[])]
def factor15 : Polynomial := [(-1,[6, 11]), (1,[0, 6]), (1,[7, 10]), (-1,[0, 10]), ((-93/1000),[])]
def factor16 : Polynomial := [(1,[8, 13]), (-1,[0, 8]), (-1,[9, 12]), (1,[0, 12]), ((-113709/1000000),[])]
def factor17 : Polynomial := [(1,[2]),(-1,[4])]
def factor18 : Polynomial := [(1,[0, 2]), (-1,[0, 1]), ((-93/1000),[])]
def factor19 : Polynomial := [(1,[2, 11]), (-1,[1, 11]), ((-93/1000),[])]
def factor20 : Polynomial := [(1,[4]), (-1,[12]), (-1,[3, 4]), (1,[3, 12]), ((-93/1000),[])]
def factor21 : Polynomial := [(1,[4]), (-1,[12]), (-1,[4, 5]), (1,[5, 12]), ((-93/1000),[])]
def factor22 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor23 : Polynomial := [(1,[9]), (-1,[7]), ((-62/251),[])]
namespace CoordinateRelation24
def rel : Relation := Relation.quad (0,2,6,9) [7] false
end CoordinateRelation24
def factor24 : Polynomial := [(1,[1, 7]), (-1,[0, 1]), (1,[6, 13]), (-1,[7, 12]), (1,[0, 12]), ((-449/1000),[])]
def factor25 : Polynomial := [(-1,[4, 7]), (1,[1, 7]), (1,[6]), (-1,[1]), ((-93/1000),[])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13, factor14, factor15, factor16, factor17, factor18, factor19, factor20, factor21, factor22, factor23, factor24, factor25]
theorem coordinateFactors_hold (p : MixedPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state57, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
  · have he := hb (⟨23, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,3) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,3)) at he
    rw [← hsg] at he
    unfold factor0
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨39, true, (347/500)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,9) true hs (by decide) (by decide +kernel)
    change (((347/500):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,9)) at he
    rw [← hsg] at he
    unfold factor1
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨13, true, (73767/200000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,1) true hs (by decide) (by decide +kernel)
    change (((73767/200000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,1)) at he
    rw [← hsg] at he
    unfold factor2
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨48, true, (171031/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,8) false hs (by decide) (by decide +kernel)
    change (((171031/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,8)) at he
    rw [← hsg] at he
    unfold factor3
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨58, true, (143807/200000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,5,8) false hs (by decide) (by decide +kernel)
    change (((143807/200000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,5,8)) at he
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
  · have he := hb (⟨235, true, (433119/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,5) true hs (by decide) (by decide +kernel)
    change (((433119/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,5)) at he
    rw [← hsg] at he
    unfold factor6
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨123, true, (92129/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,1) true hs (by decide) (by decide +kernel)
    change (((92129/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,1)) at he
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
  · have he := hb (⟨348, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,8) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,8)) at he
    rw [← hsg] at he
    unfold factor9
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨159, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,1,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,1,9)) at he
    rw [← hsg] at he
    unfold factor10
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨169, true, (40281/125000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (1,6,9) true hs (by decide) (by decide +kernel)
    change (((40281/125000):ℚ):ℝ) ≤ areaVars W (areaIndex (1,6,9)) at he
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
  · have he := hb (⟨679, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (6,7,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (6,7,9)) at he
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
    have hsg := signed_areaVars_index (0,6,8) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,6,8)) at he
    rw [← hsg] at he
    unfold factor15
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨79, true, (113709/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,7,9) true hs (by decide) (by decide +kernel)
    change (((113709/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,7,9)) at he
    rw [← hsg] at he
    unfold factor16
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.2.2
    unfold factor17
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.projected_budgets.2.t2
    unfold factor18
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t3
    unfold factor19
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t6
    unfold factor20
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t7
    unfold factor21
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t1
    unfold factor22
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.bc_separation.1 (Bracket.read_sound (b := (6,7,2)) (sg := true) hs (by decide +kernel)) (Bracket.read_sound (b := (6,7,3)) (sg := false) hs (by decide +kernel))
    unfold factor23
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical] at he ⊢
    nlinarith only [he]
  · have hr := quad_cost_clause p.domain hs (0,2,6,9) [7] false (by decide +kernel)
    change Clause.Holds (areaVars W) [(CoordinateRelation24.rel.index facts true).getD []] at hr
    have hel : (CoordinateRelation24.rel.index facts true).getD [] = (CoordinateRelation24.rel.terms.index facts).getD [] := by decide +kernel
    rw [hel] at hr
    have hrel := nonneg_of_index_clause (p := CoordinateRelation24.rel.terms) hs (by decide +kernel) hr
    unfold factor24
    norm_num [CoordinateRelation24.rel,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]
  · have he := hb (⟨256, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,5,6) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,5,6)) at he
    rw [← hsg] at he
    unfold factor25
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]

def terminalBox : Box := [((25049/200000),(21219/50000)), ((128829/1000000),(217183/500000)), ((710951/1000000),(217817/250000)), ((233633/500000),(105891/125000)), ((120483/250000),(217817/250000)), ((4603/8000),(105891/125000)), ((356899/1000000),(107463/200000)), ((8729/40000),(394053/1000000)), ((216173/1000000),(444653/1000000)), ((116309/250000),(754653/1000000)), ((863367/1000000),1), ((25049/200000),(90027/200000)), ((65729/250000),(31657/55000)), ((41947/50000),1)]

def box0 : Box := [((62541/500000),(426601/1000000)), ((64173/500000),(438739/1000000)), ((710929/1000000),(435929/500000)), ((116777/250000),(169929/200000)), ((18797/40000),(435929/500000)), ((142661/250000),(169929/200000)), ((353213/1000000),(53931/100000)), ((109001/500000),(400321/1000000)), ((53443/250000),(89103/200000)), ((465013/1000000),(378879/500000)), ((431353/500000),1), ((62541/500000),(456801/1000000)), ((126661/500000),(31657/55000)), ((419253/500000),1)]
def cutGroup0 : List Cut := [⟨0,0,true,(62541/500000)⟩, ⟨1,2,true,(710929/1000000)⟩, ⟨1,13,true,(419253/500000)⟩, ⟨2,0,false,(426601/1000000)⟩, ⟨3,3,true,(116777/250000)⟩, ⟨4,11,false,(456801/1000000)⟩, ⟨5,11,true,(62541/500000)⟩, ⟨6,1,false,(438739/1000000)⟩]
theorem cutCheck0 : refineBox coordinateFactors Stage0.terminalBox cutGroup0 = some box0 := by
  decide +kernel

def box1 : Box := [((62541/500000),(426601/1000000)), ((64173/500000),(438129/1000000)), ((710929/1000000),(871647/1000000)), ((116777/250000),(169929/200000)), ((470933/1000000),(435929/500000)), ((572633/1000000),(169929/200000)), ((353213/1000000),(538543/1000000)), ((109001/500000),(199327/500000)), ((53443/250000),(89103/200000)), ((465013/1000000),(378879/500000)), ((431471/500000),1), ((62541/500000),(456801/1000000)), ((258761/1000000),(31657/55000)), ((419253/500000),1)]
def cutGroup1 : List Cut := [⟨7,1,false,(438129/1000000)⟩, ⟨8,5,true,(572633/1000000)⟩, ⟨9,2,false,(871647/1000000)⟩, ⟨9,10,true,(431471/500000)⟩, ⟨10,4,true,(470933/1000000)⟩, ⟨11,12,true,(258761/1000000)⟩, ⟨12,6,false,(538543/1000000)⟩, ⟨12,7,false,(199327/500000)⟩]
theorem cutCheck1 : refineBox coordinateFactors box0 cutGroup1 = some box1 := by
  decide +kernel

def box2 : Box := [((125117/1000000),(426601/1000000)), ((64173/500000),(438129/1000000)), ((710929/1000000),(871647/1000000)), ((116777/250000),(848259/1000000)), ((470933/1000000),(871647/1000000)), ((572633/1000000),(169929/200000)), ((353213/1000000),(538543/1000000)), ((109041/500000),(199327/500000)), ((215641/1000000),(445183/1000000)), ((465013/1000000),(151329/200000)), ((431471/500000),1), ((125117/1000000),(456801/1000000)), ((258761/1000000),(31657/55000)), ((419253/500000),1)]
def cutGroup2 : List Cut := [⟨13,8,false,(445183/1000000)⟩, ⟨14,9,false,(151329/200000)⟩, ⟨15,7,true,(109041/500000)⟩, ⟨16,8,true,(215641/1000000)⟩, ⟨17,4,false,(871647/1000000)⟩, ⟨18,0,true,(125117/1000000)⟩, ⟨19,11,true,(125117/1000000)⟩, ⟨20,3,false,(848259/1000000)⟩]
theorem cutCheck2 : refineBox coordinateFactors box1 cutGroup2 = some box2 := by
  decide +kernel

def box3 : Box := [((125161/1000000),(426601/1000000)), ((25721/200000),(438129/1000000)), ((710941/1000000),(871647/1000000)), ((116777/250000),(848259/1000000)), ((119093/250000),(871647/1000000)), ((572633/1000000),(848259/1000000)), ((88949/250000),(538543/1000000)), ((109041/500000),(199327/500000)), ((215641/1000000),(445183/1000000)), ((465093/1000000),(151329/200000)), ((431471/500000),1), ((125117/1000000),(456801/1000000)), ((258761/1000000),(31657/55000)), ((419353/500000),1)]
def cutGroup3 : List Cut := [⟨21,4,true,(119093/250000)⟩, ⟨21,5,false,(848259/1000000)⟩, ⟨22,1,true,(25721/200000)⟩, ⟨23,9,true,(465093/1000000)⟩, ⟨24,6,true,(88949/250000)⟩, ⟨0,0,true,(125161/1000000)⟩, ⟨1,2,true,(710941/1000000)⟩, ⟨1,13,true,(419353/500000)⟩]
theorem cutCheck3 : refineBox coordinateFactors box2 cutGroup3 = some box3 := by
  decide +kernel

def box4 : Box := [((125161/1000000),(53139/125000)), ((25721/200000),(437209/1000000)), ((710941/1000000),(871387/1000000)), ((467179/1000000),(848259/1000000)), ((119093/250000),(871647/1000000)), ((287081/500000),(848259/1000000)), ((88949/250000),(538543/1000000)), ((109041/500000),(199327/500000)), ((215641/1000000),(445183/1000000)), ((465093/1000000),(151329/200000)), ((215807/250000),1), ((125161/1000000),(18089/40000)), ((258761/1000000),(31657/55000)), ((419353/500000),1)]
def cutGroup4 : List Cut := [⟨2,0,false,(53139/125000)⟩, ⟨3,3,true,(467179/1000000)⟩, ⟨4,11,false,(18089/40000)⟩, ⟨5,11,true,(125161/1000000)⟩, ⟨7,1,false,(437209/1000000)⟩, ⟨8,5,true,(287081/500000)⟩, ⟨9,2,false,(871387/1000000)⟩, ⟨9,10,true,(215807/250000)⟩]
theorem cutCheck4 : refineBox coordinateFactors box3 cutGroup4 = some box4 := by
  decide +kernel

def box5 : Box := [((125161/1000000),(53139/125000)), ((25721/200000),(217837/500000)), ((710941/1000000),(871387/1000000)), ((467179/1000000),(848259/1000000)), ((477153/1000000),(871647/1000000)), ((287081/500000),(848259/1000000)), ((88949/250000),(537723/1000000)), ((218161/1000000),(19759/50000)), ((215641/1000000),(444861/1000000)), ((465093/1000000),(755259/1000000)), ((215807/250000),1), ((125161/1000000),(18089/40000)), ((260941/1000000),(31657/55000)), ((419353/500000),1)]
def cutGroup5 : List Cut := [⟨10,4,true,(477153/1000000)⟩, ⟨11,12,true,(260941/1000000)⟩, ⟨12,6,false,(537723/1000000)⟩, ⟨12,7,false,(19759/50000)⟩, ⟨13,8,false,(444861/1000000)⟩, ⟨14,9,false,(755259/1000000)⟩, ⟨15,7,true,(218161/1000000)⟩, ⟨25,1,false,(217837/500000)⟩]
theorem cutCheck5 : refineBox coordinateFactors box4 cutGroup5 = some box5 := by
  decide +kernel

def box6 : Box := [((31301/250000),(53139/125000)), ((16091/125000),(217837/500000)), ((710941/1000000),(871387/1000000)), ((467179/1000000),(847653/1000000)), ((479333/1000000),(871387/1000000)), ((287081/500000),(847653/1000000)), ((88949/250000),(537723/1000000)), ((218161/1000000),(19759/50000)), ((10797/50000),(444861/1000000)), ((465093/1000000),(755259/1000000)), ((215807/250000),1), ((31301/250000),(18089/40000)), ((260941/1000000),(31657/55000)), ((419353/500000),1)]
def cutGroup6 : List Cut := [⟨16,8,true,(10797/50000)⟩, ⟨17,4,false,(871387/1000000)⟩, ⟨18,0,true,(31301/250000)⟩, ⟨19,11,true,(31301/250000)⟩, ⟨20,3,false,(847653/1000000)⟩, ⟨21,4,true,(479333/1000000)⟩, ⟨21,5,false,(847653/1000000)⟩, ⟨22,1,true,(16091/125000)⟩]
theorem cutCheck6 : refineBox coordinateFactors box5 cutGroup6 = some box6 := by
  decide +kernel

def box7 : Box := [((5009/40000),(21219/50000)), ((16091/125000),(217837/500000)), ((710951/1000000),(871387/1000000)), ((233633/500000),(847653/1000000)), ((479333/1000000),(871387/1000000)), ((287081/500000),(847653/1000000)), ((356523/1000000),(537723/1000000)), ((218161/1000000),(19759/50000)), ((10797/50000),(444861/1000000)), ((116293/250000),(755259/1000000)), ((215807/250000),1), ((31301/250000),(90027/200000)), ((260941/1000000),(31657/55000)), ((41947/50000),1)]
def cutGroup7 : List Cut := [⟨23,9,true,(116293/250000)⟩, ⟨24,6,true,(356523/1000000)⟩, ⟨0,0,true,(5009/40000)⟩, ⟨1,2,true,(710951/1000000)⟩, ⟨1,13,true,(41947/50000)⟩, ⟨2,0,false,(21219/50000)⟩, ⟨3,3,true,(233633/500000)⟩, ⟨4,11,false,(90027/200000)⟩]
theorem cutCheck7 : refineBox coordinateFactors box6 cutGroup7 = some box7 := by
  decide +kernel

def box8 : Box := [((5009/40000),(21219/50000)), ((16091/125000),(217837/500000)), ((710951/1000000),(217817/250000)), ((233633/500000),(847653/1000000)), ((479957/1000000),(871387/1000000)), ((4603/8000),(847653/1000000)), ((356523/1000000),(107463/200000)), ((218161/1000000),(394053/1000000)), ((10797/50000),(444861/1000000)), ((116293/250000),(755259/1000000)), ((863367/1000000),1), ((5009/40000),(90027/200000)), ((65729/250000),(31657/55000)), ((41947/50000),1)]
def cutGroup8 : List Cut := [⟨5,11,true,(5009/40000)⟩, ⟨8,5,true,(4603/8000)⟩, ⟨9,2,false,(217817/250000)⟩, ⟨9,10,true,(863367/1000000)⟩, ⟨10,4,true,(479957/1000000)⟩, ⟨11,12,true,(65729/250000)⟩, ⟨12,6,false,(107463/200000)⟩, ⟨12,7,false,(394053/1000000)⟩]
theorem cutCheck8 : refineBox coordinateFactors box7 cutGroup8 = some box8 := by
  decide +kernel

def box9 : Box := [((25049/200000),(21219/50000)), ((16091/125000),(217183/500000)), ((710951/1000000),(217817/250000)), ((233633/500000),(847653/1000000)), ((479957/1000000),(217817/250000)), ((4603/8000),(847653/1000000)), ((356523/1000000),(107463/200000)), ((8729/40000),(394053/1000000)), ((216173/1000000),(444653/1000000)), ((116293/250000),(754653/1000000)), ((863367/1000000),1), ((25049/200000),(90027/200000)), ((65729/250000),(31657/55000)), ((41947/50000),1)]
def cutGroup9 : List Cut := [⟨13,8,false,(444653/1000000)⟩, ⟨14,9,false,(754653/1000000)⟩, ⟨15,7,true,(8729/40000)⟩, ⟨25,1,false,(217183/500000)⟩, ⟨16,8,true,(216173/1000000)⟩, ⟨17,4,false,(217817/250000)⟩, ⟨18,0,true,(25049/200000)⟩, ⟨19,11,true,(25049/200000)⟩]
theorem cutCheck9 : refineBox coordinateFactors box8 cutGroup9 = some box9 := by
  decide +kernel

def cutGroup10 : List Cut := [⟨20,3,false,(105891/125000)⟩, ⟨21,4,true,(120483/250000)⟩, ⟨21,5,false,(105891/125000)⟩, ⟨22,1,true,(128829/1000000)⟩, ⟨23,9,true,(116309/250000)⟩, ⟨24,6,true,(356899/1000000)⟩]
theorem cutCheck10 : refineBox coordinateFactors box9 cutGroup10 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : MixedPlacement a h b c e f X) (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state57, e.Holds (areaVars W)) :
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
    (hc : Crossings V (X 0) (X 1) 1 6)
    (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds false (Bracket.eval W (0,5,7)))
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAEQ : OrientHolds true (Bracket.eval W (0,4,7)))
    (hAPR : OrientHolds false (Bracket.eval W (0,6,8)))
    (hBEP : OrientHolds true (Bracket.eval W (2,4,6)))
    (hBFP : OrientHolds false (Bracket.eval W (2,5,6))) : terminalBox.Holds (coords a h b c e f X) := by
  have hs := signs_hold p hc hbox hEHQ hAFP hAFQ hACP hAEP hAEQ hAPR hBEP hBFP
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
  have hkept21 := retain_endpoints hstate20 retainChecked21
  have hstate21 := replayWithCorners_sound hs hx hr hkept21 checked21
  have hstate22 := replayWithCorners_sound hs hx hr hstate21 checked22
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
  have hkept34 := retain_endpoints hstate33 retainChecked34
  have hstate34 := replayWithCorners_sound hs hx hr hkept34 checked34
  have hstate35 := replayWithCorners_sound hs hx hr hstate34 checked35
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
  have hkept47 := retain_endpoints hstate46 retainChecked47
  have hstate47 := replayWithCorners_sound hs hx hr hkept47 checked47
  have hstate48 := replayWithCorners_sound hs hx hr hstate47 checked48
  have hstate49 := replayWithCorners_sound hs hx hr hstate48 checked49
  have hstate50 := replayWithCorners_sound hs hx hr hstate49 checked50
  have hkept51 := retain_endpoints hstate50 retainChecked51
  have hstate51 := replayWithCorners_sound hs hx hr hkept51 checked51
  have hstate52 := replayWithCorners_sound hs hx hr hstate51 checked52
  have hstate53 := replayWithCorners_sound hs hx hr hstate52 checked53
  have hkept54 := retain_endpoints hstate53 retainChecked54
  have hstate54 := replayWithCorners_sound hs hx hr hkept54 checked54
  have hstate55 := replayWithCorners_sound hs hx hr hstate54 checked55
  have hstate56 := replayWithCorners_sound hs hx hr hstate55 checked56
  have hkept57 := retain_endpoints hstate56 retainChecked57
  have hstate57 := replayWithCorners_sound hs hx hr hkept57 checked57
  exact coordinate_bounds p hbox hs hstate57


end Stage1

namespace Stage2

def facts : List SFact := [Bracket.fact (5,2,7) false, Bracket.fact (7,9,0) true, Bracket.fact (6,9,2) true, Bracket.fact (7,8,9) true, Bracket.fact (6,8,9) true, Bracket.fact (1,6,8) true, Bracket.fact (5,7,8) true, Bracket.fact (5,6,8) true, Bracket.fact (4,7,9) false, Bracket.fact (4,6,9) false, Bracket.fact (4,1,6) true, Bracket.fact (3,5,7) true, Bracket.fact (3,5,6) true, Bracket.fact (2,7,8) false, Bracket.fact (2,6,8) false, Bracket.fact (2,4,7) true, Bracket.fact (0,7,8) false, Bracket.fact (0,6,9) true, Bracket.fact (0,3,7) true, Bracket.fact (4,1,7) true, Bracket.fact (0,5,6) false, Bracket.fact (0,5,7) false, Bracket.fact (0,3,6) true, Bracket.fact (0,4,6) false, Bracket.fact (0,4,7) true, Bracket.fact (0,6,8) false, Bracket.fact (2,4,6) true, Bracket.fact (2,5,6) false] ++ base

theorem signs_hold (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 1 6)
    (hbox : Stage1.terminalBox.Holds (coords a h b c e f X))
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds false (Bracket.eval W (0,5,7)))
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAEQ : OrientHolds true (Bracket.eval W (0,4,7)))
    (hAPR : OrientHolds false (Bracket.eval W (0,6,8)))
    (hBEP : OrientHolds true (Bracket.eval W (2,4,6)))
    (hBFP : OrientHolds false (Bracket.eval W (2,5,6))) : AllHold (SFact.Holds W) facts := by
  have hP := p.lower_in_radial_octagon
  have hQ := p.upper_in_radial_octagon
  let tb0 := Bracket.fact (4,1,7) true :: Bracket.fact (0,5,6) false :: Bracket.fact (0,5,7) false :: Bracket.fact (0,3,6) true :: Bracket.fact (0,4,6) false :: Bracket.fact (0,4,7) true :: Bracket.fact (0,6,8) false :: Bracket.fact (2,4,6) true :: Bracket.fact (2,5,6) false :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) true hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) false hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,7) false hAFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,3,6) true hACP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,6) false hAEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,7) true hAEQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,8) false hAPR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,4,6) true hBEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,5,6) false hBFP, base_holds p hc⟩⟩⟩⟩⟩⟩⟩⟩⟩
  have hf0 : SFact.Holds W (Bracket.fact (0,3,7) true) := by
    apply Bracket.fact_intro (0,3,7) true
    have hl := p.domain.abs_clearance (a := 0) (b := 3) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 3 7 false
            [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((-30196527949/250000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 6 9 false
            [(-1,[6, 13]), (1,[0, 6]), (1,[7, 12]), (-1,[0, 12])] ((-219991275731/2200000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 7 8 true
            [(1,[8, 11]), (-1,[0, 8]), (-1,[9, 10]), (1,[0, 10])] ((-23821684137/1000000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 4 7 false
            [(-1,[9]), (1,[1, 9]), (1,[3, 8]), (-1,[1, 3])] ((-34439189471/250000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb4 := (Bracket.fact (2,4,7) true) :: tb3
  have ht4 : AllHold (SFact.Holds W) tb4 :=
    List.forall_mem_cons.mpr ⟨hf3,ht3⟩
  have hf4 : SFact.Holds W (Bracket.fact (2,6,8) false) := by
    apply Bracket.fact_intro (2,6,8) false
    have hl := p.domain.abs_clearance (a := 2) (b := 6) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 6 8 true
            [(1,[6, 11]), (-1,[1, 11]), (-1,[7, 10]), (1,[1, 7])] ((73685283/3125000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb5 := (Bracket.fact (2,6,8) false) :: tb4
  have ht5 : AllHold (SFact.Holds W) tb5 :=
    List.forall_mem_cons.mpr ⟨hf4,ht4⟩
  have hf5 : SFact.Holds W (Bracket.fact (2,7,8) false) := by
    apply Bracket.fact_intro (2,7,8) false
    have hl := p.domain.abs_clearance (a := 2) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 7 8 true
            [(1,[8, 11]), (-1,[1, 11]), (-1,[9, 10]), (1,[1, 9])] ((-194956170491/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb6 := (Bracket.fact (2,7,8) false) :: tb5
  have ht6 : AllHold (SFact.Holds W) tb6 :=
    List.forall_mem_cons.mpr ⟨hf5,ht5⟩
  have hf6 : SFact.Holds W (Bracket.fact (3,5,6) true) := by
    apply Bracket.fact_intro (3,5,6) true
    have hl := p.domain.abs_clearance (a := 3) (b := 5) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 3 5 6 false
            [(-1,[4, 7]), (1,[2, 7]), (1,[6]), (-1,[2])] ((-83390375993/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb7 := (Bracket.fact (3,5,6) true) :: tb6
  have ht7 : AllHold (SFact.Holds W) tb7 :=
    List.forall_mem_cons.mpr ⟨hf6,ht6⟩
  have hf7 : SFact.Holds W (Bracket.fact (3,5,7) true) := by
    apply Bracket.fact_intro (3,5,7) true
    have hl := p.domain.abs_clearance (a := 3) (b := 5) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 3 5 7 false
            [(-1,[4, 9]), (1,[2, 9]), (1,[8]), (-1,[2])] ((-93468124593/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb8 := (Bracket.fact (3,5,7) true) :: tb7
  have ht8 : AllHold (SFact.Holds W) tb8 :=
    List.forall_mem_cons.mpr ⟨hf7,ht7⟩
  have hf8 : SFact.Holds W (Bracket.fact (4,1,6) true) := by
    apply Bracket.fact_intro (4,1,6) true
    have hl := p.domain.abs_clearance (a := 4) (b := 1) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 4 1 6 false
            [(1,[7]), (1,[5, 6]), (-1,[5]), (-1,[3, 6])] ((-24646682533/200000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb9 := (Bracket.fact (4,1,6) true) :: tb8
  have ht9 : AllHold (SFact.Holds W) tb9 :=
    List.forall_mem_cons.mpr ⟨hf8,ht8⟩
  have hf9 : SFact.Holds W (Bracket.fact (4,6,9) false) := by
    apply Bracket.fact_intro (4,6,9) false
    have hl := p.domain.abs_clearance (a := 4) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 4 6 9 true
            [(1,[6, 13]), (-1,[3, 6]), (-1,[13]), (-1,[7, 12]), (1,[7]), (1,[3, 12])] ((-514325781033/2750000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb10 := (Bracket.fact (4,6,9) false) :: tb9
  have ht10 : AllHold (SFact.Holds W) tb10 :=
    List.forall_mem_cons.mpr ⟨hf9,ht9⟩
  have hf10 : SFact.Holds W (Bracket.fact (4,7,9) false) := by
    apply Bracket.fact_intro (4,7,9) false
    have hl := p.domain.abs_clearance (a := 4) (b := 7) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 4 7 9 true
            [(1,[8, 13]), (-1,[3, 8]), (-1,[13]), (-1,[9, 12]), (1,[9]), (1,[3, 12])] ((542031863/100000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb11 := (Bracket.fact (4,7,9) false) :: tb10
  have ht11 : AllHold (SFact.Holds W) tb11 :=
    List.forall_mem_cons.mpr ⟨hf10,ht10⟩
  have hf11 : SFact.Holds W (Bracket.fact (5,6,8) true) := by
    apply Bracket.fact_intro (5,6,8) true
    have hl := p.domain.abs_clearance (a := 5) (b := 6) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 5 6 8 false
            [(-1,[6, 11]), (1,[6]), (1,[4, 11]), (1,[7, 10]), (-1,[4, 7]), (-1,[10])] ((-17745226207/100000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb12 := (Bracket.fact (5,6,8) true) :: tb11
  have ht12 : AllHold (SFact.Holds W) tb12 :=
    List.forall_mem_cons.mpr ⟨hf11,ht11⟩
  have hf12 : SFact.Holds W (Bracket.fact (5,7,8) true) := by
    apply Bracket.fact_intro (5,7,8) true
    have hl := p.domain.abs_clearance (a := 5) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 5 7 8 false
            [(-1,[8, 11]), (1,[8]), (1,[4, 11]), (1,[9, 10]), (-1,[4, 9]), (-1,[10])] ((-2852058757/25000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb13 := (Bracket.fact (5,7,8) true) :: tb12
  have ht13 : AllHold (SFact.Holds W) tb13 :=
    List.forall_mem_cons.mpr ⟨hf12,ht12⟩
  have hf13 : SFact.Holds W (Bracket.fact (1,6,8) true) := by
    apply Bracket.fact_intro (1,6,8) true
    have hl := p.domain.abs_clearance (a := 1) (b := 6) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 1 6 8 false
            [(-1,[6, 11]), (1,[5, 6]), (1,[7, 10]), (-1,[5, 10])] ((5332135611/62500000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb14 := (Bracket.fact (1,6,8) true) :: tb13
  have ht14 : AllHold (SFact.Holds W) tb14 :=
    List.forall_mem_cons.mpr ⟨hf13,ht13⟩
  have hf14 : SFact.Holds W (Bracket.fact (6,8,9) true) := by
    apply Bracket.fact_intro (6,8,9) true
    have hl := p.domain.abs_clearance (a := 6) (b := 8) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 6 8 9 false
            [(-1,[10, 13]), (1,[7, 10]), (1,[6, 13]), (1,[11, 12]), (-1,[6, 11]), (-1,[7, 12])] ((-17823912433/250000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb15 := (Bracket.fact (6,8,9) true) :: tb14
  have ht15 : AllHold (SFact.Holds W) tb15 :=
    List.forall_mem_cons.mpr ⟨hf14,ht14⟩
  have hf15 : SFact.Holds W (Bracket.fact (7,8,9) true) := by
    apply Bracket.fact_intro (7,8,9) true
    have hl := p.domain.abs_clearance (a := 7) (b := 8) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 7 8 9 false
            [(-1,[10, 13]), (1,[9, 10]), (1,[8, 13]), (1,[11, 12]), (-1,[8, 11]), (-1,[9, 12])] ((39547287389/500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb16 := (Bracket.fact (7,8,9) true) :: tb15
  have ht16 : AllHold (SFact.Holds W) tb16 :=
    List.forall_mem_cons.mpr ⟨hf15,ht15⟩
  let tb18 := (Bracket.fact (7,9,0) true) :: (Bracket.fact (6,9,2) true) :: tb16
  have ht18 : AllHold (SFact.Holds W) tb18 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨1, .hull 5, .central false, .hull 4, false, true⟩, ⟨0, .hull 6, .central true, .hull 5, false, true⟩]) ht16 (by rfl)
  have hf18 : SFact.Holds W (Bracket.fact (5,2,7) false) := by
    have hp : InTriangle (W 6) (W 5) (W 2) (W 4) := ⟨Bracket.read_sound (b := (5,2,6)) (sg := true) ht18 (by decide), Bracket.read_sound (b := (2,4,6)) (sg := true) ht18 (by decide), Bracket.read_sound (b := (4,5,6)) (sg := true) ht18 (by decide)⟩
    have hout : ¬ InTriangle (W 7) (W 5) (W 2) (W 4) := by
      intro hq
      have hc := p.two_triangle_cost (i := 5) (j := 1) (k := 4) (by decide) (by decide) (by decide) hp hq
      have hcap := p.long_triangle_caps.2.1
      rw [← sarea_cycle (V 5) (V 1) (V 4)] at hc
      exact (hcap.trans (by norm_num : (69/100:ℝ) < 347/500)).not_ge hc
    have h := negative_of_triangle_outside hout
      (p.actual_noncollinear 5 2 7 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (2,4,7)) (sg := true) ht18 (by decide)) (Bracket.read_sound (b := (4,5,7)) (sg := true) ht18 (by decide))
    apply Bracket.fact_intro (5,2,7) false
    exact h
  let tb19 := (Bracket.fact (5,2,7) false) :: tb18
  have ht19 : AllHold (SFact.Holds W) tb19 :=
    List.forall_mem_cons.mpr ⟨hf18,ht18⟩
  exact ht19

def seeds : List Endpoint := [⟨189, false, (3760414041/5500000000)⟩, ⟨149, false, (26776781613/55000000000)⟩, ⟨146, false, (628903/1000000)⟩, ⟨145, false, (129704228053/250000000000)⟩, ⟨369, false, (49482717127/110000000000)⟩, ⟨139, false, (69/100)⟩, ⟨124, false, (105891/125000)⟩, ⟨245, false, (69/100)⟩, ⟨239, false, (742439/1000000)⟩, ⟨236, false, (292560315267/1000000000000)⟩, ⟨123, false, (78617608149/125000000000)⟩, ⟨235, false, (742439/1000000)⟩, ⟨89, false, (174951/200000)⟩, ⟨69, false, (89114610629/200000000000)⟩, ⟨18, false, (721883/1000000)⟩, ⟨58, false, (174951/200000)⟩, ⟨56, false, (12222637871/25000000000)⟩, ⟨48, false, (721883/1000000)⟩, ⟨14, false, (721883/1000000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (458829131287/550000000000)⟩, ⟨13, false, (157238389411/250000000000)⟩, ⟨35, false, (217817/250000)⟩, ⟨34, false, (49544175279/62500000000)⟩, ⟨23, false, (15753813141/50000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨169, true, (279/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨569, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨156, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨456, true, (6452841611/50000000000)⟩, ⟨145, true, (19109/125000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨139, true, (279/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (64617824071/125000000000)⟩, ⟨349, true, (338473469831/1375000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (120295771947/250000000000)⟩, ⟨345, true, (32183/250000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨125, true, (2655965109/8000000000)⟩, ⟨247, true, (279/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (279/1000)⟩, ⟨89, true, (347/500)⟩, ⟨78, true, (279/1000)⟩, ⟨69, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨59, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨56, true, (279/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨39, true, (347/500)⟩, ⟨38, true, (2644223357/25000000000)⟩, ⟨37, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : MixedPlacement a h b c e f X) (hbox : Stage1.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (1,8,9) true (3760414041/5500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 1 8 9 true
              [(1,[10, 13]), (-1,[5, 10]), (-1,[11, 12]), (1,[5, 12])] ((3760414041/5500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,1,9) false (26776781613/55000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 4 1 9 false
              [(1,[13]), (1,[5, 12]), (-1,[5]), (-1,[3, 12])] ((26776781613/55000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,1,6) true (628903/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 4 1 6 true
              [(-1,[7]), (-1,[5, 6]), (1,[5]), (1,[3, 6])] ((628903/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,5,1) true (129704228053/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 4 5 1 true
              [(1,[4, 5]), (-1,[3, 4]), (-1,[5]), (1,[])] ((129704228053/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,6,9) false (49482717127/110000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 3 6 9 false
              [(-1,[6, 13]), (1,[2, 13]), (1,[7, 12]), (-1,[2, 7])] ((49482717127/110000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,1,9) false (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.2.2.2.2.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cap_seed hs (2,4,1) true (105891/125000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 4 1 true
              [(1,[5]), (-1,[1, 5]), (1,[1, 3])] ((105891/125000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,5) true (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cap_seed hs (2,3,9) true (742439/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 3 9 true
              [(1,[2, 13]), (-1,[1, 13])] ((742439/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,6) true (292560315267/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 3 6 true
              [(1,[2, 7]), (-1,[1, 7])] ((292560315267/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,1) true (78617608149/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 3 1 true
              [(1,[2, 5]), (-1,[1, 5])] ((78617608149/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,5) true (742439/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 3 5 true
              [(1,[2]), (-1,[1])] ((742439/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,8,9) true (174951/200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 8 9 true
              [(1,[10, 13]), (-1,[0, 10]), (-1,[11, 12]), (1,[0, 12])] ((174951/200000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,6,9) true (89114610629/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 6 9 true
              [(1,[6, 13]), (-1,[0, 6]), (-1,[7, 12]), (1,[0, 12])] ((89114610629/200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,1,8) false (721883/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 1 8 false
              [(1,[5, 10]), (-1,[0, 10])] ((721883/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,8) false (174951/200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 5 8 false
              [(-1,[4, 11]), (1,[0, 4]), (1,[10]), (-1,[0, 10])] ((174951/200000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,6) false (12222637871/25000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 5 6 false
              [(-1,[4, 7]), (1,[0, 4]), (1,[6]), (-1,[0, 6])] ((12222637871/25000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,8) false (721883/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 4 8 false
              [(-1,[11]), (1,[0]), (1,[3, 10]), (-1,[0, 10])] ((721883/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,1) true (721883/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 4 1 true
              [(1,[5]), (-1,[0])] ((721883/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,5) true (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cap_seed hs (0,3,9) true (458829131287/550000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 3 9 true
              [(1,[2, 13]), (-1,[0, 2]), (1,[0, 12])] ((458829131287/550000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,1) true (157238389411/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 3 1 true
              [(1,[2, 5]), (-1,[0, 2])] ((157238389411/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,5) true (217817/250000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 3 5 true
              [(1,[2]), (-1,[0, 2]), (1,[0, 4])] ((217817/250000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,4) true (49544175279/62500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 3 4 true
              [(1,[2, 3]), (-1,[0, 2]), (1,[0])] ((49544175279/62500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,3) true (15753813141/50000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 2 3 true
              [(-1,[0, 1]), (1,[0, 2])] ((15753813141/50000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cost_seed p.domain hs (6,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (6,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,6) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (4,5,6) true (6452841611/50000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 4 5 6 false
              [(-1,[4, 7]), (1,[3, 4]), (1,[7]), (1,[6]), (-1,[]), (-1,[3, 6])] ((-6452841611/50000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (4,5,1) true (19109/125000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 4 5 1 false
              [(-1,[4, 5]), (1,[3, 4]), (1,[5]), (-1,[])] ((-19109/125000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,5,1) true (64617824071/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 3 5 1 false
              [(-1,[4, 5]), (1,[2, 5]), (-1,[2])] ((-64617824071/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,4,9) true (338473469831/1375000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 3 4 9 false
              [(-1,[13]), (1,[2, 13]), (1,[3, 12]), (-1,[2, 3])] ((-338473469831/1375000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,4,1) true (120295771947/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 3 4 1 false
              [(-1,[5]), (1,[2, 5]), (-1,[2, 3])] ((-120295771947/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,4,5) true (32183/250000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 3 4 5 false
              [(-1,[]), (1,[2]), (1,[3, 4]), (-1,[2, 3])] ((-32183/250000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,5,1) true (2655965109/8000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 5 1 false
              [(-1,[4, 5]), (1,[1, 5]), (-1,[1])] ((-2655965109/8000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,4,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,1) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,8,9) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,7,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,8) false [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,6) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,9) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,3,8) true (2644223357/25000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 3 8 false
              [(-1,[2, 11]), (1,[0, 2]), (-1,[0, 10])] ((-2644223357/25000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,3,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,1) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,5) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
def rel : Relation := Relation.plucker ⟨0,3,5,1,9⟩
def clause : Clause := [[(-1,[35, 19]), (-1,[13, 59]), (1,[39, 15])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.plucker ⟨0,3,5,6,8⟩
def clause : Clause := [[(-1,[35, 68]), (1,[36, 58]), (-1,[38, 56])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨0,3,5,7,9⟩
def clause : Clause := [[(1,[35, 79]), (-1,[37, 59]), (-1,[39, 57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨2,4,5,1,6⟩
def clause : Clause := [[(1,[245, 126]), (-1,[124, 256]), (-1,[246, 125])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨3,0,4,5,8⟩
def clause : Clause := [[(1,[34, 358]), (-1,[35, 348]), (-1,[38, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨3,0,4,8,9⟩
def clause : Clause := [[(1,[34, 389]), (-1,[38, 349]), (-1,[39, 348])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨3,0,1,6,9⟩
def clause : Clause := [[(1,[13, 369]), (-1,[36, 139]), (-1,[39, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨3,5,1,6,8⟩
def clause : Clause := [[(-1,[135, 368]), (1,[356, 138]), (-1,[358, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨5,2,4,1,9⟩
def clause : Clause := [[(-1,[245, 159]), (-1,[125, 459]), (1,[259, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.plucker ⟨5,3,4,1,9⟩
def clause : Clause := [[(-1,[345, 159]), (-1,[135, 459]), (1,[359, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.plucker ⟨1,2,4,6,7⟩
def clause : Clause := [[(-1,[124, 167]), (-1,[126, 147]), (1,[127, 146])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.plucker ⟨6,0,3,1,9⟩
def clause : Clause := [[(-1,[36, 169]), (1,[16, 369]), (-1,[69, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.plucker ⟨8,0,3,4,5⟩
def clause : Clause := [[(-1,[38, 458]), (1,[48, 358]), (-1,[58, 348])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.plucker ⟨9,0,3,5,1⟩
def clause : Clause := [[(-1,[39, 159]), (1,[59, 139]), (-1,[19, 359])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.six 0 5 3 6 8 9
def clause : Clause := [[(-1,[368, 59]), (1,[689, 35]), (-1,[389, 56]), (-1,[369, 58])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.six 0 5 1 6 7 9
def clause : Clause := [[(-1,[167, 59]), (-1,[679, 15]), (1,[179, 56]), (-1,[169, 57])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.six 0 5 6 7 8 9
def clause : Clause := [[(-1,[678, 59]), (1,[789, 56]), (-1,[689, 57]), (-1,[679, 58])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.six 0 8 3 5 1 6
def clause : Clause := [[(-1,[135, 68]), (-1,[156, 38]), (-1,[136, 58]), (1,[356, 18])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.six 0 8 3 1 6 9
def clause : Clause := [[(-1,[136, 89]), (-1,[169, 38]), (1,[369, 18]), (-1,[139, 68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.six 3 1 0 6 8 9
def clause : Clause := [[(-1,[68, 139]), (1,[689, 13]), (-1,[89, 136]), (-1,[69, 138])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.six 3 1 2 4 5 6
def clause : Clause := [[(-1,[245, 136]), (1,[456, 123]), (-1,[256, 134]), (-1,[246, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.six 3 1 2 4 6 7
def clause : Clause := [[(-1,[246, 137]), (1,[467, 123]), (-1,[267, 134]), (-1,[247, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.six 3 1 5 6 7 9
def clause : Clause := [[(1,[567, 139]), (-1,[679, 135]), (-1,[579, 136]), (-1,[569, 137])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.six 5 7 0 1 6 9
def clause : Clause := [[(-1,[16, 579]), (-1,[169, 57]), (1,[69, 157]), (-1,[19, 567])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.six 6 7 0 3 5 9
def clause : Clause := [[(-1,[35, 679]), (-1,[359, 67]), (-1,[59, 367]), (1,[39, 567])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.six 6 7 0 3 8 9
def clause : Clause := [[(-1,[38, 679]), (-1,[389, 67]), (-1,[89, 367]), (1,[39, 678])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.six 6 9 0 3 5 7
def clause : Clause := [[(-1,[35, 679]), (1,[357, 69]), (-1,[57, 369]), (-1,[37, 569])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.six 6 9 0 5 7 8
def clause : Clause := [[(-1,[57, 689]), (1,[578, 69]), (-1,[78, 569]), (-1,[58, 679])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.affine (0,3,5,7)
def clause : Clause := [[(1,[35]), (-1,[57]), (-1,[37]), (-1,[357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.affine (0,3,1,6)
def clause : Clause := [[(1,[13]), (-1,[16]), (-1,[36]), (-1,[136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.affine (0,3,6,7)
def clause : Clause := [[(-1,[36]), (-1,[67]), (1,[37]), (-1,[367])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.affine (0,5,6,7)
def clause : Clause := [[(1,[56]), (-1,[67]), (-1,[57]), (-1,[567])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.affine (0,6,7,8)
def clause : Clause := [[(-1,[67]), (1,[78]), (-1,[68]), (-1,[678])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.affine (0,6,7,9)
def clause : Clause := [[(-1,[67]), (-1,[79]), (1,[69]), (-1,[679])]]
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
def rel : Relation := Relation.affine (5,1,6,7)
def clause : Clause := [[(1,[156]), (-1,[567]), (-1,[157]), (-1,[167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C38

namespace C39
def rel : Relation := Relation.affine (1,6,7,9)
def clause : Clause := [[(-1,[167]), (-1,[179]), (1,[169]), (-1,[679])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C39

namespace C40
def terms : SignedPoly := [((-10137/20000),[]), (1,[(0,3,5)]), (1,[(3,6,7)]), (1,[(5,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C40

namespace C41
def terms : SignedPoly := [((-10137/20000),[]), (1,[(0,8,5)]), (1,[(8,6,7)]), (1,[(5,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C41

namespace C42
def terms : SignedPoly := [((-10137/20000),[]), (1,[(0,8,9)]), (1,[(8,6,7)]), (1,[(9,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C42

namespace C43
def rel : Relation := Relation.fan (0,3,5) 7
def clause : Clause := [[(1,[35]), (-1,[37]), (-1,[357]), (-1,[57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C43

namespace C44
def rel : Relation := Relation.fan (0,3,1) 6
def clause : Clause := [[(1,[13]), (-1,[36]), (-1,[136]), (-1,[16])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C44

namespace C45
def rel : Relation := Relation.fan (0,3,7) 6
def clause : Clause := [[(1,[37]), (-1,[36]), (-1,[367]), (-1,[67])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C45

namespace C46
def rel : Relation := Relation.fan (0,6,9) 7
def clause : Clause := [[(1,[69]), (-1,[67]), (-1,[679]), (-1,[79])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C46

namespace C47
def rel : Relation := Relation.fan (2,3,7) 6
def clause : Clause := [[(1,[237]), (-1,[236]), (-1,[367]), (-1,[267])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C47

namespace C48
def rel : Relation := Relation.fan (3,1,9) 7
def clause : Clause := [[(1,[139]), (-1,[137]), (-1,[179]), (-1,[379])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C48

namespace C49
def rel : Relation := Relation.fan (1,6,9) 7
def clause : Clause := [[(1,[169]), (-1,[167]), (-1,[679]), (-1,[179])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C49

namespace C50
def rel : Relation := Relation.plucker ⟨0,3,6,8,9⟩
def clause : Clause := [[(1,[36, 89]), (-1,[38, 69]), (-1,[39, 68])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C50

namespace C51
def rel : Relation := Relation.plucker ⟨5,0,4,8,9⟩
def clause : Clause := [[(1,[45, 589]), (-1,[58, 459]), (-1,[59, 458])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C51

namespace C52
def rel : Relation := Relation.plucker ⟨9,0,5,1,8⟩
def clause : Clause := [[(1,[59, 189]), (-1,[19, 589]), (-1,[89, 159])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C52

namespace C53
def rel : Relation := Relation.plucker ⟨9,0,6,7,8⟩
def clause : Clause := [[(1,[69, 789]), (-1,[79, 689]), (-1,[89, 679])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C53

namespace C54
def rel : Relation := Relation.plucker ⟨9,3,4,5,1⟩
def clause : Clause := [[(-1,[349, 159]), (1,[359, 149]), (-1,[139, 459])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C54

namespace C55
def rel : Relation := Relation.six 3 1 0 6 7 9
def clause : Clause := [[(1,[67, 139]), (-1,[679, 13]), (-1,[79, 136]), (-1,[69, 137])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C55

namespace C56
def rel : Relation := Relation.affine (2,5,1,7)
def clause : Clause := [[(1,[125]), (-1,[127]), (-1,[257]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C56

namespace C57
def rel : Relation := Relation.fan (2,5,1) 7
def clause : Clause := [[(1,[125]), (-1,[257]), (-1,[157]), (-1,[127])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C57

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause]
theorem clauses_hold (p : MixedPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel true (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel true (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel true (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel true (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel true (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel false (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel true (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel false (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel true (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel true (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel true (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel true (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel false (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel true (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel false (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel true (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel true (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel false (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel true (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel false (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel false (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel false (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel false (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel true (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel true (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel false (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel true (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel true (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel false (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel false (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel true (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel true (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel false (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel false (by decide) (by decide +kernel)),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel false (by decide) (by decide +kernel)),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel false (by decide) (by decide +kernel)),
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel true (by decide) (by decide +kernel)),
    (by rw [← C37.index_eq]; exact equation_clause hs C37.rel false (by decide) (by decide +kernel)),
    (by rw [← C38.index_eq]; exact equation_clause hs C38.rel true (by decide) (by decide +kernel)),
    (by rw [← C39.index_eq]; exact equation_clause hs C39.rel false (by decide) (by decide +kernel)),
    signed_clause hs C40.terms (by
      have hS := p.triangle_spread (i := 0) (j := 2) (k := 5) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 0) (b := 3) (c := 5) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 0) (b := 3) (c := 5) (x := 7) hs (by decide +kernel)) (Or.inl ⟨Bracket.read_sound (b := (6,7,0)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,3)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,5)) (sg := false) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 3)|+|sarea (W 6) (W 7) (W 5)| ≤ sarea (W 0) (W 3) (W 5) at hS
      have hb : sarea (W 6) (W 7) (W 3) < 0 := Bracket.read_sound (b := (6,7,3)) (sg := false) hs (by decide +kernel)
      have hc : sarea (W 6) (W 7) (W 5) < 0 := Bracket.read_sound (b := (6,7,5)) (sg := false) hs (by decide +kernel)
      rw [abs_of_neg hb,abs_of_neg hc] at hS
      norm_num [C40.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 3) (W 6) (W 7),sarea_cycle (W 5) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    signed_clause hs C41.terms (by
      have hS := p.triangle_spread (i := 0) (j := 3) (k := 5) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 0) (b := 8) (c := 5) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 0) (b := 8) (c := 5) (x := 7) hs (by decide +kernel)) (Or.inl ⟨Bracket.read_sound (b := (6,7,0)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,8)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,5)) (sg := false) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 8)|+|sarea (W 6) (W 7) (W 5)| ≤ sarea (W 0) (W 8) (W 5) at hS
      have hb : sarea (W 6) (W 7) (W 8) < 0 := Bracket.read_sound (b := (6,7,8)) (sg := false) hs (by decide +kernel)
      have hc : sarea (W 6) (W 7) (W 5) < 0 := Bracket.read_sound (b := (6,7,5)) (sg := false) hs (by decide +kernel)
      rw [abs_of_neg hb,abs_of_neg hc] at hS
      norm_num [C41.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 8) (W 6) (W 7),sarea_cycle (W 5) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    signed_clause hs C42.terms (by
      have hS := p.triangle_spread (i := 0) (j := 3) (k := 6) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 0) (b := 8) (c := 9) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 0) (b := 8) (c := 9) (x := 7) hs (by decide +kernel)) (Or.inl ⟨Bracket.read_sound (b := (6,7,0)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,8)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,9)) (sg := false) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 8)|+|sarea (W 6) (W 7) (W 9)| ≤ sarea (W 0) (W 8) (W 9) at hS
      have hb : sarea (W 6) (W 7) (W 8) < 0 := Bracket.read_sound (b := (6,7,8)) (sg := false) hs (by decide +kernel)
      have hc : sarea (W 6) (W 7) (W 9) < 0 := Bracket.read_sound (b := (6,7,9)) (sg := false) hs (by decide +kernel)
      rw [abs_of_neg hb,abs_of_neg hc] at hS
      norm_num [C42.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 8) (W 6) (W 7),sarea_cycle (W 9) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    (by rw [← C43.index_eq]; exact equation_clause hs C43.rel true (by decide) (by decide +kernel)),
    (by rw [← C44.index_eq]; exact equation_clause hs C44.rel true (by decide) (by decide +kernel)),
    (by rw [← C45.index_eq]; exact equation_clause hs C45.rel true (by decide) (by decide +kernel)),
    (by rw [← C46.index_eq]; exact equation_clause hs C46.rel true (by decide) (by decide +kernel)),
    (by rw [← C47.index_eq]; exact equation_clause hs C47.rel true (by decide) (by decide +kernel)),
    (by rw [← C48.index_eq]; exact equation_clause hs C48.rel false (by decide) (by decide +kernel)),
    (by rw [← C49.index_eq]; exact equation_clause hs C49.rel true (by decide) (by decide +kernel)),
    (by rw [← C50.index_eq]; exact equation_clause hs C50.rel true (by decide) (by decide +kernel)),
    (by rw [← C51.index_eq]; exact equation_clause hs C51.rel false (by decide) (by decide +kernel)),
    (by rw [← C52.index_eq]; exact equation_clause hs C52.rel true (by decide) (by decide +kernel)),
    (by rw [← C53.index_eq]; exact equation_clause hs C53.rel true (by decide) (by decide +kernel)),
    (by rw [← C54.index_eq]; exact equation_clause hs C54.rel true (by decide) (by decide +kernel)),
    (by rw [← C55.index_eq]; exact equation_clause hs C55.rel false (by decide) (by decide +kernel)),
    (by rw [← C56.index_eq]; exact equation_clause hs C56.rel true (by decide) (by decide +kernel)),
    (by rw [← C57.index_eq]; exact equation_clause hs C57.rel true (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [22, 72, 67], ⟨356, false, (124817/250000)⟩⟩, ⟨.polynomial 1, [54, 51, 37], ⟨245, true, (19691/62500)⟩⟩, ⟨.polynomial 2, [76, 64, 75, 66, 22], ⟨15, true, (108469/1000000)⟩⟩, ⟨.polynomial 3, [77, 63, 73, 70, 18], ⟨36, true, (107517/1000000)⟩⟩, ⟨.polynomial 4, [75, 68, 73, 70, 26], ⟨79, true, (51929/500000)⟩⟩, ⟨.polynomial 5, [59, 55, 58, 56, 12], ⟨126, true, (69143/500000)⟩⟩, ⟨.polynomial 6, [80, 51, 76, 53, 29], ⟨358, true, (24649/250000)⟩⟩, ⟨.polynomial 7, [77, 51, 76, 52, 30], ⟨389, true, (14283/125000)⟩⟩]
def state0 : List Endpoint := [⟨389, true, (14283/125000)⟩, ⟨358, true, (24649/250000)⟩, ⟨126, true, (69143/500000)⟩, ⟨79, true, (51929/500000)⟩, ⟨36, true, (107517/1000000)⟩, ⟨15, true, (108469/1000000)⟩, ⟨245, true, (19691/62500)⟩, ⟨356, false, (124817/250000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [4, 48, 77, 50, 29], ⟨369, true, (150311/1000000)⟩⟩, ⟨.polynomial 9, [52, 47, 2, 51, 8], ⟨138, true, (57329/500000)⟩⟩, ⟨.polynomial 10, [8, 41, 61, 44, 13], ⟨259, true, (57993/500000)⟩⟩, ⟨.polynomial 11, [58, 42, 54, 45, 14], ⟨359, true, (115739/1000000)⟩⟩, ⟨.polynomial 12, [66, 40, 6, 45, 14], ⟨127, true, (4923/40000)⟩⟩, ⟨.polynomial 13, [9, 40, 72, 55, 17], ⟨16, true, (124363/1000000)⟩⟩, ⟨.polynomial 14, [84, 49, 79, 59, 31], ⟨358, true, (51517/500000)⟩⟩, ⟨.polynomial 15, [84, 46, 77, 3, 20], ⟨59, true, (54569/500000)⟩⟩]
def state1 : List Endpoint := [⟨59, true, (54569/500000)⟩, ⟨358, true, (51517/500000)⟩, ⟨16, true, (124363/1000000)⟩, ⟨127, true, (4923/40000)⟩, ⟨359, true, (115739/1000000)⟩, ⟨259, true, (57993/500000)⟩, ⟨138, true, (57329/500000)⟩, ⟨369, true, (150311/1000000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 16, [54, 0, 8, 83, 7, 81, 38], ⟨689, true, (5249/31250)⟩⟩, ⟨.polynomial 17, [45, 1, 42, 14, 44, 83, 33], ⟨179, true, (1476/15625)⟩⟩, ⟨.polynomial 18, [44, 2, 1, 84, 43, 83, 34], ⟨789, true, (46181/250000)⟩⟩, ⟨.polynomial 19, [62, 79, 51, 89, 61, 84, 33], ⟨356, true, (196883/1000000)⟩⟩, ⟨.polynomial 20, [62, 77, 47, 90, 60, 80, 34], ⟨369, true, (166229/1000000)⟩⟩, ⟨.polynomial 21, [81, 61, 78, 63, 80, 11, 42], ⟨689, true, (194733/1000000)⟩⟩, ⟨.polynomial 22, [20, 64, 72, 68, 75, 65, 32], ⟨456, true, (194177/1000000)⟩⟩, ⟨.polynomial 23, [76, 64, 71, 69, 75, 65, 33], ⟨467, true, (63079/500000)⟩⟩]
def state2 : List Endpoint := [⟨467, true, (63079/500000)⟩, ⟨456, true, (194177/1000000)⟩, ⟨689, true, (194733/1000000)⟩, ⟨369, true, (166229/1000000)⟩, ⟨356, true, (196883/1000000)⟩, ⟨789, true, (46181/250000)⟩, ⟨179, true, (1476/15625)⟩, ⟨689, true, (5249/31250)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 24, [49, 67, 53, 66, 54, 65, 29], ⟨567, true, (11843/125000)⟩⟩, ⟨.polynomial 25, [11, 54, 52, 91, 87, 0, 38], ⟨157, true, (25991/250000)⟩⟩, ⟨.polynomial 26, [100, 51, 14, 87, 10, 65, 46], ⟨567, true, (20487/200000)⟩⟩, ⟨.polynomial 27, [97, 52, 19, 88, 84, 66, 47], ⟨678, true, (20379/200000)⟩⟩, ⟨.polynomial 28, [102, 53, 94, 7, 99, 58, 41], ⟨357, true, (237779/1000000)⟩⟩, ⟨.polynomial 29, [95, 7, 87, 59, 94, 54, 42], ⟨578, true, (243729/1000000)⟩⟩, ⟨.polynomial 30, [52, 96, 1], ⟨37, false, (540489/1000000)⟩⟩, ⟨.polynomial 31, [27, 17, 73], ⟨13, true, (4061/12500)⟩⟩]
def state3 : List Endpoint := [⟨13, true, (4061/12500)⟩, ⟨37, false, (540489/1000000)⟩, ⟨578, true, (243729/1000000)⟩, ⟨357, true, (237779/1000000)⟩, ⟨678, true, (20379/200000)⟩, ⟨567, true, (20487/200000)⟩, ⟨157, true, (25991/250000)⟩, ⟨567, true, (11843/125000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.polynomial 32, [28, 93, 71], ⟨37, true, (293517/1000000)⟩⟩, ⟨.polynomial 33, [99, 94, 6], ⟨56, true, (57687/200000)⟩⟩, ⟨.polynomial 34, [95, 94, 6], ⟨78, true, (57579/200000)⟩⟩, ⟨.polynomial 35, [96, 30, 60], ⟨69, true, (144929/500000)⟩⟩, ⟨.polynomial 36, [89, 86, 13], ⟨245, true, (380177/1000000)⟩⟩, ⟨.polynomial 37, [90, 85, 13], ⟨247, true, (156079/500000)⟩⟩, ⟨.polynomial 38, [12, 11, 66], ⟨156, true, (299399/1000000)⟩⟩, ⟨.polynomial 39, [67, 21, 64], ⟨169, true, (17529/62500)⟩⟩]
def state4 : List Endpoint := [⟨169, true, (17529/62500)⟩, ⟨156, true, (299399/1000000)⟩, ⟨247, true, (156079/500000)⟩, ⟨245, true, (380177/1000000)⟩, ⟨69, true, (144929/500000)⟩, ⟨78, true, (57579/200000)⟩, ⟨56, true, (57687/200000)⟩, ⟨37, true, (293517/1000000)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def kept5 : List Endpoint := [⟨169, true, (17529/62500)⟩, ⟨156, true, (299399/1000000)⟩, ⟨247, true, (156079/500000)⟩, ⟨245, true, (380177/1000000)⟩, ⟨69, true, (144929/500000)⟩, ⟨78, true, (57579/200000)⟩, ⟨56, true, (57687/200000)⟩, ⟨37, true, (293517/1000000)⟩, ⟨13, true, (4061/12500)⟩, ⟨37, false, (540489/1000000)⟩, ⟨578, true, (243729/1000000)⟩, ⟨357, true, (237779/1000000)⟩, ⟨678, true, (20379/200000)⟩, ⟨567, true, (20487/200000)⟩, ⟨467, true, (63079/500000)⟩, ⟨456, true, (194177/1000000)⟩, ⟨369, true, (166229/1000000)⟩, ⟨356, true, (196883/1000000)⟩, ⟨789, true, (46181/250000)⟩, ⟨59, true, (54569/500000)⟩, ⟨358, true, (51517/500000)⟩, ⟨127, true, (4923/40000)⟩, ⟨359, true, (115739/1000000)⟩, ⟨259, true, (57993/500000)⟩, ⟨389, true, (14283/125000)⟩, ⟨126, true, (69143/500000)⟩, ⟨36, true, (107517/1000000)⟩, ⟨189, false, (3760414041/5500000000)⟩, ⟨149, false, (26776781613/55000000000)⟩, ⟨145, false, (129704228053/250000000000)⟩, ⟨139, false, (69/100)⟩, ⟨124, false, (105891/125000)⟩, ⟨245, false, (69/100)⟩, ⟨239, false, (742439/1000000)⟩, ⟨236, false, (292560315267/1000000000000)⟩, ⟨123, false, (78617608149/125000000000)⟩, ⟨235, false, (742439/1000000)⟩, ⟨89, false, (174951/200000)⟩, ⟨69, false, (89114610629/200000000000)⟩, ⟨18, false, (721883/1000000)⟩, ⟨58, false, (174951/200000)⟩, ⟨56, false, (12222637871/25000000000)⟩, ⟨48, false, (721883/1000000)⟩, ⟨14, false, (721883/1000000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (458829131287/550000000000)⟩, ⟨35, false, (217817/250000)⟩, ⟨23, false, (15753813141/50000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (19109/125000)⟩, ⟨367, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (64617824071/125000000000)⟩, ⟨349, true, (338473469831/1375000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (120295771947/250000000000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨125, true, (2655965109/8000000000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (279/1000)⟩, ⟨89, true, (347/500)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨39, true, (347/500)⟩, ⟨38, true, (2644223357/25000000000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked5 : references state4 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 16, 17, 19, 20, 21, 24, 25, 27, 28, 29, 32, 34, 36, 40, 41, 43, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 62, 64, 65, 68, 71, 73, 74, 75, 77, 79, 81, 82, 83, 84, 85, 86, 88, 89, 90, 91, 93, 94, 95, 96, 97, 100, 101, 102, 103, 105, 106, 108, 109, 110, 114, 115, 116] = some kept5 := by decide +kernel

def steps5 : List Step := [⟨.barycentric ⟨(0,3,5), 7, 0,8, true⟩, [46, 11, 76, 7, 79, 40], ⟨78, false, (531363/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 0,9, true⟩, [47, 12, 77, 8, 79, 20], ⟨79, true, (22169/200000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 5,8, true⟩, [11, 57, 74, 28, 77, 22, 12], ⟨568, true, (232707/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 8,9, false⟩, [12, 58, 75, 29, 73, 27, 21], ⟨689, true, (228033/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 5,9, false⟩, [47, 55, 78, 81, 23, 56, 54], ⟨579, true, (95079/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 1,9, true⟩, [46, 18, 77, 81, 78, 55, 5], ⟨179, true, (128659/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 3,9, true⟩, [46, 3, 77, 12, 51, 28, 30], ⟨369, false, (52561/125000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 2,3, true⟩, [45, 55, 5, 79, 54, 41, 40], ⟨237, false, (135331/250000)⟩⟩]
def state5 : List Endpoint := [⟨237, false, (135331/250000)⟩, ⟨369, false, (52561/125000)⟩, ⟨179, true, (128659/1000000)⟩, ⟨579, true, (95079/1000000)⟩, ⟨689, true, (228033/1000000)⟩, ⟨568, true, (232707/1000000)⟩, ⟨79, true, (22169/200000)⟩, ⟨78, false, (531363/1000000)⟩] ++ kept5
theorem checked5 : replayWithCorners facts clauses kept5 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.barycentric ⟨(0,6,9), 7, 3,5, false⟩, [46, 56, 6, 80, 88, 25, 30], ⟨357, true, (256619/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 3,9, false⟩, [47, 57, 7, 81, 87, 25], ⟨379, true, (46551/250000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 2,3, false⟩, [9, 22, 81, 82, 92, 79, 78], ⟨236, true, (62777/500000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 0,3, false⟩, [48, 7, 15, 82, 90, 89], ⟨36, true, (10883/100000)⟩⟩, ⟨.barycentric ⟨(2,3,7), 6, 0,1, true⟩, [4, 67, 74, 1, 93, 20, 86], ⟨16, true, (132837/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,7), 6, 5,9, false⟩, [5, 68, 75, 2, 36, 35, 8], ⟨569, true, (5111/50000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 4,1, true⟩, [46, 29, 78, 80, 45, 68], ⟨146, false, (74771/125000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 5,9, false⟩, [46, 66, 36, 17, 38, 67, 65], ⟨579, true, (95523/1000000)⟩⟩]
def state6 : List Endpoint := [⟨579, true, (95523/1000000)⟩, ⟨146, false, (74771/125000)⟩, ⟨569, true, (5111/50000)⟩, ⟨16, true, (132837/1000000)⟩, ⟨36, true, (10883/100000)⟩, ⟨236, true, (62777/500000)⟩, ⟨379, true, (46551/250000)⟩, ⟨357, true, (256619/1000000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def kept7 : List Endpoint := [⟨579, true, (95523/1000000)⟩, ⟨146, false, (74771/125000)⟩, ⟨569, true, (5111/50000)⟩, ⟨16, true, (132837/1000000)⟩, ⟨36, true, (10883/100000)⟩, ⟨236, true, (62777/500000)⟩, ⟨379, true, (46551/250000)⟩, ⟨357, true, (256619/1000000)⟩, ⟨369, false, (52561/125000)⟩, ⟨179, true, (128659/1000000)⟩, ⟨689, true, (228033/1000000)⟩, ⟨79, true, (22169/200000)⟩, ⟨156, true, (299399/1000000)⟩, ⟨247, true, (156079/500000)⟩, ⟨245, true, (380177/1000000)⟩, ⟨78, true, (57579/200000)⟩, ⟨678, true, (20379/200000)⟩, ⟨567, true, (20487/200000)⟩, ⟨467, true, (63079/500000)⟩, ⟨59, true, (54569/500000)⟩, ⟨389, true, (14283/125000)⟩, ⟨126, true, (69143/500000)⟩, ⟨189, false, (3760414041/5500000000)⟩, ⟨149, false, (26776781613/55000000000)⟩, ⟨145, false, (129704228053/250000000000)⟩, ⟨139, false, (69/100)⟩, ⟨124, false, (105891/125000)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (78617608149/125000000000)⟩, ⟨235, false, (742439/1000000)⟩, ⟨89, false, (174951/200000)⟩, ⟨69, false, (89114610629/200000000000)⟩, ⟨18, false, (721883/1000000)⟩, ⟨58, false, (174951/200000)⟩, ⟨56, false, (12222637871/25000000000)⟩, ⟨48, false, (721883/1000000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (458829131287/550000000000)⟩, ⟨35, false, (217817/250000)⟩, ⟨23, false, (15753813141/50000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (64617824071/125000000000)⟩, ⟨349, true, (338473469831/1375000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (120295771947/250000000000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨125, true, (2655965109/8000000000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨39, true, (347/500)⟩, ⟨38, true, (2644223357/25000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked7 : references state6 [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 12, 14, 17, 18, 19, 21, 28, 29, 30, 35, 40, 41, 43, 44, 45, 46, 47, 48, 51, 52, 53, 54, 55, 56, 57, 58, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 87, 88, 89, 92, 94, 95, 98] = some kept7 := by decide +kernel

def steps7 : List Step := [⟨.barycentric ⟨(4,1,6), 7, 2,1, true⟩, [1, 41, 18, 43, 58, 21], ⟨127, true, (129399/1000000)⟩⟩, ⟨.polynomial 40, [47, 18], ⟨35, true, (140457/200000)⟩⟩, ⟨.polynomial 41, [19, 18], ⟨58, true, (35559/50000)⟩⟩, ⟨.polynomial 42, [19, 43], ⟨89, true, (140349/200000)⟩⟩, ⟨.polynomial 43, [42, 67, 11], ⟨37, false, (521649/1000000)⟩⟩, ⟨.polynomial 44, [9, 8, 53], ⟨13, true, (334667/1000000)⟩⟩, ⟨.polynomial 45, [10, 67, 52], ⟨37, true, (29483/100000)⟩⟩, ⟨.polynomial 46, [68, 18, 47], ⟨69, true, (59369/200000)⟩⟩]
def state7 : List Endpoint := [⟨69, true, (59369/200000)⟩, ⟨37, true, (29483/100000)⟩, ⟨13, true, (334667/1000000)⟩, ⟨37, false, (521649/1000000)⟩, ⟨89, true, (140349/200000)⟩, ⟨58, true, (35559/50000)⟩, ⟨35, true, (140457/200000)⟩, ⟨127, true, (129399/1000000)⟩] ++ kept7
theorem checked7 : replayWithCorners facts clauses kept7 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.polynomial 47, [13, 61, 54], ⟨237, true, (155777/500000)⟩⟩, ⟨.polynomial 48, [56, 15, 18], ⟨139, true, (407863/1000000)⟩⟩, ⟨.polynomial 49, [51, 19, 50], ⟨169, true, (314659/1000000)⟩⟩, ⟨.polynomial 4, [4, 30, 75, 74, 49], ⟨79, true, (111009/1000000)⟩⟩, ⟨.polynomial 50, [77, 4, 76, 72, 42], ⟨36, true, (4387/40000)⟩⟩, ⟨.polynomial 51, [10, 57, 32, 58, 49], ⟨589, true, (27641/250000)⟩⟩, ⟨.polynomial 10, [28, 56, 70, 58, 38], ⟨259, true, (127659/1000000)⟩⟩, ⟨.polynomial 13, [2, 4, 7, 63, 23], ⟨16, true, (5909/40000)⟩⟩]
def state8 : List Endpoint := [⟨16, true, (5909/40000)⟩, ⟨259, true, (127659/1000000)⟩, ⟨589, true, (27641/250000)⟩, ⟨36, true, (4387/40000)⟩, ⟨79, true, (111009/1000000)⟩, ⟨169, true, (314659/1000000)⟩, ⟨139, true, (407863/1000000)⟩, ⟨237, true, (155777/500000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def steps9 : List Step := [⟨.polynomial 14, [81, 61, 13, 67, 51], ⟨358, true, (105247/1000000)⟩⟩, ⟨.polynomial 52, [79, 3, 13, 59, 39], ⟨59, true, (27623/250000)⟩⟩, ⟨.polynomial 53, [6, 28, 14, 58, 49], ⟨789, true, (203279/1000000)⟩⟩, ⟨.polynomial 54, [69, 61, 9, 63, 42], ⟨359, true, (62467/500000)⟩⟩, ⟨.polynomial 19, [69, 80, 32, 85, 68, 17, 52], ⟨356, true, (101043/500000)⟩⟩, ⟨.polynomial 20, [69, 17, 10, 86, 11, 81, 53], ⟨369, true, (189053/1000000)⟩⟩, ⟨.polynomial 55, [62, 16, 10, 70, 14, 69, 47], ⟨67, true, (50039/500000)⟩⟩, ⟨.polynomial 22, [37, 71, 78, 75, 80, 72, 51], ⟨456, true, (101903/500000)⟩⟩]
def state9 : List Endpoint := [⟨456, true, (101903/500000)⟩, ⟨67, true, (50039/500000)⟩, ⟨369, true, (189053/1000000)⟩, ⟨356, true, (101043/500000)⟩, ⟨359, true, (62467/500000)⟩, ⟨789, true, (203279/1000000)⟩, ⟨59, true, (27623/250000)⟩, ⟨358, true, (105247/1000000)⟩] ++ state8
theorem checked9 : replayWithCorners facts clauses state8 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.polynomial 23, [81, 71, 77, 76, 37, 72, 52], ⟨467, true, (131061/1000000)⟩⟩, ⟨.polynomial 25, [9, 25, 14, 88, 87, 42, 56], ⟨157, true, (4749/40000)⟩⟩, ⟨.polynomial 26, [24, 66, 6, 3, 8, 72, 63], ⟨567, true, (21119/200000)⟩⟩, ⟨.polynomial 27, [92, 67, 47, 4, 23, 73, 64], ⟨678, true, (6483/62500)⟩⟩, ⟨.polynomial 29, [91, 38, 43, 30, 25, 68, 59], ⟨578, true, (262079/1000000)⟩⟩, ⟨.polynomial 32, [16, 6, 75], ⟨37, true, (302753/1000000)⟩⟩, ⟨.polynomial 33, [93, 7, 3], ⟨56, true, (298673/1000000)⟩⟩, ⟨.polynomial 36, [88, 86, 7], ⟨245, true, (194903/500000)⟩⟩]
def state10 : List Endpoint := [⟨245, true, (194903/500000)⟩, ⟨56, true, (298673/1000000)⟩, ⟨37, true, (302753/1000000)⟩, ⟨578, true, (262079/1000000)⟩, ⟨678, true, (6483/62500)⟩, ⟨567, true, (21119/200000)⟩, ⟨157, true, (4749/40000)⟩, ⟨467, true, (131061/1000000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.polynomial 37, [89, 85, 7], ⟨247, true, (317061/1000000)⟩⟩, ⟨.polynomial 56, [87, 32, 7], ⟨125, true, (85281/250000)⟩⟩, ⟨.polynomial 38, [8, 7, 75], ⟨156, true, (7933/25000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 0,8, true⟩, [73, 42, 98, 5, 100, 68], ⟨78, false, (512447/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 0,9, true⟩, [74, 43, 99, 6, 100, 18], ⟨79, true, (14059/125000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 5,8, true⟩, [32, 83, 14, 24, 34, 20, 8], ⟨568, true, (123123/500000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 8,9, false⟩, [33, 84, 15, 25, 34, 58, 19], ⟨689, true, (47543/200000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 1,9, true⟩, [73, 12, 16, 102, 101, 81, 28], ⟨179, true, (33791/250000)⟩⟩]
def state11 : List Endpoint := [⟨179, true, (33791/250000)⟩, ⟨689, true, (47543/200000)⟩, ⟨568, true, (123123/500000)⟩, ⟨79, true, (14059/125000)⟩, ⟨78, false, (512447/1000000)⟩, ⟨156, true, (7933/25000)⟩, ⟨125, true, (85281/250000)⟩, ⟨247, true, (317061/1000000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def kept12 : List Endpoint := [⟨179, true, (33791/250000)⟩, ⟨689, true, (47543/200000)⟩, ⟨568, true, (123123/500000)⟩, ⟨79, true, (14059/125000)⟩, ⟨78, false, (512447/1000000)⟩, ⟨156, true, (7933/25000)⟩, ⟨125, true, (85281/250000)⟩, ⟨247, true, (317061/1000000)⟩, ⟨245, true, (194903/500000)⟩, ⟨56, true, (298673/1000000)⟩, ⟨678, true, (6483/62500)⟩, ⟨567, true, (21119/200000)⟩, ⟨157, true, (4749/40000)⟩, ⟨467, true, (131061/1000000)⟩, ⟨456, true, (101903/500000)⟩, ⟨67, true, (50039/500000)⟩, ⟨369, true, (189053/1000000)⟩, ⟨356, true, (101043/500000)⟩, ⟨359, true, (62467/500000)⟩, ⟨59, true, (27623/250000)⟩, ⟨16, true, (5909/40000)⟩, ⟨259, true, (127659/1000000)⟩, ⟨589, true, (27641/250000)⟩, ⟨237, true, (155777/500000)⟩, ⟨58, true, (35559/50000)⟩, ⟨35, true, (140457/200000)⟩, ⟨127, true, (129399/1000000)⟩, ⟨146, false, (74771/125000)⟩, ⟨389, true, (14283/125000)⟩, ⟨189, false, (3760414041/5500000000)⟩, ⟨149, false, (26776781613/55000000000)⟩, ⟨145, false, (129704228053/250000000000)⟩, ⟨139, false, (69/100)⟩, ⟨124, false, (105891/125000)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (78617608149/125000000000)⟩, ⟨235, false, (742439/1000000)⟩, ⟨69, false, (89114610629/200000000000)⟩, ⟨18, false, (721883/1000000)⟩, ⟨58, false, (174951/200000)⟩, ⟨56, false, (12222637871/25000000000)⟩, ⟨48, false, (721883/1000000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (458829131287/550000000000)⟩, ⟨35, false, (217817/250000)⟩, ⟨23, false, (15753813141/50000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (64617824071/125000000000)⟩, ⟨349, true, (338473469831/1375000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (120295771947/250000000000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨39, true, (347/500)⟩, ⟨38, true, (2644223357/25000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked12 : references state11 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 12, 13, 14, 15, 16, 17, 18, 19, 20, 22, 24, 25, 26, 31, 37, 38, 39, 41, 60, 62, 63, 64, 65, 66, 67, 68, 69, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 97, 98, 99, 100, 102, 103, 104, 105, 106] = some kept12 := by decide +kernel

def steps12 : List Step := [⟨.barycentric ⟨(0,8,5), 6, 0,3, false⟩, [39, 2, 65, 9, 25, 69], ⟨36, true, (110777/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 3,9, true⟩, [40, 3, 66, 10, 44, 19, 29], ⟨369, false, (408409/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 3,5, false⟩, [39, 48, 5, 17, 27, 19, 20], ⟨357, true, (264913/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 3,9, false⟩, [40, 49, 6, 18, 71, 19], ⟨379, true, (48143/250000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 5,8, true⟩, [41, 50, 7, 19, 28, 6, 26], ⟨578, true, (270173/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 2,3, false⟩, [9, 15, 70, 20, 75, 28, 69], ⟨236, true, (132663/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 2,1, true⟩, [40, 20, 67, 68, 69, 12], ⟨126, true, (34879/250000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 5,9, false⟩, [40, 56, 33, 14, 28, 57, 55], ⟨579, true, (24201/250000)⟩⟩]
def state12 : List Endpoint := [⟨579, true, (24201/250000)⟩, ⟨126, true, (34879/250000)⟩, ⟨236, true, (132663/1000000)⟩, ⟨578, true, (270173/1000000)⟩, ⟨379, true, (48143/250000)⟩, ⟨357, true, (264913/1000000)⟩, ⟨369, false, (408409/1000000)⟩, ⟨36, true, (110777/1000000)⟩] ++ kept12
theorem checked12 : replayWithCorners facts clauses kept12 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.barycentric ⟨(4,1,6), 7, 2,1, true⟩, [35, 55, 21, 57, 71, 1], ⟨127, true, (12959/100000)⟩⟩, ⟨.polynomial 40, [61, 20], ⟨35, true, (141089/200000)⟩⟩, ⟨.polynomial 41, [21, 20], ⟨58, true, (716173/1000000)⟩⟩, ⟨.polynomial 42, [21, 57], ⟨89, true, (351789/500000)⟩⟩, ⟨.polynomial 43, [56, 79, 9], ⟨37, false, (102671/200000)⟩⟩, ⟨.polynomial 44, [12, 33, 67], ⟨13, true, (175751/500000)⟩⟩, ⟨.polynomial 45, [13, 29, 66], ⟨37, true, (60771/200000)⟩⟩, ⟨.polynomial 46, [30, 18, 61], ⟨69, true, (6111/20000)⟩⟩]
def state13 : List Endpoint := [⟨69, true, (6111/20000)⟩, ⟨37, true, (60771/200000)⟩, ⟨13, true, (175751/500000)⟩, ⟨37, false, (102671/200000)⟩, ⟨89, true, (351789/500000)⟩, ⟨58, true, (716173/1000000)⟩, ⟨35, true, (141089/200000)⟩, ⟨127, true, (12959/100000)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def steps14 : List Step := [⟨.polynomial 47, [10, 75, 68], ⟨237, true, (318663/1000000)⟩⟩, ⟨.polynomial 57, [77, 8, 29], ⟨125, true, (68263/200000)⟩⟩, ⟨.polynomial 48, [71, 14, 18], ⟨139, true, (6574/15625)⟩⟩, ⟨.polynomial 49, [66, 19, 65], ⟨169, true, (80291/250000)⟩⟩, ⟨.polynomial 3, [10, 85, 89, 29, 59], ⟨36, true, (111113/1000000)⟩⟩, ⟨.polynomial 4, [6, 40, 89, 88, 65], ⟨79, true, (28153/250000)⟩⟩, ⟨.polynomial 5, [85, 83, 84, 4, 56], ⟨126, true, (69771/500000)⟩⟩, ⟨.polynomial 51, [12, 73, 42, 74, 65], ⟨589, true, (5571/50000)⟩⟩]
def state14 : List Endpoint := [⟨589, true, (5571/50000)⟩, ⟨126, true, (69771/500000)⟩, ⟨79, true, (28153/250000)⟩, ⟨36, true, (111113/1000000)⟩, ⟨169, true, (80291/250000)⟩, ⟨139, true, (6574/15625)⟩, ⟨125, true, (68263/200000)⟩, ⟨237, true, (318663/1000000)⟩] ++ state13
theorem checked14 : replayWithCorners facts clauses state13 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.polynomial 10, [32, 72, 6, 74, 55], ⟨259, true, (8191/62500)⟩⟩, ⟨.polynomial 12, [88, 72, 2, 74, 52], ⟨127, true, (64797/500000)⟩⟩, ⟨.polynomial 13, [5, 6, 10, 80, 24], ⟨16, true, (78477/500000)⟩⟩, ⟨.polynomial 14, [96, 78, 16, 84, 68], ⟨358, true, (10589/100000)⟩⟩, ⟨.polynomial 52, [94, 4, 16, 76, 57], ⟨59, true, (110857/1000000)⟩⟩, ⟨.polynomial 53, [7, 30, 17, 75, 66], ⟨789, true, (206929/1000000)⟩⟩, ⟨.polynomial 54, [86, 78, 11, 80, 60], ⟨359, true, (127393/1000000)⟩⟩, ⟨.polynomial 19, [86, 96, 36, 100, 85, 20, 69], ⟨356, true, (41071/200000)⟩⟩]
def state15 : List Endpoint := [⟨356, true, (41071/200000)⟩, ⟨359, true, (127393/1000000)⟩, ⟨789, true, (206929/1000000)⟩, ⟨59, true, (110857/1000000)⟩, ⟨358, true, (10589/100000)⟩, ⟨16, true, (78477/500000)⟩, ⟨127, true, (64797/500000)⟩, ⟨259, true, (8191/62500)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def kept16 : List Endpoint := [⟨356, true, (41071/200000)⟩, ⟨359, true, (127393/1000000)⟩, ⟨789, true, (206929/1000000)⟩, ⟨59, true, (110857/1000000)⟩, ⟨358, true, (10589/100000)⟩, ⟨16, true, (78477/500000)⟩, ⟨127, true, (64797/500000)⟩, ⟨259, true, (8191/62500)⟩, ⟨589, true, (5571/50000)⟩, ⟨79, true, (28153/250000)⟩, ⟨36, true, (111113/1000000)⟩, ⟨169, true, (80291/250000)⟩, ⟨139, true, (6574/15625)⟩, ⟨237, true, (318663/1000000)⟩, ⟨69, true, (6111/20000)⟩, ⟨13, true, (175751/500000)⟩, ⟨37, false, (102671/200000)⟩, ⟨89, true, (351789/500000)⟩, ⟨58, true, (716173/1000000)⟩, ⟨35, true, (141089/200000)⟩, ⟨579, true, (24201/250000)⟩, ⟨578, true, (270173/1000000)⟩, ⟨357, true, (264913/1000000)⟩, ⟨247, true, (317061/1000000)⟩, ⟨245, true, (194903/500000)⟩, ⟨567, true, (21119/200000)⟩, ⟨146, false, (74771/125000)⟩, ⟨389, true, (14283/125000)⟩, ⟨189, false, (3760414041/5500000000)⟩, ⟨149, false, (26776781613/55000000000)⟩, ⟨145, false, (129704228053/250000000000)⟩, ⟨139, false, (69/100)⟩, ⟨124, false, (105891/125000)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (78617608149/125000000000)⟩, ⟨235, false, (742439/1000000)⟩, ⟨69, false, (89114610629/200000000000)⟩, ⟨18, false, (721883/1000000)⟩, ⟨58, false, (174951/200000)⟩, ⟨56, false, (12222637871/25000000000)⟩, ⟨48, false, (721883/1000000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (458829131287/550000000000)⟩, ⟨35, false, (217817/250000)⟩, ⟨23, false, (15753813141/50000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (64617824071/125000000000)⟩, ⟨349, true, (338473469831/1375000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (120295771947/250000000000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨39, true, (347/500)⟩, ⟨38, true, (2644223357/25000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked16 : references state15 [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 12, 13, 15, 16, 18, 19, 20, 21, 22, 24, 27, 29, 39, 40, 43, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102] = some kept16 := by decide +kernel

def steps16 : List Step := [⟨.polynomial 20, [53, 17, 11, 68, 12, 64, 37], ⟨369, true, (191901/1000000)⟩⟩, ⟨.polynomial 55, [46, 16, 10, 54, 15, 53, 32], ⟨67, true, (103737/1000000)⟩⟩, ⟨.polynomial 22, [26, 55, 62, 59, 63, 56, 36], ⟨456, true, (20523/100000)⟩⟩, ⟨.polynomial 23, [64, 55, 61, 60, 26, 56, 37], ⟨467, true, (65893/500000)⟩⟩, ⟨.polynomial 25, [9, 24, 15, 70, 69, 29, 40], ⟨157, true, (30793/250000)⟩⟩, ⟨.polynomial 26, [24, 50, 6, 3, 8, 56, 47], ⟨567, true, (53421/500000)⟩⟩, ⟨.polynomial 27, [74, 51, 33, 4, 23, 57, 48], ⟨678, true, (52217/500000)⟩⟩, ⟨.polynomial 32, [17, 5, 58], ⟨37, true, (6157/20000)⟩⟩]
def state16 : List Endpoint := [⟨37, true, (6157/20000)⟩, ⟨678, true, (52217/500000)⟩, ⟨567, true, (53421/500000)⟩, ⟨157, true, (30793/250000)⟩, ⟨467, true, (65893/500000)⟩, ⟨456, true, (20523/100000)⟩, ⟨67, true, (103737/1000000)⟩, ⟨369, true, (191901/1000000)⟩] ++ kept16
theorem checked16 : replayWithCorners facts clauses kept16 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.polynomial 33, [74, 6, 2], ⟨56, true, (303579/1000000)⟩⟩, ⟨.polynomial 36, [70, 69, 6], ⟨245, true, (39123/100000)⟩⟩, ⟨.polynomial 37, [71, 68, 6], ⟨247, true, (158893/500000)⟩⟩, ⟨.polynomial 56, [70, 17, 6], ⟨125, true, (172883/500000)⟩⟩, ⟨.polynomial 38, [7, 6, 58], ⟨156, true, (161507/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 0,8, true⟩, [56, 35, 79, 5, 81, 51], ⟨78, false, (12603/25000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 0,9, true⟩, [57, 36, 80, 6, 81, 17], ⟨79, true, (113247/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 5,8, true⟩, [31, 66, 13, 25, 33, 19, 36], ⟨568, true, (252007/1000000)⟩⟩]
def state17 : List Endpoint := [⟨568, true, (252007/1000000)⟩, ⟨79, true, (113247/1000000)⟩, ⟨78, false, (12603/25000)⟩, ⟨156, true, (161507/500000)⟩, ⟨125, true, (172883/500000)⟩, ⟨247, true, (158893/500000)⟩, ⟨245, true, (39123/100000)⟩, ⟨56, true, (303579/1000000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def steps18 : List Step := [⟨.barycentric ⟨(0,3,7), 6, 8,9, false⟩, [32, 67, 14, 26, 33, 43, 18], ⟨689, true, (241081/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 1,9, true⟩, [56, 11, 15, 83, 82, 64, 28], ⟨179, true, (136401/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 0,3, false⟩, [56, 2, 82, 9, 37, 86], ⟨36, true, (55853/500000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 3,9, true⟩, [57, 3, 83, 10, 61, 20, 46], ⟨369, false, (100707/250000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 3,5, false⟩, [56, 65, 5, 18, 39, 20, 21], ⟨357, true, (133929/500000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 3,9, false⟩, [57, 66, 6, 19, 88, 20], ⟨379, true, (1549/8000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 5,8, true⟩, [58, 67, 7, 20, 40, 6, 30], ⟨578, true, (2187/8000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 2,3, false⟩, [9, 16, 87, 21, 92, 36, 86], ⟨236, true, (13463/100000)⟩⟩]
def state18 : List Endpoint := [⟨236, true, (13463/100000)⟩, ⟨578, true, (2187/8000)⟩, ⟨379, true, (1549/8000)⟩, ⟨357, true, (133929/500000)⟩, ⟨369, false, (100707/250000)⟩, ⟨36, true, (55853/500000)⟩, ⟨179, true, (136401/1000000)⟩, ⟨689, true, (241081/1000000)⟩] ++ state17
theorem checked18 : replayWithCorners facts clauses state17 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.barycentric ⟨(2,4,5), 6, 2,1, true⟩, [57, 21, 84, 85, 86, 12], ⟨126, true, (70071/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 5,9, false⟩, [57, 73, 31, 14, 32, 74, 72], ⟨579, true, (97177/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 2,1, true⟩, [52, 72, 22, 74, 88, 1], ⟨127, true, (129687/1000000)⟩⟩, ⟨.polynomial 40, [78, 21], ⟨35, true, (176673/250000)⟩⟩, ⟨.polynomial 41, [22, 21], ⟨58, true, (359063/500000)⟩⟩, ⟨.polynomial 42, [22, 74], ⟨89, true, (176071/250000)⟩⟩, ⟨.polynomial 43, [73, 96, 9], ⟨37, false, (51041/100000)⟩⟩, ⟨.polynomial 44, [12, 36, 84], ⟨13, true, (18083/50000)⟩⟩]
def state19 : List Endpoint := [⟨13, true, (18083/50000)⟩, ⟨37, false, (51041/100000)⟩, ⟨89, true, (176071/250000)⟩, ⟨58, true, (359063/500000)⟩, ⟨35, true, (176673/250000)⟩, ⟨127, true, (129687/1000000)⟩, ⟨579, true, (97177/1000000)⟩, ⟨126, true, (70071/500000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def kept20 : List Endpoint := [⟨13, true, (18083/50000)⟩, ⟨37, false, (51041/100000)⟩, ⟨89, true, (176071/250000)⟩, ⟨58, true, (359063/500000)⟩, ⟨35, true, (176673/250000)⟩, ⟨127, true, (129687/1000000)⟩, ⟨579, true, (97177/1000000)⟩, ⟨236, true, (13463/100000)⟩, ⟨578, true, (2187/8000)⟩, ⟨379, true, (1549/8000)⟩, ⟨357, true, (133929/500000)⟩, ⟨369, false, (100707/250000)⟩, ⟨36, true, (55853/500000)⟩, ⟨179, true, (136401/1000000)⟩, ⟨689, true, (241081/1000000)⟩, ⟨79, true, (113247/1000000)⟩, ⟨156, true, (161507/500000)⟩, ⟨247, true, (158893/500000)⟩, ⟨245, true, (39123/100000)⟩, ⟨56, true, (303579/1000000)⟩, ⟨567, true, (53421/500000)⟩, ⟨157, true, (30793/250000)⟩, ⟨67, true, (103737/1000000)⟩, ⟨59, true, (110857/1000000)⟩, ⟨146, false, (74771/125000)⟩, ⟨389, true, (14283/125000)⟩, ⟨189, false, (3760414041/5500000000)⟩, ⟨149, false, (26776781613/55000000000)⟩, ⟨145, false, (129704228053/250000000000)⟩, ⟨139, false, (69/100)⟩, ⟨124, false, (105891/125000)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (78617608149/125000000000)⟩, ⟨235, false, (742439/1000000)⟩, ⟨69, false, (89114610629/200000000000)⟩, ⟨18, false, (721883/1000000)⟩, ⟨58, false, (174951/200000)⟩, ⟨56, false, (12222637871/25000000000)⟩, ⟨48, false, (721883/1000000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (458829131287/550000000000)⟩, ⟨35, false, (217817/250000)⟩, ⟨23, false, (15753813141/50000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (64617824071/125000000000)⟩, ⟨349, true, (338473469831/1375000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (120295771947/250000000000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨39, true, (347/500)⟩, ⟨38, true, (2644223357/25000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked20 : references state19 [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 12, 13, 14, 15, 17, 19, 21, 22, 23, 26, 27, 30, 35, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101] = some kept20 := by decide +kernel

def steps20 : List Step := [⟨.polynomial 45, [12, 22, 49], ⟨37, true, (308443/1000000)⟩⟩, ⟨.polynomial 46, [23, 16, 44], ⟨69, true, (9687/31250)⟩⟩, ⟨.polynomial 47, [9, 58, 51], ⟨237, true, (32063/100000)⟩⟩, ⟨.polynomial 57, [60, 8, 24], ⟨125, true, (345859/1000000)⟩⟩, ⟨.polynomial 48, [54, 13, 17], ⟨139, true, (211513/500000)⟩⟩, ⟨.polynomial 49, [49, 18, 48], ⟨169, true, (322401/1000000)⟩⟩, ⟨.polynomial 3, [10, 68, 72, 25, 42], ⟨36, true, (55919/500000)⟩⟩, ⟨.polynomial 4, [6, 30, 72, 71, 48], ⟨79, true, (113323/1000000)⟩⟩]
def state20 : List Endpoint := [⟨79, true, (113323/1000000)⟩, ⟨36, true, (55919/500000)⟩, ⟨169, true, (322401/1000000)⟩, ⟨139, true, (211513/500000)⟩, ⟨125, true, (345859/1000000)⟩, ⟨237, true, (32063/100000)⟩, ⟨69, true, (9687/31250)⟩, ⟨37, true, (308443/1000000)⟩] ++ kept20
theorem checked20 : replayWithCorners facts clauses kept20 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.polynomial 5, [68, 66, 67, 4, 39], ⟨126, true, (70077/500000)⟩⟩, ⟨.polynomial 51, [12, 56, 32, 57, 48], ⟨589, true, (27933/250000)⟩⟩, ⟨.polynomial 10, [28, 55, 6, 57, 38], ⟨259, true, (66063/500000)⟩⟩, ⟨.polynomial 12, [71, 55, 2, 57, 35], ⟨127, true, (129689/1000000)⟩⟩, ⟨.polynomial 13, [5, 6, 10, 63, 23], ⟨16, true, (80537/500000)⟩⟩, ⟨.polynomial 14, [79, 61, 16, 67, 51], ⟨358, true, (53071/500000)⟩⟩, ⟨.polynomial 52, [77, 4, 16, 59, 40], ⟨59, true, (27749/250000)⟩⟩, ⟨.polynomial 53, [7, 29, 17, 58, 49], ⟨789, true, (26039/125000)⟩⟩]
def state21 : List Endpoint := [⟨789, true, (26039/125000)⟩, ⟨59, true, (27749/250000)⟩, ⟨358, true, (53071/500000)⟩, ⟨16, true, (80537/500000)⟩, ⟨127, true, (129689/1000000)⟩, ⟨259, true, (66063/500000)⟩, ⟨589, true, (27933/250000)⟩, ⟨126, true, (70077/500000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def steps22 : List Step := [⟨.polynomial 54, [69, 61, 11, 63, 43], ⟨359, true, (12783/100000)⟩⟩, ⟨.polynomial 19, [69, 79, 33, 83, 68, 20, 52], ⟨356, true, (5161/25000)⟩⟩, ⟨.polynomial 20, [69, 20, 12, 84, 13, 80, 53], ⟨369, true, (48117/250000)⟩⟩, ⟨.polynomial 55, [62, 19, 11, 70, 17, 69, 48], ⟨67, true, (105799/1000000)⟩⟩, ⟨.polynomial 22, [38, 71, 78, 75, 79, 72, 52], ⟨456, true, (642/3125)⟩⟩, ⟨.polynomial 23, [80, 71, 77, 76, 38, 72, 53], ⟨467, true, (131893/1000000)⟩⟩, ⟨.polynomial 25, [9, 28, 16, 86, 85, 42, 56], ⟨157, true, (1559/12500)⟩⟩, ⟨.polynomial 26, [27, 66, 6, 3, 8, 72, 63], ⟨567, true, (53683/500000)⟩⟩]
def state22 : List Endpoint := [⟨567, true, (53683/500000)⟩, ⟨157, true, (1559/12500)⟩, ⟨467, true, (131893/1000000)⟩, ⟨456, true, (642/3125)⟩, ⟨67, true, (105799/1000000)⟩, ⟨369, true, (48117/250000)⟩, ⟨356, true, (5161/25000)⟩, ⟨359, true, (12783/100000)⟩] ++ state21
theorem checked22 : replayWithCorners facts clauses state21 steps22 = some state22 := by
  decide +kernel

def steps23 : List Step := [⟨.polynomial 27, [90, 67, 49, 4, 26, 73, 64], ⟨678, true, (20959/200000)⟩⟩, ⟨.polynomial 32, [18, 5, 74], ⟨37, true, (310637/1000000)⟩⟩, ⟨.polynomial 33, [90, 6, 2], ⟨56, true, (61233/200000)⟩⟩, ⟨.polynomial 34, [7, 89, 2], ⟨78, true, (151797/500000)⟩⟩, ⟨.polynomial 36, [87, 86, 7], ⟨245, true, (4893/12500)⟩⟩, ⟨.polynomial 37, [88, 85, 7], ⟨247, true, (317893/1000000)⟩⟩, ⟨.polynomial 56, [87, 18, 7], ⟨125, true, (347409/1000000)⟩⟩, ⟨.polynomial 38, [8, 7, 75], ⟨156, true, (162543/500000)⟩⟩]
def state23 : List Endpoint := [⟨156, true, (162543/500000)⟩, ⟨125, true, (347409/1000000)⟩, ⟨247, true, (317893/1000000)⟩, ⟨245, true, (4893/12500)⟩, ⟨78, true, (151797/500000)⟩, ⟨56, true, (61233/200000)⟩, ⟨37, true, (310637/1000000)⟩, ⟨678, true, (20959/200000)⟩] ++ state22
theorem checked23 : replayWithCorners facts clauses state22 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.barycentric ⟨(0,3,5), 7, 0,8, true⟩, [73, 42, 96, 6, 98, 68], ⟨78, false, (501163/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 0,9, true⟩, [74, 43, 97, 7, 98, 18], ⟨79, true, (28413/250000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 2,3, true⟩, [75, 44, 98, 8, 76, 67], ⟨237, false, (106361/200000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 5,8, true⟩, [36, 84, 15, 28, 38, 21, 43], ⟨568, true, (63573/250000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 8,9, false⟩, [37, 85, 16, 29, 38, 61, 20], ⟨689, true, (30297/125000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 1,9, true⟩, [74, 13, 17, 101, 100, 82, 31], ⟨179, true, (34159/250000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 0,3, false⟩, [74, 2, 100, 11, 42, 104], ⟨36, true, (112151/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 3,9, true⟩, [75, 3, 101, 12, 79, 22, 64], ⟨369, false, (199989/500000)⟩⟩]
def state24 : List Endpoint := [⟨369, false, (199989/500000)⟩, ⟨36, true, (112151/1000000)⟩, ⟨179, true, (34159/250000)⟩, ⟨689, true, (30297/125000)⟩, ⟨568, true, (63573/250000)⟩, ⟨237, false, (106361/200000)⟩, ⟨79, true, (28413/250000)⟩, ⟨78, false, (501163/1000000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def kept25 : List Endpoint := [⟨369, false, (199989/500000)⟩, ⟨36, true, (112151/1000000)⟩, ⟨179, true, (34159/250000)⟩, ⟨689, true, (30297/125000)⟩, ⟨237, false, (106361/200000)⟩, ⟨79, true, (28413/250000)⟩, ⟨78, false, (501163/1000000)⟩, ⟨156, true, (162543/500000)⟩, ⟨125, true, (347409/1000000)⟩, ⟨247, true, (317893/1000000)⟩, ⟨245, true, (4893/12500)⟩, ⟨78, true, (151797/500000)⟩, ⟨56, true, (61233/200000)⟩, ⟨678, true, (20959/200000)⟩, ⟨567, true, (53683/500000)⟩, ⟨157, true, (1559/12500)⟩, ⟨467, true, (131893/1000000)⟩, ⟨456, true, (642/3125)⟩, ⟨67, true, (105799/1000000)⟩, ⟨369, true, (48117/250000)⟩, ⟨356, true, (5161/25000)⟩, ⟨359, true, (12783/100000)⟩, ⟨59, true, (27749/250000)⟩, ⟨16, true, (80537/500000)⟩, ⟨127, true, (129689/1000000)⟩, ⟨259, true, (66063/500000)⟩, ⟨237, true, (32063/100000)⟩, ⟨35, true, (176673/250000)⟩, ⟨579, true, (97177/1000000)⟩, ⟨146, false, (74771/125000)⟩, ⟨389, true, (14283/125000)⟩, ⟨189, false, (3760414041/5500000000)⟩, ⟨149, false, (26776781613/55000000000)⟩, ⟨145, false, (129704228053/250000000000)⟩, ⟨139, false, (69/100)⟩, ⟨124, false, (105891/125000)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (78617608149/125000000000)⟩, ⟨235, false, (742439/1000000)⟩, ⟨69, false, (89114610629/200000000000)⟩, ⟨18, false, (721883/1000000)⟩, ⟨58, false, (174951/200000)⟩, ⟨56, false, (12222637871/25000000000)⟩, ⟨48, false, (721883/1000000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (458829131287/550000000000)⟩, ⟨35, false, (217817/250000)⟩, ⟨23, false, (15753813141/50000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (64617824071/125000000000)⟩, ⟨349, true, (338473469831/1375000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (120295771947/250000000000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨39, true, (347/500)⟩, ⟨38, true, (2644223357/25000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked25 : references state24 [0, 1, 2, 3, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 16, 17, 18, 19, 20, 21, 22, 23, 25, 27, 28, 29, 37, 44, 46, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107] = some kept25 := by decide +kernel

def steps25 : List Step := [⟨.barycentric ⟨(0,6,9), 7, 3,5, false⟩, [39, 48, 5, 18, 27, 20, 21], ⟨357, true, (268701/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 3,9, false⟩, [40, 49, 6, 19, 71, 20], ⟨379, true, (24243/125000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 2,3, false⟩, [8, 15, 69, 20, 74, 28, 68], ⟨236, true, (3381/25000)⟩⟩, ⟨.barycentric ⟨(2,3,7), 6, 5,9, false⟩, [7, 57, 64, 0, 28, 24, 31], ⟨569, true, (108649/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 2,1, true⟩, [40, 21, 67, 68, 69, 12], ⟨126, true, (140363/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 5,9, false⟩, [40, 56, 29, 14, 30, 57, 55], ⟨579, true, (19459/200000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 2,1, true⟩, [35, 55, 22, 57, 71, 1], ⟨127, true, (64861/500000)⟩⟩, ⟨.polynomial 40, [61, 21], ⟨35, true, (44201/62500)⟩⟩]
def state25 : List Endpoint := [⟨35, true, (44201/62500)⟩, ⟨127, true, (64861/500000)⟩, ⟨579, true, (19459/200000)⟩, ⟨126, true, (140363/1000000)⟩, ⟨569, true, (108649/1000000)⟩, ⟨236, true, (3381/25000)⟩, ⟨379, true, (24243/125000)⟩, ⟨357, true, (268701/1000000)⟩] ++ kept25
theorem checked25 : replayWithCorners facts clauses kept25 steps25 = some state25 := by
  decide +kernel

def steps26 : List Step := [⟨.polynomial 41, [22, 21], ⟨58, true, (719011/1000000)⟩⟩, ⟨.polynomial 42, [22, 57], ⟨89, true, (140929/200000)⟩⟩, ⟨.polynomial 43, [56, 79, 9], ⟨37, false, (509567/1000000)⟩⟩, ⟨.polynomial 44, [12, 34, 67], ⟨13, true, (14649/40000)⟩⟩, ⟨.polynomial 45, [13, 30, 66], ⟨37, true, (6219/20000)⟩⟩, ⟨.polynomial 46, [31, 18, 61], ⟨69, true, (312451/1000000)⟩⟩, ⟨.polynomial 47, [11, 75, 68], ⟨237, true, (8031/25000)⟩⟩, ⟨.polynomial 57, [77, 8, 30], ⟨125, true, (173721/500000)⟩⟩]
def state26 : List Endpoint := [⟨125, true, (173721/500000)⟩, ⟨237, true, (8031/25000)⟩, ⟨69, true, (312451/1000000)⟩, ⟨37, true, (6219/20000)⟩, ⟨13, true, (14649/40000)⟩, ⟨37, false, (509567/1000000)⟩, ⟨89, true, (140929/200000)⟩, ⟨58, true, (719011/1000000)⟩] ++ state25
theorem checked26 : replayWithCorners facts clauses state25 steps26 = some state26 := by
  decide +kernel

def steps27 : List Step := [⟨.polynomial 48, [71, 14, 18], ⟨139, true, (21179/50000)⟩⟩, ⟨.polynomial 49, [66, 19, 65], ⟨169, true, (80659/250000)⟩⟩, ⟨.polynomial 3, [10, 85, 89, 30, 59], ⟨36, true, (112207/1000000)⟩⟩, ⟨.polynomial 4, [6, 41, 89, 88, 65], ⟨79, true, (28423/250000)⟩⟩, ⟨.polynomial 5, [85, 83, 84, 4, 56], ⟨126, true, (8773/62500)⟩⟩, ⟨.polynomial 51, [12, 73, 43, 74, 65], ⟨589, true, (11187/100000)⟩⟩, ⟨.polynomial 10, [32, 72, 6, 74, 55], ⟨259, true, (132447/1000000)⟩⟩, ⟨.polynomial 12, [88, 72, 2, 74, 52], ⟨127, true, (129723/1000000)⟩⟩]
def state27 : List Endpoint := [⟨127, true, (129723/1000000)⟩, ⟨259, true, (132447/1000000)⟩, ⟨589, true, (11187/100000)⟩, ⟨126, true, (8773/62500)⟩, ⟨79, true, (28423/250000)⟩, ⟨36, true, (112207/1000000)⟩, ⟨169, true, (80659/250000)⟩, ⟨139, true, (21179/50000)⟩] ++ state26
theorem checked27 : replayWithCorners facts clauses state26 steps27 = some state27 := by
  decide +kernel

def steps28 : List Step := [⟨.polynomial 13, [5, 6, 10, 80, 24], ⟨16, true, (81579/500000)⟩⟩, ⟨.polynomial 14, [96, 78, 16, 84, 68], ⟨358, true, (6641/62500)⟩⟩, ⟨.polynomial 52, [94, 4, 16, 76, 57], ⟨59, true, (13883/125000)⟩⟩, ⟨.polynomial 53, [7, 30, 17, 75, 66], ⟨789, true, (208917/1000000)⟩⟩, ⟨.polynomial 54, [86, 78, 11, 80, 60], ⟨359, true, (1999/15625)⟩⟩, ⟨.polynomial 19, [86, 96, 36, 100, 85, 20, 69], ⟨356, true, (103429/500000)⟩⟩, ⟨.polynomial 20, [86, 20, 12, 101, 13, 97, 70], ⟨369, true, (9631/50000)⟩⟩, ⟨.polynomial 55, [79, 19, 11, 87, 17, 86, 65], ⟨67, true, (106797/1000000)⟩⟩]
def state28 : List Endpoint := [⟨67, true, (106797/1000000)⟩, ⟨369, true, (9631/50000)⟩, ⟨356, true, (103429/500000)⟩, ⟨359, true, (1999/15625)⟩, ⟨789, true, (208917/1000000)⟩, ⟨59, true, (13883/125000)⟩, ⟨358, true, (6641/62500)⟩, ⟨16, true, (81579/500000)⟩] ++ state27
theorem checked28 : replayWithCorners facts clauses state27 steps28 = some state28 := by
  decide +kernel

def kept29 : List Endpoint := [⟨67, true, (106797/1000000)⟩, ⟨369, true, (9631/50000)⟩, ⟨356, true, (103429/500000)⟩, ⟨359, true, (1999/15625)⟩, ⟨789, true, (208917/1000000)⟩, ⟨59, true, (13883/125000)⟩, ⟨358, true, (6641/62500)⟩, ⟨16, true, (81579/500000)⟩, ⟨127, true, (129723/1000000)⟩, ⟨259, true, (132447/1000000)⟩, ⟨36, true, (112207/1000000)⟩, ⟨169, true, (80659/250000)⟩, ⟨237, true, (8031/25000)⟩, ⟨37, false, (509567/1000000)⟩, ⟨89, true, (140929/200000)⟩, ⟨58, true, (719011/1000000)⟩, ⟨35, true, (44201/62500)⟩, ⟨579, true, (19459/200000)⟩, ⟨569, true, (108649/1000000)⟩, ⟨357, true, (268701/1000000)⟩, ⟨689, true, (30297/125000)⟩, ⟨247, true, (317893/1000000)⟩, ⟨245, true, (4893/12500)⟩, ⟨78, true, (151797/500000)⟩, ⟨567, true, (53683/500000)⟩, ⟨146, false, (74771/125000)⟩, ⟨389, true, (14283/125000)⟩, ⟨189, false, (3760414041/5500000000)⟩, ⟨149, false, (26776781613/55000000000)⟩, ⟨145, false, (129704228053/250000000000)⟩, ⟨139, false, (69/100)⟩, ⟨124, false, (105891/125000)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (78617608149/125000000000)⟩, ⟨235, false, (742439/1000000)⟩, ⟨69, false, (89114610629/200000000000)⟩, ⟨18, false, (721883/1000000)⟩, ⟨58, false, (174951/200000)⟩, ⟨56, false, (12222637871/25000000000)⟩, ⟨48, false, (721883/1000000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (458829131287/550000000000)⟩, ⟨35, false, (217817/250000)⟩, ⟨23, false, (15753813141/50000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (64617824071/125000000000)⟩, ⟨349, true, (338473469831/1375000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (120295771947/250000000000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨39, true, (347/500)⟩, ⟨38, true, (2644223357/25000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked29 : references state28 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 13, 14, 17, 21, 22, 23, 24, 26, 28, 31, 35, 41, 42, 43, 46, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104] = some kept29 := by decide +kernel

def steps29 : List Step := [⟨.polynomial 22, [22, 52, 59, 56, 60, 53, 33], ⟨456, true, (205471/1000000)⟩⟩, ⟨.polynomial 23, [61, 52, 58, 57, 22, 53, 34], ⟨467, true, (131909/1000000)⟩⟩, ⟨.polynomial 25, [9, 19, 13, 67, 66, 26, 37], ⟨157, true, (125377/1000000)⟩⟩, ⟨.polynomial 26, [19, 47, 6, 3, 8, 53, 44], ⟨567, true, (107599/1000000)⟩⟩, ⟨.polynomial 27, [71, 48, 30, 4, 18, 54, 45], ⟨678, true, (26243/250000)⟩⟩, ⟨.polynomial 29, [70, 25, 28, 23, 20, 49, 40], ⟨578, true, (274689/1000000)⟩⟩, ⟨.polynomial 32, [16, 6, 56], ⟨37, true, (78001/250000)⟩⟩, ⟨.polynomial 33, [72, 7, 3], ⟨56, true, (76849/250000)⟩⟩]
def state29 : List Endpoint := [⟨56, true, (76849/250000)⟩, ⟨37, true, (78001/250000)⟩, ⟨578, true, (274689/1000000)⟩, ⟨678, true, (26243/250000)⟩, ⟨567, true, (107599/1000000)⟩, ⟨157, true, (125377/1000000)⟩, ⟨467, true, (131909/1000000)⟩, ⟨456, true, (205471/1000000)⟩] ++ kept29
theorem checked29 : replayWithCorners facts clauses kept29 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.polynomial 34, [8, 71, 3], ⟨78, true, (304769/1000000)⟩⟩, ⟨.polynomial 36, [69, 68, 8], ⟨245, true, (391471/1000000)⟩⟩, ⟨.polynomial 37, [70, 67, 8], ⟨247, true, (317909/1000000)⟩⟩, ⟨.polynomial 56, [69, 19, 8], ⟨125, true, (3481/10000)⟩⟩, ⟨.polynomial 38, [9, 8, 57], ⟨156, true, (40747/125000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 0,8, true⟩, [55, 32, 78, 6, 80, 50], ⟨78, false, (500317/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 0,9, true⟩, [56, 33, 79, 7, 80, 19], ⟨79, true, (2277/20000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 2,3, true⟩, [57, 34, 80, 8, 58, 49], ⟨237, false, (531391/1000000)⟩⟩]
def state30 : List Endpoint := [⟨237, false, (531391/1000000)⟩, ⟨79, true, (2277/20000)⟩, ⟨78, false, (500317/1000000)⟩, ⟨156, true, (40747/125000)⟩, ⟨125, true, (3481/10000)⟩, ⟨247, true, (317909/1000000)⟩, ⟨245, true, (391471/1000000)⟩, ⟨78, true, (304769/1000000)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

def steps31 : List Step := [⟨.barycentric ⟨(0,3,7), 6, 5,8, true⟩, [29, 66, 16, 26, 31, 22, 10], ⟨568, true, (255177/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 8,9, false⟩, [30, 67, 17, 27, 31, 43, 21], ⟨689, true, (48571/200000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 1,9, true⟩, [56, 14, 18, 83, 82, 64, 29], ⟨179, true, (136681/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 0,3, false⟩, [56, 2, 82, 11, 35, 86], ⟨36, true, (28089/250000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 3,9, true⟩, [57, 3, 83, 12, 61, 23, 46], ⟨369, false, (398631/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 3,5, false⟩, [56, 65, 6, 21, 37, 23, 24], ⟨357, true, (16813/62500)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 3,9, false⟩, [57, 66, 7, 22, 88, 23], ⟨379, true, (48517/250000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 2,3, false⟩, [9, 18, 86, 23, 91, 35, 85], ⟨236, true, (5417/40000)⟩⟩]
def state31 : List Endpoint := [⟨236, true, (5417/40000)⟩, ⟨379, true, (48517/250000)⟩, ⟨357, true, (16813/62500)⟩, ⟨369, false, (398631/1000000)⟩, ⟨36, true, (28089/250000)⟩, ⟨179, true, (136681/1000000)⟩, ⟨689, true, (48571/200000)⟩, ⟨568, true, (255177/1000000)⟩] ++ state30
theorem checked31 : replayWithCorners facts clauses state30 steps31 = some state31 := by
  decide +kernel

def steps32 : List Step := [⟨.barycentric ⟨(2,3,7), 6, 5,9, false⟩, [8, 74, 81, 0, 33, 27, 41], ⟨569, true, (108809/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 2,1, true⟩, [57, 24, 84, 85, 86, 13], ⟨126, true, (17557/125000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 5,9, false⟩, [57, 73, 34, 15, 35, 74, 72], ⟨579, true, (9733/100000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 2,1, true⟩, [52, 72, 25, 74, 88, 1], ⟨127, true, (16217/125000)⟩⟩, ⟨.polynomial 40, [78, 24], ⟨35, true, (707449/1000000)⟩⟩, ⟨.polynomial 41, [25, 24], ⟨58, true, (719421/1000000)⟩⟩, ⟨.polynomial 42, [25, 74], ⟨89, true, (352411/500000)⟩⟩, ⟨.polynomial 43, [73, 96, 9], ⟨37, false, (25463/50000)⟩⟩]
def state32 : List Endpoint := [⟨37, false, (25463/50000)⟩, ⟨89, true, (352411/500000)⟩, ⟨58, true, (719421/1000000)⟩, ⟨35, true, (707449/1000000)⟩, ⟨127, true, (16217/125000)⟩, ⟨579, true, (9733/100000)⟩, ⟨126, true, (17557/125000)⟩, ⟨569, true, (108809/1000000)⟩] ++ state31
theorem checked32 : replayWithCorners facts clauses state31 steps32 = some state32 := by
  decide +kernel

def kept33 : List Endpoint := [⟨37, false, (25463/50000)⟩, ⟨89, true, (352411/500000)⟩, ⟨58, true, (719421/1000000)⟩, ⟨35, true, (707449/1000000)⟩, ⟨127, true, (16217/125000)⟩, ⟨579, true, (9733/100000)⟩, ⟨569, true, (108809/1000000)⟩, ⟨236, true, (5417/40000)⟩, ⟨379, true, (48517/250000)⟩, ⟨357, true, (16813/62500)⟩, ⟨369, false, (398631/1000000)⟩, ⟨36, true, (28089/250000)⟩, ⟨179, true, (136681/1000000)⟩, ⟨689, true, (48571/200000)⟩, ⟨79, true, (2277/20000)⟩, ⟨156, true, (40747/125000)⟩, ⟨247, true, (317909/1000000)⟩, ⟨245, true, (391471/1000000)⟩, ⟨78, true, (304769/1000000)⟩, ⟨56, true, (76849/250000)⟩, ⟨567, true, (107599/1000000)⟩, ⟨157, true, (125377/1000000)⟩, ⟨67, true, (106797/1000000)⟩, ⟨59, true, (13883/125000)⟩, ⟨16, true, (81579/500000)⟩, ⟨146, false, (74771/125000)⟩, ⟨389, true, (14283/125000)⟩, ⟨189, false, (3760414041/5500000000)⟩, ⟨149, false, (26776781613/55000000000)⟩, ⟨145, false, (129704228053/250000000000)⟩, ⟨139, false, (69/100)⟩, ⟨124, false, (105891/125000)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (78617608149/125000000000)⟩, ⟨235, false, (742439/1000000)⟩, ⟨69, false, (89114610629/200000000000)⟩, ⟨18, false, (721883/1000000)⟩, ⟨58, false, (174951/200000)⟩, ⟨56, false, (12222637871/25000000000)⟩, ⟨48, false, (721883/1000000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (458829131287/550000000000)⟩, ⟨35, false, (217817/250000)⟩, ⟨23, false, (15753813141/50000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (64617824071/125000000000)⟩, ⟨349, true, (338473469831/1375000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (120295771947/250000000000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨39, true, (347/500)⟩, ⟨38, true, (2644223357/25000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked33 : references state32 [0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 11, 12, 13, 14, 17, 19, 21, 22, 23, 24, 28, 29, 32, 37, 39, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100] = some kept33 := by decide +kernel

def steps33 : List Step := [⟨.polynomial 44, [11, 24, 52], ⟨13, true, (184257/500000)⟩⟩, ⟨.polynomial 45, [12, 23, 51], ⟨37, true, (312153/1000000)⟩⟩, ⟨.polynomial 46, [24, 16, 46], ⟨69, true, (313647/1000000)⟩⟩, ⟨.polynomial 47, [10, 60, 53], ⟨237, true, (12857/40000)⟩⟩, ⟨.polynomial 57, [62, 8, 25], ⟨125, true, (348113/1000000)⟩⟩, ⟨.polynomial 48, [56, 13, 17], ⟨139, true, (423749/1000000)⟩⟩, ⟨.polynomial 49, [51, 18, 50], ⟨169, true, (322681/1000000)⟩⟩, ⟨.polynomial 3, [10, 70, 74, 26, 44], ⟨36, true, (5619/50000)⟩⟩]
def state33 : List Endpoint := [⟨36, true, (5619/50000)⟩, ⟨169, true, (322681/1000000)⟩, ⟨139, true, (423749/1000000)⟩, ⟨125, true, (348113/1000000)⟩, ⟨237, true, (12857/40000)⟩, ⟨69, true, (313647/1000000)⟩, ⟨37, true, (312153/1000000)⟩, ⟨13, true, (184257/500000)⟩] ++ kept33
theorem checked33 : replayWithCorners facts clauses kept33 steps33 = some state33 := by
  decide +kernel

def steps34 : List Step := [⟨.polynomial 4, [6, 31, 74, 73, 50], ⟨79, true, (113869/1000000)⟩⟩, ⟨.polynomial 5, [70, 68, 69, 4, 41], ⟨126, true, (70229/500000)⟩⟩, ⟨.polynomial 51, [12, 58, 33, 59, 50], ⟨589, true, (55967/500000)⟩⟩, ⟨.polynomial 10, [28, 57, 6, 59, 40], ⟨259, true, (132573/1000000)⟩⟩, ⟨.polynomial 12, [73, 57, 2, 59, 37], ⟨127, true, (129737/1000000)⟩⟩, ⟨.polynomial 13, [5, 6, 10, 65, 23], ⟨16, true, (164141/1000000)⟩⟩, ⟨.polynomial 14, [81, 63, 16, 69, 53], ⟨358, true, (106309/1000000)⟩⟩, ⟨.polynomial 52, [79, 4, 16, 61, 42], ⟨59, true, (13887/125000)⟩⟩]
def state34 : List Endpoint := [⟨59, true, (13887/125000)⟩, ⟨358, true, (106309/1000000)⟩, ⟨16, true, (164141/1000000)⟩, ⟨127, true, (129737/1000000)⟩, ⟨259, true, (132573/1000000)⟩, ⟨589, true, (55967/500000)⟩, ⟨126, true, (70229/500000)⟩, ⟨79, true, (113869/1000000)⟩] ++ state33
theorem checked34 : replayWithCorners facts clauses state33 steps34 = some state34 := by
  decide +kernel

def steps35 : List Step := [⟨.polynomial 53, [7, 29, 17, 60, 51], ⟨789, true, (209173/1000000)⟩⟩, ⟨.polynomial 54, [71, 63, 11, 65, 45], ⟨359, true, (3999/31250)⟩⟩, ⟨.polynomial 19, [71, 81, 33, 85, 70, 20, 54], ⟨356, true, (207041/1000000)⟩⟩, ⟨.polynomial 20, [71, 20, 12, 86, 13, 82, 55], ⟨369, true, (6021/31250)⟩⟩, ⟨.polynomial 55, [64, 19, 11, 72, 17, 71, 50], ⟨67, true, (107291/1000000)⟩⟩, ⟨.polynomial 22, [38, 73, 80, 77, 81, 74, 54], ⟨456, true, (51369/250000)⟩⟩, ⟨.polynomial 23, [82, 73, 79, 78, 38, 74, 55], ⟨467, true, (131911/1000000)⟩⟩, ⟨.polynomial 25, [9, 28, 16, 88, 87, 43, 58], ⟨157, true, (62831/500000)⟩⟩]
def state35 : List Endpoint := [⟨157, true, (62831/500000)⟩, ⟨467, true, (131911/1000000)⟩, ⟨456, true, (51369/250000)⟩, ⟨67, true, (107291/1000000)⟩, ⟨369, true, (6021/31250)⟩, ⟨356, true, (207041/1000000)⟩, ⟨359, true, (3999/31250)⟩, ⟨789, true, (209173/1000000)⟩] ++ state34
theorem checked35 : replayWithCorners facts clauses state34 steps35 = some state35 := by
  decide +kernel

def steps36 : List Step := [⟨.polynomial 26, [27, 68, 6, 3, 8, 74, 65], ⟨567, true, (26927/250000)⟩⟩, ⟨.polynomial 27, [92, 69, 51, 4, 26, 75, 66], ⟨678, true, (105059/1000000)⟩⟩, ⟨.polynomial 29, [91, 39, 44, 32, 28, 70, 61], ⟨578, true, (27527/100000)⟩⟩, ⟨.polynomial 32, [19, 6, 77], ⟨37, true, (312671/1000000)⟩⟩, ⟨.polynomial 33, [93, 7, 3], ⟨56, true, (307999/1000000)⟩⟩, ⟨.polynomial 34, [8, 92, 3], ⟨78, true, (6107/20000)⟩⟩, ⟨.polynomial 36, [90, 89, 8], ⟨245, true, (97869/250000)⟩⟩, ⟨.polynomial 37, [91, 88, 8], ⟨247, true, (317911/1000000)⟩⟩]
def state36 : List Endpoint := [⟨247, true, (317911/1000000)⟩, ⟨245, true, (97869/250000)⟩, ⟨78, true, (6107/20000)⟩, ⟨56, true, (307999/1000000)⟩, ⟨37, true, (312671/1000000)⟩, ⟨578, true, (27527/100000)⟩, ⟨678, true, (105059/1000000)⟩, ⟨567, true, (26927/250000)⟩] ++ state35
theorem checked36 : replayWithCorners facts clauses state35 steps36 = some state36 := by
  decide +kernel

def steps37 : List Step := [⟨.polynomial 56, [90, 19, 8], ⟨125, true, (348399/1000000)⟩⟩, ⟨.polynomial 38, [9, 8, 78], ⟨156, true, (32637/100000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 0,8, true⟩, [76, 43, 99, 6, 101, 71], ⟨78, false, (500009/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 0,9, true⟩, [77, 44, 100, 7, 101, 19], ⟨79, true, (113947/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 2,3, true⟩, [78, 45, 101, 8, 79, 70], ⟨237, false, (531241/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 5,8, true⟩, [37, 87, 16, 29, 39, 22, 10], ⟨568, true, (255559/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 8,9, false⟩, [38, 88, 17, 30, 39, 64, 21], ⟨689, true, (121527/500000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 1,9, true⟩, [77, 14, 18, 104, 103, 85, 32], ⟨179, true, (13669/100000)⟩⟩]
def state37 : List Endpoint := [⟨179, true, (13669/100000)⟩, ⟨689, true, (121527/500000)⟩, ⟨568, true, (255559/1000000)⟩, ⟨237, false, (531241/1000000)⟩, ⟨79, true, (113947/1000000)⟩, ⟨78, false, (500009/1000000)⟩, ⟨156, true, (32637/100000)⟩, ⟨125, true, (348399/1000000)⟩] ++ state36
theorem checked37 : replayWithCorners facts clauses state36 steps37 = some state37 := by
  decide +kernel

def kept38 : List Endpoint := [⟨179, true, (13669/100000)⟩, ⟨689, true, (121527/500000)⟩, ⟨568, true, (255559/1000000)⟩, ⟨237, false, (531241/1000000)⟩, ⟨79, true, (113947/1000000)⟩, ⟨78, false, (500009/1000000)⟩, ⟨156, true, (32637/100000)⟩, ⟨125, true, (348399/1000000)⟩, ⟨247, true, (317911/1000000)⟩, ⟨245, true, (97869/250000)⟩, ⟨78, true, (6107/20000)⟩, ⟨56, true, (307999/1000000)⟩, ⟨678, true, (105059/1000000)⟩, ⟨567, true, (26927/250000)⟩, ⟨157, true, (62831/500000)⟩, ⟨467, true, (131911/1000000)⟩, ⟨456, true, (51369/250000)⟩, ⟨67, true, (107291/1000000)⟩, ⟨369, true, (6021/31250)⟩, ⟨356, true, (207041/1000000)⟩, ⟨359, true, (3999/31250)⟩, ⟨59, true, (13887/125000)⟩, ⟨16, true, (164141/1000000)⟩, ⟨127, true, (129737/1000000)⟩, ⟨259, true, (132573/1000000)⟩, ⟨237, true, (12857/40000)⟩, ⟨35, true, (707449/1000000)⟩, ⟨579, true, (9733/100000)⟩, ⟨146, false, (74771/125000)⟩, ⟨389, true, (14283/125000)⟩, ⟨189, false, (3760414041/5500000000)⟩, ⟨149, false, (26776781613/55000000000)⟩, ⟨145, false, (129704228053/250000000000)⟩, ⟨139, false, (69/100)⟩, ⟨124, false, (105891/125000)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (78617608149/125000000000)⟩, ⟨235, false, (742439/1000000)⟩, ⟨69, false, (89114610629/200000000000)⟩, ⟨18, false, (721883/1000000)⟩, ⟨58, false, (174951/200000)⟩, ⟨56, false, (12222637871/25000000000)⟩, ⟨48, false, (721883/1000000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (458829131287/550000000000)⟩, ⟨35, false, (217817/250000)⟩, ⟨23, false, (15753813141/50000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (64617824071/125000000000)⟩, ⟨349, true, (338473469831/1375000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (120295771947/250000000000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨39, true, (347/500)⟩, ⟨38, true, (2644223357/25000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked38 : references state37 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 14, 15, 16, 17, 18, 19, 20, 21, 22, 24, 26, 27, 28, 36, 43, 45, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108] = some kept38 := by decide +kernel

def steps38 : List Step := [⟨.barycentric ⟨(0,8,5), 6, 0,3, false⟩, [40, 2, 66, 11, 26, 70], ⟨36, true, (112453/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 3,9, true⟩, [41, 3, 67, 12, 45, 21, 30], ⟨369, false, (198987/500000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 3,5, false⟩, [40, 49, 6, 19, 28, 21, 22], ⟨357, true, (134569/500000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 3,9, false⟩, [41, 50, 7, 20, 72, 21], ⟨379, true, (194123/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 2,3, false⟩, [9, 16, 70, 21, 75, 29, 69], ⟨236, true, (67743/500000)⟩⟩, ⟨.barycentric ⟨(2,3,7), 6, 5,9, false⟩, [8, 58, 65, 0, 29, 25, 32], ⟨569, true, (108863/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 2,1, true⟩, [41, 22, 68, 69, 70, 13], ⟨126, true, (140497/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 5,9, false⟩, [41, 57, 30, 15, 31, 58, 56], ⟨579, true, (1521/15625)⟩⟩]
def state38 : List Endpoint := [⟨579, true, (1521/15625)⟩, ⟨126, true, (140497/1000000)⟩, ⟨569, true, (108863/1000000)⟩, ⟨236, true, (67743/500000)⟩, ⟨379, true, (194123/1000000)⟩, ⟨357, true, (134569/500000)⟩, ⟨369, false, (198987/500000)⟩, ⟨36, true, (112453/1000000)⟩] ++ kept38
theorem checked38 : replayWithCorners facts clauses kept38 steps38 = some state38 := by
  decide +kernel

def steps39 : List Step := [⟨.barycentric ⟨(4,1,6), 7, 2,1, true⟩, [36, 56, 23, 58, 72, 1], ⟨127, true, (129743/1000000)⟩⟩, ⟨.polynomial 40, [62, 22], ⟨35, true, (353779/500000)⟩⟩, ⟨.polynomial 41, [23, 22], ⟨58, true, (719617/1000000)⟩⟩, ⟨.polynomial 42, [23, 58], ⟨89, true, (704909/1000000)⟩⟩, ⟨.polynomial 43, [57, 80, 9], ⟨37, false, (50913/100000)⟩⟩, ⟨.polynomial 44, [12, 35, 68], ⟨13, true, (184797/500000)⟩⟩, ⟨.polynomial 45, [13, 31, 67], ⟨37, true, (39093/125000)⟩⟩, ⟨.polynomial 46, [32, 19, 62], ⟨69, true, (157119/500000)⟩⟩]
def state39 : List Endpoint := [⟨69, true, (157119/500000)⟩, ⟨37, true, (39093/125000)⟩, ⟨13, true, (184797/500000)⟩, ⟨37, false, (50913/100000)⟩, ⟨89, true, (704909/1000000)⟩, ⟨58, true, (719617/1000000)⟩, ⟨35, true, (353779/500000)⟩, ⟨127, true, (129743/1000000)⟩] ++ state38
theorem checked39 : replayWithCorners facts clauses state38 steps39 = some state39 := by
  decide +kernel

def steps40 : List Step := [⟨.polynomial 47, [11, 76, 69], ⟨237, true, (160743/500000)⟩⟩, ⟨.polynomial 57, [78, 8, 31], ⟨125, true, (69681/200000)⟩⟩, ⟨.polynomial 48, [72, 14, 18], ⟨139, true, (423813/1000000)⟩⟩, ⟨.polynomial 49, [67, 19, 66], ⟨169, true, (32269/100000)⟩⟩, ⟨.polynomial 3, [10, 86, 90, 31, 60], ⟨36, true, (22493/200000)⟩⟩, ⟨.polynomial 4, [6, 42, 90, 89, 66], ⟨79, true, (28489/250000)⟩⟩, ⟨.polynomial 51, [11, 73, 43, 74, 65], ⟨589, true, (22393/200000)⟩⟩, ⟨.polynomial 10, [32, 72, 5, 74, 55], ⟨259, true, (66313/500000)⟩⟩]
def state40 : List Endpoint := [⟨259, true, (66313/500000)⟩, ⟨589, true, (22393/200000)⟩, ⟨79, true, (28489/250000)⟩, ⟨36, true, (22493/200000)⟩, ⟨169, true, (32269/100000)⟩, ⟨139, true, (423813/1000000)⟩, ⟨125, true, (69681/200000)⟩, ⟨237, true, (160743/500000)⟩] ++ state39
theorem checked40 : replayWithCorners facts clauses state39 steps40 = some state40 := by
  decide +kernel

def steps41 : List Step := [⟨.polynomial 13, [3, 4, 8, 79, 22], ⟨16, true, (82311/500000)⟩⟩, ⟨.polynomial 14, [95, 77, 14, 83, 67], ⟨358, true, (53167/500000)⟩⟩, ⟨.polynomial 52, [93, 3, 14, 75, 56], ⟨59, true, (111113/1000000)⟩⟩, ⟨.polynomial 53, [5, 28, 15, 74, 65], ⟨789, true, (20929/100000)⟩⟩, ⟨.polynomial 54, [85, 77, 9, 79, 59], ⟨359, true, (127981/1000000)⟩⟩, ⟨.polynomial 19, [85, 95, 35, 99, 84, 18, 68], ⟨356, true, (51781/250000)⟩⟩, ⟨.polynomial 20, [85, 18, 10, 100, 11, 96, 69], ⟨369, true, (48173/250000)⟩⟩, ⟨.polynomial 55, [78, 17, 9, 86, 15, 85, 64], ⟨67, true, (107527/1000000)⟩⟩]
def state41 : List Endpoint := [⟨67, true, (107527/1000000)⟩, ⟨369, true, (48173/250000)⟩, ⟨356, true, (51781/250000)⟩, ⟨359, true, (127981/1000000)⟩, ⟨789, true, (20929/100000)⟩, ⟨59, true, (111113/1000000)⟩, ⟨358, true, (53167/500000)⟩, ⟨16, true, (82311/500000)⟩] ++ state40
theorem checked41 : replayWithCorners facts clauses state40 steps41 = some state41 := by
  decide +kernel

def kept42 : List Endpoint := [⟨67, true, (107527/1000000)⟩, ⟨369, true, (48173/250000)⟩, ⟨356, true, (51781/250000)⟩, ⟨359, true, (127981/1000000)⟩, ⟨789, true, (20929/100000)⟩, ⟨59, true, (111113/1000000)⟩, ⟨358, true, (53167/500000)⟩, ⟨16, true, (82311/500000)⟩, ⟨259, true, (66313/500000)⟩, ⟨36, true, (22493/200000)⟩, ⟨169, true, (32269/100000)⟩, ⟨237, true, (160743/500000)⟩, ⟨37, false, (50913/100000)⟩, ⟨89, true, (704909/1000000)⟩, ⟨58, true, (719617/1000000)⟩, ⟨35, true, (353779/500000)⟩, ⟨127, true, (129743/1000000)⟩, ⟨579, true, (1521/15625)⟩, ⟨569, true, (108863/1000000)⟩, ⟨357, true, (134569/500000)⟩, ⟨689, true, (121527/500000)⟩, ⟨247, true, (317911/1000000)⟩, ⟨245, true, (97869/250000)⟩, ⟨78, true, (6107/20000)⟩, ⟨567, true, (26927/250000)⟩, ⟨467, true, (131911/1000000)⟩, ⟨146, false, (74771/125000)⟩, ⟨389, true, (14283/125000)⟩, ⟨189, false, (3760414041/5500000000)⟩, ⟨149, false, (26776781613/55000000000)⟩, ⟨145, false, (129704228053/250000000000)⟩, ⟨139, false, (69/100)⟩, ⟨124, false, (105891/125000)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (78617608149/125000000000)⟩, ⟨235, false, (742439/1000000)⟩, ⟨69, false, (89114610629/200000000000)⟩, ⟨18, false, (721883/1000000)⟩, ⟨58, false, (174951/200000)⟩, ⟨56, false, (12222637871/25000000000)⟩, ⟨48, false, (721883/1000000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (458829131287/550000000000)⟩, ⟨35, false, (217817/250000)⟩, ⟨23, false, (15753813141/50000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (64617824071/125000000000)⟩, ⟨349, true, (338473469831/1375000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (120295771947/250000000000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨39, true, (347/500)⟩, ⟨38, true, (2644223357/25000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked42 : references state41 [0, 1, 2, 3, 4, 5, 6, 7, 8, 11, 12, 15, 19, 20, 21, 22, 23, 24, 26, 29, 33, 40, 41, 42, 45, 47, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103] = some kept42 := by decide +kernel

def steps42 : List Step := [⟨.polynomial 22, [22, 53, 60, 57, 61, 54, 34], ⟨456, true, (205477/1000000)⟩⟩, ⟨.polynomial 25, [8, 18, 11, 67, 66, 25, 37], ⟨157, true, (125797/1000000)⟩⟩, ⟨.polynomial 26, [17, 47, 5, 2, 7, 53, 44], ⟨567, true, (1347/12500)⟩⟩, ⟨.polynomial 27, [71, 48, 30, 3, 16, 54, 45], ⟨678, true, (105101/1000000)⟩⟩, ⟨.polynomial 29, [70, 24, 27, 22, 18, 49, 40], ⟨578, true, (68883/250000)⟩⟩, ⟨.polynomial 32, [14, 5, 56], ⟨37, true, (9781/31250)⟩⟩, ⟨.polynomial 33, [72, 6, 3], ⟨56, true, (308287/1000000)⟩⟩, ⟨.polynomial 34, [7, 71, 3], ⟨78, true, (76407/250000)⟩⟩]
def state42 : List Endpoint := [⟨78, true, (76407/250000)⟩, ⟨56, true, (308287/1000000)⟩, ⟨37, true, (9781/31250)⟩, ⟨578, true, (68883/250000)⟩, ⟨678, true, (105101/1000000)⟩, ⟨567, true, (1347/12500)⟩, ⟨157, true, (125797/1000000)⟩, ⟨456, true, (205477/1000000)⟩] ++ kept42
theorem checked42 : replayWithCorners facts clauses kept42 steps42 = some state42 := by
  decide +kernel

def steps43 : List Step := [⟨.polynomial 36, [69, 68, 7], ⟨245, true, (391477/1000000)⟩⟩, ⟨.polynomial 56, [68, 25, 7], ⟨125, true, (17427/50000)⟩⟩, ⟨.polynomial 38, [8, 7, 56], ⟨156, true, (326557/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 0,8, true⟩, [54, 30, 77, 5, 79, 49], ⟨78, false, (249939/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 0,9, true⟩, [55, 31, 78, 6, 79, 17], ⟨79, true, (56997/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 2,3, true⟩, [56, 32, 79, 7, 57, 48], ⟨237, false, (531177/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 5,8, true⟩, [26, 65, 14, 23, 28, 20, 9], ⟨568, true, (127867/500000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 8,9, false⟩, [27, 66, 15, 24, 28, 42, 19], ⟨689, true, (30393/125000)⟩⟩]
def state43 : List Endpoint := [⟨689, true, (30393/125000)⟩, ⟨568, true, (127867/500000)⟩, ⟨237, false, (531177/1000000)⟩, ⟨79, true, (56997/500000)⟩, ⟨78, false, (249939/500000)⟩, ⟨156, true, (326557/1000000)⟩, ⟨125, true, (17427/50000)⟩, ⟨245, true, (391477/1000000)⟩] ++ state42
theorem checked43 : replayWithCorners facts clauses state42 steps43 = some state43 := by
  decide +kernel

def steps44 : List Step := [⟨.barycentric ⟨(0,6,5), 7, 1,9, true⟩, [55, 13, 16, 82, 81, 63, 26], ⟨179, true, (136691/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 0,3, false⟩, [55, 2, 81, 10, 32, 85], ⟨36, true, (9/80)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 3,9, true⟩, [56, 3, 82, 11, 60, 21, 45], ⟨369, false, (397661/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 3,5, false⟩, [55, 64, 6, 19, 34, 21, 22], ⟨357, true, (269197/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 3,9, false⟩, [56, 65, 7, 20, 87, 21], ⟨379, true, (194149/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 2,3, false⟩, [9, 17, 85, 21, 90, 32, 84], ⟨236, true, (33877/250000)⟩⟩, ⟨.barycentric ⟨(2,3,7), 6, 5,9, false⟩, [8, 73, 80, 0, 30, 25, 39], ⟨569, true, (21777/200000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 2,1, true⟩, [56, 22, 83, 84, 85, 13], ⟨126, true, (35129/250000)⟩⟩]
def state44 : List Endpoint := [⟨126, true, (35129/250000)⟩, ⟨569, true, (21777/200000)⟩, ⟨236, true, (33877/250000)⟩, ⟨379, true, (194149/1000000)⟩, ⟨357, true, (269197/1000000)⟩, ⟨369, false, (397661/1000000)⟩, ⟨36, true, (9/80)⟩, ⟨179, true, (136691/1000000)⟩] ++ state43
theorem checked44 : replayWithCorners facts clauses state43 steps44 = some state44 := by
  decide +kernel

def steps45 : List Step := [⟨.barycentric ⟨(2,4,1), 7, 5,9, false⟩, [56, 72, 40, 45, 32, 73, 71], ⟨579, true, (1947/20000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 2,1, true⟩, [51, 71, 50, 73, 87, 1], ⟨127, true, (64873/500000)⟩⟩, ⟨.polynomial 40, [77, 23], ⟨35, true, (70761/100000)⟩⟩, ⟨.polynomial 41, [24, 23], ⟨58, true, (719711/1000000)⟩⟩, ⟨.polynomial 42, [24, 73], ⟨89, true, (704951/1000000)⟩⟩, ⟨.polynomial 43, [72, 95, 9], ⟨37, false, (509071/1000000)⟩⟩, ⟨.polynomial 44, [12, 37, 83], ⟨13, true, (185061/500000)⟩⟩, ⟨.polynomial 45, [13, 31, 82], ⟨37, true, (313027/1000000)⟩⟩]
def state45 : List Endpoint := [⟨37, true, (313027/1000000)⟩, ⟨13, true, (185061/500000)⟩, ⟨37, false, (509071/1000000)⟩, ⟨89, true, (704951/1000000)⟩, ⟨58, true, (719711/1000000)⟩, ⟨35, true, (70761/100000)⟩, ⟨127, true, (64873/500000)⟩, ⟨579, true, (1947/20000)⟩] ++ state44
theorem checked45 : replayWithCorners facts clauses state44 steps45 = some state45 := by
  decide +kernel

def kept46 : List Endpoint := [⟨37, true, (313027/1000000)⟩, ⟨13, true, (185061/500000)⟩, ⟨37, false, (509071/1000000)⟩, ⟨89, true, (704951/1000000)⟩, ⟨58, true, (719711/1000000)⟩, ⟨35, true, (70761/100000)⟩, ⟨127, true, (64873/500000)⟩, ⟨579, true, (1947/20000)⟩, ⟨569, true, (21777/200000)⟩, ⟨236, true, (33877/250000)⟩, ⟨379, true, (194149/1000000)⟩, ⟨357, true, (269197/1000000)⟩, ⟨369, false, (397661/1000000)⟩, ⟨179, true, (136691/1000000)⟩, ⟨689, true, (30393/125000)⟩, ⟨79, true, (56997/500000)⟩, ⟨156, true, (326557/1000000)⟩, ⟨245, true, (391477/1000000)⟩, ⟨78, true, (76407/250000)⟩, ⟨56, true, (308287/1000000)⟩, ⟨567, true, (1347/12500)⟩, ⟨157, true, (125797/1000000)⟩, ⟨456, true, (205477/1000000)⟩, ⟨67, true, (107527/1000000)⟩, ⟨59, true, (111113/1000000)⟩, ⟨247, true, (317911/1000000)⟩, ⟨467, true, (131911/1000000)⟩, ⟨146, false, (74771/125000)⟩, ⟨389, true, (14283/125000)⟩, ⟨189, false, (3760414041/5500000000)⟩, ⟨149, false, (26776781613/55000000000)⟩, ⟨145, false, (129704228053/250000000000)⟩, ⟨139, false, (69/100)⟩, ⟨124, false, (105891/125000)⟩, ⟨245, false, (69/100)⟩, ⟨235, false, (742439/1000000)⟩, ⟨69, false, (89114610629/200000000000)⟩, ⟨18, false, (721883/1000000)⟩, ⟨58, false, (174951/200000)⟩, ⟨56, false, (12222637871/25000000000)⟩, ⟨48, false, (721883/1000000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (458829131287/550000000000)⟩, ⟨35, false, (217817/250000)⟩, ⟨23, false, (15753813141/50000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (64617824071/125000000000)⟩, ⟨349, true, (338473469831/1375000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨39, true, (347/500)⟩, ⟨38, true, (2644223357/25000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked46 : references state45 [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 12, 13, 15, 16, 19, 21, 23, 24, 25, 29, 30, 31, 32, 37, 53, 57, 58, 59, 60, 61, 62, 63, 64, 65, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101] = some kept46 := by decide +kernel

def steps46 : List Step := [⟨.polynomial 46, [23, 15, 45], ⟨69, true, (314521/1000000)⟩⟩, ⟨.polynomial 47, [10, 58, 52], ⟨237, true, (80377/250000)⟩⟩, ⟨.polynomial 57, [60, 8, 23], ⟨125, true, (348543/1000000)⟩⟩, ⟨.polynomial 48, [55, 13, 16], ⟨139, true, (2649/6250)⟩⟩, ⟨.polynomial 49, [50, 17, 49], ⟨169, true, (322691/1000000)⟩⟩, ⟨.polynomial 3, [10, 68, 72, 24, 43], ⟨36, true, (22501/200000)⟩⟩, ⟨.polynomial 4, [6, 30, 72, 71, 49], ⟨79, true, (56999/500000)⟩⟩, ⟨.polynomial 51, [11, 56, 31, 57, 48], ⟨589, true, (5599/50000)⟩⟩]
def state46 : List Endpoint := [⟨589, true, (5599/50000)⟩, ⟨79, true, (56999/500000)⟩, ⟨36, true, (22501/200000)⟩, ⟨169, true, (322691/1000000)⟩, ⟨139, true, (2649/6250)⟩, ⟨125, true, (348543/1000000)⟩, ⟨237, true, (80377/250000)⟩, ⟨69, true, (314521/1000000)⟩] ++ kept46
theorem checked46 : replayWithCorners facts clauses kept46 steps46 = some state46 := by
  decide +kernel

def steps47 : List Step := [⟨.polynomial 10, [25, 55, 5, 57, 39], ⟨259, true, (132651/1000000)⟩⟩, ⟨.polynomial 13, [3, 4, 8, 62, 21], ⟨16, true, (3297/20000)⟩⟩, ⟨.polynomial 14, [77, 60, 14, 66, 50], ⟨358, true, (53173/500000)⟩⟩, ⟨.polynomial 52, [75, 3, 14, 58, 40], ⟨59, true, (1389/12500)⟩⟩, ⟨.polynomial 53, [5, 26, 15, 57, 48], ⟨789, true, (3271/15625)⟩⟩, ⟨.polynomial 54, [68, 60, 9, 62, 43], ⟨359, true, (63993/500000)⟩⟩, ⟨.polynomial 19, [68, 77, 30, 81, 67, 18, 51], ⟨356, true, (51791/250000)⟩⟩, ⟨.polynomial 20, [68, 18, 10, 82, 11, 78, 52], ⟨369, true, (192701/1000000)⟩⟩]
def state47 : List Endpoint := [⟨369, true, (192701/1000000)⟩, ⟨356, true, (51791/250000)⟩, ⟨359, true, (63993/500000)⟩, ⟨789, true, (3271/15625)⟩, ⟨59, true, (1389/12500)⟩, ⟨358, true, (53173/500000)⟩, ⟨16, true, (3297/20000)⟩, ⟨259, true, (132651/1000000)⟩] ++ state46
theorem checked47 : replayWithCorners facts clauses state46 steps47 = some state47 := by
  decide +kernel

def steps48 : List Step := [⟨.polynomial 55, [61, 17, 9, 69, 15, 68, 48], ⟨67, true, (53821/500000)⟩⟩, ⟨.polynomial 25, [7, 24, 12, 82, 81, 37, 53], ⟨157, true, (6293/50000)⟩⟩, ⟨.polynomial 26, [23, 63, 4, 1, 6, 69, 60], ⟨567, true, (21557/200000)⟩⟩, ⟨.polynomial 27, [86, 64, 47, 2, 22, 70, 61], ⟨678, true, (52561/500000)⟩⟩, ⟨.polynomial 29, [85, 34, 38, 28, 24, 65, 56], ⟨578, true, (275653/1000000)⟩⟩, ⟨.polynomial 32, [15, 4, 72], ⟨37, true, (313147/1000000)⟩⟩, ⟨.polynomial 33, [87, 5, 3], ⟨56, true, (308427/1000000)⟩⟩, ⟨.polynomial 34, [6, 86, 3], ⟨78, true, (76441/250000)⟩⟩]
def state48 : List Endpoint := [⟨78, true, (76441/250000)⟩, ⟨56, true, (308427/1000000)⟩, ⟨37, true, (313147/1000000)⟩, ⟨578, true, (275653/1000000)⟩, ⟨678, true, (52561/500000)⟩, ⟨567, true, (21557/200000)⟩, ⟨157, true, (6293/50000)⟩, ⟨67, true, (53821/500000)⟩] ++ state47
theorem checked48 : replayWithCorners facts clauses state47 steps48 = some state48 := by
  decide +kernel

def steps49 : List Step := [⟨.polynomial 56, [82, 30, 6], ⟨125, true, (174303/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 0,8, true⟩, [68, 36, 90, 3, 92, 63], ⟨78, false, (499819/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 0,9, true⟩, [69, 37, 91, 4, 92, 14], ⟨79, true, (3563/31250)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 2,3, true⟩, [70, 38, 92, 5, 71, 62], ⟨237, false, (132787/250000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 5,8, true⟩, [30, 79, 11, 22, 32, 17, 7], ⟨568, true, (51163/200000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 8,9, false⟩, [31, 80, 12, 23, 32, 57, 16], ⟨689, true, (121593/500000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 1,9, true⟩, [69, 11, 13, 95, 94, 77, 25], ⟨179, true, (34173/250000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 0,3, false⟩, [69, 2, 94, 8, 36, 98], ⟨36, true, (56261/500000)⟩⟩]
def state49 : List Endpoint := [⟨36, true, (56261/500000)⟩, ⟨179, true, (34173/250000)⟩, ⟨689, true, (121593/500000)⟩, ⟨568, true, (51163/200000)⟩, ⟨237, false, (132787/250000)⟩, ⟨79, true, (3563/31250)⟩, ⟨78, false, (499819/1000000)⟩, ⟨125, true, (174303/500000)⟩] ++ state48
theorem checked49 : replayWithCorners facts clauses state48 steps49 = some state49 := by
  decide +kernel

def kept50 : List Endpoint := [⟨36, true, (56261/500000)⟩, ⟨179, true, (34173/250000)⟩, ⟨689, true, (121593/500000)⟩, ⟨568, true, (51163/200000)⟩, ⟨237, false, (132787/250000)⟩, ⟨79, true, (3563/31250)⟩, ⟨78, false, (499819/1000000)⟩, ⟨125, true, (174303/500000)⟩, ⟨78, true, (76441/250000)⟩, ⟨56, true, (308427/1000000)⟩, ⟨678, true, (52561/500000)⟩, ⟨567, true, (21557/200000)⟩, ⟨157, true, (6293/50000)⟩, ⟨67, true, (53821/500000)⟩, ⟨369, true, (192701/1000000)⟩, ⟨356, true, (51791/250000)⟩, ⟨359, true, (63993/500000)⟩, ⟨59, true, (1389/12500)⟩, ⟨16, true, (3297/20000)⟩, ⟨259, true, (132651/1000000)⟩, ⟨237, true, (80377/250000)⟩, ⟨35, true, (70761/100000)⟩, ⟨579, true, (1947/20000)⟩, ⟨245, true, (391477/1000000)⟩, ⟨456, true, (205477/1000000)⟩, ⟨247, true, (317911/1000000)⟩, ⟨467, true, (131911/1000000)⟩, ⟨146, false, (74771/125000)⟩, ⟨389, true, (14283/125000)⟩, ⟨189, false, (3760414041/5500000000)⟩, ⟨149, false, (26776781613/55000000000)⟩, ⟨145, false, (129704228053/250000000000)⟩, ⟨139, false, (69/100)⟩, ⟨124, false, (105891/125000)⟩, ⟨245, false, (69/100)⟩, ⟨69, false, (89114610629/200000000000)⟩, ⟨58, false, (174951/200000)⟩, ⟨48, false, (721883/1000000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (458829131287/550000000000)⟩, ⟨35, false, (217817/250000)⟩, ⟨679, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨349, true, (338473469831/1375000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨39, true, (347/500)⟩, ⟨38, true, (2644223357/25000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked50 : references state49 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 12, 13, 14, 15, 16, 17, 18, 20, 22, 23, 30, 37, 39, 49, 54, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 68, 70, 72, 73, 74, 75, 77, 78, 79, 80, 81, 82, 83, 84, 85, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100] = some kept50 := by decide +kernel

def steps50 : List Step := [⟨.barycentric ⟨(0,8,5), 6, 3,9, true⟩, [36, 3, 58, 9, 39, 16, 28], ⟨369, false, (99377/250000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 3,5, false⟩, [36, 42, 6, 14, 22, 16, 17], ⟨357, true, (10769/40000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 3,9, false⟩, [37, 43, 7, 15, 63, 16], ⟨379, true, (194161/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 2,3, false⟩, [9, 13, 61, 16, 66, 23, 60], ⟨236, true, (135517/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,7), 6, 5,9, false⟩, [8, 51, 56, 0, 23, 20, 26], ⟨569, true, (21779/200000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 2,1, true⟩, [39, 29, 59, 60, 61, 12], ⟨126, true, (5621/40000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 2,1, true⟩, [33, 48, 32, 50, 62, 0], ⟨127, true, (129747/1000000)⟩⟩, ⟨.polynomial 40, [54, 18], ⟨35, true, (141527/200000)⟩⟩]
def state50 : List Endpoint := [⟨35, true, (141527/200000)⟩, ⟨127, true, (129747/1000000)⟩, ⟨126, true, (5621/40000)⟩, ⟨569, true, (21779/200000)⟩, ⟨236, true, (135517/1000000)⟩, ⟨379, true, (194161/1000000)⟩, ⟨357, true, (10769/40000)⟩, ⟨369, false, (99377/250000)⟩] ++ kept50
theorem checked50 : replayWithCorners facts clauses kept50 steps50 = some state50 := by
  decide +kernel

def steps51 : List Step := [⟨.polynomial 41, [19, 18], ⟨58, true, (719757/1000000)⟩⟩, ⟨.polynomial 42, [19, 50], ⟨89, true, (176243/250000)⟩⟩, ⟨.polynomial 43, [50, 70, 8], ⟨37, false, (509043/1000000)⟩⟩, ⟨.polynomial 44, [11, 29, 60], ⟨13, true, (92593/250000)⟩⟩, ⟨.polynomial 45, [12, 25, 59], ⟨37, true, (78291/250000)⟩⟩, ⟨.polynomial 46, [26, 18, 54], ⟨69, true, (157329/500000)⟩⟩, ⟨.polynomial 57, [67, 7, 26], ⟨125, true, (348607/1000000)⟩⟩, ⟨.polynomial 48, [63, 12, 16], ⟨139, true, (423853/1000000)⟩⟩]
def state51 : List Endpoint := [⟨139, true, (423853/1000000)⟩, ⟨125, true, (348607/1000000)⟩, ⟨69, true, (157329/500000)⟩, ⟨37, true, (78291/250000)⟩, ⟨13, true, (92593/250000)⟩, ⟨37, false, (509043/1000000)⟩, ⟨89, true, (176243/250000)⟩, ⟨58, true, (719757/1000000)⟩] ++ state50
theorem checked51 : replayWithCorners facts clauses state50 steps51 = some state51 := by
  decide +kernel

def steps52 : List Step := [⟨.polynomial 49, [58, 17, 57], ⟨169, true, (80673/250000)⟩⟩, ⟨.polynomial 3, [9, 75, 79, 26, 53], ⟨36, true, (4501/40000)⟩⟩, ⟨.polynomial 4, [5, 35, 79, 78, 58], ⟨79, true, (57009/500000)⟩⟩, ⟨.polynomial 51, [10, 64, 36, 65, 57], ⟨589, true, (111987/1000000)⟩⟩, ⟨.polynomial 10, [43, 63, 5, 65, 51], ⟨259, true, (132663/1000000)⟩⟩, ⟨.polynomial 13, [3, 4, 7, 70, 20], ⟨16, true, (82481/500000)⟩⟩, ⟨.polynomial 14, [84, 68, 13, 73, 59], ⟨358, true, (6647/62500)⟩⟩, ⟨.polynomial 52, [82, 3, 13, 66, 52], ⟨59, true, (27781/250000)⟩⟩]
def state52 : List Endpoint := [⟨59, true, (27781/250000)⟩, ⟨358, true, (6647/62500)⟩, ⟨16, true, (82481/500000)⟩, ⟨259, true, (132663/1000000)⟩, ⟨589, true, (111987/1000000)⟩, ⟨79, true, (57009/500000)⟩, ⟨36, true, (4501/40000)⟩, ⟨169, true, (80673/250000)⟩] ++ state51
theorem checked52 : replayWithCorners facts clauses state51 steps52 = some state52 := by
  decide +kernel

def kept53 : List Endpoint := [⟨59, true, (27781/250000)⟩, ⟨358, true, (6647/62500)⟩, ⟨16, true, (82481/500000)⟩, ⟨259, true, (132663/1000000)⟩, ⟨79, true, (57009/500000)⟩, ⟨36, true, (4501/40000)⟩, ⟨139, true, (423853/1000000)⟩, ⟨69, true, (157329/500000)⟩, ⟨13, true, (92593/250000)⟩, ⟨37, false, (509043/1000000)⟩, ⟨58, true, (719757/1000000)⟩, ⟨35, true, (141527/200000)⟩, ⟨127, true, (129747/1000000)⟩, ⟨569, true, (21779/200000)⟩, ⟨357, true, (10769/40000)⟩, ⟨689, true, (121593/500000)⟩, ⟨78, true, (76441/250000)⟩, ⟨247, true, (317911/1000000)⟩, ⟨149, false, (26776781613/55000000000)⟩, ⟨139, false, (69/100)⟩, ⟨124, false, (105891/125000)⟩, ⟨69, false, (89114610629/200000000000)⟩, ⟨58, false, (174951/200000)⟩, ⟨39, false, (458829131287/550000000000)⟩, ⟨35, false, (217817/250000)⟩, ⟨679, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨349, true, (338473469831/1375000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨39, true, (347/500)⟩, ⟨38, true, (2644223357/25000000000)⟩]
theorem retainChecked53 : references state52 [0, 1, 2, 3, 5, 6, 8, 10, 12, 13, 15, 16, 17, 19, 22, 26, 32, 49, 54, 56, 57, 59, 60, 63, 64, 65, 67, 68, 69, 71, 72, 73, 74, 75, 76, 77, 79, 81, 82, 84, 85, 86] = some kept53 := by decide +kernel

def steps53 : List Step := [⟨.polynomial 54, [32, 26, 6, 28, 18], ⟨359, true, (31997/250000)⟩⟩, ⟨.polynomial 55, [26, 9, 5, 32, 8, 31, 20], ⟨67, true, (107697/1000000)⟩⟩, ⟨.polynomial 26, [13, 27, 1, 0, 2, 31, 25], ⟨567, true, (107797/1000000)⟩⟩, ⟨.polynomial 29, [42, 18, 19, 16, 13, 28, 24], ⟨578, true, (4308/15625)⟩⟩, ⟨.polynomial 32, [9, 2, 33], ⟨37, true, (156611/500000)⟩⟩, ⟨.polynomial 33, [44, 3, 2], ⟨56, true, (154247/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 0,9, true⟩, [30, 20, 45, 1, 46, 6], ⟨79, true, (114027/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 5,8, true⟩, [16, 36, 5, 12, 17, 8, 3], ⟨568, true, (51171/200000)⟩⟩]
def state53 : List Endpoint := [⟨568, true, (51171/200000)⟩, ⟨79, true, (114027/1000000)⟩, ⟨56, true, (154247/500000)⟩, ⟨37, true, (156611/500000)⟩, ⟨578, true, (4308/15625)⟩, ⟨567, true, (107797/1000000)⟩, ⟨67, true, (107697/1000000)⟩, ⟨359, true, (31997/250000)⟩] ++ kept53
theorem checked53 : replayWithCorners facts clauses kept53 steps53 = some state53 := by
  decide +kernel

def steps54 : List Step := [⟨.barycentric ⟨(0,8,5), 6, 0,3, false⟩, [30, 0, 46, 2, 19, 49], ⟨36, true, (112533/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 5,9, false⟩, [29, 36, 21, 26, 12, 37, 35], ⟨579, true, (48677/500000)⟩⟩, ⟨.polynomial 44, [1, 12, 41], ⟨13, true, (74099/200000)⟩⟩, ⟨.polynomial 45, [2, 9, 40], ⟨37, true, (31323/100000)⟩⟩, ⟨.polynomial 46, [10, 5, 37], ⟨69, true, (78681/250000)⟩⟩, ⟨.polynomial 4, [1, 13, 53, 52, 37], ⟨79, true, (28507/250000)⟩⟩, ⟨.polynomial 55, [39, 3, 0, 45, 1, 44, 33], ⟨67, true, (26931/250000)⟩⟩]
def state54 : List Endpoint := [⟨67, true, (26931/250000)⟩, ⟨79, true, (28507/250000)⟩, ⟨69, true, (78681/250000)⟩, ⟨37, true, (31323/100000)⟩, ⟨13, true, (74099/200000)⟩, ⟨579, true, (48677/500000)⟩, ⟨36, true, (112533/1000000)⟩] ++ state53
theorem checked54 : replayWithCorners facts clauses state53 steps54 = some state54 := by
  decide +kernel

def factor0 : Polynomial := [(1,[4]), (-1,[12]), (-1,[4, 5]), (1,[5, 12]), ((-93/1000),[])]
def factor1 : Polynomial := [(1,[3]), (-1,[0]), ((-21/250),[])]
def factor2 : Polynomial := [(1,[2]), (-1,[6]), ((-23343/110000),[])]
def factor3 : Polynomial := [(1,[5]), (-1,[7]), ((-23343/110000),[])]
def factor4 : Polynomial := [(1,[9]), (-1,[7]), ((-62/251),[])]
def factor5 : Polynomial := [(1,[4]),(-1,[3])]
namespace CoordinateRelation6
def rel : Relation := Relation.quad (0,2,6,9) [7] false
end CoordinateRelation6
def factor6 : Polynomial := [(1,[1, 7]), (-1,[0, 1]), (1,[6, 13]), (-1,[7, 12]), (1,[0, 12]), ((-449/1000),[])]
namespace CoordinateRelation7
def rel : Relation := Relation.quad (0,2,6,9) [7] true
end CoordinateRelation7
def factor7 : Polynomial := [(-1,[0, 1]), (1,[0, 12]), (1,[6, 13]), (-1,[7, 12]), (1,[1, 7]), ((-449/1000),[])]
def factor8 : Polynomial := [(-1,[4, 9]), (1,[0, 4]), (1,[8]), (-1,[0, 8]), ((-93/1000),[])]
def factor9 : Polynomial := [(1,[6, 9]), (-1,[0, 6]), (-1,[7, 8]), (1,[0, 8]), ((-26931/250000),[])]
def factor10 : Polynomial := [(-1,[6, 11]), (1,[0, 6]), (1,[7, 10]), (-1,[0, 10]), ((-93/1000),[])]
def factor11 : Polynomial := [(1,[2, 11]), (-1,[1, 11]), ((-93/1000),[])]
def factor12 : Polynomial := [(1,[7]), (-1,[1, 7]), (-1,[3, 6]), (1,[1, 3]), ((-93/1000),[])]
def factor13 : Polynomial := [(1,[6, 9]), (-1,[1, 9]), (-1,[7, 8]), (1,[1, 7]), ((-93/1000),[])]
def factor14 : Polynomial := [(-1,[11]), (1,[2, 11]), (1,[3, 10]), (-1,[2, 3]), ((-93/1000),[])]
def factor15 : Polynomial := [(-1,[2, 7]), (-1,[5, 6]), (1,[2, 5]), ((-93/1000),[])]
def factor16 : Polynomial := [(1,[4, 13]), (1,[5, 12]), (-1,[4, 5]), (-1,[12]), ((-93/1000),[])]
def factor17 : Polynomial := [(-1,[8, 13]), (1,[8]), (1,[4, 13]), (1,[9, 12]), (-1,[4, 9]), (-1,[12]), ((-48677/500000),[])]
def factor18 : Polynomial := [(-1,[8, 13]), (1,[7, 8]), (1,[6, 13]), (1,[9, 12]), (-1,[6, 9]), (-1,[7, 12]), ((-93/1000),[])]
def factor19 : Polynomial := [(1,[4, 9]), (-1,[1, 9]), (-1,[8]), (1,[1]), ((-93/1000),[])]
def factor20 : Polynomial := [(1,[0]), ((-25049/200000),[])]
def factor21 : Polynomial := [(1,[1]), ((-128829/1000000),[])]
def factor22 : Polynomial := [(-1,[3]), ((105891/125000),[])]
def factor23 : Polynomial := [(-1,[4]), ((217817/250000),[])]
def factor24 : Polynomial := [(-1,[6]), ((107463/200000),[])]
def factor25 : Polynomial := [(1,[9]), ((-116309/250000),[])]
def factor26 : Polynomial := [(1,[8]), ((-216173/1000000),[])]
def factor27 : Polynomial := [(1,[11]), ((-25049/200000),[])]
def factor28 : Polynomial := [(-1,[0]), ((21219/50000),[])]
def factor29 : Polynomial := [(-1,[10]), (1,[])]
def factor30 : Polynomial := [(-1,[12]), ((31657/55000),[])]
def factor31 : Polynomial := [(-1,[2]), ((217817/250000),[])]
def factor32 : Polynomial := [(1,[2]), ((-710951/1000000),[])]
def factor33 : Polynomial := [(1,[7]), ((-8729/40000),[])]
def factor34 : Polynomial := [(1,[3]), ((-233633/500000),[])]
def factor35 : Polynomial := [(1,[6]), ((-356899/1000000),[])]
def factor36 : Polynomial := [(1,[4]), ((-120483/250000),[])]
def factor37 : Polynomial := [(1,[5]), ((-4603/8000),[])]
def factor38 : Polynomial := [(-1,[5]), ((105891/125000),[])]
def factor39 : Polynomial := [(-1,[13]), (1,[])]
def factor40 : Polynomial := [(1,[12]), ((-65729/250000),[])]
def factor41 : Polynomial := [(-1,[8]), ((444653/1000000),[])]

def weightedFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13, factor14, factor15, factor16, factor17, factor18, factor19, factor20, factor21, factor22, factor23, factor24, factor25, factor26, factor27, factor28, factor29, factor30, factor31, factor32, factor33, factor34, factor35, factor36, factor37, factor38, factor39, factor40, factor41]
def weightedCombination : Combination := ⟨[.physical 0, .physical 1, .physical 2, .physical 3, .physical 4, .physical 5, .physical 6, .physical 7, .physical 8, .physical 9, .physical 10, .physical 11, .physical 12, .physical 13, .physical 14, .physical 15, .physical 16, .physical 17, .physical 18, .physical 19, .physical 20, .physical 21, .physical 22, .physical 23, .physical 24, .physical 25, .physical 26, .physical 27, .physical 28, .physical 29, .physical 30, .physical 31, .physical 32, .physical 33, .physical 34, .physical 35, .physical 36, .physical 37, .physical 38, .physical 39, .physical 40, .physical 41], [(127,[20, 21]), (85,[21, 22]), (815,[20, 23]), (602,[20, 24]), (78,[21, 25]), (417,[20, 26]), (551,[21, 27]), (594,[28, 29]), (127,[20, 30]), (406,[31, 22]), (128,[32, 33]), (957,[31, 27]), (85,[34, 35]), (153,[36, 37]), (244,[23, 38]), (822,[36, 25]), (140,[36, 39]), (675,[38, 24]), (518,[38, 40]), (1000,[35, 27]), (1000,[33, 29]), (770,[35, 39]), (770,[41, 39]), (505,[0]), (120,[22, 38]), (406,[1, 29]), (128,[2, 38]), (675,[3, 31]), (286,[4, 21]), (770,[4, 30]), (120,[5, 37]), (120,[6]), (7,[7]), (815,[8]), (399,[9]), (1000,[10]), (551,[11]), (85,[12]), (245,[13]), (406,[14]), (803,[15]), (13,[16]), (127,[17]), (643,[18]), (120,[19])]⟩
theorem weightedCheck : weightedCombination.check weightedFactors Stage1.terminalBox = true := by
  decide +kernel

theorem weighted_false (p : MixedPlacement a h b c e f X) (hbox : Stage1.terminalBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state54, e.Holds (areaVars W)) : False := by
  apply Combination.false_of_check (b := Stage1.terminalBox) hbox ?_ weightedCheck
  simp only [weightedFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
  · have he := p.projected_budgets.2.t7
    unfold factor0
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_bounds.overlap_rational.1
    unfold factor1
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical] at he ⊢
    nlinarith only [he]
  · have he := (p.lower_separation p.lowerP).1
    unfold factor2
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical] at he ⊢
    nlinarith only [he]
  · have he := (p.lower_separation p.lowerP).2
    unfold factor3
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical] at he ⊢
    nlinarith only [he]
  · have he := p.bc_separation.1 (Bracket.read_sound (b := (6,7,2)) (sg := true) hs (by decide +kernel)) (Bracket.read_sound (b := (6,7,3)) (sg := false) hs (by decide +kernel))
    unfold factor4
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical] at he ⊢
    nlinarith only [he]
  · have he := p.contact_order
    unfold factor5
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have hr := quad_cost_clause p.domain hs (0,2,6,9) [7] false (by decide +kernel)
    change Clause.Holds (areaVars W) [(CoordinateRelation6.rel.index facts true).getD []] at hr
    have hel : (CoordinateRelation6.rel.index facts true).getD [] = (CoordinateRelation6.rel.terms.index facts).getD [] := by decide +kernel
    rw [hel] at hr
    have hrel := nonneg_of_index_clause (p := CoordinateRelation6.rel.terms) hs (by decide +kernel) hr
    unfold factor6
    norm_num [CoordinateRelation6.rel,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]
  · have hr := quad_cost_clause p.domain hs (0,2,6,9) [7] true (by decide +kernel)
    change Clause.Holds (areaVars W) [(CoordinateRelation7.rel.index facts true).getD []] at hr
    have hel : (CoordinateRelation7.rel.index facts true).getD [] = (CoordinateRelation7.rel.terms.index facts).getD [] := by decide +kernel
    rw [hel] at hr
    have hrel := nonneg_of_index_clause (p := CoordinateRelation7.rel.terms) hs (by decide +kernel) hr
    unfold factor7
    norm_num [CoordinateRelation7.rel,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]
  · have he := hb (⟨57, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,5,7) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,5,7)) at he
    rw [← hsg] at he
    unfold factor8
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨67, true, (26931/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,6,7) true hs (by decide) (by decide +kernel)
    change (((26931/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,6,7)) at he
    rw [← hsg] at he
    unfold factor9
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨68, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,6,8) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,6,8)) at he
    rw [← hsg] at he
    unfold factor10
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨238, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,8) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,8)) at he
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
  · have he := hb (⟨267, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,6,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,6,7)) at he
    rw [← hsg] at he
    unfold factor13
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨348, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,8) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,8)) at he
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
  · have he := hb (⟨159, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,1,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,1,9)) at he
    rw [← hsg] at he
    unfold factor16
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨579, true, (48677/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,7,9) false hs (by decide) (by decide +kernel)
    change (((48677/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,7,9)) at he
    rw [← hsg] at he
    unfold factor17
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨679, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (6,7,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (6,7,9)) at he
    rw [← hsg] at he
    unfold factor18
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨257, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,5,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,5,7)) at he
    rw [← hsg] at he
    unfold factor19
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have hbnd := (hbox 0).1
    have h' : (25049/200000) ≤ coords a h b c e f X 0 := by
      norm_num [Box.lower,Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor20
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 1).1
    have h' : (128829/1000000) ≤ coords a h b c e f X 1 := by
      norm_num [Box.lower,Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor21
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 3).2
    have h' : coords a h b c e f X 3 ≤ (105891/125000) := by
      norm_num [Box.upper,Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor22
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 4).2
    have h' : coords a h b c e f X 4 ≤ (217817/250000) := by
      norm_num [Box.upper,Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor23
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 6).2
    have h' : coords a h b c e f X 6 ≤ (107463/200000) := by
      norm_num [Box.upper,Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor24
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 9).1
    have h' : (116309/250000) ≤ coords a h b c e f X 9 := by
      norm_num [Box.lower,Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor25
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 8).1
    have h' : (216173/1000000) ≤ coords a h b c e f X 8 := by
      norm_num [Box.lower,Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor26
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 11).1
    have h' : (25049/200000) ≤ coords a h b c e f X 11 := by
      norm_num [Box.lower,Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor27
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 0).2
    have h' : coords a h b c e f X 0 ≤ (21219/50000) := by
      norm_num [Box.upper,Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor28
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 10).2
    have h' : coords a h b c e f X 10 ≤ 1 := by
      norm_num [Box.upper,Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor29
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 12).2
    have h' : coords a h b c e f X 12 ≤ (31657/55000) := by
      norm_num [Box.upper,Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor30
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 2).2
    have h' : coords a h b c e f X 2 ≤ (217817/250000) := by
      norm_num [Box.upper,Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor31
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 2).1
    have h' : (710951/1000000) ≤ coords a h b c e f X 2 := by
      norm_num [Box.lower,Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor32
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 7).1
    have h' : (8729/40000) ≤ coords a h b c e f X 7 := by
      norm_num [Box.lower,Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor33
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 3).1
    have h' : (233633/500000) ≤ coords a h b c e f X 3 := by
      norm_num [Box.lower,Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor34
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 6).1
    have h' : (356899/1000000) ≤ coords a h b c e f X 6 := by
      norm_num [Box.lower,Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor35
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 4).1
    have h' : (120483/250000) ≤ coords a h b c e f X 4 := by
      norm_num [Box.lower,Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor36
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 5).1
    have h' : (4603/8000) ≤ coords a h b c e f X 5 := by
      norm_num [Box.lower,Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor37
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 5).2
    have h' : coords a h b c e f X 5 ≤ (105891/125000) := by
      norm_num [Box.upper,Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor38
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 13).2
    have h' : coords a h b c e f X 13 ≤ 1 := by
      norm_num [Box.upper,Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor39
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 12).1
    have h' : (65729/250000) ≤ coords a h b c e f X 12 := by
      norm_num [Box.lower,Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor40
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 8).2
    have h' : coords a h b c e f X 8 ≤ (444653/1000000) := by
      norm_num [Box.upper,Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor41
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']

theorem excluded (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 1 6)
    (hbox : Stage1.terminalBox.Holds (coords a h b c e f X))
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds false (Bracket.eval W (0,5,7)))
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAEQ : OrientHolds true (Bracket.eval W (0,4,7)))
    (hAPR : OrientHolds false (Bracket.eval W (0,6,8)))
    (hBEP : OrientHolds true (Bracket.eval W (2,4,6)))
    (hBFP : OrientHolds false (Bracket.eval W (2,5,6))) : False := by
  have hs := signs_hold p hc hbox hEHQ hAFP hAFQ hACP hAEP hAEQ hAPR hBEP hBFP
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
  have hkept7 := retain_endpoints hstate6 retainChecked7
  have hstate7 := replayWithCorners_sound hs hx hr hkept7 checked7
  have hstate8 := replayWithCorners_sound hs hx hr hstate7 checked8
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
  have hkept46 := retain_endpoints hstate45 retainChecked46
  have hstate46 := replayWithCorners_sound hs hx hr hkept46 checked46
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
  exact weighted_false p hbox hs hstate54


end Stage2

theorem excluded (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 1 6)
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds false (Bracket.eval W (0,5,7)))
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAEQ : OrientHolds true (Bracket.eval W (0,4,7)))
    (hAPR : OrientHolds false (Bracket.eval W (0,6,8)))
    (hBEP : OrientHolds true (Bracket.eval W (2,4,6)))
    (hBFP : OrientHolds false (Bracket.eval W (2,5,6))) : False := by
  have hbox := BoundsRpmmpmpmp.bounds_hold p hc  hEHQ hAFP hAFQ hACP hAEP hAEQ hAPR hBEP
  have hbox := Stage0.phaseOne_box p hc hbox hEHQ hAFP hAFQ hACP hAEP hAEQ hAPR hBEP hBFP
  have hbox := Stage1.phaseOne_box p hc hbox hEHQ hAFP hAFQ hACP hAEP hAEQ hAPR hBEP hBFP
  exact Stage2.excluded p hc hbox hEHQ hAFP hAFQ hACP hAEP hAEQ hAPR hBEP hBFP

end Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.BC_SH.Rpmmpmpmpm
