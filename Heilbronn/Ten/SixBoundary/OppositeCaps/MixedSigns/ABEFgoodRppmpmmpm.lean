module

public import Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.ABEF
public import Heilbronn.Ten.SixBoundary.OppositeCaps.SignGeometry
public import Heilbronn.Ten.SixBoundary.OppositeCaps.ExtremeSigns
public import Heilbronn.Ten.SixBoundary.OppositeCaps.LineOrder
public import Heilbronn.Ten.SixBoundary.OppositeCaps.ScalarModel
public import Heilbronn.Ten.SixBoundary.OppositeCaps.SpreadFactors
public import Heilbronn.Ten.SixBoundary.OppositeCaps.Separation
public import Heilbronn.Ten.SixBoundary.OppositeCaps.CaseTree
public import Heilbronn.Ten.OneCorner.CentralPairThreeCaps.PhysicalTerminal
public import Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.ABEFRegion
public import Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.ABEFgoodBoundsRppmpm

/-! The scalar contradiction of the AB/EF route Rppmpmmpm. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.AB_EF.RegionGood.Rppmpmmpm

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

open MixedSigns.AB_EF (base)

namespace Stage0

def facts : List SFact := [Bracket.fact (9,2,7) true, Bracket.fact (0,8,7) true, Bracket.fact (2,5,7) false, Bracket.fact (0,4,7) true, Bracket.fact (5,6,2) true, Bracket.fact (7,8,2) false, Bracket.fact (6,8,2) false, Bracket.fact (7,8,9) true, Bracket.fact (7,8,5) true, Bracket.fact (4,7,9) false, Bracket.fact (3,6,9) false, Bracket.fact (7,0,9) false, Bracket.fact (6,8,9) true, Bracket.fact (1,6,8) true, Bracket.fact (5,6,8) true, Bracket.fact (4,6,9) false, Bracket.fact (4,1,6) true, Bracket.fact (3,5,6) true, Bracket.fact (2,1,7) false, Bracket.fact (0,6,9) true, Bracket.fact (0,3,7) true, Bracket.fact (4,1,7) true, Bracket.fact (0,3,6) true, Bracket.fact (0,4,6) false, Bracket.fact (0,6,8) true, Bracket.fact (2,1,6) false, Bracket.fact (2,6,9) false, Bracket.fact (3,5,7) true, Bracket.fact (3,7,9) false] ++ base

theorem signs_hold (p : MixedSigns.AB_EF.RegionalPlacement .good a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 0 4)
    (hbox : BoundsRppmpm.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAPR : OrientHolds true (Bracket.eval W (0,6,8)))
    (hBHP : OrientHolds false (Bracket.eval W (2,1,6)))
    (hBPS : OrientHolds false (Bracket.eval W (2,6,9)))
    (hCFQ : OrientHolds true (Bracket.eval W (3,5,7)))
    (hCQS : OrientHolds false (Bracket.eval W (3,7,9))) : AllHold (SFact.Holds W) facts := by
  have hP := p.lower_in_radial_octagon
  have hQ := p.upper_in_radial_octagon
  let tb0 := Bracket.fact (4,1,7) true :: Bracket.fact (0,3,6) true :: Bracket.fact (0,4,6) false :: Bracket.fact (0,6,8) true :: Bracket.fact (2,1,6) false :: Bracket.fact (2,6,9) false :: Bracket.fact (3,5,7) true :: Bracket.fact (3,7,9) false :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) true hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,3,6) true hACP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,6) false hAEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,8) true hAPR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,1,6) false hBHP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,6,9) false hBPS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,5,7) true hCFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,7,9) false hCQS, base_holds p.toMixedPlacement hc⟩⟩⟩⟩⟩⟩⟩⟩
  have hf0 : SFact.Holds W (Bracket.fact (0,3,7) true) := by
    apply Bracket.fact_intro (0,3,7) true
    have hl := p.domain.abs_clearance (a := 0) (b := 3) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpm.Stage1.terminalBox 0 3 7 false
            [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((-110022711521/1000000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpm.Stage1.terminalBox 0 6 9 false
            [(-1,[6, 13]), (1,[0, 6]), (1,[7, 12]), (-1,[0, 12])] ((31044263869/500000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpm.Stage1.terminalBox 2 1 7 true
            [(-1,[1, 9]), (-1,[5, 8]), (1,[1, 5])] ((-4414799329/62500000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb3 := (Bracket.fact (2,1,7) false) :: tb2
  have ht3 : AllHold (SFact.Holds W) tb3 :=
    List.forall_mem_cons.mpr ⟨hf2,ht2⟩
  have hf3 : SFact.Holds W (Bracket.fact (3,5,6) true) := by
    apply Bracket.fact_intro (3,5,6) true
    have hl := p.domain.abs_clearance (a := 3) (b := 5) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpm.Stage1.terminalBox 3 5 6 false
            [(-1,[4, 7]), (1,[2, 7]), (1,[6]), (-1,[2])] ((17623692371/250000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb4 := (Bracket.fact (3,5,6) true) :: tb3
  have ht4 : AllHold (SFact.Holds W) tb4 :=
    List.forall_mem_cons.mpr ⟨hf3,ht3⟩
  have hf4 : SFact.Holds W (Bracket.fact (4,1,6) true) := by
    apply Bracket.fact_intro (4,1,6) true
    have hl := p.domain.abs_clearance (a := 4) (b := 1) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpm.Stage1.terminalBox 4 1 6 false
            [(1,[7]), (1,[5, 6]), (-1,[5]), (-1,[3, 6])] ((-9348727017/125000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpm.Stage1.terminalBox 4 6 9 true
            [(1,[6, 13]), (-1,[3, 6]), (-1,[13]), (-1,[7, 12]), (1,[7]), (1,[3, 12])] ((-113948158817/1375000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpm.Stage1.terminalBox 5 6 8 false
            [(-1,[6, 11]), (1,[6]), (1,[4, 11]), (1,[7, 10]), (-1,[4, 7]), (-1,[10])] ((-66500996501/1100000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb7 := (Bracket.fact (5,6,8) true) :: tb6
  have ht7 : AllHold (SFact.Holds W) tb7 :=
    List.forall_mem_cons.mpr ⟨hf6,ht6⟩
  have hf7 : SFact.Holds W (Bracket.fact (1,6,8) true) := by
    apply Bracket.fact_intro (1,6,8) true
    have hl := p.domain.abs_clearance (a := 1) (b := 6) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpm.Stage1.terminalBox 1 6 8 false
            [(-1,[6, 11]), (1,[5, 6]), (1,[7, 10]), (-1,[5, 10])] ((17067113653/250000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb8 := (Bracket.fact (1,6,8) true) :: tb7
  have ht8 : AllHold (SFact.Holds W) tb8 :=
    List.forall_mem_cons.mpr ⟨hf7,ht7⟩
  have hf8 : SFact.Holds W (Bracket.fact (6,8,9) true) := by
    apply Bracket.fact_intro (6,8,9) true
    have hl := p.domain.abs_clearance (a := 6) (b := 8) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpm.Stage1.terminalBox 6 8 9 false
            [(-1,[10, 13]), (1,[7, 10]), (1,[6, 13]), (1,[11, 12]), (-1,[6, 11]), (-1,[7, 12])] ((4991532643/500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb9 := (Bracket.fact (6,8,9) true) :: tb8
  have ht9 : AllHold (SFact.Holds W) tb9 :=
    List.forall_mem_cons.mpr ⟨hf8,ht8⟩
  let tb17 := (Bracket.fact (5,6,2) true) :: (Bracket.fact (7,8,2) false) :: (Bracket.fact (6,8,2) false) :: (Bracket.fact (7,8,9) true) :: (Bracket.fact (7,8,5) true) :: (Bracket.fact (4,7,9) false) :: (Bracket.fact (3,6,9) false) :: (Bracket.fact (7,0,9) false) :: tb9
  have ht17 : AllHold (SFact.Holds W) tb17 :=
    applyExtremeSteps_sound p.toMixedPlacement.toPlacement hP hQ (steps := [⟨6, .central true, .hull 2, .central false, false, false⟩, ⟨6, .hull 4, .central false, .hull 3, false, false⟩, ⟨6, .hull 6, .central true, .hull 4, false, false⟩, ⟨5, .hull 6, .central true, .hull 5, false, true⟩, ⟨6, .hull 5, .central true, .hull 4, false, true⟩, ⟨1, .central false, .hull 2, .hull 3, false, false⟩, ⟨1, .central true, .hull 2, .hull 3, false, false⟩, ⟨1, .central false, .hull 4, .hull 5, false, true⟩]) ht9 (by rfl)
  have hf17 : SFact.Holds W (Bracket.fact (0,4,7) true) := by
    have hout : ¬ InTriangle (W 7) (V 4) (V 0) (V 1) := by
      intro hfar
      have hnear := hc.triangle_at_entry hP (by simp) (by change V 1 ∈ _; simp) hfar
      have hc := p.two_triangle_cost (i := 4) (j := 0) (k := 1) (by decide) (by decide) (by decide) hnear hfar
      have hcap := p.long_triangle_caps.2.2.1
      rw [← sarea_cycle (V 4) (V 0) (V 1)] at hc
      exact (hcap.trans (by norm_num : (69/100:ℝ) < 347/500)).not_ge hc
    have h := negative_of_triangle_outside hout
      (p.actual_noncollinear 4 0 7 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (0,2,7)) (sg := true) ht17 (by decide)) (Bracket.read_sound (b := (2,4,7)) (sg := true) ht17 (by decide))
    apply Bracket.fact_intro (0,4,7) true
    change 0 < sarea (W 0) (W 4) (W 7)
    rw [sarea_swap₁₂]
    exact neg_pos.mpr h
  let tb18 := (Bracket.fact (0,4,7) true) :: tb17
  have ht18 : AllHold (SFact.Holds W) tb18 :=
    List.forall_mem_cons.mpr ⟨hf17,ht17⟩
  have hf18 : SFact.Holds W (Bracket.fact (2,5,7) false) := by
    have hout : ¬ InTriangle (W 7) (V 1) (V 5) (V 0) := by
      intro hfar
      have hnear := hc.triangle_at_entry hP (by simp) (by change V 1 ∈ _; simp) hfar
      have hc := p.two_triangle_cost (i := 1) (j := 5) (k := 0) (by decide) (by decide) (by decide) hnear hfar
      have hcap := p.long_triangle_caps.2.2.2.1
      rw [sarea_cycle (V 0) (V 1) (V 5)] at hc
      exact (hcap.trans (by norm_num : (69/100:ℝ) < 347/500)).not_ge hc
    have h := negative_of_triangle_outside hout
      (p.actual_noncollinear 2 5 7 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (5,0,7)) (sg := true) ht18 (by decide)) (Bracket.read_sound (b := (0,2,7)) (sg := true) ht18 (by decide))
    apply Bracket.fact_intro (2,5,7) false
    exact h
  let tb19 := (Bracket.fact (2,5,7) false) :: tb18
  have ht19 : AllHold (SFact.Holds W) tb19 :=
    List.forall_mem_cons.mpr ⟨hf18,ht18⟩
  have hf19 : SFact.Holds W (Bracket.fact (0,8,7) true) := by
    apply Bracket.fact_intro (0,8,7) true
    exact p.entry_cap_outside (k := 0) hc hP hQ
      (p.interior 2).2.1 (p.interior 3).2.2.2 (by decide) (by decide)
  let tb20 := (Bracket.fact (0,8,7) true) :: tb19
  have ht20 : AllHold (SFact.Holds W) tb20 :=
    List.forall_mem_cons.mpr ⟨hf19,ht19⟩
  have hf20 : SFact.Holds W (Bracket.fact (9,2,7) true) := by
    apply Bracket.fact_intro (9,2,7) true
    exact p.entry_cap_outside (k := 6) hc hP hQ
      (p.interior 2).2.1 (p.interior 3).2.2.2 (by decide) (by decide)
  let tb21 := (Bracket.fact (9,2,7) true) :: tb20
  have ht21 : AllHold (SFact.Holds W) tb21 :=
    List.forall_mem_cons.mpr ⟨hf20,ht20⟩
  exact ht21

def seeds : List Endpoint := [⟨149, false, (1755576091/3437500000)⟩, ⟨145, false, (2696185227/5000000000)⟩, ⟨139, false, (69/100)⟩, ⟨358, false, (7115326219/13750000000)⟩, ⟨135, false, (33827/40000)⟩, ⟨134, false, (857432085479/1000000000000)⟩, ⟨345, false, (5416969859/10000000000)⟩, ⟨129, false, (97858604699/171875000000)⟩, ⟨128, false, (573297750043/687500000000)⟩, ⟨125, false, (12571664809/15625000000)⟩, ⟨124, false, (433874069129/500000000000)⟩, ⟨245, false, (69/100)⟩, ⟨239, false, (720309/1000000)⟩, ⟨236, false, (299189707167/1000000000000)⟩, ⟨235, false, (720309/1000000)⟩, ⟨89, false, (428192231277/500000000000)⟩, ⟨58, false, (163881390267/200000000000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (348394583/429687500)⟩, ⟨38, false, (242376661589/440000000000)⟩, ⟨13, false, (392088757/625000000)⟩, ⟨35, false, (33827/40000)⟩, ⟨34, false, (3896335503/5000000000)⟩, ⟨29, false, (6021394476839/11000000000000)⟩, ⟨28, false, (5498445916439/11000000000000)⟩, ⟨25, false, (329793106087/500000000000)⟩, ⟨24, false, (80287456453/125000000000)⟩, ⟨23, false, (299189707167/1000000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨689, true, (279/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨589, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨568, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (318629844607/1375000000000)⟩, ⟨156, true, (34346151037/250000000000)⟩, ⟨489, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (28060992641/200000000000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (279/1000)⟩, ⟨139, true, (279/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨359, true, (93/1000)⟩, ⟨135, true, (7125625981/15625000000)⟩, ⟨349, true, (51030296709/220000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (2303814773/5000000000)⟩, ⟨345, true, (6173/40000)⟩, ⟨289, true, (279/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨129, true, (279/1000)⟩, ⟨127, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (279/1000)⟩, ⟨248, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨245, true, (279/1000)⟩, ⟨239, true, (279/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨89, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨59, true, (93/1000)⟩, ⟨58, true, (412811401053/1375000000000)⟩, ⟨48, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨14, true, (279/1000)⟩, ⟨45, true, (279/1000)⟩, ⟨39, true, (347/500)⟩, ⟨38, true, (279/1000)⟩, ⟨37, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨35, true, (347/500)⟩, ⟨34, true, (297541263141/1000000000000)⟩, ⟨28, true, (279/1000)⟩, ⟨27, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (279/1000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : MixedSigns.AB_EF.RegionalPlacement .good a h b c e f X) (hbox : BoundsRppmpm.Stage1.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (4,1,9) false (1755576091/3437500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpm.Stage1.terminalBox 4 1 9 false
              [(1,[13]), (1,[5, 12]), (-1,[5]), (-1,[3, 12])] ((1755576091/3437500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,5,1) true (2696185227/5000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpm.Stage1.terminalBox 4 5 1 true
              [(1,[4, 5]), (-1,[3, 4]), (-1,[5]), (1,[])] ((2696185227/5000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,1,9) false (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.2.2.2.2.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cap_seed hs (3,5,8) false (7115326219/13750000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpm.Stage1.terminalBox 3 5 8 false
              [(-1,[4, 11]), (1,[2, 11]), (1,[10]), (-1,[2])] ((7115326219/13750000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,1) true (33827/40000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpm.Stage1.terminalBox 3 5 1 true
              [(1,[4, 5]), (-1,[2, 5]), (1,[2])] ((33827/40000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,1) true (857432085479/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpm.Stage1.terminalBox 3 4 1 true
              [(1,[5]), (-1,[2, 5]), (1,[2, 3])] ((857432085479/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,5) true (5416969859/10000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpm.Stage1.terminalBox 3 4 5 true
              [(1,[]), (-1,[2]), (-1,[3, 4]), (1,[2, 3])] ((5416969859/10000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,1,9) false (97858604699/171875000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpm.Stage1.terminalBox 2 1 9 false
              [(1,[1, 13]), (1,[5, 12]), (-1,[1, 5])] ((97858604699/171875000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,1,8) false (573297750043/687500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpm.Stage1.terminalBox 2 1 8 false
              [(1,[1, 11]), (1,[5, 10]), (-1,[1, 5])] ((573297750043/687500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,1) true (12571664809/15625000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpm.Stage1.terminalBox 2 5 1 true
              [(1,[4, 5]), (-1,[1, 5]), (1,[1])] ((12571664809/15625000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,1) true (433874069129/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpm.Stage1.terminalBox 2 4 1 true
              [(1,[5]), (-1,[1, 5]), (1,[1, 3])] ((433874069129/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,5) true (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cap_seed hs (2,3,9) true (720309/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpm.Stage1.terminalBox 2 3 9 true
              [(1,[2, 13]), (-1,[1, 13])] ((720309/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,6) true (299189707167/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpm.Stage1.terminalBox 2 3 6 true
              [(1,[2, 7]), (-1,[1, 7])] ((299189707167/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,5) true (720309/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpm.Stage1.terminalBox 2 3 5 true
              [(1,[2]), (-1,[1])] ((720309/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,8,9) true (428192231277/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpm.Stage1.terminalBox 0 8 9 true
              [(1,[10, 13]), (-1,[0, 10]), (-1,[11, 12]), (1,[0, 12])] ((428192231277/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,8) false (163881390267/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpm.Stage1.terminalBox 0 5 8 false
              [(-1,[4, 11]), (1,[0, 4]), (1,[10]), (-1,[0, 10])] ((163881390267/200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,5) true (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cap_seed hs (0,3,9) true (348394583/429687500) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpm.Stage1.terminalBox 0 3 9 true
              [(1,[2, 13]), (-1,[0, 2]), (1,[0, 12])] ((348394583/429687500))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,8) true (242376661589/440000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpm.Stage1.terminalBox 0 3 8 true
              [(1,[2, 11]), (-1,[0, 2]), (1,[0, 10])] ((242376661589/440000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,1) true (392088757/625000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpm.Stage1.terminalBox 0 3 1 true
              [(1,[2, 5]), (-1,[0, 2])] ((392088757/625000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,5) true (33827/40000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpm.Stage1.terminalBox 0 3 5 true
              [(1,[2]), (-1,[0, 2]), (1,[0, 4])] ((33827/40000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,4) true (3896335503/5000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpm.Stage1.terminalBox 0 3 4 true
              [(1,[2, 3]), (-1,[0, 2]), (1,[0])] ((3896335503/5000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,9) true (6021394476839/11000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpm.Stage1.terminalBox 0 2 9 true
              [(1,[1, 13]), (-1,[0, 1]), (1,[0, 12])] ((6021394476839/11000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,8) true (5498445916439/11000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpm.Stage1.terminalBox 0 2 8 true
              [(1,[1, 11]), (-1,[0, 1]), (1,[0, 10])] ((5498445916439/11000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,5) true (329793106087/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpm.Stage1.terminalBox 0 2 5 true
              [(1,[1]), (-1,[0, 1]), (1,[0, 4])] ((329793106087/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,4) true (80287456453/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpm.Stage1.terminalBox 0 2 4 true
              [(1,[1, 3]), (-1,[0, 1]), (1,[0])] ((80287456453/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,3) true (299189707167/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpm.Stage1.terminalBox 0 2 3 true
              [(-1,[0, 1]), (1,[0, 2])] ((299189707167/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cost_seed p.domain hs (7,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (6,8,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (6,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (5,1,8) true (318629844607/1375000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpm.Stage1.terminalBox 5 1 8 false
              [(1,[4, 11]), (1,[5, 10]), (-1,[4, 5]), (-1,[10])] ((-318629844607/1375000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (5,1,6) true (34346151037/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpm.Stage1.terminalBox 5 1 6 false
              [(1,[4, 7]), (1,[5, 6]), (-1,[4, 5]), (-1,[6])] ((-34346151037/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (4,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (4,5,1) true (28060992641/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpm.Stage1.terminalBox 4 5 1 false
              [(-1,[4, 5]), (1,[3, 4]), (1,[5]), (-1,[])] ((-28060992641/200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,5,1) true (7125625981/15625000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpm.Stage1.terminalBox 3 5 1 false
              [(-1,[4, 5]), (1,[2, 5]), (-1,[2])] ((-7125625981/15625000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,4,9) true (51030296709/220000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpm.Stage1.terminalBox 3 4 9 false
              [(-1,[13]), (1,[2, 13]), (1,[3, 12]), (-1,[2, 3])] ((-51030296709/220000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,4,1) true (2303814773/5000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpm.Stage1.terminalBox 3 4 1 false
              [(-1,[5]), (1,[2, 5]), (-1,[2, 3])] ((-2303814773/5000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,4,5) true (6173/40000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpm.Stage1.terminalBox 3 4 5 false
              [(-1,[]), (1,[2]), (1,[3, 4]), (-1,[2, 3])] ((-6173/40000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,8,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,9) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,7) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,1) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,1) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,8,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,5,8) false (412811401053/1375000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpm.Stage1.terminalBox 0 5 8 true
              [(1,[4, 11]), (-1,[0, 4]), (-1,[10]), (1,[0, 10])] ((-412811401053/1375000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,9) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,8) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,1) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,5) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,3,4) true (297541263141/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpm.Stage1.terminalBox 0 3 4 false
              [(-1,[2, 3]), (1,[0, 2]), (-1,[0])] ((-297541263141/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,8) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,5) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,4) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def rel : Relation := Relation.fan (0,2,9) 6
def clause : Clause := [[(1,[29]), (-1,[26]), (-1,[269]), (-1,[69])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C0

namespace C1
def rel : Relation := Relation.fan (0,3,8) 6
def clause : Clause := [[(1,[38]), (-1,[36]), (-1,[368]), (-1,[68])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.fan (2,5,1) 6
def clause : Clause := [[(1,[125]), (-1,[256]), (-1,[156]), (-1,[126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.plucker ⟨0,2,4,1,8⟩
def clause : Clause := [[(1,[24, 18]), (-1,[12, 48]), (-1,[28, 14])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨0,3,5,1,9⟩
def clause : Clause := [[(-1,[35, 19]), (-1,[13, 59]), (1,[39, 15])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨0,3,5,6,8⟩
def clause : Clause := [[(-1,[35, 68]), (-1,[36, 58]), (1,[38, 56])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨0,3,6,8,9⟩
def clause : Clause := [[(-1,[36, 89]), (1,[38, 69]), (-1,[39, 68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨2,0,4,1,8⟩
def clause : Clause := [[(1,[24, 128]), (-1,[12, 248]), (-1,[28, 124])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨2,3,4,1,8⟩
def clause : Clause := [[(1,[234, 128]), (-1,[123, 248]), (-1,[238, 124])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨2,4,1,6,9⟩
def clause : Clause := [[(-1,[124, 269]), (1,[246, 129]), (-1,[249, 126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨2,1,6,8,9⟩
def clause : Clause := [[(-1,[126, 289]), (-1,[128, 269]), (1,[129, 268])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.plucker ⟨3,0,4,5,8⟩
def clause : Clause := [[(1,[34, 358]), (-1,[35, 348]), (-1,[38, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.plucker ⟨3,0,4,8,9⟩
def clause : Clause := [[(1,[34, 389]), (-1,[38, 349]), (-1,[39, 348])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.plucker ⟨3,0,5,7,9⟩
def clause : Clause := [[(-1,[35, 379]), (-1,[37, 359]), (1,[39, 357])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.plucker ⟨4,2,5,1,8⟩
def clause : Clause := [[(1,[245, 148]), (-1,[124, 458]), (-1,[248, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.plucker ⟨5,0,2,3,7⟩
def clause : Clause := [[(-1,[25, 357]), (-1,[35, 257]), (1,[57, 235])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.plucker ⟨5,0,3,4,9⟩
def clause : Clause := [[(-1,[35, 459]), (1,[45, 359]), (-1,[59, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.plucker ⟨5,2,4,1,9⟩
def clause : Clause := [[(-1,[245, 159]), (-1,[125, 459]), (1,[259, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.plucker ⟨1,2,4,5,9⟩
def clause : Clause := [[(-1,[124, 159]), (1,[125, 149]), (-1,[129, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.plucker ⟨6,0,3,8,9⟩
def clause : Clause := [[(-1,[36, 689]), (-1,[68, 369]), (1,[69, 368])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.plucker ⟨8,0,3,4,5⟩
def clause : Clause := [[(-1,[38, 458]), (1,[48, 358]), (-1,[58, 348])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.plucker ⟨9,0,3,5,1⟩
def clause : Clause := [[(-1,[39, 159]), (1,[59, 139]), (-1,[19, 359])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.six 0 3 2 5 7 9
def clause : Clause := [[(-1,[257, 39]), (-1,[579, 23]), (1,[279, 35]), (-1,[259, 37])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.six 0 6 2 3 7 9
def clause : Clause := [[(1,[237, 69]), (-1,[379, 26]), (-1,[279, 36]), (-1,[239, 67])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.six 0 6 2 4 1 8
def clause : Clause := [[(-1,[124, 68]), (-1,[148, 26]), (1,[128, 46]), (-1,[248, 16])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.six 0 7 3 4 5 8
def clause : Clause := [[(1,[345, 78]), (-1,[458, 37]), (-1,[358, 47]), (-1,[348, 57])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.six 0 8 2 1 6 9
def clause : Clause := [[(-1,[126, 89]), (1,[169, 28]), (-1,[269, 18]), (-1,[129, 68])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.six 2 5 0 3 7 9
def clause : Clause := [[(-1,[37, 259]), (-1,[379, 25]), (1,[79, 235]), (-1,[39, 257])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.six 2 6 0 3 5 9
def clause : Clause := [[(-1,[35, 269]), (-1,[359, 26]), (-1,[59, 236]), (1,[39, 256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.six 2 7 0 3 5 9
def clause : Clause := [[(1,[35, 279]), (-1,[359, 27]), (-1,[59, 237]), (-1,[39, 257])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.six 2 9 0 3 6 7
def clause : Clause := [[(-1,[36, 279]), (1,[367, 29]), (-1,[67, 239]), (-1,[37, 269])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.six 3 9 0 2 4 7
def clause : Clause := [[(-1,[24, 379]), (1,[247, 39]), (-1,[47, 239]), (-1,[27, 349])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.six 3 9 0 2 5 7
def clause : Clause := [[(-1,[25, 379]), (-1,[257, 39]), (1,[57, 239]), (-1,[27, 359])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.six 3 9 0 2 7 8
def clause : Clause := [[(-1,[27, 389]), (1,[278, 39]), (-1,[78, 239]), (-1,[28, 379])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.six 3 9 2 5 1 7
def clause : Clause := [[(-1,[125, 379]), (1,[157, 239]), (-1,[127, 359]), (-1,[257, 139])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.six 4 5 0 3 7 9
def clause : Clause := [[(-1,[37, 459]), (-1,[379, 45]), (-1,[79, 345]), (1,[39, 457])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.six 4 7 0 3 5 8
def clause : Clause := [[(-1,[35, 478]), (-1,[358, 47]), (1,[58, 347]), (-1,[38, 457])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.six 5 8 0 3 7 9
def clause : Clause := [[(-1,[37, 589]), (-1,[379, 58]), (-1,[79, 358]), (1,[39, 578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C37

namespace C38
def rel : Relation := Relation.six 6 7 0 3 5 1
def clause : Clause := [[(1,[35, 167]), (-1,[135, 67]), (-1,[15, 367]), (-1,[13, 567])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C38

namespace C39
def rel : Relation := Relation.six 6 7 0 3 5 9
def clause : Clause := [[(1,[35, 679]), (-1,[359, 67]), (-1,[59, 367]), (-1,[39, 567])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C39

namespace C40
def rel : Relation := Relation.six 6 8 0 3 5 1
def clause : Clause := [[(1,[35, 168]), (-1,[135, 68]), (-1,[15, 368]), (-1,[13, 568])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C40

namespace C41
def rel : Relation := Relation.six 7 9 0 3 4 5
def clause : Clause := [[(-1,[34, 579]), (-1,[345, 79]), (-1,[45, 379]), (1,[35, 479])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C41

namespace C42
def rel : Relation := Relation.affine (0,2,6,8)
def clause : Clause := [[(-1,[26]), (-1,[68]), (1,[28]), (-1,[268])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C42

namespace C43
def rel : Relation := Relation.affine (0,2,6,9)
def clause : Clause := [[(-1,[26]), (-1,[69]), (1,[29]), (-1,[269])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C43

namespace C44
def rel : Relation := Relation.affine (0,3,6,7)
def clause : Clause := [[(-1,[36]), (-1,[67]), (1,[37]), (-1,[367])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C44

namespace C45
def rel : Relation := Relation.affine (0,3,6,8)
def clause : Clause := [[(-1,[36]), (-1,[68]), (1,[38]), (-1,[368])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C45

namespace C46
def rel : Relation := Relation.affine (0,3,7,9)
def clause : Clause := [[(-1,[37]), (-1,[79]), (1,[39]), (-1,[379])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C46

namespace C47
def rel : Relation := Relation.affine (0,4,5,7)
def clause : Clause := [[(1,[45]), (-1,[57]), (-1,[47]), (-1,[457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C47

namespace C48
def rel : Relation := Relation.affine (0,5,7,8)
def clause : Clause := [[(-1,[57]), (-1,[78]), (1,[58]), (-1,[578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C48

namespace C49
def rel : Relation := Relation.affine (0,7,8,9)
def clause : Clause := [[(-1,[78]), (1,[89]), (-1,[79]), (-1,[789])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C49

namespace C50
def rel : Relation := Relation.affine (2,3,5,7)
def clause : Clause := [[(1,[235]), (-1,[257]), (-1,[237]), (-1,[357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C50

namespace C51
def rel : Relation := Relation.affine (2,3,7,9)
def clause : Clause := [[(-1,[237]), (-1,[279]), (1,[239]), (-1,[379])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C51

namespace C52
def rel : Relation := Relation.affine (2,4,7,9)
def clause : Clause := [[(-1,[247]), (-1,[279]), (1,[249]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C52

namespace C53
def rel : Relation := Relation.affine (2,5,7,8)
def clause : Clause := [[(-1,[257]), (-1,[278]), (1,[258]), (-1,[578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C53

namespace C54
def rel : Relation := Relation.affine (2,1,6,7)
def clause : Clause := [[(-1,[126]), (-1,[267]), (1,[127]), (-1,[167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C54

namespace C55
def rel : Relation := Relation.affine (2,1,6,8)
def clause : Clause := [[(-1,[126]), (-1,[268]), (1,[128]), (-1,[168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C55

namespace C56
def rel : Relation := Relation.affine (2,1,6,9)
def clause : Clause := [[(-1,[126]), (-1,[269]), (1,[129]), (-1,[169])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C56

namespace C57
def rel : Relation := Relation.affine (2,7,8,9)
def clause : Clause := [[(-1,[278]), (1,[289]), (-1,[279]), (-1,[789])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C57

namespace C58
def rel : Relation := Relation.affine (3,5,6,7)
def clause : Clause := [[(1,[356]), (-1,[367]), (-1,[357]), (-1,[567])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C58

namespace C59
def rel : Relation := Relation.affine (3,6,7,9)
def clause : Clause := [[(-1,[367]), (-1,[379]), (1,[369]), (-1,[679])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C59

namespace C60
def rel : Relation := Relation.affine (4,5,6,7)
def clause : Clause := [[(1,[456]), (-1,[467]), (-1,[457]), (-1,[567])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C60

namespace C61
def rel : Relation := Relation.affine (4,6,7,9)
def clause : Clause := [[(-1,[467]), (-1,[479]), (1,[469]), (-1,[679])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C61

namespace C62
def rel : Relation := Relation.affine (5,6,7,8)
def clause : Clause := [[(-1,[567]), (-1,[578]), (1,[568]), (-1,[678])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C62

namespace C63
def rel : Relation := Relation.affine (6,7,8,9)
def clause : Clause := [[(-1,[678]), (1,[689]), (-1,[679]), (-1,[789])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C63

namespace C64
def rel : Relation := Relation.supportPent (0,7,4,8,2) false
def clause : Clause := [(rel.index facts true).getD []]
end C64

namespace C65
def rel : Relation := Relation.supportPent (3,8,4,7,0) true
def clause : Clause := [(rel.index facts true).getD []]
end C65

namespace C66
def rel : Relation := Relation.fan (0,2,4) 6
def clause : Clause := [[(1,[24]), (-1,[26]), (-1,[246]), (-1,[46])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C66

namespace C67
def rel : Relation := Relation.fan (0,2,5) 6
def clause : Clause := [[(1,[25]), (-1,[26]), (-1,[256]), (-1,[56])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C67

namespace C68
def rel : Relation := Relation.fan (0,2,8) 6
def clause : Clause := [[(1,[28]), (-1,[26]), (-1,[268]), (-1,[68])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C68

namespace C69
def rel : Relation := Relation.fan (0,3,4) 6
def clause : Clause := [[(1,[34]), (-1,[36]), (-1,[346]), (-1,[46])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C69

namespace C70
def rel : Relation := Relation.fan (0,3,9) 7
def clause : Clause := [[(1,[39]), (-1,[37]), (-1,[379]), (-1,[79])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C70

namespace C71
def rel : Relation := Relation.fan (0,4,1) 7
def clause : Clause := [[(1,[14]), (-1,[47]), (-1,[147]), (-1,[17])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C71

namespace C72
def rel : Relation := Relation.fan (0,5,8) 7
def clause : Clause := [[(1,[58]), (-1,[57]), (-1,[578]), (-1,[78])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C72

namespace C73
def rel : Relation := Relation.fan (0,8,9) 7
def clause : Clause := [[(1,[89]), (-1,[78]), (-1,[789]), (-1,[79])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C73

namespace C74
def rel : Relation := Relation.fan (2,3,5) 7
def clause : Clause := [[(1,[235]), (-1,[237]), (-1,[357]), (-1,[257])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C74

namespace C75
def rel : Relation := Relation.fan (2,3,1) 6
def clause : Clause := [[(1,[123]), (-1,[236]), (-1,[136]), (-1,[126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C75

namespace C76
def rel : Relation := Relation.fan (2,3,9) 7
def clause : Clause := [[(1,[239]), (-1,[237]), (-1,[379]), (-1,[279])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C76

namespace C77
def rel : Relation := Relation.fan (2,4,5) 7
def clause : Clause := [[(1,[245]), (-1,[247]), (-1,[457]), (-1,[257])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C77

namespace C78
def rel : Relation := Relation.fan (2,4,9) 7
def clause : Clause := [[(1,[249]), (-1,[247]), (-1,[479]), (-1,[279])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C78

namespace C79
def rel : Relation := Relation.fan (2,5,8) 7
def clause : Clause := [[(1,[258]), (-1,[257]), (-1,[578]), (-1,[278])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C79

namespace C80
def rel : Relation := Relation.fan (2,1,9) 6
def clause : Clause := [[(1,[129]), (-1,[126]), (-1,[169]), (-1,[269])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C80

namespace C81
def rel : Relation := Relation.fan (4,5,6) 7
def clause : Clause := [[(1,[456]), (-1,[457]), (-1,[567]), (-1,[467])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C81

namespace C82
def rel : Relation := Relation.fan (5,6,8) 7
def clause : Clause := [[(1,[568]), (-1,[567]), (-1,[678]), (-1,[578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C82

namespace C83
def rel : Relation := Relation.plucker ⟨0,3,1,8,9⟩
def clause : Clause := [[(-1,[13, 89]), (-1,[38, 19]), (1,[39, 18])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C83

namespace C84
def rel : Relation := Relation.plucker ⟨2,3,1,6,9⟩
def clause : Clause := [[(-1,[123, 269]), (1,[236, 129]), (-1,[239, 126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C84

namespace C85
def rel : Relation := Relation.plucker ⟨4,2,1,6,7⟩
def clause : Clause := [[(-1,[124, 467]), (-1,[246, 147]), (1,[247, 146])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C85

namespace C86
def rel : Relation := Relation.six 0 3 2 5 6 9
def clause : Clause := [[(1,[256, 39]), (-1,[569, 23]), (-1,[269, 35]), (-1,[259, 36])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C86

namespace C87
def rel : Relation := Relation.six 0 3 2 5 8 9
def clause : Clause := [[(-1,[258, 39]), (-1,[589, 23]), (1,[289, 35]), (-1,[259, 38])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C87

namespace C88
def rel : Relation := Relation.six 0 4 2 3 5 7
def clause : Clause := [[(-1,[235, 47]), (-1,[357, 24]), (-1,[257, 34]), (1,[237, 45])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C88

namespace C89
def rel : Relation := Relation.six 0 8 2 5 1 6
def clause : Clause := [[(-1,[125, 68]), (1,[156, 28]), (-1,[126, 58]), (-1,[256, 18])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C89

namespace C90
def rel : Relation := Relation.six 0 8 2 1 6 7
def clause : Clause := [[(-1,[126, 78]), (1,[167, 28]), (-1,[267, 18]), (-1,[127, 68])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C90

namespace C91
def rel : Relation := Relation.six 2 5 0 4 1 7
def clause : Clause := [[(-1,[14, 257]), (-1,[147, 25]), (1,[17, 245]), (-1,[47, 125])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C91

namespace C92
def rel : Relation := Relation.six 2 1 0 4 6 8
def clause : Clause := [[(1,[46, 128]), (-1,[468, 12]), (-1,[68, 124]), (-1,[48, 126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C92

namespace C93
def rel : Relation := Relation.six 2 6 0 3 7 8
def clause : Clause := [[(1,[37, 268]), (-1,[378, 26]), (-1,[78, 236]), (-1,[38, 267])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C93

namespace C94
def rel : Relation := Relation.six 2 7 4 5 1 9
def clause : Clause := [[(1,[145, 279]), (-1,[159, 247]), (-1,[149, 257]), (-1,[459, 127])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C94

namespace C95
def rel : Relation := Relation.six 2 9 0 3 4 6
def clause : Clause := [[(-1,[34, 269]), (1,[346, 29]), (-1,[46, 239]), (-1,[36, 249])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C95

namespace C96
def rel : Relation := Relation.six 2 9 0 3 6 8
def clause : Clause := [[(-1,[36, 289]), (1,[368, 29]), (-1,[68, 239]), (-1,[38, 269])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C96

namespace C97
def rel : Relation := Relation.six 3 9 0 5 6 7
def clause : Clause := [[(-1,[56, 379]), (-1,[567, 39]), (-1,[67, 359]), (1,[57, 369])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C97

namespace C98
def rel : Relation := Relation.six 5 6 3 4 7 9
def clause : Clause := [[(-1,[347, 569]), (1,[479, 356]), (-1,[379, 456]), (-1,[349, 567])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C98

namespace C99
def rel : Relation := Relation.six 7 9 0 3 5 8
def clause : Clause := [[(1,[35, 789]), (-1,[358, 79]), (-1,[58, 379]), (-1,[38, 579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C99

namespace C100
def rel : Relation := Relation.affine (0,3,4,6)
def clause : Clause := [[(1,[34]), (-1,[46]), (-1,[36]), (-1,[346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C100

namespace C101
def rel : Relation := Relation.affine (0,4,1,7)
def clause : Clause := [[(1,[14]), (-1,[17]), (-1,[47]), (-1,[147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C101

namespace C102
def rel : Relation := Relation.affine (2,3,1,6)
def clause : Clause := [[(1,[123]), (-1,[126]), (-1,[236]), (-1,[136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C102

namespace C103
def rel : Relation := Relation.affine (2,3,6,9)
def clause : Clause := [[(1,[236]), (-1,[269]), (-1,[239]), (1,[369])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C103

namespace C104
def rel : Relation := Relation.affine (2,5,1,6)
def clause : Clause := [[(1,[125]), (-1,[126]), (-1,[256]), (-1,[156])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C104

namespace C105
def rel : Relation := Relation.affine (4,1,6,7)
def clause : Clause := [[(1,[146]), (-1,[467]), (-1,[147]), (-1,[167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C105

namespace C106
def rel : Relation := Relation.supportPent (0,7,4,8,3) false
def clause : Clause := [(rel.index facts true).getD []]
end C106

namespace C107
def rel : Relation := Relation.supportPent (2,3,8,4,5) true
def clause : Clause := [(rel.index facts true).getD []]
end C107

namespace C108
def rel : Relation := Relation.supportPent (5,4,8,3,6) false
def clause : Clause := [(rel.index facts true).getD []]
end C108

namespace C109
def terms : SignedPoly := [(1,[]),(-1,[(1,3,4)]),(-1,[(1,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C109

namespace C110
def rel : Relation := Relation.fan (0,4,5) 7
def clause : Clause := [[(1,[45]), (-1,[47]), (-1,[457]), (-1,[57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C110

namespace C111
def rel : Relation := Relation.fan (2,8,9) 7
def clause : Clause := [[(1,[289]), (-1,[278]), (-1,[789]), (-1,[279])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C111

namespace C112
def rel : Relation := Relation.plucker ⟨4,2,3,1,8⟩
def clause : Clause := [[(-1,[234, 148]), (-1,[124, 348]), (1,[248, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C112

namespace C113
def rel : Relation := Relation.plucker ⟨5,0,3,4,8⟩
def clause : Clause := [[(-1,[35, 458]), (-1,[45, 358]), (1,[58, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C113

namespace C114
def rel : Relation := Relation.plucker ⟨7,0,2,3,5⟩
def clause : Clause := [[(-1,[27, 357]), (-1,[37, 257]), (1,[57, 237])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C114

namespace C115
def rel : Relation := Relation.plucker ⟨7,0,3,5,9⟩
def clause : Clause := [[(-1,[37, 579]), (-1,[57, 379]), (1,[79, 357])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C115

namespace C116
def rel : Relation := Relation.plucker ⟨9,2,4,5,1⟩
def clause : Clause := [[(-1,[249, 159]), (1,[259, 149]), (-1,[129, 459])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C116

namespace C117
def rel : Relation := Relation.six 5 6 3 7 8 9
def clause : Clause := [[(-1,[378, 569]), (1,[789, 356]), (-1,[389, 567]), (-1,[379, 568])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C117

namespace C118
def rel : Relation := Relation.six 7 8 0 2 3 9
def clause : Clause := [[(-1,[23, 789]), (-1,[239, 78]), (1,[39, 278]), (-1,[29, 378])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C118

namespace C119
def rel : Relation := Relation.six 7 9 3 4 5 6
def clause : Clause := [[(-1,[345, 679]), (-1,[456, 379]), (1,[356, 479]), (-1,[346, 579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C119

namespace C120
def rel : Relation := Relation.supportPent (2,8,4,7,0) true
def clause : Clause := [(rel.index facts true).getD []]
end C120

namespace C121
def rel : Relation := Relation.supportPent (9,6,2,7,5) true
def clause : Clause := [(rel.index facts true).getD []]
end C121

namespace C122
def rel : Relation := Relation.fan (3,5,6) 7
def clause : Clause := [[(1,[356]), (-1,[357]), (-1,[567]), (-1,[367])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C122

namespace C123
def rel : Relation := Relation.fan (4,6,9) 7
def clause : Clause := [[(1,[469]), (-1,[467]), (-1,[679]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C123

namespace C124
def rel : Relation := Relation.plucker ⟨6,0,3,5,8⟩
def clause : Clause := [[(-1,[36, 568]), (1,[56, 368]), (-1,[68, 356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C124

namespace C125
def rel : Relation := Relation.plucker ⟨7,0,2,3,9⟩
def clause : Clause := [[(-1,[27, 379]), (-1,[37, 279]), (1,[79, 237])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C125

namespace C126
def rel : Relation := Relation.plucker ⟨9,4,5,1,6⟩
def clause : Clause := [[(-1,[459, 169]), (1,[149, 569]), (-1,[469, 159])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C126

namespace C127
def rel : Relation := Relation.six 3 7 0 4 5 8
def clause : Clause := [[(-1,[45, 378]), (-1,[458, 37]), (1,[58, 347]), (-1,[48, 357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C127

namespace C128
def rel : Relation := Relation.six 4 7 0 2 5 8
def clause : Clause := [[(-1,[25, 478]), (-1,[258, 47]), (1,[58, 247]), (-1,[28, 457])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C128

namespace C129
def rel : Relation := Relation.fan (0,3,5) 6
def clause : Clause := [[(1,[35]), (-1,[36]), (-1,[356]), (-1,[56])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C129

namespace C130
def rel : Relation := Relation.fan (0,4,9) 7
def clause : Clause := [[(1,[49]), (-1,[47]), (-1,[479]), (-1,[79])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C130

namespace C131
def rel : Relation := Relation.plucker ⟨3,0,5,8,9⟩
def clause : Clause := [[(1,[35, 389]), (-1,[38, 359]), (-1,[39, 358])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C131

namespace C132
def rel : Relation := Relation.plucker ⟨7,3,5,6,8⟩
def clause : Clause := [[(-1,[357, 678]), (1,[367, 578]), (-1,[378, 567])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C132

namespace C133
def rel : Relation := Relation.plucker ⟨9,0,4,5,1⟩
def clause : Clause := [[(-1,[49, 159]), (1,[59, 149]), (-1,[19, 459])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C133

namespace C134
def rel : Relation := Relation.six 3 5 0 2 4 7
def clause : Clause := [[(-1,[24, 357]), (1,[247, 35]), (-1,[47, 235]), (-1,[27, 345])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C134

namespace C135
def rel : Relation := Relation.six 6 7 4 5 1 9
def clause : Clause := [[(1,[145, 679]), (-1,[159, 467]), (-1,[149, 567]), (-1,[459, 167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C135

namespace C136
def rel : Relation := Relation.affine (0,2,5,6)
def clause : Clause := [[(1,[25]), (-1,[56]), (-1,[26]), (-1,[256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C136

namespace C137
def rel : Relation := Relation.affine (0,3,4,7)
def clause : Clause := [[(-1,[34]), (-1,[47]), (1,[37]), (1,[347])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C137

namespace C138
def rel : Relation := Relation.plucker ⟨6,0,3,4,5⟩
def clause : Clause := [[(-1,[36, 456]), (-1,[46, 356]), (1,[56, 346])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C138

namespace C139
def rel : Relation := Relation.six 5 6 0 3 7 9
def clause : Clause := [[(-1,[37, 569]), (-1,[379, 56]), (1,[79, 356]), (-1,[39, 567])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C139

namespace C140
def rel : Relation := Relation.six 7 8 2 3 6 9
def clause : Clause := [[(-1,[236, 789]), (1,[369, 278]), (-1,[269, 378]), (-1,[239, 678])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C140

namespace C141
def rel : Relation := Relation.fan (3,6,9) 7
def clause : Clause := [[(1,[369]), (-1,[367]), (-1,[679]), (-1,[379])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C141

namespace C142
def rel : Relation := Relation.fan (4,1,6) 7
def clause : Clause := [[(1,[146]), (-1,[147]), (-1,[167]), (-1,[467])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C142

namespace C143
def rel : Relation := Relation.fan (6,8,9) 7
def clause : Clause := [[(1,[689]), (-1,[678]), (-1,[789]), (-1,[679])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C143

namespace C144
def rel : Relation := Relation.plucker ⟨0,3,1,6,7⟩
def clause : Clause := [[(-1,[13, 67]), (-1,[36, 17]), (1,[37, 16])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C144

namespace C145
def rel : Relation := Relation.plucker ⟨5,4,6,8,9⟩
def clause : Clause := [[(1,[456, 589]), (-1,[458, 569]), (-1,[459, 568])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C145

namespace C146
def rel : Relation := Relation.plucker ⟨7,3,6,8,9⟩
def clause : Clause := [[(1,[367, 789]), (-1,[378, 679]), (-1,[379, 678])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C146

namespace C147
def rel : Relation := Relation.six 2 5 0 4 7 8
def clause : Clause := [[(-1,[47, 258]), (-1,[478, 25]), (1,[78, 245]), (-1,[48, 257])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C147

namespace C148
def rel : Relation := Relation.six 2 5 4 1 6 7
def clause : Clause := [[(-1,[146, 257]), (1,[167, 245]), (-1,[467, 125]), (-1,[147, 256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C148

namespace C149
def rel : Relation := Relation.affine (0,3,5,6)
def clause : Clause := [[(1,[35]), (-1,[56]), (-1,[36]), (-1,[356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C149

namespace C150
def rel : Relation := Relation.affine (0,3,1,6)
def clause : Clause := [[(1,[13]), (-1,[16]), (-1,[36]), (-1,[136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C150

namespace C151
def rel : Relation := Relation.fan (0,3,1) 6
def clause : Clause := [[(1,[13]), (-1,[36]), (-1,[136]), (-1,[16])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C151

namespace C152
def rel : Relation := Relation.plucker ⟨0,3,1,7,8⟩
def clause : Clause := [[(-1,[13, 78]), (1,[37, 18]), (-1,[38, 17])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C152

namespace C153
def rel : Relation := Relation.plucker ⟨5,0,3,6,7⟩
def clause : Clause := [[(-1,[35, 567]), (-1,[56, 357]), (1,[57, 356])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C153

namespace C154
def rel : Relation := Relation.plucker ⟨6,0,4,5,8⟩
def clause : Clause := [[(1,[46, 568]), (-1,[56, 468]), (-1,[68, 456])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C154

namespace C155
def rel : Relation := Relation.plucker ⟨7,0,3,6,9⟩
def clause : Clause := [[(-1,[37, 679]), (-1,[67, 379]), (1,[79, 367])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C155

namespace C156
def rel : Relation := Relation.six 0 3 2 5 1 9
def clause : Clause := [[(1,[125, 39]), (-1,[159, 23]), (-1,[129, 35]), (-1,[259, 13])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C156

namespace C157
def rel : Relation := Relation.six 3 6 0 4 5 8
def clause : Clause := [[(-1,[45, 368]), (-1,[458, 36]), (1,[58, 346]), (-1,[48, 356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C157

namespace C158
def rel : Relation := Relation.six 4 5 3 6 7 9
def clause : Clause := [[(-1,[367, 459]), (-1,[679, 345]), (-1,[379, 456]), (1,[369, 457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C158

namespace C159
def rel : Relation := Relation.affine (3,5,7,8)
def clause : Clause := [[(1,[357]), (-1,[378]), (1,[358]), (-1,[578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C159

namespace C160
def terms : SignedPoly := [(1,[]),(-1,[(1,3,5)]),(-1,[(3,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C160

namespace C161
def rel : Relation := Relation.fan (0,3,7) 6
def clause : Clause := [[(1,[37]), (-1,[36]), (-1,[367]), (-1,[67])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C161

namespace C162
def rel : Relation := Relation.plucker ⟨0,3,4,7,8⟩
def clause : Clause := [[(1,[34, 78]), (-1,[37, 48]), (-1,[38, 47])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C162

namespace C163
def rel : Relation := Relation.plucker ⟨4,0,3,5,8⟩
def clause : Clause := [[(-1,[34, 458]), (-1,[45, 348]), (1,[48, 345])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C163

namespace C164
def rel : Relation := Relation.plucker ⟨5,0,3,1,9⟩
def clause : Clause := [[(-1,[35, 159]), (-1,[15, 359]), (1,[59, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C164

namespace C165
def rel : Relation := Relation.plucker ⟨6,2,5,7,9⟩
def clause : Clause := [[(1,[256, 679]), (-1,[267, 569]), (-1,[269, 567])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C165

namespace C166
def rel : Relation := Relation.plucker ⟨6,3,4,5,8⟩
def clause : Clause := [[(1,[346, 568]), (-1,[356, 468]), (-1,[368, 456])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C166

namespace C167
def rel : Relation := Relation.plucker ⟨7,0,2,5,9⟩
def clause : Clause := [[(-1,[27, 579]), (1,[57, 279]), (-1,[79, 257])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C167

namespace C168
def rel : Relation := Relation.plucker ⟨7,0,3,4,8⟩
def clause : Clause := [[(-1,[37, 478]), (-1,[47, 378]), (1,[78, 347])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C168

namespace C169
def rel : Relation := Relation.plucker ⟨7,0,3,5,6⟩
def clause : Clause := [[(-1,[37, 567]), (1,[57, 367]), (-1,[67, 357])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C169

namespace C170
def rel : Relation := Relation.plucker ⟨7,2,3,6,8⟩
def clause : Clause := [[(-1,[237, 678]), (-1,[267, 378]), (1,[278, 367])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C170

namespace C171
def rel : Relation := Relation.plucker ⟨7,3,4,6,9⟩
def clause : Clause := [[(-1,[347, 679]), (1,[367, 479]), (-1,[379, 467])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C171

namespace C172
def rel : Relation := Relation.plucker ⟨9,0,2,4,7⟩
def clause : Clause := [[(-1,[29, 479]), (-1,[49, 279]), (1,[79, 249])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C172

namespace C173
def rel : Relation := Relation.six 0 9 2 3 5 7
def clause : Clause := [[(1,[235, 79]), (-1,[357, 29]), (-1,[257, 39]), (-1,[237, 59])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C173

namespace C174
def rel : Relation := Relation.six 0 9 2 5 7 8
def clause : Clause := [[(-1,[257, 89]), (-1,[578, 29]), (-1,[278, 59]), (1,[258, 79])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C174

namespace C175
def rel : Relation := Relation.six 2 5 0 3 6 7
def clause : Clause := [[(-1,[36, 257]), (1,[367, 25]), (-1,[67, 235]), (-1,[37, 256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C175

namespace C176
def rel : Relation := Relation.six 2 5 3 4 6 7
def clause : Clause := [[(-1,[346, 257]), (-1,[467, 235]), (1,[367, 245]), (-1,[347, 256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C176

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause, C63.clause, C64.clause, C65.clause, C66.clause, C67.clause, C68.clause, C69.clause, C70.clause, C71.clause, C72.clause, C73.clause, C74.clause, C75.clause, C76.clause, C77.clause, C78.clause, C79.clause, C80.clause, C81.clause, C82.clause, C83.clause, C84.clause, C85.clause, C86.clause, C87.clause, C88.clause, C89.clause, C90.clause, C91.clause, C92.clause, C93.clause, C94.clause, C95.clause, C96.clause, C97.clause, C98.clause, C99.clause, C100.clause, C101.clause, C102.clause, C103.clause, C104.clause, C105.clause, C106.clause, C107.clause, C108.clause, C109.clause, C110.clause, C111.clause, C112.clause, C113.clause, C114.clause, C115.clause, C116.clause, C117.clause, C118.clause, C119.clause, C120.clause, C121.clause, C122.clause, C123.clause, C124.clause, C125.clause, C126.clause, C127.clause, C128.clause, C129.clause, C130.clause, C131.clause, C132.clause, C133.clause, C134.clause, C135.clause, C136.clause, C137.clause, C138.clause, C139.clause, C140.clause, C141.clause, C142.clause, C143.clause, C144.clause, C145.clause, C146.clause, C147.clause, C148.clause, C149.clause, C150.clause, C151.clause, C152.clause, C153.clause, C154.clause, C155.clause, C156.clause, C157.clause, C158.clause, C159.clause, C160.clause, C161.clause, C162.clause, C163.clause, C164.clause, C165.clause, C166.clause, C167.clause, C168.clause, C169.clause, C170.clause, C171.clause, C172.clause, C173.clause, C174.clause, C175.clause, C176.clause]
theorem clauses_hold (p : MixedSigns.AB_EF.RegionalPlacement .good a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel true (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel true (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel true (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel false (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel true (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel false (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel false (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel true (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel false (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel true (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel true (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel true (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel false (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel false (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel false (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel true (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel true (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel true (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel false (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel false (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel false (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel true (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel true (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel true (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel false (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel false (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel true (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel false (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel true (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel true (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel true (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel false (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel false (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel true (by decide) (by decide +kernel)),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel false (by decide) (by decide +kernel)),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel false (by decide) (by decide +kernel)),
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel false (by decide) (by decide +kernel)),
    (by rw [← C37.index_eq]; exact equation_clause hs C37.rel true (by decide) (by decide +kernel)),
    (by rw [← C38.index_eq]; exact equation_clause hs C38.rel true (by decide) (by decide +kernel)),
    (by rw [← C39.index_eq]; exact equation_clause hs C39.rel true (by decide) (by decide +kernel)),
    (by rw [← C40.index_eq]; exact equation_clause hs C40.rel true (by decide) (by decide +kernel)),
    (by rw [← C41.index_eq]; exact equation_clause hs C41.rel true (by decide) (by decide +kernel)),
    (by rw [← C42.index_eq]; exact equation_clause hs C42.rel false (by decide) (by decide +kernel)),
    (by rw [← C43.index_eq]; exact equation_clause hs C43.rel false (by decide) (by decide +kernel)),
    (by rw [← C44.index_eq]; exact equation_clause hs C44.rel false (by decide) (by decide +kernel)),
    (by rw [← C45.index_eq]; exact equation_clause hs C45.rel false (by decide) (by decide +kernel)),
    (by rw [← C46.index_eq]; exact equation_clause hs C46.rel false (by decide) (by decide +kernel)),
    (by rw [← C47.index_eq]; exact equation_clause hs C47.rel true (by decide) (by decide +kernel)),
    (by rw [← C48.index_eq]; exact equation_clause hs C48.rel true (by decide) (by decide +kernel)),
    (by rw [← C49.index_eq]; exact equation_clause hs C49.rel true (by decide) (by decide +kernel)),
    (by rw [← C50.index_eq]; exact equation_clause hs C50.rel true (by decide) (by decide +kernel)),
    (by rw [← C51.index_eq]; exact equation_clause hs C51.rel false (by decide) (by decide +kernel)),
    (by rw [← C52.index_eq]; exact equation_clause hs C52.rel false (by decide) (by decide +kernel)),
    (by rw [← C53.index_eq]; exact equation_clause hs C53.rel true (by decide) (by decide +kernel)),
    (by rw [← C54.index_eq]; exact equation_clause hs C54.rel true (by decide) (by decide +kernel)),
    (by rw [← C55.index_eq]; exact equation_clause hs C55.rel true (by decide) (by decide +kernel)),
    (by rw [← C56.index_eq]; exact equation_clause hs C56.rel true (by decide) (by decide +kernel)),
    (by rw [← C57.index_eq]; exact equation_clause hs C57.rel true (by decide) (by decide +kernel)),
    (by rw [← C58.index_eq]; exact equation_clause hs C58.rel true (by decide) (by decide +kernel)),
    (by rw [← C59.index_eq]; exact equation_clause hs C59.rel true (by decide) (by decide +kernel)),
    (by rw [← C60.index_eq]; exact equation_clause hs C60.rel true (by decide) (by decide +kernel)),
    (by rw [← C61.index_eq]; exact equation_clause hs C61.rel true (by decide) (by decide +kernel)),
    (by rw [← C62.index_eq]; exact equation_clause hs C62.rel false (by decide) (by decide +kernel)),
    (by rw [← C63.index_eq]; exact equation_clause hs C63.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (0,7,4,8,2) false (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (3,8,4,7,0) true (by decide +kernel) (by decide +kernel),
    (by rw [← C66.index_eq]; exact equation_clause hs C66.rel true (by decide) (by decide +kernel)),
    (by rw [← C67.index_eq]; exact equation_clause hs C67.rel true (by decide) (by decide +kernel)),
    (by rw [← C68.index_eq]; exact equation_clause hs C68.rel true (by decide) (by decide +kernel)),
    (by rw [← C69.index_eq]; exact equation_clause hs C69.rel true (by decide) (by decide +kernel)),
    (by rw [← C70.index_eq]; exact equation_clause hs C70.rel true (by decide) (by decide +kernel)),
    (by rw [← C71.index_eq]; exact equation_clause hs C71.rel true (by decide) (by decide +kernel)),
    (by rw [← C72.index_eq]; exact equation_clause hs C72.rel false (by decide) (by decide +kernel)),
    (by rw [← C73.index_eq]; exact equation_clause hs C73.rel true (by decide) (by decide +kernel)),
    (by rw [← C74.index_eq]; exact equation_clause hs C74.rel true (by decide) (by decide +kernel)),
    (by rw [← C75.index_eq]; exact equation_clause hs C75.rel true (by decide) (by decide +kernel)),
    (by rw [← C76.index_eq]; exact equation_clause hs C76.rel true (by decide) (by decide +kernel)),
    (by rw [← C77.index_eq]; exact equation_clause hs C77.rel true (by decide) (by decide +kernel)),
    (by rw [← C78.index_eq]; exact equation_clause hs C78.rel true (by decide) (by decide +kernel)),
    (by rw [← C79.index_eq]; exact equation_clause hs C79.rel false (by decide) (by decide +kernel)),
    (by rw [← C80.index_eq]; exact equation_clause hs C80.rel false (by decide) (by decide +kernel)),
    (by rw [← C81.index_eq]; exact equation_clause hs C81.rel true (by decide) (by decide +kernel)),
    (by rw [← C82.index_eq]; exact equation_clause hs C82.rel true (by decide) (by decide +kernel)),
    (by rw [← C83.index_eq]; exact equation_clause hs C83.rel false (by decide) (by decide +kernel)),
    (by rw [← C84.index_eq]; exact equation_clause hs C84.rel true (by decide) (by decide +kernel)),
    (by rw [← C85.index_eq]; exact equation_clause hs C85.rel false (by decide) (by decide +kernel)),
    (by rw [← C86.index_eq]; exact equation_clause hs C86.rel true (by decide) (by decide +kernel)),
    (by rw [← C87.index_eq]; exact equation_clause hs C87.rel true (by decide) (by decide +kernel)),
    (by rw [← C88.index_eq]; exact equation_clause hs C88.rel false (by decide) (by decide +kernel)),
    (by rw [← C89.index_eq]; exact equation_clause hs C89.rel true (by decide) (by decide +kernel)),
    (by rw [← C90.index_eq]; exact equation_clause hs C90.rel true (by decide) (by decide +kernel)),
    (by rw [← C91.index_eq]; exact equation_clause hs C91.rel true (by decide) (by decide +kernel)),
    (by rw [← C92.index_eq]; exact equation_clause hs C92.rel true (by decide) (by decide +kernel)),
    (by rw [← C93.index_eq]; exact equation_clause hs C93.rel false (by decide) (by decide +kernel)),
    (by rw [← C94.index_eq]; exact equation_clause hs C94.rel true (by decide) (by decide +kernel)),
    (by rw [← C95.index_eq]; exact equation_clause hs C95.rel false (by decide) (by decide +kernel)),
    (by rw [← C96.index_eq]; exact equation_clause hs C96.rel true (by decide) (by decide +kernel)),
    (by rw [← C97.index_eq]; exact equation_clause hs C97.rel true (by decide) (by decide +kernel)),
    (by rw [← C98.index_eq]; exact equation_clause hs C98.rel true (by decide) (by decide +kernel)),
    (by rw [← C99.index_eq]; exact equation_clause hs C99.rel false (by decide) (by decide +kernel)),
    (by rw [← C100.index_eq]; exact equation_clause hs C100.rel true (by decide) (by decide +kernel)),
    (by rw [← C101.index_eq]; exact equation_clause hs C101.rel true (by decide) (by decide +kernel)),
    (by rw [← C102.index_eq]; exact equation_clause hs C102.rel true (by decide) (by decide +kernel)),
    (by rw [← C103.index_eq]; exact equation_clause hs C103.rel true (by decide) (by decide +kernel)),
    (by rw [← C104.index_eq]; exact equation_clause hs C104.rel true (by decide) (by decide +kernel)),
    (by rw [← C105.index_eq]; exact equation_clause hs C105.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (0,7,4,8,3) false (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (2,3,8,4,5) true (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (5,4,8,3,6) false (by decide +kernel) (by decide +kernel),
    signed_clause hs C109.terms (by
      have h := p.upper_area.1
      norm_num [C109.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    (by rw [← C110.index_eq]; exact equation_clause hs C110.rel true (by decide) (by decide +kernel)),
    (by rw [← C111.index_eq]; exact equation_clause hs C111.rel true (by decide) (by decide +kernel)),
    (by rw [← C112.index_eq]; exact equation_clause hs C112.rel false (by decide) (by decide +kernel)),
    (by rw [← C113.index_eq]; exact equation_clause hs C113.rel true (by decide) (by decide +kernel)),
    (by rw [← C114.index_eq]; exact equation_clause hs C114.rel false (by decide) (by decide +kernel)),
    (by rw [← C115.index_eq]; exact equation_clause hs C115.rel false (by decide) (by decide +kernel)),
    (by rw [← C116.index_eq]; exact equation_clause hs C116.rel true (by decide) (by decide +kernel)),
    (by rw [← C117.index_eq]; exact equation_clause hs C117.rel false (by decide) (by decide +kernel)),
    (by rw [← C118.index_eq]; exact equation_clause hs C118.rel false (by decide) (by decide +kernel)),
    (by rw [← C119.index_eq]; exact equation_clause hs C119.rel false (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (2,8,4,7,0) true (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (9,6,2,7,5) true (by decide +kernel) (by decide +kernel),
    (by rw [← C122.index_eq]; exact equation_clause hs C122.rel true (by decide) (by decide +kernel)),
    (by rw [← C123.index_eq]; exact equation_clause hs C123.rel false (by decide) (by decide +kernel)),
    (by rw [← C124.index_eq]; exact equation_clause hs C124.rel true (by decide) (by decide +kernel)),
    (by rw [← C125.index_eq]; exact equation_clause hs C125.rel false (by decide) (by decide +kernel)),
    (by rw [← C126.index_eq]; exact equation_clause hs C126.rel false (by decide) (by decide +kernel)),
    (by rw [← C127.index_eq]; exact equation_clause hs C127.rel true (by decide) (by decide +kernel)),
    (by rw [← C128.index_eq]; exact equation_clause hs C128.rel false (by decide) (by decide +kernel)),
    (by rw [← C129.index_eq]; exact equation_clause hs C129.rel true (by decide) (by decide +kernel)),
    (by rw [← C130.index_eq]; exact equation_clause hs C130.rel true (by decide) (by decide +kernel)),
    (by rw [← C131.index_eq]; exact equation_clause hs C131.rel false (by decide) (by decide +kernel)),
    (by rw [← C132.index_eq]; exact equation_clause hs C132.rel false (by decide) (by decide +kernel)),
    (by rw [← C133.index_eq]; exact equation_clause hs C133.rel true (by decide) (by decide +kernel)),
    (by rw [← C134.index_eq]; exact equation_clause hs C134.rel false (by decide) (by decide +kernel)),
    (by rw [← C135.index_eq]; exact equation_clause hs C135.rel true (by decide) (by decide +kernel)),
    (by rw [← C136.index_eq]; exact equation_clause hs C136.rel true (by decide) (by decide +kernel)),
    (by rw [← C137.index_eq]; exact equation_clause hs C137.rel false (by decide) (by decide +kernel)),
    (by rw [← C138.index_eq]; exact equation_clause hs C138.rel false (by decide) (by decide +kernel)),
    (by rw [← C139.index_eq]; exact equation_clause hs C139.rel true (by decide) (by decide +kernel)),
    (by rw [← C140.index_eq]; exact equation_clause hs C140.rel false (by decide) (by decide +kernel)),
    (by rw [← C141.index_eq]; exact equation_clause hs C141.rel false (by decide) (by decide +kernel)),
    (by rw [← C142.index_eq]; exact equation_clause hs C142.rel true (by decide) (by decide +kernel)),
    (by rw [← C143.index_eq]; exact equation_clause hs C143.rel true (by decide) (by decide +kernel)),
    (by rw [← C144.index_eq]; exact equation_clause hs C144.rel false (by decide) (by decide +kernel)),
    (by rw [← C145.index_eq]; exact equation_clause hs C145.rel true (by decide) (by decide +kernel)),
    (by rw [← C146.index_eq]; exact equation_clause hs C146.rel false (by decide) (by decide +kernel)),
    (by rw [← C147.index_eq]; exact equation_clause hs C147.rel true (by decide) (by decide +kernel)),
    (by rw [← C148.index_eq]; exact equation_clause hs C148.rel true (by decide) (by decide +kernel)),
    (by rw [← C149.index_eq]; exact equation_clause hs C149.rel true (by decide) (by decide +kernel)),
    (by rw [← C150.index_eq]; exact equation_clause hs C150.rel true (by decide) (by decide +kernel)),
    (by rw [← C151.index_eq]; exact equation_clause hs C151.rel true (by decide) (by decide +kernel)),
    (by rw [← C152.index_eq]; exact equation_clause hs C152.rel true (by decide) (by decide +kernel)),
    (by rw [← C153.index_eq]; exact equation_clause hs C153.rel false (by decide) (by decide +kernel)),
    (by rw [← C154.index_eq]; exact equation_clause hs C154.rel true (by decide) (by decide +kernel)),
    (by rw [← C155.index_eq]; exact equation_clause hs C155.rel true (by decide) (by decide +kernel)),
    (by rw [← C156.index_eq]; exact equation_clause hs C156.rel true (by decide) (by decide +kernel)),
    (by rw [← C157.index_eq]; exact equation_clause hs C157.rel true (by decide) (by decide +kernel)),
    (by rw [← C158.index_eq]; exact equation_clause hs C158.rel true (by decide) (by decide +kernel)),
    (by rw [← C159.index_eq]; exact equation_clause hs C159.rel true (by decide) (by decide +kernel)),
    signed_clause hs C160.terms (by
      have h := p.upper_area.2
      norm_num [C160.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    (by rw [← C161.index_eq]; exact equation_clause hs C161.rel true (by decide) (by decide +kernel)),
    (by rw [← C162.index_eq]; exact equation_clause hs C162.rel false (by decide) (by decide +kernel)),
    (by rw [← C163.index_eq]; exact equation_clause hs C163.rel false (by decide) (by decide +kernel)),
    (by rw [← C164.index_eq]; exact equation_clause hs C164.rel true (by decide) (by decide +kernel)),
    (by rw [← C165.index_eq]; exact equation_clause hs C165.rel true (by decide) (by decide +kernel)),
    (by rw [← C166.index_eq]; exact equation_clause hs C166.rel false (by decide) (by decide +kernel)),
    (by rw [← C167.index_eq]; exact equation_clause hs C167.rel false (by decide) (by decide +kernel)),
    (by rw [← C168.index_eq]; exact equation_clause hs C168.rel true (by decide) (by decide +kernel)),
    (by rw [← C169.index_eq]; exact equation_clause hs C169.rel false (by decide) (by decide +kernel)),
    (by rw [← C170.index_eq]; exact equation_clause hs C170.rel false (by decide) (by decide +kernel)),
    (by rw [← C171.index_eq]; exact equation_clause hs C171.rel true (by decide) (by decide +kernel)),
    (by rw [← C172.index_eq]; exact equation_clause hs C172.rel true (by decide) (by decide +kernel)),
    (by rw [← C173.index_eq]; exact equation_clause hs C173.rel false (by decide) (by decide +kernel)),
    (by rw [← C174.index_eq]; exact equation_clause hs C174.rel false (by decide) (by decide +kernel)),
    (by rw [← C175.index_eq]; exact equation_clause hs C175.rel true (by decide) (by decide +kernel)),
    (by rw [← C176.index_eq]; exact equation_clause hs C176.rel true (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [23, 92, 57], ⟨69, false, (1807/5000)⟩⟩, ⟨.polynomial 1, [20, 87, 74], ⟨368, false, (364857/1000000)⟩⟩, ⟨.polynomial 2, [65, 63, 39], ⟨125, true, (40423/125000)⟩⟩, ⟨.polynomial 3, [96, 82, 93, 84, 29], ⟨18, true, (2104/15625)⟩⟩, ⟨.polynomial 4, [92, 79, 91, 81, 22], ⟨15, true, (111603/1000000)⟩⟩, ⟨.polynomial 5, [93, 78, 91, 83, 24], ⟨56, true, (167853/1000000)⟩⟩, ⟨.polynomial 6, [92, 78, 89, 79, 25], ⟨69, true, (164269/1000000)⟩⟩, ⟨.polynomial 7, [100, 72, 97, 73, 33], ⟨128, true, (314923/1000000)⟩⟩]
def state0 : List Endpoint := [⟨128, true, (314923/1000000)⟩, ⟨69, true, (164269/1000000)⟩, ⟨56, true, (167853/1000000)⟩, ⟨15, true, (111603/1000000)⟩, ⟨18, true, (2104/15625)⟩, ⟨125, true, (40423/125000)⟩, ⟨368, false, (364857/1000000)⟩, ⟨69, false, (1807/5000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [79, 73, 77, 74, 16], ⟨234, true, (54257/500000)⟩⟩, ⟨.polynomial 9, [75, 66, 73, 70, 16], ⟨246, true, (158931/1000000)⟩⟩, ⟨.polynomial 10, [71, 66, 2, 67, 17], ⟨268, true, (24253/250000)⟩⟩, ⟨.polynomial 11, [99, 64, 95, 66, 33], ⟨358, true, (34519/250000)⟩⟩, ⟨.polynomial 12, [96, 64, 95, 65, 34], ⟨389, true, (16587/100000)⟩⟩, ⟨.polynomial 13, [101, 58, 98, 63, 31], ⟨357, true, (111603/1000000)⟩⟩, ⟨.polynomial 14, [80, 57, 79, 58, 25], ⟨148, true, (112449/1000000)⟩⟩, ⟨.polynomial 15, [109, 1, 103, 77, 29], ⟨57, true, (13283/100000)⟩⟩]
def state1 : List Endpoint := [⟨57, true, (13283/100000)⟩, ⟨148, true, (112449/1000000)⟩, ⟨357, true, (111603/1000000)⟩, ⟨389, true, (16587/100000)⟩, ⟨358, true, (34519/250000)⟩, ⟨268, true, (24253/250000)⟩, ⟨246, true, (158931/1000000)⟩, ⟨234, true, (54257/500000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 16, [104, 58, 93, 71, 33], ⟨359, true, (114339/1000000)⟩⟩, ⟨.polynomial 17, [84, 52, 14, 59, 18], ⟨259, true, (10389/100000)⟩⟩, ⟨.polynomial 18, [84, 53, 77, 62, 27], ⟨149, true, (12887/100000)⟩⟩, ⟨.polynomial 19, [105, 48, 92, 65, 18], ⟨368, true, (143591/1000000)⟩⟩, ⟨.polynomial 20, [104, 63, 98, 73, 23], ⟨48, true, (104097/1000000)⟩⟩, ⟨.polynomial 21, [104, 56, 96, 4, 23], ⟨59, true, (2179/20000)⟩⟩, ⟨.polynomial 22, [84, 105, 54, 118, 4, 107, 43], ⟨279, true, (60411/500000)⟩⟩, ⟨.polynomial 23, [68, 115, 0, 109, 91, 97, 22], ⟨237, true, (126819/1000000)⟩⟩]
def state2 : List Endpoint := [⟨237, true, (126819/1000000)⟩, ⟨279, true, (60411/500000)⟩, ⟨59, true, (2179/20000)⟩, ⟨48, true, (104097/1000000)⟩, ⟨368, true, (143591/1000000)⟩, ⟨149, true, (12887/100000)⟩, ⟨259, true, (10389/100000)⟩, ⟨359, true, (114339/1000000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 24, [90, 97, 9, 116, 89, 100, 32], ⟨46, true, (100311/1000000)⟩⟩, ⟨.polynomial 25, [68, 110, 13, 105, 78, 9, 31], ⟨78, true, (94409/1000000)⟩⟩, ⟨.polynomial 26, [87, 98, 83, 22, 85, 99, 50], ⟨169, true, (12887/100000)⟩⟩, ⟨.polynomial 27, [112, 9, 72, 121, 110, 89, 41], ⟨79, true, (33173/200000)⟩⟩, ⟨.polynomial 28, [116, 85, 11, 120, 6, 98, 46], ⟨256, true, (105213/1000000)⟩⟩, ⟨.polynomial 29, [12, 120, 7, 5, 112, 91, 50], ⟨279, true, (6519/50000)⟩⟩, ⟨.polynomial 30, [116, 0, 104, 98, 115, 87, 53], ⟨367, true, (116951/1000000)⟩⟩, ⟨.polynomial 31, [126, 76, 111, 99, 122, 83, 49], ⟨247, true, (71909/500000)⟩⟩]
def state3 : List Endpoint := [⟨247, true, (71909/500000)⟩, ⟨367, true, (116951/1000000)⟩, ⟨279, true, (6519/50000)⟩, ⟨256, true, (105213/1000000)⟩, ⟨79, true, (33173/200000)⟩, ⟨169, true, (12887/100000)⟩, ⟨78, true, (94409/1000000)⟩, ⟨46, true, (100311/1000000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.polynomial 32, [126, 77, 94, 115, 123, 15, 44], ⟨57, true, (21239/125000)⟩⟩, ⟨.polynomial 33, [124, 20, 7, 101, 123, 78, 51], ⟨278, true, (121563/1000000)⟩⟩, ⟨.polynomial 34, [31, 79, 94, 17, 96, 81, 46], ⟨157, true, (122061/1000000)⟩⟩, ⟨.polynomial 35, [120, 77, 80, 117, 7, 90, 53], ⟨457, true, (23893/250000)⟩⟩, ⟨.polynomial 36, [124, 75, 24, 116, 120, 0, 52], ⟨347, true, (126979/1000000)⟩⟩, ⟨.polynomial 37, [122, 68, 82, 115, 9, 25, 55], ⟨578, true, (94683/1000000)⟩⟩, ⟨.polynomial 38, [89, 112, 33, 7, 125, 72, 59], ⟨167, true, (96267/1000000)⟩⟩, ⟨.polynomial 39, [22, 113, 17, 8, 122, 73, 60], ⟨679, true, (103961/1000000)⟩⟩]
def state4 : List Endpoint := [⟨679, true, (103961/1000000)⟩, ⟨167, true, (96267/1000000)⟩, ⟨578, true, (94683/1000000)⟩, ⟨347, true, (126979/1000000)⟩, ⟨457, true, (23893/250000)⟩, ⟨157, true, (122061/1000000)⟩, ⟨278, true, (121563/1000000)⟩, ⟨57, true, (21239/125000)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def steps5 : List Step := [⟨.polynomial 40, [91, 113, 35, 20, 127, 73, 61], ⟨168, true, (80573/500000)⟩⟩, ⟨.polynomial 41, [130, 73, 96, 13, 123, 86, 62], ⟨479, true, (93671/1000000)⟩⟩, ⟨.polynomial 42, [134, 115, 31], ⟨28, true, (70753/250000)⟩⟩, ⟨.polynomial 43, [135, 36, 100], ⟨29, true, (350269/1000000)⟩⟩, ⟨.polynomial 44, [130, 118, 13], ⟨37, true, (302951/1000000)⟩⟩, ⟨.polynomial 45, [131, 118, 25], ⟨38, true, (329591/1000000)⟩⟩, ⟨.polynomial 46, [64, 18, 91], ⟨37, false, (110389/200000)⟩⟩, ⟨.polynomial 47, [127, 14, 11], ⟨45, true, (89621/250000)⟩⟩]
def state5 : List Endpoint := [⟨45, true, (89621/250000)⟩, ⟨37, false, (110389/200000)⟩, ⟨38, true, (329591/1000000)⟩, ⟨37, true, (302951/1000000)⟩, ⟨29, true, (350269/1000000)⟩, ⟨28, true, (70753/250000)⟩, ⟨479, true, (93671/1000000)⟩, ⟨168, true, (80573/500000)⟩] ++ state4
theorem checked5 : replayWithCorners facts clauses state4 steps5 = some state5 := by
  decide +kernel

def kept6 : List Endpoint := [⟨45, true, (89621/250000)⟩, ⟨37, false, (110389/200000)⟩, ⟨38, true, (329591/1000000)⟩, ⟨37, true, (302951/1000000)⟩, ⟨29, true, (350269/1000000)⟩, ⟨28, true, (70753/250000)⟩, ⟨479, true, (93671/1000000)⟩, ⟨168, true, (80573/500000)⟩, ⟨679, true, (103961/1000000)⟩, ⟨167, true, (96267/1000000)⟩, ⟨578, true, (94683/1000000)⟩, ⟨347, true, (126979/1000000)⟩, ⟨457, true, (23893/250000)⟩, ⟨157, true, (122061/1000000)⟩, ⟨278, true, (121563/1000000)⟩, ⟨57, true, (21239/125000)⟩, ⟨247, true, (71909/500000)⟩, ⟨367, true, (116951/1000000)⟩, ⟨279, true, (6519/50000)⟩, ⟨256, true, (105213/1000000)⟩, ⟨79, true, (33173/200000)⟩, ⟨169, true, (12887/100000)⟩, ⟨78, true, (94409/1000000)⟩, ⟨46, true, (100311/1000000)⟩, ⟨237, true, (126819/1000000)⟩, ⟨59, true, (2179/20000)⟩, ⟨48, true, (104097/1000000)⟩, ⟨149, true, (12887/100000)⟩, ⟨359, true, (114339/1000000)⟩, ⟨148, true, (112449/1000000)⟩, ⟨357, true, (111603/1000000)⟩, ⟨389, true, (16587/100000)⟩, ⟨358, true, (34519/250000)⟩, ⟨268, true, (24253/250000)⟩, ⟨246, true, (158931/1000000)⟩, ⟨234, true, (54257/500000)⟩, ⟨69, true, (164269/1000000)⟩, ⟨56, true, (167853/1000000)⟩, ⟨15, true, (111603/1000000)⟩, ⟨368, false, (364857/1000000)⟩, ⟨149, false, (1755576091/3437500000)⟩, ⟨145, false, (2696185227/5000000000)⟩, ⟨139, false, (69/100)⟩, ⟨358, false, (7115326219/13750000000)⟩, ⟨135, false, (33827/40000)⟩, ⟨134, false, (857432085479/1000000000000)⟩, ⟨345, false, (5416969859/10000000000)⟩, ⟨129, false, (97858604699/171875000000)⟩, ⟨128, false, (573297750043/687500000000)⟩, ⟨125, false, (12571664809/15625000000)⟩, ⟨124, false, (433874069129/500000000000)⟩, ⟨245, false, (69/100)⟩, ⟨239, false, (720309/1000000)⟩, ⟨236, false, (299189707167/1000000000000)⟩, ⟨235, false, (720309/1000000)⟩, ⟨89, false, (428192231277/500000000000)⟩, ⟨58, false, (163881390267/200000000000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (348394583/429687500)⟩, ⟨38, false, (242376661589/440000000000)⟩, ⟨13, false, (392088757/625000000)⟩, ⟨35, false, (33827/40000)⟩, ⟨34, false, (3896335503/5000000000)⟩, ⟨29, false, (6021394476839/11000000000000)⟩, ⟨28, false, (5498445916439/11000000000000)⟩, ⟨25, false, (329793106087/500000000000)⟩, ⟨24, false, (80287456453/125000000000)⟩, ⟨23, false, (299189707167/1000000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨589, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (318629844607/1375000000000)⟩, ⟨489, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (28060992641/200000000000)⟩, ⟨379, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (7125625981/15625000000)⟩, ⟨349, true, (51030296709/220000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (2303814773/5000000000)⟩, ⟨345, true, (6173/40000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨248, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨39, true, (347/500)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨35, true, (347/500)⟩, ⟨27, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked6 : references state5 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 26, 27, 29, 31, 33, 34, 35, 36, 37, 38, 39, 41, 42, 43, 46, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 78, 79, 80, 82, 83, 84, 86, 87, 88, 89, 90, 91, 92, 93, 96, 97, 99, 100, 101, 102, 103, 105, 106, 109, 110, 113, 114, 117, 119, 121, 122, 123, 124, 128, 131, 134, 135, 136, 139, 140, 141, 144] = some kept6 := by decide +kernel

def steps6 : List Step := [⟨.polynomial 48, [15, 22, 10], ⟨58, true, (89751/250000)⟩⟩, ⟨.polynomial 49, [23, 21, 69], ⟨89, true, (176637/500000)⟩⟩, ⟨.polynomial 50, [26, 95, 32], ⟨235, true, (165711/500000)⟩⟩, ⟨.polynomial 51, [27, 21, 85], ⟨239, true, (350199/1000000)⟩⟩, ⟨.polynomial 52, [20, 22, 10], ⟨249, true, (367869/1000000)⟩⟩, ⟨.polynomial 53, [98, 19, 15], ⟨258, true, (154623/500000)⟩⟩, ⟨.polynomial 54, [98, 97, 15], ⟨127, true, (282267/1000000)⟩⟩, ⟨.polynomial 55, [99, 40, 14], ⟨128, true, (175579/500000)⟩⟩]
def state6 : List Endpoint := [⟨128, true, (175579/500000)⟩, ⟨127, true, (282267/1000000)⟩, ⟨258, true, (154623/500000)⟩, ⟨249, true, (367869/1000000)⟩, ⟨239, true, (350199/1000000)⟩, ⟨235, true, (165711/500000)⟩, ⟨89, true, (176637/500000)⟩, ⟨58, true, (89751/250000)⟩] ++ kept6
theorem checked6 : replayWithCorners facts clauses kept6 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.polynomial 56, [100, 98, 29], ⟨129, true, (31487/100000)⟩⟩, ⟨.polynomial 57, [23, 27, 77], ⟨289, true, (344943/1000000)⟩⟩, ⟨.polynomial 58, [40, 27, 82], ⟨356, true, (160777/500000)⟩⟩, ⟨.polynomial 59, [28, 93, 19], ⟨369, true, (39239/125000)⟩⟩, ⟨.polynomial 60, [24, 89, 84], ⟨456, true, (70393/250000)⟩⟩, ⟨.polynomial 61, [90, 19, 21], ⟨469, true, (36329/125000)⟩⟩, ⟨.polynomial 62, [86, 24, 83], ⟨568, true, (280683/1000000)⟩⟩, ⟨.polynomial 63, [84, 23, 83], ⟨689, true, (289961/1000000)⟩⟩]
def state7 : List Endpoint := [⟨689, true, (289961/1000000)⟩, ⟨568, true, (280683/1000000)⟩, ⟨469, true, (36329/125000)⟩, ⟨456, true, (70393/250000)⟩, ⟨369, true, (39239/125000)⟩, ⟨356, true, (160777/500000)⟩, ⟨289, true, (344943/1000000)⟩, ⟨129, true, (31487/100000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.polynomial 64, [123, 80], ⟨78, true, (71337/500000)⟩⟩, ⟨.polynomial 65, [19, 18], ⟨378, true, (37941/250000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 3,8, false⟩, [84, 52, 41, 126, 20, 114, 105], ⟨368, true, (75771/500000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 1,9, true⟩, [84, 38, 56, 127, 119, 10, 92], ⟨169, true, (149461/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [84, 53, 118, 128, 122, 36, 96], ⟨467, true, (51227/500000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 5,7, true⟩, [84, 111, 57, 129, 36, 114, 92], ⟨567, true, (53033/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 4,5, true⟩, [83, 11, 59, 126, 79, 68], ⟨456, false, (116937/200000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 0,9, true⟩, [84, 53, 38, 26, 126, 48], ⟨79, true, (178467/1000000)⟩⟩]
def state8 : List Endpoint := [⟨79, true, (178467/1000000)⟩, ⟨456, false, (116937/200000)⟩, ⟨567, true, (53033/500000)⟩, ⟨467, true, (51227/500000)⟩, ⟨169, true, (149461/1000000)⟩, ⟨368, true, (75771/500000)⟩, ⟨378, true, (37941/250000)⟩, ⟨78, true, (71337/500000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def steps9 : List Step := [⟨.barycentric ⟨(0,3,1), 6, 4,8, true⟩, [84, 108, 125, 128, 50, 111, 53], ⟨468, true, (12191/125000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 0,5, true⟩, [84, 6, 123, 129, 131, 24], ⟨56, true, (11111/62500)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 0,9, true⟩, [85, 7, 124, 130, 129, 24], ⟨69, true, (176809/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 3,4, true⟩, [86, 8, 125, 131, 89, 114], ⟨346, false, (250221/500000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 3,5, true⟩, [87, 9, 126, 132, 89, 60], ⟨356, false, (536817/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 3,9, true⟩, [88, 10, 127, 133, 87, 60], ⟨369, false, (509031/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 5,1, false⟩, [89, 11, 128, 134, 68, 115, 104], ⟨156, true, (95017/500000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 5,8, false⟩, [90, 12, 129, 135, 87, 74], ⟨568, false, (315047/500000)⟩⟩]
def state9 : List Endpoint := [⟨568, false, (315047/500000)⟩, ⟨156, true, (95017/500000)⟩, ⟨369, false, (509031/1000000)⟩, ⟨356, false, (536817/1000000)⟩, ⟨346, false, (250221/500000)⟩, ⟨69, true, (176809/1000000)⟩, ⟨56, true, (11111/62500)⟩, ⟨468, true, (12191/125000)⟩] ++ state8
theorem checked9 : replayWithCorners facts clauses state8 steps9 = some state9 := by
  decide +kernel

def kept10 : List Endpoint := [⟨568, false, (315047/500000)⟩, ⟨156, true, (95017/500000)⟩, ⟨369, false, (509031/1000000)⟩, ⟨356, false, (536817/1000000)⟩, ⟨346, false, (250221/500000)⟩, ⟨69, true, (176809/1000000)⟩, ⟨56, true, (11111/62500)⟩, ⟨468, true, (12191/125000)⟩, ⟨79, true, (178467/1000000)⟩, ⟨456, false, (116937/200000)⟩, ⟨567, true, (53033/500000)⟩, ⟨467, true, (51227/500000)⟩, ⟨169, true, (149461/1000000)⟩, ⟨368, true, (75771/500000)⟩, ⟨378, true, (37941/250000)⟩, ⟨78, true, (71337/500000)⟩, ⟨689, true, (289961/1000000)⟩, ⟨568, true, (280683/1000000)⟩, ⟨469, true, (36329/125000)⟩, ⟨456, true, (70393/250000)⟩, ⟨369, true, (39239/125000)⟩, ⟨289, true, (344943/1000000)⟩, ⟨128, true, (175579/500000)⟩, ⟨127, true, (282267/1000000)⟩, ⟨258, true, (154623/500000)⟩, ⟨249, true, (367869/1000000)⟩, ⟨239, true, (350199/1000000)⟩, ⟨235, true, (165711/500000)⟩, ⟨45, true, (89621/250000)⟩, ⟨37, true, (302951/1000000)⟩, ⟨29, true, (350269/1000000)⟩, ⟨28, true, (70753/250000)⟩, ⟨167, true, (96267/1000000)⟩, ⟨347, true, (126979/1000000)⟩, ⟨157, true, (122061/1000000)⟩, ⟨57, true, (21239/125000)⟩, ⟨367, true, (116951/1000000)⟩, ⟨279, true, (6519/50000)⟩, ⟨256, true, (105213/1000000)⟩, ⟨46, true, (100311/1000000)⟩, ⟨59, true, (2179/20000)⟩, ⟨149, true, (12887/100000)⟩, ⟨359, true, (114339/1000000)⟩, ⟨148, true, (112449/1000000)⟩, ⟨389, true, (16587/100000)⟩, ⟨358, true, (34519/250000)⟩, ⟨234, true, (54257/500000)⟩, ⟨368, false, (364857/1000000)⟩, ⟨149, false, (1755576091/3437500000)⟩, ⟨145, false, (2696185227/5000000000)⟩, ⟨139, false, (69/100)⟩, ⟨358, false, (7115326219/13750000000)⟩, ⟨135, false, (33827/40000)⟩, ⟨134, false, (857432085479/1000000000000)⟩, ⟨345, false, (5416969859/10000000000)⟩, ⟨129, false, (97858604699/171875000000)⟩, ⟨128, false, (573297750043/687500000000)⟩, ⟨125, false, (12571664809/15625000000)⟩, ⟨124, false, (433874069129/500000000000)⟩, ⟨245, false, (69/100)⟩, ⟨239, false, (720309/1000000)⟩, ⟨236, false, (299189707167/1000000000000)⟩, ⟨235, false, (720309/1000000)⟩, ⟨89, false, (428192231277/500000000000)⟩, ⟨58, false, (163881390267/200000000000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (348394583/429687500)⟩, ⟨38, false, (242376661589/440000000000)⟩, ⟨35, false, (33827/40000)⟩, ⟨34, false, (3896335503/5000000000)⟩, ⟨29, false, (6021394476839/11000000000000)⟩, ⟨28, false, (5498445916439/11000000000000)⟩, ⟨23, false, (299189707167/1000000000000)⟩, ⟨589, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨489, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (28060992641/200000000000)⟩, ⟨379, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (7125625981/15625000000)⟩, ⟨349, true, (51030296709/220000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (2303814773/5000000000)⟩, ⟨345, true, (6173/40000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨248, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨123, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨39, true, (347/500)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨35, true, (347/500)⟩, ⟨27, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked10 : references state9 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 22, 24, 25, 26, 27, 28, 29, 32, 35, 36, 37, 41, 43, 45, 47, 49, 50, 51, 55, 57, 59, 60, 61, 63, 64, 67, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 93, 94, 95, 96, 99, 102, 105, 107, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 129, 130, 131, 132, 133, 134, 135, 136, 137, 138, 139, 140, 141, 142] = some kept10 := by decide +kernel

def steps10 : List Step := [⟨.barycentric ⟨(0,3,8), 6, 5,9, false⟩, [67, 13, 95, 101, 40, 42, 73], ⟨569, true, (10099/100000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 7, 0,2, true⟩, [67, 81, 9, 30, 73, 71], ⟨27, false, (21499/50000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 7, 2,3, false⟩, [68, 82, 10, 31, 109, 28], ⟨237, true, (28303/200000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 7, 2,9, false⟩, [69, 83, 11, 32, 33, 63], ⟨279, false, (328377/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 7, 3,5, false⟩, [70, 84, 12, 33, 107, 46], ⟨357, true, (122323/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 7, 4,5, false⟩, [71, 85, 13, 34, 33, 92, 82], ⟨457, true, (136949/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 2,8, false⟩, [71, 0, 41, 105, 37, 98, 30], ⟨278, true, (159859/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 6,8, false⟩, [72, 1, 42, 106, 102, 14, 24], ⟨678, true, (119411/1000000)⟩⟩]
def state10 : List Endpoint := [⟨678, true, (119411/1000000)⟩, ⟨278, true, (159859/1000000)⟩, ⟨457, true, (136949/1000000)⟩, ⟨357, true, (122323/1000000)⟩, ⟨279, false, (328377/1000000)⟩, ⟨237, true, (28303/200000)⟩, ⟨27, false, (21499/50000)⟩, ⟨569, true, (10099/100000)⟩] ++ kept10
theorem checked10 : replayWithCorners facts clauses kept10 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.barycentric ⟨(2,3,5), 7, 6,9, true⟩, [70, 3, 99, 5, 96, 28, 7], ⟨679, true, (123091/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 2,3, false⟩, [64, 21, 97, 99, 103, 35], ⟨236, true, (51387/500000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 2,4, false⟩, [65, 22, 98, 100, 103, 35], ⟨246, true, (173447/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 2,8, false⟩, [66, 23, 99, 101, 33, 32], ⟨268, true, (56851/500000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 3,4, false⟩, [67, 24, 100, 102, 58, 98, 96], ⟨346, true, (93107/500000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 4,1, true⟩, [68, 25, 101, 103, 71, 54], ⟨146, false, (28161/50000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,9, false⟩, [67, 90, 95, 47, 56, 91, 88], ⟨579, true, (47657/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 4,8, true⟩, [67, 49, 96, 10, 100, 93, 58], ⟨478, true, (95813/1000000)⟩⟩]
def state11 : List Endpoint := [⟨478, true, (95813/1000000)⟩, ⟨579, true, (47657/500000)⟩, ⟨146, false, (28161/50000)⟩, ⟨346, true, (93107/500000)⟩, ⟨268, true, (56851/500000)⟩, ⟨246, true, (173447/1000000)⟩, ⟨236, true, (51387/500000)⟩, ⟨679, true, (123091/1000000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.barycentric ⟨(3,5,6), 7, 0,5, true⟩, [19, 26, 52, 11, 119, 22], ⟨57, true, (5551/31250)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 0,9, true⟩, [20, 27, 53, 12, 117, 57, 22], ⟨79, true, (30001/125000)⟩⟩, ⟨.barycentric ⟨(3,9,6), 7, 0,1, true⟩, [20, 9, 98, 54, 120, 116, 115], ⟨17, true, (137977/1000000)⟩⟩, ⟨.barycentric ⟨(3,9,6), 7, 4,5, false⟩, [21, 10, 99, 55, 106, 38, 96], ⟨457, true, (142281/1000000)⟩⟩, ⟨.barycentric ⟨(3,9,6), 7, 4,9, false⟩, [22, 11, 100, 56, 104, 38], ⟨479, true, (27297/250000)⟩⟩, ⟨.barycentric ⟨(3,9,6), 7, 5,8, true⟩, [23, 12, 101, 57, 66, 38, 94], ⟨578, true, (138189/1000000)⟩⟩, ⟨.barycentric ⟨(3,9,6), 7, 8,9, false⟩, [24, 13, 102, 58, 66, 38], ⟨789, true, (18617/200000)⟩⟩, ⟨.barycentric ⟨(4,5,6), 7, 2,3, false⟩, [32, 33, 34, 3, 69, 50, 13], ⟨237, true, (143881/1000000)⟩⟩]
def state12 : List Endpoint := [⟨237, true, (143881/1000000)⟩, ⟨789, true, (18617/200000)⟩, ⟨578, true, (138189/1000000)⟩, ⟨479, true, (27297/250000)⟩, ⟨457, true, (142281/1000000)⟩, ⟨17, true, (137977/1000000)⟩, ⟨79, true, (30001/125000)⟩, ⟨57, true, (5551/31250)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def kept13 : List Endpoint := [⟨237, true, (143881/1000000)⟩, ⟨789, true, (18617/200000)⟩, ⟨578, true, (138189/1000000)⟩, ⟨479, true, (27297/250000)⟩, ⟨457, true, (142281/1000000)⟩, ⟨17, true, (137977/1000000)⟩, ⟨79, true, (30001/125000)⟩, ⟨57, true, (5551/31250)⟩, ⟨478, true, (95813/1000000)⟩, ⟨579, true, (47657/500000)⟩, ⟨146, false, (28161/50000)⟩, ⟨346, true, (93107/500000)⟩, ⟨268, true, (56851/500000)⟩, ⟨246, true, (173447/1000000)⟩, ⟨236, true, (51387/500000)⟩, ⟨679, true, (123091/1000000)⟩, ⟨678, true, (119411/1000000)⟩, ⟨278, true, (159859/1000000)⟩, ⟨357, true, (122323/1000000)⟩, ⟨279, false, (328377/1000000)⟩, ⟨27, false, (21499/50000)⟩, ⟨569, true, (10099/100000)⟩, ⟨568, false, (315047/500000)⟩, ⟨156, true, (95017/500000)⟩, ⟨369, false, (509031/1000000)⟩, ⟨356, false, (536817/1000000)⟩, ⟨346, false, (250221/500000)⟩, ⟨56, true, (11111/62500)⟩, ⟨468, true, (12191/125000)⟩, ⟨567, true, (53033/500000)⟩, ⟨467, true, (51227/500000)⟩, ⟨169, true, (149461/1000000)⟩, ⟨368, true, (75771/500000)⟩, ⟨378, true, (37941/250000)⟩, ⟨78, true, (71337/500000)⟩, ⟨127, true, (282267/1000000)⟩, ⟨37, true, (302951/1000000)⟩, ⟨167, true, (96267/1000000)⟩, ⟨279, true, (6519/50000)⟩, ⟨256, true, (105213/1000000)⟩, ⟨46, true, (100311/1000000)⟩, ⟨59, true, (2179/20000)⟩, ⟨148, true, (112449/1000000)⟩, ⟨368, false, (364857/1000000)⟩, ⟨149, false, (1755576091/3437500000)⟩, ⟨145, false, (2696185227/5000000000)⟩, ⟨139, false, (69/100)⟩, ⟨358, false, (7115326219/13750000000)⟩, ⟨345, false, (5416969859/10000000000)⟩, ⟨129, false, (97858604699/171875000000)⟩, ⟨128, false, (573297750043/687500000000)⟩, ⟨125, false, (12571664809/15625000000)⟩, ⟨124, false, (433874069129/500000000000)⟩, ⟨245, false, (69/100)⟩, ⟨236, false, (299189707167/1000000000000)⟩, ⟨89, false, (428192231277/500000000000)⟩, ⟨58, false, (163881390267/200000000000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (348394583/429687500)⟩, ⟨38, false, (242376661589/440000000000)⟩, ⟨35, false, (33827/40000)⟩, ⟨34, false, (3896335503/5000000000)⟩, ⟨29, false, (6021394476839/11000000000000)⟩, ⟨28, false, (5498445916439/11000000000000)⟩, ⟨23, false, (299189707167/1000000000000)⟩, ⟨589, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨489, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (28060992641/200000000000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (7125625981/15625000000)⟩, ⟨349, true, (51030296709/220000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (6173/40000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨248, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨39, true, (347/500)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨35, true, (347/500)⟩, ⟨27, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked13 : references state12 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 19, 20, 22, 23, 24, 25, 26, 27, 28, 30, 31, 34, 35, 36, 37, 38, 39, 47, 53, 56, 61, 62, 63, 64, 67, 71, 72, 73, 74, 75, 78, 79, 80, 81, 82, 83, 85, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 106, 107, 108, 109, 111, 112, 113, 114, 115, 116, 117, 119, 120, 121, 123, 124, 125, 126, 127, 128, 129, 130, 131] = some kept13 := by decide +kernel

def steps13 : List Step := [⟨.barycentric ⟨(4,1,6), 7, 2,4, false⟩, [10, 37, 30, 68, 83, 13], ⟨247, true, (154883/1000000)⟩⟩, ⟨.polynomial 66, [94, 41, 14], ⟨24, true, (183379/500000)⟩⟩, ⟨.polynomial 67, [95, 29, 41], ⟨25, true, (375989/1000000)⟩⟩, ⟨.polynomial 68, [96, 87, 15], ⟨28, true, (149851/500000)⟩⟩, ⟨.polynomial 69, [93, 44, 15], ⟨34, true, (15181/40000)⟩⟩, ⟨.polynomial 1, [94, 89, 37], ⟨38, true, (168771/500000)⟩⟩, ⟨.polynomial 70, [64, 12, 78], ⟨37, false, (238901/500000)⟩⟩, ⟨.polynomial 71, [94, 12, 75], ⟨14, true, (323977/1000000)⟩⟩]
def state13 : List Endpoint := [⟨14, true, (323977/1000000)⟩, ⟨37, false, (238901/500000)⟩, ⟨38, true, (168771/500000)⟩, ⟨34, true, (15181/40000)⟩, ⟨28, true, (149851/500000)⟩, ⟨25, true, (375989/1000000)⟩, ⟨24, true, (183379/500000)⟩, ⟨247, true, (154883/1000000)⟩] ++ kept13
theorem checked13 : replayWithCorners facts clauses kept13 steps13 = some state13 := by
  decide +kernel

def steps14 : List Step := [⟨.polynomial 72, [15, 42, 10], ⟨58, true, (91699/200000)⟩⟩, ⟨.polynomial 73, [43, 15, 10], ⟨89, true, (475767/1000000)⟩⟩, ⟨.polynomial 74, [10, 91, 28], ⟨235, true, (89801/250000)⟩⟩, ⟨.polynomial 75, [25, 91, 84], ⟨123, true, (144387/500000)⟩⟩, ⟨.polynomial 76, [12, 50, 84], ⟨239, true, (367261/1000000)⟩⟩, ⟨.polynomial 77, [12, 94, 17], ⟨245, true, (97541/250000)⟩⟩, ⟨.polynomial 78, [13, 52, 17], ⟨249, true, (394451/1000000)⟩⟩, ⟨.polynomial 2, [54, 95, 38], ⟨125, true, (388247/1000000)⟩⟩]
def state14 : List Endpoint := [⟨125, true, (388247/1000000)⟩, ⟨249, true, (394451/1000000)⟩, ⟨245, true, (97541/250000)⟩, ⟨239, true, (367261/1000000)⟩, ⟨123, true, (144387/500000)⟩, ⟨235, true, (89801/250000)⟩, ⟨89, true, (475767/1000000)⟩, ⟨58, true, (91699/200000)⟩] ++ state13
theorem checked14 : replayWithCorners facts clauses state13 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.polynomial 79, [97, 33, 18], ⟨258, true, (48881/125000)⟩⟩, ⟨.polynomial 80, [97, 95, 48], ⟨129, true, (335461/1000000)⟩⟩, ⟨.polynomial 81, [22, 48, 47], ⟨456, true, (350801/1000000)⟩⟩, ⟨.polynomial 82, [48, 21, 35], ⟨568, true, (181833/500000)⟩⟩, ⟨.polynomial 5, [111, 104, 109, 11, 79], ⟨56, true, (194573/1000000)⟩⟩, ⟨.polynomial 83, [111, 11, 15, 107, 79], ⟨18, true, (202427/1000000)⟩⟩, ⟨.polynomial 6, [111, 12, 110, 106, 81], ⟨69, true, (197489/1000000)⟩⟩, ⟨.polynomial 84, [11, 101, 10, 103, 72], ⟨236, true, (107157/1000000)⟩⟩]
def state15 : List Endpoint := [⟨236, true, (107157/1000000)⟩, ⟨69, true, (197489/1000000)⟩, ⟨18, true, (202427/1000000)⟩, ⟨56, true, (194573/1000000)⟩, ⟨568, true, (181833/500000)⟩, ⟨456, true, (350801/1000000)⟩, ⟨129, true, (335461/1000000)⟩, ⟨258, true, (48881/125000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.polynomial 9, [107, 102, 9, 104, 73], ⟨246, true, (177789/1000000)⟩⟩, ⟨.polynomial 11, [116, 101, 19, 102, 86], ⟨358, true, (14967/100000)⟩⟩, ⟨.polynomial 12, [20, 101, 114, 102, 87], ⟨389, true, (2864/15625)⟩⟩, ⟨.polynomial 85, [110, 57, 2, 95, 37], ⟨247, true, (389/2500)⟩⟩, ⟨.polynomial 16, [119, 97, 69, 105, 85], ⟨359, true, (58953/500000)⟩⟩, ⟨.polynomial 17, [15, 95, 13, 98, 74], ⟨259, true, (134249/1000000)⟩⟩, ⟨.polynomial 18, [113, 96, 12, 101, 81], ⟨149, true, (27743/200000)⟩⟩, ⟨.polynomial 20, [25, 101, 22, 107, 78], ⟨48, true, (143061/1000000)⟩⟩]
def state16 : List Endpoint := [⟨48, true, (143061/1000000)⟩, ⟨149, true, (27743/200000)⟩, ⟨259, true, (134249/1000000)⟩, ⟨359, true, (58953/500000)⟩, ⟨247, true, (389/2500)⟩, ⟨389, true, (2864/15625)⟩, ⟨358, true, (14967/100000)⟩, ⟨246, true, (177789/1000000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.polynomial 21, [120, 98, 118, 3, 78], ⟨59, true, (10943/100000)⟩⟩, ⟨.polynomial 86, [54, 128, 111, 124, 3, 122, 91], ⟨256, true, (106583/1000000)⟩⟩, ⟨.polynomial 87, [17, 122, 99, 129, 4, 28, 94], ⟨289, true, (384723/1000000)⟩⟩, ⟨.polynomial 88, [24, 122, 53, 33, 116, 30, 92], ⟨237, true, (82293/500000)⟩⟩, ⟨.polynomial 89, [20, 120, 116, 27, 2, 14, 99], ⟨156, true, (200701/1000000)⟩⟩, ⟨.polynomial 90, [117, 71, 116, 15, 72, 121, 100], ⟨167, true, (116723/1000000)⟩⟩, ⟨.polynomial 26, [118, 28, 116, 16, 20, 122, 101], ⟨169, true, (188593/1000000)⟩⟩, ⟨.polynomial 91, [31, 120, 107, 36, 126, 23, 92], ⟨17, true, (9167/62500)⟩⟩]
def state17 : List Endpoint := [⟨17, true, (9167/62500)⟩, ⟨169, true, (188593/1000000)⟩, ⟨167, true, (116723/1000000)⟩, ⟨156, true, (200701/1000000)⟩, ⟨237, true, (82293/500000)⟩, ⟨289, true, (384723/1000000)⟩, ⟨256, true, (106583/1000000)⟩, ⟨59, true, (10943/100000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def kept18 : List Endpoint := [⟨17, true, (9167/62500)⟩, ⟨169, true, (188593/1000000)⟩, ⟨167, true, (116723/1000000)⟩, ⟨156, true, (200701/1000000)⟩, ⟨237, true, (82293/500000)⟩, ⟨289, true, (384723/1000000)⟩, ⟨59, true, (10943/100000)⟩, ⟨48, true, (143061/1000000)⟩, ⟨149, true, (27743/200000)⟩, ⟨259, true, (134249/1000000)⟩, ⟨359, true, (58953/500000)⟩, ⟨247, true, (389/2500)⟩, ⟨389, true, (2864/15625)⟩, ⟨358, true, (14967/100000)⟩, ⟨246, true, (177789/1000000)⟩, ⟨236, true, (107157/1000000)⟩, ⟨69, true, (197489/1000000)⟩, ⟨56, true, (194573/1000000)⟩, ⟨568, true, (181833/500000)⟩, ⟨456, true, (350801/1000000)⟩, ⟨249, true, (394451/1000000)⟩, ⟨239, true, (367261/1000000)⟩, ⟨58, true, (91699/200000)⟩, ⟨37, false, (238901/500000)⟩, ⟨38, true, (168771/500000)⟩, ⟨34, true, (15181/40000)⟩, ⟨28, true, (149851/500000)⟩, ⟨24, true, (183379/500000)⟩, ⟨578, true, (138189/1000000)⟩, ⟨457, true, (142281/1000000)⟩, ⟨79, true, (30001/125000)⟩, ⟨478, true, (95813/1000000)⟩, ⟨579, true, (47657/500000)⟩, ⟨679, true, (123091/1000000)⟩, ⟨357, true, (122323/1000000)⟩, ⟨279, false, (328377/1000000)⟩, ⟨27, false, (21499/50000)⟩, ⟨569, true, (10099/100000)⟩, ⟨568, false, (315047/500000)⟩, ⟨369, false, (509031/1000000)⟩, ⟨356, false, (536817/1000000)⟩, ⟨346, false, (250221/500000)⟩, ⟨468, true, (12191/125000)⟩, ⟨567, true, (53033/500000)⟩, ⟨467, true, (51227/500000)⟩, ⟨378, true, (37941/250000)⟩, ⟨78, true, (71337/500000)⟩, ⟨127, true, (282267/1000000)⟩, ⟨37, true, (302951/1000000)⟩, ⟨148, true, (112449/1000000)⟩, ⟨368, false, (364857/1000000)⟩, ⟨149, false, (1755576091/3437500000)⟩, ⟨139, false, (69/100)⟩, ⟨358, false, (7115326219/13750000000)⟩, ⟨345, false, (5416969859/10000000000)⟩, ⟨129, false, (97858604699/171875000000)⟩, ⟨128, false, (573297750043/687500000000)⟩, ⟨125, false, (12571664809/15625000000)⟩, ⟨124, false, (433874069129/500000000000)⟩, ⟨245, false, (69/100)⟩, ⟨236, false, (299189707167/1000000000000)⟩, ⟨89, false, (428192231277/500000000000)⟩, ⟨58, false, (163881390267/200000000000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (348394583/429687500)⟩, ⟨38, false, (242376661589/440000000000)⟩, ⟨35, false, (33827/40000)⟩, ⟨34, false, (3896335503/5000000000)⟩, ⟨29, false, (6021394476839/11000000000000)⟩, ⟨28, false, (5498445916439/11000000000000)⟩, ⟨23, false, (299189707167/1000000000000)⟩, ⟨589, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨489, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (7125625981/15625000000)⟩, ⟨349, true, (51030296709/220000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨248, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨39, true, (347/500)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨35, true, (347/500)⟩, ⟨27, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked18 : references state17 [0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 19, 20, 21, 25, 27, 31, 33, 34, 35, 36, 38, 42, 44, 46, 48, 49, 55, 58, 59, 60, 61, 62, 64, 65, 66, 68, 69, 70, 73, 74, 75, 76, 82, 83, 84, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 112, 113, 114, 115, 116, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134, 135] = some kept18 := by decide +kernel

def steps18 : List Step := [⟨.polynomial 92, [42, 98, 88, 87, 7, 84, 56], ⟨46, true, (10423/100000)⟩⟩, ⟨.polynomial 28, [96, 83, 11, 98, 7, 16, 65], ⟨256, true, (26897/250000)⟩⟩, ⟨.polynomial 93, [47, 99, 48, 17, 26, 85, 25], ⟨268, true, (31809/250000)⟩⟩, ⟨.polynomial 29, [13, 99, 9, 7, 95, 88, 69], ⟨279, true, (34129/250000)⟩⟩, ⟨.polynomial 94, [76, 15, 12, 89, 79, 51, 39], ⟨145, true, (81647/500000)⟩⟩, ⟨.polynomial 95, [30, 87, 4, 26, 98, 25, 73], ⟨346, true, (201423/1000000)⟩⟩, ⟨.polynomial 30, [99, 2, 95, 27, 54, 88, 74], ⟨367, true, (68529/500000)⟩⟩, ⟨.polynomial 96, [100, 12, 95, 28, 31, 89, 75], ⟨368, true, (11569/62500)⟩⟩]
def state18 : List Endpoint := [⟨368, true, (11569/62500)⟩, ⟨367, true, (68529/500000)⟩, ⟨346, true, (201423/1000000)⟩, ⟨145, true, (81647/500000)⟩, ⟨279, true, (34129/250000)⟩, ⟨268, true, (31809/250000)⟩, ⟨256, true, (26897/250000)⟩, ⟨46, true, (10423/100000)⟩] ++ kept18
theorem checked18 : replayWithCorners facts clauses kept18 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.polynomial 31, [35, 85, 99, 29, 104, 88, 72], ⟨247, true, (20501/125000)⟩⟩, ⟨.polynomial 33, [105, 21, 55, 30, 35, 86, 73], ⟨278, true, (162073/1000000)⟩⟩, ⟨.polynomial 97, [27, 87, 53, 102, 99, 20, 49], ⟨57, true, (201697/1000000)⟩⟩, ⟨.polynomial 36, [106, 42, 24, 102, 35, 40, 73], ⟨347, true, (78373/500000)⟩⟩, ⟨.polynomial 98, [0, 49, 89, 31, 92, 55, 52], ⟨479, true, (34023/250000)⟩⟩, ⟨.polynomial 99, [26, 43, 35, 90, 37, 45, 79], ⟨789, true, (65471/500000)⟩⟩, ⟨.polynomial 42, [111, 102, 11], ⟨28, true, (78309/250000)⟩⟩, ⟨.polynomial 43, [112, 31, 97], ⟨29, true, (383489/1000000)⟩⟩]
def state19 : List Endpoint := [⟨29, true, (383489/1000000)⟩, ⟨28, true, (78309/250000)⟩, ⟨789, true, (65471/500000)⟩, ⟨479, true, (34023/250000)⟩, ⟨347, true, (78373/500000)⟩, ⟨57, true, (201697/1000000)⟩, ⟨278, true, (162073/1000000)⟩, ⟨247, true, (20501/125000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.polynomial 100, [109, 15, 10], ⟨34, true, (398653/1000000)⟩⟩, ⟨.polynomial 44, [110, 106, 10], ⟨37, true, (161529/500000)⟩⟩, ⟨.polynomial 45, [111, 106, 10], ⟨38, true, (11597/31250)⟩⟩, ⟨.polynomial 46, [1, 83, 96], ⟨79, false, (6168/15625)⟩⟩, ⟨.polynomial 47, [111, 9, 49], ⟨45, true, (218489/500000)⟩⟩, ⟨.polynomial 101, [112, 21, 95], ⟨14, true, (5198/15625)⟩⟩, ⟨.polynomial 48, [11, 68, 50], ⟨58, true, (1508/3125)⟩⟩, ⟨.polynomial 49, [69, 53, 9], ⟨89, true, (64203/125000)⟩⟩]
def state20 : List Endpoint := [⟨89, true, (64203/125000)⟩, ⟨58, true, (1508/3125)⟩, ⟨14, true, (5198/15625)⟩, ⟨45, true, (218489/500000)⟩, ⟨79, false, (6168/15625)⟩, ⟨38, true, (11597/31250)⟩, ⟨37, true, (161529/500000)⟩, ⟨34, true, (398653/1000000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.polynomial 50, [28, 109, 58], ⟨235, true, (379909/1000000)⟩⟩, ⟨.polynomial 102, [40, 109, 103], ⟨123, true, (293157/1000000)⟩⟩, ⟨.polynomial 103, [86, 108, 65], ⟨239, false, (715221/1000000)⟩⟩, ⟨.polynomial 51, [31, 23, 104], ⟨239, true, (197051/500000)⟩⟩, ⟨.polynomial 52, [19, 24, 15], ⟨249, true, (54577/125000)⟩⟩, ⟨.polynomial 104, [27, 113, 32], ⟨125, true, (401289/1000000)⟩⟩, ⟨.polynomial 53, [115, 20, 58], ⟨258, true, (196631/500000)⟩⟩, ⟨.polynomial 54, [115, 114, 33], ⟨127, true, (302723/1000000)⟩⟩]
def state21 : List Endpoint := [⟨127, true, (302723/1000000)⟩, ⟨258, true, (196631/500000)⟩, ⟨125, true, (401289/1000000)⟩, ⟨249, true, (54577/125000)⟩, ⟨239, true, (197051/500000)⟩, ⟨239, false, (715221/1000000)⟩, ⟨123, true, (293157/1000000)⟩, ⟨235, true, (379909/1000000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def steps22 : List Step := [⟨.polynomial 56, [116, 114, 33], ⟨129, true, (374593/1000000)⟩⟩, ⟨.polynomial 59, [26, 110, 66], ⟨369, true, (353149/1000000)⟩⟩, ⟨.polynomial 105, [108, 78, 36], ⟨146, true, (312177/1000000)⟩⟩, ⟨.polynomial 61, [79, 22, 68], ⟨469, true, (361637/1000000)⟩⟩, ⟨.polynomial 65, [17, 59], ⟨378, true, (12361/62500)⟩⟩, ⟨.polynomial 106, [19, 102], ⟨78, true, (1491/10000)⟩⟩, ⟨.polynomial 107, [13, 97], ⟨234, true, (24733/200000)⟩⟩, ⟨.polynomial 108, [58, 79], ⟨345, true, (83359/500000)⟩⟩]
def state22 : List Endpoint := [⟨345, true, (83359/500000)⟩, ⟨234, true, (24733/200000)⟩, ⟨78, true, (1491/10000)⟩, ⟨378, true, (12361/62500)⟩, ⟨469, true, (361637/1000000)⟩, ⟨146, true, (312177/1000000)⟩, ⟨369, true, (353149/1000000)⟩, ⟨129, true, (374593/1000000)⟩] ++ state21
theorem checked22 : replayWithCorners facts clauses state21 steps22 = some state22 := by
  decide +kernel

def kept23 : List Endpoint := [⟨345, true, (83359/500000)⟩, ⟨234, true, (24733/200000)⟩, ⟨78, true, (1491/10000)⟩, ⟨378, true, (12361/62500)⟩, ⟨469, true, (361637/1000000)⟩, ⟨146, true, (312177/1000000)⟩, ⟨369, true, (353149/1000000)⟩, ⟨129, true, (374593/1000000)⟩, ⟨127, true, (302723/1000000)⟩, ⟨258, true, (196631/500000)⟩, ⟨125, true, (401289/1000000)⟩, ⟨249, true, (54577/125000)⟩, ⟨239, true, (197051/500000)⟩, ⟨239, false, (715221/1000000)⟩, ⟨123, true, (293157/1000000)⟩, ⟨89, true, (64203/125000)⟩, ⟨58, true, (1508/3125)⟩, ⟨14, true, (5198/15625)⟩, ⟨45, true, (218489/500000)⟩, ⟨79, false, (6168/15625)⟩, ⟨38, true, (11597/31250)⟩, ⟨37, true, (161529/500000)⟩, ⟨34, true, (398653/1000000)⟩, ⟨29, true, (383489/1000000)⟩, ⟨28, true, (78309/250000)⟩, ⟨789, true, (65471/500000)⟩, ⟨57, true, (201697/1000000)⟩, ⟨247, true, (20501/125000)⟩, ⟨368, true, (11569/62500)⟩, ⟨367, true, (68529/500000)⟩, ⟨145, true, (81647/500000)⟩, ⟨279, true, (34129/250000)⟩, ⟨268, true, (31809/250000)⟩, ⟨256, true, (26897/250000)⟩, ⟨46, true, (10423/100000)⟩, ⟨169, true, (188593/1000000)⟩, ⟨59, true, (10943/100000)⟩, ⟨48, true, (143061/1000000)⟩, ⟨259, true, (134249/1000000)⟩, ⟨359, true, (58953/500000)⟩, ⟨389, true, (2864/15625)⟩, ⟨358, true, (14967/100000)⟩, ⟨246, true, (177789/1000000)⟩, ⟨69, true, (197489/1000000)⟩, ⟨568, true, (181833/500000)⟩, ⟨456, true, (350801/1000000)⟩, ⟨37, false, (238901/500000)⟩, ⟨79, true, (30001/125000)⟩, ⟨478, true, (95813/1000000)⟩, ⟨579, true, (47657/500000)⟩, ⟨357, true, (122323/1000000)⟩, ⟨27, false, (21499/50000)⟩, ⟨568, false, (315047/500000)⟩, ⟨346, false, (250221/500000)⟩, ⟨148, true, (112449/1000000)⟩, ⟨368, false, (364857/1000000)⟩, ⟨149, false, (1755576091/3437500000)⟩, ⟨139, false, (69/100)⟩, ⟨358, false, (7115326219/13750000000)⟩, ⟨345, false, (5416969859/10000000000)⟩, ⟨129, false, (97858604699/171875000000)⟩, ⟨128, false, (573297750043/687500000000)⟩, ⟨125, false, (12571664809/15625000000)⟩, ⟨124, false, (433874069129/500000000000)⟩, ⟨245, false, (69/100)⟩, ⟨236, false, (299189707167/1000000000000)⟩, ⟨89, false, (428192231277/500000000000)⟩, ⟨58, false, (163881390267/200000000000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (348394583/429687500)⟩, ⟨38, false, (242376661589/440000000000)⟩, ⟨35, false, (33827/40000)⟩, ⟨34, false, (3896335503/5000000000)⟩, ⟨29, false, (6021394476839/11000000000000)⟩, ⟨28, false, (5498445916439/11000000000000)⟩, ⟨23, false, (299189707167/1000000000000)⟩, ⟨589, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨489, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (7125625981/15625000000)⟩, ⟨349, true, (51030296709/220000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨248, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨39, true, (347/500)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨35, true, (347/500)⟩, ⟨27, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked23 : references state22 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 29, 31, 32, 33, 35, 36, 37, 38, 39, 41, 46, 47, 49, 50, 52, 53, 54, 56, 58, 59, 63, 70, 71, 72, 74, 76, 78, 81, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134, 135, 136, 137, 138, 139] = some kept23 := by decide +kernel

def steps23 : List Step := [⟨.polynomial 109, [30], ⟨134, false, (418353/500000)⟩⟩, ⟨.barycentric ⟨(0,2,7), 6, 5,9, false⟩, [52, 89, 95, 103, 37, 39, 50], ⟨569, true, (26697/250000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [76, 34, 95, 104, 98, 29, 50], ⟨467, true, (53367/500000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 5,7, true⟩, [76, 90, 46, 105, 29, 93, 52], ⟨567, true, (5593/50000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 4,8, true⟩, [75, 54, 30, 25, 41, 90, 85], ⟨478, true, (100241/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 7,9, true⟩, [51, 34, 99, 103, 24, 87], ⟨679, false, (222981/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 0,5, true⟩, [76, 34, 99, 104, 106, 22], ⟨56, true, (49659/250000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 0,9, true⟩, [77, 35, 100, 105, 104, 22], ⟨69, true, (5097/25000)⟩⟩]
def state23 : List Endpoint := [⟨69, true, (5097/25000)⟩, ⟨56, true, (49659/250000)⟩, ⟨679, false, (222981/1000000)⟩, ⟨478, true, (100241/1000000)⟩, ⟨567, true, (5593/50000)⟩, ⟨467, true, (53367/500000)⟩, ⟨569, true, (26697/250000)⟩, ⟨134, false, (418353/500000)⟩] ++ kept23
theorem checked23 : replayWithCorners facts clauses kept23 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.barycentric ⟨(0,3,8), 6, 3,5, true⟩, [78, 36, 101, 106, 79, 49], ⟨356, false, (26743/50000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 3,9, true⟩, [79, 37, 102, 107, 78, 49], ⟨369, false, (506089/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 4,8, true⟩, [79, 16, 2, 108, 47, 96, 88], ⟨468, true, (28701/250000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 7, 0,2, true⟩, [80, 93, 58, 32, 86, 84], ⟨27, false, (20557/50000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 7, 0,5, false⟩, [81, 94, 59, 33, 83, 48], ⟨57, false, (589/1600)⟩⟩, ⟨.barycentric ⟨(0,3,9), 7, 2,3, false⟩, [82, 95, 60, 34, 117, 25], ⟨237, true, (41923/250000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 7, 2,9, false⟩, [83, 96, 61, 35, 37, 27], ⟨279, false, (304227/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 7, 3,5, false⟩, [84, 97, 62, 36, 115, 54], ⟨357, true, (6329/50000)⟩⟩]
def state24 : List Endpoint := [⟨357, true, (6329/50000)⟩, ⟨279, false, (304227/1000000)⟩, ⟨237, true, (41923/250000)⟩, ⟨57, false, (589/1600)⟩, ⟨27, false, (20557/50000)⟩, ⟨468, true, (28701/250000)⟩, ⟨369, false, (506089/1000000)⟩, ⟨356, false, (26743/50000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.barycentric ⟨(0,3,9), 7, 4,5, false⟩, [85, 98, 63, 37, 34, 16, 96], ⟨457, true, (6171/40000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 2,8, false⟩, [85, 0, 43, 113, 41, 108, 26], ⟨278, true, (182711/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 6,8, false⟩, [86, 1, 44, 114, 111, 7, 62], ⟨678, true, (67927/500000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 6,9, true⟩, [83, 2, 109, 46, 106, 23, 17], ⟨679, true, (33121/250000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 5,9, false⟩, [83, 25, 109, 62, 58, 100, 97], ⟨569, true, (107839/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 5,9, false⟩, [84, 100, 29, 48, 59, 101, 98], ⟨579, true, (4871/50000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 2,3, false⟩, [82, 57, 109, 111, 36, 34], ⟨236, true, (112257/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 2,4, false⟩, [83, 58, 110, 112, 115, 34], ⟨246, true, (46169/250000)⟩⟩]
def state25 : List Endpoint := [⟨246, true, (46169/250000)⟩, ⟨236, true, (112257/1000000)⟩, ⟨579, true, (4871/50000)⟩, ⟨569, true, (107839/1000000)⟩, ⟨679, true, (33121/250000)⟩, ⟨678, true, (67927/500000)⟩, ⟨278, true, (182711/1000000)⟩, ⟨457, true, (6171/40000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def steps26 : List Step := [⟨.barycentric ⟨(3,5,6), 7, 0,8, true⟩, [15, 20, 53, 8, 44, 91, 117], ⟨78, false, (70899/200000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 0,9, true⟩, [16, 21, 54, 9, 122, 61, 17], ⟨79, true, (127019/500000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 3,5, true⟩, [17, 22, 55, 10, 17], ⟨357, false, (142971/500000)⟩⟩, ⟨.barycentric ⟨(3,9,6), 7, 4,5, false⟩, [17, 7, 109, 56, 27, 72, 107], ⟨457, true, (159671/1000000)⟩⟩, ⟨.barycentric ⟨(3,9,6), 7, 5,8, true⟩, [18, 8, 110, 57, 69, 72, 104], ⟨578, true, (157573/1000000)⟩⟩, ⟨.polynomial 66, [131, 63, 5], ⟨24, true, (190953/500000)⟩⟩, ⟨.polynomial 67, [132, 23, 63], ⟨25, true, (49903/125000)⟩⟩, ⟨.polynomial 0, [133, 23, 118], ⟨29, true, (9747/25000)⟩⟩]
def state26 : List Endpoint := [⟨29, true, (9747/25000)⟩, ⟨25, true, (49903/125000)⟩, ⟨24, true, (190953/500000)⟩, ⟨578, true, (157573/1000000)⟩, ⟨457, true, (159671/1000000)⟩, ⟨357, false, (142971/500000)⟩, ⟨79, true, (127019/500000)⟩, ⟨78, false, (70899/200000)⟩] ++ state25
theorem checked26 : replayWithCorners facts clauses state25 steps26 = some state26 := by
  decide +kernel

def kept27 : List Endpoint := [⟨29, true, (9747/25000)⟩, ⟨25, true, (49903/125000)⟩, ⟨24, true, (190953/500000)⟩, ⟨578, true, (157573/1000000)⟩, ⟨457, true, (159671/1000000)⟩, ⟨357, false, (142971/500000)⟩, ⟨79, true, (127019/500000)⟩, ⟨78, false, (70899/200000)⟩, ⟨246, true, (46169/250000)⟩, ⟨236, true, (112257/1000000)⟩, ⟨579, true, (4871/50000)⟩, ⟨569, true, (107839/1000000)⟩, ⟨679, true, (33121/250000)⟩, ⟨678, true, (67927/500000)⟩, ⟨278, true, (182711/1000000)⟩, ⟨357, true, (6329/50000)⟩, ⟨279, false, (304227/1000000)⟩, ⟨237, true, (41923/250000)⟩, ⟨57, false, (589/1600)⟩, ⟨27, false, (20557/50000)⟩, ⟨468, true, (28701/250000)⟩, ⟨369, false, (506089/1000000)⟩, ⟨356, false, (26743/50000)⟩, ⟨679, false, (222981/1000000)⟩, ⟨478, true, (100241/1000000)⟩, ⟨567, true, (5593/50000)⟩, ⟨467, true, (53367/500000)⟩, ⟨134, false, (418353/500000)⟩, ⟨345, true, (83359/500000)⟩, ⟨234, true, (24733/200000)⟩, ⟨78, true, (1491/10000)⟩, ⟨378, true, (12361/62500)⟩, ⟨129, true, (374593/1000000)⟩, ⟨127, true, (302723/1000000)⟩, ⟨125, true, (401289/1000000)⟩, ⟨249, true, (54577/125000)⟩, ⟨14, true, (5198/15625)⟩, ⟨79, false, (6168/15625)⟩, ⟨38, true, (11597/31250)⟩, ⟨37, true, (161529/500000)⟩, ⟨34, true, (398653/1000000)⟩, ⟨789, true, (65471/500000)⟩, ⟨57, true, (201697/1000000)⟩, ⟨247, true, (20501/125000)⟩, ⟨145, true, (81647/500000)⟩, ⟨279, true, (34129/250000)⟩, ⟨59, true, (10943/100000)⟩, ⟨568, false, (315047/500000)⟩, ⟨346, false, (250221/500000)⟩, ⟨148, true, (112449/1000000)⟩, ⟨368, false, (364857/1000000)⟩, ⟨149, false, (1755576091/3437500000)⟩, ⟨139, false, (69/100)⟩, ⟨358, false, (7115326219/13750000000)⟩, ⟨345, false, (5416969859/10000000000)⟩, ⟨129, false, (97858604699/171875000000)⟩, ⟨128, false, (573297750043/687500000000)⟩, ⟨125, false, (12571664809/15625000000)⟩, ⟨124, false, (433874069129/500000000000)⟩, ⟨245, false, (69/100)⟩, ⟨236, false, (299189707167/1000000000000)⟩, ⟨89, false, (428192231277/500000000000)⟩, ⟨58, false, (163881390267/200000000000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (348394583/429687500)⟩, ⟨38, false, (242376661589/440000000000)⟩, ⟨35, false, (33827/40000)⟩, ⟨34, false, (3896335503/5000000000)⟩, ⟨29, false, (6021394476839/11000000000000)⟩, ⟨28, false, (5498445916439/11000000000000)⟩, ⟨23, false, (299189707167/1000000000000)⟩, ⟨589, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨489, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (7125625981/15625000000)⟩, ⟨349, true, (51030296709/220000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨39, true, (347/500)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨35, true, (347/500)⟩, ⟨27, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked27 : references state26 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 17, 18, 19, 20, 21, 22, 23, 26, 27, 28, 29, 31, 32, 33, 34, 35, 39, 40, 42, 43, 49, 51, 52, 53, 54, 57, 58, 59, 62, 63, 68, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134, 135, 136] = some kept27 := by decide +kernel

def steps27 : List Step := [⟨.polynomial 70, [64, 6, 77], ⟨37, false, (115943/250000)⟩⟩, ⟨.polynomial 110, [91, 43, 5], ⟨45, true, (14199/31250)⟩⟩, ⟨.polynomial 72, [44, 32, 5], ⟨58, true, (50837/100000)⟩⟩, ⟨.polynomial 73, [33, 9, 44], ⟨89, true, (1669/3125)⟩⟩, ⟨.polynomial 75, [13, 88, 82], ⟨123, true, (298257/1000000)⟩⟩, ⟨.polynomial 76, [22, 50, 82], ⟨239, true, (49651/125000)⟩⟩, ⟨.polynomial 111, [20, 51, 47], ⟨289, true, (450169/1000000)⟩⟩, ⟨.polynomial 81, [11, 33, 32], ⟨456, true, (75653/200000)⟩⟩]
def state27 : List Endpoint := [⟨456, true, (75653/200000)⟩, ⟨289, true, (450169/1000000)⟩, ⟨239, true, (49651/125000)⟩, ⟨123, true, (298257/1000000)⟩, ⟨89, true, (1669/3125)⟩, ⟨58, true, (50837/100000)⟩, ⟨45, true, (14199/31250)⟩, ⟨37, false, (115943/250000)⟩] ++ kept27
theorem checked27 : replayWithCorners facts clauses kept27 steps27 = some state27 := by
  decide +kernel

def steps28 : List Step := [⟨.polynomial 82, [33, 11, 21], ⟨568, true, (405287/1000000)⟩⟩, ⟨.polynomial 4, [103, 98, 102, 55, 73], ⟨15, true, (14657/125000)⟩⟩, ⟨.polynomial 5, [104, 97, 102, 7, 75], ⟨56, true, (202993/1000000)⟩⟩, ⟨.polynomial 83, [104, 7, 49, 100, 75], ⟨18, true, (226343/1000000)⟩⟩, ⟨.polynomial 6, [104, 8, 103, 99, 77], ⟨69, true, (103667/500000)⟩⟩, ⟨.polynomial 84, [8, 95, 7, 97, 68], ⟨236, true, (56799/500000)⟩⟩, ⟨.polynomial 11, [108, 95, 52, 42, 81], ⟨358, true, (81109/500000)⟩⟩, ⟨.polynomial 12, [53, 95, 106, 96, 82], ⟨389, true, (96643/500000)⟩⟩]
def state28 : List Endpoint := [⟨389, true, (96643/500000)⟩, ⟨358, true, (81109/500000)⟩, ⟨236, true, (56799/500000)⟩, ⟨69, true, (103667/500000)⟩, ⟨18, true, (226343/1000000)⟩, ⟨56, true, (202993/1000000)⟩, ⟨15, true, (14657/125000)⟩, ⟨568, true, (405287/1000000)⟩] ++ state27
theorem checked28 : replayWithCorners facts clauses state27 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.polynomial 112, [45, 65, 102, 97, 43], ⟨248, true, (46879/500000)⟩⟩, ⟨.polynomial 14, [103, 93, 0, 61, 76], ⟨148, true, (115727/1000000)⟩⟩, ⟨.polynomial 113, [112, 94, 16, 3, 80], ⟨345, true, (168717/1000000)⟩⟩, ⟨.polynomial 16, [113, 94, 65, 0, 82], ⟨359, true, (15037/125000)⟩⟩, ⟨.polynomial 18, [106, 92, 52, 64, 77], ⟨149, true, (78121/500000)⟩⟩, ⟨.polynomial 114, [116, 36, 60, 106, 39], ⟨237, true, (44387/250000)⟩⟩, ⟨.polynomial 115, [61, 32, 64, 99, 59], ⟨357, true, (31811/250000)⟩⟩, ⟨.polynomial 115, [60, 28, 65, 100, 62], ⟨579, false, (36417/125000)⟩⟩]
def state29 : List Endpoint := [⟨579, false, (36417/125000)⟩, ⟨357, true, (31811/250000)⟩, ⟨237, true, (44387/250000)⟩, ⟨149, true, (78121/500000)⟩, ⟨359, true, (15037/125000)⟩, ⟨345, true, (168717/1000000)⟩, ⟨148, true, (115727/1000000)⟩, ⟨248, true, (46879/500000)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.polynomial 20, [62, 100, 21, 105, 77], ⟨48, true, (158057/1000000)⟩⟩, ⟨.polynomial 21, [116, 97, 114, 5, 77], ⟨59, true, (13719/125000)⟩⟩, ⟨.polynomial 116, [61, 98, 58, 101, 77], ⟨259, true, (147719/1000000)⟩⟩, ⟨.polynomial 86, [38, 125, 109, 121, 0, 119, 91], ⟨256, true, (54457/500000)⟩⟩, ⟨.polynomial 22, [113, 119, 38, 126, 1, 67, 94], ⟨279, true, (143463/1000000)⟩⟩, ⟨.polynomial 25, [105, 68, 14, 119, 110, 71, 36], ⟨345, true, (180223/1000000)⟩⟩, ⟨.polynomial 89, [64, 117, 114, 27, 2, 18, 99], ⟨156, true, (109281/500000)⟩⟩, ⟨.polynomial 90, [115, 61, 114, 19, 64, 118, 100], ⟨167, true, (63087/500000)⟩⟩]
def state30 : List Endpoint := [⟨167, true, (63087/500000)⟩, ⟨156, true, (109281/500000)⟩, ⟨345, true, (180223/1000000)⟩, ⟨279, true, (143463/1000000)⟩, ⟨256, true, (54457/500000)⟩, ⟨259, true, (147719/1000000)⟩, ⟨59, true, (13719/125000)⟩, ⟨48, true, (158057/1000000)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

def steps31 : List Step := [⟨.polynomial 26, [116, 28, 114, 20, 64, 119, 101], ⟨169, true, (52793/250000)⟩⟩, ⟨.polynomial 91, [69, 118, 107, 34, 123, 67, 92], ⟨17, true, (152733/1000000)⟩⟩, ⟨.polynomial 92, [54, 131, 121, 120, 9, 118, 90], ⟨46, true, (107829/1000000)⟩⟩, ⟨.polynomial 93, [66, 131, 65, 21, 73, 118, 34], ⟨268, true, (75299/500000)⟩⟩, ⟨.polynomial 94, [108, 79, 15, 121, 111, 69, 52], ⟨145, true, (95219/500000)⟩⟩, ⟨.polynomial 95, [77, 119, 2, 31, 129, 72, 105], ⟨346, true, (220151/1000000)⟩⟩, ⟨.polynomial 30, [130, 9, 126, 32, 77, 120, 106], ⟨367, true, (73371/500000)⟩⟩, ⟨.polynomial 96, [131, 32, 126, 33, 77, 121, 107], ⟨368, true, (51753/250000)⟩⟩]
def state31 : List Endpoint := [⟨368, true, (51753/250000)⟩, ⟨367, true, (73371/500000)⟩, ⟨346, true, (220151/1000000)⟩, ⟨145, true, (95219/500000)⟩, ⟨268, true, (75299/500000)⟩, ⟨46, true, (107829/1000000)⟩, ⟨17, true, (152733/1000000)⟩, ⟨169, true, (52793/250000)⟩] ++ state30
theorem checked31 : replayWithCorners facts clauses state30 steps31 = some state31 := by
  decide +kernel

def kept32 : List Endpoint := [⟨368, true, (51753/250000)⟩, ⟨367, true, (73371/500000)⟩, ⟨346, true, (220151/1000000)⟩, ⟨145, true, (95219/500000)⟩, ⟨268, true, (75299/500000)⟩, ⟨46, true, (107829/1000000)⟩, ⟨17, true, (152733/1000000)⟩, ⟨169, true, (52793/250000)⟩, ⟨167, true, (63087/500000)⟩, ⟨156, true, (109281/500000)⟩, ⟨345, true, (180223/1000000)⟩, ⟨279, true, (143463/1000000)⟩, ⟨256, true, (54457/500000)⟩, ⟨259, true, (147719/1000000)⟩, ⟨59, true, (13719/125000)⟩, ⟨48, true, (158057/1000000)⟩, ⟨579, false, (36417/125000)⟩, ⟨357, true, (31811/250000)⟩, ⟨237, true, (44387/250000)⟩, ⟨359, true, (15037/125000)⟩, ⟨148, true, (115727/1000000)⟩, ⟨389, true, (96643/500000)⟩, ⟨358, true, (81109/500000)⟩, ⟨236, true, (56799/500000)⟩, ⟨69, true, (103667/500000)⟩, ⟨56, true, (202993/1000000)⟩, ⟨15, true, (14657/125000)⟩, ⟨568, true, (405287/1000000)⟩, ⟨456, true, (75653/200000)⟩, ⟨239, true, (49651/125000)⟩, ⟨37, false, (115943/250000)⟩, ⟨29, true, (9747/25000)⟩, ⟨24, true, (190953/500000)⟩, ⟨578, true, (157573/1000000)⟩, ⟨457, true, (159671/1000000)⟩, ⟨79, true, (127019/500000)⟩, ⟨246, true, (46169/250000)⟩, ⟨579, true, (4871/50000)⟩, ⟨569, true, (107839/1000000)⟩, ⟨679, true, (33121/250000)⟩, ⟨27, false, (20557/50000)⟩, ⟨369, false, (506089/1000000)⟩, ⟨356, false, (26743/50000)⟩, ⟨679, false, (222981/1000000)⟩, ⟨478, true, (100241/1000000)⟩, ⟨567, true, (5593/50000)⟩, ⟨467, true, (53367/500000)⟩, ⟨78, true, (1491/10000)⟩, ⟨378, true, (12361/62500)⟩, ⟨38, true, (11597/31250)⟩, ⟨568, false, (315047/500000)⟩, ⟨346, false, (250221/500000)⟩, ⟨368, false, (364857/1000000)⟩, ⟨149, false, (1755576091/3437500000)⟩, ⟨139, false, (69/100)⟩, ⟨358, false, (7115326219/13750000000)⟩, ⟨345, false, (5416969859/10000000000)⟩, ⟨129, false, (97858604699/171875000000)⟩, ⟨128, false, (573297750043/687500000000)⟩, ⟨124, false, (433874069129/500000000000)⟩, ⟨245, false, (69/100)⟩, ⟨236, false, (299189707167/1000000000000)⟩, ⟨89, false, (428192231277/500000000000)⟩, ⟨58, false, (163881390267/200000000000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (348394583/429687500)⟩, ⟨38, false, (242376661589/440000000000)⟩, ⟨35, false, (33827/40000)⟩, ⟨34, false, (3896335503/5000000000)⟩, ⟨29, false, (6021394476839/11000000000000)⟩, ⟨28, false, (5498445916439/11000000000000)⟩, ⟨23, false, (299189707167/1000000000000)⟩, ⟨589, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨489, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (7125625981/15625000000)⟩, ⟨349, true, (51030296709/220000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨39, true, (347/500)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨35, true, (347/500)⟩, ⟨27, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked32 : references state31 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 20, 22, 24, 25, 26, 27, 29, 30, 31, 32, 34, 39, 40, 42, 43, 44, 46, 48, 50, 51, 52, 59, 61, 62, 63, 64, 65, 66, 70, 71, 78, 87, 88, 90, 91, 92, 93, 94, 95, 96, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134, 135, 136, 137, 138] = some kept32 := by decide +kernel

def steps32 : List Step := [⟨.polynomial 31, [32, 78, 91, 29, 96, 81, 65], ⟨247, true, (8459/50000)⟩⟩, ⟨.polynomial 97, [26, 79, 46, 93, 90, 20, 42], ⟨57, true, (212801/1000000)⟩⟩, ⟨.polynomial 36, [97, 46, 24, 93, 51, 36, 65], ⟨347, true, (21953/125000)⟩⟩, ⟨.polynomial 117, [51, 41, 24, 48, 81, 30, 45], ⟨789, true, (150769/1000000)⟩⟩, ⟨.polynomial 40, [84, 92, 30, 4, 98, 31, 71], ⟨168, true, (53141/250000)⟩⟩, ⟨.polynomial 118, [104, 1, 34, 52, 36, 53, 70], ⟨278, true, (185437/1000000)⟩⟩, ⟨.polynomial 119, [16, 45, 34, 84, 8, 43, 48], ⟨479, true, (150511/1000000)⟩⟩, ⟨.polynomial 42, [104, 95, 11], ⟨28, true, (168299/500000)⟩⟩]
def state32 : List Endpoint := [⟨28, true, (168299/500000)⟩, ⟨479, true, (150511/1000000)⟩, ⟨278, true, (185437/1000000)⟩, ⟨168, true, (53141/250000)⟩, ⟨789, true, (150769/1000000)⟩, ⟨347, true, (21953/125000)⟩, ⟨57, true, (212801/1000000)⟩, ⟨247, true, (8459/50000)⟩] ++ kept32
theorem checked32 : replayWithCorners facts clauses kept32 steps32 = some state32 := by
  decide +kernel

def steps33 : List Step := [⟨.polynomial 43, [105, 32, 91], ⟨29, true, (196667/500000)⟩⟩, ⟨.polynomial 100, [102, 14, 11], ⟨34, true, (21049/50000)⟩⟩, ⟨.polynomial 44, [103, 99, 11], ⟨37, true, (166371/500000)⟩⟩, ⟨.polynomial 45, [104, 99, 11], ⟨38, true, (98253/250000)⟩⟩, ⟨.polynomial 46, [1, 77, 90], ⟨79, false, (96267/250000)⟩⟩, ⟨.polynomial 47, [104, 11, 47], ⟨45, true, (7273/15625)⟩⟩, ⟨.polynomial 101, [105, 20, 89], ⟨14, true, (338733/1000000)⟩⟩, ⟨.polynomial 48, [13, 62, 48], ⟨58, true, (259737/500000)⟩⟩]
def state33 : List Endpoint := [⟨58, true, (259737/500000)⟩, ⟨14, true, (338733/1000000)⟩, ⟨45, true, (7273/15625)⟩, ⟨79, false, (96267/250000)⟩, ⟨38, true, (98253/250000)⟩, ⟨37, true, (166371/500000)⟩, ⟨34, true, (21049/50000)⟩, ⟨29, true, (196667/500000)⟩] ++ state32
theorem checked33 : replayWithCorners facts clauses state32 steps33 = some state33 := by
  decide +kernel

def steps34 : List Step := [⟨.polynomial 49, [63, 51, 12], ⟨89, true, (553907/1000000)⟩⟩, ⟨.polynomial 50, [35, 103, 34], ⟨235, true, (12431/31250)⟩⟩, ⟨.polynomial 102, [41, 103, 97], ⟨123, true, (149799/500000)⟩⟩, ⟨.polynomial 103, [80, 102, 60], ⟨239, false, (712279/1000000)⟩⟩, ⟨.polynomial 51, [38, 31, 98], ⟨239, true, (414011/1000000)⟩⟩, ⟨.polynomial 52, [20, 32, 14], ⟨249, true, (231577/500000)⟩⟩, ⟨.polynomial 104, [34, 107, 31], ⟨125, true, (105119/250000)⟩⟩, ⟨.polynomial 54, [108, 107, 31], ⟨127, true, (156087/500000)⟩⟩]
def state34 : List Endpoint := [⟨127, true, (156087/500000)⟩, ⟨125, true, (105119/250000)⟩, ⟨249, true, (231577/500000)⟩, ⟨239, true, (414011/1000000)⟩, ⟨239, false, (712279/1000000)⟩, ⟨123, true, (149799/500000)⟩, ⟨235, true, (12431/31250)⟩, ⟨89, true, (553907/1000000)⟩] ++ state33
theorem checked34 : replayWithCorners facts clauses state33 steps34 = some state34 := by
  decide +kernel

def steps35 : List Step := [⟨.polynomial 55, [109, 28, 19], ⟨128, true, (228081/500000)⟩⟩, ⟨.polynomial 56, [110, 108, 32], ⟨129, true, (99293/250000)⟩⟩, ⟨.polynomial 57, [20, 37, 22], ⟨289, true, (479669/1000000)⟩⟩, ⟨.polynomial 59, [28, 105, 66], ⟨369, true, (186113/500000)⟩⟩, ⟨.polynomial 105, [103, 74, 36], ⟨146, true, (81477/250000)⟩⟩, ⟨.polynomial 61, [75, 22, 68], ⟨469, true, (389729/1000000)⟩⟩, ⟨.polynomial 120, [22, 70], ⟨278, true, (5033/25000)⟩⟩, ⟨.polynomial 65, [19, 61], ⟨378, true, (214841/1000000)⟩⟩]
def state35 : List Endpoint := [⟨378, true, (214841/1000000)⟩, ⟨278, true, (5033/25000)⟩, ⟨469, true, (389729/1000000)⟩, ⟨146, true, (81477/250000)⟩, ⟨369, true, (186113/500000)⟩, ⟨289, true, (479669/1000000)⟩, ⟨129, true, (99293/250000)⟩, ⟨128, true, (228081/500000)⟩] ++ state34
theorem checked35 : replayWithCorners facts clauses state34 steps35 = some state35 := by
  decide +kernel

def steps36 : List Step := [⟨.polynomial 106, [21, 98], ⟨78, true, (15357/100000)⟩⟩, ⟨.polynomial 107, [15, 93], ⟨234, true, (64743/500000)⟩⟩, ⟨.polynomial 121, [77, 50], ⟨569, false, (311769/1000000)⟩⟩, ⟨.polynomial 108, [63, 77], ⟨345, true, (90247/500000)⟩⟩, ⟨.polynomial 109, [39], ⟨134, false, (404781/500000)⟩⟩, ⟨.barycentric ⟨(0,2,7), 6, 5,9, false⟩, [77, 121, 126, 134, 51, 50, 74], ⟨569, true, (111587/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 5,7, true⟩, [107, 121, 62, 135, 36, 124, 75], ⟨567, true, (14263/125000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 4,8, true⟩, [106, 56, 37, 28, 54, 121, 116], ⟨478, true, (25697/250000)⟩⟩]
def state36 : List Endpoint := [⟨478, true, (25697/250000)⟩, ⟨567, true, (14263/125000)⟩, ⟨569, true, (111587/1000000)⟩, ⟨134, false, (404781/500000)⟩, ⟨345, true, (90247/500000)⟩, ⟨569, false, (311769/1000000)⟩, ⟨234, true, (64743/500000)⟩, ⟨78, true, (15357/100000)⟩] ++ state35
theorem checked36 : replayWithCorners facts clauses state35 steps36 = some state36 := by
  decide +kernel

def kept37 : List Endpoint := [⟨478, true, (25697/250000)⟩, ⟨567, true, (14263/125000)⟩, ⟨569, true, (111587/1000000)⟩, ⟨134, false, (404781/500000)⟩, ⟨345, true, (90247/500000)⟩, ⟨569, false, (311769/1000000)⟩, ⟨234, true, (64743/500000)⟩, ⟨78, true, (15357/100000)⟩, ⟨378, true, (214841/1000000)⟩, ⟨278, true, (5033/25000)⟩, ⟨469, true, (389729/1000000)⟩, ⟨146, true, (81477/250000)⟩, ⟨369, true, (186113/500000)⟩, ⟨289, true, (479669/1000000)⟩, ⟨129, true, (99293/250000)⟩, ⟨128, true, (228081/500000)⟩, ⟨127, true, (156087/500000)⟩, ⟨125, true, (105119/250000)⟩, ⟨249, true, (231577/500000)⟩, ⟨239, true, (414011/1000000)⟩, ⟨239, false, (712279/1000000)⟩, ⟨123, true, (149799/500000)⟩, ⟨89, true, (553907/1000000)⟩, ⟨58, true, (259737/500000)⟩, ⟨14, true, (338733/1000000)⟩, ⟨45, true, (7273/15625)⟩, ⟨79, false, (96267/250000)⟩, ⟨38, true, (98253/250000)⟩, ⟨37, true, (166371/500000)⟩, ⟨34, true, (21049/50000)⟩, ⟨29, true, (196667/500000)⟩, ⟨479, true, (150511/1000000)⟩, ⟨789, true, (150769/1000000)⟩, ⟨347, true, (21953/125000)⟩, ⟨57, true, (212801/1000000)⟩, ⟨247, true, (8459/50000)⟩, ⟨368, true, (51753/250000)⟩, ⟨367, true, (73371/500000)⟩, ⟨145, true, (95219/500000)⟩, ⟨169, true, (52793/250000)⟩, ⟨279, true, (143463/1000000)⟩, ⟨256, true, (54457/500000)⟩, ⟨259, true, (147719/1000000)⟩, ⟨59, true, (13719/125000)⟩, ⟨48, true, (158057/1000000)⟩, ⟨359, true, (15037/125000)⟩, ⟨148, true, (115727/1000000)⟩, ⟨389, true, (96643/500000)⟩, ⟨358, true, (81109/500000)⟩, ⟨568, true, (405287/1000000)⟩, ⟨456, true, (75653/200000)⟩, ⟨37, false, (115943/250000)⟩, ⟨79, true, (127019/500000)⟩, ⟨246, true, (46169/250000)⟩, ⟨568, false, (315047/500000)⟩, ⟨346, false, (250221/500000)⟩, ⟨368, false, (364857/1000000)⟩, ⟨149, false, (1755576091/3437500000)⟩, ⟨139, false, (69/100)⟩, ⟨358, false, (7115326219/13750000000)⟩, ⟨345, false, (5416969859/10000000000)⟩, ⟨129, false, (97858604699/171875000000)⟩, ⟨128, false, (573297750043/687500000000)⟩, ⟨124, false, (433874069129/500000000000)⟩, ⟨245, false, (69/100)⟩, ⟨89, false, (428192231277/500000000000)⟩, ⟨58, false, (163881390267/200000000000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (348394583/429687500)⟩, ⟨38, false, (242376661589/440000000000)⟩, ⟨35, false, (33827/40000)⟩, ⟨34, false, (3896335503/5000000000)⟩, ⟨29, false, (6021394476839/11000000000000)⟩, ⟨28, false, (5498445916439/11000000000000)⟩, ⟨23, false, (299189707167/1000000000000)⟩, ⟨589, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨489, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨349, true, (51030296709/220000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨39, true, (347/500)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨35, true, (347/500)⟩, ⟨27, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked37 : references state36 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 23, 24, 25, 26, 27, 28, 29, 30, 31, 33, 36, 37, 38, 39, 40, 41, 43, 47, 51, 52, 53, 54, 55, 59, 60, 61, 62, 67, 68, 70, 75, 76, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134, 135, 136, 137, 138, 139] = some kept37 := by decide +kernel

def steps37 : List Step := [⟨.barycentric ⟨(0,3,7), 6, 7,9, true⟩, [51, 37, 91, 95, 26, 81], ⟨679, false, (13249/62500)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 0,5, true⟩, [70, 37, 91, 96, 98, 24], ⟨56, true, (51217/250000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 0,9, true⟩, [71, 38, 92, 97, 96, 24], ⟨69, true, (210681/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 3,5, true⟩, [72, 39, 93, 98, 73, 51], ⟨356, false, (532741/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 3,9, true⟩, [73, 40, 94, 99, 72, 51], ⟨369, false, (504403/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,7, false⟩, [74, 41, 95, 100, 98, 38, 5], ⟨467, true, (108601/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 4,8, true⟩, [74, 18, 3, 101, 50, 90, 83], ⟨468, true, (61433/500000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 7, 0,2, true⟩, [75, 88, 59, 35, 81, 79], ⟨27, false, (203423/500000)⟩⟩]
def state37 : List Endpoint := [⟨27, false, (203423/500000)⟩, ⟨468, true, (61433/500000)⟩, ⟨467, true, (108601/1000000)⟩, ⟨369, false, (504403/1000000)⟩, ⟨356, false, (532741/1000000)⟩, ⟨69, true, (210681/1000000)⟩, ⟨56, true, (51217/250000)⟩, ⟨679, false, (13249/62500)⟩] ++ kept37
theorem checked37 : replayWithCorners facts clauses kept37 steps37 = some state37 := by
  decide +kernel

def steps38 : List Step := [⟨.barycentric ⟨(0,3,9), 7, 2,3, false⟩, [76, 89, 60, 36, 109, 27], ⟨237, true, (18057/100000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 7, 2,9, false⟩, [77, 90, 61, 37, 39, 29], ⟨279, false, (293159/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 7, 3,5, false⟩, [78, 91, 62, 38, 107, 55], ⟨357, true, (128969/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 7, 4,5, false⟩, [79, 92, 63, 39, 36, 15, 90], ⟨457, true, (32627/200000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 6,8, false⟩, [79, 0, 46, 105, 102, 5, 61], ⟨678, true, (144301/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 6,9, true⟩, [77, 1, 101, 48, 98, 23, 15], ⟨679, true, (137551/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 5,9, false⟩, [77, 25, 101, 67, 56, 93, 90], ⟨569, true, (113551/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 5,9, false⟩, [78, 93, 31, 50, 57, 94, 91], ⟨579, true, (6179/62500)⟩⟩]
def state38 : List Endpoint := [⟨579, true, (6179/62500)⟩, ⟨569, true, (113551/1000000)⟩, ⟨679, true, (137551/1000000)⟩, ⟨678, true, (144301/1000000)⟩, ⟨457, true, (32627/200000)⟩, ⟨357, true, (128969/1000000)⟩, ⟨279, false, (293159/1000000)⟩, ⟨237, true, (18057/100000)⟩] ++ state37
theorem checked38 : replayWithCorners facts clauses state37 steps38 = some state38 := by
  decide +kernel

def steps39 : List Step := [⟨.barycentric ⟨(2,9,1), 6, 2,3, false⟩, [77, 55, 101, 103, 37, 35], ⟨236, true, (116561/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 2,4, false⟩, [78, 56, 102, 104, 106, 35], ⟨246, true, (189011/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 2,8, false⟩, [79, 57, 103, 105, 33, 31], ⟨268, true, (7643/50000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 0,8, true⟩, [15, 20, 56, 8, 46, 85, 109], ⟨78, false, (338847/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 0,9, true⟩, [16, 21, 57, 9, 114, 63, 17], ⟨79, true, (259321/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 3,5, true⟩, [17, 22, 58, 10, 17], ⟨357, false, (54379/200000)⟩⟩, ⟨.barycentric ⟨(3,9,6), 7, 4,5, false⟩, [17, 8, 103, 59, 26, 72, 101], ⟨457, true, (33891/200000)⟩⟩, ⟨.barycentric ⟨(3,9,6), 7, 5,8, true⟩, [18, 9, 104, 60, 71, 72, 98], ⟨578, true, (84727/500000)⟩⟩]
def state39 : List Endpoint := [⟨578, true, (84727/500000)⟩, ⟨457, true, (33891/200000)⟩, ⟨357, false, (54379/200000)⟩, ⟨79, true, (259321/1000000)⟩, ⟨78, false, (338847/1000000)⟩, ⟨268, true, (7643/50000)⟩, ⟨246, true, (189011/1000000)⟩, ⟨236, true, (116561/1000000)⟩] ++ state38
theorem checked39 : replayWithCorners facts clauses state38 steps39 = some state39 := by
  decide +kernel

def steps40 : List Step := [⟨.polynomial 67, [123, 22, 65], ⟨25, true, (203391/500000)⟩⟩, ⟨.polynomial 68, [124, 115, 6], ⟨28, true, (16943/50000)⟩⟩, ⟨.polynomial 70, [94, 5, 107], ⟨37, false, (458489/1000000)⟩⟩, ⟨.polynomial 110, [120, 61, 4], ⟨45, true, (59407/125000)⟩⟩, ⟨.polynomial 72, [62, 35, 4], ⟨58, true, (21433/40000)⟩⟩, ⟨.polynomial 73, [36, 8, 61], ⟨89, true, (28183/50000)⟩⟩, ⟨.polynomial 75, [13, 117, 112], ⟨123, true, (302561/1000000)⟩⟩, ⟨.polynomial 76, [22, 71, 112], ⟨239, true, (417033/1000000)⟩⟩]
def state40 : List Endpoint := [⟨239, true, (417033/1000000)⟩, ⟨123, true, (302561/1000000)⟩, ⟨89, true, (28183/50000)⟩, ⟨58, true, (21433/40000)⟩, ⟨45, true, (59407/125000)⟩, ⟨37, false, (458489/1000000)⟩, ⟨28, true, (16943/50000)⟩, ⟨25, true, (203391/500000)⟩] ++ state39
theorem checked40 : replayWithCorners facts clauses state39 steps40 = some state40 := by
  decide +kernel

def kept41 : List Endpoint := [⟨239, true, (417033/1000000)⟩, ⟨123, true, (302561/1000000)⟩, ⟨89, true, (28183/50000)⟩, ⟨58, true, (21433/40000)⟩, ⟨45, true, (59407/125000)⟩, ⟨37, false, (458489/1000000)⟩, ⟨28, true, (16943/50000)⟩, ⟨25, true, (203391/500000)⟩, ⟨578, true, (84727/500000)⟩, ⟨457, true, (33891/200000)⟩, ⟨357, false, (54379/200000)⟩, ⟨79, true, (259321/1000000)⟩, ⟨78, false, (338847/1000000)⟩, ⟨246, true, (189011/1000000)⟩, ⟨579, true, (6179/62500)⟩, ⟨569, true, (113551/1000000)⟩, ⟨679, true, (137551/1000000)⟩, ⟨678, true, (144301/1000000)⟩, ⟨357, true, (128969/1000000)⟩, ⟨279, false, (293159/1000000)⟩, ⟨27, false, (203423/500000)⟩, ⟨468, true, (61433/500000)⟩, ⟨467, true, (108601/1000000)⟩, ⟨369, false, (504403/1000000)⟩, ⟨356, false, (532741/1000000)⟩, ⟨679, false, (13249/62500)⟩, ⟨478, true, (25697/250000)⟩, ⟨567, true, (14263/125000)⟩, ⟨134, false, (404781/500000)⟩, ⟨345, true, (90247/500000)⟩, ⟨569, false, (311769/1000000)⟩, ⟨234, true, (64743/500000)⟩, ⟨78, true, (15357/100000)⟩, ⟨378, true, (214841/1000000)⟩, ⟨278, true, (5033/25000)⟩, ⟨129, true, (99293/250000)⟩, ⟨127, true, (156087/500000)⟩, ⟨125, true, (105119/250000)⟩, ⟨249, true, (231577/500000)⟩, ⟨14, true, (338733/1000000)⟩, ⟨79, false, (96267/250000)⟩, ⟨38, true, (98253/250000)⟩, ⟨37, true, (166371/500000)⟩, ⟨34, true, (21049/50000)⟩, ⟨479, true, (150511/1000000)⟩, ⟨789, true, (150769/1000000)⟩, ⟨57, true, (212801/1000000)⟩, ⟨247, true, (8459/50000)⟩, ⟨367, true, (73371/500000)⟩, ⟨145, true, (95219/500000)⟩, ⟨169, true, (52793/250000)⟩, ⟨279, true, (143463/1000000)⟩, ⟨59, true, (13719/125000)⟩, ⟨148, true, (115727/1000000)⟩, ⟨568, false, (315047/500000)⟩, ⟨346, false, (250221/500000)⟩, ⟨368, false, (364857/1000000)⟩, ⟨149, false, (1755576091/3437500000)⟩, ⟨139, false, (69/100)⟩, ⟨358, false, (7115326219/13750000000)⟩, ⟨345, false, (5416969859/10000000000)⟩, ⟨129, false, (97858604699/171875000000)⟩, ⟨128, false, (573297750043/687500000000)⟩, ⟨124, false, (433874069129/500000000000)⟩, ⟨245, false, (69/100)⟩, ⟨89, false, (428192231277/500000000000)⟩, ⟨58, false, (163881390267/200000000000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (348394583/429687500)⟩, ⟨38, false, (242376661589/440000000000)⟩, ⟨35, false, (33827/40000)⟩, ⟨34, false, (3896335503/5000000000)⟩, ⟨29, false, (6021394476839/11000000000000)⟩, ⟨28, false, (5498445916439/11000000000000)⟩, ⟨589, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨349, true, (51030296709/220000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨39, true, (347/500)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨35, true, (347/500)⟩, ⟨27, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked41 : references state40 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 16, 17, 18, 19, 21, 22, 24, 25, 26, 27, 28, 31, 32, 33, 35, 36, 37, 38, 39, 40, 41, 46, 48, 49, 50, 56, 58, 59, 60, 61, 63, 64, 66, 67, 69, 70, 71, 72, 75, 78, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 107, 108, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133] = some kept41 := by decide +kernel

def steps41 : List Step := [⟨.polynomial 79, [86, 34, 8], ⟨258, true, (231887/500000)⟩⟩, ⟨.polynomial 111, [35, 52, 46], ⟨289, true, (7743/15625)⟩⟩, ⟨.polynomial 122, [20, 50, 29], ⟨356, true, (77963/200000)⟩⟩, ⟨.polynomial 81, [12, 25, 30], ⟨456, true, (2451/6250)⟩⟩, ⟨.polynomial 123, [26, 48, 20], ⟨469, true, (396663/1000000)⟩⟩, ⟨.polynomial 82, [32, 13, 22], ⟨568, true, (427859/1000000)⟩⟩, ⟨.polynomial 83, [100, 8, 47, 96, 74], ⟨18, true, (119517/500000)⟩⟩, ⟨.polynomial 6, [100, 9, 99, 95, 76], ⟨69, true, (26541/125000)⟩⟩]
def state41 : List Endpoint := [⟨69, true, (26541/125000)⟩, ⟨18, true, (119517/500000)⟩, ⟨568, true, (427859/1000000)⟩, ⟨469, true, (396663/1000000)⟩, ⟨456, true, (2451/6250)⟩, ⟨356, true, (77963/200000)⟩, ⟨289, true, (7743/15625)⟩, ⟨258, true, (231887/500000)⟩] ++ kept41
theorem checked41 : replayWithCorners facts clauses kept41 steps41 = some state41 := by
  decide +kernel

def steps42 : List Step := [⟨.polynomial 84, [9, 91, 8, 93, 69], ⟨236, true, (117539/1000000)⟩⟩, ⟨.polynomial 11, [104, 91, 50, 38, 80], ⟨358, true, (173853/1000000)⟩⟩, ⟨.polynomial 12, [51, 91, 102, 92, 81], ⟨389, true, (199807/1000000)⟩⟩, ⟨.polynomial 112, [42, 64, 98, 93, 39], ⟨248, true, (49117/500000)⟩⟩, ⟨.polynomial 14, [99, 90, 0, 61, 76], ⟨148, true, (120651/1000000)⟩⟩, ⟨.polynomial 16, [108, 90, 65, 42, 80], ⟨359, true, (15281/125000)⟩⟩, ⟨.polynomial 124, [107, 8, 102, 11, 70], ⟨56, true, (10421/50000)⟩⟩, ⟨.polynomial 125, [111, 94, 57, 66, 55], ⟨237, true, (191351/1000000)⟩⟩]
def state42 : List Endpoint := [⟨237, true, (191351/1000000)⟩, ⟨56, true, (10421/50000)⟩, ⟨359, true, (15281/125000)⟩, ⟨148, true, (120651/1000000)⟩, ⟨248, true, (49117/500000)⟩, ⟨389, true, (199807/1000000)⟩, ⟨358, true, (173853/1000000)⟩, ⟨236, true, (117539/1000000)⟩] ++ state41
theorem checked42 : replayWithCorners facts clauses state41 steps42 = some state42 := by
  decide +kernel

def steps43 : List Step := [⟨.polynomial 115, [58, 30, 62, 95, 56], ⟨357, true, (17103/125000)⟩⟩, ⟨.polynomial 115, [57, 27, 63, 96, 59], ⟨579, false, (31897/125000)⟩⟩, ⟨.polynomial 20, [59, 96, 21, 100, 77], ⟨48, true, (10433/62500)⟩⟩, ⟨.polynomial 21, [111, 94, 109, 5, 77], ⟨59, true, (1719/15625)⟩⟩, ⟨.polynomial 116, [58, 95, 55, 97, 77], ⟨259, true, (156663/1000000)⟩⟩, ⟨.polynomial 126, [98, 71, 16, 96, 51], ⟨149, true, (36263/200000)⟩⟩, ⟨.polynomial 86, [37, 121, 105, 117, 1, 115, 90], ⟨256, true, (22119/200000)⟩⟩, ⟨.polynomial 22, [109, 115, 37, 122, 2, 65, 93], ⟨279, true, (148833/1000000)⟩⟩]
def state43 : List Endpoint := [⟨279, true, (148833/1000000)⟩, ⟨256, true, (22119/200000)⟩, ⟨149, true, (36263/200000)⟩, ⟨259, true, (156663/1000000)⟩, ⟨59, true, (1719/15625)⟩, ⟨48, true, (10433/62500)⟩, ⟨579, false, (31897/125000)⟩, ⟨357, true, (17103/125000)⟩] ++ state42
theorem checked43 : replayWithCorners facts clauses state42 steps43 = some state43 := by
  decide +kernel

def steps44 : List Step := [⟨.polynomial 25, [102, 66, 14, 115, 106, 70, 36], ⟨345, true, (39489/200000)⟩⟩, ⟨.polynomial 89, [62, 113, 110, 28, 2, 18, 98], ⟨156, true, (230809/1000000)⟩⟩, ⟨.polynomial 90, [111, 58, 110, 19, 62, 114, 99], ⟨167, true, (1049/8000)⟩⟩, ⟨.polynomial 26, [112, 29, 110, 20, 62, 115, 100], ⟨169, true, (111619/500000)⟩⟩, ⟨.polynomial 91, [67, 114, 104, 35, 119, 65, 92], ⟨17, true, (31431/200000)⟩⟩, ⟨.polynomial 92, [50, 127, 117, 116, 10, 114, 91], ⟨46, true, (54859/500000)⟩⟩, ⟨.polynomial 94, [105, 77, 8, 116, 107, 66, 49], ⟨145, true, (210221/1000000)⟩⟩, ⟨.polynomial 95, [74, 114, 1, 31, 124, 69, 103], ⟨346, true, (233797/1000000)⟩⟩]
def state44 : List Endpoint := [⟨346, true, (233797/1000000)⟩, ⟨145, true, (210221/1000000)⟩, ⟨46, true, (54859/500000)⟩, ⟨17, true, (31431/200000)⟩, ⟨169, true, (111619/500000)⟩, ⟨167, true, (1049/8000)⟩, ⟨156, true, (230809/1000000)⟩, ⟨345, true, (39489/200000)⟩] ++ state43
theorem checked44 : replayWithCorners facts clauses state43 steps44 = some state44 := by
  decide +kernel

def kept45 : List Endpoint := [⟨346, true, (233797/1000000)⟩, ⟨145, true, (210221/1000000)⟩, ⟨46, true, (54859/500000)⟩, ⟨17, true, (31431/200000)⟩, ⟨169, true, (111619/500000)⟩, ⟨167, true, (1049/8000)⟩, ⟨156, true, (230809/1000000)⟩, ⟨345, true, (39489/200000)⟩, ⟨279, true, (148833/1000000)⟩, ⟨256, true, (22119/200000)⟩, ⟨259, true, (156663/1000000)⟩, ⟨59, true, (1719/15625)⟩, ⟨48, true, (10433/62500)⟩, ⟨579, false, (31897/125000)⟩, ⟨357, true, (17103/125000)⟩, ⟨237, true, (191351/1000000)⟩, ⟨56, true, (10421/50000)⟩, ⟨359, true, (15281/125000)⟩, ⟨148, true, (120651/1000000)⟩, ⟨389, true, (199807/1000000)⟩, ⟨358, true, (173853/1000000)⟩, ⟨236, true, (117539/1000000)⟩, ⟨69, true, (26541/125000)⟩, ⟨568, true, (427859/1000000)⟩, ⟨456, true, (2451/6250)⟩, ⟨289, true, (7743/15625)⟩, ⟨258, true, (231887/500000)⟩, ⟨239, true, (417033/1000000)⟩, ⟨45, true, (59407/125000)⟩, ⟨37, false, (458489/1000000)⟩, ⟨28, true, (16943/50000)⟩, ⟨25, true, (203391/500000)⟩, ⟨578, true, (84727/500000)⟩, ⟨457, true, (33891/200000)⟩, ⟨79, true, (259321/1000000)⟩, ⟨246, true, (189011/1000000)⟩, ⟨579, true, (6179/62500)⟩, ⟨569, true, (113551/1000000)⟩, ⟨679, true, (137551/1000000)⟩, ⟨27, false, (203423/500000)⟩, ⟨467, true, (108601/1000000)⟩, ⟨369, false, (504403/1000000)⟩, ⟨356, false, (532741/1000000)⟩, ⟨679, false, (13249/62500)⟩, ⟨478, true, (25697/250000)⟩, ⟨567, true, (14263/125000)⟩, ⟨78, true, (15357/100000)⟩, ⟨378, true, (214841/1000000)⟩, ⟨38, true, (98253/250000)⟩, ⟨37, true, (166371/500000)⟩, ⟨568, false, (315047/500000)⟩, ⟨346, false, (250221/500000)⟩, ⟨368, false, (364857/1000000)⟩, ⟨149, false, (1755576091/3437500000)⟩, ⟨358, false, (7115326219/13750000000)⟩, ⟨345, false, (5416969859/10000000000)⟩, ⟨129, false, (97858604699/171875000000)⟩, ⟨128, false, (573297750043/687500000000)⟩, ⟨124, false, (433874069129/500000000000)⟩, ⟨245, false, (69/100)⟩, ⟨89, false, (428192231277/500000000000)⟩, ⟨58, false, (163881390267/200000000000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (348394583/429687500)⟩, ⟨38, false, (242376661589/440000000000)⟩, ⟨35, false, (33827/40000)⟩, ⟨34, false, (3896335503/5000000000)⟩, ⟨29, false, (6021394476839/11000000000000)⟩, ⟨28, false, (5498445916439/11000000000000)⟩, ⟨589, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨39, true, (347/500)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨35, true, (347/500)⟩, ⟨27, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked45 : references state44 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 14, 15, 16, 17, 18, 19, 21, 22, 23, 24, 26, 28, 30, 31, 32, 36, 37, 38, 39, 40, 41, 43, 45, 46, 47, 48, 52, 54, 55, 56, 57, 58, 59, 64, 65, 73, 74, 86, 87, 88, 89, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131] = some kept45 := by decide +kernel

def steps45 : List Step := [⟨.polynomial 30, [87, 8, 83, 27, 49, 77, 67], ⟨367, true, (38167/250000)⟩⟩, ⟨.polynomial 96, [88, 26, 83, 28, 49, 78, 68], ⟨368, true, (221813/1000000)⟩⟩, ⟨.polynomial 127, [30, 49, 75, 51, 14, 16, 63], ⟨347, true, (95123/500000)⟩⟩, ⟨.polynomial 97, [19, 77, 48, 89, 86, 20, 44], ⟨57, true, (217961/1000000)⟩⟩, ⟨.polynomial 128, [35, 48, 30, 89, 34, 37, 65], ⟨247, true, (173741/1000000)⟩⟩, ⟨.polynomial 117, [52, 42, 24, 50, 79, 28, 47], ⟨789, true, (81639/500000)⟩⟩, ⟨.polynomial 119, [13, 44, 30, 80, 6, 42, 48], ⟨479, true, (6513/40000)⟩⟩, ⟨.polynomial 100, [94, 9, 7], ⟨34, true, (87303/200000)⟩⟩]
def state45 : List Endpoint := [⟨34, true, (87303/200000)⟩, ⟨479, true, (6513/40000)⟩, ⟨789, true, (81639/500000)⟩, ⟨247, true, (173741/1000000)⟩, ⟨57, true, (217961/1000000)⟩, ⟨347, true, (95123/500000)⟩, ⟨368, true, (221813/1000000)⟩, ⟨367, true, (38167/250000)⟩] ++ kept45
theorem checked45 : replayWithCorners facts clauses kept45 steps45 = some state45 := by
  decide +kernel

def steps46 : List Step := [⟨.polynomial 44, [95, 91, 7], ⟨37, true, (84667/250000)⟩⟩, ⟨.polynomial 45, [96, 91, 7], ⟨38, true, (407813/1000000)⟩⟩, ⟨.polynomial 46, [1, 73, 84], ⟨79, false, (189571/500000)⟩⟩, ⟨.polynomial 47, [96, 7, 44], ⟨45, true, (15013/31250)⟩⟩, ⟨.polynomial 101, [97, 15, 83], ⟨14, true, (68631/200000)⟩⟩, ⟨.polynomial 48, [9, 59, 45], ⟨58, true, (108197/200000)⟩⟩, ⟨.polynomial 49, [60, 48, 8], ⟨89, true, (576169/1000000)⟩⟩, ⟨.polynomial 50, [30, 95, 29], ⟨235, true, (16847/40000)⟩⟩]
def state46 : List Endpoint := [⟨235, true, (16847/40000)⟩, ⟨89, true, (576169/1000000)⟩, ⟨58, true, (108197/200000)⟩, ⟨14, true, (68631/200000)⟩, ⟨45, true, (15013/31250)⟩, ⟨79, false, (189571/500000)⟩, ⟨38, true, (407813/1000000)⟩, ⟨37, true, (84667/250000)⟩] ++ state45
theorem checked46 : replayWithCorners facts clauses state45 steps46 = some state46 := by
  decide +kernel

def steps47 : List Step := [⟨.polynomial 102, [37, 95, 91], ⟨123, true, (303539/1000000)⟩⟩, ⟨.polynomial 51, [32, 25, 91], ⟨239, true, (13537/31250)⟩⟩, ⟨.polynomial 52, [13, 26, 11], ⟨249, true, (485399/1000000)⟩⟩, ⟨.polynomial 104, [28, 98, 25], ⟨125, true, (108601/250000)⟩⟩, ⟨.polynomial 54, [99, 98, 25], ⟨127, true, (2537/8000)⟩⟩, ⟨.polynomial 56, [100, 98, 25], ⟨129, true, (204619/500000)⟩⟩, ⟨.polynomial 58, [36, 21, 67], ⟨356, true, (100899/250000)⟩⟩, ⟨.polynomial 59, [22, 97, 61], ⟨369, true, (383219/1000000)⟩⟩]
def state47 : List Endpoint := [⟨369, true, (383219/1000000)⟩, ⟨356, true, (100899/250000)⟩, ⟨129, true, (204619/500000)⟩, ⟨127, true, (2537/8000)⟩, ⟨125, true, (108601/250000)⟩, ⟨249, true, (485399/1000000)⟩, ⟨239, true, (13537/31250)⟩, ⟨123, true, (303539/1000000)⟩] ++ state46
theorem checked47 : replayWithCorners facts clauses state46 steps47 = some state47 := by
  decide +kernel

def steps48 : List Step := [⟨.polynomial 105, [95, 64, 29], ⟨146, true, (166363/500000)⟩⟩, ⟨.polynomial 61, [65, 18, 63], ⟨469, true, (408977/1000000)⟩⟩, ⟨.polynomial 65, [16, 55], ⟨378, true, (225039/1000000)⟩⟩, ⟨.polynomial 106, [18, 91], ⟨78, true, (31261/200000)⟩⟩, ⟨.polynomial 107, [12, 87], ⟨234, true, (68549/500000)⟩⟩, ⟨.polynomial 121, [72, 42], ⟨569, false, (56487/200000)⟩⟩, ⟨.polynomial 109, [31], ⟨134, false, (789779/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,7), 6, 5,9, false⟩, [70, 109, 114, 122, 42, 41, 67], ⟨569, true, (917/8000)⟩⟩]
def state48 : List Endpoint := [⟨569, true, (917/8000)⟩, ⟨134, false, (789779/1000000)⟩, ⟨569, false, (56487/200000)⟩, ⟨234, true, (68549/500000)⟩, ⟨78, true, (31261/200000)⟩, ⟨378, true, (225039/1000000)⟩, ⟨469, true, (408977/1000000)⟩, ⟨146, true, (166363/500000)⟩] ++ state47
theorem checked48 : replayWithCorners facts clauses state47 steps48 = some state48 := by
  decide +kernel

def steps49 : List Step := [⟨.barycentric ⟨(0,2,9), 6, 5,7, true⟩, [99, 109, 54, 123, 28, 112, 68], ⟨567, true, (57613/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 4,8, true⟩, [98, 10, 49, 120, 45, 109, 106], ⟨468, true, (128281/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 4,8, true⟩, [99, 48, 30, 25, 46, 110, 107], ⟨478, true, (104961/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 7,9, true⟩, [64, 34, 118, 122, 24, 109], ⟨679, false, (51617/250000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 0,5, true⟩, [100, 34, 118, 123, 125, 22], ⟨56, true, (417/2000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 0,9, true⟩, [101, 35, 119, 124, 123, 22], ⟨69, true, (5361/25000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 3,5, true⟩, [102, 36, 120, 125, 103, 58], ⟨356, false, (530777/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 3,7, true⟩, [103, 37, 121, 126, 68, 12], ⟨367, false, (53137/200000)⟩⟩]
def state49 : List Endpoint := [⟨367, false, (53137/200000)⟩, ⟨356, false, (530777/1000000)⟩, ⟨69, true, (5361/25000)⟩, ⟨56, true, (417/2000)⟩, ⟨679, false, (51617/250000)⟩, ⟨478, true, (104961/1000000)⟩, ⟨468, true, (128281/1000000)⟩, ⟨567, true, (57613/500000)⟩] ++ state48
theorem checked49 : replayWithCorners facts clauses state48 steps49 = some state49 := by
  decide +kernel

def kept50 : List Endpoint := [⟨367, false, (53137/200000)⟩, ⟨356, false, (530777/1000000)⟩, ⟨69, true, (5361/25000)⟩, ⟨56, true, (417/2000)⟩, ⟨679, false, (51617/250000)⟩, ⟨478, true, (104961/1000000)⟩, ⟨468, true, (128281/1000000)⟩, ⟨567, true, (57613/500000)⟩, ⟨569, true, (917/8000)⟩, ⟨134, false, (789779/1000000)⟩, ⟨569, false, (56487/200000)⟩, ⟨234, true, (68549/500000)⟩, ⟨78, true, (31261/200000)⟩, ⟨378, true, (225039/1000000)⟩, ⟨469, true, (408977/1000000)⟩, ⟨146, true, (166363/500000)⟩, ⟨369, true, (383219/1000000)⟩, ⟨356, true, (100899/250000)⟩, ⟨129, true, (204619/500000)⟩, ⟨127, true, (2537/8000)⟩, ⟨125, true, (108601/250000)⟩, ⟨249, true, (485399/1000000)⟩, ⟨239, true, (13537/31250)⟩, ⟨123, true, (303539/1000000)⟩, ⟨14, true, (68631/200000)⟩, ⟨45, true, (15013/31250)⟩, ⟨79, false, (189571/500000)⟩, ⟨38, true, (407813/1000000)⟩, ⟨37, true, (84667/250000)⟩, ⟨34, true, (87303/200000)⟩, ⟨479, true, (6513/40000)⟩, ⟨789, true, (81639/500000)⟩, ⟨247, true, (173741/1000000)⟩, ⟨57, true, (217961/1000000)⟩, ⟨347, true, (95123/500000)⟩, ⟨368, true, (221813/1000000)⟩, ⟨367, true, (38167/250000)⟩, ⟨145, true, (210221/1000000)⟩, ⟨46, true, (54859/500000)⟩, ⟨169, true, (111619/500000)⟩, ⟨345, true, (39489/200000)⟩, ⟨279, true, (148833/1000000)⟩, ⟨256, true, (22119/200000)⟩, ⟨259, true, (156663/1000000)⟩, ⟨59, true, (1719/15625)⟩, ⟨357, true, (17103/125000)⟩, ⟨359, true, (15281/125000)⟩, ⟨148, true, (120651/1000000)⟩, ⟨389, true, (199807/1000000)⟩, ⟨358, true, (173853/1000000)⟩, ⟨568, true, (427859/1000000)⟩, ⟨456, true, (2451/6250)⟩, ⟨79, true, (259321/1000000)⟩, ⟨246, true, (189011/1000000)⟩, ⟨568, false, (315047/500000)⟩, ⟨346, false, (250221/500000)⟩, ⟨368, false, (364857/1000000)⟩, ⟨149, false, (1755576091/3437500000)⟩, ⟨358, false, (7115326219/13750000000)⟩, ⟨345, false, (5416969859/10000000000)⟩, ⟨129, false, (97858604699/171875000000)⟩, ⟨128, false, (573297750043/687500000000)⟩, ⟨124, false, (433874069129/500000000000)⟩, ⟨245, false, (69/100)⟩, ⟨89, false, (428192231277/500000000000)⟩, ⟨58, false, (163881390267/200000000000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (348394583/429687500)⟩, ⟨38, false, (242376661589/440000000000)⟩, ⟨35, false, (33827/40000)⟩, ⟨34, false, (3896335503/5000000000)⟩, ⟨29, false, (6021394476839/11000000000000)⟩, ⟨28, false, (5498445916439/11000000000000)⟩, ⟨589, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨39, true, (347/500)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨27, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked50 : references state49 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 41, 42, 44, 47, 48, 49, 50, 51, 54, 57, 58, 59, 60, 63, 64, 74, 75, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 130, 131, 132, 133] = some kept50 := by decide +kernel

def steps50 : List Step := [⟨.barycentric ⟨(0,3,8), 6, 3,9, true⟩, [68, 35, 86, 91, 67, 48], ⟨369, false, (251651/500000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,7, false⟩, [69, 36, 87, 92, 90, 35, 6], ⟨467, true, (111437/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 0,5, false⟩, [69, 18, 4, 93, 71, 46], ⟨56, false, (8409/25000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 7, 2,3, false⟩, [70, 81, 55, 31, 99, 25], ⟨237, true, (47901/250000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 7, 4,5, false⟩, [71, 82, 56, 32, 29, 44, 80], ⟨457, true, (170841/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 6,8, false⟩, [71, 0, 38, 94, 91, 11, 55], ⟨678, true, (149277/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 6,9, true⟩, [69, 1, 90, 38, 87, 20, 14], ⟨679, true, (141033/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 5,9, false⟩, [69, 22, 90, 60, 50, 83, 81], ⟨569, true, (11741/100000)⟩⟩]
def state50 : List Endpoint := [⟨569, true, (11741/100000)⟩, ⟨679, true, (141033/1000000)⟩, ⟨678, true, (149277/1000000)⟩, ⟨457, true, (170841/1000000)⟩, ⟨237, true, (47901/250000)⟩, ⟨56, false, (8409/25000)⟩, ⟨467, true, (111437/1000000)⟩, ⟨369, false, (251651/500000)⟩] ++ kept50
theorem checked50 : replayWithCorners facts clauses kept50 steps50 = some state50 := by
  decide +kernel

def steps51 : List Step := [⟨.barycentric ⟨(2,4,1), 7, 5,9, false⟩, [70, 83, 27, 40, 51, 84, 82], ⟨579, true, (99823/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 2,3, false⟩, [69, 48, 90, 92, 32, 31], ⟨236, true, (120337/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 2,4, false⟩, [70, 49, 91, 93, 95, 31], ⟨246, true, (48161/250000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 0,8, true⟩, [12, 18, 47, 56, 38, 76, 97], ⟨78, false, (31779/100000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 0,9, true⟩, [13, 19, 48, 57, 102, 56, 14], ⟨79, true, (263711/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 3,4, true⟩, [14, 20, 49, 58, 72, 68], ⟨347, false, (206733/500000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 3,5, true⟩, [15, 21, 50, 59, 15], ⟨357, false, (262883/1000000)⟩⟩, ⟨.barycentric ⟨(3,9,6), 7, 4,5, false⟩, [14, 8, 93, 51, 55, 66, 91], ⟨457, true, (35509/200000)⟩⟩]
def state51 : List Endpoint := [⟨457, true, (35509/200000)⟩, ⟨357, false, (262883/1000000)⟩, ⟨347, false, (206733/500000)⟩, ⟨79, true, (263711/1000000)⟩, ⟨78, false, (31779/100000)⟩, ⟨246, true, (48161/250000)⟩, ⟨236, true, (120337/1000000)⟩, ⟨579, true, (99823/1000000)⟩] ++ state50
theorem checked51 : replayWithCorners facts clauses state50 steps51 = some state51 := by
  decide +kernel

def steps52 : List Step := [⟨.barycentric ⟨(3,9,6), 7, 5,8, true⟩, [15, 9, 94, 52, 65, 66, 89], ⟨578, true, (177531/1000000)⟩⟩, ⟨.polynomial 66, [111, 55, 6], ⟨24, true, (197681/500000)⟩⟩, ⟨.polynomial 67, [112, 21, 60], ⟨25, true, (82419/200000)⟩⟩, ⟨.polynomial 129, [110, 22, 36], ⟨35, true, (88137/125000)⟩⟩, ⟨.polynomial 70, [48, 7, 98], ⟨39, true, (695379/1000000)⟩⟩, ⟨.polynomial 70, [88, 8, 99], ⟨37, false, (454099/1000000)⟩⟩, ⟨.polynomial 110, [111, 55, 6], ⟨45, true, (244253/500000)⟩⟩, ⟨.polynomial 130, [112, 10, 53], ⟨49, true, (32471/62500)⟩⟩]
def state52 : List Endpoint := [⟨49, true, (32471/62500)⟩, ⟨45, true, (244253/500000)⟩, ⟨37, false, (454099/1000000)⟩, ⟨39, true, (695379/1000000)⟩, ⟨35, true, (88137/125000)⟩, ⟨25, true, (82419/200000)⟩, ⟨24, true, (197681/500000)⟩, ⟨578, true, (177531/1000000)⟩] ++ state51
theorem checked52 : replayWithCorners facts clauses state51 steps52 = some state52 := by
  decide +kernel

def steps53 : List Step := [⟨.polynomial 72, [57, 36, 7], ⟨58, true, (551797/1000000)⟩⟩, ⟨.polynomial 73, [37, 12, 56], ⟨89, true, (291647/500000)⟩⟩, ⟨.polynomial 74, [22, 110, 71], ⟨235, true, (105357/250000)⟩⟩, ⟨.polynomial 75, [17, 110, 106], ⟨123, true, (306337/1000000)⟩⟩, ⟨.polynomial 76, [24, 69, 106], ⟨239, true, (433437/1000000)⟩⟩, ⟨.polynomial 122, [74, 65, 36], ⟨356, true, (202359/500000)⟩⟩, ⟨.polynomial 81, [14, 28, 37], ⟨456, true, (25263/62500)⟩⟩, ⟨.polynomial 123, [29, 61, 24], ⟨469, true, (83059/200000)⟩⟩]
def state53 : List Endpoint := [⟨469, true, (83059/200000)⟩, ⟨456, true, (25263/62500)⟩, ⟨356, true, (202359/500000)⟩, ⟨239, true, (433437/1000000)⟩, ⟨123, true, (306337/1000000)⟩, ⟨235, true, (105357/250000)⟩, ⟨89, true, (291647/500000)⟩, ⟨58, true, (551797/1000000)⟩] ++ state52
theorem checked53 : replayWithCorners facts clauses state52 steps53 = some state53 := by
  decide +kernel

def kept54 : List Endpoint := [⟨469, true, (83059/200000)⟩, ⟨456, true, (25263/62500)⟩, ⟨356, true, (202359/500000)⟩, ⟨239, true, (433437/1000000)⟩, ⟨123, true, (306337/1000000)⟩, ⟨235, true, (105357/250000)⟩, ⟨89, true, (291647/500000)⟩, ⟨58, true, (551797/1000000)⟩, ⟨49, true, (32471/62500)⟩, ⟨45, true, (244253/500000)⟩, ⟨37, false, (454099/1000000)⟩, ⟨39, true, (695379/1000000)⟩, ⟨35, true, (88137/125000)⟩, ⟨25, true, (82419/200000)⟩, ⟨24, true, (197681/500000)⟩, ⟨578, true, (177531/1000000)⟩, ⟨457, true, (35509/200000)⟩, ⟨357, false, (262883/1000000)⟩, ⟨347, false, (206733/500000)⟩, ⟨79, true, (263711/1000000)⟩, ⟨78, false, (31779/100000)⟩, ⟨579, true, (99823/1000000)⟩, ⟨569, true, (11741/100000)⟩, ⟨679, true, (141033/1000000)⟩, ⟨678, true, (149277/1000000)⟩, ⟨56, false, (8409/25000)⟩, ⟨467, true, (111437/1000000)⟩, ⟨369, false, (251651/500000)⟩, ⟨367, false, (53137/200000)⟩, ⟨356, false, (530777/1000000)⟩, ⟨679, false, (51617/250000)⟩, ⟨468, true, (128281/1000000)⟩, ⟨567, true, (57613/500000)⟩, ⟨134, false, (789779/1000000)⟩, ⟨569, false, (56487/200000)⟩, ⟨234, true, (68549/500000)⟩, ⟨78, true, (31261/200000)⟩, ⟨378, true, (225039/1000000)⟩, ⟨129, true, (204619/500000)⟩, ⟨127, true, (2537/8000)⟩, ⟨125, true, (108601/250000)⟩, ⟨249, true, (485399/1000000)⟩, ⟨14, true, (68631/200000)⟩, ⟨79, false, (189571/500000)⟩, ⟨38, true, (407813/1000000)⟩, ⟨37, true, (84667/250000)⟩, ⟨34, true, (87303/200000)⟩, ⟨57, true, (217961/1000000)⟩, ⟨145, true, (210221/1000000)⟩, ⟨169, true, (111619/500000)⟩, ⟨345, true, (39489/200000)⟩, ⟨279, true, (148833/1000000)⟩, ⟨59, true, (1719/15625)⟩, ⟨359, true, (15281/125000)⟩, ⟨148, true, (120651/1000000)⟩, ⟨568, false, (315047/500000)⟩, ⟨368, false, (364857/1000000)⟩, ⟨149, false, (1755576091/3437500000)⟩, ⟨358, false, (7115326219/13750000000)⟩, ⟨345, false, (5416969859/10000000000)⟩, ⟨129, false, (97858604699/171875000000)⟩, ⟨128, false, (573297750043/687500000000)⟩, ⟨124, false, (433874069129/500000000000)⟩, ⟨245, false, (69/100)⟩, ⟨89, false, (428192231277/500000000000)⟩, ⟨58, false, (163881390267/200000000000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (348394583/429687500)⟩, ⟨38, false, (242376661589/440000000000)⟩, ⟨35, false, (33827/40000)⟩, ⟨34, false, (3896335503/5000000000)⟩, ⟨29, false, (6021394476839/11000000000000)⟩, ⟨28, false, (5498445916439/11000000000000)⟩, ⟨589, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨27, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked54 : references state53 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 23, 24, 25, 26, 29, 30, 31, 32, 33, 36, 38, 39, 41, 42, 43, 44, 45, 50, 51, 52, 53, 56, 58, 59, 60, 61, 65, 69, 71, 72, 73, 76, 78, 79, 86, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 123, 124, 125, 126, 127, 128] = some kept54 := by decide +kernel

def steps54 : List Step := [⟨.polynomial 82, [32, 15, 24], ⟨568, true, (221017/500000)⟩⟩, ⟨.polynomial 83, [92, 7, 45, 89, 68], ⟨18, true, (3867/15625)⟩⟩, ⟨.polynomial 6, [92, 8, 13, 88, 70], ⟨69, true, (1727/8000)⟩⟩, ⟨.polynomial 84, [7, 84, 6, 86, 63], ⟨236, true, (24167/200000)⟩⟩, ⟨.polynomial 11, [16, 84, 48, 54, 74], ⟨358, true, (46869/250000)⟩⟩, ⟨.polynomial 131, [49, 58, 16, 0, 74], ⟨389, true, (213109/1000000)⟩⟩, ⟨.polynomial 112, [41, 60, 91, 86, 39], ⟨248, true, (20533/200000)⟩⟩, ⟨.polynomial 14, [92, 84, 0, 55, 70], ⟨148, true, (124817/1000000)⟩⟩]
def state54 : List Endpoint := [⟨148, true, (124817/1000000)⟩, ⟨248, true, (20533/200000)⟩, ⟨389, true, (213109/1000000)⟩, ⟨358, true, (46869/250000)⟩, ⟨236, true, (24167/200000)⟩, ⟨69, true, (1727/8000)⟩, ⟨18, true, (3867/15625)⟩, ⟨568, true, (221017/500000)⟩] ++ kept54
theorem checked54 : replayWithCorners facts clauses kept54 steps54 = some state54 := by
  decide +kernel

def steps55 : List Step := [⟨.polynomial 16, [20, 84, 60, 58, 74], ⟨359, true, (25303/200000)⟩⟩, ⟨.polynomial 124, [99, 8, 95, 11, 65], ⟨56, true, (26979/125000)⟩⟩, ⟨.polynomial 124, [100, 9, 96, 12, 35], ⟨368, true, (117059/500000)⟩⟩, ⟨.polynomial 125, [103, 89, 56, 62, 54], ⟨237, true, (10069/50000)⟩⟩, ⟨.polynomial 115, [57, 33, 59, 90, 55], ⟨357, true, (14263/100000)⟩⟩, ⟨.polynomial 115, [56, 30, 60, 91, 58], ⟨579, false, (234447/1000000)⟩⟩, ⟨.polynomial 132, [1, 38, 51, 46, 42], ⟨578, true, (35547/200000)⟩⟩, ⟨.polynomial 20, [59, 92, 22, 95, 73], ⟨48, true, (86229/500000)⟩⟩]
def state55 : List Endpoint := [⟨48, true, (86229/500000)⟩, ⟨578, true, (35547/200000)⟩, ⟨579, false, (234447/1000000)⟩, ⟨357, true, (14263/100000)⟩, ⟨237, true, (10069/50000)⟩, ⟨368, true, (117059/500000)⟩, ⟨56, true, (26979/125000)⟩, ⟨359, true, (25303/200000)⟩] ++ state54
theorem checked55 : replayWithCorners facts clauses state54 steps55 = some state55 := by
  decide +kernel

def steps56 : List Step := [⟨.polynomial 133, [24, 90, 104, 92, 73], ⟨59, true, (111541/1000000)⟩⟩, ⟨.polynomial 116, [58, 91, 55, 93, 74], ⟨259, true, (162911/1000000)⟩⟩, ⟨.polynomial 126, [94, 67, 18, 92, 52], ⟨149, true, (42051/200000)⟩⟩, ⟨.polynomial 86, [41, 114, 100, 31, 1, 109, 86], ⟨256, true, (113027/1000000)⟩⟩, ⟨.polynomial 22, [104, 31, 41, 115, 2, 65, 89], ⟨279, true, (15269/100000)⟩⟩, ⟨.polynomial 25, [98, 66, 16, 110, 101, 68, 41], ⟨345, true, (217759/1000000)⟩⟩, ⟨.polynomial 89, [62, 108, 105, 29, 2, 20, 94], ⟨156, true, (119723/500000)⟩⟩, ⟨.polynomial 90, [106, 59, 105, 21, 62, 109, 95], ⟨167, true, (8383/62500)⟩⟩]
def state56 : List Endpoint := [⟨167, true, (8383/62500)⟩, ⟨156, true, (119723/500000)⟩, ⟨345, true, (217759/1000000)⟩, ⟨279, true, (15269/100000)⟩, ⟨256, true, (113027/1000000)⟩, ⟨149, true, (42051/200000)⟩, ⟨259, true, (162911/1000000)⟩, ⟨59, true, (111541/1000000)⟩] ++ state55
theorem checked56 : replayWithCorners facts clauses state55 steps56 = some state56 := by
  decide +kernel

def steps57 : List Step := [⟨.polynomial 26, [107, 30, 105, 22, 62, 110, 96], ⟨169, true, (57677/250000)⟩⟩, ⟨.polynomial 91, [67, 109, 100, 38, 114, 65, 88], ⟨17, true, (20043/125000)⟩⟩, ⟨.polynomial 92, [57, 120, 112, 111, 10, 109, 87], ⟨46, true, (110939/1000000)⟩⟩, ⟨.polynomial 95, [73, 108, 0, 30, 117, 68, 98], ⟨346, true, (24447/100000)⟩⟩, ⟨.polynomial 30, [118, 7, 115, 31, 73, 109, 99], ⟨367, true, (157117/1000000)⟩⟩, ⟨.polynomial 134, [43, 16, 118, 34, 121, 7, 98], ⟨247, true, (184867/1000000)⟩⟩, ⟨.polynomial 127, [39, 67, 107, 75, 14, 17, 95], ⟨347, true, (101309/500000)⟩⟩, ⟨.polynomial 97, [21, 109, 63, 42, 118, 22, 58], ⟨57, true, (111229/500000)⟩⟩]
def state57 : List Endpoint := [⟨57, true, (111229/500000)⟩, ⟨347, true, (101309/500000)⟩, ⟨247, true, (184867/1000000)⟩, ⟨367, true, (157117/1000000)⟩, ⟨346, true, (24447/100000)⟩, ⟨46, true, (110939/1000000)⟩, ⟨17, true, (20043/125000)⟩, ⟨169, true, (57677/250000)⟩] ++ state56
theorem checked57 : replayWithCorners facts clauses state56 steps57 = some state57 := by
  decide +kernel

def kept58 : List Endpoint := [⟨57, true, (111229/500000)⟩, ⟨347, true, (101309/500000)⟩, ⟨247, true, (184867/1000000)⟩, ⟨367, true, (157117/1000000)⟩, ⟨346, true, (24447/100000)⟩, ⟨46, true, (110939/1000000)⟩, ⟨17, true, (20043/125000)⟩, ⟨169, true, (57677/250000)⟩, ⟨167, true, (8383/62500)⟩, ⟨156, true, (119723/500000)⟩, ⟨345, true, (217759/1000000)⟩, ⟨279, true, (15269/100000)⟩, ⟨256, true, (113027/1000000)⟩, ⟨149, true, (42051/200000)⟩, ⟨259, true, (162911/1000000)⟩, ⟨59, true, (111541/1000000)⟩, ⟨48, true, (86229/500000)⟩, ⟨578, true, (35547/200000)⟩, ⟨579, false, (234447/1000000)⟩, ⟨357, true, (14263/100000)⟩, ⟨237, true, (10069/50000)⟩, ⟨368, true, (117059/500000)⟩, ⟨56, true, (26979/125000)⟩, ⟨359, true, (25303/200000)⟩, ⟨148, true, (124817/1000000)⟩, ⟨389, true, (213109/1000000)⟩, ⟨358, true, (46869/250000)⟩, ⟨236, true, (24167/200000)⟩, ⟨69, true, (1727/8000)⟩, ⟨568, true, (221017/500000)⟩, ⟨456, true, (25263/62500)⟩, ⟨37, false, (454099/1000000)⟩, ⟨457, true, (35509/200000)⟩, ⟨347, false, (206733/500000)⟩, ⟨79, true, (263711/1000000)⟩, ⟨579, true, (99823/1000000)⟩, ⟨569, true, (11741/100000)⟩, ⟨679, true, (141033/1000000)⟩, ⟨678, true, (149277/1000000)⟩, ⟨467, true, (111437/1000000)⟩, ⟨356, false, (530777/1000000)⟩, ⟨679, false, (51617/250000)⟩, ⟨567, true, (57613/500000)⟩, ⟨78, true, (31261/200000)⟩, ⟨378, true, (225039/1000000)⟩, ⟨568, false, (315047/500000)⟩, ⟨368, false, (364857/1000000)⟩, ⟨149, false, (1755576091/3437500000)⟩, ⟨358, false, (7115326219/13750000000)⟩, ⟨345, false, (5416969859/10000000000)⟩, ⟨129, false, (97858604699/171875000000)⟩, ⟨128, false, (573297750043/687500000000)⟩, ⟨124, false, (433874069129/500000000000)⟩, ⟨245, false, (69/100)⟩, ⟨89, false, (428192231277/500000000000)⟩, ⟨58, false, (163881390267/200000000000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (348394583/429687500)⟩, ⟨38, false, (242376661589/440000000000)⟩, ⟨35, false, (33827/40000)⟩, ⟨29, false, (6021394476839/11000000000000)⟩, ⟨28, false, (5498445916439/11000000000000)⟩, ⟨589, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨27, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked58 : references state57 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 26, 27, 28, 29, 31, 33, 42, 48, 50, 51, 53, 54, 55, 56, 58, 61, 62, 64, 68, 69, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127] = some kept58 := by decide +kernel

def steps58 : List Step := [⟨.polynomial 117, [44, 36, 25, 42, 67, 29, 40], ⟨789, true, (86747/500000)⟩⟩, ⟨.polynomial 135, [64, 40, 14, 43, 66, 9, 42], ⟨145, true, (4559/20000)⟩⟩, ⟨.polynomial 119, [12, 39, 32, 69, 6, 37, 42], ⟨479, true, (174661/1000000)⟩⟩, ⟨.polynomial 136, [85, 25, 15], ⟨25, true, (421859/1000000)⟩⟩, ⟨.polynomial 137, [35, 82, 37], ⟨34, false, (154913/200000)⟩⟩, ⟨.polynomial 44, [84, 81, 8], ⟨37, true, (343117/1000000)⟩⟩, ⟨.polynomial 45, [85, 81, 27], ⟨38, true, (210059/500000)⟩⟩, ⟨.polynomial 46, [1, 64, 74], ⟨79, false, (374693/1000000)⟩⟩]
def state58 : List Endpoint := [⟨79, false, (374693/1000000)⟩, ⟨38, true, (210059/500000)⟩, ⟨37, true, (343117/1000000)⟩, ⟨34, false, (154913/200000)⟩, ⟨25, true, (421859/1000000)⟩, ⟨479, true, (174661/1000000)⟩, ⟨145, true, (4559/20000)⟩, ⟨789, true, (86747/500000)⟩] ++ kept58
theorem checked58 : replayWithCorners facts clauses kept58 steps58 = some state58 := by
  decide +kernel

def steps59 : List Step := [⟨.polynomial 46, [2, 42, 75], ⟨39, true, (174957/250000)⟩⟩, ⟨.polynomial 47, [87, 9, 41], ⟨45, true, (493003/1000000)⟩⟩, ⟨.polynomial 101, [88, 16, 74], ⟨14, true, (43293/125000)⟩⟩, ⟨.polynomial 49, [54, 45, 10], ⟨89, true, (59351/100000)⟩⟩, ⟨.polynomial 50, [32, 85, 31], ⟨235, true, (43701/100000)⟩⟩, ⟨.polynomial 102, [40, 85, 81], ⟨123, true, (61367/200000)⟩⟩, ⟨.polynomial 51, [34, 25, 81], ⟨239, true, (44707/100000)⟩⟩, ⟨.polynomial 52, [17, 26, 12], ⟨249, true, (256109/500000)⟩⟩]
def state59 : List Endpoint := [⟨249, true, (256109/500000)⟩, ⟨239, true, (44707/100000)⟩, ⟨123, true, (61367/200000)⟩, ⟨235, true, (43701/100000)⟩, ⟨89, true, (59351/100000)⟩, ⟨14, true, (43293/125000)⟩, ⟨45, true, (493003/1000000)⟩, ⟨39, true, (174957/250000)⟩] ++ state58
theorem checked59 : replayWithCorners facts clauses state58 steps59 = some state59 := by
  decide +kernel

def steps60 : List Step := [⟨.polynomial 104, [28, 88, 25], ⟨125, true, (445473/1000000)⟩⟩, ⟨.polynomial 54, [89, 88, 25], ⟨127, true, (5002/15625)⟩⟩, ⟨.polynomial 56, [90, 88, 25], ⟨129, true, (104177/250000)⟩⟩, ⟨.polynomial 58, [38, 22, 61], ⟨356, true, (414973/1000000)⟩⟩, ⟨.polynomial 59, [23, 87, 57], ⟨369, true, (7823/20000)⟩⟩, ⟨.polynomial 61, [60, 18, 58], ⟨469, true, (427131/1000000)⟩⟩, ⟨.polynomial 62, [64, 39, 60], ⟨568, true, (221119/500000)⟩⟩, ⟨.polynomial 65, [16, 54], ⟨378, true, (7301/31250)⟩⟩]
def state60 : List Endpoint := [⟨378, true, (7301/31250)⟩, ⟨568, true, (221119/500000)⟩, ⟨469, true, (427131/1000000)⟩, ⟨369, true, (7823/20000)⟩, ⟨356, true, (414973/1000000)⟩, ⟨129, true, (104177/250000)⟩, ⟨127, true, (5002/15625)⟩, ⟨125, true, (445473/1000000)⟩] ++ state59
theorem checked60 : replayWithCorners facts clauses state59 steps60 = some state60 := by
  decide +kernel

def steps61 : List Step := [⟨.polynomial 106, [18, 82], ⟨78, true, (79179/500000)⟩⟩, ⟨.polynomial 107, [12, 78], ⟨234, true, (35563/250000)⟩⟩, ⟨.polynomial 121, [67, 44], ⟨569, false, (133927/500000)⟩⟩, ⟨.polynomial 109, [25], ⟨134, false, (15441/20000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 5,7, true⟩, [88, 98, 56, 110, 28, 101, 63], ⟨567, true, (116153/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 4,8, true⟩, [88, 9, 51, 108, 45, 98, 95], ⟨468, true, (13199/100000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 4,8, true⟩, [89, 49, 30, 24, 46, 99, 96], ⟨478, true, (106401/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 7,9, true⟩, [62, 34, 107, 110, 23, 98], ⟨679, false, (50543/250000)⟩⟩]
def state61 : List Endpoint := [⟨679, false, (50543/250000)⟩, ⟨478, true, (106401/1000000)⟩, ⟨468, true, (13199/100000)⟩, ⟨567, true, (116153/1000000)⟩, ⟨134, false, (15441/20000)⟩, ⟨569, false, (133927/500000)⟩, ⟨234, true, (35563/250000)⟩, ⟨78, true, (79179/500000)⟩] ++ state60
theorem checked61 : replayWithCorners facts clauses state60 steps61 = some state61 := by
  decide +kernel

def steps62 : List Step := [⟨.barycentric ⟨(0,3,8), 6, 0,9, true⟩, [90, 53, 107, 111, 23, 20], ⟨69, true, (218351/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 3,4, true⟩, [91, 54, 108, 112, 28, 102], ⟨346, false, (31083/62500)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 3,5, true⟩, [92, 55, 109, 113, 93, 60], ⟨356, false, (528477/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 3,7, true⟩, [93, 56, 110, 114, 66, 11], ⟨367, false, (130663/500000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,7, false⟩, [94, 57, 111, 115, 114, 37, 5], ⟨467, true, (113769/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 0,5, false⟩, [94, 16, 4, 116, 96, 52], ⟨56, false, (327913/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 3,9, true⟩, [95, 17, 5, 117, 95], ⟨369, false, (499459/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 7, 4,5, false⟩, [96, 106, 73, 33, 29, 49, 104], ⟨457, true, (179457/1000000)⟩⟩]
def state62 : List Endpoint := [⟨457, true, (179457/1000000)⟩, ⟨369, false, (499459/1000000)⟩, ⟨56, false, (327913/1000000)⟩, ⟨467, true, (113769/1000000)⟩, ⟨367, false, (130663/500000)⟩, ⟨356, false, (528477/1000000)⟩, ⟨346, false, (31083/62500)⟩, ⟨69, true, (218351/1000000)⟩] ++ state61
theorem checked62 : replayWithCorners facts clauses state61 steps62 = some state62 := by
  decide +kernel

def kept63 : List Endpoint := [⟨457, true, (179457/1000000)⟩, ⟨369, false, (499459/1000000)⟩, ⟨56, false, (327913/1000000)⟩, ⟨467, true, (113769/1000000)⟩, ⟨367, false, (130663/500000)⟩, ⟨356, false, (528477/1000000)⟩, ⟨346, false, (31083/62500)⟩, ⟨69, true, (218351/1000000)⟩, ⟨679, false, (50543/250000)⟩, ⟨468, true, (13199/100000)⟩, ⟨567, true, (116153/1000000)⟩, ⟨134, false, (15441/20000)⟩, ⟨569, false, (133927/500000)⟩, ⟨234, true, (35563/250000)⟩, ⟨78, true, (79179/500000)⟩, ⟨378, true, (7301/31250)⟩, ⟨568, true, (221119/500000)⟩, ⟨469, true, (427131/1000000)⟩, ⟨356, true, (414973/1000000)⟩, ⟨129, true, (104177/250000)⟩, ⟨127, true, (5002/15625)⟩, ⟨125, true, (445473/1000000)⟩, ⟨249, true, (256109/500000)⟩, ⟨239, true, (44707/100000)⟩, ⟨123, true, (61367/200000)⟩, ⟨235, true, (43701/100000)⟩, ⟨14, true, (43293/125000)⟩, ⟨39, true, (174957/250000)⟩, ⟨79, false, (374693/1000000)⟩, ⟨38, true, (210059/500000)⟩, ⟨37, true, (343117/1000000)⟩, ⟨34, false, (154913/200000)⟩, ⟨25, true, (421859/1000000)⟩, ⟨479, true, (174661/1000000)⟩, ⟨145, true, (4559/20000)⟩, ⟨789, true, (86747/500000)⟩, ⟨57, true, (111229/500000)⟩, ⟨247, true, (184867/1000000)⟩, ⟨367, true, (157117/1000000)⟩, ⟨46, true, (110939/1000000)⟩, ⟨169, true, (57677/250000)⟩, ⟨345, true, (217759/1000000)⟩, ⟨279, true, (15269/100000)⟩, ⟨259, true, (162911/1000000)⟩, ⟨59, true, (111541/1000000)⟩, ⟨357, true, (14263/100000)⟩, ⟨56, true, (26979/125000)⟩, ⟨359, true, (25303/200000)⟩, ⟨148, true, (124817/1000000)⟩, ⟨358, true, (46869/250000)⟩, ⟨456, true, (25263/62500)⟩, ⟨569, true, (11741/100000)⟩, ⟨568, false, (315047/500000)⟩, ⟨368, false, (364857/1000000)⟩, ⟨149, false, (1755576091/3437500000)⟩, ⟨358, false, (7115326219/13750000000)⟩, ⟨345, false, (5416969859/10000000000)⟩, ⟨129, false, (97858604699/171875000000)⟩, ⟨128, false, (573297750043/687500000000)⟩, ⟨124, false, (433874069129/500000000000)⟩, ⟨245, false, (69/100)⟩, ⟨89, false, (428192231277/500000000000)⟩, ⟨58, false, (163881390267/200000000000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (348394583/429687500)⟩, ⟨38, false, (242376661589/440000000000)⟩, ⟨35, false, (33827/40000)⟩, ⟨29, false, (6021394476839/11000000000000)⟩, ⟨28, false, (5498445916439/11000000000000)⟩, ⟨589, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨27, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked63 : references state62 [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 12, 13, 14, 15, 16, 17, 18, 20, 21, 22, 23, 24, 25, 26, 27, 29, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 42, 43, 45, 47, 50, 51, 54, 55, 59, 62, 63, 64, 66, 70, 76, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124] = some kept63 := by decide +kernel

def steps63 : List Step := [⟨.barycentric ⟨(0,4,5), 7, 6,8, false⟩, [63, 0, 36, 85, 82, 9, 16], ⟨678, true, (152641/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 6,9, true⟩, [61, 1, 81, 38, 78, 18, 52], ⟨679, true, (5783/40000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 5,9, false⟩, [61, 73, 22, 39, 45, 74, 72], ⟨579, true, (25123/250000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 2,3, false⟩, [60, 43, 80, 82, 27, 26], ⟨236, true, (15393/125000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 2,4, false⟩, [61, 44, 81, 83, 85, 26], ⟨246, true, (7881/40000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 0,8, true⟩, [10, 15, 43, 50, 34, 67, 87], ⟨78, false, (150363/500000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 0,9, true⟩, [11, 16, 44, 51, 33, 50, 13], ⟨79, true, (134833/500000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 3,4, true⟩, [12, 17, 45, 52, 63, 13], ⟨347, false, (51333/125000)⟩⟩]
def state63 : List Endpoint := [⟨347, false, (51333/125000)⟩, ⟨79, true, (134833/500000)⟩, ⟨78, false, (150363/500000)⟩, ⟨246, true, (7881/40000)⟩, ⟨236, true, (15393/125000)⟩, ⟨579, true, (25123/250000)⟩, ⟨679, true, (5783/40000)⟩, ⟨678, true, (152641/1000000)⟩] ++ kept63
theorem checked63 : replayWithCorners facts clauses kept63 steps63 = some state63 := by
  decide +kernel

def steps64 : List Step := [⟨.barycentric ⟨(3,9,6), 7, 4,5, false⟩, [9, 6, 82, 46, 49, 58, 80], ⟨457, true, (9353/50000)⟩⟩, ⟨.barycentric ⟨(3,9,6), 7, 5,8, true⟩, [10, 7, 83, 47, 58, 25, 78], ⟨578, true, (1483/8000)⟩⟩, ⟨.polynomial 66, [99, 49, 5], ⟨24, true, (100241/250000)⟩⟩, ⟨.polynomial 129, [97, 57, 29], ⟨35, true, (144761/200000)⟩⟩, ⟨.polynomial 70, [42, 5, 86], ⟨39, true, (705783/1000000)⟩⟩, ⟨.polynomial 70, [77, 6, 87], ⟨37, false, (28009/62500)⟩⟩, ⟨.polynomial 110, [99, 50, 5], ⟨45, true, (251259/500000)⟩⟩, ⟨.polynomial 130, [100, 8, 48], ⟨49, true, (537327/1000000)⟩⟩]
def state64 : List Endpoint := [⟨49, true, (537327/1000000)⟩, ⟨45, true, (251259/500000)⟩, ⟨37, false, (28009/62500)⟩, ⟨39, true, (705783/1000000)⟩, ⟨35, true, (144761/200000)⟩, ⟨24, true, (100241/250000)⟩, ⟨578, true, (1483/8000)⟩, ⟨457, true, (9353/50000)⟩] ++ state63
theorem checked64 : replayWithCorners facts clauses state63 steps64 = some state64 := by
  decide +kernel

def steps65 : List Step := [⟨.polynomial 72, [52, 30, 6], ⟨58, true, (566191/1000000)⟩⟩, ⟨.polynomial 73, [31, 10, 52], ⟨89, true, (300759/500000)⟩⟩, ⟨.polynomial 75, [14, 97, 93], ⟨123, true, (38643/125000)⟩⟩, ⟨.polynomial 122, [64, 57, 29], ⟨356, true, (4159/10000)⟩⟩, ⟨.polynomial 81, [11, 23, 30], ⟨456, true, (208491/500000)⟩⟩, ⟨.polynomial 123, [24, 54, 19], ⟨469, true, (86601/200000)⟩⟩, ⟨.polynomial 82, [32, 12, 21], ⟨568, true, (454169/1000000)⟩⟩, ⟨.polynomial 83, [110, 5, 52, 107, 87], ⟨18, true, (25517/100000)⟩⟩]
def state65 : List Endpoint := [⟨18, true, (25517/100000)⟩, ⟨568, true, (454169/1000000)⟩, ⟨469, true, (86601/200000)⟩, ⟨456, true, (208491/500000)⟩, ⟨356, true, (4159/10000)⟩, ⟨123, true, (38643/125000)⟩, ⟨89, true, (300759/500000)⟩, ⟨58, true, (566191/1000000)⟩] ++ state64
theorem checked65 : replayWithCorners facts clauses state64 steps65 = some state65 := by
  decide +kernel

def steps66 : List Step := [⟨.polynomial 6, [110, 6, 11, 106, 89], ⟨69, true, (220709/1000000)⟩⟩, ⟨.polynomial 84, [6, 102, 48, 104, 82], ⟨236, true, (123521/1000000)⟩⟩, ⟨.polynomial 11, [14, 102, 55, 67, 57], ⟨358, true, (25627/125000)⟩⟩, ⟨.polynomial 131, [56, 74, 14, 0, 93], ⟨389, true, (7311/31250)⟩⟩, ⟨.polynomial 112, [41, 76, 109, 104, 39], ⟨248, true, (26649/250000)⟩⟩, ⟨.polynomial 14, [110, 102, 0, 63, 89], ⟨148, true, (64377/500000)⟩⟩, ⟨.polynomial 16, [18, 102, 74, 71, 93], ⟨359, true, (132757/1000000)⟩⟩, ⟨.polynomial 138, [117, 10, 70, 11, 33], ⟨346, true, (258967/1000000)⟩⟩]
def state66 : List Endpoint := [⟨346, true, (258967/1000000)⟩, ⟨359, true, (132757/1000000)⟩, ⟨148, true, (64377/500000)⟩, ⟨248, true, (26649/250000)⟩, ⟨389, true, (7311/31250)⟩, ⟨358, true, (25627/125000)⟩, ⟨236, true, (123521/1000000)⟩, ⟨69, true, (220709/1000000)⟩] ++ state65
theorem checked66 : replayWithCorners facts clauses state65 steps66 = some state66 := by
  decide +kernel

def steps67 : List Step := [⟨.polynomial 124, [118, 9, 114, 12, 85], ⟨56, true, (8871/40000)⟩⟩, ⟨.polynomial 124, [119, 10, 115, 13, 35], ⟨368, true, (246761/1000000)⟩⟩, ⟨.polynomial 125, [122, 108, 64, 76, 62], ⟨237, true, (209071/1000000)⟩⟩, ⟨.polynomial 115, [65, 32, 71, 109, 63], ⟨357, true, (73619/500000)⟩⟩, ⟨.polynomial 132, [0, 35, 51, 46, 40], ⟨578, true, (37969/200000)⟩⟩, ⟨.polynomial 20, [66, 110, 20, 113, 92], ⟨48, true, (177257/1000000)⟩⟩, ⟨.polynomial 133, [22, 108, 122, 110, 92], ⟨59, true, (114781/1000000)⟩⟩, ⟨.polynomial 116, [61, 109, 58, 111, 93], ⟨259, true, (33831/200000)⟩⟩]
def state67 : List Endpoint := [⟨259, true, (33831/200000)⟩, ⟨59, true, (114781/1000000)⟩, ⟨48, true, (177257/1000000)⟩, ⟨578, true, (37969/200000)⟩, ⟨357, true, (73619/500000)⟩, ⟨237, true, (209071/1000000)⟩, ⟨368, true, (246761/1000000)⟩, ⟨56, true, (8871/40000)⟩] ++ state66
theorem checked67 : replayWithCorners facts clauses state66 steps67 = some state67 := by
  decide +kernel

def kept68 : List Endpoint := [⟨259, true, (33831/200000)⟩, ⟨59, true, (114781/1000000)⟩, ⟨48, true, (177257/1000000)⟩, ⟨578, true, (37969/200000)⟩, ⟨357, true, (73619/500000)⟩, ⟨237, true, (209071/1000000)⟩, ⟨368, true, (246761/1000000)⟩, ⟨56, true, (8871/40000)⟩, ⟨346, true, (258967/1000000)⟩, ⟨359, true, (132757/1000000)⟩, ⟨148, true, (64377/500000)⟩, ⟨248, true, (26649/250000)⟩, ⟨389, true, (7311/31250)⟩, ⟨358, true, (25627/125000)⟩, ⟨236, true, (123521/1000000)⟩, ⟨69, true, (220709/1000000)⟩, ⟨18, true, (25517/100000)⟩, ⟨568, true, (454169/1000000)⟩, ⟨469, true, (86601/200000)⟩, ⟨456, true, (208491/500000)⟩, ⟨89, true, (300759/500000)⟩, ⟨58, true, (566191/1000000)⟩, ⟨45, true, (251259/500000)⟩, ⟨37, false, (28009/62500)⟩, ⟨39, true, (705783/1000000)⟩, ⟨35, true, (144761/200000)⟩, ⟨24, true, (100241/250000)⟩, ⟨457, true, (9353/50000)⟩, ⟨347, false, (51333/125000)⟩, ⟨78, false, (150363/500000)⟩, ⟨246, true, (7881/40000)⟩, ⟨579, true, (25123/250000)⟩, ⟨679, true, (5783/40000)⟩, ⟨678, true, (152641/1000000)⟩, ⟨369, false, (499459/1000000)⟩, ⟨467, true, (113769/1000000)⟩, ⟨356, false, (528477/1000000)⟩, ⟨679, false, (50543/250000)⟩, ⟨468, true, (13199/100000)⟩, ⟨567, true, (116153/1000000)⟩, ⟨569, false, (133927/500000)⟩, ⟨78, true, (79179/500000)⟩, ⟨378, true, (7301/31250)⟩, ⟨129, true, (104177/250000)⟩, ⟨127, true, (5002/15625)⟩, ⟨125, true, (445473/1000000)⟩, ⟨239, true, (44707/100000)⟩, ⟨235, true, (43701/100000)⟩, ⟨14, true, (43293/125000)⟩, ⟨38, true, (210059/500000)⟩, ⟨37, true, (343117/1000000)⟩, ⟨25, true, (421859/1000000)⟩, ⟨57, true, (111229/500000)⟩, ⟨169, true, (57677/250000)⟩, ⟨568, false, (315047/500000)⟩, ⟨368, false, (364857/1000000)⟩, ⟨149, false, (1755576091/3437500000)⟩, ⟨358, false, (7115326219/13750000000)⟩, ⟨345, false, (5416969859/10000000000)⟩, ⟨129, false, (97858604699/171875000000)⟩, ⟨128, false, (573297750043/687500000000)⟩, ⟨124, false, (433874069129/500000000000)⟩, ⟨245, false, (69/100)⟩, ⟨89, false, (428192231277/500000000000)⟩, ⟨58, false, (163881390267/200000000000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (348394583/429687500)⟩, ⟨38, false, (242376661589/440000000000)⟩, ⟨35, false, (33827/40000)⟩, ⟨29, false, (6021394476839/11000000000000)⟩, ⟨28, false, (5498445916439/11000000000000)⟩, ⟨589, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨27, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked68 : references state67 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 22, 23, 25, 26, 27, 28, 29, 31, 32, 34, 35, 37, 38, 39, 41, 43, 45, 48, 49, 50, 52, 54, 55, 59, 60, 61, 63, 65, 66, 69, 70, 72, 76, 80, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131] = some kept68 := by decide +kernel

def steps68 : List Step := [⟨.polynomial 126, [74, 53, 18, 72, 40], ⟨149, true, (230443/1000000)⟩⟩, ⟨.polynomial 126, [75, 54, 19, 73, 57], ⟨569, true, (120861/1000000)⟩⟩, ⟨.polynomial 86, [0, 95, 81, 27, 2, 90, 68], ⟨256, true, (23257/200000)⟩⟩, ⟨.polynomial 22, [85, 27, 34, 96, 3, 53, 71], ⟨279, true, (78649/500000)⟩⟩, ⟨.polynomial 25, [79, 54, 17, 91, 82, 56, 33], ⟨345, true, (119153/500000)⟩⟩, ⟨.polynomial 89, [50, 89, 86, 26, 2, 21, 75], ⟨156, true, (7737/31250)⟩⟩, ⟨.polynomial 90, [87, 47, 86, 22, 50, 90, 76], ⟨167, true, (68249/500000)⟩⟩, ⟨.polynomial 26, [88, 27, 86, 23, 50, 91, 77], ⟨169, true, (118459/500000)⟩⟩]
def state68 : List Endpoint := [⟨169, true, (118459/500000)⟩, ⟨167, true, (68249/500000)⟩, ⟨156, true, (7737/31250)⟩, ⟨345, true, (119153/500000)⟩, ⟨279, true, (78649/500000)⟩, ⟨256, true, (23257/200000)⟩, ⟨569, true, (120861/1000000)⟩, ⟨149, true, (230443/1000000)⟩] ++ kept68
theorem checked68 : replayWithCorners facts clauses kept68 steps68 = some state68 := by
  decide +kernel

def steps69 : List Step := [⟨.polynomial 91, [56, 90, 81, 59, 95, 53, 70], ⟨17, true, (81791/500000)⟩⟩, ⟨.polynomial 92, [47, 101, 93, 92, 11, 90, 69], ⟨46, true, (111887/1000000)⟩⟩, ⟨.polynomial 93, [52, 101, 51, 24, 59, 90, 33], ⟨268, true, (35863/200000)⟩⟩, ⟨.polynomial 30, [99, 7, 96, 57, 61, 90, 80], ⟨367, true, (40243/250000)⟩⟩, ⟨.polynomial 134, [38, 16, 99, 59, 102, 7, 80], ⟨247, true, (196489/1000000)⟩⟩, ⟨.polynomial 127, [35, 55, 88, 63, 15, 17, 77], ⟨347, true, (214073/1000000)⟩⟩, ⟨.polynomial 97, [21, 90, 53, 38, 99, 23, 48], ⟨57, true, (230149/1000000)⟩⟩, ⟨.polynomial 139, [65, 13, 91, 22, 39, 54, 51], ⟨79, true, (272619/1000000)⟩⟩]
def state69 : List Endpoint := [⟨79, true, (272619/1000000)⟩, ⟨57, true, (230149/1000000)⟩, ⟨347, true, (214073/1000000)⟩, ⟨247, true, (196489/1000000)⟩, ⟨367, true, (40243/250000)⟩, ⟨268, true, (35863/200000)⟩, ⟨46, true, (111887/1000000)⟩, ⟨17, true, (81791/500000)⟩] ++ state68
theorem checked69 : replayWithCorners facts clauses state68 steps69 = some state69 := by
  decide +kernel

def steps70 : List Step := [⟨.polynomial 117, [58, 14, 28, 55, 92, 33, 52], ⟨789, true, (92387/500000)⟩⟩, ⟨.polynomial 135, [89, 52, 16, 56, 91, 10, 54], ⟨145, true, (247519/1000000)⟩⟩, ⟨.polynomial 140, [32, 1, 97, 60, 64, 51, 52], ⟨278, true, (225829/1000000)⟩⟩, ⟨.polynomial 119, [14, 51, 38, 95, 27, 50, 55], ⟨479, true, (23477/125000)⟩⟩, ⟨.polynomial 136, [111, 27, 17], ⟨25, true, (21553/50000)⟩⟩, ⟨.polynomial 42, [112, 105, 10], ⟨28, true, (73063/200000)⟩⟩, ⟨.polynomial 137, [45, 109, 50], ⟨34, false, (47863/62500)⟩⟩, ⟨.polynomial 44, [111, 108, 11], ⟨37, true, (86743/250000)⟩⟩]
def state70 : List Endpoint := [⟨37, true, (86743/250000)⟩, ⟨34, false, (47863/62500)⟩, ⟨28, true, (73063/200000)⟩, ⟨25, true, (21553/50000)⟩, ⟨479, true, (23477/125000)⟩, ⟨278, true, (225829/1000000)⟩, ⟨145, true, (247519/1000000)⟩, ⟨789, true, (92387/500000)⟩] ++ state69
theorem checked70 : replayWithCorners facts clauses state69 steps70 = some state70 := by
  decide +kernel

def kept71 : List Endpoint := [⟨37, true, (86743/250000)⟩, ⟨34, false, (47863/62500)⟩, ⟨28, true, (73063/200000)⟩, ⟨25, true, (21553/50000)⟩, ⟨479, true, (23477/125000)⟩, ⟨278, true, (225829/1000000)⟩, ⟨145, true, (247519/1000000)⟩, ⟨789, true, (92387/500000)⟩, ⟨79, true, (272619/1000000)⟩, ⟨57, true, (230149/1000000)⟩, ⟨347, true, (214073/1000000)⟩, ⟨247, true, (196489/1000000)⟩, ⟨367, true, (40243/250000)⟩, ⟨46, true, (111887/1000000)⟩, ⟨17, true, (81791/500000)⟩, ⟨169, true, (118459/500000)⟩, ⟨167, true, (68249/500000)⟩, ⟨156, true, (7737/31250)⟩, ⟨345, true, (119153/500000)⟩, ⟨279, true, (78649/500000)⟩, ⟨256, true, (23257/200000)⟩, ⟨569, true, (120861/1000000)⟩, ⟨259, true, (33831/200000)⟩, ⟨59, true, (114781/1000000)⟩, ⟨48, true, (177257/1000000)⟩, ⟨578, true, (37969/200000)⟩, ⟨357, true, (73619/500000)⟩, ⟨237, true, (209071/1000000)⟩, ⟨368, true, (246761/1000000)⟩, ⟨56, true, (8871/40000)⟩, ⟨148, true, (64377/500000)⟩, ⟨248, true, (26649/250000)⟩, ⟨358, true, (25627/125000)⟩, ⟨236, true, (123521/1000000)⟩, ⟨69, true, (220709/1000000)⟩, ⟨456, true, (208491/500000)⟩, ⟨457, true, (9353/50000)⟩, ⟨246, true, (7881/40000)⟩, ⟨579, true, (25123/250000)⟩, ⟨679, true, (5783/40000)⟩, ⟨678, true, (152641/1000000)⟩, ⟨467, true, (113769/1000000)⟩, ⟨567, true, (116153/1000000)⟩, ⟨78, true, (79179/500000)⟩, ⟨568, false, (315047/500000)⟩, ⟨368, false, (364857/1000000)⟩, ⟨149, false, (1755576091/3437500000)⟩, ⟨358, false, (7115326219/13750000000)⟩, ⟨345, false, (5416969859/10000000000)⟩, ⟨129, false, (97858604699/171875000000)⟩, ⟨128, false, (573297750043/687500000000)⟩, ⟨124, false, (433874069129/500000000000)⟩, ⟨245, false, (69/100)⟩, ⟨89, false, (428192231277/500000000000)⟩, ⟨58, false, (163881390267/200000000000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (348394583/429687500)⟩, ⟨38, false, (242376661589/440000000000)⟩, ⟨35, false, (33827/40000)⟩, ⟨29, false, (6021394476839/11000000000000)⟩, ⟨28, false, (5498445916439/11000000000000)⟩, ⟨589, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨27, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked71 : references state70 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15, 16, 17, 18, 19, 20, 21, 22, 24, 25, 26, 27, 28, 29, 30, 31, 34, 35, 37, 38, 39, 43, 51, 54, 55, 56, 57, 59, 63, 65, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117] = some kept71 := by decide +kernel

def steps71 : List Step := [⟨.polynomial 45, [78, 74, 28], ⟨38, true, (432761/1000000)⟩⟩, ⟨.polynomial 46, [57, 9, 67], ⟨37, false, (445191/1000000)⟩⟩, ⟨.polynomial 46, [2, 58, 68], ⟨79, false, (185419/500000)⟩⟩, ⟨.polynomial 46, [3, 11, 69], ⟨39, true, (712591/1000000)⟩⟩, ⟨.polynomial 47, [81, 13, 40], ⟨45, true, (510209/1000000)⟩⟩, ⟨.polynomial 101, [82, 19, 68], ⟨14, true, (174791/500000)⟩⟩, ⟨.polynomial 49, [49, 14, 13], ⟨89, true, (615751/1000000)⟩⟩, ⟨.polynomial 50, [34, 79, 33], ⟨235, true, (449309/1000000)⟩⟩]
def state71 : List Endpoint := [⟨235, true, (449309/1000000)⟩, ⟨89, true, (615751/1000000)⟩, ⟨14, true, (174791/500000)⟩, ⟨45, true, (510209/1000000)⟩, ⟨39, true, (712591/1000000)⟩, ⟨79, false, (185419/500000)⟩, ⟨37, false, (445191/1000000)⟩, ⟨38, true, (432761/1000000)⟩] ++ kept71
theorem checked71 : replayWithCorners facts clauses kept71 steps71 = some state71 := by
  decide +kernel

def steps72 : List Step := [⟨.polynomial 102, [41, 79, 75], ⟨123, true, (309521/1000000)⟩⟩, ⟨.polynomial 51, [36, 28, 75], ⟨239, true, (459369/1000000)⟩⟩, ⟨.polynomial 52, [21, 29, 14], ⟨249, true, (541603/1000000)⟩⟩, ⟨.polynomial 104, [31, 82, 28], ⟨125, true, (456869/1000000)⟩⟩, ⟨.polynomial 53, [84, 17, 37], ⟨258, true, (254337/500000)⟩⟩, ⟨.polynomial 54, [84, 83, 29], ⟨127, true, (161249/500000)⟩⟩, ⟨.polynomial 56, [85, 83, 29], ⟨129, true, (211459/500000)⟩⟩, ⟨.polynomial 58, [41, 27, 57], ⟨356, true, (424363/1000000)⟩⟩]
def state72 : List Endpoint := [⟨356, true, (424363/1000000)⟩, ⟨129, true, (211459/500000)⟩, ⟨127, true, (161249/500000)⟩, ⟨258, true, (254337/500000)⟩, ⟨125, true, (456869/1000000)⟩, ⟨249, true, (541603/1000000)⟩, ⟨239, true, (459369/1000000)⟩, ⟨123, true, (309521/1000000)⟩] ++ state71
theorem checked72 : replayWithCorners facts clauses state71 steps72 = some state72 := by
  decide +kernel

def steps73 : List Step := [⟨.polynomial 59, [28, 82, 55], ⟨369, true, (398547/1000000)⟩⟩, ⟨.polynomial 105, [80, 58, 33], ⟨146, true, (343267/1000000)⟩⟩, ⟨.polynomial 61, [59, 22, 57], ⟨469, true, (5577/12500)⟩⟩, ⟨.polynomial 62, [61, 44, 59], ⟨568, true, (458639/1000000)⟩⟩, ⟨.polynomial 65, [19, 18], ⟨378, true, (244431/1000000)⟩⟩, ⟨.polynomial 106, [21, 78], ⟨78, true, (160137/1000000)⟩⟩, ⟨.polynomial 107, [14, 74], ⟨234, true, (9141/62500)⟩⟩, ⟨.polynomial 109, [29], ⟨134, false, (752481/1000000)⟩⟩]
def state73 : List Endpoint := [⟨134, false, (752481/1000000)⟩, ⟨234, true, (9141/62500)⟩, ⟨78, true, (160137/1000000)⟩, ⟨378, true, (244431/1000000)⟩, ⟨568, true, (458639/1000000)⟩, ⟨469, true, (5577/12500)⟩, ⟨146, true, (343267/1000000)⟩, ⟨369, true, (398547/1000000)⟩] ++ state72
theorem checked73 : replayWithCorners facts clauses state72 steps73 = some state73 := by
  decide +kernel

def steps74 : List Step := [⟨.barycentric ⟨(0,2,9), 6, 5,7, true⟩, [83, 93, 58, 105, 33, 96, 62], ⟨567, true, (117573/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 4,5, true⟩, [83, 9, 54, 103, 80, 73], ⟨456, false, (143807/250000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 4,8, true⟩, [84, 10, 55, 104, 50, 94, 91], ⟨468, true, (1691/12500)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 4,8, true⟩, [85, 53, 36, 27, 51, 95, 92], ⟨478, true, (107669/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 0,9, true⟩, [85, 56, 102, 106, 24, 21], ⟨69, true, (224261/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 3,4, true⟩, [86, 57, 103, 107, 30, 97], ⟨346, false, (61441/125000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 3,5, true⟩, [87, 58, 104, 108, 88, 62], ⟨356, false, (131379/250000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,7, false⟩, [88, 59, 105, 109, 108, 41, 3], ⟨467, true, (115917/1000000)⟩⟩]
def state74 : List Endpoint := [⟨467, true, (115917/1000000)⟩, ⟨356, false, (131379/250000)⟩, ⟨346, false, (61441/125000)⟩, ⟨69, true, (224261/1000000)⟩, ⟨478, true, (107669/1000000)⟩, ⟨468, true, (1691/12500)⟩, ⟨456, false, (143807/250000)⟩, ⟨567, true, (117573/1000000)⟩] ++ state73
theorem checked74 : replayWithCorners facts clauses state73 steps74 = some state74 := by
  decide +kernel

def steps75 : List Step := [⟨.barycentric ⟨(0,3,9), 6, 0,5, false⟩, [88, 15, 3, 110, 90, 55], ⟨56, false, (159913/500000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 3,9, true⟩, [89, 16, 4, 111, 89], ⟨369, false, (493549/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 7, 4,5, false⟩, [90, 100, 42, 34, 29, 52, 98], ⟨457, true, (18971/100000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 2,8, false⟩, [90, 0, 44, 112, 37, 66, 22], ⟨278, true, (231921/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 6,8, false⟩, [91, 1, 45, 113, 110, 9, 16], ⟨678, true, (4887/31250)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 6,9, true⟩, [89, 2, 109, 48, 106, 18, 58], ⟨679, true, (148533/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 5,9, false⟩, [89, 20, 109, 75, 60, 102, 100], ⟨569, true, (197/1600)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 5,9, false⟩, [90, 102, 25, 50, 61, 103, 101], ⟨579, true, (101161/1000000)⟩⟩]
def state75 : List Endpoint := [⟨579, true, (101161/1000000)⟩, ⟨569, true, (197/1600)⟩, ⟨679, true, (148533/1000000)⟩, ⟨678, true, (4887/31250)⟩, ⟨278, true, (231921/1000000)⟩, ⟨457, true, (18971/100000)⟩, ⟨369, false, (493549/1000000)⟩, ⟨56, false, (159913/500000)⟩] ++ state74
theorem checked75 : replayWithCorners facts clauses state74 steps75 = some state75 := by
  decide +kernel

def kept76 : List Endpoint := [⟨579, true, (101161/1000000)⟩, ⟨569, true, (197/1600)⟩, ⟨679, true, (148533/1000000)⟩, ⟨678, true, (4887/31250)⟩, ⟨278, true, (231921/1000000)⟩, ⟨369, false, (493549/1000000)⟩, ⟨56, false, (159913/500000)⟩, ⟨467, true, (115917/1000000)⟩, ⟨356, false, (131379/250000)⟩, ⟨346, false, (61441/125000)⟩, ⟨69, true, (224261/1000000)⟩, ⟨478, true, (107669/1000000)⟩, ⟨468, true, (1691/12500)⟩, ⟨456, false, (143807/250000)⟩, ⟨567, true, (117573/1000000)⟩, ⟨134, false, (752481/1000000)⟩, ⟨234, true, (9141/62500)⟩, ⟨78, true, (160137/1000000)⟩, ⟨378, true, (244431/1000000)⟩, ⟨568, true, (458639/1000000)⟩, ⟨356, true, (424363/1000000)⟩, ⟨129, true, (211459/500000)⟩, ⟨125, true, (456869/1000000)⟩, ⟨249, true, (541603/1000000)⟩, ⟨239, true, (459369/1000000)⟩, ⟨123, true, (309521/1000000)⟩, ⟨14, true, (174791/500000)⟩, ⟨39, true, (712591/1000000)⟩, ⟨79, false, (185419/500000)⟩, ⟨38, true, (432761/1000000)⟩, ⟨37, true, (86743/250000)⟩, ⟨34, false, (47863/62500)⟩, ⟨25, true, (21553/50000)⟩, ⟨479, true, (23477/125000)⟩, ⟨789, true, (92387/500000)⟩, ⟨57, true, (230149/1000000)⟩, ⟨367, true, (40243/250000)⟩, ⟨46, true, (111887/1000000)⟩, ⟨17, true, (81791/500000)⟩, ⟨169, true, (118459/500000)⟩, ⟨167, true, (68249/500000)⟩, ⟨345, true, (119153/500000)⟩, ⟨59, true, (114781/1000000)⟩, ⟨357, true, (73619/500000)⟩, ⟨56, true, (8871/40000)⟩, ⟨148, true, (64377/500000)⟩, ⟨358, true, (25627/125000)⟩, ⟨456, true, (208491/500000)⟩, ⟨568, false, (315047/500000)⟩, ⟨368, false, (364857/1000000)⟩, ⟨149, false, (1755576091/3437500000)⟩, ⟨358, false, (7115326219/13750000000)⟩, ⟨345, false, (5416969859/10000000000)⟩, ⟨129, false, (97858604699/171875000000)⟩, ⟨128, false, (573297750043/687500000000)⟩, ⟨124, false, (433874069129/500000000000)⟩, ⟨245, false, (69/100)⟩, ⟨89, false, (428192231277/500000000000)⟩, ⟨58, false, (163881390267/200000000000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (348394583/429687500)⟩, ⟨38, false, (242376661589/440000000000)⟩, ⟨35, false, (33827/40000)⟩, ⟨29, false, (6021394476839/11000000000000)⟩, ⟨28, false, (5498445916439/11000000000000)⟩, ⟨589, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨27, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked76 : references state75 [0, 1, 2, 3, 4, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 24, 25, 28, 29, 30, 31, 34, 36, 37, 39, 40, 41, 43, 44, 47, 49, 52, 53, 54, 55, 56, 58, 63, 66, 69, 70, 72, 75, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123] = some kept76 := by decide +kernel

def steps76 : List Step := [⟨.barycentric ⟨(2,9,1), 6, 2,3, false⟩, [53, 39, 73, 75, 25, 24], ⟨236, true, (125591/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 2,4, false⟩, [54, 40, 74, 76, 78, 24], ⟨246, true, (8073/40000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 0,8, true⟩, [10, 16, 38, 45, 31, 60, 80], ⟨78, false, (2269/8000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 0,9, true⟩, [11, 17, 39, 46, 30, 45, 13], ⟨79, true, (139601/500000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 3,4, true⟩, [12, 18, 40, 47, 56, 13], ⟨347, false, (25403/62500)⟩⟩, ⟨.barycentric ⟨(3,9,6), 7, 3,6, false⟩, [10, 7, 75, 41, 10], ⟨367, false, (15751/62500)⟩⟩, ⟨.barycentric ⟨(3,9,6), 7, 4,5, false⟩, [11, 8, 76, 42, 47, 53, 74], ⟨457, true, (197777/1000000)⟩⟩, ⟨.barycentric ⟨(3,9,6), 7, 5,8, true⟩, [12, 9, 77, 43, 53, 26, 72], ⟨578, true, (24451/125000)⟩⟩]
def state76 : List Endpoint := [⟨578, true, (24451/125000)⟩, ⟨457, true, (197777/1000000)⟩, ⟨367, false, (15751/62500)⟩, ⟨347, false, (25403/62500)⟩, ⟨79, true, (139601/500000)⟩, ⟨78, false, (2269/8000)⟩, ⟨246, true, (8073/40000)⟩, ⟨236, true, (125591/1000000)⟩] ++ kept76
theorem checked76 : replayWithCorners facts clauses kept76 steps76 = some state76 := by
  decide +kernel

def steps77 : List Step := [⟨.polynomial 66, [93, 45, 6], ⟨24, true, (50839/125000)⟩⟩, ⟨.polynomial 129, [91, 53, 29], ⟨35, true, (369569/500000)⟩⟩, ⟨.polynomial 70, [40, 6, 80], ⟨39, true, (359587/500000)⟩⟩, ⟨.polynomial 70, [71, 7, 81], ⟨37, false, (27413/62500)⟩⟩, ⟨.polynomial 110, [93, 47, 5], ⟨45, true, (260463/500000)⟩⟩, ⟨.polynomial 130, [94, 9, 46], ⟨49, true, (280009/500000)⟩⟩, ⟨.polynomial 72, [49, 31, 6], ⟨58, true, (292947/500000)⟩⟩, ⟨.polynomial 73, [32, 11, 49], ⟨89, true, (624113/1000000)⟩⟩]
def state77 : List Endpoint := [⟨89, true, (624113/1000000)⟩, ⟨58, true, (292947/500000)⟩, ⟨49, true, (280009/500000)⟩, ⟨45, true, (260463/500000)⟩, ⟨37, false, (27413/62500)⟩, ⟨39, true, (359587/500000)⟩, ⟨35, true, (369569/500000)⟩, ⟨24, true, (50839/125000)⟩] ++ state76
theorem checked77 : replayWithCorners facts clauses state76 steps77 = some state77 := by
  decide +kernel

def steps78 : List Step := [⟨.polynomial 75, [15, 91, 87], ⟨123, true, (311591/1000000)⟩⟩, ⟨.polynomial 79, [93, 21, 9], ⟨258, true, (520529/1000000)⟩⟩, ⟨.polynomial 122, [61, 54, 32], ⟨356, true, (425783/1000000)⟩⟩, ⟨.polynomial 141, [55, 89, 21], ⟨369, true, (80501/200000)⟩⟩, ⟨.polynomial 81, [13, 27, 34], ⟨456, true, (431267/1000000)⟩⟩, ⟨.polynomial 142, [88, 28, 61], ⟨146, true, (69083/200000)⟩⟩, ⟨.polynomial 123, [29, 55, 24], ⟨469, true, (226133/500000)⟩⟩, ⟨.polynomial 82, [37, 15, 26], ⟨568, true, (93913/200000)⟩⟩]
def state78 : List Endpoint := [⟨568, true, (93913/200000)⟩, ⟨469, true, (226133/500000)⟩, ⟨146, true, (69083/200000)⟩, ⟨456, true, (431267/1000000)⟩, ⟨369, true, (80501/200000)⟩, ⟨356, true, (425783/1000000)⟩, ⟨258, true, (520529/1000000)⟩, ⟨123, true, (311591/1000000)⟩] ++ state77
theorem checked78 : replayWithCorners facts clauses state77 steps78 = some state78 := by
  decide +kernel

def steps79 : List Step := [⟨.polynomial 143, [27, 26, 58], ⟨689, true, (489691/1000000)⟩⟩, ⟨.polynomial 144, [108, 104, 107, 63, 13], ⟨16, true, (46921/500000)⟩⟩, ⟨.polynomial 83, [109, 10, 55, 106, 86], ⟨18, true, (52879/200000)⟩⟩, ⟨.polynomial 84, [10, 100, 51, 102, 80], ⟨236, true, (125929/1000000)⟩⟩, ⟨.polynomial 11, [18, 100, 57, 69, 59], ⟨358, true, (56107/250000)⟩⟩, ⟨.polynomial 112, [45, 74, 106, 101, 44], ⟨248, true, (110797/1000000)⟩⟩, ⟨.polynomial 16, [20, 98, 72, 71, 89], ⟨359, true, (2176/15625)⟩⟩, ⟨.polynomial 145, [100, 32, 99, 7, 44], ⟨589, true, (95823/1000000)⟩⟩]
def state79 : List Endpoint := [⟨589, true, (95823/1000000)⟩, ⟨359, true, (2176/15625)⟩, ⟨248, true, (110797/1000000)⟩, ⟨358, true, (56107/250000)⟩, ⟨236, true, (125929/1000000)⟩, ⟨18, true, (52879/200000)⟩, ⟨16, true, (46921/500000)⟩, ⟨689, true, (489691/1000000)⟩] ++ state78
theorem checked79 : replayWithCorners facts clauses state78 steps79 = some state79 := by
  decide +kernel

def steps80 : List Step := [⟨.polynomial 138, [114, 11, 69, 13, 38], ⟨346, true, (274359/1000000)⟩⟩, ⟨.polynomial 124, [115, 9, 111, 14, 82], ⟨56, true, (228219/1000000)⟩⟩, ⟨.polynomial 124, [116, 10, 112, 15, 40], ⟨368, true, (4068/15625)⟩⟩, ⟨.polynomial 19, [117, 10, 113, 15, 84], ⟨69, true, (45483/200000)⟩⟩, ⟨.polynomial 115, [66, 36, 71, 106, 64], ⟨357, true, (9523/62500)⟩⟩, ⟨.polynomial 132, [0, 40, 55, 51, 31], ⟨578, true, (208583/1000000)⟩⟩, ⟨.polynomial 146, [56, 40, 108, 41, 32], ⟨789, true, (50443/250000)⟩⟩, ⟨.polynomial 20, [68, 108, 24, 111, 90], ⟨48, true, (18307/100000)⟩⟩]
def state80 : List Endpoint := [⟨48, true, (18307/100000)⟩, ⟨789, true, (50443/250000)⟩, ⟨578, true, (208583/1000000)⟩, ⟨357, true, (9523/62500)⟩, ⟨69, true, (45483/200000)⟩, ⟨368, true, (4068/15625)⟩, ⟨56, true, (228219/1000000)⟩, ⟨346, true, (274359/1000000)⟩] ++ state79
theorem checked80 : replayWithCorners facts clauses state79 steps80 = some state80 := by
  decide +kernel

def kept81 : List Endpoint := [⟨48, true, (18307/100000)⟩, ⟨789, true, (50443/250000)⟩, ⟨578, true, (208583/1000000)⟩, ⟨357, true, (9523/62500)⟩, ⟨69, true, (45483/200000)⟩, ⟨368, true, (4068/15625)⟩, ⟨56, true, (228219/1000000)⟩, ⟨346, true, (274359/1000000)⟩, ⟨589, true, (95823/1000000)⟩, ⟨359, true, (2176/15625)⟩, ⟨248, true, (110797/1000000)⟩, ⟨358, true, (56107/250000)⟩, ⟨236, true, (125929/1000000)⟩, ⟨18, true, (52879/200000)⟩, ⟨16, true, (46921/500000)⟩, ⟨469, true, (226133/500000)⟩, ⟨146, true, (69083/200000)⟩, ⟨456, true, (431267/1000000)⟩, ⟨356, true, (425783/1000000)⟩, ⟨258, true, (520529/1000000)⟩, ⟨89, true, (624113/1000000)⟩, ⟨49, true, (280009/500000)⟩, ⟨45, true, (260463/500000)⟩, ⟨37, false, (27413/62500)⟩, ⟨39, true, (359587/500000)⟩, ⟨35, true, (369569/500000)⟩, ⟨24, true, (50839/125000)⟩, ⟨457, true, (197777/1000000)⟩, ⟨347, false, (25403/62500)⟩, ⟨78, false, (2269/8000)⟩, ⟨246, true, (8073/40000)⟩, ⟨579, true, (101161/1000000)⟩, ⟨679, true, (148533/1000000)⟩, ⟨678, true, (4887/31250)⟩, ⟨369, false, (493549/1000000)⟩, ⟨467, true, (115917/1000000)⟩, ⟨356, false, (131379/250000)⟩, ⟨478, true, (107669/1000000)⟩, ⟨468, true, (1691/12500)⟩, ⟨567, true, (117573/1000000)⟩, ⟨378, true, (244431/1000000)⟩, ⟨129, true, (211459/500000)⟩, ⟨125, true, (456869/1000000)⟩, ⟨249, true, (541603/1000000)⟩, ⟨239, true, (459369/1000000)⟩, ⟨14, true, (174791/500000)⟩, ⟨79, false, (185419/500000)⟩, ⟨38, true, (432761/1000000)⟩, ⟨37, true, (86743/250000)⟩, ⟨25, true, (21553/50000)⟩, ⟨57, true, (230149/1000000)⟩, ⟨169, true, (118459/500000)⟩, ⟨568, false, (315047/500000)⟩, ⟨368, false, (364857/1000000)⟩, ⟨149, false, (1755576091/3437500000)⟩, ⟨358, false, (7115326219/13750000000)⟩, ⟨345, false, (5416969859/10000000000)⟩, ⟨129, false, (97858604699/171875000000)⟩, ⟨128, false, (573297750043/687500000000)⟩, ⟨124, false, (433874069129/500000000000)⟩, ⟨245, false, (69/100)⟩, ⟨89, false, (428192231277/500000000000)⟩, ⟨58, false, (163881390267/200000000000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (348394583/429687500)⟩, ⟨38, false, (242376661589/440000000000)⟩, ⟨35, false, (33827/40000)⟩, ⟨29, false, (6021394476839/11000000000000)⟩, ⟨28, false, (5498445916439/11000000000000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨27, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked81 : references state80 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 17, 18, 19, 21, 22, 24, 26, 27, 28, 29, 30, 31, 33, 35, 37, 38, 40, 42, 43, 45, 47, 48, 51, 52, 54, 58, 61, 62, 63, 64, 66, 68, 69, 70, 72, 75, 79, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 124, 125, 126, 127] = some kept81 := by decide +kernel

def steps81 : List Step := [⟨.polynomial 133, [21, 69, 83, 71, 54], ⟨59, true, (118913/1000000)⟩⟩, ⟨.polynomial 116, [44, 70, 42, 72, 55], ⟨259, true, (175637/1000000)⟩⟩, ⟨.polynomial 126, [73, 53, 17, 71, 56], ⟨569, true, (125499/1000000)⟩⟩, ⟨.polynomial 86, [0, 92, 79, 28, 1, 88, 67], ⟨256, true, (119319/1000000)⟩⟩, ⟨.polynomial 22, [83, 28, 35, 93, 2, 52, 70], ⟨279, true, (6491/40000)⟩⟩, ⟨.polynomial 25, [77, 53, 16, 89, 80, 55, 34], ⟨345, true, (131413/500000)⟩⟩, ⟨.polynomial 26, [84, 26, 82, 19, 47, 87, 74], ⟨169, true, (121997/500000)⟩⟩, ⟨.polynomial 27, [55, 5, 80, 56, 31, 86, 53], ⟨235, true, (452793/1000000)⟩⟩]
def state81 : List Endpoint := [⟨235, true, (452793/1000000)⟩, ⟨169, true, (121997/500000)⟩, ⟨345, true, (131413/500000)⟩, ⟨279, true, (6491/40000)⟩, ⟨256, true, (119319/1000000)⟩, ⟨569, true, (125499/1000000)⟩, ⟨259, true, (175637/1000000)⟩, ⟨59, true, (118913/1000000)⟩] ++ kept81
theorem checked81 : replayWithCorners facts clauses kept81 steps81 = some state81 := by
  decide +kernel

def steps82 : List Step := [⟨.polynomial 91, [53, 87, 78, 57, 92, 50, 68], ⟨17, true, (83397/500000)⟩⟩, ⟨.polynomial 147, [93, 28, 46, 58, 9, 88, 69], ⟨78, true, (10131/62500)⟩⟩, ⟨.polynomial 148, [26, 89, 45, 52, 80, 6, 70], ⟨167, true, (13939/100000)⟩⟩, ⟨.polynomial 92, [49, 99, 92, 91, 11, 89, 69], ⟨46, true, (112903/1000000)⟩⟩, ⟨.polynomial 93, [52, 99, 2, 24, 59, 89, 35], ⟨268, true, (190127/1000000)⟩⟩, ⟨.polynomial 30, [98, 8, 95, 57, 61, 89, 80], ⟨367, true, (82281/500000)⟩⟩, ⟨.polynomial 134, [40, 17, 98, 6, 100, 8, 80], ⟨247, true, (104891/500000)⟩⟩, ⟨.polynomial 127, [37, 55, 87, 63, 15, 18, 77], ⟨347, true, (45763/200000)⟩⟩]
def state82 : List Endpoint := [⟨347, true, (45763/200000)⟩, ⟨247, true, (104891/500000)⟩, ⟨367, true, (82281/500000)⟩, ⟨268, true, (190127/1000000)⟩, ⟨46, true, (112903/1000000)⟩, ⟨167, true, (13939/100000)⟩, ⟨78, true, (10131/62500)⟩, ⟨17, true, (83397/500000)⟩] ++ state81
theorem checked82 : replayWithCorners facts clauses state81 steps82 = some state82 := by
  decide +kernel

def steps83 : List Step := [⟨.polynomial 97, [22, 89, 55, 40, 98, 25, 50], ⟨57, true, (120283/500000)⟩⟩, ⟨.polynomial 139, [65, 14, 90, 23, 41, 56, 53], ⟨79, true, (71037/250000)⟩⟩, ⟨.polynomial 140, [30, 19, 94, 58, 62, 51, 52], ⟨278, true, (121547/500000)⟩⟩, ⟨.polynomial 119, [13, 51, 36, 92, 26, 50, 55], ⟨479, true, (10171/50000)⟩⟩, ⟨.polynomial 42, [107, 101, 7], ⟨28, true, (376127/1000000)⟩⟩, ⟨.polynomial 137, [44, 105, 49], ⟨34, false, (94007/125000)⟩⟩, ⟨.polynomial 149, [107, 28, 40], ⟨35, true, (373501/500000)⟩⟩, ⟨.polynomial 150, [108, 37, 97], ⟨13, true, (139921/500000)⟩⟩]
def state83 : List Endpoint := [⟨13, true, (139921/500000)⟩, ⟨35, true, (373501/500000)⟩, ⟨34, false, (94007/125000)⟩, ⟨28, true, (376127/1000000)⟩, ⟨479, true, (10171/50000)⟩, ⟨278, true, (121547/500000)⟩, ⟨79, true, (71037/250000)⟩, ⟨57, true, (120283/500000)⟩] ++ state82
theorem checked83 : replayWithCorners facts clauses state82 steps83 = some state83 := by
  decide +kernel

def kept84 : List Endpoint := [⟨13, true, (139921/500000)⟩, ⟨35, true, (373501/500000)⟩, ⟨34, false, (94007/125000)⟩, ⟨28, true, (376127/1000000)⟩, ⟨479, true, (10171/50000)⟩, ⟨278, true, (121547/500000)⟩, ⟨79, true, (71037/250000)⟩, ⟨57, true, (120283/500000)⟩, ⟨347, true, (45763/200000)⟩, ⟨247, true, (104891/500000)⟩, ⟨367, true, (82281/500000)⟩, ⟨46, true, (112903/1000000)⟩, ⟨167, true, (13939/100000)⟩, ⟨78, true, (10131/62500)⟩, ⟨17, true, (83397/500000)⟩, ⟨169, true, (121997/500000)⟩, ⟨345, true, (131413/500000)⟩, ⟨279, true, (6491/40000)⟩, ⟨256, true, (119319/1000000)⟩, ⟨569, true, (125499/1000000)⟩, ⟨259, true, (175637/1000000)⟩, ⟨59, true, (118913/1000000)⟩, ⟨48, true, (18307/100000)⟩, ⟨789, true, (50443/250000)⟩, ⟨578, true, (208583/1000000)⟩, ⟨357, true, (9523/62500)⟩, ⟨69, true, (45483/200000)⟩, ⟨368, true, (4068/15625)⟩, ⟨56, true, (228219/1000000)⟩, ⟨589, true, (95823/1000000)⟩, ⟨248, true, (110797/1000000)⟩, ⟨358, true, (56107/250000)⟩, ⟨456, true, (431267/1000000)⟩, ⟨457, true, (197777/1000000)⟩, ⟨246, true, (8073/40000)⟩, ⟨579, true, (101161/1000000)⟩, ⟨679, true, (148533/1000000)⟩, ⟨678, true, (4887/31250)⟩, ⟨467, true, (115917/1000000)⟩, ⟨567, true, (117573/1000000)⟩, ⟨568, false, (315047/500000)⟩, ⟨368, false, (364857/1000000)⟩, ⟨149, false, (1755576091/3437500000)⟩, ⟨358, false, (7115326219/13750000000)⟩, ⟨345, false, (5416969859/10000000000)⟩, ⟨129, false, (97858604699/171875000000)⟩, ⟨124, false, (433874069129/500000000000)⟩, ⟨245, false, (69/100)⟩, ⟨89, false, (428192231277/500000000000)⟩, ⟨58, false, (163881390267/200000000000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (348394583/429687500)⟩, ⟨38, false, (242376661589/440000000000)⟩, ⟨35, false, (33827/40000)⟩, ⟨29, false, (6021394476839/11000000000000)⟩, ⟨28, false, (5498445916439/11000000000000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨27, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked84 : references state83 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 14, 15, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 32, 34, 35, 41, 51, 54, 55, 56, 57, 59, 63, 76, 77, 78, 79, 80, 81, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 113] = some kept84 := by decide +kernel

def steps84 : List Step := [⟨.polynomial 44, [72, 69, 10], ⟨37, true, (175281/500000)⟩⟩, ⟨.polynomial 45, [73, 69, 28], ⟨38, true, (27897/62500)⟩⟩, ⟨.polynomial 46, [53, 8, 62], ⟨37, false, (216831/500000)⟩⟩, ⟨.polynomial 46, [2, 54, 63], ⟨79, false, (22953/62500)⟩⟩, ⟨.polynomial 46, [3, 10, 64], ⟨39, true, (72771/100000)⟩⟩, ⟨.polynomial 47, [76, 12, 38], ⟨45, true, (531343/1000000)⟩⟩, ⟨.polynomial 101, [77, 20, 63], ⟨14, true, (176397/500000)⟩⟩, ⟨.polynomial 48, [14, 20, 31], ⟨58, true, (122249/200000)⟩⟩]
def state84 : List Endpoint := [⟨58, true, (122249/200000)⟩, ⟨14, true, (176397/500000)⟩, ⟨45, true, (531343/1000000)⟩, ⟨39, true, (72771/100000)⟩, ⟨79, false, (22953/62500)⟩, ⟨37, false, (216831/500000)⟩, ⟨38, true, (27897/62500)⟩, ⟨37, true, (175281/500000)⟩] ++ kept84
theorem checked84 : replayWithCorners facts clauses kept84 steps84 = some state84 := by
  decide +kernel

def steps85 : List Step := [⟨.polynomial 49, [21, 14, 31], ⟨89, true, (40501/62500)⟩⟩, ⟨.polynomial 52, [18, 26, 13], ⟨249, true, (575477/1000000)⟩⟩, ⟨.polynomial 53, [76, 15, 34], ⟨258, true, (544677/1000000)⟩⟩, ⟨.polynomial 54, [76, 75, 23], ⟨127, true, (32539/100000)⟩⟩, ⟨.polynomial 56, [77, 75, 27], ⟨129, true, (214997/500000)⟩⟩, ⟨.polynomial 58, [38, 23, 52], ⟨356, true, (434503/1000000)⟩⟩, ⟨.polynomial 59, [24, 74, 50], ⟨369, true, (81219/200000)⟩⟩, ⟨.polynomial 105, [72, 53, 27], ⟨146, true, (348307/1000000)⟩⟩]
def state85 : List Endpoint := [⟨146, true, (348307/1000000)⟩, ⟨369, true, (81219/200000)⟩, ⟨356, true, (434503/1000000)⟩, ⟨129, true, (214997/500000)⟩, ⟨127, true, (32539/100000)⟩, ⟨258, true, (544677/1000000)⟩, ⟨249, true, (575477/1000000)⟩, ⟨89, true, (40501/62500)⟩] ++ state84
theorem checked85 : replayWithCorners facts clauses state84 steps85 = some state85 := by
  decide +kernel

def steps86 : List Step := [⟨.polynomial 61, [54, 20, 52], ⟨469, true, (46787/100000)⟩⟩, ⟨.polynomial 62, [56, 41, 54], ⟨568, true, (24127/50000)⟩⟩, ⟨.polynomial 65, [16, 15], ⟨378, true, (128569/500000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 5,7, true⟩, [73, 82, 45, 93, 26, 85, 54], ⟨567, true, (119457/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 4,5, true⟩, [73, 6, 48, 92, 70, 64], ⟨456, false, (287049/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 4,8, true⟩, [74, 7, 49, 93, 43, 83, 80], ⟨468, true, (139277/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 4,8, true⟩, [75, 47, 29, 21, 44, 84, 81], ⟨478, true, (27307/250000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 0,1, true⟩, [20, 33, 92, 95, 23, 37], ⟨16, true, (47891/500000)⟩⟩]
def state86 : List Endpoint := [⟨16, true, (47891/500000)⟩, ⟨478, true, (27307/250000)⟩, ⟨468, true, (139277/1000000)⟩, ⟨456, false, (287049/500000)⟩, ⟨567, true, (119457/1000000)⟩, ⟨378, true, (128569/500000)⟩, ⟨568, true, (24127/50000)⟩, ⟨469, true, (46787/100000)⟩] ++ state85
theorem checked86 : replayWithCorners facts clauses state85 steps86 = some state86 := by
  decide +kernel

def steps87 : List Step := [⟨.barycentric ⟨(0,3,8), 6, 0,5, true⟩, [76, 51, 92, 96, 25, 16], ⟨56, true, (22931/100000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 0,9, true⟩, [77, 52, 93, 97, 20, 16], ⟨69, true, (232261/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 3,4, true⟩, [78, 53, 94, 98, 28, 88], ⟨346, false, (482419/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 3,5, true⟩, [79, 54, 95, 99, 80, 58], ⟨356, false, (261119/500000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,7, false⟩, [80, 55, 96, 100, 99, 36, 5], ⟨467, true, (118669/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 0,5, false⟩, [80, 14, 3, 101, 82, 50], ⟨56, false, (311479/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 0,9, false⟩, [81, 15, 4, 102, 81], ⟨69, false, (62343/200000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 3,9, true⟩, [82, 16, 5, 103, 82], ⟨369, false, (485549/1000000)⟩⟩]
def state87 : List Endpoint := [⟨369, false, (485549/1000000)⟩, ⟨69, false, (62343/200000)⟩, ⟨56, false, (311479/1000000)⟩, ⟨467, true, (118669/1000000)⟩, ⟨356, false, (261119/500000)⟩, ⟨346, false, (482419/1000000)⟩, ⟨69, true, (232261/1000000)⟩, ⟨56, true, (22931/100000)⟩] ++ state86
theorem checked87 : replayWithCorners facts clauses state86 steps87 = some state87 := by
  decide +kernel

def steps88 : List Step := [⟨.barycentric ⟨(0,3,9), 7, 4,5, false⟩, [83, 92, 38, 31, 26, 48, 90], ⟨457, true, (202793/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 2,8, false⟩, [83, 0, 40, 104, 36, 63, 22], ⟨278, true, (247257/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 6,8, false⟩, [84, 1, 41, 105, 102, 12, 16], ⟨678, true, (161637/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 6,9, true⟩, [82, 2, 101, 44, 98, 18, 54], ⟨679, true, (76703/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 5,9, false⟩, [82, 20, 101, 70, 56, 94, 92], ⟨569, true, (126169/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 5,9, false⟩, [83, 94, 25, 46, 57, 95, 93], ⟨579, true, (3183/31250)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 2,4, false⟩, [83, 53, 101, 103, 105, 28], ⟨246, true, (103679/500000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 0,9, true⟩, [11, 19, 49, 64, 34, 60, 13], ⟨79, true, (291239/1000000)⟩⟩]
def state88 : List Endpoint := [⟨79, true, (291239/1000000)⟩, ⟨246, true, (103679/500000)⟩, ⟨579, true, (3183/31250)⟩, ⟨569, true, (126169/1000000)⟩, ⟨679, true, (76703/500000)⟩, ⟨678, true, (161637/1000000)⟩, ⟨278, true, (247257/1000000)⟩, ⟨457, true, (202793/1000000)⟩] ++ state87
theorem checked88 : replayWithCorners facts clauses state87 steps88 = some state88 := by
  decide +kernel

def kept89 : List Endpoint := [⟨79, true, (291239/1000000)⟩, ⟨246, true, (103679/500000)⟩, ⟨579, true, (3183/31250)⟩, ⟨569, true, (126169/1000000)⟩, ⟨679, true, (76703/500000)⟩, ⟨678, true, (161637/1000000)⟩, ⟨278, true, (247257/1000000)⟩, ⟨369, false, (485549/1000000)⟩, ⟨69, false, (62343/200000)⟩, ⟨56, false, (311479/1000000)⟩, ⟨467, true, (118669/1000000)⟩, ⟨356, false, (261119/500000)⟩, ⟨346, false, (482419/1000000)⟩, ⟨56, true, (22931/100000)⟩, ⟨16, true, (47891/500000)⟩, ⟨478, true, (27307/250000)⟩, ⟨468, true, (139277/1000000)⟩, ⟨456, false, (287049/500000)⟩, ⟨567, true, (119457/1000000)⟩, ⟨378, true, (128569/500000)⟩, ⟨568, true, (24127/50000)⟩, ⟨356, true, (434503/1000000)⟩, ⟨129, true, (214997/500000)⟩, ⟨249, true, (575477/1000000)⟩, ⟨14, true, (176397/500000)⟩, ⟨79, false, (22953/62500)⟩, ⟨38, true, (27897/62500)⟩, ⟨37, true, (175281/500000)⟩, ⟨34, false, (94007/125000)⟩, ⟨479, true, (10171/50000)⟩, ⟨57, true, (120283/500000)⟩, ⟨367, true, (82281/500000)⟩, ⟨46, true, (112903/1000000)⟩, ⟨167, true, (13939/100000)⟩, ⟨78, true, (10131/62500)⟩, ⟨17, true, (83397/500000)⟩, ⟨169, true, (121997/500000)⟩, ⟨345, true, (131413/500000)⟩, ⟨256, true, (119319/1000000)⟩, ⟨59, true, (118913/1000000)⟩, ⟨789, true, (50443/250000)⟩, ⟨357, true, (9523/62500)⟩, ⟨589, true, (95823/1000000)⟩, ⟨358, true, (56107/250000)⟩, ⟨456, true, (431267/1000000)⟩, ⟨568, false, (315047/500000)⟩, ⟨368, false, (364857/1000000)⟩, ⟨149, false, (1755576091/3437500000)⟩, ⟨358, false, (7115326219/13750000000)⟩, ⟨345, false, (5416969859/10000000000)⟩, ⟨124, false, (433874069129/500000000000)⟩, ⟨245, false, (69/100)⟩, ⟨89, false, (428192231277/500000000000)⟩, ⟨58, false, (163881390267/200000000000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (348394583/429687500)⟩, ⟨38, false, (242376661589/440000000000)⟩, ⟨35, false, (33827/40000)⟩, ⟨29, false, (6021394476839/11000000000000)⟩, ⟨28, false, (5498445916439/11000000000000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨27, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked89 : references state88 [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 12, 13, 15, 16, 17, 18, 19, 20, 21, 22, 26, 27, 30, 33, 36, 38, 39, 42, 44, 47, 50, 51, 52, 53, 54, 55, 56, 58, 61, 63, 65, 69, 71, 72, 80, 81, 82, 83, 84, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 108, 109, 110, 111, 112, 113, 114, 115] = some kept89 := by decide +kernel

def steps89 : List Step := [⟨.barycentric ⟨(3,5,6), 7, 3,4, true⟩, [11, 18, 31, 41, 49, 12], ⟨347, false, (200247/500000)⟩⟩, ⟨.barycentric ⟨(3,9,6), 7, 0,8, true⟩, [8, 5, 65, 32, 27, 72, 53], ⟨78, false, (262953/1000000)⟩⟩, ⟨.barycentric ⟨(3,9,6), 7, 3,6, false⟩, [9, 6, 66, 33, 9], ⟨367, false, (239143/1000000)⟩⟩, ⟨.barycentric ⟨(3,9,6), 7, 4,5, false⟩, [10, 7, 67, 34, 40, 47, 65], ⟨457, true, (42289/200000)⟩⟩, ⟨.barycentric ⟨(3,9,6), 7, 5,8, true⟩, [11, 8, 68, 35, 47, 24, 46], ⟨578, true, (8421/40000)⟩⟩, ⟨.polynomial 66, [82, 37, 6], ⟨24, true, (413261/1000000)⟩⟩, ⟨.polynomial 67, [83, 19, 44], ⟨25, true, (441629/1000000)⟩⟩, ⟨.polynomial 129, [82, 20, 28], ⟨35, true, (756813/1000000)⟩⟩]
def state89 : List Endpoint := [⟨35, true, (756813/1000000)⟩, ⟨25, true, (441629/1000000)⟩, ⟨24, true, (413261/1000000)⟩, ⟨578, true, (8421/40000)⟩, ⟨457, true, (42289/200000)⟩, ⟨367, false, (239143/1000000)⟩, ⟨78, false, (262953/1000000)⟩, ⟨347, false, (200247/500000)⟩] ++ kept89
theorem checked89 : replayWithCorners facts clauses kept89 steps89 = some state89 := by
  decide +kernel

def steps90 : List Step := [⟨.polynomial 151, [83, 22, 73], ⟨13, true, (140891/500000)⟩⟩, ⟨.polynomial 70, [36, 9, 73], ⟨39, true, (734801/1000000)⟩⟩, ⟨.polynomial 70, [65, 10, 74], ⟨37, false, (426571/1000000)⟩⟩, ⟨.polynomial 110, [85, 41, 7], ⟨45, true, (545011/1000000)⟩⟩, ⟨.polynomial 130, [86, 12, 41], ⟨49, true, (587659/1000000)⟩⟩, ⟨.polynomial 72, [43, 47, 8], ⟨58, true, (613187/1000000)⟩⟩, ⟨.polynomial 73, [48, 14, 54], ⟨89, true, (655107/1000000)⟩⟩, ⟨.polynomial 79, [85, 21, 10], ⟨258, true, (275391/500000)⟩⟩]
def state90 : List Endpoint := [⟨258, true, (275391/500000)⟩, ⟨89, true, (655107/1000000)⟩, ⟨58, true, (613187/1000000)⟩, ⟨49, true, (587659/1000000)⟩, ⟨45, true, (545011/1000000)⟩, ⟨37, false, (426571/1000000)⟩, ⟨39, true, (734801/1000000)⟩, ⟨13, true, (140891/500000)⟩] ++ state89
theorem checked90 : replayWithCorners facts clauses state89 steps90 = some state90 := by
  decide +kernel

def steps91 : List Step := [⟨.polynomial 122, [57, 47, 34], ⟨356, true, (436387/1000000)⟩⟩, ⟨.polynomial 141, [48, 81, 21], ⟨369, true, (51371/125000)⟩⟩, ⟨.polynomial 81, [14, 28, 36], ⟨456, true, (449571/1000000)⟩⟩, ⟨.polynomial 142, [80, 29, 52], ⟨146, true, (351059/1000000)⟩⟩, ⟨.polynomial 123, [30, 49, 24], ⟨469, true, (95099/200000)⟩⟩, ⟨.polynomial 82, [39, 16, 26], ⟨568, true, (491619/1000000)⟩⟩, ⟨.polynomial 143, [27, 26, 62], ⟨689, true, (103363/200000)⟩⟩, ⟨.polynomial 5, [15, 94, 98, 9, 79], ⟨56, true, (115647/500000)⟩⟩]
def state91 : List Endpoint := [⟨56, true, (115647/500000)⟩, ⟨689, true, (103363/200000)⟩, ⟨568, true, (491619/1000000)⟩, ⟨469, true, (95099/200000)⟩, ⟨146, true, (351059/1000000)⟩, ⟨456, true, (449571/1000000)⟩, ⟨369, true, (51371/125000)⟩, ⟨356, true, (436387/1000000)⟩] ++ state90
theorem checked91 : replayWithCorners facts clauses state90 steps91 = some state91 := by
  decide +kernel

def steps92 : List Step := [⟨.polynomial 144, [15, 96, 99, 59, 13], ⟨16, true, (97797/1000000)⟩⟩, ⟨.polynomial 152, [16, 59, 51, 60, 14], ⟨18, true, (56321/200000)⟩⟩, ⟨.polynomial 11, [18, 92, 52, 63, 54], ⟨358, true, (249577/1000000)⟩⟩, ⟨.polynomial 16, [19, 89, 66, 64, 81], ⟨359, true, (1473/10000)⟩⟩, ⟨.polynomial 153, [20, 46, 4, 69, 39], ⟨57, true, (60149/250000)⟩⟩, ⟨.polynomial 145, [92, 32, 91, 7, 46], ⟨589, true, (100077/1000000)⟩⟩, ⟨.polynomial 124, [105, 8, 101, 13, 76], ⟨56, true, (236543/1000000)⟩⟩, ⟨.polynomial 124, [106, 9, 102, 14, 40], ⟨368, true, (277079/1000000)⟩⟩]
def state92 : List Endpoint := [⟨368, true, (277079/1000000)⟩, ⟨56, true, (236543/1000000)⟩, ⟨589, true, (100077/1000000)⟩, ⟨57, true, (60149/250000)⟩, ⟨359, true, (1473/10000)⟩, ⟨358, true, (249577/1000000)⟩, ⟨18, true, (56321/200000)⟩, ⟨16, true, (97797/1000000)⟩] ++ state91
theorem checked92 : replayWithCorners facts clauses state91 steps92 = some state92 := by
  decide +kernel

def kept93 : List Endpoint := [⟨368, true, (277079/1000000)⟩, ⟨56, true, (236543/1000000)⟩, ⟨589, true, (100077/1000000)⟩, ⟨57, true, (60149/250000)⟩, ⟨359, true, (1473/10000)⟩, ⟨358, true, (249577/1000000)⟩, ⟨18, true, (56321/200000)⟩, ⟨16, true, (97797/1000000)⟩, ⟨689, true, (103363/200000)⟩, ⟨469, true, (95099/200000)⟩, ⟨146, true, (351059/1000000)⟩, ⟨456, true, (449571/1000000)⟩, ⟨369, true, (51371/125000)⟩, ⟨356, true, (436387/1000000)⟩, ⟨258, true, (275391/500000)⟩, ⟨89, true, (655107/1000000)⟩, ⟨58, true, (613187/1000000)⟩, ⟨49, true, (587659/1000000)⟩, ⟨45, true, (545011/1000000)⟩, ⟨37, false, (426571/1000000)⟩, ⟨39, true, (734801/1000000)⟩, ⟨13, true, (140891/500000)⟩, ⟨35, true, (756813/1000000)⟩, ⟨25, true, (441629/1000000)⟩, ⟨24, true, (413261/1000000)⟩, ⟨367, false, (239143/1000000)⟩, ⟨78, false, (262953/1000000)⟩, ⟨347, false, (200247/500000)⟩, ⟨579, true, (3183/31250)⟩, ⟨679, true, (76703/500000)⟩, ⟨678, true, (161637/1000000)⟩, ⟨369, false, (485549/1000000)⟩, ⟨69, false, (62343/200000)⟩, ⟨467, true, (118669/1000000)⟩, ⟨356, false, (261119/500000)⟩, ⟨478, true, (27307/250000)⟩, ⟨468, true, (139277/1000000)⟩, ⟨567, true, (119457/1000000)⟩, ⟨378, true, (128569/500000)⟩, ⟨129, true, (214997/500000)⟩, ⟨249, true, (575477/1000000)⟩, ⟨14, true, (176397/500000)⟩, ⟨79, false, (22953/62500)⟩, ⟨38, true, (27897/62500)⟩, ⟨37, true, (175281/500000)⟩, ⟨169, true, (121997/500000)⟩, ⟨568, false, (315047/500000)⟩, ⟨368, false, (364857/1000000)⟩, ⟨149, false, (1755576091/3437500000)⟩, ⟨358, false, (7115326219/13750000000)⟩, ⟨124, false, (433874069129/500000000000)⟩, ⟨245, false, (69/100)⟩, ⟨89, false, (428192231277/500000000000)⟩, ⟨58, false, (163881390267/200000000000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (348394583/429687500)⟩, ⟨38, false, (242376661589/440000000000)⟩, ⟨35, false, (33827/40000)⟩, ⟨29, false, (6021394476839/11000000000000)⟩, ⟨28, false, (5498445916439/11000000000000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨27, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked93 : references state92 [0, 1, 2, 3, 4, 5, 6, 7, 9, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 29, 30, 31, 34, 36, 37, 39, 40, 42, 43, 47, 48, 50, 51, 54, 55, 56, 57, 58, 59, 68, 77, 78, 79, 80, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110] = some kept93 := by decide +kernel

def steps93 : List Step := [⟨.polynomial 19, [75, 8, 71, 12, 47], ⟨69, true, (118243/500000)⟩⟩, ⟨.polynomial 19, [33, 48, 72, 13, 9], ⟨36, false, (14611/100000)⟩⟩, ⟨.polynomial 154, [3, 38, 73, 13, 48], ⟨46, true, (118641/1000000)⟩⟩, ⟨.polynomial 115, [47, 31, 6, 67, 45], ⟨357, true, (31631/200000)⟩⟩, ⟨.polynomial 155, [48, 33, 76, 68, 46], ⟨367, true, (84993/500000)⟩⟩, ⟨.polynomial 132, [1, 35, 43, 42, 30], ⟨578, true, (235343/1000000)⟩⟩, ⟨.polynomial 146, [44, 35, 70, 36, 31], ⟨789, true, (7119/31250)⟩⟩, ⟨.polynomial 20, [50, 70, 23, 73, 56], ⟨48, true, (190417/1000000)⟩⟩]
def state93 : List Endpoint := [⟨48, true, (190417/1000000)⟩, ⟨789, true, (7119/31250)⟩, ⟨578, true, (235343/1000000)⟩, ⟨367, true, (84993/500000)⟩, ⟨357, true, (31631/200000)⟩, ⟨46, true, (118641/1000000)⟩, ⟨36, false, (14611/100000)⟩, ⟨69, true, (118243/500000)⟩] ++ kept93
theorem checked93 : replayWithCorners facts clauses kept93 steps93 = some state93 := by
  decide +kernel

def steps94 : List Step := [⟨.polynomial 133, [25, 68, 81, 70, 56], ⟨59, true, (61973/500000)⟩⟩, ⟨.polynomial 116, [49, 69, 48, 71, 57], ⟨259, true, (91547/500000)⟩⟩, ⟨.polynomial 126, [72, 55, 19, 70, 58], ⟨569, true, (131017/1000000)⟩⟩, ⟨.polynomial 156, [71, 89, 50, 33, 1, 32, 66], ⟨125, true, (59457/125000)⟩⟩, ⟨.polynomial 86, [1, 90, 79, 34, 2, 87, 67], ⟨256, true, (24567/200000)⟩⟩, ⟨.polynomial 22, [83, 33, 41, 91, 3, 57, 70], ⟨279, true, (167907/1000000)⟩⟩, ⟨.polynomial 25, [77, 58, 19, 88, 80, 17, 40], ⟨345, true, (297347/1000000)⟩⟩, ⟨.polynomial 26, [84, 30, 82, 21, 54, 86, 74], ⟨169, true, (254279/1000000)⟩⟩]
def state94 : List Endpoint := [⟨169, true, (254279/1000000)⟩, ⟨345, true, (297347/1000000)⟩, ⟨279, true, (167907/1000000)⟩, ⟨256, true, (24567/200000)⟩, ⟨125, true, (59457/125000)⟩, ⟨569, true, (131017/1000000)⟩, ⟨259, true, (91547/500000)⟩, ⟨59, true, (61973/500000)⟩] ++ state93
theorem checked94 : replayWithCorners facts clauses state93 steps94 = some state94 := by
  decide +kernel

def steps95 : List Step := [⟨.polynomial 27, [60, 6, 80, 39, 36, 86, 58], ⟨235, true, (29543/62500)⟩⟩, ⟨.polynomial 91, [58, 87, 78, 40, 91, 5, 68], ⟨17, true, (10699/62500)⟩⟩, ⟨.polynomial 147, [92, 32, 53, 41, 10, 88, 69], ⟨78, true, (169811/1000000)⟩⟩, ⟨.polynomial 148, [29, 89, 52, 7, 80, 6, 70], ⟨167, true, (145677/1000000)⟩⟩, ⟨.polynomial 134, [44, 16, 94, 3, 96, 5, 77], ⟨247, true, (227367/1000000)⟩⟩, ⟨.polynomial 157, [39, 21, 84, 96, 13, 34, 74], ⟨346, true, (296257/1000000)⟩⟩, ⟨.polynomial 127, [40, 60, 85, 66, 14, 18, 75], ⟨347, true, (24757/100000)⟩⟩, ⟨.polynomial 97, [24, 87, 60, 43, 95, 27, 54], ⟨57, true, (127149/500000)⟩⟩]
def state95 : List Endpoint := [⟨57, true, (127149/500000)⟩, ⟨347, true, (24757/100000)⟩, ⟨346, true, (296257/1000000)⟩, ⟨247, true, (227367/1000000)⟩, ⟨167, true, (145677/1000000)⟩, ⟨78, true, (169811/1000000)⟩, ⟨17, true, (10699/62500)⟩, ⟨235, true, (29543/62500)⟩] ++ state94
theorem checked95 : replayWithCorners facts clauses state94 steps95 = some state95 := by
  decide +kernel

def kept96 : List Endpoint := [⟨57, true, (127149/500000)⟩, ⟨347, true, (24757/100000)⟩, ⟨346, true, (296257/1000000)⟩, ⟨247, true, (227367/1000000)⟩, ⟨167, true, (145677/1000000)⟩, ⟨78, true, (169811/1000000)⟩, ⟨17, true, (10699/62500)⟩, ⟨169, true, (254279/1000000)⟩, ⟨345, true, (297347/1000000)⟩, ⟨279, true, (167907/1000000)⟩, ⟨569, true, (131017/1000000)⟩, ⟨259, true, (91547/500000)⟩, ⟨59, true, (61973/500000)⟩, ⟨48, true, (190417/1000000)⟩, ⟨789, true, (7119/31250)⟩, ⟨578, true, (235343/1000000)⟩, ⟨367, true, (84993/500000)⟩, ⟨357, true, (31631/200000)⟩, ⟨46, true, (118641/1000000)⟩, ⟨36, false, (14611/100000)⟩, ⟨69, true, (118243/500000)⟩, ⟨368, true, (277079/1000000)⟩, ⟨56, true, (236543/1000000)⟩, ⟨589, true, (100077/1000000)⟩, ⟨16, true, (97797/1000000)⟩, ⟨456, true, (449571/1000000)⟩, ⟨356, true, (436387/1000000)⟩, ⟨37, false, (426571/1000000)⟩, ⟨39, true, (734801/1000000)⟩, ⟨347, false, (200247/500000)⟩, ⟨579, true, (3183/31250)⟩, ⟨679, true, (76703/500000)⟩, ⟨678, true, (161637/1000000)⟩, ⟨369, false, (485549/1000000)⟩, ⟨467, true, (118669/1000000)⟩, ⟨356, false, (261119/500000)⟩, ⟨567, true, (119457/1000000)⟩, ⟨378, true, (128569/500000)⟩, ⟨37, true, (175281/500000)⟩, ⟨568, false, (315047/500000)⟩, ⟨368, false, (364857/1000000)⟩, ⟨149, false, (1755576091/3437500000)⟩, ⟨358, false, (7115326219/13750000000)⟩, ⟨124, false, (433874069129/500000000000)⟩, ⟨245, false, (69/100)⟩, ⟨89, false, (428192231277/500000000000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (348394583/429687500)⟩, ⟨38, false, (242376661589/440000000000)⟩, ⟨35, false, (33827/40000)⟩, ⟨29, false, (6021394476839/11000000000000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨27, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩]
theorem retainChecked96 : references state95 [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 31, 35, 37, 43, 44, 51, 52, 53, 54, 55, 57, 58, 61, 62, 68, 70, 71, 72, 73, 74, 75, 76, 78, 79, 80, 81, 82, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101] = some kept96 := by decide +kernel

def steps96 : List Step := [⟨.polynomial 158, [16, 53, 31, 8, 55, 25, 33], ⟨457, true, (53153/250000)⟩⟩, ⟨.polynomial 139, [39, 11, 56, 23, 29, 37, 36], ⟨79, true, (298149/1000000)⟩⟩, ⟨.polynomial 119, [10, 33, 27, 57, 4, 32, 37], ⟨479, true, (45037/200000)⟩⟩, ⟨.polynomial 100, [69, 21, 5], ⟨34, true, (253949/500000)⟩⟩, ⟨.polynomial 137, [31, 69, 33], ⟨34, false, (146813/200000)⟩⟩, ⟨.polynomial 149, [71, 27, 31], ⟨35, true, (76593/100000)⟩⟩, ⟨.polynomial 149, [55, 72, 28], ⟨356, false, (129033/250000)⟩⟩, ⟨.polynomial 150, [73, 31, 63], ⟨13, true, (283797/1000000)⟩⟩]
def state96 : List Endpoint := [⟨13, true, (283797/1000000)⟩, ⟨356, false, (129033/250000)⟩, ⟨35, true, (76593/100000)⟩, ⟨34, false, (146813/200000)⟩, ⟨34, true, (253949/500000)⟩, ⟨479, true, (45037/200000)⟩, ⟨79, true, (298149/1000000)⟩, ⟨457, true, (53153/250000)⟩] ++ kept96
theorem checked96 : replayWithCorners facts clauses kept96 steps96 = some state96 := by
  decide +kernel

def steps97 : List Step := [⟨.polynomial 44, [74, 71, 24], ⟨37, true, (177993/500000)⟩⟩, ⟨.polynomial 45, [75, 71, 30], ⟨38, true, (463079/1000000)⟩⟩, ⟨.polynomial 46, [57, 8, 65], ⟨37, false, (419661/1000000)⟩⟩, ⟨.polynomial 46, [2, 58, 66], ⟨79, false, (11307/31250)⟩⟩, ⟨.polynomial 46, [3, 10, 67], ⟨39, true, (149427/200000)⟩⟩, ⟨.polynomial 47, [78, 13, 12], ⟨45, true, (55991/100000)⟩⟩, ⟨.polynomial 48, [14, 19, 29], ⟨58, true, (164863/250000)⟩⟩, ⟨.polynomial 49, [20, 13, 29], ⟨89, true, (86971/125000)⟩⟩]
def state97 : List Endpoint := [⟨89, true, (86971/125000)⟩, ⟨58, true, (164863/250000)⟩, ⟨45, true, (55991/100000)⟩, ⟨39, true, (149427/200000)⟩, ⟨79, false, (11307/31250)⟩, ⟨37, false, (419661/1000000)⟩, ⟨38, true, (463079/1000000)⟩, ⟨37, true, (177993/500000)⟩] ++ state96
theorem checked97 : replayWithCorners facts clauses state96 steps97 = some state97 := by
  decide +kernel

def steps98 : List Step := [⟨.polynomial 54, [76, 75, 20], ⟨127, true, (331677/1000000)⟩⟩, ⟨.polynomial 56, [77, 75, 24], ⟨129, true, (440279/1000000)⟩⟩, ⟨.polynomial 58, [35, 34, 54], ⟨356, true, (223799/500000)⟩⟩, ⟨.polynomial 58, [12, 35, 55], ⟨357, false, (226689/1000000)⟩⟩, ⟨.polynomial 159, [0, 57, 35], ⟨358, true, (4153/15625)⟩⟩, ⟨.polynomial 59, [37, 76, 52], ⟨369, true, (52049/125000)⟩⟩, ⟨.polynomial 60, [21, 56, 58], ⟨456, true, (225369/500000)⟩⟩, ⟨.polynomial 61, [57, 20, 54], ⟨469, true, (24863/50000)⟩⟩]
def state98 : List Endpoint := [⟨469, true, (24863/50000)⟩, ⟨456, true, (225369/500000)⟩, ⟨369, true, (52049/125000)⟩, ⟨358, true, (4153/15625)⟩, ⟨357, false, (226689/1000000)⟩, ⟨356, true, (223799/500000)⟩, ⟨129, true, (440279/1000000)⟩, ⟨127, true, (331677/1000000)⟩] ++ state97
theorem checked98 : replayWithCorners facts clauses state97 steps98 = some state98 := by
  decide +kernel

def steps99 : List Step := [⟨.polynomial 62, [60, 39, 56], ⟨568, true, (516437/1000000)⟩⟩, ⟨.polynomial 65, [15, 14], ⟨378, true, (34139/125000)⟩⟩, ⟨.polynomial 160, [34], ⟨135, false, (702653/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 5,7, true⟩, [77, 85, 47, 95, 27, 88, 57], ⟨567, true, (30477/250000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 3,4, false⟩, [77, 9, 50, 94, 24, 36], ⟨346, true, (301519/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 4,8, true⟩, [78, 10, 51, 95, 42, 86, 83], ⟨468, true, (1807/12500)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 4,8, true⟩, [79, 47, 30, 21, 43, 87, 84], ⟨478, true, (55609/500000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 0,1, true⟩, [20, 47, 94, 97, 23, 37], ⟨16, true, (100827/1000000)⟩⟩]
def state99 : List Endpoint := [⟨16, true, (100827/1000000)⟩, ⟨478, true, (55609/500000)⟩, ⟨468, true, (1807/12500)⟩, ⟨346, true, (301519/1000000)⟩, ⟨567, true, (30477/250000)⟩, ⟨135, false, (702653/1000000)⟩, ⟨378, true, (34139/125000)⟩, ⟨568, true, (516437/1000000)⟩] ++ state98
theorem checked99 : replayWithCorners facts clauses state98 steps99 = some state99 := by
  decide +kernel

def steps100 : List Step := [⟨.barycentric ⟨(0,3,7), 6, 7,9, true⟩, [21, 48, 95, 98, 20, 87], ⟨679, false, (180849/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 0,5, true⟩, [81, 54, 95, 99, 27, 18], ⟨56, true, (60161/250000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 0,9, true⟩, [82, 55, 96, 100, 21, 18], ⟨69, true, (121801/500000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 3,5, true⟩, [83, 56, 97, 101, 84, 14], ⟨356, false, (103051/200000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,7, false⟩, [84, 57, 98, 102, 101, 37, 5], ⟨467, true, (122171/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 0,5, false⟩, [84, 15, 2, 103, 86, 49], ⟨56, false, (150081/500000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 3,9, true⟩, [85, 16, 3, 104, 85], ⟨369, false, (14819/31250)⟩⟩, ⟨.barycentric ⟨(0,3,9), 7, 0,5, false⟩, [86, 94, 37, 30, 88, 51], ⟨57, false, (80741/250000)⟩⟩]
def state100 : List Endpoint := [⟨57, false, (80741/250000)⟩, ⟨369, false, (14819/31250)⟩, ⟨56, false, (150081/500000)⟩, ⟨467, true, (122171/1000000)⟩, ⟨356, false, (103051/200000)⟩, ⟨69, true, (121801/500000)⟩, ⟨56, true, (60161/250000)⟩, ⟨679, false, (180849/1000000)⟩] ++ state99
theorem checked100 : replayWithCorners facts clauses state99 steps100 = some state100 := by
  decide +kernel

def kept101 : List Endpoint := [⟨57, false, (80741/250000)⟩, ⟨369, false, (14819/31250)⟩, ⟨56, false, (150081/500000)⟩, ⟨467, true, (122171/1000000)⟩, ⟨356, false, (103051/200000)⟩, ⟨69, true, (121801/500000)⟩, ⟨56, true, (60161/250000)⟩, ⟨679, false, (180849/1000000)⟩, ⟨16, true, (100827/1000000)⟩, ⟨478, true, (55609/500000)⟩, ⟨468, true, (1807/12500)⟩, ⟨346, true, (301519/1000000)⟩, ⟨567, true, (30477/250000)⟩, ⟨135, false, (702653/1000000)⟩, ⟨378, true, (34139/125000)⟩, ⟨568, true, (516437/1000000)⟩, ⟨469, true, (24863/50000)⟩, ⟨456, true, (225369/500000)⟩, ⟨358, true, (4153/15625)⟩, ⟨356, true, (223799/500000)⟩, ⟨129, true, (440279/1000000)⟩, ⟨127, true, (331677/1000000)⟩, ⟨45, true, (55991/100000)⟩, ⟨39, true, (149427/200000)⟩, ⟨38, true, (463079/1000000)⟩, ⟨37, true, (177993/500000)⟩, ⟨35, true, (76593/100000)⟩, ⟨34, false, (146813/200000)⟩, ⟨479, true, (45037/200000)⟩, ⟨79, true, (298149/1000000)⟩, ⟨57, true, (127149/500000)⟩, ⟨247, true, (227367/1000000)⟩, ⟨78, true, (169811/1000000)⟩, ⟨345, true, (297347/1000000)⟩, ⟨279, true, (167907/1000000)⟩, ⟨569, true, (131017/1000000)⟩, ⟨259, true, (91547/500000)⟩, ⟨59, true, (61973/500000)⟩, ⟨789, true, (7119/31250)⟩, ⟨367, true, (84993/500000)⟩, ⟨357, true, (31631/200000)⟩, ⟨46, true, (118641/1000000)⟩, ⟨36, false, (14611/100000)⟩, ⟨368, true, (277079/1000000)⟩, ⟨589, true, (100077/1000000)⟩, ⟨568, false, (315047/500000)⟩, ⟨368, false, (364857/1000000)⟩, ⟨149, false, (1755576091/3437500000)⟩, ⟨358, false, (7115326219/13750000000)⟩, ⟨124, false, (433874069129/500000000000)⟩, ⟨245, false, (69/100)⟩, ⟨89, false, (428192231277/500000000000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (348394583/429687500)⟩, ⟨38, false, (242376661589/440000000000)⟩, ⟨35, false, (33827/40000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨27, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩]
theorem retainChecked101 : references state100 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 19, 21, 22, 23, 26, 27, 30, 31, 34, 35, 37, 38, 40, 43, 45, 48, 49, 50, 51, 52, 54, 56, 57, 58, 59, 61, 63, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 91, 92, 93, 94, 95, 96, 97, 98, 99, 101, 102, 103, 104, 105, 106, 107, 108] = some kept101 := by decide +kernel

def steps101 : List Step := [⟨.barycentric ⟨(0,3,9), 7, 4,5, false⟩, [53, 60, 29, 25, 22, 33, 58], ⟨457, true, (3464/15625)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 6,8, false⟩, [53, 0, 31, 70, 67, 11, 16], ⟨678, true, (84537/500000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 6,9, true⟩, [52, 1, 67, 33, 65, 18, 37], ⟨679, true, (80007/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 5,9, false⟩, [52, 60, 24, 34, 39, 61, 59], ⟨579, true, (20531/200000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 0,5, true⟩, [8, 16, 43, 44, 30, 10], ⟨57, true, (255081/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 0,9, true⟩, [9, 17, 44, 45, 28, 42, 10], ⟨79, true, (154059/500000)⟩⟩, ⟨.barycentric ⟨(3,9,6), 7, 0,3, true⟩, [7, 3, 66, 45, 48, 59], ⟨37, false, (50857/125000)⟩⟩, ⟨.barycentric ⟨(3,9,6), 7, 0,8, true⟩, [8, 4, 67, 46, 31, 73, 58], ⟨78, false, (224963/1000000)⟩⟩]
def state101 : List Endpoint := [⟨78, false, (224963/1000000)⟩, ⟨37, false, (50857/125000)⟩, ⟨79, true, (154059/500000)⟩, ⟨57, true, (255081/1000000)⟩, ⟨579, true, (20531/200000)⟩, ⟨679, true, (80007/500000)⟩, ⟨678, true, (84537/500000)⟩, ⟨457, true, (3464/15625)⟩] ++ kept101
theorem checked101 : replayWithCorners facts clauses kept101 steps101 = some state101 := by
  decide +kernel

def steps102 : List Step := [⟨.barycentric ⟨(3,9,6), 7, 4,5, false⟩, [9, 5, 68, 47, 41, 25, 66], ⟨457, true, (232111/1000000)⟩⟩, ⟨.barycentric ⟨(3,9,6), 7, 5,8, true⟩, [10, 6, 69, 48, 27, 24, 53], ⟨578, true, (237649/1000000)⟩⟩, ⟨.barycentric ⟨(5,6,8), 7, 3,6, true⟩, [55, 8, 0, 22, 29, 53], ⟨367, true, (10857/62500)⟩⟩, ⟨.polynomial 0, [83, 16, 74], ⟨29, true, (214801/500000)⟩⟩, ⟨.polynomial 69, [82, 53, 23], ⟨34, true, (12829/25000)⟩⟩, ⟨.polynomial 129, [83, 19, 32], ⟨35, true, (390621/500000)⟩⟩, ⟨.polynomial 151, [84, 22, 75], ⟨13, true, (286827/1000000)⟩⟩, ⟨.polynomial 161, [85, 82, 4], ⟨37, true, (11241/31250)⟩⟩]
def state102 : List Endpoint := [⟨37, true, (11241/31250)⟩, ⟨13, true, (286827/1000000)⟩, ⟨35, true, (390621/500000)⟩, ⟨34, true, (12829/25000)⟩, ⟨29, true, (214801/500000)⟩, ⟨367, true, (10857/62500)⟩, ⟨578, true, (237649/1000000)⟩, ⟨457, true, (232111/1000000)⟩] ++ state101
theorem checked102 : replayWithCorners facts clauses state101 steps102 = some state102 := by
  decide +kernel

def steps103 : List Step := [⟨.polynomial 161, [9, 86, 83], ⟨367, false, (27607/125000)⟩⟩, ⟨.polynomial 70, [1, 11, 77], ⟨39, true, (76083/100000)⟩⟩, ⟨.polynomial 70, [71, 2, 78], ⟨79, false, (179049/500000)⟩⟩, ⟨.polynomial 110, [88, 14, 10], ⟨45, true, (18131/31250)⟩⟩, ⟨.polynomial 130, [89, 14, 48], ⟨49, true, (626303/1000000)⟩⟩, ⟨.polynomial 72, [16, 53, 11], ⟨58, true, (662541/1000000)⟩⟩, ⟨.polynomial 73, [54, 16, 60], ⟨89, true, (705737/1000000)⟩⟩, ⟨.polynomial 122, [63, 12, 35], ⟨356, true, (18151/40000)⟩⟩]
def state103 : List Endpoint := [⟨356, true, (18151/40000)⟩, ⟨89, true, (705737/1000000)⟩, ⟨58, true, (662541/1000000)⟩, ⟨49, true, (626303/1000000)⟩, ⟨45, true, (18131/31250)⟩, ⟨79, false, (179049/500000)⟩, ⟨39, true, (76083/100000)⟩, ⟨367, false, (27607/125000)⟩] ++ state102
theorem checked103 : replayWithCorners facts clauses state102 steps103 = some state103 := by
  decide +kernel

def kept104 : List Endpoint := [⟨356, true, (18151/40000)⟩, ⟨89, true, (705737/1000000)⟩, ⟨58, true, (662541/1000000)⟩, ⟨49, true, (626303/1000000)⟩, ⟨45, true, (18131/31250)⟩, ⟨79, false, (179049/500000)⟩, ⟨39, true, (76083/100000)⟩, ⟨367, false, (27607/125000)⟩, ⟨37, true, (11241/31250)⟩, ⟨13, true, (286827/1000000)⟩, ⟨35, true, (390621/500000)⟩, ⟨34, true, (12829/25000)⟩, ⟨29, true, (214801/500000)⟩, ⟨578, true, (237649/1000000)⟩, ⟨457, true, (232111/1000000)⟩, ⟨78, false, (224963/1000000)⟩, ⟨79, true, (154059/500000)⟩, ⟨579, true, (20531/200000)⟩, ⟨679, true, (80007/500000)⟩, ⟨678, true, (84537/500000)⟩, ⟨57, false, (80741/250000)⟩, ⟨369, false, (14819/31250)⟩, ⟨56, false, (150081/500000)⟩, ⟨467, true, (122171/1000000)⟩, ⟨679, false, (180849/1000000)⟩, ⟨478, true, (55609/500000)⟩, ⟨468, true, (1807/12500)⟩, ⟨567, true, (30477/250000)⟩, ⟨135, false, (702653/1000000)⟩, ⟨378, true, (34139/125000)⟩, ⟨129, true, (440279/1000000)⟩, ⟨38, true, (463079/1000000)⟩, ⟨34, false, (146813/200000)⟩, ⟨279, true, (167907/1000000)⟩, ⟨569, true, (131017/1000000)⟩, ⟨59, true, (61973/500000)⟩, ⟨357, true, (31631/200000)⟩, ⟨568, false, (315047/500000)⟩, ⟨368, false, (364857/1000000)⟩, ⟨149, false, (1755576091/3437500000)⟩, ⟨358, false, (7115326219/13750000000)⟩, ⟨245, false, (69/100)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (348394583/429687500)⟩, ⟨38, false, (242376661589/440000000000)⟩, ⟨35, false, (33827/40000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨27, true, (279/1000)⟩]
theorem retainChecked104 : references state103 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15, 16, 18, 20, 21, 22, 24, 25, 26, 27, 31, 33, 34, 36, 37, 38, 44, 48, 51, 58, 59, 61, 64, 69, 70, 71, 72, 74, 76, 77, 78, 79, 80, 82, 83, 84, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95] = some kept104 := by decide +kernel

def steps104 : List Step := [⟨.polynomial 81, [14, 23, 27], ⟨456, true, (47619/100000)⟩⟩, ⟨.polynomial 82, [28, 14, 20], ⟨568, true, (528631/1000000)⟩⟩, ⟨.polynomial 162, [34, 17, 33, 59, 10], ⟨48, false, (169679/500000)⟩⟩, ⟨.polynomial 4, [13, 59, 12, 38, 46], ⟨15, true, (26691/200000)⟩⟩, ⟨.polynomial 163, [15, 52, 8, 54, 1], ⟨345, true, (299629/1000000)⟩⟩, ⟨.polynomial 16, [15, 52, 40, 0, 47], ⟨359, true, (1989/12500)⟩⟩, ⟨.polynomial 164, [16, 52, 2, 0, 34], ⟨59, true, (133623/1000000)⟩⟩, ⟨.polynomial 124, [65, 5, 61, 7, 45], ⟨56, true, (250409/1000000)⟩⟩]
def state104 : List Endpoint := [⟨56, true, (250409/1000000)⟩, ⟨59, true, (133623/1000000)⟩, ⟨359, true, (1989/12500)⟩, ⟨345, true, (299629/1000000)⟩, ⟨15, true, (26691/200000)⟩, ⟨48, false, (169679/500000)⟩, ⟨568, true, (528631/1000000)⟩, ⟨456, true, (47619/100000)⟩] ++ kept104
theorem checked104 : replayWithCorners facts clauses kept104 steps104 = some state104 := by
  decide +kernel

def steps105 : List Step := [⟨.polynomial 124, [66, 6, 62, 8, 30], ⟨368, true, (304381/1000000)⟩⟩, ⟨.polynomial 165, [61, 43, 60, 36, 33], ⟨256, true, (8129/62500)⟩⟩, ⟨.polynomial 166, [10, 36, 1, 9, 47], ⟨346, true, (167071/500000)⟩⟩, ⟨.polynomial 125, [70, 60, 19, 44, 16], ⟨237, true, (241121/1000000)⟩⟩, ⟨.polynomial 167, [71, 29, 28, 65, 32], ⟨279, true, (35481/200000)⟩⟩, ⟨.polynomial 168, [21, 38, 70, 42, 28], ⟨347, true, (14537/50000)⟩⟩, ⟨.polynomial 169, [22, 41, 69, 50, 21], ⟨57, true, (5303/20000)⟩⟩, ⟨.polynomial 115, [23, 32, 0, 64, 20], ⟨357, true, (85989/500000)⟩⟩]
def state105 : List Endpoint := [⟨357, true, (85989/500000)⟩, ⟨57, true, (5303/20000)⟩, ⟨347, true, (14537/50000)⟩, ⟨279, true, (35481/200000)⟩, ⟨237, true, (241121/1000000)⟩, ⟨346, true, (167071/500000)⟩, ⟨256, true, (8129/62500)⟩, ⟨368, true, (304381/1000000)⟩] ++ state104
theorem checked105 : replayWithCorners facts clauses state104 steps105 = some state105 := by
  decide +kernel

def kept106 : List Endpoint := [⟨357, true, (85989/500000)⟩, ⟨347, true, (14537/50000)⟩, ⟨279, true, (35481/200000)⟩, ⟨237, true, (241121/1000000)⟩, ⟨346, true, (167071/500000)⟩, ⟨256, true, (8129/62500)⟩, ⟨56, true, (250409/1000000)⟩, ⟨59, true, (133623/1000000)⟩, ⟨359, true, (1989/12500)⟩, ⟨89, true, (705737/1000000)⟩, ⟨58, true, (662541/1000000)⟩, ⟨49, true, (626303/1000000)⟩, ⟨79, false, (179049/500000)⟩, ⟨39, true, (76083/100000)⟩, ⟨367, false, (27607/125000)⟩, ⟨37, true, (11241/31250)⟩, ⟨29, true, (214801/500000)⟩, ⟨679, true, (80007/500000)⟩, ⟨678, true, (84537/500000)⟩, ⟨369, false, (14819/31250)⟩, ⟨467, true, (122171/1000000)⟩, ⟨478, true, (55609/500000)⟩, ⟨567, true, (30477/250000)⟩, ⟨378, true, (34139/125000)⟩, ⟨129, true, (440279/1000000)⟩, ⟨38, true, (463079/1000000)⟩, ⟨149, false, (1755576091/3437500000)⟩, ⟨358, false, (7115326219/13750000000)⟩, ⟨245, false, (69/100)⟩, ⟨38, false, (242376661589/440000000000)⟩, ⟨35, false, (33827/40000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩]
theorem retainChecked106 : references state105 [0, 2, 3, 4, 5, 6, 8, 9, 10, 17, 18, 19, 21, 22, 23, 24, 28, 34, 35, 37, 39, 41, 43, 45, 46, 47, 55, 56, 57, 60, 61, 62, 63, 64, 65, 66, 68, 69, 70, 71, 73, 74] = some kept106 := by decide +kernel

def steps106 : List Step := [⟨.polynomial 170, [3, 18, 36, 23, 14], ⟨278, true, (37449/125000)⟩⟩, ⟨.polynomial 171, [2, 18, 35, 21, 15], ⟨479, true, (262091/1000000)⟩⟩, ⟨.polynomial 132, [2, 20, 25, 24, 16], ⟨578, true, (35301/125000)⟩⟩, ⟨.polynomial 20, [28, 36, 13, 38, 30], ⟨48, true, (202293/1000000)⟩⟩, ⟨.polynomial 172, [20, 2, 15, 6, 16], ⟨249, true, (6247/10000)⟩⟩, ⟨.polynomial 116, [0, 36, 29, 37, 31], ⟨259, true, (19393/100000)⟩⟩, ⟨.polynomial 173, [6, 22, 43, 19, 9, 13, 18], ⟨235, true, (493883/1000000)⟩⟩, ⟨.polynomial 174, [44, 16, 4, 23, 6, 14, 19], ⟨258, true, (633873/1000000)⟩⟩]
def state106 : List Endpoint := [⟨258, true, (633873/1000000)⟩, ⟨235, true, (493883/1000000)⟩, ⟨259, true, (19393/100000)⟩, ⟨249, true, (6247/10000)⟩, ⟨48, true, (202293/1000000)⟩, ⟨578, true, (35301/125000)⟩, ⟨479, true, (262091/1000000)⟩, ⟨278, true, (37449/125000)⟩] ++ kept106
theorem checked106 : replayWithCorners facts clauses kept106 steps106 = some state106 := by
  decide +kernel

def steps107 : List Step := [⟨.polynomial 175, [49, 45, 47, 1, 23, 13, 22], ⟨25, true, (458967/1000000)⟩⟩, ⟨.polynomial 27, [24, 3, 43, 0, 22, 46, 21], ⟨235, true, (511591/1000000)⟩⟩, ⟨.polynomial 147, [50, 2, 31, 1, 6, 47, 38], ⟨78, true, (186679/1000000)⟩⟩, ⟨.polynomial 176, [15, 48, 31, 1, 12, 16, 39], ⟨367, true, (95211/500000)⟩⟩, ⟨.polynomial 97, [18, 46, 34, 25, 51, 20, 31], ⟨57, true, (275907/1000000)⟩⟩, ⟨.polynomial 48, [0, 2, 10], ⟨58, true, (372497/500000)⟩⟩, ⟨.polynomial 58, [14, 2, 36], ⟨356, true, (121077/250000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 0,8, false⟩, [45, 0, 21, 56, 44, 1], ⟨68, false, (46441/500000)⟩⟩]
def state107 : List Endpoint := [⟨68, false, (46441/500000)⟩, ⟨356, true, (121077/250000)⟩, ⟨58, true, (372497/500000)⟩, ⟨57, true, (275907/1000000)⟩, ⟨367, true, (95211/500000)⟩, ⟨78, true, (186679/1000000)⟩, ⟨235, true, (511591/1000000)⟩, ⟨25, true, (458967/1000000)⟩] ++ state106
theorem checked107 : replayWithCorners facts clauses state106 steps107 = some state107 := by
  decide +kernel

theorem excluded (p : MixedSigns.AB_EF.RegionalPlacement .good a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 0 4)
    (hbox : BoundsRppmpm.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAPR : OrientHolds true (Bracket.eval W (0,6,8)))
    (hBHP : OrientHolds false (Bracket.eval W (2,1,6)))
    (hBPS : OrientHolds false (Bracket.eval W (2,6,9)))
    (hCFQ : OrientHolds true (Bracket.eval W (3,5,7)))
    (hCQS : OrientHolds false (Bracket.eval W (3,7,9))) : False := by
  have hs := signs_hold p hc hbox hEHQ hACP hAEP hAPR hBHP hBPS hCFQ hCQS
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
  have hkept45 := retain_endpoints hstate44 retainChecked45
  have hstate45 := replayWithCorners_sound hs hx hr hkept45 checked45
  have hstate46 := replayWithCorners_sound hs hx hr hstate45 checked46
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
  have hstate62 := replayWithCorners_sound hs hx hr hstate61 checked62
  have hkept63 := retain_endpoints hstate62 retainChecked63
  have hstate63 := replayWithCorners_sound hs hx hr hkept63 checked63
  have hstate64 := replayWithCorners_sound hs hx hr hstate63 checked64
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
  have hkept84 := retain_endpoints hstate83 retainChecked84
  have hstate84 := replayWithCorners_sound hs hx hr hkept84 checked84
  have hstate85 := replayWithCorners_sound hs hx hr hstate84 checked85
  have hstate86 := replayWithCorners_sound hs hx hr hstate85 checked86
  have hstate87 := replayWithCorners_sound hs hx hr hstate86 checked87
  have hstate88 := replayWithCorners_sound hs hx hr hstate87 checked88
  have hkept89 := retain_endpoints hstate88 retainChecked89
  have hstate89 := replayWithCorners_sound hs hx hr hkept89 checked89
  have hstate90 := replayWithCorners_sound hs hx hr hstate89 checked90
  have hstate91 := replayWithCorners_sound hs hx hr hstate90 checked91
  have hstate92 := replayWithCorners_sound hs hx hr hstate91 checked92
  have hkept93 := retain_endpoints hstate92 retainChecked93
  have hstate93 := replayWithCorners_sound hs hx hr hkept93 checked93
  have hstate94 := replayWithCorners_sound hs hx hr hstate93 checked94
  have hstate95 := replayWithCorners_sound hs hx hr hstate94 checked95
  have hkept96 := retain_endpoints hstate95 retainChecked96
  have hstate96 := replayWithCorners_sound hs hx hr hkept96 checked96
  have hstate97 := replayWithCorners_sound hs hx hr hstate96 checked97
  have hstate98 := replayWithCorners_sound hs hx hr hstate97 checked98
  have hstate99 := replayWithCorners_sound hs hx hr hstate98 checked99
  have hstate100 := replayWithCorners_sound hs hx hr hstate99 checked100
  have hkept101 := retain_endpoints hstate100 retainChecked101
  have hstate101 := replayWithCorners_sound hs hx hr hkept101 checked101
  have hstate102 := replayWithCorners_sound hs hx hr hstate101 checked102
  have hstate103 := replayWithCorners_sound hs hx hr hstate102 checked103
  have hkept104 := retain_endpoints hstate103 retainChecked104
  have hstate104 := replayWithCorners_sound hs hx hr hkept104 checked104
  have hstate105 := replayWithCorners_sound hs hx hr hstate104 checked105
  have hkept106 := retain_endpoints hstate105 retainChecked106
  have hstate106 := replayWithCorners_sound hs hx hr hkept106 checked106
  have hstate107 := replayWithCorners_sound hs hx hr hstate106 checked107
  exact false_of_endpoints (index := areaIndex (0,6,8))
    (l := 54) (u := 0) (low := (93/1000)) (high := (46441/500000))
    hstate107 (by decide +kernel) (by decide +kernel) (by norm_num)


end Stage0

theorem excluded (p : MixedSigns.AB_EF.RegionalPlacement .good a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 0 4)
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAPR : OrientHolds true (Bracket.eval W (0,6,8)))
    (hBHP : OrientHolds false (Bracket.eval W (2,1,6)))
    (hBPS : OrientHolds false (Bracket.eval W (2,6,9)))
    (hCFQ : OrientHolds true (Bracket.eval W (3,5,7)))
    (hCQS : OrientHolds false (Bracket.eval W (3,7,9))) : False := by
  have hbox := BoundsRppmpm.bounds_hold p hc  hEHQ hACP hAEP hAPR hBHP
  exact Stage0.excluded p hc hbox hEHQ hACP hAEP hAPR hBHP hBPS hCFQ hCQS

end Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.AB_EF.RegionGood.Rppmpmmpm
