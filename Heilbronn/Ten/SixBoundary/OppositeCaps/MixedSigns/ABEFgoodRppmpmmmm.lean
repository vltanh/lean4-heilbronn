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

/-! The scalar contradiction of the AB/EF route Rppmpmmmm. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.AB_EF.RegionGood.Rppmpmmmm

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

def facts : List SFact := [Bracket.fact (0,4,7) true, Bracket.fact (7,9,4) false, Bracket.fact (7,9,8) true, Bracket.fact (7,9,3) true, Bracket.fact (7,9,2) true, Bracket.fact (5,6,2) true, Bracket.fact (1,7,8) false, Bracket.fact (6,8,2) false, Bracket.fact (7,2,8) true, Bracket.fact (7,2,5) false, Bracket.fact (3,6,9) false, Bracket.fact (7,0,9) false, Bracket.fact (7,0,8) true, Bracket.fact (6,8,9) true, Bracket.fact (1,6,8) true, Bracket.fact (5,6,8) true, Bracket.fact (4,6,9) false, Bracket.fact (4,1,6) true, Bracket.fact (3,5,6) true, Bracket.fact (2,1,7) false, Bracket.fact (0,6,9) true, Bracket.fact (0,3,7) true, Bracket.fact (4,1,7) true, Bracket.fact (0,3,6) true, Bracket.fact (0,4,6) false, Bracket.fact (0,6,8) true, Bracket.fact (2,1,6) false, Bracket.fact (2,6,9) false, Bracket.fact (3,5,7) false, Bracket.fact (5,7,8) false] ++ base

theorem signs_hold (p : MixedSigns.AB_EF.RegionalPlacement .good a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 0 4)
    (hbox : BoundsRppmpm.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAPR : OrientHolds true (Bracket.eval W (0,6,8)))
    (hBHP : OrientHolds false (Bracket.eval W (2,1,6)))
    (hBPS : OrientHolds false (Bracket.eval W (2,6,9)))
    (hCFQ : OrientHolds false (Bracket.eval W (3,5,7)))
    (hFQR : OrientHolds false (Bracket.eval W (5,7,8))) : AllHold (SFact.Holds W) facts := by
  have hP := p.lower_in_radial_octagon
  have hQ := p.upper_in_radial_octagon
  let tb0 := Bracket.fact (4,1,7) true :: Bracket.fact (0,3,6) true :: Bracket.fact (0,4,6) false :: Bracket.fact (0,6,8) true :: Bracket.fact (2,1,6) false :: Bracket.fact (2,6,9) false :: Bracket.fact (3,5,7) false :: Bracket.fact (5,7,8) false :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) true hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,3,6) true hACP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,6) false hAEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,8) true hAPR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,1,6) false hBHP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,6,9) false hBPS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,5,7) false hCFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (5,7,8) false hFQR, base_holds p.toMixedPlacement hc⟩⟩⟩⟩⟩⟩⟩⟩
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
  let tb17 := (Bracket.fact (5,6,2) true) :: (Bracket.fact (1,7,8) false) :: (Bracket.fact (6,8,2) false) :: (Bracket.fact (7,2,8) true) :: (Bracket.fact (7,2,5) false) :: (Bracket.fact (3,6,9) false) :: (Bracket.fact (7,0,9) false) :: (Bracket.fact (7,0,8) true) :: tb9
  have ht17 : AllHold (SFact.Holds W) tb17 :=
    applyExtremeSteps_sound p.toMixedPlacement.toPlacement hP hQ (steps := [⟨3, .hull 5, .central true, .hull 2, false, true⟩, ⟨6, .central true, .hull 2, .central false, false, false⟩, ⟨6, .hull 4, .central false, .hull 3, false, false⟩, ⟨5, .central true, .hull 4, .hull 5, false, false⟩, ⟨3, .hull 6, .central true, .hull 2, false, true⟩, ⟨1, .central false, .hull 2, .hull 3, false, false⟩, ⟨3, .hull 4, .central true, .hull 2, false, false⟩, ⟨1, .central false, .hull 4, .hull 5, false, true⟩]) ht9 (by rfl)
  let tb21 := (Bracket.fact (7,9,4) false) :: (Bracket.fact (7,9,8) true) :: (Bracket.fact (7,9,3) true) :: (Bracket.fact (7,9,2) true) :: tb17
  have ht21 : AllHold (SFact.Holds W) tb21 :=
    applyExtremeSteps_sound p.toMixedPlacement.toPlacement hP hQ (steps := [⟨1, .hull 5, .central true, .hull 4, false, true⟩, ⟨2, .hull 4, .central true, .hull 3, false, true⟩, ⟨3, .hull 3, .central true, .hull 2, false, true⟩, ⟨4, .central true, .hull 2, .hull 3, false, false⟩]) ht17 (by rfl)
  have hf21 : SFact.Holds W (Bracket.fact (0,4,7) true) := by
    have hout : ¬ InTriangle (W 7) (V 4) (V 0) (V 1) := by
      intro hfar
      have hnear := hc.triangle_at_entry hP (by simp) (by change V 1 ∈ _; simp) hfar
      have hc := p.two_triangle_cost (i := 4) (j := 0) (k := 1) (by decide) (by decide) (by decide) hnear hfar
      have hcap := p.long_triangle_caps.2.2.1
      rw [← sarea_cycle (V 4) (V 0) (V 1)] at hc
      exact (hcap.trans (by norm_num : (69/100:ℝ) < 347/500)).not_ge hc
    have h := negative_of_triangle_outside hout
      (p.actual_noncollinear 4 0 7 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (0,2,7)) (sg := true) ht21 (by decide)) (Bracket.read_sound (b := (2,4,7)) (sg := true) ht21 (by decide))
    apply Bracket.fact_intro (0,4,7) true
    change 0 < sarea (W 0) (W 4) (W 7)
    rw [sarea_swap₁₂]
    exact neg_pos.mpr h
  let tb22 := (Bracket.fact (0,4,7) true) :: tb21
  have ht22 : AllHold (SFact.Holds W) tb22 :=
    List.forall_mem_cons.mpr ⟨hf21,ht21⟩
  exact ht22

def seeds : List Endpoint := [⟨149, false, (1755576091/3437500000)⟩, ⟨148, false, (303150748583/500000000000)⟩, ⟨458, false, (18396491903/50000000000)⟩, ⟨145, false, (2696185227/5000000000)⟩, ⟨139, false, (69/100)⟩, ⟨358, false, (7115326219/13750000000)⟩, ⟨134, false, (857432085479/1000000000000)⟩, ⟨345, false, (5416969859/10000000000)⟩, ⟨129, false, (97858604699/171875000000)⟩, ⟨128, false, (573297750043/687500000000)⟩, ⟨125, false, (12571664809/15625000000)⟩, ⟨249, false, (437317/500000)⟩, ⟨124, false, (433874069129/500000000000)⟩, ⟨245, false, (69/100)⟩, ⟨89, false, (428192231277/500000000000)⟩, ⟨58, false, (163881390267/200000000000)⟩, ⟨48, false, (300353/500000)⟩, ⟨14, false, (11591/15625)⟩, ⟨45, false, (69/100)⟩, ⟨38, false, (242376661589/440000000000)⟩, ⟨13, false, (392088757/625000000)⟩, ⟨35, false, (33827/40000)⟩, ⟨34, false, (3896335503/5000000000)⟩, ⟨29, false, (6021394476839/11000000000000)⟩, ⟨28, false, (5498445916439/11000000000000)⟩, ⟨25, false, (329793106087/500000000000)⟩, ⟨24, false, (80287456453/125000000000)⟩, ⟨579, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨156, true, (34346151037/250000000000)⟩, ⟨489, true, (279/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨469, true, (279/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨148, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (279/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨456, true, (279/1000)⟩, ⟨145, true, (28060992641/200000000000)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (7125625981/15625000000)⟩, ⟨349, true, (279/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (2303814773/5000000000)⟩, ⟨345, true, (279/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (279/1000)⟩, ⟨248, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨59, true, (93/1000)⟩, ⟨58, true, (412811401053/1375000000000)⟩, ⟨49, true, (279/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨14, true, (279/1000)⟩, ⟨45, true, (279/1000)⟩, ⟨39, true, (279/1000)⟩, ⟨38, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨35, true, (124222057629/250000000000)⟩, ⟨29, true, (279/1000)⟩, ⟨28, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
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
    cap_seed hs (4,1,8) true (303150748583/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpm.Stage1.terminalBox 4 1 8 true
              [(-1,[11]), (-1,[5, 10]), (1,[5]), (1,[3, 10])] ((303150748583/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,5,8) true (18396491903/50000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpm.Stage1.terminalBox 4 5 8 true
              [(1,[4, 11]), (-1,[3, 4]), (-1,[11]), (-1,[10]), (1,[]), (1,[3, 10])] ((18396491903/50000000000))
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
    cap_seed hs (2,4,9) true (437317/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpm.Stage1.terminalBox 2 4 9 true
              [(1,[13]), (-1,[1, 13]), (-1,[3, 12]), (1,[1, 3])] ((437317/500000))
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
    cap_seed hs (0,4,8) false (300353/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpm.Stage1.terminalBox 0 4 8 false
              [(-1,[11]), (1,[0]), (1,[3, 10]), (-1,[0, 10])] ((300353/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,1) true (11591/15625) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpm.Stage1.terminalBox 0 4 1 true
              [(1,[5]), (-1,[0])] ((11591/15625))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,5) true (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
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
    cost_seed p.domain hs (5,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (5,1,6) true (34346151037/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpm.Stage1.terminalBox 5 1 6 false
              [(1,[4, 7]), (1,[5, 6]), (-1,[4, 5]), (-1,[6])] ((-34346151037/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (4,8,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,6) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (4,5,1) true (28060992641/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpm.Stage1.terminalBox 4 5 1 false
              [(-1,[4, 5]), (1,[3, 4]), (1,[5]), (-1,[])] ((-28060992641/200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,5,1) true (7125625981/15625000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpm.Stage1.terminalBox 3 5 1 false
              [(-1,[4, 5]), (1,[2, 5]), (-1,[2])] ((-7125625981/15625000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,4,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,4,1) true (2303814773/5000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpm.Stage1.terminalBox 3 4 1 false
              [(-1,[5]), (1,[2, 5]), (-1,[2, 3])] ((-2303814773/5000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,9) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,1) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,1) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,5,8) false (412811401053/1375000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpm.Stage1.terminalBox 0 5 8 true
              [(1,[4, 11]), (-1,[0, 4]), (-1,[10]), (1,[0, 10])] ((-412811401053/1375000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,4,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,8) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,1) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,3,5) true (124222057629/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpm.Stage1.terminalBox 0 3 5 false
              [(-1,[2]), (1,[0, 2]), (-1,[0, 4])] ((-124222057629/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,8) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,4) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def rel : Relation := Relation.fan (0,2,4) 6
def clause : Clause := [[(1,[24]), (-1,[26]), (-1,[246]), (-1,[46])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C0

namespace C1
def rel : Relation := Relation.fan (2,5,1) 6
def clause : Clause := [[(1,[125]), (-1,[256]), (-1,[156]), (-1,[126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.fan (2,1,9) 6
def clause : Clause := [[(1,[129]), (-1,[126]), (-1,[169]), (-1,[269])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.fan (4,5,8) 7
def clause : Clause := [[(1,[458]), (-1,[457]), (-1,[578]), (-1,[478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨0,2,5,8,9⟩
def clause : Clause := [[(1,[25, 89]), (-1,[28, 59]), (-1,[29, 58])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨0,3,5,6,8⟩
def clause : Clause := [[(-1,[35, 68]), (-1,[36, 58]), (1,[38, 56])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨2,3,4,1,8⟩
def clause : Clause := [[(1,[234, 128]), (-1,[123, 248]), (-1,[238, 124])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨2,3,4,1,9⟩
def clause : Clause := [[(-1,[234, 129]), (-1,[123, 249]), (1,[239, 124])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨2,4,1,6,9⟩
def clause : Clause := [[(-1,[124, 269]), (1,[246, 129]), (-1,[249, 126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨3,0,4,5,8⟩
def clause : Clause := [[(1,[34, 358]), (-1,[35, 348]), (-1,[38, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨3,0,5,1,8⟩
def clause : Clause := [[(1,[35, 138]), (-1,[13, 358]), (-1,[38, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.plucker ⟨3,2,4,5,1⟩
def clause : Clause := [[(-1,[234, 135]), (1,[235, 134]), (-1,[123, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.plucker ⟨4,0,2,1,7⟩
def clause : Clause := [[(-1,[24, 147]), (1,[14, 247]), (-1,[47, 124])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.plucker ⟨4,2,3,1,8⟩
def clause : Clause := [[(-1,[234, 148]), (-1,[124, 348]), (1,[248, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.plucker ⟨4,2,5,1,8⟩
def clause : Clause := [[(1,[245, 148]), (-1,[124, 458]), (-1,[248, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.plucker ⟨4,2,1,8,9⟩
def clause : Clause := [[(-1,[124, 489]), (-1,[248, 149]), (1,[249, 148])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.plucker ⟨4,3,5,7,8⟩
def clause : Clause := [[(1,[345, 478]), (-1,[347, 458]), (-1,[348, 457])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.plucker ⟨5,0,3,4,8⟩
def clause : Clause := [[(-1,[35, 458]), (-1,[45, 358]), (1,[58, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.plucker ⟨5,0,4,7,8⟩
def clause : Clause := [[(-1,[45, 578]), (1,[57, 458]), (-1,[58, 457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.plucker ⟨5,2,4,1,9⟩
def clause : Clause := [[(-1,[245, 159]), (-1,[125, 459]), (1,[259, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.plucker ⟨5,3,4,1,8⟩
def clause : Clause := [[(1,[345, 158]), (-1,[135, 458]), (-1,[358, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.plucker ⟨5,3,4,1,9⟩
def clause : Clause := [[(-1,[345, 159]), (-1,[135, 459]), (1,[359, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.plucker ⟨5,4,1,7,8⟩
def clause : Clause := [[(-1,[145, 578]), (-1,[457, 158]), (1,[458, 157])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.plucker ⟨5,4,1,8,9⟩
def clause : Clause := [[(1,[145, 589]), (-1,[458, 159]), (-1,[459, 158])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.plucker ⟨1,2,4,5,9⟩
def clause : Clause := [[(-1,[124, 159]), (1,[125, 149]), (-1,[129, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.plucker ⟨7,4,5,8,9⟩
def clause : Clause := [[(1,[457, 789]), (-1,[478, 579]), (-1,[479, 578])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.plucker ⟨8,0,3,4,5⟩
def clause : Clause := [[(-1,[38, 458]), (1,[48, 358]), (-1,[58, 348])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.plucker ⟨8,0,3,4,9⟩
def clause : Clause := [[(-1,[38, 489]), (1,[48, 389]), (-1,[89, 348])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.six 0 3 2 4 8 9
def clause : Clause := [[(-1,[248, 39]), (-1,[489, 23]), (1,[289, 34]), (-1,[249, 38])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.six 0 4 2 1 6 9
def clause : Clause := [[(-1,[126, 49]), (1,[169, 24]), (-1,[269, 14]), (-1,[129, 46])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.six 0 6 3 4 5 8
def clause : Clause := [[(-1,[345, 68]), (-1,[458, 36]), (1,[358, 46]), (-1,[348, 56])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.six 0 8 2 3 4 6
def clause : Clause := [[(-1,[234, 68]), (1,[346, 28]), (-1,[246, 38]), (-1,[236, 48])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.six 2 1 0 3 4 8
def clause : Clause := [[(1,[34, 128]), (-1,[348, 12]), (-1,[48, 123]), (-1,[38, 124])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.six 2 1 0 4 6 9
def clause : Clause := [[(-1,[46, 129]), (-1,[469, 12]), (1,[69, 124]), (-1,[49, 126])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.six 2 6 0 3 4 8
def clause : Clause := [[(1,[34, 268]), (-1,[348, 26]), (-1,[48, 236]), (-1,[38, 246])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.six 2 6 4 1 8 9
def clause : Clause := [[(-1,[148, 269]), (1,[189, 246]), (-1,[489, 126]), (-1,[149, 268])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.six 2 9 0 3 6 8
def clause : Clause := [[(-1,[36, 289]), (1,[368, 29]), (-1,[68, 239]), (-1,[38, 269])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.six 3 1 4 5 7 8
def clause : Clause := [[(-1,[457, 138]), (-1,[578, 134]), (-1,[478, 135]), (1,[458, 137])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C37

namespace C38
def rel : Relation := Relation.six 4 7 0 3 5 8
def clause : Clause := [[(-1,[35, 478]), (-1,[358, 47]), (1,[58, 347]), (-1,[38, 457])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C38

namespace C39
def rel : Relation := Relation.six 4 7 0 3 1 8
def clause : Clause := [[(-1,[13, 478]), (-1,[138, 47]), (1,[18, 347]), (-1,[38, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C39

namespace C40
def rel : Relation := Relation.six 4 8 2 1 6 9
def clause : Clause := [[(-1,[126, 489]), (-1,[169, 248]), (-1,[269, 148]), (1,[129, 468])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C40

namespace C41
def rel : Relation := Relation.six 5 6 0 2 4 8
def clause : Clause := [[(1,[24, 568]), (-1,[248, 56]), (-1,[48, 256]), (-1,[28, 456])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C41

namespace C42
def rel : Relation := Relation.six 5 7 2 4 1 8
def clause : Clause := [[(-1,[124, 578]), (1,[148, 257]), (-1,[128, 457]), (-1,[248, 157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C42

namespace C43
def rel : Relation := Relation.six 5 7 2 4 1 9
def clause : Clause := [[(-1,[124, 579]), (-1,[149, 257]), (-1,[129, 457]), (1,[249, 157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C43

namespace C44
def rel : Relation := Relation.six 5 7 3 4 1 8
def clause : Clause := [[(-1,[134, 578]), (1,[148, 357]), (-1,[138, 457]), (-1,[348, 157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C44

namespace C45
def rel : Relation := Relation.six 5 8 0 4 1 7
def clause : Clause := [[(-1,[14, 578]), (-1,[147, 58]), (1,[17, 458]), (-1,[47, 158])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C45

namespace C46
def rel : Relation := Relation.six 5 8 0 4 7 9
def clause : Clause := [[(-1,[47, 589]), (-1,[479, 58]), (1,[79, 458]), (-1,[49, 578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C46

namespace C47
def rel : Relation := Relation.six 5 8 2 3 4 1
def clause : Clause := [[(-1,[234, 158]), (1,[134, 258]), (-1,[124, 358]), (-1,[123, 458])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C47

namespace C48
def rel : Relation := Relation.six 5 8 2 4 7 9
def clause : Clause := [[(-1,[247, 589]), (-1,[479, 258]), (1,[279, 458]), (-1,[249, 578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C48

namespace C49
def rel : Relation := Relation.six 5 8 3 4 7 9
def clause : Clause := [[(-1,[347, 589]), (-1,[479, 358]), (1,[379, 458]), (-1,[349, 578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C49

namespace C50
def rel : Relation := Relation.six 5 8 4 6 7 9
def clause : Clause := [[(-1,[467, 589]), (1,[679, 458]), (-1,[479, 568]), (-1,[469, 578])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C50

namespace C51
def rel : Relation := Relation.six 6 8 0 2 4 1
def clause : Clause := [[(1,[24, 168]), (-1,[124, 68]), (-1,[14, 268]), (-1,[12, 468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C51

namespace C52
def rel : Relation := Relation.six 6 9 0 2 4 8
def clause : Clause := [[(1,[24, 689]), (-1,[248, 69]), (-1,[48, 269]), (-1,[28, 469])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C52

namespace C53
def rel : Relation := Relation.six 6 9 2 3 4 1
def clause : Clause := [[(-1,[234, 169]), (-1,[134, 269]), (1,[124, 369]), (-1,[123, 469])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C53

namespace C54
def rel : Relation := Relation.six 7 8 3 4 5 1
def clause : Clause := [[(1,[345, 178]), (-1,[145, 378]), (-1,[135, 478]), (-1,[134, 578])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C54

namespace C55
def rel : Relation := Relation.six 8 9 2 3 4 1
def clause : Clause := [[(-1,[234, 189]), (1,[134, 289]), (-1,[124, 389]), (-1,[123, 489])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C55

namespace C56
def rel : Relation := Relation.affine (0,2,4,6)
def clause : Clause := [[(1,[24]), (-1,[46]), (-1,[26]), (-1,[246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C56

namespace C57
def rel : Relation := Relation.affine (0,2,6,9)
def clause : Clause := [[(-1,[26]), (-1,[69]), (1,[29]), (-1,[269])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C57

namespace C58
def rel : Relation := Relation.affine (0,3,4,6)
def clause : Clause := [[(1,[34]), (-1,[46]), (-1,[36]), (-1,[346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C58

namespace C59
def rel : Relation := Relation.affine (0,3,6,8)
def clause : Clause := [[(-1,[36]), (-1,[68]), (1,[38]), (-1,[368])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C59

namespace C60
def rel : Relation := Relation.affine (0,3,6,9)
def clause : Clause := [[(-1,[36]), (-1,[69]), (1,[39]), (-1,[369])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C60

namespace C61
def rel : Relation := Relation.affine (0,4,5,7)
def clause : Clause := [[(1,[45]), (-1,[57]), (-1,[47]), (-1,[457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C61

namespace C62
def rel : Relation := Relation.affine (0,4,1,7)
def clause : Clause := [[(1,[14]), (-1,[17]), (-1,[47]), (-1,[147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C62

namespace C63
def rel : Relation := Relation.affine (0,4,7,9)
def clause : Clause := [[(-1,[47]), (-1,[79]), (1,[49]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C63

namespace C64
def rel : Relation := Relation.affine (2,4,5,7)
def clause : Clause := [[(1,[245]), (-1,[257]), (-1,[247]), (-1,[457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C64

namespace C65
def rel : Relation := Relation.affine (2,4,7,9)
def clause : Clause := [[(-1,[247]), (-1,[279]), (1,[249]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C65

namespace C66
def rel : Relation := Relation.affine (2,1,6,8)
def clause : Clause := [[(-1,[126]), (-1,[268]), (1,[128]), (-1,[168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C66

namespace C67
def rel : Relation := Relation.affine (2,1,6,9)
def clause : Clause := [[(-1,[126]), (-1,[269]), (1,[129]), (-1,[169])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C67

namespace C68
def rel : Relation := Relation.affine (3,4,5,7)
def clause : Clause := [[(1,[345]), (-1,[357]), (-1,[347]), (-1,[457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C68

namespace C69
def rel : Relation := Relation.affine (3,4,1,7)
def clause : Clause := [[(1,[134]), (-1,[137]), (-1,[347]), (-1,[147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C69

namespace C70
def rel : Relation := Relation.affine (3,4,7,9)
def clause : Clause := [[(-1,[347]), (-1,[379]), (1,[349]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C70

namespace C71
def rel : Relation := Relation.affine (4,1,7,8)
def clause : Clause := [[(-1,[147]), (-1,[478]), (1,[148]), (-1,[178])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C71

namespace C72
def rel : Relation := Relation.affine (4,6,7,9)
def clause : Clause := [[(-1,[467]), (-1,[479]), (1,[469]), (-1,[679])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C72

namespace C73
def rel : Relation := Relation.affine (4,7,8,9)
def clause : Clause := [[(-1,[478]), (1,[489]), (-1,[479]), (-1,[789])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C73

namespace C74
def rel : Relation := Relation.supportPent (0,1,9,5,4) false
def clause : Clause := [(rel.index facts true).getD []]
end C74

namespace C75
def terms : SignedPoly := [(1,[]),(-1,[(1,3,4)]),(-1,[(1,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C75

namespace C76
def terms : SignedPoly := [((249/1000),[]), (-1,[(3,8,4)])]
def clause : Clause := [(terms.index facts).getD []]
end C76

namespace C77
def terms : SignedPoly := [((249/1000),[]), (-1,[(9,1,0)])]
def clause : Clause := [(terms.index facts).getD []]
end C77

namespace C78
def terms : SignedPoly := [((249/1000),[]), (-1,[(1,0,2)])]
def clause : Clause := [(terms.index facts).getD []]
end C78

namespace C79
def terms : SignedPoly := earSupportTerms (0,5,4,8,3) false (1156/625)
def clause : Clause := [(terms.index facts).getD []]
end C79

namespace C80
def terms : SignedPoly := earSupportTerms (1,4,8,6,0) false (20164/15625)
def clause : Clause := [(terms.index facts).getD []]
end C80

namespace C81
def terms : SignedPoly := earSupportTerms (4,8,3,2,1) false (20164/15625)
def clause : Clause := [(terms.index facts).getD []]
end C81

namespace C82
def terms : SignedPoly := earSupportTerms (3,1,5,7,8) false (1646089/1000000)
def clause : Clause := [(terms.index facts).getD []]
end C82

namespace C83
def rel : Relation := Relation.fan (0,3,4) 6
def clause : Clause := [[(1,[34]), (-1,[36]), (-1,[346]), (-1,[46])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C83

namespace C84
def rel : Relation := Relation.fan (0,3,1) 6
def clause : Clause := [[(1,[13]), (-1,[36]), (-1,[136]), (-1,[16])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C84

namespace C85
def rel : Relation := Relation.fan (0,3,7) 6
def clause : Clause := [[(1,[37]), (-1,[36]), (-1,[367]), (-1,[67])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C85

namespace C86
def rel : Relation := Relation.fan (0,3,8) 6
def clause : Clause := [[(1,[38]), (-1,[36]), (-1,[368]), (-1,[68])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C86

namespace C87
def rel : Relation := Relation.fan (0,3,9) 6
def clause : Clause := [[(1,[39]), (-1,[36]), (-1,[369]), (-1,[69])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C87

namespace C88
def rel : Relation := Relation.fan (0,4,5) 7
def clause : Clause := [[(1,[45]), (-1,[47]), (-1,[457]), (-1,[57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C88

namespace C89
def rel : Relation := Relation.fan (0,4,1) 7
def clause : Clause := [[(1,[14]), (-1,[47]), (-1,[147]), (-1,[17])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C89

namespace C90
def rel : Relation := Relation.fan (0,4,9) 7
def clause : Clause := [[(1,[49]), (-1,[47]), (-1,[479]), (-1,[79])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C90

namespace C91
def rel : Relation := Relation.fan (2,4,5) 7
def clause : Clause := [[(1,[245]), (-1,[247]), (-1,[457]), (-1,[257])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C91

namespace C92
def rel : Relation := Relation.fan (2,4,1) 6
def clause : Clause := [[(1,[124]), (-1,[246]), (-1,[146]), (-1,[126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C92

namespace C93
def rel : Relation := Relation.fan (2,4,9) 7
def clause : Clause := [[(1,[249]), (-1,[247]), (-1,[479]), (-1,[279])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C93

namespace C94
def rel : Relation := Relation.fan (2,1,7) 6
def clause : Clause := [[(1,[127]), (-1,[126]), (-1,[167]), (-1,[267])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C94

namespace C95
def rel : Relation := Relation.fan (3,4,5) 7
def clause : Clause := [[(1,[345]), (-1,[347]), (-1,[457]), (-1,[357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C95

namespace C96
def rel : Relation := Relation.fan (3,4,1) 7
def clause : Clause := [[(1,[134]), (-1,[347]), (-1,[147]), (-1,[137])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C96

namespace C97
def rel : Relation := Relation.fan (3,4,9) 7
def clause : Clause := [[(1,[349]), (-1,[347]), (-1,[479]), (-1,[379])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C97

namespace C98
def rel : Relation := Relation.fan (4,5,6) 7
def clause : Clause := [[(1,[456]), (-1,[457]), (-1,[567]), (-1,[467])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C98

namespace C99
def rel : Relation := Relation.fan (4,1,8) 7
def clause : Clause := [[(1,[148]), (-1,[147]), (-1,[178]), (-1,[478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C99

namespace C100
def rel : Relation := Relation.fan (4,6,9) 7
def clause : Clause := [[(1,[469]), (-1,[467]), (-1,[679]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C100

namespace C101
def rel : Relation := Relation.fan (4,8,9) 7
def clause : Clause := [[(1,[489]), (-1,[478]), (-1,[789]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C101

namespace C102
def rel : Relation := Relation.plucker ⟨2,3,4,5,1⟩
def clause : Clause := [[(-1,[234, 125]), (1,[235, 124]), (-1,[123, 245])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C102

namespace C103
def rel : Relation := Relation.plucker ⟨4,0,3,5,8⟩
def clause : Clause := [[(-1,[34, 458]), (-1,[45, 348]), (1,[48, 345])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C103

namespace C104
def rel : Relation := Relation.plucker ⟨4,2,3,5,8⟩
def clause : Clause := [[(-1,[234, 458]), (-1,[245, 348]), (1,[248, 345])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C104

namespace C105
def rel : Relation := Relation.plucker ⟨4,2,1,6,7⟩
def clause : Clause := [[(-1,[124, 467]), (-1,[246, 147]), (1,[247, 146])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C105

namespace C106
def rel : Relation := Relation.plucker ⟨5,3,4,7,8⟩
def clause : Clause := [[(-1,[345, 578]), (1,[357, 458]), (-1,[358, 457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C106

namespace C107
def rel : Relation := Relation.plucker ⟨5,3,7,8,9⟩
def clause : Clause := [[(1,[357, 589]), (-1,[358, 579]), (-1,[359, 578])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C107

namespace C108
def rel : Relation := Relation.plucker ⟨1,2,4,5,6⟩
def clause : Clause := [[(1,[124, 156]), (-1,[125, 146]), (-1,[126, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C108

namespace C109
def rel : Relation := Relation.plucker ⟨6,0,2,4,9⟩
def clause : Clause := [[(-1,[26, 469]), (-1,[46, 269]), (1,[69, 246])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C109

namespace C110
def rel : Relation := Relation.plucker ⟨6,0,3,4,1⟩
def clause : Clause := [[(-1,[36, 146]), (-1,[46, 136]), (1,[16, 346])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C110

namespace C111
def rel : Relation := Relation.plucker ⟨6,2,4,1,9⟩
def clause : Clause := [[(1,[246, 169]), (-1,[126, 469]), (-1,[269, 146])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C111

namespace C112
def rel : Relation := Relation.plucker ⟨7,0,3,4,5⟩
def clause : Clause := [[(-1,[37, 457]), (-1,[47, 357]), (1,[57, 347])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C112

namespace C113
def rel : Relation := Relation.plucker ⟨7,0,3,4,1⟩
def clause : Clause := [[(-1,[37, 147]), (-1,[47, 137]), (1,[17, 347])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C113

namespace C114
def rel : Relation := Relation.plucker ⟨7,2,5,1,9⟩
def clause : Clause := [[(-1,[257, 179]), (-1,[127, 579]), (1,[279, 157])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C114

namespace C115
def rel : Relation := Relation.plucker ⟨7,3,4,5,8⟩
def clause : Clause := [[(-1,[347, 578]), (1,[357, 478]), (-1,[378, 457])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C115

namespace C116
def rel : Relation := Relation.plucker ⟨7,3,5,8,9⟩
def clause : Clause := [[(1,[357, 789]), (-1,[378, 579]), (-1,[379, 578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C116

namespace C117
def rel : Relation := Relation.plucker ⟨9,2,4,5,1⟩
def clause : Clause := [[(-1,[249, 159]), (1,[259, 149]), (-1,[129, 459])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C117

namespace C118
def rel : Relation := Relation.six 0 6 3 4 1 8
def clause : Clause := [[(-1,[134, 68]), (-1,[148, 36]), (1,[138, 46]), (-1,[348, 16])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C118

namespace C119
def rel : Relation := Relation.six 0 6 3 4 8 9
def clause : Clause := [[(-1,[348, 69]), (-1,[489, 36]), (1,[389, 46]), (-1,[349, 68])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C119

namespace C120
def rel : Relation := Relation.six 2 6 3 5 1 9
def clause : Clause := [[(-1,[135, 269]), (-1,[159, 236]), (1,[139, 256]), (-1,[359, 126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C120

namespace C121
def rel : Relation := Relation.six 2 6 4 5 1 9
def clause : Clause := [[(-1,[145, 269]), (-1,[159, 246]), (1,[149, 256]), (-1,[459, 126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C121

namespace C122
def rel : Relation := Relation.six 2 7 3 4 5 8
def clause : Clause := [[(1,[345, 278]), (-1,[458, 237]), (-1,[358, 247]), (-1,[348, 257])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C122

namespace C123
def rel : Relation := Relation.six 2 7 4 5 1 9
def clause : Clause := [[(1,[145, 279]), (-1,[159, 247]), (-1,[149, 257]), (-1,[459, 127])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C123

namespace C124
def rel : Relation := Relation.six 3 1 2 4 5 8
def clause : Clause := [[(-1,[245, 138]), (-1,[458, 123]), (1,[258, 134]), (-1,[248, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C124

namespace C125
def rel : Relation := Relation.six 3 1 4 5 6 8
def clause : Clause := [[(-1,[456, 138]), (1,[568, 134]), (-1,[468, 135]), (-1,[458, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C125

namespace C126
def rel : Relation := Relation.six 4 1 2 5 7 8
def clause : Clause := [[(1,[257, 148]), (-1,[578, 124]), (-1,[278, 145]), (-1,[258, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C126

namespace C127
def rel : Relation := Relation.six 4 7 0 3 8 9
def clause : Clause := [[(-1,[38, 479]), (-1,[389, 47]), (1,[89, 347]), (-1,[39, 478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C127

namespace C128
def rel : Relation := Relation.six 4 9 3 5 7 8
def clause : Clause := [[(1,[357, 489]), (-1,[578, 349]), (-1,[378, 459]), (-1,[358, 479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C128

namespace C129
def rel : Relation := Relation.six 5 7 0 3 4 8
def clause : Clause := [[(-1,[34, 578]), (-1,[348, 57]), (1,[48, 357]), (-1,[38, 457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C129

namespace C130
def rel : Relation := Relation.six 5 7 0 4 1 8
def clause : Clause := [[(-1,[14, 578]), (1,[148, 57]), (-1,[18, 457]), (-1,[48, 157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C130

namespace C131
def rel : Relation := Relation.six 5 7 2 3 4 8
def clause : Clause := [[(-1,[234, 578]), (-1,[348, 257]), (1,[248, 357]), (-1,[238, 457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C131

namespace C132
def rel : Relation := Relation.affine (0,2,6,8)
def clause : Clause := [[(-1,[26]), (-1,[68]), (1,[28]), (-1,[268])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C132

namespace C133
def rel : Relation := Relation.affine (0,3,1,6)
def clause : Clause := [[(1,[13]), (-1,[16]), (-1,[36]), (-1,[136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C133

namespace C134
def rel : Relation := Relation.affine (0,4,1,6)
def clause : Clause := [[(-1,[14]), (1,[16]), (-1,[46]), (1,[146])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C134

namespace C135
def rel : Relation := Relation.affine (0,1,6,8)
def clause : Clause := [[(1,[16]), (-1,[68]), (-1,[18]), (1,[168])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C135

namespace C136
def rel : Relation := Relation.affine (2,4,1,6)
def clause : Clause := [[(1,[124]), (-1,[126]), (-1,[246]), (-1,[146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C136

namespace C137
def rel : Relation := Relation.affine (2,5,1,6)
def clause : Clause := [[(1,[125]), (-1,[126]), (-1,[256]), (-1,[156])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C137

namespace C138
def rel : Relation := Relation.supportPent (1,9,5,7,2) false
def clause : Clause := [(rel.index facts true).getD []]
end C138

namespace C139
def terms : SignedPoly := [(1,[]),(-1,[(1,3,5)]),(-1,[(3,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C139

namespace C140
def rel : Relation := Relation.fan (2,1,8) 6
def clause : Clause := [[(1,[128]), (-1,[126]), (-1,[168]), (-1,[268])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C140

namespace C141
def rel : Relation := Relation.fan (4,1,6) 7
def clause : Clause := [[(1,[146]), (-1,[147]), (-1,[167]), (-1,[467])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C141

namespace C142
def rel : Relation := Relation.plucker ⟨0,2,4,6,8⟩
def clause : Clause := [[(-1,[24, 68]), (-1,[26, 48]), (1,[28, 46])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C142

namespace C143
def rel : Relation := Relation.plucker ⟨2,1,6,7,9⟩
def clause : Clause := [[(-1,[126, 279]), (-1,[127, 269]), (1,[129, 267])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C143

namespace C144
def rel : Relation := Relation.plucker ⟨5,0,4,1,9⟩
def clause : Clause := [[(-1,[45, 159]), (-1,[15, 459]), (1,[59, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C144

namespace C145
def rel : Relation := Relation.plucker ⟨1,2,3,4,5⟩
def clause : Clause := [[(-1,[123, 145]), (1,[124, 135]), (-1,[125, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C145

namespace C146
def rel : Relation := Relation.plucker ⟨1,2,3,7,9⟩
def clause : Clause := [[(-1,[123, 179]), (1,[127, 139]), (-1,[129, 137])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C146

namespace C147
def rel : Relation := Relation.plucker ⟨1,2,4,7,9⟩
def clause : Clause := [[(1,[124, 179]), (-1,[127, 149]), (-1,[129, 147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C147

namespace C148
def rel : Relation := Relation.plucker ⟨1,2,4,8,9⟩
def clause : Clause := [[(1,[124, 189]), (-1,[128, 149]), (-1,[129, 148])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C148

namespace C149
def rel : Relation := Relation.plucker ⟨6,0,2,7,9⟩
def clause : Clause := [[(-1,[26, 679]), (-1,[67, 269]), (1,[69, 267])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C149

namespace C150
def rel : Relation := Relation.plucker ⟨7,0,3,5,8⟩
def clause : Clause := [[(-1,[37, 578]), (-1,[57, 378]), (1,[78, 357])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C150

namespace C151
def rel : Relation := Relation.plucker ⟨7,2,3,1,9⟩
def clause : Clause := [[(-1,[237, 179]), (-1,[127, 379]), (1,[279, 137])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C151

namespace C152
def rel : Relation := Relation.plucker ⟨7,2,4,1,6⟩
def clause : Clause := [[(1,[247, 167]), (-1,[127, 467]), (-1,[267, 147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C152

namespace C153
def rel : Relation := Relation.plucker ⟨7,2,5,1,8⟩
def clause : Clause := [[(1,[257, 178]), (-1,[127, 578]), (-1,[278, 157])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C153

namespace C154
def rel : Relation := Relation.plucker ⟨7,2,5,8,9⟩
def clause : Clause := [[(1,[257, 789]), (-1,[278, 579]), (-1,[279, 578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C154

namespace C155
def rel : Relation := Relation.plucker ⟨7,2,1,8,9⟩
def clause : Clause := [[(-1,[127, 789]), (-1,[278, 179]), (1,[279, 178])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C155

namespace C156
def rel : Relation := Relation.plucker ⟨7,3,4,5,1⟩
def clause : Clause := [[(-1,[347, 157]), (-1,[357, 147]), (1,[137, 457])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C156

namespace C157
def rel : Relation := Relation.plucker ⟨7,3,5,1,6⟩
def clause : Clause := [[(-1,[357, 167]), (1,[137, 567]), (-1,[367, 157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C157

namespace C158
def rel : Relation := Relation.plucker ⟨7,3,5,1,8⟩
def clause : Clause := [[(1,[357, 178]), (-1,[137, 578]), (-1,[378, 157])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C158

namespace C159
def rel : Relation := Relation.plucker ⟨7,3,5,1,9⟩
def clause : Clause := [[(-1,[357, 179]), (-1,[137, 579]), (1,[379, 157])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C159

namespace C160
def rel : Relation := Relation.plucker ⟨7,3,1,6,8⟩
def clause : Clause := [[(1,[137, 678]), (-1,[367, 178]), (-1,[378, 167])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C160

namespace C161
def rel : Relation := Relation.plucker ⟨7,3,1,8,9⟩
def clause : Clause := [[(-1,[137, 789]), (-1,[378, 179]), (1,[379, 178])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C161

namespace C162
def rel : Relation := Relation.plucker ⟨7,4,5,1,6⟩
def clause : Clause := [[(1,[457, 167]), (-1,[147, 567]), (-1,[467, 157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C162

namespace C163
def rel : Relation := Relation.plucker ⟨7,4,1,6,8⟩
def clause : Clause := [[(-1,[147, 678]), (-1,[467, 178]), (1,[478, 167])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C163

namespace C164
def rel : Relation := Relation.plucker ⟨7,4,1,8,9⟩
def clause : Clause := [[(-1,[147, 789]), (-1,[478, 179]), (1,[479, 178])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C164

namespace C165
def rel : Relation := Relation.plucker ⟨7,5,1,8,9⟩
def clause : Clause := [[(1,[157, 789]), (-1,[578, 179]), (-1,[579, 178])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C165

namespace C166
def rel : Relation := Relation.plucker ⟨8,0,3,4,7⟩
def clause : Clause := [[(-1,[38, 478]), (1,[48, 378]), (-1,[78, 348])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C166

namespace C167
def rel : Relation := Relation.plucker ⟨8,2,1,7,9⟩
def clause : Clause := [[(-1,[128, 789]), (-1,[278, 189]), (1,[289, 178])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C167

namespace C168
def rel : Relation := Relation.plucker ⟨8,4,5,1,7⟩
def clause : Clause := [[(1,[458, 178]), (-1,[148, 578]), (-1,[478, 158])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C168

namespace C169
def rel : Relation := Relation.plucker ⟨9,2,5,1,7⟩
def clause : Clause := [[(1,[259, 179]), (-1,[129, 579]), (-1,[279, 159])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C169

namespace C170
def rel : Relation := Relation.plucker ⟨9,2,5,7,8⟩
def clause : Clause := [[(-1,[259, 789]), (1,[279, 589]), (-1,[289, 579])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C170

namespace C171
def rel : Relation := Relation.plucker ⟨9,3,5,1,7⟩
def clause : Clause := [[(1,[359, 179]), (-1,[139, 579]), (-1,[379, 159])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C171

namespace C172
def rel : Relation := Relation.six 0 6 2 5 7 9
def clause : Clause := [[(-1,[257, 69]), (-1,[579, 26]), (1,[279, 56]), (-1,[259, 67])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C172

namespace C173
def rel : Relation := Relation.six 0 8 3 5 1 7
def clause : Clause := [[(-1,[135, 78]), (-1,[157, 38]), (1,[137, 58]), (-1,[357, 18])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C173

namespace C174
def rel : Relation := Relation.six 2 3 4 1 7 8
def clause : Clause := [[(-1,[147, 238]), (-1,[178, 234]), (-1,[478, 123]), (1,[148, 237])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C174

namespace C175
def rel : Relation := Relation.six 2 4 3 5 1 7
def clause : Clause := [[(-1,[135, 247]), (-1,[157, 234]), (1,[137, 245]), (-1,[357, 124])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C175

namespace C176
def rel : Relation := Relation.six 2 4 3 5 1 9
def clause : Clause := [[(1,[135, 249]), (-1,[159, 234]), (-1,[139, 245]), (-1,[359, 124])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C176

namespace C177
def rel : Relation := Relation.six 2 1 3 4 7 9
def clause : Clause := [[(-1,[347, 129]), (-1,[479, 123]), (-1,[379, 124]), (1,[349, 127])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C177

namespace C178
def rel : Relation := Relation.six 2 6 0 5 8 9
def clause : Clause := [[(-1,[58, 269]), (-1,[589, 26]), (1,[89, 256]), (-1,[59, 268])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C178

namespace C179
def rel : Relation := Relation.six 2 6 3 4 5 7
def clause : Clause := [[(1,[345, 267]), (-1,[457, 236]), (-1,[357, 246]), (-1,[347, 256])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C179

namespace C180
def rel : Relation := Relation.six 2 6 3 5 1 7
def clause : Clause := [[(1,[135, 267]), (-1,[157, 236]), (-1,[137, 256]), (-1,[357, 126])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C180

namespace C181
def rel : Relation := Relation.six 2 6 3 1 7 8
def clause : Clause := [[(1,[137, 268]), (-1,[178, 236]), (-1,[378, 126]), (-1,[138, 267])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C181

namespace C182
def rel : Relation := Relation.six 2 6 4 5 7 8
def clause : Clause := [[(-1,[457, 268]), (-1,[578, 246]), (-1,[478, 256]), (1,[458, 267])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C182

namespace C183
def rel : Relation := Relation.six 2 6 5 1 7 9
def clause : Clause := [[(-1,[157, 269]), (1,[179, 256]), (-1,[579, 126]), (-1,[159, 267])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C183

namespace C184
def rel : Relation := Relation.six 2 6 1 7 8 9
def clause : Clause := [[(-1,[178, 269]), (-1,[789, 126]), (1,[189, 267]), (-1,[179, 268])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C184

namespace C185
def rel : Relation := Relation.six 2 7 5 1 8 9
def clause : Clause := [[(1,[158, 279]), (-1,[189, 257]), (-1,[589, 127]), (-1,[159, 278])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C185

namespace C186
def rel : Relation := Relation.six 2 9 3 1 7 8
def clause : Clause := [[(1,[137, 289]), (-1,[178, 239]), (-1,[378, 129]), (-1,[138, 279])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C186

namespace C187
def rel : Relation := Relation.six 2 9 4 5 1 7
def clause : Clause := [[(-1,[145, 279]), (1,[157, 249]), (-1,[147, 259]), (-1,[457, 129])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C187

namespace C188
def rel : Relation := Relation.six 2 9 4 5 7 8
def clause : Clause := [[(-1,[457, 289]), (-1,[578, 249]), (-1,[478, 259]), (1,[458, 279])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C188

namespace C189
def rel : Relation := Relation.six 2 9 4 1 6 7
def clause : Clause := [[(-1,[146, 279]), (1,[167, 249]), (-1,[467, 129]), (-1,[147, 269])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C189

namespace C190
def rel : Relation := Relation.six 3 4 2 1 6 9
def clause : Clause := [[(-1,[126, 349]), (-1,[169, 234]), (-1,[269, 134]), (1,[129, 346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C190

namespace C191
def rel : Relation := Relation.six 3 4 5 1 7 8
def clause : Clause := [[(-1,[157, 348]), (1,[178, 345]), (-1,[578, 134]), (-1,[158, 347])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C191

namespace C192
def rel : Relation := Relation.six 3 4 5 1 7 9
def clause : Clause := [[(1,[157, 349]), (-1,[179, 345]), (-1,[579, 134]), (1,[159, 347])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C192

namespace C193
def rel : Relation := Relation.six 3 4 5 7 8 9
def clause : Clause := [[(-1,[578, 349]), (1,[789, 345]), (-1,[589, 347]), (-1,[579, 348])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C193

namespace C194
def rel : Relation := Relation.six 3 4 1 6 7 9
def clause : Clause := [[(-1,[167, 349]), (1,[679, 134]), (-1,[179, 346]), (1,[169, 347])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C194

namespace C195
def rel : Relation := Relation.six 3 4 1 7 8 9
def clause : Clause := [[(1,[178, 349]), (-1,[789, 134]), (-1,[189, 347]), (-1,[179, 348])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C195

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause, C63.clause, C64.clause, C65.clause, C66.clause, C67.clause, C68.clause, C69.clause, C70.clause, C71.clause, C72.clause, C73.clause, C74.clause, C75.clause, C76.clause, C77.clause, C78.clause, C79.clause, C80.clause, C81.clause, C82.clause, C83.clause, C84.clause, C85.clause, C86.clause, C87.clause, C88.clause, C89.clause, C90.clause, C91.clause, C92.clause, C93.clause, C94.clause, C95.clause, C96.clause, C97.clause, C98.clause, C99.clause, C100.clause, C101.clause, C102.clause, C103.clause, C104.clause, C105.clause, C106.clause, C107.clause, C108.clause, C109.clause, C110.clause, C111.clause, C112.clause, C113.clause, C114.clause, C115.clause, C116.clause, C117.clause, C118.clause, C119.clause, C120.clause, C121.clause, C122.clause, C123.clause, C124.clause, C125.clause, C126.clause, C127.clause, C128.clause, C129.clause, C130.clause, C131.clause, C132.clause, C133.clause, C134.clause, C135.clause, C136.clause, C137.clause, C138.clause, C139.clause, C140.clause, C141.clause, C142.clause, C143.clause, C144.clause, C145.clause, C146.clause, C147.clause, C148.clause, C149.clause, C150.clause, C151.clause, C152.clause, C153.clause, C154.clause, C155.clause, C156.clause, C157.clause, C158.clause, C159.clause, C160.clause, C161.clause, C162.clause, C163.clause, C164.clause, C165.clause, C166.clause, C167.clause, C168.clause, C169.clause, C170.clause, C171.clause, C172.clause, C173.clause, C174.clause, C175.clause, C176.clause, C177.clause, C178.clause, C179.clause, C180.clause, C181.clause, C182.clause, C183.clause, C184.clause, C185.clause, C186.clause, C187.clause, C188.clause, C189.clause, C190.clause, C191.clause, C192.clause, C193.clause, C194.clause, C195.clause]
theorem clauses_hold (p : MixedSigns.AB_EF.RegionalPlacement .good a h b c e f X) (hbox : BoundsRppmpm.Stage1.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel true (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel true (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel false (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel true (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel true (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel false (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel false (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel true (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel true (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel true (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel true (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel true (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel false (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel false (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel false (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel false (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel false (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel true (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel true (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel true (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel true (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel true (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel false (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel true (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel false (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel false (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel false (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel false (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel true (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel true (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel false (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel true (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel false (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel false (by decide) (by decide +kernel)),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel false (by decide) (by decide +kernel)),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel true (by decide) (by decide +kernel)),
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel true (by decide) (by decide +kernel)),
    (by rw [← C37.index_eq]; exact equation_clause hs C37.rel true (by decide) (by decide +kernel)),
    (by rw [← C38.index_eq]; exact equation_clause hs C38.rel false (by decide) (by decide +kernel)),
    (by rw [← C39.index_eq]; exact equation_clause hs C39.rel false (by decide) (by decide +kernel)),
    (by rw [← C40.index_eq]; exact equation_clause hs C40.rel false (by decide) (by decide +kernel)),
    (by rw [← C41.index_eq]; exact equation_clause hs C41.rel true (by decide) (by decide +kernel)),
    (by rw [← C42.index_eq]; exact equation_clause hs C42.rel true (by decide) (by decide +kernel)),
    (by rw [← C43.index_eq]; exact equation_clause hs C43.rel true (by decide) (by decide +kernel)),
    (by rw [← C44.index_eq]; exact equation_clause hs C44.rel true (by decide) (by decide +kernel)),
    (by rw [← C45.index_eq]; exact equation_clause hs C45.rel false (by decide) (by decide +kernel)),
    (by rw [← C46.index_eq]; exact equation_clause hs C46.rel true (by decide) (by decide +kernel)),
    (by rw [← C47.index_eq]; exact equation_clause hs C47.rel true (by decide) (by decide +kernel)),
    (by rw [← C48.index_eq]; exact equation_clause hs C48.rel true (by decide) (by decide +kernel)),
    (by rw [← C49.index_eq]; exact equation_clause hs C49.rel true (by decide) (by decide +kernel)),
    (by rw [← C50.index_eq]; exact equation_clause hs C50.rel false (by decide) (by decide +kernel)),
    (by rw [← C51.index_eq]; exact equation_clause hs C51.rel true (by decide) (by decide +kernel)),
    (by rw [← C52.index_eq]; exact equation_clause hs C52.rel false (by decide) (by decide +kernel)),
    (by rw [← C53.index_eq]; exact equation_clause hs C53.rel false (by decide) (by decide +kernel)),
    (by rw [← C54.index_eq]; exact equation_clause hs C54.rel false (by decide) (by decide +kernel)),
    (by rw [← C55.index_eq]; exact equation_clause hs C55.rel false (by decide) (by decide +kernel)),
    (by rw [← C56.index_eq]; exact equation_clause hs C56.rel true (by decide) (by decide +kernel)),
    (by rw [← C57.index_eq]; exact equation_clause hs C57.rel false (by decide) (by decide +kernel)),
    (by rw [← C58.index_eq]; exact equation_clause hs C58.rel true (by decide) (by decide +kernel)),
    (by rw [← C59.index_eq]; exact equation_clause hs C59.rel false (by decide) (by decide +kernel)),
    (by rw [← C60.index_eq]; exact equation_clause hs C60.rel false (by decide) (by decide +kernel)),
    (by rw [← C61.index_eq]; exact equation_clause hs C61.rel true (by decide) (by decide +kernel)),
    (by rw [← C62.index_eq]; exact equation_clause hs C62.rel true (by decide) (by decide +kernel)),
    (by rw [← C63.index_eq]; exact equation_clause hs C63.rel false (by decide) (by decide +kernel)),
    (by rw [← C64.index_eq]; exact equation_clause hs C64.rel true (by decide) (by decide +kernel)),
    (by rw [← C65.index_eq]; exact equation_clause hs C65.rel false (by decide) (by decide +kernel)),
    (by rw [← C66.index_eq]; exact equation_clause hs C66.rel true (by decide) (by decide +kernel)),
    (by rw [← C67.index_eq]; exact equation_clause hs C67.rel true (by decide) (by decide +kernel)),
    (by rw [← C68.index_eq]; exact equation_clause hs C68.rel true (by decide) (by decide +kernel)),
    (by rw [← C69.index_eq]; exact equation_clause hs C69.rel true (by decide) (by decide +kernel)),
    (by rw [← C70.index_eq]; exact equation_clause hs C70.rel false (by decide) (by decide +kernel)),
    (by rw [← C71.index_eq]; exact equation_clause hs C71.rel false (by decide) (by decide +kernel)),
    (by rw [← C72.index_eq]; exact equation_clause hs C72.rel true (by decide) (by decide +kernel)),
    (by rw [← C73.index_eq]; exact equation_clause hs C73.rel false (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (0,1,9,5,4) false (by decide +kernel) (by decide +kernel),
    signed_clause hs C75.terms (by
      have h := p.upper_area.1
      norm_num [C75.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    signed_clause hs C76.terms (by
      have hO := p.occupied_ear 3 1 (by decide) (triangleTests_sound (a := 8) (b := 4) (c := 5) (x := 7) hs (by decide +kernel))
      have hcap := p.other_ear_area_lt (p.interior 2).2.1 (p.interior 3).2.2.2 (i := 3) (j := 2) (by decide) hO
      change sarea (W 3) (W 8) (W 4) < 249/1000 at hcap
      norm_num [C76.terms,SignedPoly.evaluate,Bracket.eval]
      linarith only [hcap]) (by decide +kernel),
    signed_clause hs C77.terms (by
      have hO := p.occupied_ear 3 1 (by decide) (triangleTests_sound (a := 8) (b := 4) (c := 5) (x := 7) hs (by decide +kernel))
      have hcap := p.other_ear_area_lt (p.interior 2).2.1 (p.interior 3).2.2.2 (i := 3) (j := 6) (by decide) hO
      change sarea (W 9) (W 1) (W 0) < 249/1000 at hcap
      norm_num [C77.terms,SignedPoly.evaluate,Bracket.eval]
      linarith only [hcap]) (by decide +kernel),
    signed_clause hs C78.terms (by
      have hO := p.occupied_ear 3 1 (by decide) (triangleTests_sound (a := 8) (b := 4) (c := 5) (x := 7) hs (by decide +kernel))
      have hcap := p.other_ear_area_lt (p.interior 2).2.1 (p.interior 3).2.2.2 (i := 3) (j := 7) (by decide) hO
      change sarea (W 1) (W 0) (W 2) < 249/1000 at hcap
      norm_num [C78.terms,SignedPoly.evaluate,Bracket.eval]
      linarith only [hcap]) (by decide +kernel),
    ear_support_clause hs 0 5 4 8 3 false (66/125) (66/125) (38/125) (1156/625) (by decide +kernel) (by norm_num)
      (square_floor hs (0,5,4) false (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (0,5,4) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (5,4,8) false (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (5,4,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (4,8,3) false (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (4,8,3) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]))) (by decide +kernel),
    ear_support_clause hs 1 4 8 6 0 false (66/125) (38/125) (38/125) (20164/15625) (by decide +kernel) (by norm_num)
      (square_floor hs (1,4,8) false (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (1,4,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (4,8,6) false (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (4,8,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (8,6,0) false (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (8,6,0) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]))) (by decide +kernel),
    ear_support_clause hs 4 8 3 2 1 false (38/125) (38/125) (66/125) (20164/15625) (by decide +kernel) (by norm_num)
      (square_floor hs (4,8,3) false (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (4,8,3) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (8,3,2) false (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (8,3,2) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (3,2,1) false (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (3,2,1) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]))) (by decide +kernel),
    ear_support_clause hs 3 1 5 7 8 false (27/40) (38/125) (38/125) (1646089/1000000) (by decide +kernel) (by norm_num)
      (square_floor hs (3,1,5) false (27/40) (7125625981/15625000000) (by decide) (by decide +kernel) (by norm_num) (floor_seed hs (3,1,5) false (7125625981/15625000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpm.Stage1.terminalBox 3 1 5 true
              [(-1,[2]), (-1,[4, 5]), (1,[2, 5])] ((-7125625981/15625000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh])))
      (square_floor hs (1,5,7) false (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (1,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (5,7,8) false (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (5,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]))) (by decide +kernel),
    (by rw [← C83.index_eq]; exact equation_clause hs C83.rel true (by decide) (by decide +kernel)),
    (by rw [← C84.index_eq]; exact equation_clause hs C84.rel true (by decide) (by decide +kernel)),
    (by rw [← C85.index_eq]; exact equation_clause hs C85.rel true (by decide) (by decide +kernel)),
    (by rw [← C86.index_eq]; exact equation_clause hs C86.rel true (by decide) (by decide +kernel)),
    (by rw [← C87.index_eq]; exact equation_clause hs C87.rel true (by decide) (by decide +kernel)),
    (by rw [← C88.index_eq]; exact equation_clause hs C88.rel true (by decide) (by decide +kernel)),
    (by rw [← C89.index_eq]; exact equation_clause hs C89.rel true (by decide) (by decide +kernel)),
    (by rw [← C90.index_eq]; exact equation_clause hs C90.rel true (by decide) (by decide +kernel)),
    (by rw [← C91.index_eq]; exact equation_clause hs C91.rel true (by decide) (by decide +kernel)),
    (by rw [← C92.index_eq]; exact equation_clause hs C92.rel true (by decide) (by decide +kernel)),
    (by rw [← C93.index_eq]; exact equation_clause hs C93.rel true (by decide) (by decide +kernel)),
    (by rw [← C94.index_eq]; exact equation_clause hs C94.rel false (by decide) (by decide +kernel)),
    (by rw [← C95.index_eq]; exact equation_clause hs C95.rel true (by decide) (by decide +kernel)),
    (by rw [← C96.index_eq]; exact equation_clause hs C96.rel true (by decide) (by decide +kernel)),
    (by rw [← C97.index_eq]; exact equation_clause hs C97.rel true (by decide) (by decide +kernel)),
    (by rw [← C98.index_eq]; exact equation_clause hs C98.rel true (by decide) (by decide +kernel)),
    (by rw [← C99.index_eq]; exact equation_clause hs C99.rel true (by decide) (by decide +kernel)),
    (by rw [← C100.index_eq]; exact equation_clause hs C100.rel false (by decide) (by decide +kernel)),
    (by rw [← C101.index_eq]; exact equation_clause hs C101.rel false (by decide) (by decide +kernel)),
    (by rw [← C102.index_eq]; exact equation_clause hs C102.rel false (by decide) (by decide +kernel)),
    (by rw [← C103.index_eq]; exact equation_clause hs C103.rel false (by decide) (by decide +kernel)),
    (by rw [← C104.index_eq]; exact equation_clause hs C104.rel false (by decide) (by decide +kernel)),
    (by rw [← C105.index_eq]; exact equation_clause hs C105.rel false (by decide) (by decide +kernel)),
    (by rw [← C106.index_eq]; exact equation_clause hs C106.rel true (by decide) (by decide +kernel)),
    (by rw [← C107.index_eq]; exact equation_clause hs C107.rel false (by decide) (by decide +kernel)),
    (by rw [← C108.index_eq]; exact equation_clause hs C108.rel false (by decide) (by decide +kernel)),
    (by rw [← C109.index_eq]; exact equation_clause hs C109.rel false (by decide) (by decide +kernel)),
    (by rw [← C110.index_eq]; exact equation_clause hs C110.rel false (by decide) (by decide +kernel)),
    (by rw [← C111.index_eq]; exact equation_clause hs C111.rel false (by decide) (by decide +kernel)),
    (by rw [← C112.index_eq]; exact equation_clause hs C112.rel false (by decide) (by decide +kernel)),
    (by rw [← C113.index_eq]; exact equation_clause hs C113.rel false (by decide) (by decide +kernel)),
    (by rw [← C114.index_eq]; exact equation_clause hs C114.rel false (by decide) (by decide +kernel)),
    (by rw [← C115.index_eq]; exact equation_clause hs C115.rel false (by decide) (by decide +kernel)),
    (by rw [← C116.index_eq]; exact equation_clause hs C116.rel true (by decide) (by decide +kernel)),
    (by rw [← C117.index_eq]; exact equation_clause hs C117.rel true (by decide) (by decide +kernel)),
    (by rw [← C118.index_eq]; exact equation_clause hs C118.rel false (by decide) (by decide +kernel)),
    (by rw [← C119.index_eq]; exact equation_clause hs C119.rel true (by decide) (by decide +kernel)),
    (by rw [← C120.index_eq]; exact equation_clause hs C120.rel true (by decide) (by decide +kernel)),
    (by rw [← C121.index_eq]; exact equation_clause hs C121.rel true (by decide) (by decide +kernel)),
    (by rw [← C122.index_eq]; exact equation_clause hs C122.rel false (by decide) (by decide +kernel)),
    (by rw [← C123.index_eq]; exact equation_clause hs C123.rel true (by decide) (by decide +kernel)),
    (by rw [← C124.index_eq]; exact equation_clause hs C124.rel true (by decide) (by decide +kernel)),
    (by rw [← C125.index_eq]; exact equation_clause hs C125.rel true (by decide) (by decide +kernel)),
    (by rw [← C126.index_eq]; exact equation_clause hs C126.rel false (by decide) (by decide +kernel)),
    (by rw [← C127.index_eq]; exact equation_clause hs C127.rel true (by decide) (by decide +kernel)),
    (by rw [← C128.index_eq]; exact equation_clause hs C128.rel false (by decide) (by decide +kernel)),
    (by rw [← C129.index_eq]; exact equation_clause hs C129.rel true (by decide) (by decide +kernel)),
    (by rw [← C130.index_eq]; exact equation_clause hs C130.rel true (by decide) (by decide +kernel)),
    (by rw [← C131.index_eq]; exact equation_clause hs C131.rel true (by decide) (by decide +kernel)),
    (by rw [← C132.index_eq]; exact equation_clause hs C132.rel false (by decide) (by decide +kernel)),
    (by rw [← C133.index_eq]; exact equation_clause hs C133.rel true (by decide) (by decide +kernel)),
    (by rw [← C134.index_eq]; exact equation_clause hs C134.rel false (by decide) (by decide +kernel)),
    (by rw [← C135.index_eq]; exact equation_clause hs C135.rel false (by decide) (by decide +kernel)),
    (by rw [← C136.index_eq]; exact equation_clause hs C136.rel true (by decide) (by decide +kernel)),
    (by rw [← C137.index_eq]; exact equation_clause hs C137.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (1,9,5,7,2) false (by decide +kernel) (by decide +kernel),
    signed_clause hs C139.terms (by
      have h := p.upper_area.2
      norm_num [C139.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    (by rw [← C140.index_eq]; exact equation_clause hs C140.rel false (by decide) (by decide +kernel)),
    (by rw [← C141.index_eq]; exact equation_clause hs C141.rel true (by decide) (by decide +kernel)),
    (by rw [← C142.index_eq]; exact equation_clause hs C142.rel false (by decide) (by decide +kernel)),
    (by rw [← C143.index_eq]; exact equation_clause hs C143.rel true (by decide) (by decide +kernel)),
    (by rw [← C144.index_eq]; exact equation_clause hs C144.rel true (by decide) (by decide +kernel)),
    (by rw [← C145.index_eq]; exact equation_clause hs C145.rel false (by decide) (by decide +kernel)),
    (by rw [← C146.index_eq]; exact equation_clause hs C146.rel false (by decide) (by decide +kernel)),
    (by rw [← C147.index_eq]; exact equation_clause hs C147.rel true (by decide) (by decide +kernel)),
    (by rw [← C148.index_eq]; exact equation_clause hs C148.rel true (by decide) (by decide +kernel)),
    (by rw [← C149.index_eq]; exact equation_clause hs C149.rel false (by decide) (by decide +kernel)),
    (by rw [← C150.index_eq]; exact equation_clause hs C150.rel false (by decide) (by decide +kernel)),
    (by rw [← C151.index_eq]; exact equation_clause hs C151.rel true (by decide) (by decide +kernel)),
    (by rw [← C152.index_eq]; exact equation_clause hs C152.rel true (by decide) (by decide +kernel)),
    (by rw [← C153.index_eq]; exact equation_clause hs C153.rel false (by decide) (by decide +kernel)),
    (by rw [← C154.index_eq]; exact equation_clause hs C154.rel true (by decide) (by decide +kernel)),
    (by rw [← C155.index_eq]; exact equation_clause hs C155.rel false (by decide) (by decide +kernel)),
    (by rw [← C156.index_eq]; exact equation_clause hs C156.rel false (by decide) (by decide +kernel)),
    (by rw [← C157.index_eq]; exact equation_clause hs C157.rel true (by decide) (by decide +kernel)),
    (by rw [← C158.index_eq]; exact equation_clause hs C158.rel false (by decide) (by decide +kernel)),
    (by rw [← C159.index_eq]; exact equation_clause hs C159.rel false (by decide) (by decide +kernel)),
    (by rw [← C160.index_eq]; exact equation_clause hs C160.rel false (by decide) (by decide +kernel)),
    (by rw [← C161.index_eq]; exact equation_clause hs C161.rel false (by decide) (by decide +kernel)),
    (by rw [← C162.index_eq]; exact equation_clause hs C162.rel true (by decide) (by decide +kernel)),
    (by rw [← C163.index_eq]; exact equation_clause hs C163.rel false (by decide) (by decide +kernel)),
    (by rw [← C164.index_eq]; exact equation_clause hs C164.rel true (by decide) (by decide +kernel)),
    (by rw [← C165.index_eq]; exact equation_clause hs C165.rel false (by decide) (by decide +kernel)),
    (by rw [← C166.index_eq]; exact equation_clause hs C166.rel false (by decide) (by decide +kernel)),
    (by rw [← C167.index_eq]; exact equation_clause hs C167.rel true (by decide) (by decide +kernel)),
    (by rw [← C168.index_eq]; exact equation_clause hs C168.rel false (by decide) (by decide +kernel)),
    (by rw [← C169.index_eq]; exact equation_clause hs C169.rel true (by decide) (by decide +kernel)),
    (by rw [← C170.index_eq]; exact equation_clause hs C170.rel true (by decide) (by decide +kernel)),
    (by rw [← C171.index_eq]; exact equation_clause hs C171.rel true (by decide) (by decide +kernel)),
    (by rw [← C172.index_eq]; exact equation_clause hs C172.rel true (by decide) (by decide +kernel)),
    (by rw [← C173.index_eq]; exact equation_clause hs C173.rel false (by decide) (by decide +kernel)),
    (by rw [← C174.index_eq]; exact equation_clause hs C174.rel false (by decide) (by decide +kernel)),
    (by rw [← C175.index_eq]; exact equation_clause hs C175.rel false (by decide) (by decide +kernel)),
    (by rw [← C176.index_eq]; exact equation_clause hs C176.rel true (by decide) (by decide +kernel)),
    (by rw [← C177.index_eq]; exact equation_clause hs C177.rel true (by decide) (by decide +kernel)),
    (by rw [← C178.index_eq]; exact equation_clause hs C178.rel false (by decide) (by decide +kernel)),
    (by rw [← C179.index_eq]; exact equation_clause hs C179.rel false (by decide) (by decide +kernel)),
    (by rw [← C180.index_eq]; exact equation_clause hs C180.rel false (by decide) (by decide +kernel)),
    (by rw [← C181.index_eq]; exact equation_clause hs C181.rel true (by decide) (by decide +kernel)),
    (by rw [← C182.index_eq]; exact equation_clause hs C182.rel true (by decide) (by decide +kernel)),
    (by rw [← C183.index_eq]; exact equation_clause hs C183.rel true (by decide) (by decide +kernel)),
    (by rw [← C184.index_eq]; exact equation_clause hs C184.rel false (by decide) (by decide +kernel)),
    (by rw [← C185.index_eq]; exact equation_clause hs C185.rel true (by decide) (by decide +kernel)),
    (by rw [← C186.index_eq]; exact equation_clause hs C186.rel true (by decide) (by decide +kernel)),
    (by rw [← C187.index_eq]; exact equation_clause hs C187.rel true (by decide) (by decide +kernel)),
    (by rw [← C188.index_eq]; exact equation_clause hs C188.rel true (by decide) (by decide +kernel)),
    (by rw [← C189.index_eq]; exact equation_clause hs C189.rel true (by decide) (by decide +kernel)),
    (by rw [← C190.index_eq]; exact equation_clause hs C190.rel true (by decide) (by decide +kernel)),
    (by rw [← C191.index_eq]; exact equation_clause hs C191.rel true (by decide) (by decide +kernel)),
    (by rw [← C192.index_eq]; exact equation_clause hs C192.rel true (by decide) (by decide +kernel)),
    (by rw [← C193.index_eq]; exact equation_clause hs C193.rel true (by decide) (by decide +kernel)),
    (by rw [← C194.index_eq]; exact equation_clause hs C194.rel false (by decide) (by decide +kernel)),
    (by rw [← C195.index_eq]; exact equation_clause hs C195.rel false (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [26, 76, 66], ⟨246, false, (4563/10000)⟩⟩, ⟨.polynomial 1, [55, 54, 31], ⟨125, true, (40423/125000)⟩⟩, ⟨.polynomial 2, [10, 55, 53], ⟨169, false, (1198/3125)⟩⟩, ⟨.polynomial 3, [5, 36, 31], ⟨457, false, (18193/100000)⟩⟩, ⟨.polynomial 3, [6, 45, 32], ⟨478, false, (18193/100000)⟩⟩, ⟨.polynomial 4, [80, 67, 79, 68, 30], ⟨89, true, (166331/1000000)⟩⟩, ⟨.polynomial 5, [79, 67, 77, 69, 25], ⟨56, true, (5383/40000)⟩⟩, ⟨.polynomial 6, [67, 63, 65, 64, 16], ⟨234, true, (54257/500000)⟩⟩]
def state0 : List Endpoint := [⟨234, true, (54257/500000)⟩, ⟨56, true, (5383/40000)⟩, ⟨89, true, (166331/1000000)⟩, ⟨478, false, (18193/100000)⟩, ⟨457, false, (18193/100000)⟩, ⟨169, false, (1198/3125)⟩, ⟨125, true, (40423/125000)⟩, ⟨246, false, (4563/10000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 7, [0, 60, 68, 63, 20], ⟨239, true, (62297/500000)⟩⟩, ⟨.polynomial 8, [66, 60, 64, 62, 17], ⟨246, true, (158931/1000000)⟩⟩, ⟨.polynomial 9, [83, 58, 80, 60, 32], ⟨358, true, (15919/100000)⟩⟩, ⟨.polynomial 10, [83, 0, 81, 57, 32], ⟨138, true, (50743/250000)⟩⟩, ⟨.polynomial 11, [4, 58, 72, 62, 18], ⟨235, true, (74249/500000)⟩⟩, ⟨.polynomial 12, [91, 51, 78, 70, 30], ⟨247, true, (121981/1000000)⟩⟩, ⟨.polynomial 13, [6, 51, 71, 62, 20], ⟨248, true, (55291/500000)⟩⟩, ⟨.polynomial 14, [72, 55, 0, 58, 16], ⟨245, true, (68989/200000)⟩⟩]
def state1 : List Endpoint := [⟨245, true, (68989/200000)⟩, ⟨248, true, (55291/500000)⟩, ⟨247, true, (121981/1000000)⟩, ⟨235, true, (74249/500000)⟩, ⟨138, true, (50743/250000)⟩, ⟨358, true, (15919/100000)⟩, ⟨246, true, (158931/1000000)⟩, ⟨239, true, (62297/500000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 14, [73, 56, 1, 59, 29], ⟨148, true, (303103/1000000)⟩⟩, ⟨.polynomial 15, [74, 48, 2, 53, 18], ⟨249, true, (168159/500000)⟩⟩, ⟨.polynomial 16, [25, 13, 66, 59, 58], ⟨347, false, (32223/100000)⟩⟩, ⟨.polynomial 17, [92, 59, 87, 8, 26], ⟨58, true, (337911/1000000)⟩⟩, ⟨.polynomial 18, [88, 48, 0, 61, 22], ⟨57, true, (155933/1000000)⟩⟩, ⟨.polynomial 19, [5, 50, 19, 60, 24], ⟨259, true, (115263/1000000)⟩⟩, ⟨.polynomial 20, [68, 62, 11, 65, 29], ⟨158, true, (138057/500000)⟩⟩, ⟨.polynomial 21, [73, 52, 69, 62, 26], ⟨359, true, (126769/1000000)⟩⟩]
def state2 : List Endpoint := [⟨359, true, (126769/1000000)⟩, ⟨158, true, (138057/500000)⟩, ⟨259, true, (115263/1000000)⟩, ⟨57, true, (155933/1000000)⟩, ⟨58, true, (337911/1000000)⟩, ⟨347, false, (32223/100000)⟩, ⟨249, true, (168159/500000)⟩, ⟨148, true, (303103/1000000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 22, [67, 52, 65, 1, 26], ⟨157, true, (13157/125000)⟩⟩, ⟨.polynomial 23, [65, 54, 64, 2, 28], ⟨589, true, (47869/500000)⟩⟩, ⟨.polynomial 24, [83, 55, 78, 69, 36], ⟨149, true, (12887/100000)⟩⟩, ⟨.polynomial 25, [60, 54, 59, 55, 23], ⟨789, true, (2377/25000)⟩⟩, ⟨.polynomial 26, [98, 68, 8, 76, 33], ⟨48, true, (13197/62500)⟩⟩, ⟨.polynomial 26, [99, 69, 9, 77, 45], ⟨358, true, (181897/1000000)⟩⟩, ⟨.polynomial 27, [100, 61, 24, 78, 46], ⟨389, true, (155333/1000000)⟩⟩, ⟨.polynomial 28, [16, 100, 62, 110, 13, 101, 53], ⟨289, true, (193299/1000000)⟩⟩]
def state3 : List Endpoint := [⟨289, true, (193299/1000000)⟩, ⟨389, true, (155333/1000000)⟩, ⟨358, true, (181897/1000000)⟩, ⟨48, true, (13197/62500)⟩, ⟨789, true, (2377/25000)⟩, ⟨149, true, (12887/100000)⟩, ⟨589, true, (47869/500000)⟩, ⟨157, true, (13157/125000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.polynomial 29, [85, 96, 83, 99, 84, 98, 58], ⟨169, true, (121191/1000000)⟩⟩, ⟨.polynomial 30, [83, 94, 73, 104, 81, 26, 38], ⟨46, true, (124467/1000000)⟩⟩, ⟨.polynomial 31, [26, 95, 24, 104, 93, 5, 58], ⟨346, true, (148183/1000000)⟩⟩, ⟨.polynomial 32, [83, 112, 6, 95, 105, 92, 57], ⟨128, true, (335169/1000000)⟩⟩, ⟨.polynomial 33, [2, 88, 70, 113, 100, 89, 48], ⟨69, true, (99821/1000000)⟩⟩, ⟨.polynomial 34, [85, 113, 8, 96, 107, 27, 59], ⟨268, true, (233/2500)⟩⟩, ⟨.polynomial 35, [21, 89, 69, 91, 11, 0, 37], ⟨189, true, (72481/500000)⟩⟩, ⟨.polynomial 36, [110, 7, 100, 30, 109, 90, 62], ⟨368, true, (3169/31250)⟩⟩]
def state4 : List Endpoint := [⟨368, true, (3169/31250)⟩, ⟨189, true, (72481/500000)⟩, ⟨268, true, (233/2500)⟩, ⟨69, true, (99821/1000000)⟩, ⟨128, true, (335169/1000000)⟩, ⟨346, true, (148183/1000000)⟩, ⟨46, true, (124467/1000000)⟩, ⟨169, true, (121191/1000000)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def steps5 : List Step := [⟨.polynomial 37, [81, 28, 68, 89, 73, 86, 42], ⟨137, true, (1769/6250)⟩⟩, ⟨.polynomial 38, [114, 74, 11, 106, 111, 82, 56], ⟨347, true, (21741/200000)⟩⟩, ⟨.polynomial 39, [114, 75, 30, 107, 112, 80, 23], ⟨18, true, (109813/500000)⟩⟩, ⟨.polynomial 40, [96, 74, 10, 28, 94, 26, 51], ⟨468, true, (118619/1000000)⟩⟩, ⟨.polynomial 41, [29, 37, 15, 98, 119, 86, 70], ⟨568, true, (174933/1000000)⟩⟩, ⟨.polynomial 42, [102, 73, 9, 86, 30, 20, 46], ⟨257, true, (8853/50000)⟩⟩, ⟨.polynomial 43, [103, 73, 19, 0, 98, 87, 57], ⟨157, true, (129547/1000000)⟩⟩, ⟨.polynomial 44, [96, 75, 35, 88, 95, 0, 48], ⟨357, true, (1521/12500)⟩⟩]
def state5 : List Endpoint := [⟨357, true, (1521/12500)⟩, ⟨157, true, (129547/1000000)⟩, ⟨257, true, (8853/50000)⟩, ⟨568, true, (174933/1000000)⟩, ⟨468, true, (118619/1000000)⟩, ⟨18, true, (109813/500000)⟩, ⟨347, true, (21741/200000)⟩, ⟨137, true, (1769/6250)⟩] ++ state4
theorem checked5 : replayWithCorners facts clauses state4 steps5 = some state5 := by
  decide +kernel

def kept6 : List Endpoint := [⟨357, true, (1521/12500)⟩, ⟨257, true, (8853/50000)⟩, ⟨568, true, (174933/1000000)⟩, ⟨468, true, (118619/1000000)⟩, ⟨18, true, (109813/500000)⟩, ⟨347, true, (21741/200000)⟩, ⟨137, true, (1769/6250)⟩, ⟨368, true, (3169/31250)⟩, ⟨189, true, (72481/500000)⟩, ⟨268, true, (233/2500)⟩, ⟨69, true, (99821/1000000)⟩, ⟨346, true, (148183/1000000)⟩, ⟨46, true, (124467/1000000)⟩, ⟨169, true, (121191/1000000)⟩, ⟨389, true, (155333/1000000)⟩, ⟨358, true, (181897/1000000)⟩, ⟨48, true, (13197/62500)⟩, ⟨789, true, (2377/25000)⟩, ⟨149, true, (12887/100000)⟩, ⟨589, true, (47869/500000)⟩, ⟨359, true, (126769/1000000)⟩, ⟨158, true, (138057/500000)⟩, ⟨259, true, (115263/1000000)⟩, ⟨57, true, (155933/1000000)⟩, ⟨58, true, (337911/1000000)⟩, ⟨249, true, (168159/500000)⟩, ⟨248, true, (55291/500000)⟩, ⟨247, true, (121981/1000000)⟩, ⟨235, true, (74249/500000)⟩, ⟨138, true, (50743/250000)⟩, ⟨246, true, (158931/1000000)⟩, ⟨234, true, (54257/500000)⟩, ⟨478, false, (18193/100000)⟩, ⟨169, false, (1198/3125)⟩, ⟨149, false, (1755576091/3437500000)⟩, ⟨148, false, (303150748583/500000000000)⟩, ⟨458, false, (18396491903/50000000000)⟩, ⟨139, false, (69/100)⟩, ⟨358, false, (7115326219/13750000000)⟩, ⟨134, false, (857432085479/1000000000000)⟩, ⟨345, false, (5416969859/10000000000)⟩, ⟨129, false, (97858604699/171875000000)⟩, ⟨128, false, (573297750043/687500000000)⟩, ⟨125, false, (12571664809/15625000000)⟩, ⟨249, false, (437317/500000)⟩, ⟨124, false, (433874069129/500000000000)⟩, ⟨245, false, (69/100)⟩, ⟨89, false, (428192231277/500000000000)⟩, ⟨14, false, (11591/15625)⟩, ⟨45, false, (69/100)⟩, ⟨38, false, (242376661589/440000000000)⟩, ⟨13, false, (392088757/625000000)⟩, ⟨34, false, (3896335503/5000000000)⟩, ⟨29, false, (6021394476839/11000000000000)⟩, ⟨28, false, (5498445916439/11000000000000)⟩, ⟨24, false, (80287456453/125000000000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨489, true, (279/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨469, true, (279/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (279/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (28060992641/200000000000)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (7125625981/15625000000)⟩, ⟨349, true, (279/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (2303814773/5000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨59, true, (93/1000)⟩, ⟨49, true, (279/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨14, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨35, true, (124222057629/250000000000)⟩, ⟨28, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked6 : references state5 [0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 14, 15, 17, 18, 19, 20, 21, 22, 24, 25, 26, 27, 28, 30, 33, 34, 35, 36, 38, 40, 43, 45, 48, 49, 50, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 65, 66, 67, 68, 70, 71, 72, 74, 76, 77, 79, 80, 81, 82, 83, 86, 87, 88, 89, 91, 92, 93, 94, 95, 96, 97, 99, 101, 102, 105, 106, 107, 108, 109, 110, 112, 113, 115, 119, 120, 121, 123, 124, 125] = some kept6 := by decide +kernel

def steps6 : List Step := [⟨.polynomial 45, [85, 56, 63, 24, 84, 21, 36], ⟨17, true, (9029/40000)⟩⟩, ⟨.polynomial 46, [85, 20, 60, 25, 84, 57, 37], ⟨79, true, (180133/1000000)⟩⟩, ⟨.polynomial 47, [33, 23, 79, 17, 82, 67, 41], ⟨258, true, (136477/500000)⟩⟩, ⟨.polynomial 48, [30, 22, 62, 0, 28, 59, 39], ⟨279, true, (185743/1000000)⟩⟩, ⟨.polynomial 49, [9, 23, 63, 19, 75, 60, 40], ⟨379, true, (9049/62500)⟩⟩, ⟨.polynomial 50, [67, 24, 64, 7, 66, 61, 41], ⟨679, true, (138937/1000000)⟩⟩, ⟨.polynomial 51, [83, 87, 91, 15, 97, 9, 61], ⟨168, true, (2471/15625)⟩⟩, ⟨.polynomial 52, [33, 17, 23, 81, 96, 68, 62], ⟨689, true, (3379/20000)⟩⟩]
def state6 : List Endpoint := [⟨689, true, (3379/20000)⟩, ⟨168, true, (2471/15625)⟩, ⟨679, true, (138937/1000000)⟩, ⟨379, true, (9049/62500)⟩, ⟨279, true, (185743/1000000)⟩, ⟨258, true, (136477/500000)⟩, ⟨79, true, (180133/1000000)⟩, ⟨17, true, (9029/40000)⟩] ++ kept6
theorem checked6 : replayWithCorners facts clauses kept6 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.polynomial 53, [39, 21, 81, 82, 88, 69, 53], ⟨369, true, (154241/1000000)⟩⟩, ⟨.polynomial 54, [76, 77, 79, 69, 82, 65, 49], ⟨178, true, (181487/1000000)⟩⟩, ⟨.polynomial 55, [41, 18, 87, 24, 90, 68, 49], ⟨289, true, (46971/200000)⟩⟩, ⟨.polynomial 56, [101, 23, 41], ⟨24, true, (188199/500000)⟩⟩, ⟨.polynomial 57, [102, 22, 86], ⟨29, true, (285821/1000000)⟩⟩, ⟨.polynomial 58, [99, 25, 24], ⟨34, true, (7313/20000)⟩⟩, ⟨.polynomial 59, [100, 95, 21], ⟨38, true, (17963/62500)⟩⟩, ⟨.polynomial 60, [101, 25, 6], ⟨39, true, (173531/500000)⟩⟩]
def state7 : List Endpoint := [⟨39, true, (173531/500000)⟩, ⟨38, true, (17963/62500)⟩, ⟨34, true, (7313/20000)⟩, ⟨29, true, (285821/1000000)⟩, ⟨24, true, (188199/500000)⟩, ⟨289, true, (46971/200000)⟩, ⟨178, true, (181487/1000000)⟩, ⟨369, true, (154241/1000000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.polynomial 61, [100, 39, 82], ⟨45, true, (341933/1000000)⟩⟩, ⟨.polynomial 62, [101, 16, 80], ⟨14, true, (16469/40000)⟩⟩, ⟨.polynomial 63, [102, 16, 77], ⟨49, true, (366133/1000000)⟩⟩, ⟨.polynomial 64, [46, 20, 85], ⟨245, true, (392041/1000000)⟩⟩, ⟨.polynomial 65, [47, 16, 79], ⟨249, true, (100181/250000)⟩⟩, ⟨.polynomial 66, [96, 30, 14], ⟨128, true, (43043/125000)⟩⟩, ⟨.polynomial 67, [97, 96, 35], ⟨129, true, (307191/1000000)⟩⟩, ⟨.polynomial 68, [28, 23, 89], ⟨345, true, (64677/200000)⟩⟩]
def state8 : List Endpoint := [⟨345, true, (64677/200000)⟩, ⟨129, true, (307191/1000000)⟩, ⟨128, true, (43043/125000)⟩, ⟨249, true, (100181/250000)⟩, ⟨245, true, (392041/1000000)⟩, ⟨49, true, (366133/1000000)⟩, ⟨14, true, (16469/40000)⟩, ⟨45, true, (341933/1000000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def steps9 : List Step := [⟨.polynomial 69, [29, 30, 87], ⟨134, true, (96949/200000)⟩⟩, ⟨.polynomial 70, [30, 20, 84], ⟨349, true, (346489/1000000)⟩⟩, ⟨.polynomial 71, [89, 86, 16], ⟨148, true, (367487/1000000)⟩⟩, ⟨.polynomial 72, [89, 86, 21], ⟨469, true, (324937/1000000)⟩⟩, ⟨.polynomial 73, [88, 87, 45], ⟨489, true, (7027/25000)⟩⟩, ⟨.polynomial 74, [11, 78], ⟨15, true, (134021/1000000)⟩⟩, ⟨.polynomial 75, [5], ⟨145, false, (103051/200000)⟩⟩, ⟨.polynomial 76, [], ⟨348, false, (249/1000)⟩⟩]
def state9 : List Endpoint := [⟨348, false, (249/1000)⟩, ⟨145, false, (103051/200000)⟩, ⟨15, true, (134021/1000000)⟩, ⟨489, true, (7027/25000)⟩, ⟨469, true, (324937/1000000)⟩, ⟨148, true, (367487/1000000)⟩, ⟨349, true, (346489/1000000)⟩, ⟨134, true, (96949/200000)⟩] ++ state8
theorem checked9 : replayWithCorners facts clauses state8 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.polynomial 77, [], ⟨19, false, (249/1000)⟩⟩, ⟨.polynomial 78, [], ⟨12, false, (249/1000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 0,9, true⟩, [89, 64, 46, 124, 21, 15], ⟨69, true, (271/2500)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 3,8, false⟩, [90, 65, 47, 125, 20, 113, 107], ⟨368, true, (8819/62500)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,5, false⟩, [90, 45, 117, 126, 19, 16, 101], ⟨456, true, (62353/200000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,1, false⟩, [91, 46, 118, 127, 19, 114, 10], ⟨146, true, (436483/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [92, 47, 119, 128, 122, 65, 98], ⟨467, true, (98391/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 0,1, false⟩, [92, 113, 4, 129, 5, 6], ⟨16, false, (206697/1000000)⟩⟩]
def state10 : List Endpoint := [⟨16, false, (206697/1000000)⟩, ⟨467, true, (98391/1000000)⟩, ⟨146, true, (436483/1000000)⟩, ⟨456, true, (62353/200000)⟩, ⟨368, true, (8819/62500)⟩, ⟨69, true, (271/2500)⟩, ⟨12, false, (249/1000)⟩, ⟨19, false, (249/1000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.barycentric ⟨(0,2,9), 6, 3,4, false⟩, [93, 114, 5, 130, 26, 71, 14], ⟨346, true, (19263/100000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,5, false⟩, [94, 115, 6, 131, 129, 69, 61], ⟨356, true, (193953/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 0,1, true⟩, [94, 1, 54, 128, 129, 24], ⟨16, true, (93699/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 5,8, true⟩, [94, 112, 0, 129, 67, 58, 64], ⟨568, true, (13687/62500)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 0,5, true⟩, [94, 8, 125, 130, 132, 68], ⟨56, true, (140937/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 3,4, true⟩, [95, 9, 126, 131, 97, 117], ⟨346, false, (250221/500000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 5,1, false⟩, [96, 10, 127, 132, 16, 116, 67], ⟨156, true, (26547/125000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 3,8, false⟩, [96, 113, 70, 131, 32, 119, 62], ⟨378, true, (8199/62500)⟩⟩]
def state11 : List Endpoint := [⟨378, true, (8199/62500)⟩, ⟨156, true, (26547/125000)⟩, ⟨346, false, (250221/500000)⟩, ⟨56, true, (140937/1000000)⟩, ⟨568, true, (13687/62500)⟩, ⟨16, true, (93699/1000000)⟩, ⟨356, true, (193953/1000000)⟩, ⟨346, true, (19263/100000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def kept12 : List Endpoint := [⟨378, true, (8199/62500)⟩, ⟨156, true, (26547/125000)⟩, ⟨346, false, (250221/500000)⟩, ⟨56, true, (140937/1000000)⟩, ⟨568, true, (13687/62500)⟩, ⟨16, true, (93699/1000000)⟩, ⟨356, true, (193953/1000000)⟩, ⟨16, false, (206697/1000000)⟩, ⟨467, true, (98391/1000000)⟩, ⟨146, true, (436483/1000000)⟩, ⟨456, true, (62353/200000)⟩, ⟨368, true, (8819/62500)⟩, ⟨69, true, (271/2500)⟩, ⟨348, false, (249/1000)⟩, ⟨145, false, (103051/200000)⟩, ⟨15, true, (134021/1000000)⟩, ⟨489, true, (7027/25000)⟩, ⟨469, true, (324937/1000000)⟩, ⟨148, true, (367487/1000000)⟩, ⟨349, true, (346489/1000000)⟩, ⟨134, true, (96949/200000)⟩, ⟨345, true, (64677/200000)⟩, ⟨129, true, (307191/1000000)⟩, ⟨128, true, (43043/125000)⟩, ⟨249, true, (100181/250000)⟩, ⟨245, true, (392041/1000000)⟩, ⟨49, true, (366133/1000000)⟩, ⟨14, true, (16469/40000)⟩, ⟨45, true, (341933/1000000)⟩, ⟨39, true, (173531/500000)⟩, ⟨24, true, (188199/500000)⟩, ⟨289, true, (46971/200000)⟩, ⟨178, true, (181487/1000000)⟩, ⟨369, true, (154241/1000000)⟩, ⟨689, true, (3379/20000)⟩, ⟨168, true, (2471/15625)⟩, ⟨17, true, (9029/40000)⟩, ⟨357, true, (1521/12500)⟩, ⟨257, true, (8853/50000)⟩, ⟨18, true, (109813/500000)⟩, ⟨347, true, (21741/200000)⟩, ⟨137, true, (1769/6250)⟩, ⟨46, true, (124467/1000000)⟩, ⟨389, true, (155333/1000000)⟩, ⟨358, true, (181897/1000000)⟩, ⟨149, true, (12887/100000)⟩, ⟨589, true, (47869/500000)⟩, ⟨359, true, (126769/1000000)⟩, ⟨259, true, (115263/1000000)⟩, ⟨58, true, (337911/1000000)⟩, ⟨248, true, (55291/500000)⟩, ⟨138, true, (50743/250000)⟩, ⟨246, true, (158931/1000000)⟩, ⟨234, true, (54257/500000)⟩, ⟨478, false, (18193/100000)⟩, ⟨169, false, (1198/3125)⟩, ⟨149, false, (1755576091/3437500000)⟩, ⟨148, false, (303150748583/500000000000)⟩, ⟨458, false, (18396491903/50000000000)⟩, ⟨139, false, (69/100)⟩, ⟨358, false, (7115326219/13750000000)⟩, ⟨134, false, (857432085479/1000000000000)⟩, ⟨345, false, (5416969859/10000000000)⟩, ⟨129, false, (97858604699/171875000000)⟩, ⟨128, false, (573297750043/687500000000)⟩, ⟨125, false, (12571664809/15625000000)⟩, ⟨249, false, (437317/500000)⟩, ⟨124, false, (433874069129/500000000000)⟩, ⟨245, false, (69/100)⟩, ⟨89, false, (428192231277/500000000000)⟩, ⟨14, false, (11591/15625)⟩, ⟨45, false, (69/100)⟩, ⟨38, false, (242376661589/440000000000)⟩, ⟨13, false, (392088757/625000000)⟩, ⟨34, false, (3896335503/5000000000)⟩, ⟨29, false, (6021394476839/11000000000000)⟩, ⟨28, false, (5498445916439/11000000000000)⟩, ⟨24, false, (80287456453/125000000000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (28060992641/200000000000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (7125625981/15625000000)⟩, ⟨348, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨59, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (124222057629/250000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked12 : references state11 [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 12, 13, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 36, 37, 38, 39, 40, 41, 47, 48, 49, 52, 53, 54, 60, 62, 63, 66, 67, 68, 70, 72, 74, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 107, 108, 111, 112, 114, 115, 117, 118, 120, 122, 123, 124, 125, 126, 127, 128, 129, 130, 132, 134, 136, 138, 139] = some kept12 := by decide +kernel

def steps12 : List Step := [⟨.barycentric ⟨(0,4,1), 7, 2,4, false⟩, [70, 82, 36, 98, 30, 92], ⟨247, true, (8387/62500)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 1,9, true⟩, [69, 85, 39, 0, 23, 46, 80], ⟨179, true, (131073/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 2,4, true⟩, [69, 11, 92, 54, 69], ⟨246, false, (169133/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 2,5, true⟩, [70, 12, 93, 55, 28, 68], ⟨256, false, (271627/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 2,1, false⟩, [71, 13, 94, 56, 71], ⟨126, false, (54467/200000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 5,9, false⟩, [72, 14, 95, 57, 53, 88, 84], ⟨569, true, (52099/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 1,9, true⟩, [73, 15, 96, 58, 28, 51], ⟨169, true, (16833/100000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 0,4, false⟩, [70, 0, 96, 97, 84, 34, 33], ⟨46, false, (61083/200000)⟩⟩]
def state12 : List Endpoint := [⟨46, false, (61083/200000)⟩, ⟨169, true, (16833/100000)⟩, ⟨569, true, (52099/500000)⟩, ⟨126, false, (54467/200000)⟩, ⟨256, false, (271627/1000000)⟩, ⟨246, false, (169133/500000)⟩, ⟨179, true, (131073/1000000)⟩, ⟨247, true, (8387/62500)⟩] ++ kept12
theorem checked12 : replayWithCorners facts clauses kept12 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.barycentric ⟨(2,9,1), 6, 2,4, false⟩, [71, 1, 97, 98, 100, 32], ⟨246, true, (178813/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 2,8, false⟩, [72, 2, 98, 99, 32, 40], ⟨268, true, (94607/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 3,4, false⟩, [73, 3, 99, 100, 63, 30, 29], ⟨346, true, (208839/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 4,1, true⟩, [74, 4, 100, 101, 78, 56], ⟨146, false, (28161/50000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 4,8, true⟩, [75, 5, 101, 102, 62, 30, 28], ⟨468, true, (90197/500000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 4,9, true⟩, [76, 6, 102, 103, 79, 69], ⟨469, false, (672327/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 0,9, true⟩, [76, 98, 51, 54, 43, 40, 111], ⟨79, true, (197971/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,9, false⟩, [76, 97, 56, 55, 62, 98, 94], ⟨579, true, (48331/500000)⟩⟩]
def state13 : List Endpoint := [⟨579, true, (48331/500000)⟩, ⟨79, true, (197971/1000000)⟩, ⟨469, false, (672327/1000000)⟩, ⟨468, true, (90197/500000)⟩, ⟨146, false, (28161/50000)⟩, ⟨346, true, (208839/1000000)⟩, ⟨268, true, (94607/1000000)⟩, ⟨246, true, (178813/1000000)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def steps14 : List Step := [⟨.barycentric ⟨(4,5,8), 7, 0,5, true⟩, [74, 94, 97, 100, 44, 65], ⟨57, true, (171841/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,8), 7, 0,1, true⟩, [75, 95, 98, 101, 44, 32, 56], ⟨17, true, (225853/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,8), 7, 0,6, false⟩, [76, 96, 99, 102, 60, 21, 114], ⟨67, true, (11307/100000)⟩⟩, ⟨.barycentric ⟨(4,5,8), 7, 2,6, true⟩, [77, 97, 100, 103, 10, 110, 9], ⟨267, true, (14387/125000)⟩⟩, ⟨.barycentric ⟨(4,5,8), 7, 2,9, true⟩, [78, 98, 101, 104, 44, 68, 51], ⟨279, true, (108823/500000)⟩⟩, ⟨.barycentric ⟨(4,5,8), 7, 3,4, true⟩, [79, 99, 102, 105, 83, 109], ⟨347, false, (122173/500000)⟩⟩, ⟨.barycentric ⟨(4,5,8), 7, 3,5, true⟩, [80, 100, 103, 106, 43, 66], ⟨357, true, (127717/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,8), 7, 3,1, true⟩, [81, 101, 104, 107, 43, 110, 74], ⟨137, true, (338161/1000000)⟩⟩]
def state14 : List Endpoint := [⟨137, true, (338161/1000000)⟩, ⟨357, true, (127717/1000000)⟩, ⟨347, false, (122173/500000)⟩, ⟨279, true, (108823/500000)⟩, ⟨267, true, (14387/125000)⟩, ⟨67, true, (11307/100000)⟩, ⟨17, true, (225853/1000000)⟩, ⟨57, true, (171841/1000000)⟩] ++ state13
theorem checked14 : replayWithCorners facts clauses state13 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.barycentric ⟨(4,5,8), 7, 3,6, true⟩, [82, 102, 105, 108, 13, 30, 35], ⟨367, true, (171583/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,8), 7, 3,8, true⟩, [83, 103, 106, 109, 38, 85], ⟨378, false, (9963/31250)⟩⟩, ⟨.barycentric ⟨(4,5,8), 7, 3,9, true⟩, [84, 104, 107, 110, 45, 73, 69], ⟨379, true, (94763/500000)⟩⟩, ⟨.barycentric ⟨(4,5,8), 7, 5,6, false⟩, [85, 105, 108, 111, 37, 31], ⟨567, true, (134157/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,8), 7, 1,6, false⟩, [86, 106, 109, 112, 37, 29, 63], ⟨167, true, (121103/500000)⟩⟩, ⟨.barycentric ⟨(4,5,8), 7, 6,9, true⟩, [87, 107, 110, 113, 46, 23, 63], ⟨679, true, (4409/25000)⟩⟩, ⟨.barycentric ⟨(4,5,8), 7, 8,9, true⟩, [88, 108, 111, 114, 46, 76], ⟨789, true, (47623/500000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 2,3, false⟩, [19, 2, 39, 113, 84, 126, 125], ⟨237, true, (33041/250000)⟩⟩]
def state15 : List Endpoint := [⟨237, true, (33041/250000)⟩, ⟨789, true, (47623/500000)⟩, ⟨679, true, (4409/25000)⟩, ⟨167, true, (121103/500000)⟩, ⟨567, true, (134157/1000000)⟩, ⟨379, true, (94763/500000)⟩, ⟨378, false, (9963/31250)⟩, ⟨367, true, (171583/1000000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def kept16 : List Endpoint := [⟨237, true, (33041/250000)⟩, ⟨789, true, (47623/500000)⟩, ⟨679, true, (4409/25000)⟩, ⟨167, true, (121103/500000)⟩, ⟨567, true, (134157/1000000)⟩, ⟨379, true, (94763/500000)⟩, ⟨378, false, (9963/31250)⟩, ⟨367, true, (171583/1000000)⟩, ⟨137, true, (338161/1000000)⟩, ⟨357, true, (127717/1000000)⟩, ⟨347, false, (122173/500000)⟩, ⟨279, true, (108823/500000)⟩, ⟨267, true, (14387/125000)⟩, ⟨67, true, (11307/100000)⟩, ⟨17, true, (225853/1000000)⟩, ⟨57, true, (171841/1000000)⟩, ⟨579, true, (48331/500000)⟩, ⟨79, true, (197971/1000000)⟩, ⟨469, false, (672327/1000000)⟩, ⟨468, true, (90197/500000)⟩, ⟨146, false, (28161/50000)⟩, ⟨346, true, (208839/1000000)⟩, ⟨246, true, (178813/1000000)⟩, ⟨46, false, (61083/200000)⟩, ⟨169, true, (16833/100000)⟩, ⟨126, false, (54467/200000)⟩, ⟨256, false, (271627/1000000)⟩, ⟨246, false, (169133/500000)⟩, ⟨179, true, (131073/1000000)⟩, ⟨378, true, (8199/62500)⟩, ⟨156, true, (26547/125000)⟩, ⟨346, false, (250221/500000)⟩, ⟨16, true, (93699/1000000)⟩, ⟨356, true, (193953/1000000)⟩, ⟨16, false, (206697/1000000)⟩, ⟨467, true, (98391/1000000)⟩, ⟨146, true, (436483/1000000)⟩, ⟨368, true, (8819/62500)⟩, ⟨69, true, (271/2500)⟩, ⟨145, false, (103051/200000)⟩, ⟨148, true, (367487/1000000)⟩, ⟨134, true, (96949/200000)⟩, ⟨129, true, (307191/1000000)⟩, ⟨178, true, (181487/1000000)⟩, ⟨369, true, (154241/1000000)⟩, ⟨257, true, (8853/50000)⟩, ⟨46, true, (124467/1000000)⟩, ⟨234, true, (54257/500000)⟩, ⟨478, false, (18193/100000)⟩, ⟨169, false, (1198/3125)⟩, ⟨149, false, (1755576091/3437500000)⟩, ⟨148, false, (303150748583/500000000000)⟩, ⟨458, false, (18396491903/50000000000)⟩, ⟨139, false, (69/100)⟩, ⟨134, false, (857432085479/1000000000000)⟩, ⟨345, false, (5416969859/10000000000)⟩, ⟨129, false, (97858604699/171875000000)⟩, ⟨128, false, (573297750043/687500000000)⟩, ⟨249, false, (437317/500000)⟩, ⟨124, false, (433874069129/500000000000)⟩, ⟨245, false, (69/100)⟩, ⟨89, false, (428192231277/500000000000)⟩, ⟨45, false, (69/100)⟩, ⟨38, false, (242376661589/440000000000)⟩, ⟨13, false, (392088757/625000000)⟩, ⟨34, false, (3896335503/5000000000)⟩, ⟨29, false, (6021394476839/11000000000000)⟩, ⟨28, false, (5498445916439/11000000000000)⟩, ⟨24, false, (80287456453/125000000000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (28060992641/200000000000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (7125625981/15625000000)⟩, ⟨348, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (124222057629/250000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked16 : references state15 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 23, 24, 25, 27, 28, 29, 30, 32, 33, 34, 37, 38, 39, 40, 41, 43, 44, 46, 50, 52, 54, 64, 65, 70, 74, 85, 86, 87, 88, 89, 90, 91, 93, 94, 95, 96, 98, 99, 100, 101, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 130, 131, 132, 133, 134] = some kept16 := by decide +kernel

def steps16 : List Step := [⟨.barycentric ⟨(4,1,6), 7, 2,4, false⟩, [20, 3, 35, 72, 82, 22], ⟨247, true, (150763/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 2,1, false⟩, [21, 4, 36, 73, 60, 26], ⟨127, false, (617843/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 2,9, false⟩, [22, 5, 37, 74, 60, 44, 81], ⟨279, false, (508399/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 3,4, false⟩, [23, 6, 38, 75, 44, 24], ⟨347, true, (23833/200000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 3,5, false⟩, [24, 7, 39, 76, 59, 81, 37], ⟨357, false, (245927/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 3,1, false⟩, [25, 8, 40, 77, 59, 81], ⟨137, false, (550707/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 4,8, true⟩, [26, 9, 41, 78, 46, 25], ⟨478, true, (2937/31250)⟩⟩, ⟨.polynomial 79, [96, 70], ⟨58, true, (174451/500000)⟩⟩]
def state16 : List Endpoint := [⟨58, true, (174451/500000)⟩, ⟨478, true, (2937/31250)⟩, ⟨137, false, (550707/1000000)⟩, ⟨357, false, (245927/1000000)⟩, ⟨347, true, (23833/200000)⟩, ⟨279, false, (508399/1000000)⟩, ⟨127, false, (617843/1000000)⟩, ⟨247, true, (150763/1000000)⟩] ++ kept16
theorem checked16 : replayWithCorners facts clauses kept16 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.polynomial 80, [28, 42], ⟨14, false, (134127/200000)⟩⟩, ⟨.polynomial 81, [49, 68], ⟨248, true, (120383/1000000)⟩⟩, ⟨.polynomial 82, [4, 16], ⟨138, false, (682989/1000000)⟩⟩, ⟨.polynomial 83, [99, 57, 32], ⟨34, true, (213153/500000)⟩⟩, ⟨.polynomial 84, [100, 44, 88], ⟨13, true, (279699/1000000)⟩⟩, ⟨.polynomial 85, [101, 26, 20], ⟨37, true, (377653/1000000)⟩⟩, ⟨.polynomial 86, [102, 100, 51], ⟨38, true, (5111/15625)⟩⟩, ⟨.polynomial 87, [103, 53, 59], ⟨39, true, (355641/1000000)⟩⟩]
def state17 : List Endpoint := [⟨39, true, (355641/1000000)⟩, ⟨38, true, (5111/15625)⟩, ⟨37, true, (377653/1000000)⟩, ⟨13, true, (279699/1000000)⟩, ⟨34, true, (213153/500000)⟩, ⟨138, false, (682989/1000000)⟩, ⟨248, true, (120383/1000000)⟩, ⟨14, false, (134127/200000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def steps18 : List Step := [⟨.polynomial 88, [103, 31, 90], ⟨45, true, (357841/1000000)⟩⟩, ⟨.polynomial 89, [104, 31, 89], ⟨14, true, (411853/1000000)⟩⟩, ⟨.polynomial 89, [9, 105, 90], ⟨17, false, (96927/200000)⟩⟩, ⟨.polynomial 90, [106, 36, 90], ⟨49, true, (383971/1000000)⟩⟩, ⟨.polynomial 91, [19, 65, 94], ⟨245, true, (420823/1000000)⟩⟩, ⟨.polynomial 92, [43, 101, 57], ⟨124, true, (88537/125000)⟩⟩, ⟨.polynomial 93, [21, 33, 93], ⟨249, true, (461409/1000000)⟩⟩, ⟨.polynomial 1, [104, 103, 53], ⟨125, true, (49797/125000)⟩⟩]
def state18 : List Endpoint := [⟨125, true, (49797/125000)⟩, ⟨249, true, (461409/1000000)⟩, ⟨124, true, (88537/125000)⟩, ⟨245, true, (420823/1000000)⟩, ⟨49, true, (383971/1000000)⟩, ⟨17, false, (96927/200000)⟩, ⟨14, true, (411853/1000000)⟩, ⟨45, true, (357841/1000000)⟩] ++ state17
theorem checked18 : replayWithCorners facts clauses state17 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.polynomial 94, [104, 36, 27], ⟨127, true, (225151/500000)⟩⟩, ⟨.polynomial 2, [105, 104, 49], ⟨129, true, (35433/100000)⟩⟩, ⟨.polynomial 95, [22, 35, 100], ⟨345, true, (169941/500000)⟩⟩, ⟨.polynomial 96, [23, 35, 99], ⟨134, true, (275163/500000)⟩⟩, ⟨.polynomial 97, [24, 33, 99], ⟨349, true, (401691/1000000)⟩⟩, ⟨.polynomial 98, [103, 64, 33], ⟨456, true, (81387/250000)⟩⟩, ⟨.polynomial 3, [104, 23, 99], ⟨458, true, (17499/62500)⟩⟩, ⟨.polynomial 99, [103, 24, 74], ⟨148, true, (368471/1000000)⟩⟩]
def state19 : List Endpoint := [⟨148, true, (368471/1000000)⟩, ⟨458, true, (17499/62500)⟩, ⟨456, true, (81387/250000)⟩, ⟨349, true, (401691/1000000)⟩, ⟨134, true, (275163/500000)⟩, ⟨345, true, (169941/500000)⟩, ⟨129, true, (35433/100000)⟩, ⟨127, true, (225151/500000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.polynomial 100, [67, 103, 34], ⟨469, true, (367751/1000000)⟩⟩, ⟨.polynomial 101, [26, 104, 34], ⟨489, true, (28223/100000)⟩⟩, ⟨.polynomial 5, [123, 120, 122, 26, 97], ⟨56, true, (142793/1000000)⟩⟩, ⟨.polynomial 102, [82, 11, 120, 14, 94], ⟨235, true, (185121/1000000)⟩⟩, ⟨.polynomial 6, [121, 26, 119, 14, 93], ⟨234, true, (11927/100000)⟩⟩, ⟨.polynomial 8, [15, 116, 14, 117, 93], ⟨246, true, (191061/1000000)⟩⟩, ⟨.polynomial 9, [127, 116, 23, 11, 103], ⟨358, true, (12623/62500)⟩⟩, ⟨.polynomial 103, [27, 8, 22, 117, 94], ⟨48, true, (281777/1000000)⟩⟩]
def state20 : List Endpoint := [⟨48, true, (281777/1000000)⟩, ⟨358, true, (12623/62500)⟩, ⟨246, true, (191061/1000000)⟩, ⟨234, true, (11927/100000)⟩, ⟨235, true, (185121/1000000)⟩, ⟨56, true, (142793/1000000)⟩, ⟨489, true, (28223/100000)⟩, ⟨469, true, (367751/1000000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def kept21 : List Endpoint := [⟨48, true, (281777/1000000)⟩, ⟨358, true, (12623/62500)⟩, ⟨246, true, (191061/1000000)⟩, ⟨234, true, (11927/100000)⟩, ⟨235, true, (185121/1000000)⟩, ⟨56, true, (142793/1000000)⟩, ⟨489, true, (28223/100000)⟩, ⟨469, true, (367751/1000000)⟩, ⟨148, true, (368471/1000000)⟩, ⟨458, true, (17499/62500)⟩, ⟨456, true, (81387/250000)⟩, ⟨349, true, (401691/1000000)⟩, ⟨134, true, (275163/500000)⟩, ⟨345, true, (169941/500000)⟩, ⟨129, true, (35433/100000)⟩, ⟨127, true, (225151/500000)⟩, ⟨125, true, (49797/125000)⟩, ⟨249, true, (461409/1000000)⟩, ⟨124, true, (88537/125000)⟩, ⟨245, true, (420823/1000000)⟩, ⟨49, true, (383971/1000000)⟩, ⟨17, false, (96927/200000)⟩, ⟨14, true, (411853/1000000)⟩, ⟨39, true, (355641/1000000)⟩, ⟨38, true, (5111/15625)⟩, ⟨37, true, (377653/1000000)⟩, ⟨13, true, (279699/1000000)⟩, ⟨34, true, (213153/500000)⟩, ⟨138, false, (682989/1000000)⟩, ⟨357, false, (245927/1000000)⟩, ⟨279, false, (508399/1000000)⟩, ⟨127, false, (617843/1000000)⟩, ⟨237, true, (33041/250000)⟩, ⟨379, true, (94763/500000)⟩, ⟨137, true, (338161/1000000)⟩, ⟨347, false, (122173/500000)⟩, ⟨579, true, (48331/500000)⟩, ⟨469, false, (672327/1000000)⟩, ⟨468, true, (90197/500000)⟩, ⟨146, false, (28161/50000)⟩, ⟨46, false, (61083/200000)⟩, ⟨256, false, (271627/1000000)⟩, ⟨246, false, (169133/500000)⟩, ⟨179, true, (131073/1000000)⟩, ⟨378, true, (8199/62500)⟩, ⟨346, false, (250221/500000)⟩, ⟨16, false, (206697/1000000)⟩, ⟨467, true, (98391/1000000)⟩, ⟨146, true, (436483/1000000)⟩, ⟨145, false, (103051/200000)⟩, ⟨257, true, (8853/50000)⟩, ⟨46, true, (124467/1000000)⟩, ⟨478, false, (18193/100000)⟩, ⟨169, false, (1198/3125)⟩, ⟨149, false, (1755576091/3437500000)⟩, ⟨148, false, (303150748583/500000000000)⟩, ⟨458, false, (18396491903/50000000000)⟩, ⟨139, false, (69/100)⟩, ⟨134, false, (857432085479/1000000000000)⟩, ⟨345, false, (5416969859/10000000000)⟩, ⟨129, false, (97858604699/171875000000)⟩, ⟨128, false, (573297750043/687500000000)⟩, ⟨249, false, (437317/500000)⟩, ⟨124, false, (433874069129/500000000000)⟩, ⟨245, false, (69/100)⟩, ⟨89, false, (428192231277/500000000000)⟩, ⟨45, false, (69/100)⟩, ⟨38, false, (242376661589/440000000000)⟩, ⟨13, false, (392088757/625000000)⟩, ⟨34, false, (3896335503/5000000000)⟩, ⟨29, false, (6021394476839/11000000000000)⟩, ⟨28, false, (5498445916439/11000000000000)⟩, ⟨24, false, (80287456453/125000000000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (28060992641/200000000000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (7125625981/15625000000)⟩, ⟨348, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (124222057629/250000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked21 : references state20 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 24, 25, 26, 27, 28, 29, 35, 37, 38, 40, 45, 48, 50, 56, 58, 59, 60, 63, 66, 67, 68, 69, 71, 74, 75, 76, 79, 85, 86, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 123, 124, 125, 126, 127, 128, 129, 130, 131] = some kept21 := by decide +kernel

def steps21 : List Step := [⟨.polynomial 104, [3, 9, 19, 82, 59], ⟨248, true, (66947/500000)⟩⟩, ⟨.polynomial 105, [19, 48, 3, 77, 40], ⟨247, true, (155283/1000000)⟩⟩, ⟨.polynomial 20, [83, 11, 3, 81, 61], ⟨158, true, (144011/500000)⟩⟩, ⟨.polynomial 21, [16, 77, 84, 80, 52], ⟨359, true, (71829/500000)⟩⟩, ⟨.polynomial 106, [17, 77, 5, 82, 60], ⟨357, true, (136961/1000000)⟩⟩, ⟨.polynomial 107, [6, 41, 1, 78, 34], ⟨589, true, (133709/1000000)⟩⟩, ⟨.polynomial 108, [22, 54, 90, 85, 69], ⟨156, true, (107711/500000)⟩⟩, ⟨.polynomial 109, [99, 14, 58, 90, 49], ⟨69, true, (67663/500000)⟩⟩]
def state21 : List Endpoint := [⟨69, true, (67663/500000)⟩, ⟨156, true, (107711/500000)⟩, ⟨589, true, (133709/1000000)⟩, ⟨357, true, (136961/1000000)⟩, ⟨359, true, (71829/500000)⟩, ⟨158, true, (144011/500000)⟩, ⟨247, true, (155283/1000000)⟩, ⟨248, true, (66947/500000)⟩] ++ kept21
theorem checked21 : replayWithCorners facts clauses kept21 steps21 = some state21 := by
  decide +kernel

def steps22 : List Step := [⟨.polynomial 110, [98, 56, 59, 88, 53], ⟨16, true, (26061/250000)⟩⟩, ⟨.polynomial 110, [99, 57, 60, 89, 55], ⟨346, true, (25239/100000)⟩⟩, ⟨.polynomial 111, [94, 17, 93, 58, 63], ⟨246, true, (1951/10000)⟩⟩, ⟨.polynomial 111, [95, 18, 94, 59, 53], ⟨169, true, (221109/1000000)⟩⟩, ⟨.polynomial 112, [37, 90, 101, 7, 47], ⟨57, true, (97933/500000)⟩⟩, ⟨.polynomial 113, [38, 89, 102, 47, 34], ⟨347, true, (68681/500000)⟩⟩, ⟨.polynomial 114, [64, 57, 29, 50, 44], ⟨157, true, (2051/15625)⟩⟩, ⟨.polynomial 115, [1, 88, 59, 93, 44], ⟨478, true, (101553/1000000)⟩⟩]
def state22 : List Endpoint := [⟨478, true, (101553/1000000)⟩, ⟨157, true, (2051/15625)⟩, ⟨347, true, (68681/500000)⟩, ⟨57, true, (97933/500000)⟩, ⟨169, true, (221109/1000000)⟩, ⟨246, true, (1951/10000)⟩, ⟨346, true, (25239/100000)⟩, ⟨16, true, (26061/250000)⟩] ++ state21
theorem checked22 : replayWithCorners facts clauses state21 steps22 = some state22 := by
  decide +kernel

def steps23 : List Step := [⟨.polynomial 116, [60, 52, 49, 89, 45], ⟨789, true, (123233/1000000)⟩⟩, ⟨.polynomial 117, [34, 91, 31, 94, 71], ⟨259, true, (2321/15625)⟩⟩, ⟨.polynomial 30, [31, 106, 27, 108, 100, 23, 58], ⟨358, true, (29029/125000)⟩⟩, ⟨.polynomial 118, [31, 107, 27, 109, 101, 10, 59], ⟨138, true, (311519/1000000)⟩⟩, ⟨.polynomial 118, [32, 108, 28, 110, 102, 11, 48], ⟨46, true, (139303/1000000)⟩⟩, ⟨.polynomial 119, [103, 13, 27, 111, 32, 109, 61], ⟨389, true, (249463/1000000)⟩⟩, ⟨.polynomial 32, [104, 115, 22, 109, 46, 40, 91], ⟨128, true, (25581/62500)⟩⟩, ⟨.polynomial 33, [2, 37, 30, 116, 43, 107, 86], ⟨69, true, (68723/500000)⟩⟩]
def state23 : List Endpoint := [⟨69, true, (68723/500000)⟩, ⟨128, true, (25581/62500)⟩, ⟨389, true, (249463/1000000)⟩, ⟨46, true, (139303/1000000)⟩, ⟨138, true, (311519/1000000)⟩, ⟨358, true, (29029/125000)⟩, ⟨259, true, (2321/15625)⟩, ⟨789, true, (123233/1000000)⟩] ++ state22
theorem checked23 : replayWithCorners facts clauses state22 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.polynomial 34, [106, 116, 24, 110, 48, 13, 93], ⟨268, true, (126621/1000000)⟩⟩, ⟨.polynomial 120, [106, 108, 99, 111, 21, 109, 82], ⟨256, true, (93363/1000000)⟩⟩, ⟨.polynomial 121, [105, 109, 100, 15, 103, 110, 67], ⟨149, true, (146677/1000000)⟩⟩, ⟨.polynomial 35, [35, 110, 33, 111, 0, 2, 69], ⟨189, true, (116901/500000)⟩⟩, ⟨.polynomial 122, [37, 60, 9, 26, 110, 78, 87], ⟨278, true, (1033/6250)⟩⟩, ⟨.polynomial 123, [103, 27, 2, 79, 106, 44, 59], ⟨145, true, (161861/1000000)⟩⟩, ⟨.polynomial 124, [49, 10, 39, 117, 29, 111, 88], ⟨258, true, (315209/1000000)⟩⟩, ⟨.polynomial 125, [41, 11, 69, 112, 40, 111, 89], ⟨568, true, (24459/100000)⟩⟩]
def state24 : List Endpoint := [⟨568, true, (24459/100000)⟩, ⟨258, true, (315209/1000000)⟩, ⟨145, true, (161861/1000000)⟩, ⟨278, true, (1033/6250)⟩, ⟨189, true, (116901/500000)⟩, ⟨149, true, (146677/1000000)⟩, ⟨256, true, (93363/1000000)⟩, ⟨268, true, (126621/1000000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def kept25 : List Endpoint := [⟨568, true, (24459/100000)⟩, ⟨258, true, (315209/1000000)⟩, ⟨145, true, (161861/1000000)⟩, ⟨278, true, (1033/6250)⟩, ⟨189, true, (116901/500000)⟩, ⟨149, true, (146677/1000000)⟩, ⟨256, true, (93363/1000000)⟩, ⟨268, true, (126621/1000000)⟩, ⟨69, true, (68723/500000)⟩, ⟨128, true, (25581/62500)⟩, ⟨389, true, (249463/1000000)⟩, ⟨46, true, (139303/1000000)⟩, ⟨138, true, (311519/1000000)⟩, ⟨358, true, (29029/125000)⟩, ⟨259, true, (2321/15625)⟩, ⟨789, true, (123233/1000000)⟩, ⟨478, true, (101553/1000000)⟩, ⟨157, true, (2051/15625)⟩, ⟨347, true, (68681/500000)⟩, ⟨57, true, (97933/500000)⟩, ⟨169, true, (221109/1000000)⟩, ⟨246, true, (1951/10000)⟩, ⟨346, true, (25239/100000)⟩, ⟨16, true, (26061/250000)⟩, ⟨156, true, (107711/500000)⟩, ⟨589, true, (133709/1000000)⟩, ⟨359, true, (71829/500000)⟩, ⟨158, true, (144011/500000)⟩, ⟨247, true, (155283/1000000)⟩, ⟨234, true, (11927/100000)⟩, ⟨235, true, (185121/1000000)⟩, ⟨469, true, (367751/1000000)⟩, ⟨458, true, (17499/62500)⟩, ⟨349, true, (401691/1000000)⟩, ⟨134, true, (275163/500000)⟩, ⟨129, true, (35433/100000)⟩, ⟨249, true, (461409/1000000)⟩, ⟨124, true, (88537/125000)⟩, ⟨49, true, (383971/1000000)⟩, ⟨14, true, (411853/1000000)⟩, ⟨39, true, (355641/1000000)⟩, ⟨38, true, (5111/15625)⟩, ⟨13, true, (279699/1000000)⟩, ⟨34, true, (213153/500000)⟩, ⟨357, false, (245927/1000000)⟩, ⟨127, false, (617843/1000000)⟩, ⟨347, false, (122173/500000)⟩, ⟨579, true, (48331/500000)⟩, ⟨469, false, (672327/1000000)⟩, ⟨146, false, (28161/50000)⟩, ⟨378, true, (8199/62500)⟩, ⟨346, false, (250221/500000)⟩, ⟨16, false, (206697/1000000)⟩, ⟨467, true, (98391/1000000)⟩, ⟨146, true, (436483/1000000)⟩, ⟨478, false, (18193/100000)⟩, ⟨169, false, (1198/3125)⟩, ⟨148, false, (303150748583/500000000000)⟩, ⟨458, false, (18396491903/50000000000)⟩, ⟨134, false, (857432085479/1000000000000)⟩, ⟨345, false, (5416969859/10000000000)⟩, ⟨129, false, (97858604699/171875000000)⟩, ⟨128, false, (573297750043/687500000000)⟩, ⟨249, false, (437317/500000)⟩, ⟨124, false, (433874069129/500000000000)⟩, ⟨245, false, (69/100)⟩, ⟨89, false, (428192231277/500000000000)⟩, ⟨45, false, (69/100)⟩, ⟨38, false, (242376661589/440000000000)⟩, ⟨13, false, (392088757/625000000)⟩, ⟨34, false, (3896335503/5000000000)⟩, ⟨29, false, (6021394476839/11000000000000)⟩, ⟨28, false, (5498445916439/11000000000000)⟩, ⟨24, false, (80287456453/125000000000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (7125625981/15625000000)⟩, ⟨348, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (124222057629/250000000000)⟩, ⟨26, true, (93/1000)⟩]
theorem retainChecked25 : references state24 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 25, 26, 28, 29, 30, 35, 36, 39, 41, 43, 44, 46, 49, 50, 52, 54, 55, 56, 58, 59, 61, 63, 67, 68, 69, 71, 76, 77, 78, 79, 80, 84, 85, 87, 88, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124] = some kept25 := by decide +kernel

def steps25 : List Step := [⟨.polynomial 37, [79, 12, 74, 34, 16, 81, 58], ⟨137, true, (343717/1000000)⟩⟩, ⟨.polynomial 126, [75, 38, 4, 3, 2, 78, 58], ⟨257, true, (100559/500000)⟩⟩, ⟨.polynomial 38, [93, 18, 15, 91, 43, 81, 48], ⟨58, true, (2097/5000)⟩⟩, ⟨.polynomial 39, [45, 19, 15, 92, 44, 80, 49], ⟨18, true, (359311/1000000)⟩⟩, ⟨.polynomial 127, [45, 80, 14, 93, 44, 20, 50], ⟨89, true, (183627/500000)⟩⟩, ⟨.polynomial 128, [79, 38, 55, 83, 18, 81, 49], ⟨489, true, (289333/1000000)⟩⟩, ⟨.polynomial 129, [49, 80, 88, 25, 47, 85, 50], ⟨48, true, (358979/1000000)⟩⟩, ⟨.polynomial 130, [46, 81, 3, 86, 0, 24, 64], ⟨57, true, (98003/500000)⟩⟩]
def state25 : List Endpoint := [⟨57, true, (98003/500000)⟩, ⟨48, true, (358979/1000000)⟩, ⟨489, true, (289333/1000000)⟩, ⟨89, true, (183627/500000)⟩, ⟨18, true, (359311/1000000)⟩, ⟨58, true, (2097/5000)⟩, ⟨257, true, (100559/500000)⟩, ⟨137, true, (343717/1000000)⟩] ++ kept25
theorem checked25 : replayWithCorners facts clauses kept25 steps25 = some state25 := by
  decide +kernel

def steps26 : List Step := [⟨.polynomial 131, [37, 82, 90, 6, 93, 87, 52], ⟨248, true, (156327/1000000)⟩⟩, ⟨.polynomial 42, [46, 83, 18, 88, 0, 26, 66], ⟨257, true, (205271/1000000)⟩⟩, ⟨.polynomial 43, [47, 57, 15, 0, 45, 89, 73], ⟨157, true, (75189/500000)⟩⟩, ⟨.polynomial 44, [45, 85, 23, 90, 93, 0, 68], ⟨357, true, (155263/1000000)⟩⟩, ⟨.polynomial 45, [51, 86, 89, 9, 101, 39, 70], ⟨17, true, (141457/500000)⟩⟩, ⟨.polynomial 46, [102, 38, 89, 10, 51, 87, 71], ⟨79, true, (236861/1000000)⟩⟩, ⟨.polynomial 47, [43, 41, 51, 27, 101, 46, 73], ⟨258, true, (323007/1000000)⟩⟩, ⟨.polynomial 48, [43, 40, 91, 0, 51, 89, 73], ⟨279, true, (15919/62500)⟩⟩]
def state26 : List Endpoint := [⟨279, true, (15919/62500)⟩, ⟨258, true, (323007/1000000)⟩, ⟨79, true, (236861/1000000)⟩, ⟨17, true, (141457/500000)⟩, ⟨357, true, (155263/1000000)⟩, ⟨157, true, (75189/500000)⟩, ⟨257, true, (205271/1000000)⟩, ⟨248, true, (156327/1000000)⟩] ++ state25
theorem checked26 : replayWithCorners facts clauses state25 steps26 = some state26 := by
  decide +kernel

def steps27 : List Step := [⟨.polynomial 49, [34, 41, 92, 29, 49, 90, 74], ⟨379, true, (26269/125000)⟩⟩, ⟨.polynomial 50, [70, 42, 93, 17, 48, 91, 75], ⟨679, true, (95267/500000)⟩⟩, ⟨.polynomial 54, [20, 68, 99, 34, 52, 92, 78], ⟨178, true, (109587/500000)⟩⟩, ⟨.polynomial 55, [48, 23, 56, 29, 106, 13, 78], ⟨289, true, (332741/1000000)⟩⟩, ⟨.polynomial 56, [112, 31, 41], ⟨24, true, (427403/1000000)⟩⟩, ⟨.polynomial 132, [113, 109, 28], ⟨28, true, (312621/1000000)⟩⟩, ⟨.polynomial 58, [112, 33, 44], ⟨34, true, (484693/1000000)⟩⟩, ⟨.polynomial 133, [113, 46, 103], ⟨13, true, (72561/250000)⟩⟩]
def state27 : List Endpoint := [⟨13, true, (72561/250000)⟩, ⟨34, true, (484693/1000000)⟩, ⟨28, true, (312621/1000000)⟩, ⟨24, true, (427403/1000000)⟩, ⟨289, true, (332741/1000000)⟩, ⟨178, true, (109587/500000)⟩, ⟨679, true, (95267/500000)⟩, ⟨379, true, (26269/125000)⟩] ++ state26
theorem checked27 : replayWithCorners facts clauses state26 steps27 = some state27 := by
  decide +kernel

def steps28 : List Step := [⟨.polynomial 61, [113, 16, 103], ⟨45, true, (191003/500000)⟩⟩, ⟨.polynomial 134, [36, 77, 74], ⟨14, false, (315307/500000)⟩⟩, ⟨.polynomial 62, [115, 13, 103], ⟨14, true, (234457/500000)⟩⟩, ⟨.polynomial 63, [116, 13, 103], ⟨49, true, (422861/1000000)⟩⟩, ⟨.polynomial 135, [80, 24, 116], ⟨168, true, (122807/500000)⟩⟩, ⟨.polynomial 136, [50, 113, 83], ⟨124, true, (724583/1000000)⟩⟩, ⟨.polynomial 65, [58, 14, 106], ⟨249, true, (502987/1000000)⟩⟩, ⟨.polynomial 137, [37, 115, 55], ⟨125, true, (80357/200000)⟩⟩]
def state28 : List Endpoint := [⟨125, true, (80357/200000)⟩, ⟨249, true, (502987/1000000)⟩, ⟨124, true, (724583/1000000)⟩, ⟨168, true, (122807/500000)⟩, ⟨49, true, (422861/1000000)⟩, ⟨14, true, (234457/500000)⟩, ⟨14, false, (315307/500000)⟩, ⟨45, true, (191003/500000)⟩] ++ state27
theorem checked28 : replayWithCorners facts clauses state27 steps28 = some state28 := by
  decide +kernel

def kept29 : List Endpoint := [⟨125, true, (80357/200000)⟩, ⟨249, true, (502987/1000000)⟩, ⟨124, true, (724583/1000000)⟩, ⟨168, true, (122807/500000)⟩, ⟨49, true, (422861/1000000)⟩, ⟨14, true, (234457/500000)⟩, ⟨14, false, (315307/500000)⟩, ⟨45, true, (191003/500000)⟩, ⟨13, true, (72561/250000)⟩, ⟨34, true, (484693/1000000)⟩, ⟨28, true, (312621/1000000)⟩, ⟨24, true, (427403/1000000)⟩, ⟨289, true, (332741/1000000)⟩, ⟨178, true, (109587/500000)⟩, ⟨679, true, (95267/500000)⟩, ⟨379, true, (26269/125000)⟩, ⟨17, true, (141457/500000)⟩, ⟨357, true, (155263/1000000)⟩, ⟨157, true, (75189/500000)⟩, ⟨248, true, (156327/1000000)⟩, ⟨48, true, (358979/1000000)⟩, ⟨89, true, (183627/500000)⟩, ⟨18, true, (359311/1000000)⟩, ⟨58, true, (2097/5000)⟩, ⟨137, true, (343717/1000000)⟩, ⟨145, true, (161861/1000000)⟩, ⟨189, true, (116901/500000)⟩, ⟨149, true, (146677/1000000)⟩, ⟨256, true, (93363/1000000)⟩, ⟨268, true, (126621/1000000)⟩, ⟨69, true, (68723/500000)⟩, ⟨389, true, (249463/1000000)⟩, ⟨46, true, (139303/1000000)⟩, ⟨138, true, (311519/1000000)⟩, ⟨358, true, (29029/125000)⟩, ⟨259, true, (2321/15625)⟩, ⟨789, true, (123233/1000000)⟩, ⟨478, true, (101553/1000000)⟩, ⟨347, true, (68681/500000)⟩, ⟨169, true, (221109/1000000)⟩, ⟨246, true, (1951/10000)⟩, ⟨346, true, (25239/100000)⟩, ⟨589, true, (133709/1000000)⟩, ⟨359, true, (71829/500000)⟩, ⟨247, true, (155283/1000000)⟩, ⟨234, true, (11927/100000)⟩, ⟨235, true, (185121/1000000)⟩, ⟨38, true, (5111/15625)⟩, ⟨127, false, (617843/1000000)⟩, ⟨347, false, (122173/500000)⟩, ⟨469, false, (672327/1000000)⟩, ⟨346, false, (250221/500000)⟩, ⟨16, false, (206697/1000000)⟩, ⟨467, true, (98391/1000000)⟩, ⟨478, false, (18193/100000)⟩, ⟨169, false, (1198/3125)⟩, ⟨148, false, (303150748583/500000000000)⟩, ⟨458, false, (18396491903/50000000000)⟩, ⟨345, false, (5416969859/10000000000)⟩, ⟨129, false, (97858604699/171875000000)⟩, ⟨128, false, (573297750043/687500000000)⟩, ⟨249, false, (437317/500000)⟩, ⟨124, false, (433874069129/500000000000)⟩, ⟨245, false, (69/100)⟩, ⟨89, false, (428192231277/500000000000)⟩, ⟨45, false, (69/100)⟩, ⟨38, false, (242376661589/440000000000)⟩, ⟨13, false, (392088757/625000000)⟩, ⟨34, false, (3896335503/5000000000)⟩, ⟨29, false, (6021394476839/11000000000000)⟩, ⟨28, false, (5498445916439/11000000000000)⟩, ⟨24, false, (80287456453/125000000000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (7125625981/15625000000)⟩, ⟨348, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (124222057629/250000000000)⟩, ⟨26, true, (93/1000)⟩]
theorem retainChecked29 : references state28 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 19, 20, 21, 23, 25, 27, 28, 29, 31, 34, 36, 37, 38, 39, 40, 42, 43, 44, 45, 46, 47, 48, 50, 52, 53, 54, 57, 58, 60, 61, 62, 73, 77, 78, 80, 83, 84, 85, 87, 88, 89, 90, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124] = some kept29 := by decide +kernel

def steps29 : List Step := [⟨.polynomial 66, [82, 29, 3], ⟨128, true, (93047/200000)⟩⟩, ⟨.polynomial 67, [83, 82, 40], ⟨129, true, (407109/1000000)⟩⟩, ⟨.polynomial 68, [40, 19, 79], ⟨345, true, (617/1600)⟩⟩, ⟨.polynomial 69, [41, 27, 78], ⟨134, true, (574079/1000000)⟩⟩, ⟨.polynomial 70, [42, 19, 78], ⟨349, true, (220257/500000)⟩⟩, ⟨.polynomial 71, [80, 42, 18], ⟨148, true, (413727/1000000)⟩⟩, ⟨.polynomial 72, [59, 80, 20], ⟨469, true, (15277/40000)⟩⟩, ⟨.polynomial 73, [44, 81, 43], ⟨489, true, (158893/500000)⟩⟩]
def state29 : List Endpoint := [⟨489, true, (158893/500000)⟩, ⟨469, true, (15277/40000)⟩, ⟨148, true, (413727/1000000)⟩, ⟨349, true, (220257/500000)⟩, ⟨134, true, (574079/1000000)⟩, ⟨345, true, (617/1600)⟩, ⟨129, true, (407109/1000000)⟩, ⟨128, true, (93047/200000)⟩] ++ kept29
theorem checked29 : replayWithCorners facts clauses kept29 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.polynomial 74, [13, 73], ⟨15, true, (152637/1000000)⟩⟩, ⟨.polynomial 138, [7, 57], ⟨179, true, (80617/500000)⟩⟩, ⟨.polynomial 75, [35], ⟨134, false, (838139/1000000)⟩⟩, ⟨.polynomial 75, [7], ⟨145, false, (425921/1000000)⟩⟩, ⟨.polynomial 139, [9], ⟨135, false, (983/1600)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 3,8, false⟩, [84, 53, 45, 103, 60, 96, 93], ⟨368, true, (164109/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 0,4, true⟩, [84, 43, 100, 104, 25, 34], ⟨46, true, (36577/250000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,1, false⟩, [85, 44, 101, 105, 20, 17, 9], ⟨146, true, (242771/500000)⟩⟩]
def state30 : List Endpoint := [⟨146, true, (242771/500000)⟩, ⟨46, true, (36577/250000)⟩, ⟨368, true, (164109/1000000)⟩, ⟨135, false, (983/1600)⟩, ⟨145, false, (425921/1000000)⟩, ⟨134, false, (838139/1000000)⟩, ⟨179, true, (80617/500000)⟩, ⟨15, true, (152637/1000000)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

def steps31 : List Step := [⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [86, 45, 102, 106, 103, 60, 53], ⟨467, true, (106179/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,5, false⟩, [86, 98, 47, 107, 106, 63, 60], ⟨356, true, (669/3125)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 0,1, true⟩, [86, 59, 3, 106, 26, 23], ⟨16, true, (22091/200000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 8,9, false⟩, [86, 97, 0, 107, 40, 50, 45], ⟨689, true, (128171/500000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 0,5, true⟩, [86, 6, 106, 108, 109, 43], ⟨56, true, (30939/200000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 2,8, false⟩, [27, 96, 37, 108, 31, 40, 20], ⟨278, true, (56233/250000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 3,4, false⟩, [28, 97, 38, 109, 31, 18], ⟨347, true, (78071/500000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 3,8, false⟩, [29, 98, 39, 110, 70, 103, 56], ⟨378, true, (639/4000)⟩⟩]
def state31 : List Endpoint := [⟨378, true, (639/4000)⟩, ⟨347, true, (78071/500000)⟩, ⟨278, true, (56233/250000)⟩, ⟨56, true, (30939/200000)⟩, ⟨689, true, (128171/500000)⟩, ⟨16, true, (22091/200000)⟩, ⟨356, true, (669/3125)⟩, ⟨467, true, (106179/1000000)⟩] ++ state30
theorem checked31 : replayWithCorners facts clauses state30 steps31 = some state31 := by
  decide +kernel

def steps32 : List Step := [⟨.barycentric ⟨(0,4,1), 7, 4,8, true⟩, [30, 99, 40, 111, 44, 18], ⟨478, true, (22791/200000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 2,4, true⟩, [87, 9, 107, 65, 87], ⟨246, false, (289207/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 2,1, false⟩, [88, 10, 108, 66, 88], ⟨126, false, (187107/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 5,1, false⟩, [89, 11, 109, 67, 27, 52], ⟨156, true, (242163/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 5,9, false⟩, [90, 12, 110, 68, 63, 104, 101], ⟨569, true, (124079/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 1,9, true⟩, [91, 13, 111, 69, 27, 56], ⟨169, true, (121757/500000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 0,4, false⟩, [89, 0, 111, 112, 101, 35, 34], ⟨46, false, (35851/125000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 2,4, false⟩, [90, 1, 112, 113, 33, 32], ⟨246, true, (200513/1000000)⟩⟩]
def state32 : List Endpoint := [⟨246, true, (200513/1000000)⟩, ⟨46, false, (35851/125000)⟩, ⟨169, true, (121757/500000)⟩, ⟨569, true, (124079/1000000)⟩, ⟨156, true, (242163/1000000)⟩, ⟨126, false, (187107/1000000)⟩, ⟨246, false, (289207/1000000)⟩, ⟨478, true, (22791/200000)⟩] ++ state31
theorem checked32 : replayWithCorners facts clauses state31 steps32 = some state32 := by
  decide +kernel

def kept33 : List Endpoint := [⟨246, true, (200513/1000000)⟩, ⟨46, false, (35851/125000)⟩, ⟨169, true, (121757/500000)⟩, ⟨569, true, (124079/1000000)⟩, ⟨156, true, (242163/1000000)⟩, ⟨126, false, (187107/1000000)⟩, ⟨246, false, (289207/1000000)⟩, ⟨478, true, (22791/200000)⟩, ⟨378, true, (639/4000)⟩, ⟨347, true, (78071/500000)⟩, ⟨278, true, (56233/250000)⟩, ⟨56, true, (30939/200000)⟩, ⟨689, true, (128171/500000)⟩, ⟨356, true, (669/3125)⟩, ⟨467, true, (106179/1000000)⟩, ⟨146, true, (242771/500000)⟩, ⟨46, true, (36577/250000)⟩, ⟨368, true, (164109/1000000)⟩, ⟨135, false, (983/1600)⟩, ⟨145, false, (425921/1000000)⟩, ⟨134, false, (838139/1000000)⟩, ⟨179, true, (80617/500000)⟩, ⟨15, true, (152637/1000000)⟩, ⟨489, true, (158893/500000)⟩, ⟨469, true, (15277/40000)⟩, ⟨148, true, (413727/1000000)⟩, ⟨349, true, (220257/500000)⟩, ⟨134, true, (574079/1000000)⟩, ⟨345, true, (617/1600)⟩, ⟨129, true, (407109/1000000)⟩, ⟨128, true, (93047/200000)⟩, ⟨125, true, (80357/200000)⟩, ⟨249, true, (502987/1000000)⟩, ⟨124, true, (724583/1000000)⟩, ⟨168, true, (122807/500000)⟩, ⟨14, false, (315307/500000)⟩, ⟨45, true, (191003/500000)⟩, ⟨289, true, (332741/1000000)⟩, ⟨178, true, (109587/500000)⟩, ⟨157, true, (75189/500000)⟩, ⟨248, true, (156327/1000000)⟩, ⟨48, true, (358979/1000000)⟩, ⟨18, true, (359311/1000000)⟩, ⟨58, true, (2097/5000)⟩, ⟨145, true, (161861/1000000)⟩, ⟨149, true, (146677/1000000)⟩, ⟨256, true, (93363/1000000)⟩, ⟨389, true, (249463/1000000)⟩, ⟨138, true, (311519/1000000)⟩, ⟨358, true, (29029/125000)⟩, ⟨259, true, (2321/15625)⟩, ⟨346, true, (25239/100000)⟩, ⟨589, true, (133709/1000000)⟩, ⟨359, true, (71829/500000)⟩, ⟨234, true, (11927/100000)⟩, ⟨347, false, (122173/500000)⟩, ⟨469, false, (672327/1000000)⟩, ⟨346, false, (250221/500000)⟩, ⟨16, false, (206697/1000000)⟩, ⟨478, false, (18193/100000)⟩, ⟨169, false, (1198/3125)⟩, ⟨148, false, (303150748583/500000000000)⟩, ⟨458, false, (18396491903/50000000000)⟩, ⟨345, false, (5416969859/10000000000)⟩, ⟨129, false, (97858604699/171875000000)⟩, ⟨128, false, (573297750043/687500000000)⟩, ⟨249, false, (437317/500000)⟩, ⟨124, false, (433874069129/500000000000)⟩, ⟨245, false, (69/100)⟩, ⟨89, false, (428192231277/500000000000)⟩, ⟨34, false, (3896335503/5000000000)⟩, ⟨28, false, (5498445916439/11000000000000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (7125625981/15625000000)⟩, ⟨348, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (124222057629/250000000000)⟩, ⟨26, true, (93/1000)⟩]
theorem retainChecked33 : references state32 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 38, 39, 44, 45, 50, 51, 52, 54, 55, 57, 59, 60, 63, 65, 66, 67, 73, 74, 75, 77, 81, 82, 83, 84, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 100, 102, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122] = some kept33 := by decide +kernel

def steps33 : List Step := [⟨.barycentric ⟨(2,9,1), 6, 2,8, false⟩, [64, 2, 81, 82, 30, 37], ⟨268, true, (65171/500000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 4,1, true⟩, [65, 3, 82, 83, 68, 46], ⟨146, false, (70039/125000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 4,8, true⟩, [66, 4, 83, 84, 42, 27, 25], ⟨468, true, (28093/125000)⟩⟩, ⟨.barycentric ⟨(4,5,8), 7, 0,5, true⟩, [65, 75, 10, 80, 39, 46], ⟨57, true, (202567/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,8), 7, 0,6, false⟩, [66, 76, 11, 81, 20, 15, 90], ⟨67, true, (62791/500000)⟩⟩, ⟨.barycentric ⟨(4,5,8), 7, 2,6, true⟩, [67, 77, 12, 82, 5, 51, 4], ⟨267, true, (129793/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,8), 7, 2,9, true⟩, [68, 78, 13, 83, 38, 56, 43], ⟨279, true, (284693/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,8), 7, 3,5, true⟩, [69, 79, 14, 84, 35, 56], ⟨357, true, (39043/250000)⟩⟩]
def state33 : List Endpoint := [⟨357, true, (39043/250000)⟩, ⟨279, true, (284693/1000000)⟩, ⟨267, true, (129793/1000000)⟩, ⟨67, true, (62791/500000)⟩, ⟨57, true, (202567/1000000)⟩, ⟨468, true, (28093/125000)⟩, ⟨146, false, (70039/125000)⟩, ⟨268, true, (65171/500000)⟩] ++ kept33
theorem checked33 : replayWithCorners facts clauses kept33 steps33 = some state33 := by
  decide +kernel

def steps34 : List Step := [⟨.barycentric ⟨(4,5,8), 7, 3,1, true⟩, [70, 80, 15, 85, 35, 87, 56], ⟨137, true, (211323/500000)⟩⟩, ⟨.barycentric ⟨(4,5,8), 7, 3,6, true⟩, [71, 81, 16, 86, 60, 22, 26], ⟨367, true, (2019/10000)⟩⟩, ⟨.barycentric ⟨(4,5,8), 7, 3,9, true⟩, [72, 82, 17, 87, 36, 63, 57], ⟨379, true, (61359/250000)⟩⟩, ⟨.barycentric ⟨(4,5,8), 7, 1,6, false⟩, [73, 83, 18, 88, 26, 15, 45], ⟨167, true, (304553/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,8), 7, 6,9, true⟩, [74, 84, 19, 89, 36, 15, 24], ⟨679, true, (44537/200000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 0,1, false⟩, [11, 1, 27, 88, 48, 71], ⟨17, false, (27547/62500)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 2,3, false⟩, [12, 2, 28, 89, 68, 99, 98], ⟨237, true, (5701/40000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 2,4, false⟩, [13, 3, 29, 90, 48, 15], ⟨247, true, (170589/1000000)⟩⟩]
def state34 : List Endpoint := [⟨247, true, (170589/1000000)⟩, ⟨237, true, (5701/40000)⟩, ⟨17, false, (27547/62500)⟩, ⟨679, true, (44537/200000)⟩, ⟨167, true, (304553/1000000)⟩, ⟨379, true, (61359/250000)⟩, ⟨367, true, (2019/10000)⟩, ⟨137, true, (211323/500000)⟩] ++ state33
theorem checked34 : replayWithCorners facts clauses state33 steps34 = some state34 := by
  decide +kernel

def steps35 : List Step := [⟨.barycentric ⟨(4,1,6), 7, 2,5, false⟩, [14, 4, 30, 91, 84, 47, 62], ⟨257, false, (176543/500000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 2,1, false⟩, [15, 5, 31, 92, 84, 22], ⟨127, false, (295169/500000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 2,6, false⟩, [16, 6, 32, 93, 24, 100], ⟨267, false, (168777/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 2,9, false⟩, [17, 7, 33, 94, 85, 48, 100], ⟨279, false, (235569/500000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 3,5, false⟩, [18, 8, 34, 95, 83, 99, 33], ⟨357, false, (227183/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 3,1, false⟩, [19, 9, 35, 96, 41, 99], ⟨137, false, (524763/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 4,8, true⟩, [20, 10, 36, 97, 47, 19], ⟨478, true, (115703/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 1,6, true⟩, [21, 11, 37, 98, 21], ⟨167, false, (361133/1000000)⟩⟩]
def state35 : List Endpoint := [⟨167, false, (361133/1000000)⟩, ⟨478, true, (115703/1000000)⟩, ⟨137, false, (524763/1000000)⟩, ⟨357, false, (227183/1000000)⟩, ⟨279, false, (235569/500000)⟩, ⟨267, false, (168777/1000000)⟩, ⟨127, false, (295169/500000)⟩, ⟨257, false, (176543/500000)⟩] ++ state34
theorem checked35 : replayWithCorners facts clauses state34 steps35 = some state35 := by
  decide +kernel

def kept36 : List Endpoint := [⟨167, false, (361133/1000000)⟩, ⟨478, true, (115703/1000000)⟩, ⟨137, false, (524763/1000000)⟩, ⟨357, false, (227183/1000000)⟩, ⟨279, false, (235569/500000)⟩, ⟨267, false, (168777/1000000)⟩, ⟨127, false, (295169/500000)⟩, ⟨257, false, (176543/500000)⟩, ⟨247, true, (170589/1000000)⟩, ⟨237, true, (5701/40000)⟩, ⟨17, false, (27547/62500)⟩, ⟨679, true, (44537/200000)⟩, ⟨167, true, (304553/1000000)⟩, ⟨379, true, (61359/250000)⟩, ⟨367, true, (2019/10000)⟩, ⟨137, true, (211323/500000)⟩, ⟨357, true, (39043/250000)⟩, ⟨279, true, (284693/1000000)⟩, ⟨267, true, (129793/1000000)⟩, ⟨67, true, (62791/500000)⟩, ⟨57, true, (202567/1000000)⟩, ⟨146, false, (70039/125000)⟩, ⟨268, true, (65171/500000)⟩, ⟨246, true, (200513/1000000)⟩, ⟨46, false, (35851/125000)⟩, ⟨169, true, (121757/500000)⟩, ⟨246, false, (289207/1000000)⟩, ⟨378, true, (639/4000)⟩, ⟨347, true, (78071/500000)⟩, ⟨278, true, (56233/250000)⟩, ⟨467, true, (106179/1000000)⟩, ⟨146, true, (242771/500000)⟩, ⟨46, true, (36577/250000)⟩, ⟨368, true, (164109/1000000)⟩, ⟨135, false, (983/1600)⟩, ⟨145, false, (425921/1000000)⟩, ⟨179, true, (80617/500000)⟩, ⟨15, true, (152637/1000000)⟩, ⟨168, true, (122807/500000)⟩, ⟨178, true, (109587/500000)⟩, ⟨157, true, (75189/500000)⟩, ⟨248, true, (156327/1000000)⟩, ⟨48, true, (358979/1000000)⟩, ⟨18, true, (359311/1000000)⟩, ⟨145, true, (161861/1000000)⟩, ⟨589, true, (133709/1000000)⟩, ⟨347, false, (122173/500000)⟩, ⟨469, false, (672327/1000000)⟩, ⟨346, false, (250221/500000)⟩, ⟨478, false, (18193/100000)⟩, ⟨169, false, (1198/3125)⟩, ⟨148, false, (303150748583/500000000000)⟩, ⟨458, false, (18396491903/50000000000)⟩, ⟨345, false, (5416969859/10000000000)⟩, ⟨129, false, (97858604699/171875000000)⟩, ⟨128, false, (573297750043/687500000000)⟩, ⟨249, false, (437317/500000)⟩, ⟨124, false, (433874069129/500000000000)⟩, ⟨89, false, (428192231277/500000000000)⟩, ⟨34, false, (3896335503/5000000000)⟩, ⟨28, false, (5498445916439/11000000000000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (7125625981/15625000000)⟩, ⟨348, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (124222057629/250000000000)⟩, ⟨26, true, (93/1000)⟩]
theorem retainChecked36 : references state35 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 22, 23, 24, 25, 26, 30, 32, 33, 34, 38, 39, 40, 41, 42, 43, 45, 46, 58, 62, 63, 64, 65, 66, 68, 76, 79, 80, 81, 83, 84, 85, 86, 87, 88, 89, 90, 91, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114] = some kept36 := by decide +kernel

def steps36 : List Step := [⟨.barycentric ⟨(4,1,6), 7, 1,8, true⟩, [21, 12, 30, 64, 51, 38], ⟨178, false, (43751/125000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 6,9, false⟩, [22, 13, 31, 65, 48, 26], ⟨679, false, (24199/62500)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 5,9, false⟩, [53, 41, 3, 66, 67, 64, 47], ⟨579, true, (24811/250000)⟩⟩, ⟨.polynomial 0, [82, 35, 26], ⟨24, true, (439821/1000000)⟩⟩, ⟨.polynomial 85, [81, 23, 18], ⟨37, true, (210241/500000)⟩⟩, ⟨.polynomial 86, [82, 80, 38], ⟨38, true, (350109/1000000)⟩⟩, ⟨.polynomial 88, [82, 26, 72], ⟨45, true, (388567/1000000)⟩⟩, ⟨.polynomial 92, [30, 78, 38], ⟨124, true, (155811/200000)⟩⟩]
def state36 : List Endpoint := [⟨124, true, (155811/200000)⟩, ⟨45, true, (388567/1000000)⟩, ⟨38, true, (350109/1000000)⟩, ⟨37, true, (210241/500000)⟩, ⟨24, true, (439821/1000000)⟩, ⟨579, true, (24811/250000)⟩, ⟨679, false, (24199/62500)⟩, ⟨178, false, (43751/125000)⟩] ++ kept36
theorem checked36 : replayWithCorners facts clauses kept36 steps36 = some state36 := by
  decide +kernel

def steps37 : List Step := [⟨.polynomial 93, [16, 25, 71], ⟨249, true, (274141/500000)⟩⟩, ⟨.polynomial 94, [80, 27, 21], ⟨127, true, (263673/500000)⟩⟩, ⟨.polynomial 140, [81, 32, 48], ⟨128, true, (117239/250000)⟩⟩, ⟨.polynomial 2, [82, 81, 36], ⟨129, true, (214757/500000)⟩⟩, ⟨.polynomial 95, [40, 28, 78], ⟨345, true, (202657/500000)⟩⟩, ⟨.polynomial 96, [41, 28, 77], ⟨134, true, (167947/250000)⟩⟩, ⟨.polynomial 3, [80, 15, 75], ⟨458, true, (301703/1000000)⟩⟩, ⟨.polynomial 141, [79, 45, 27], ⟨146, true, (125933/250000)⟩⟩]
def state37 : List Endpoint := [⟨146, true, (125933/250000)⟩, ⟨458, true, (301703/1000000)⟩, ⟨134, true, (167947/250000)⟩, ⟨345, true, (202657/500000)⟩, ⟨129, true, (214757/500000)⟩, ⟨128, true, (117239/250000)⟩, ⟨127, true, (263673/500000)⟩, ⟨249, true, (274141/500000)⟩] ++ state36
theorem checked37 : replayWithCorners facts clauses state36 steps37 = some state37 := by
  decide +kernel

def steps38 : List Step := [⟨.polynomial 99, [80, 17, 55], ⟨148, true, (427877/1000000)⟩⟩, ⟨.polynomial 100, [47, 80, 28], ⟨469, true, (52733/125000)⟩⟩, ⟨.polynomial 142, [14, 93, 97, 60, 78], ⟨46, true, (74309/500000)⟩⟩, ⟨.polynomial 6, [93, 60, 91, 11, 74], ⟨234, true, (34797/250000)⟩⟩, ⟨.polynomial 7, [0, 8, 94, 11, 77], ⟨239, true, (245179/1000000)⟩⟩, ⟨.polynomial 143, [92, 38, 11, 91, 26], ⟨129, true, (111863/250000)⟩⟩, ⟨.polynomial 143, [93, 39, 12, 92, 76], ⟨267, true, (132639/1000000)⟩⟩, ⟨.polynomial 9, [101, 92, 17, 10, 82], ⟨358, true, (241399/1000000)⟩⟩]
def state38 : List Endpoint := [⟨358, true, (241399/1000000)⟩, ⟨267, true, (132639/1000000)⟩, ⟨129, true, (111863/250000)⟩, ⟨239, true, (245179/1000000)⟩, ⟨234, true, (34797/250000)⟩, ⟨46, true, (74309/500000)⟩, ⟨469, true, (52733/125000)⟩, ⟨148, true, (427877/1000000)⟩] ++ state37
theorem checked38 : replayWithCorners facts clauses state37 steps38 = some state38 := by
  decide +kernel

def steps39 : List Step := [⟨.polynomial 144, [17, 86, 61, 89, 59], ⟨59, true, (29543/250000)⟩⟩, ⟨.polynomial 106, [12, 86, 1, 91, 77], ⟨357, true, (81733/500000)⟩⟩, ⟨.polynomial 145, [83, 60, 100, 70, 12], ⟨125, false, (363183/500000)⟩⟩, ⟨.polynomial 146, [101, 63, 5, 42, 33], ⟨139, true, (396549/1000000)⟩⟩, ⟨.polynomial 24, [20, 90, 6, 72, 1], ⟨149, true, (99727/500000)⟩⟩, ⟨.polynomial 147, [19, 0, 7, 93, 86], ⟨179, true, (84583/500000)⟩⟩, ⟨.polynomial 148, [19, 1, 8, 13, 87], ⟨189, true, (41053/125000)⟩⟩, ⟨.polynomial 149, [110, 42, 50, 101, 36], ⟨69, true, (191903/1000000)⟩⟩]
def state39 : List Endpoint := [⟨69, true, (191903/1000000)⟩, ⟨189, true, (41053/125000)⟩, ⟨179, true, (84583/500000)⟩, ⟨149, true, (99727/500000)⟩, ⟨139, true, (396549/1000000)⟩, ⟨125, false, (363183/500000)⟩, ⟨357, true, (81733/500000)⟩, ⟨59, true, (29543/250000)⟩] ++ state38
theorem checked39 : replayWithCorners facts clauses state38 steps39 = some state39 := by
  decide +kernel

def kept40 : List Endpoint := [⟨69, true, (191903/1000000)⟩, ⟨189, true, (41053/125000)⟩, ⟨179, true, (84583/500000)⟩, ⟨139, true, (396549/1000000)⟩, ⟨357, true, (81733/500000)⟩, ⟨59, true, (29543/250000)⟩, ⟨267, true, (132639/1000000)⟩, ⟨129, true, (111863/250000)⟩, ⟨239, true, (245179/1000000)⟩, ⟨234, true, (34797/250000)⟩, ⟨46, true, (74309/500000)⟩, ⟨469, true, (52733/125000)⟩, ⟨148, true, (427877/1000000)⟩, ⟨146, true, (125933/250000)⟩, ⟨458, true, (301703/1000000)⟩, ⟨134, true, (167947/250000)⟩, ⟨345, true, (202657/500000)⟩, ⟨128, true, (117239/250000)⟩, ⟨127, true, (263673/500000)⟩, ⟨124, true, (155811/200000)⟩, ⟨38, true, (350109/1000000)⟩, ⟨37, true, (210241/500000)⟩, ⟨579, true, (24811/250000)⟩, ⟨679, false, (24199/62500)⟩, ⟨178, false, (43751/125000)⟩, ⟨167, false, (361133/1000000)⟩, ⟨137, false, (524763/1000000)⟩, ⟨357, false, (227183/1000000)⟩, ⟨279, false, (235569/500000)⟩, ⟨267, false, (168777/1000000)⟩, ⟨127, false, (295169/500000)⟩, ⟨257, false, (176543/500000)⟩, ⟨237, true, (5701/40000)⟩, ⟨17, false, (27547/62500)⟩, ⟨167, true, (304553/1000000)⟩, ⟨379, true, (61359/250000)⟩, ⟨367, true, (2019/10000)⟩, ⟨137, true, (211323/500000)⟩, ⟨67, true, (62791/500000)⟩, ⟨46, false, (35851/125000)⟩, ⟨246, false, (289207/1000000)⟩, ⟨378, true, (639/4000)⟩, ⟨278, true, (56233/250000)⟩, ⟨467, true, (106179/1000000)⟩, ⟨135, false, (983/1600)⟩, ⟨157, true, (75189/500000)⟩, ⟨18, true, (359311/1000000)⟩, ⟨145, true, (161861/1000000)⟩, ⟨347, false, (122173/500000)⟩, ⟨346, false, (250221/500000)⟩, ⟨478, false, (18193/100000)⟩, ⟨169, false, (1198/3125)⟩, ⟨148, false, (303150748583/500000000000)⟩, ⟨458, false, (18396491903/50000000000)⟩, ⟨345, false, (5416969859/10000000000)⟩, ⟨249, false, (437317/500000)⟩, ⟨89, false, (428192231277/500000000000)⟩, ⟨34, false, (3896335503/5000000000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (7125625981/15625000000)⟩, ⟨348, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩]
theorem retainChecked40 : references state39 [0, 1, 2, 4, 6, 7, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 21, 22, 24, 26, 27, 29, 30, 31, 32, 34, 35, 36, 37, 38, 39, 41, 42, 44, 45, 46, 47, 51, 56, 58, 59, 61, 62, 66, 72, 75, 76, 78, 80, 81, 82, 83, 84, 85, 88, 90, 91, 93, 94, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 111] = some kept40 := by decide +kernel

def steps40 : List Step := [⟨.polynomial 110, [73, 13, 10, 63, 49], ⟨16, true, (121229/1000000)⟩⟩, ⟨.polynomial 111, [68, 12, 67, 14, 52], ⟨246, true, (112271/500000)⟩⟩, ⟨.polynomial 111, [69, 13, 68, 15, 42], ⟨169, true, (148821/500000)⟩⟩, ⟨.polynomial 112, [24, 65, 75, 7, 51], ⟨57, true, (44451/200000)⟩⟩, ⟨.polynomial 113, [25, 64, 76, 41, 37], ⟨347, true, (88951/500000)⟩⟩, ⟨.polynomial 150, [26, 63, 1, 46, 32], ⟨78, true, (328413/1000000)⟩⟩, ⟨.polynomial 151, [38, 8, 24, 41, 32], ⟨279, true, (292589/1000000)⟩⟩, ⟨.polynomial 152, [25, 50, 13, 67, 32], ⟨247, true, (37841/200000)⟩⟩]
def state40 : List Endpoint := [⟨247, true, (37841/200000)⟩, ⟨279, true, (292589/1000000)⟩, ⟨78, true, (328413/1000000)⟩, ⟨347, true, (88951/500000)⟩, ⟨57, true, (44451/200000)⟩, ⟨169, true, (148821/500000)⟩, ⟨246, true, (112271/500000)⟩, ⟨16, true, (121229/1000000)⟩] ++ kept40
theorem checked40 : replayWithCorners facts clauses kept40 steps40 = some state40 := by
  decide +kernel

def steps41 : List Step := [⟨.polynomial 153, [26, 66, 50, 53, 32], ⟨257, true, (5919/25000)⟩⟩, ⟨.polynomial 114, [0, 11, 27, 31, 37], ⟨157, true, (98047/500000)⟩⟩, ⟨.polynomial 154, [52, 32, 3, 68, 41], ⟨789, true, (2192/15625)⟩⟩, ⟨.polynomial 155, [29, 0, 53, 13, 35], ⟨279, true, (320081/1000000)⟩⟩, ⟨.polynomial 155, [40, 36, 54, 14, 30], ⟨789, false, (240547/1000000)⟩⟩, ⟨.polynomial 156, [8, 3, 17, 73, 39], ⟨457, true, (11931/125000)⟩⟩, ⟨.polynomial 115, [9, 72, 55, 0, 64], ⟨357, true, (5461/31250)⟩⟩, ⟨.polynomial 157, [0, 49, 51, 5, 41], ⟨567, true, (35373/200000)⟩⟩]
def state41 : List Endpoint := [⟨567, true, (35373/200000)⟩, ⟨357, true, (5461/31250)⟩, ⟨457, true, (11931/125000)⟩, ⟨789, false, (240547/1000000)⟩, ⟨279, true, (320081/1000000)⟩, ⟨789, true, (2192/15625)⟩, ⟨157, true, (98047/500000)⟩, ⟨257, true, (5919/25000)⟩] ++ state40
theorem checked41 : replayWithCorners facts clauses state40 steps41 = some state41 := by
  decide +kernel

def steps42 : List Step := [⟨.polynomial 158, [53, 74, 57, 6, 40], ⟨357, true, (201801/1000000)⟩⟩, ⟨.polynomial 158, [54, 75, 58, 7, 44], ⟨178, true, (310903/1000000)⟩⟩, ⟨.polynomial 158, [45, 42, 59, 8, 76], ⟨137, false, (518171/1000000)⟩⟩, ⟨.polynomial 158, [46, 43, 56, 77, 9], ⟨378, false, (102527/500000)⟩⟩, ⟨.polynomial 158, [47, 44, 57, 78, 61], ⟨157, false, (50341/200000)⟩⟩, ⟨.polynomial 159, [4, 23, 58, 43, 0], ⟨379, true, (30227/100000)⟩⟩, ⟨.polynomial 116, [63, 44, 0, 80, 49], ⟨789, true, (193523/1000000)⟩⟩, ⟨.polynomial 160, [59, 5, 64, 57, 4], ⟨678, true, (26879/125000)⟩⟩]
def state42 : List Endpoint := [⟨678, true, (26879/125000)⟩, ⟨789, true, (193523/1000000)⟩, ⟨379, true, (30227/100000)⟩, ⟨157, false, (50341/200000)⟩, ⟨378, false, (102527/500000)⟩, ⟨137, false, (518171/1000000)⟩, ⟨178, true, (310903/1000000)⟩, ⟨357, true, (201801/1000000)⟩] ++ state41
theorem checked42 : replayWithCorners facts clauses state41 steps42 = some state42 := by
  decide +kernel

def steps43 : List Step := [⟨.polynomial 161, [61, 1, 65, 26, 48], ⟨379, true, (62179/200000)⟩⟩, ⟨.polynomial 162, [85, 9, 68, 15, 50], ⟨457, true, (103201/1000000)⟩⟩, ⟨.polynomial 163, [86, 2, 69, 8, 51], ⟨478, true, (73393/500000)⟩⟩, ⟨.polynomial 164, [87, 4, 0, 29, 51], ⟨479, true, (24473/200000)⟩⟩, ⟨.polynomial 165, [7, 15, 50, 10, 86], ⟨179, false, (63853/200000)⟩⟩, ⟨.polynomial 166, [49, 2, 23, 94, 9], ⟨48, true, (39957/100000)⟩⟩, ⟨.polynomial 167, [47, 7, 72, 31, 54], ⟨289, true, (470351/1000000)⟩⟩, ⟨.polynomial 168, [84, 55, 43, 89, 4], ⟨158, false, (606229/1000000)⟩⟩]
def state43 : List Endpoint := [⟨158, false, (606229/1000000)⟩, ⟨289, true, (470351/1000000)⟩, ⟨48, true, (39957/100000)⟩, ⟨179, false, (63853/200000)⟩, ⟨479, true, (24473/200000)⟩, ⟨478, true, (73393/500000)⟩, ⟨457, true, (103201/1000000)⟩, ⟨379, true, (62179/200000)⟩] ++ state42
theorem checked43 : replayWithCorners facts clauses state42 steps43 = some state43 := by
  decide +kernel

def kept44 : List Endpoint := [⟨158, false, (606229/1000000)⟩, ⟨289, true, (470351/1000000)⟩, ⟨48, true, (39957/100000)⟩, ⟨179, false, (63853/200000)⟩, ⟨479, true, (24473/200000)⟩, ⟨478, true, (73393/500000)⟩, ⟨457, true, (103201/1000000)⟩, ⟨379, true, (62179/200000)⟩, ⟨789, true, (193523/1000000)⟩, ⟨157, false, (50341/200000)⟩, ⟨137, false, (518171/1000000)⟩, ⟨178, true, (310903/1000000)⟩, ⟨357, true, (201801/1000000)⟩, ⟨279, true, (320081/1000000)⟩, ⟨157, true, (98047/500000)⟩, ⟨257, true, (5919/25000)⟩, ⟨247, true, (37841/200000)⟩, ⟨78, true, (328413/1000000)⟩, ⟨347, true, (88951/500000)⟩, ⟨169, true, (148821/500000)⟩, ⟨246, true, (112271/500000)⟩, ⟨16, true, (121229/1000000)⟩, ⟨69, true, (191903/1000000)⟩, ⟨139, true, (396549/1000000)⟩, ⟨59, true, (29543/250000)⟩, ⟨129, true, (111863/250000)⟩, ⟨239, true, (245179/1000000)⟩, ⟨234, true, (34797/250000)⟩, ⟨148, true, (427877/1000000)⟩, ⟨146, true, (125933/250000)⟩, ⟨458, true, (301703/1000000)⟩, ⟨134, true, (167947/250000)⟩, ⟨345, true, (202657/500000)⟩, ⟨127, true, (263673/500000)⟩, ⟨124, true, (155811/200000)⟩, ⟨38, true, (350109/1000000)⟩, ⟨579, true, (24811/250000)⟩, ⟨679, false, (24199/62500)⟩, ⟨178, false, (43751/125000)⟩, ⟨167, false, (361133/1000000)⟩, ⟨279, false, (235569/500000)⟩, ⟨267, false, (168777/1000000)⟩, ⟨127, false, (295169/500000)⟩, ⟨137, true, (211323/500000)⟩, ⟨67, true, (62791/500000)⟩, ⟨46, false, (35851/125000)⟩, ⟨378, true, (639/4000)⟩, ⟨467, true, (106179/1000000)⟩, ⟨135, false, (983/1600)⟩, ⟨18, true, (359311/1000000)⟩, ⟨145, true, (161861/1000000)⟩, ⟨169, false, (1198/3125)⟩, ⟨148, false, (303150748583/500000000000)⟩, ⟨458, false, (18396491903/50000000000)⟩, ⟨345, false, (5416969859/10000000000)⟩, ⟨249, false, (437317/500000)⟩, ⟨89, false, (428192231277/500000000000)⟩, ⟨34, false, (3896335503/5000000000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨135, true, (7125625981/15625000000)⟩, ⟨348, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩]
theorem retainChecked44 : references state43 [0, 1, 2, 3, 4, 5, 6, 7, 9, 11, 13, 14, 15, 20, 22, 23, 24, 26, 27, 29, 30, 31, 32, 35, 37, 39, 40, 41, 44, 45, 46, 47, 48, 50, 51, 52, 54, 55, 56, 57, 60, 61, 62, 69, 70, 71, 73, 75, 76, 78, 79, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 96, 97, 98, 99, 100, 101, 102, 103, 105, 106] = some kept44 := by decide +kernel

def steps44 : List Step := [⟨.polynomial 169, [25, 36, 13, 59, 3], ⟨259, true, (29041/125000)⟩⟩, ⟨.polynomial 170, [0, 9, 2, 37, 41], ⟨589, true, (48627/250000)⟩⟩, ⟨.polynomial 171, [25, 38, 9, 61, 5], ⟨359, true, (213829/1000000)⟩⟩, ⟨.polynomial 172, [18, 25, 39, 74, 2, 47, 43], ⟨56, true, (177953/1000000)⟩⟩, ⟨.polynomial 30, [36, 73, 34, 74, 67, 0, 49], ⟨358, true, (286959/1000000)⟩⟩, ⟨.polynomial 118, [36, 74, 33, 75, 68, 26, 50], ⟨138, true, (79177/200000)⟩⟩, ⟨.polynomial 173, [68, 23, 20, 41, 18, 55, 16], ⟨58, true, (561461/1000000)⟩⟩, ⟨.polynomial 174, [67, 73, 18, 34, 12, 75, 59], ⟨237, true, (4787/31250)⟩⟩]
def state44 : List Endpoint := [⟨237, true, (4787/31250)⟩, ⟨58, true, (561461/1000000)⟩, ⟨138, true, (79177/200000)⟩, ⟨358, true, (286959/1000000)⟩, ⟨56, true, (177953/1000000)⟩, ⟨359, true, (213829/1000000)⟩, ⟨589, true, (48627/250000)⟩, ⟨259, true, (29041/125000)⟩] ++ kept44
theorem checked44 : replayWithCorners facts clauses kept44 steps44 = some state44 := by
  decide +kernel

def steps45 : List Step := [⟨.polynomial 175, [70, 24, 22, 35, 20, 42, 18], ⟨245, true, (261297/500000)⟩⟩, ⟨.polynomial 176, [57, 64, 68, 36, 6, 43, 0], ⟨139, false, (171177/250000)⟩⟩, ⟨.polynomial 177, [28, 35, 14, 78, 17, 44, 52], ⟨349, true, (301477/500000)⟩⟩, ⟨.polynomial 34, [74, 82, 13, 78, 46, 31, 68], ⟨268, true, (79833/500000)⟩⟩, ⟨.polynomial 178, [5, 76, 10, 83, 36, 0, 68], ⟨256, true, (104127/1000000)⟩⟩, ⟨.polynomial 179, [19, 80, 25, 33, 31, 0, 67], ⟨267, true, (33891/250000)⟩⟩, ⟨.polynomial 180, [28, 81, 57, 1, 26, 79, 55], ⟨135, true, (12/25)⟩⟩, ⟨.polynomial 180, [63, 56, 29, 82, 27, 80, 58], ⟨256, false, (39447/250000)⟩⟩]
def state45 : List Endpoint := [⟨256, false, (39447/250000)⟩, ⟨135, true, (12/25)⟩, ⟨267, true, (33891/250000)⟩, ⟨256, true, (104127/1000000)⟩, ⟨268, true, (79833/500000)⟩, ⟨349, true, (301477/500000)⟩, ⟨139, false, (171177/250000)⟩, ⟨245, true, (261297/500000)⟩] ++ state44
theorem checked45 : replayWithCorners facts clauses state44 steps45 = some state45 := by
  decide +kernel

def kept46 : List Endpoint := [⟨256, false, (39447/250000)⟩, ⟨135, true, (12/25)⟩, ⟨267, true, (33891/250000)⟩, ⟨349, true, (301477/500000)⟩, ⟨139, false, (171177/250000)⟩, ⟨237, true, (4787/31250)⟩, ⟨138, true, (79177/200000)⟩, ⟨358, true, (286959/1000000)⟩, ⟨359, true, (213829/1000000)⟩, ⟨589, true, (48627/250000)⟩, ⟨259, true, (29041/125000)⟩, ⟨158, false, (606229/1000000)⟩, ⟨179, false, (63853/200000)⟩, ⟨478, true, (73393/500000)⟩, ⟨457, true, (103201/1000000)⟩, ⟨789, true, (193523/1000000)⟩, ⟨157, false, (50341/200000)⟩, ⟨137, false, (518171/1000000)⟩, ⟨178, true, (310903/1000000)⟩, ⟨157, true, (98047/500000)⟩, ⟨257, true, (5919/25000)⟩, ⟨247, true, (37841/200000)⟩, ⟨347, true, (88951/500000)⟩, ⟨169, true, (148821/500000)⟩, ⟨246, true, (112271/500000)⟩, ⟨129, true, (111863/250000)⟩, ⟨239, true, (245179/1000000)⟩, ⟨234, true, (34797/250000)⟩, ⟨146, true, (125933/250000)⟩, ⟨134, true, (167947/250000)⟩, ⟨127, true, (263673/500000)⟩, ⟨579, true, (24811/250000)⟩, ⟨679, false, (24199/62500)⟩, ⟨178, false, (43751/125000)⟩, ⟨167, false, (361133/1000000)⟩, ⟨279, false, (235569/500000)⟩, ⟨267, false, (168777/1000000)⟩, ⟨378, true, (639/4000)⟩, ⟨467, true, (106179/1000000)⟩, ⟨145, true, (161861/1000000)⟩, ⟨169, false, (1198/3125)⟩, ⟨458, false, (18396491903/50000000000)⟩, ⟨345, false, (5416969859/10000000000)⟩, ⟨249, false, (437317/500000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩]
theorem retainChecked46 : references state45 [0, 1, 2, 5, 6, 8, 10, 11, 13, 14, 15, 16, 19, 21, 22, 24, 25, 26, 27, 30, 31, 32, 34, 35, 36, 41, 42, 43, 45, 47, 49, 52, 53, 54, 55, 56, 57, 62, 63, 66, 67, 69, 70, 71, 74, 75, 76, 77, 79, 80, 81, 83] = some kept46 := by decide +kernel

def steps46 : List Step := [⟨.polynomial 120, [1, 49, 45, 51, 8, 50, 4], ⟨256, true, (10687/100000)⟩⟩, ⟨.polynomial 181, [19, 52, 38, 51, 7, 3, 18], ⟨268, true, (188043/1000000)⟩⟩, ⟨.polynomial 121, [41, 51, 47, 26, 49, 52, 2], ⟨149, true, (282559/1000000)⟩⟩, ⟨.polynomial 182, [44, 39, 17, 1, 47, 27, 16], ⟨256, false, (7429/50000)⟩⟩, ⟨.polynomial 182, [18, 2, 48, 28, 17, 3, 40], ⟨458, true, (165827/500000)⟩⟩, ⟨.polynomial 182, [19, 3, 49, 29, 18, 4, 46], ⟨267, true, (19017/125000)⟩⟩, ⟨.polynomial 183, [25, 55, 37, 56, 51, 0, 2], ⟨179, true, (56017/200000)⟩⟩, ⟨.polynomial 183, [19, 3, 26, 56, 38, 57, 1], ⟨159, false, (2051/15625)⟩⟩]
def state46 : List Endpoint := [⟨159, false, (2051/15625)⟩, ⟨179, true, (56017/200000)⟩, ⟨267, true, (19017/125000)⟩, ⟨458, true, (165827/500000)⟩, ⟨256, false, (7429/50000)⟩, ⟨149, true, (282559/1000000)⟩, ⟨268, true, (188043/1000000)⟩, ⟨256, true, (10687/100000)⟩] ++ kept46
theorem checked46 : replayWithCorners facts clauses kept46 steps46 = some state46 := by
  decide +kernel

def steps47 : List Step := [⟨.polynomial 184, [26, 57, 23, 58, 1, 6, 44], ⟨189, true, (590007/1000000)⟩⟩, ⟨.polynomial 122, [4, 14, 16, 30, 57, 29, 51], ⟨278, true, (29333/125000)⟩⟩, ⟨.polynomial 123, [55, 31, 7, 30, 57, 40, 45], ⟨145, true, (70859/250000)⟩⟩, ⟨.polynomial 185, [2, 31, 20, 41, 56, 1, 46], ⟨158, true, (560529/1000000)⟩⟩, ⟨.polynomial 185, [3, 32, 21, 42, 57, 2, 23], ⟨279, true, (217811/500000)⟩⟩, ⟨.polynomial 186, [31, 39, 50, 38, 19, 0, 30], ⟨289, true, (38617/62500)⟩⟩, ⟨.polynomial 187, [3, 1, 60, 24, 28, 39, 57], ⟨157, true, (54667/250000)⟩⟩, ⟨.polynomial 187, [4, 2, 61, 25, 29, 40, 31], ⟨249, true, (759837/1000000)⟩⟩]
def state47 : List Endpoint := [⟨249, true, (759837/1000000)⟩, ⟨157, true, (54667/250000)⟩, ⟨289, true, (38617/62500)⟩, ⟨279, true, (217811/500000)⟩, ⟨158, true, (560529/1000000)⟩, ⟨145, true, (70859/250000)⟩, ⟨278, true, (29333/125000)⟩, ⟨189, true, (590007/1000000)⟩] ++ state46
theorem checked47 : replayWithCorners facts clauses state46 steps47 = some state47 := by
  decide +kernel

def kept48 : List Endpoint := [⟨249, true, (759837/1000000)⟩, ⟨157, true, (54667/250000)⟩, ⟨289, true, (38617/62500)⟩, ⟨158, true, (560529/1000000)⟩, ⟨189, true, (590007/1000000)⟩, ⟨159, false, (2051/15625)⟩, ⟨179, true, (56017/200000)⟩, ⟨349, true, (301477/500000)⟩, ⟨589, true, (48627/250000)⟩, ⟨259, true, (29041/125000)⟩, ⟨478, true, (73393/500000)⟩, ⟨457, true, (103201/1000000)⟩, ⟨157, false, (50341/200000)⟩, ⟨347, true, (88951/500000)⟩, ⟨169, true, (148821/500000)⟩, ⟨129, true, (111863/250000)⟩, ⟨234, true, (34797/250000)⟩, ⟨146, true, (125933/250000)⟩, ⟨134, true, (167947/250000)⟩, ⟨579, true, (24811/250000)⟩, ⟨679, false, (24199/62500)⟩, ⟨178, false, (43751/125000)⟩, ⟨167, false, (361133/1000000)⟩, ⟨279, false, (235569/500000)⟩, ⟨467, true, (106179/1000000)⟩, ⟨169, false, (1198/3125)⟩, ⟨458, false, (18396491903/50000000000)⟩, ⟨345, false, (5416969859/10000000000)⟩, ⟨578, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩]
theorem retainChecked48 : references state47 [0, 1, 2, 4, 7, 8, 9, 19, 25, 26, 29, 30, 32, 38, 39, 41, 43, 44, 45, 47, 48, 49, 50, 51, 54, 56, 57, 58, 60, 62, 64, 65, 66] = some kept48 := by decide +kernel

def steps48 : List Step := [⟨.polynomial 188, [26, 23, 11, 2, 10, 9, 28], ⟨249, false, (405797/500000)⟩⟩, ⟨.polynomial 188, [12, 3, 29, 1, 11, 10, 27], ⟨279, true, (91611/200000)⟩⟩, ⟨.polynomial 189, [19, 0, 26, 17, 31, 33, 1], ⟨167, true, (44187/125000)⟩⟩, ⟨.polynomial 189, [25, 2, 20, 1, 32, 34, 27], ⟨129, false, (25291/50000)⟩⟩, ⟨.polynomial 190, [36, 11, 18, 20, 35, 22, 0], ⟨346, true, (79069/250000)⟩⟩, ⟨.polynomial 191, [6, 35, 33, 23, 8, 18, 26], ⟨345, true, (521507/1000000)⟩⟩, ⟨.polynomial 191, [27, 33, 7, 36, 9, 19, 34], ⟨134, false, (373887/500000)⟩⟩, ⟨.polynomial 191, [28, 34, 8, 37, 35, 25, 10], ⟨347, false, (19051/100000)⟩⟩]
def state48 : List Endpoint := [⟨347, false, (19051/100000)⟩, ⟨134, false, (373887/500000)⟩, ⟨345, true, (521507/1000000)⟩, ⟨346, true, (79069/250000)⟩, ⟨129, false, (25291/50000)⟩, ⟨167, true, (44187/125000)⟩, ⟨279, true, (91611/200000)⟩, ⟨249, false, (405797/500000)⟩] ++ kept48
theorem checked48 : replayWithCorners facts clauses kept48 steps48 = some state48 := by
  decide +kernel

def steps49 : List Step := [⟨.polynomial 192, [14, 2, 27, 26, 13, 0, 20], ⟨349, true, (745833/1000000)⟩⟩, ⟨.polynomial 193, [37, 0, 17, 22, 28, 39, 36], ⟨789, true, (52241/250000)⟩⟩, ⟨.polynomial 194, [30, 3, 35, 2, 16, 5, 7], ⟨349, false, (775047/1000000)⟩⟩, ⟨.polynomial 194, [8, 2, 17, 6, 36, 3, 31], ⟨134, true, (360551/500000)⟩⟩, ⟨.polynomial 195, [2, 0, 16, 25, 18, 42, 1], ⟨178, true, (5679/15625)⟩⟩]
def state49 : List Endpoint := [⟨178, true, (5679/15625)⟩, ⟨134, true, (360551/500000)⟩, ⟨349, false, (775047/1000000)⟩, ⟨789, true, (52241/250000)⟩, ⟨349, true, (745833/1000000)⟩] ++ state48
theorem checked49 : replayWithCorners facts clauses state48 steps49 = some state49 := by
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
    (hCFQ : OrientHolds false (Bracket.eval W (3,5,7)))
    (hFQR : OrientHolds false (Bracket.eval W (5,7,8))) : False := by
  have hs := signs_hold p hc hbox hEHQ hACP hAEP hAPR hBHP hBPS hCFQ hFQR
  have hx := p.domain.area_vars
  have hr := clauses_hold p hbox hs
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
  have hstate20 := replayWithCorners_sound hs hx hr hstate19 checked20
  have hkept21 := retain_endpoints hstate20 retainChecked21
  have hstate21 := replayWithCorners_sound hs hx hr hkept21 checked21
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
  have hkept44 := retain_endpoints hstate43 retainChecked44
  have hstate44 := replayWithCorners_sound hs hx hr hkept44 checked44
  have hstate45 := replayWithCorners_sound hs hx hr hstate44 checked45
  have hkept46 := retain_endpoints hstate45 retainChecked46
  have hstate46 := replayWithCorners_sound hs hx hr hkept46 checked46
  have hstate47 := replayWithCorners_sound hs hx hr hstate46 checked47
  have hkept48 := retain_endpoints hstate47 retainChecked48
  have hstate48 := replayWithCorners_sound hs hx hr hkept48 checked48
  have hstate49 := replayWithCorners_sound hs hx hr hstate48 checked49
  exact false_of_endpoints (index := areaIndex (1,7,8))
    (l := 0) (u := 34) (low := (5679/15625)) (high := (43751/125000))
    hstate49 (by decide +kernel) (by decide +kernel) (by norm_num)


end Stage0

theorem excluded (p : MixedSigns.AB_EF.RegionalPlacement .good a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 0 4)
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAPR : OrientHolds true (Bracket.eval W (0,6,8)))
    (hBHP : OrientHolds false (Bracket.eval W (2,1,6)))
    (hBPS : OrientHolds false (Bracket.eval W (2,6,9)))
    (hCFQ : OrientHolds false (Bracket.eval W (3,5,7)))
    (hFQR : OrientHolds false (Bracket.eval W (5,7,8))) : False := by
  have hbox := BoundsRppmpm.bounds_hold p hc  hEHQ hACP hAEP hAPR hBHP
  exact Stage0.excluded p hc hbox hEHQ hACP hAEP hAPR hBHP hBPS hCFQ hFQR

end Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.AB_EF.RegionGood.Rppmpmmmm
