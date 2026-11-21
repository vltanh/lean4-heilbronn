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

/-! The scalar contradiction of the AB/EF route Rppmpmmmp. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.AB_EF.RegionGood.Rppmpmmmp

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

def facts : List SFact := [Bracket.fact (0,8,7) true, Bracket.fact (0,4,7) true, Bracket.fact (7,9,4) false, Bracket.fact (7,9,3) true, Bracket.fact (7,9,2) true, Bracket.fact (5,6,2) true, Bracket.fact (7,8,2) false, Bracket.fact (6,8,2) false, Bracket.fact (7,2,5) false, Bracket.fact (3,6,9) false, Bracket.fact (7,0,9) false, Bracket.fact (6,8,9) true, Bracket.fact (1,6,8) true, Bracket.fact (5,6,8) true, Bracket.fact (4,6,9) false, Bracket.fact (4,1,6) true, Bracket.fact (3,5,6) true, Bracket.fact (2,1,7) false, Bracket.fact (0,6,9) true, Bracket.fact (0,3,7) true, Bracket.fact (4,1,7) true, Bracket.fact (0,3,6) true, Bracket.fact (0,4,6) false, Bracket.fact (0,6,8) true, Bracket.fact (2,1,6) false, Bracket.fact (2,6,9) false, Bracket.fact (3,5,7) false, Bracket.fact (5,7,8) true] ++ base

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
    (hFQR : OrientHolds true (Bracket.eval W (5,7,8))) : AllHold (SFact.Holds W) facts := by
  have hP := p.lower_in_radial_octagon
  have hQ := p.upper_in_radial_octagon
  let tb0 := Bracket.fact (4,1,7) true :: Bracket.fact (0,3,6) true :: Bracket.fact (0,4,6) false :: Bracket.fact (0,6,8) true :: Bracket.fact (2,1,6) false :: Bracket.fact (2,6,9) false :: Bracket.fact (3,5,7) false :: Bracket.fact (5,7,8) true :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) true hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,3,6) true hACP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,6) false hAEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,8) true hAPR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,1,6) false hBHP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,6,9) false hBPS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,5,7) false hCFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (5,7,8) true hFQR, base_holds p.toMixedPlacement hc⟩⟩⟩⟩⟩⟩⟩⟩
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
  let tb17 := (Bracket.fact (7,9,3) true) :: (Bracket.fact (7,9,2) true) :: (Bracket.fact (5,6,2) true) :: (Bracket.fact (7,8,2) false) :: (Bracket.fact (6,8,2) false) :: (Bracket.fact (7,2,5) false) :: (Bracket.fact (3,6,9) false) :: (Bracket.fact (7,0,9) false) :: tb9
  have ht17 : AllHold (SFact.Holds W) tb17 :=
    applyExtremeSteps_sound p.toMixedPlacement.toPlacement hP hQ (steps := [⟨6, .central true, .hull 2, .central false, false, false⟩, ⟨6, .hull 4, .central false, .hull 3, false, false⟩, ⟨5, .central true, .hull 4, .hull 5, false, false⟩, ⟨1, .central false, .hull 2, .hull 3, false, false⟩, ⟨1, .central true, .hull 2, .hull 3, false, false⟩, ⟨1, .central false, .hull 4, .hull 5, false, true⟩, ⟨1, .hull 5, .central true, .hull 4, false, true⟩, ⟨2, .hull 4, .central true, .hull 3, false, true⟩]) ht9 (by rfl)
  let tb18 := (Bracket.fact (7,9,4) false) :: tb17
  have ht18 : AllHold (SFact.Holds W) tb18 :=
    applyExtremeSteps_sound p.toMixedPlacement.toPlacement hP hQ (steps := [⟨4, .central true, .hull 2, .hull 3, false, false⟩]) ht17 (by rfl)
  have hf18 : SFact.Holds W (Bracket.fact (0,4,7) true) := by
    have hout : ¬ InTriangle (W 7) (V 4) (V 0) (V 1) := by
      intro hfar
      have hnear := hc.triangle_at_entry hP (by simp) (by change V 1 ∈ _; simp) hfar
      have hc := p.two_triangle_cost (i := 4) (j := 0) (k := 1) (by decide) (by decide) (by decide) hnear hfar
      have hcap := p.long_triangle_caps.2.2.1
      rw [← sarea_cycle (V 4) (V 0) (V 1)] at hc
      exact (hcap.trans (by norm_num : (69/100:ℝ) < 347/500)).not_ge hc
    have h := negative_of_triangle_outside hout
      (p.actual_noncollinear 4 0 7 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (0,2,7)) (sg := true) ht18 (by decide)) (Bracket.read_sound (b := (2,4,7)) (sg := true) ht18 (by decide))
    apply Bracket.fact_intro (0,4,7) true
    change 0 < sarea (W 0) (W 4) (W 7)
    rw [sarea_swap₁₂]
    exact neg_pos.mpr h
  let tb19 := (Bracket.fact (0,4,7) true) :: tb18
  have ht19 : AllHold (SFact.Holds W) tb19 :=
    List.forall_mem_cons.mpr ⟨hf18,ht18⟩
  have hf19 : SFact.Holds W (Bracket.fact (0,8,7) true) := by
    apply Bracket.fact_intro (0,8,7) true
    exact p.entry_cap_outside (k := 0) hc hP hQ
      (p.interior 2).2.1 (p.interior 3).2.2.2 (by decide) (by decide)
  let tb20 := (Bracket.fact (0,8,7) true) :: tb19
  have ht20 : AllHold (SFact.Holds W) tb20 :=
    List.forall_mem_cons.mpr ⟨hf19,ht19⟩
  exact ht20

def seeds : List Endpoint := [⟨149, false, (1755576091/3437500000)⟩, ⟨145, false, (2696185227/5000000000)⟩, ⟨138, false, (69/100)⟩, ⟨358, false, (7115326219/13750000000)⟩, ⟨134, false, (857432085479/1000000000000)⟩, ⟨345, false, (5416969859/10000000000)⟩, ⟨129, false, (97858604699/171875000000)⟩, ⟨128, false, (573297750043/687500000000)⟩, ⟨125, false, (12571664809/15625000000)⟩, ⟨249, false, (437317/500000)⟩, ⟨124, false, (433874069129/500000000000)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (1225245609/1953125000)⟩, ⟨58, false, (163881390267/200000000000)⟩, ⟨14, false, (11591/15625)⟩, ⟨45, false, (69/100)⟩, ⟨38, false, (242376661589/440000000000)⟩, ⟨13, false, (392088757/625000000)⟩, ⟨35, false, (33827/40000)⟩, ⟨29, false, (6021394476839/11000000000000)⟩, ⟨28, false, (5498445916439/11000000000000)⟩, ⟨25, false, (329793106087/500000000000)⟩, ⟨24, false, (80287456453/125000000000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨569, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (318629844607/1375000000000)⟩, ⟨156, true, (34346151037/250000000000)⟩, ⟨479, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨469, true, (279/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨146, true, (279/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (28060992641/200000000000)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (279/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (7125625981/15625000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (2303814773/5000000000)⟩, ⟨345, true, (279/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨129, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨258, true, (279/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨248, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨245, true, (279/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨59, true, (93/1000)⟩, ⟨58, true, (412811401053/1375000000000)⟩, ⟨49, true, (279/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨14, true, (279/1000)⟩, ⟨38, true, (279/1000)⟩, ⟨37, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (124222057629/250000000000)⟩, ⟨34, true, (297541263141/1000000000000)⟩, ⟨28, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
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
    cap_seed hs (3,1,8) false (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.2.2.2.2.2.1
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
    cap_seed hs (2,3,1) true (1225245609/1953125000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpm.Stage1.terminalBox 2 3 1 true
              [(1,[2, 5]), (-1,[1, 5])] ((1225245609/1953125000))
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
    cost_seed p.domain hs (1,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    cost_seed p.domain hs (4,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,6) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (4,5,1) true (28060992641/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpm.Stage1.terminalBox 4 5 1 false
              [(-1,[4, 5]), (1,[3, 4]), (1,[5]), (-1,[])] ((-28060992641/200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,5,1) true (7125625981/15625000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpm.Stage1.terminalBox 3 5 1 false
              [(-1,[4, 5]), (1,[2, 5]), (-1,[2])] ((-7125625981/15625000000))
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
    cost_seed p.domain hs (3,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,9) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,1) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,1) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    cost_seed p.domain hs (0,4,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,8) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,3,5) true (124222057629/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpm.Stage1.terminalBox 0 3 5 false
              [(-1,[2]), (1,[0, 2]), (-1,[0, 4])] ((-124222057629/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,3,4) true (297541263141/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpm.Stage1.terminalBox 0 3 4 false
              [(-1,[2, 3]), (1,[0, 2]), (-1,[0])] ((-297541263141/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,8) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,4) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def rel : Relation := Relation.fan (2,5,1) 6
def clause : Clause := [[(1,[125]), (-1,[256]), (-1,[156]), (-1,[126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C0

namespace C1
def rel : Relation := Relation.fan (3,4,5) 7
def clause : Clause := [[(1,[345]), (-1,[347]), (-1,[457]), (-1,[357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.fan (3,5,8) 7
def clause : Clause := [[(1,[358]), (-1,[357]), (-1,[578]), (-1,[378])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.plucker ⟨0,3,5,6,8⟩
def clause : Clause := [[(-1,[35, 68]), (-1,[36, 58]), (1,[38, 56])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨2,0,4,1,8⟩
def clause : Clause := [[(1,[24, 128]), (-1,[12, 248]), (-1,[28, 124])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨2,3,4,1,8⟩
def clause : Clause := [[(1,[234, 128]), (-1,[123, 248]), (-1,[238, 124])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨3,0,5,1,6⟩
def clause : Clause := [[(-1,[35, 136]), (1,[13, 356]), (-1,[36, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨3,2,5,1,8⟩
def clause : Clause := [[(1,[235, 138]), (-1,[123, 358]), (-1,[238, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨4,0,2,1,7⟩
def clause : Clause := [[(-1,[24, 147]), (1,[14, 247]), (-1,[47, 124])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨4,2,5,1,8⟩
def clause : Clause := [[(1,[245, 148]), (-1,[124, 458]), (-1,[248, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨5,0,3,7,8⟩
def clause : Clause := [[(-1,[35, 578]), (1,[57, 358]), (-1,[58, 357])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.plucker ⟨5,2,4,1,9⟩
def clause : Clause := [[(-1,[245, 159]), (-1,[125, 459]), (1,[259, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.plucker ⟨5,3,4,1,9⟩
def clause : Clause := [[(-1,[345, 159]), (-1,[135, 459]), (1,[359, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.plucker ⟨5,3,1,7,8⟩
def clause : Clause := [[(-1,[135, 578]), (-1,[357, 158]), (1,[358, 157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.plucker ⟨1,2,4,5,9⟩
def clause : Clause := [[(-1,[124, 159]), (1,[125, 149]), (-1,[129, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.plucker ⟨1,2,5,8,9⟩
def clause : Clause := [[(1,[125, 189]), (-1,[128, 159]), (-1,[129, 158])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.plucker ⟨7,0,3,4,8⟩
def clause : Clause := [[(-1,[37, 478]), (-1,[47, 378]), (1,[78, 347])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.plucker ⟨8,0,3,4,7⟩
def clause : Clause := [[(-1,[38, 478]), (1,[48, 378]), (-1,[78, 348])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.six 0 4 2 1 6 9
def clause : Clause := [[(-1,[126, 49]), (1,[169, 24]), (-1,[269, 14]), (-1,[129, 46])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.six 0 4 3 5 7 9
def clause : Clause := [[(-1,[357, 49]), (-1,[579, 34]), (1,[379, 45]), (-1,[359, 47])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.six 0 6 2 4 1 8
def clause : Clause := [[(-1,[124, 68]), (-1,[148, 26]), (1,[128, 46]), (-1,[248, 16])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.six 2 4 3 5 1 7
def clause : Clause := [[(-1,[135, 247]), (-1,[157, 234]), (1,[137, 245]), (-1,[357, 124])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.six 2 5 0 3 6 8
def clause : Clause := [[(-1,[36, 258]), (1,[368, 25]), (-1,[68, 235]), (-1,[38, 256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.six 2 6 0 3 5 8
def clause : Clause := [[(1,[35, 268]), (-1,[358, 26]), (-1,[58, 236]), (-1,[38, 256])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.six 3 5 0 4 1 7
def clause : Clause := [[(-1,[14, 357]), (-1,[147, 35]), (1,[17, 345]), (-1,[47, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.six 3 5 0 4 7 8
def clause : Clause := [[(-1,[47, 358]), (-1,[478, 35]), (1,[78, 345]), (-1,[48, 357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.six 3 5 0 4 7 9
def clause : Clause := [[(-1,[47, 359]), (-1,[479, 35]), (1,[79, 345]), (-1,[49, 357])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.six 3 5 4 1 6 7
def clause : Clause := [[(-1,[146, 357]), (1,[167, 345]), (-1,[467, 135]), (-1,[147, 356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.six 3 8 0 4 5 7
def clause : Clause := [[(1,[45, 378]), (-1,[457, 38]), (-1,[57, 348]), (-1,[47, 358])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.six 4 7 0 3 5 8
def clause : Clause := [[(-1,[35, 478]), (-1,[358, 47]), (1,[58, 347]), (-1,[38, 457])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.six 5 7 2 3 4 1
def clause : Clause := [[(-1,[234, 157]), (1,[134, 257]), (-1,[124, 357]), (-1,[123, 457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.six 6 7 2 3 4 1
def clause : Clause := [[(-1,[234, 167]), (-1,[134, 267]), (1,[124, 367]), (-1,[123, 467])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.six 6 9 2 3 4 1
def clause : Clause := [[(-1,[234, 169]), (-1,[134, 269]), (1,[124, 369]), (-1,[123, 469])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.six 6 9 3 4 5 7
def clause : Clause := [[(1,[345, 679]), (-1,[457, 369]), (-1,[357, 469]), (-1,[347, 569])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.six 7 9 2 3 4 1
def clause : Clause := [[(-1,[234, 179]), (1,[134, 279]), (-1,[124, 379]), (-1,[123, 479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.affine (0,3,6,7)
def clause : Clause := [[(-1,[36]), (-1,[67]), (1,[37]), (-1,[367])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.affine (0,3,6,8)
def clause : Clause := [[(-1,[36]), (-1,[68]), (1,[38]), (-1,[368])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.affine (0,3,6,9)
def clause : Clause := [[(-1,[36]), (-1,[69]), (1,[39]), (-1,[369])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C37

namespace C38
def rel : Relation := Relation.affine (0,4,1,7)
def clause : Clause := [[(1,[14]), (-1,[17]), (-1,[47]), (-1,[147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C38

namespace C39
def rel : Relation := Relation.affine (0,4,7,9)
def clause : Clause := [[(-1,[47]), (-1,[79]), (1,[49]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C39

namespace C40
def rel : Relation := Relation.affine (0,5,7,8)
def clause : Clause := [[(-1,[57]), (-1,[78]), (1,[58]), (-1,[578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C40

namespace C41
def rel : Relation := Relation.affine (2,4,7,9)
def clause : Clause := [[(-1,[247]), (-1,[279]), (1,[249]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C41

namespace C42
def rel : Relation := Relation.affine (2,1,6,7)
def clause : Clause := [[(-1,[126]), (-1,[267]), (1,[127]), (-1,[167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C42

namespace C43
def rel : Relation := Relation.affine (2,1,6,9)
def clause : Clause := [[(-1,[126]), (-1,[269]), (1,[129]), (-1,[169])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C43

namespace C44
def rel : Relation := Relation.affine (3,4,5,7)
def clause : Clause := [[(1,[345]), (-1,[357]), (-1,[347]), (-1,[457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C44

namespace C45
def rel : Relation := Relation.affine (3,4,7,9)
def clause : Clause := [[(-1,[347]), (-1,[379]), (1,[349]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C45

namespace C46
def rel : Relation := Relation.affine (3,5,7,8)
def clause : Clause := [[(-1,[357]), (-1,[378]), (1,[358]), (-1,[578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C46

namespace C47
def rel : Relation := Relation.affine (4,1,6,7)
def clause : Clause := [[(1,[146]), (-1,[467]), (-1,[147]), (-1,[167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C47

namespace C48
def rel : Relation := Relation.affine (4,6,7,9)
def clause : Clause := [[(-1,[467]), (-1,[479]), (1,[469]), (-1,[679])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C48

namespace C49
def rel : Relation := Relation.supportPent (0,1,9,5,4) false
def clause : Clause := [(rel.index facts true).getD []]
end C49

namespace C50
def rel : Relation := Relation.supportPent (2,7,5,9,1) true
def clause : Clause := [(rel.index facts true).getD []]
end C50

namespace C51
def rel : Relation := Relation.fan (0,3,4) 6
def clause : Clause := [[(1,[34]), (-1,[36]), (-1,[346]), (-1,[46])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C51

namespace C52
def rel : Relation := Relation.fan (0,3,7) 6
def clause : Clause := [[(1,[37]), (-1,[36]), (-1,[367]), (-1,[67])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C52

namespace C53
def rel : Relation := Relation.fan (0,3,8) 6
def clause : Clause := [[(1,[38]), (-1,[36]), (-1,[368]), (-1,[68])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C53

namespace C54
def rel : Relation := Relation.fan (0,4,9) 7
def clause : Clause := [[(1,[49]), (-1,[47]), (-1,[479]), (-1,[79])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C54

namespace C55
def rel : Relation := Relation.fan (0,5,8) 7
def clause : Clause := [[(1,[58]), (-1,[57]), (-1,[578]), (-1,[78])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C55

namespace C56
def rel : Relation := Relation.fan (2,4,9) 7
def clause : Clause := [[(1,[249]), (-1,[247]), (-1,[479]), (-1,[279])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C56

namespace C57
def rel : Relation := Relation.fan (2,1,9) 6
def clause : Clause := [[(1,[129]), (-1,[126]), (-1,[169]), (-1,[269])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C57

namespace C58
def rel : Relation := Relation.fan (4,1,6) 7
def clause : Clause := [[(1,[146]), (-1,[147]), (-1,[167]), (-1,[467])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C58

namespace C59
def rel : Relation := Relation.fan (4,6,9) 7
def clause : Clause := [[(1,[469]), (-1,[467]), (-1,[679]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C59

namespace C60
def rel : Relation := Relation.plucker ⟨2,3,4,1,9⟩
def clause : Clause := [[(-1,[234, 129]), (-1,[123, 249]), (1,[239, 124])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C60

namespace C61
def rel : Relation := Relation.plucker ⟨2,4,1,6,9⟩
def clause : Clause := [[(-1,[124, 269]), (1,[246, 129]), (-1,[249, 126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C61

namespace C62
def rel : Relation := Relation.plucker ⟨4,0,3,7,8⟩
def clause : Clause := [[(-1,[34, 478]), (-1,[47, 348]), (1,[48, 347])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C62

namespace C63
def rel : Relation := Relation.plucker ⟨4,2,1,6,7⟩
def clause : Clause := [[(-1,[124, 467]), (-1,[246, 147]), (1,[247, 146])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C63

namespace C64
def rel : Relation := Relation.plucker ⟨6,2,4,1,9⟩
def clause : Clause := [[(1,[246, 169]), (-1,[126, 469]), (-1,[269, 146])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C64

namespace C65
def rel : Relation := Relation.plucker ⟨9,2,4,5,1⟩
def clause : Clause := [[(-1,[249, 159]), (1,[259, 149]), (-1,[129, 459])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C65

namespace C66
def rel : Relation := Relation.six 2 1 0 4 6 8
def clause : Clause := [[(1,[46, 128]), (-1,[468, 12]), (-1,[68, 124]), (-1,[48, 126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C66

namespace C67
def rel : Relation := Relation.six 2 1 0 4 6 9
def clause : Clause := [[(-1,[46, 129]), (-1,[469, 12]), (1,[69, 124]), (-1,[49, 126])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C67

namespace C68
def rel : Relation := Relation.six 5 7 2 4 1 9
def clause : Clause := [[(-1,[124, 579]), (-1,[149, 257]), (-1,[129, 457]), (1,[249, 157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C68

namespace C69
def terms : SignedPoly := [(1,[]),(-1,[(1,3,5)]),(-1,[(3,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C69

namespace C70
def rel : Relation := Relation.plucker ⟨5,0,3,1,9⟩
def clause : Clause := [[(-1,[35, 159]), (-1,[15, 359]), (1,[59, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C70

namespace C71
def rel : Relation := Relation.fan (2,1,7) 6
def clause : Clause := [[(1,[127]), (-1,[126]), (-1,[167]), (-1,[267])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C71

namespace C72
def rel : Relation := Relation.six 2 7 4 5 1 9
def clause : Clause := [[(1,[145, 279]), (-1,[159, 247]), (-1,[149, 257]), (-1,[459, 127])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C72

namespace C73
def terms : SignedPoly := [(1,[]),(-1,[(1,3,4)]),(-1,[(1,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C73

namespace C74
def rel : Relation := Relation.affine (0,2,4,6)
def clause : Clause := [[(1,[24]), (-1,[46]), (-1,[26]), (-1,[246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C74

namespace C75
def rel : Relation := Relation.affine (0,2,6,8)
def clause : Clause := [[(-1,[26]), (-1,[68]), (1,[28]), (-1,[268])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C75

namespace C76
def rel : Relation := Relation.affine (0,2,6,9)
def clause : Clause := [[(-1,[26]), (-1,[69]), (1,[29]), (-1,[269])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C76

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause, C63.clause, C64.clause, C65.clause, C66.clause, C67.clause, C68.clause, C69.clause, C70.clause, C71.clause, C72.clause, C73.clause, C74.clause, C75.clause, C76.clause]
theorem clauses_hold (p : MixedSigns.AB_EF.RegionalPlacement .good a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel true (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel true (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel false (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel false (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel true (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel false (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel true (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel true (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel false (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel false (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel false (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel true (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel true (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel true (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel false (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel true (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel true (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel false (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel true (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel true (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel false (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel false (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel true (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel false (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel true (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel true (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel false (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel true (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel true (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel false (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel true (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel false (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel false (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel false (by decide) (by decide +kernel)),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel false (by decide) (by decide +kernel)),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel false (by decide) (by decide +kernel)),
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel false (by decide) (by decide +kernel)),
    (by rw [← C37.index_eq]; exact equation_clause hs C37.rel false (by decide) (by decide +kernel)),
    (by rw [← C38.index_eq]; exact equation_clause hs C38.rel true (by decide) (by decide +kernel)),
    (by rw [← C39.index_eq]; exact equation_clause hs C39.rel false (by decide) (by decide +kernel)),
    (by rw [← C40.index_eq]; exact equation_clause hs C40.rel true (by decide) (by decide +kernel)),
    (by rw [← C41.index_eq]; exact equation_clause hs C41.rel false (by decide) (by decide +kernel)),
    (by rw [← C42.index_eq]; exact equation_clause hs C42.rel true (by decide) (by decide +kernel)),
    (by rw [← C43.index_eq]; exact equation_clause hs C43.rel true (by decide) (by decide +kernel)),
    (by rw [← C44.index_eq]; exact equation_clause hs C44.rel true (by decide) (by decide +kernel)),
    (by rw [← C45.index_eq]; exact equation_clause hs C45.rel false (by decide) (by decide +kernel)),
    (by rw [← C46.index_eq]; exact equation_clause hs C46.rel true (by decide) (by decide +kernel)),
    (by rw [← C47.index_eq]; exact equation_clause hs C47.rel true (by decide) (by decide +kernel)),
    (by rw [← C48.index_eq]; exact equation_clause hs C48.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (0,1,9,5,4) false (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (2,7,5,9,1) true (by decide +kernel) (by decide +kernel),
    (by rw [← C51.index_eq]; exact equation_clause hs C51.rel true (by decide) (by decide +kernel)),
    (by rw [← C52.index_eq]; exact equation_clause hs C52.rel true (by decide) (by decide +kernel)),
    (by rw [← C53.index_eq]; exact equation_clause hs C53.rel true (by decide) (by decide +kernel)),
    (by rw [← C54.index_eq]; exact equation_clause hs C54.rel true (by decide) (by decide +kernel)),
    (by rw [← C55.index_eq]; exact equation_clause hs C55.rel false (by decide) (by decide +kernel)),
    (by rw [← C56.index_eq]; exact equation_clause hs C56.rel true (by decide) (by decide +kernel)),
    (by rw [← C57.index_eq]; exact equation_clause hs C57.rel false (by decide) (by decide +kernel)),
    (by rw [← C58.index_eq]; exact equation_clause hs C58.rel true (by decide) (by decide +kernel)),
    (by rw [← C59.index_eq]; exact equation_clause hs C59.rel false (by decide) (by decide +kernel)),
    (by rw [← C60.index_eq]; exact equation_clause hs C60.rel true (by decide) (by decide +kernel)),
    (by rw [← C61.index_eq]; exact equation_clause hs C61.rel true (by decide) (by decide +kernel)),
    (by rw [← C62.index_eq]; exact equation_clause hs C62.rel false (by decide) (by decide +kernel)),
    (by rw [← C63.index_eq]; exact equation_clause hs C63.rel false (by decide) (by decide +kernel)),
    (by rw [← C64.index_eq]; exact equation_clause hs C64.rel false (by decide) (by decide +kernel)),
    (by rw [← C65.index_eq]; exact equation_clause hs C65.rel true (by decide) (by decide +kernel)),
    (by rw [← C66.index_eq]; exact equation_clause hs C66.rel true (by decide) (by decide +kernel)),
    (by rw [← C67.index_eq]; exact equation_clause hs C67.rel false (by decide) (by decide +kernel)),
    (by rw [← C68.index_eq]; exact equation_clause hs C68.rel true (by decide) (by decide +kernel)),
    signed_clause hs C69.terms (by
      have h := p.upper_area.2
      norm_num [C69.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    (by rw [← C70.index_eq]; exact equation_clause hs C70.rel true (by decide) (by decide +kernel)),
    (by rw [← C71.index_eq]; exact equation_clause hs C71.rel false (by decide) (by decide +kernel)),
    (by rw [← C72.index_eq]; exact equation_clause hs C72.rel true (by decide) (by decide +kernel)),
    signed_clause hs C73.terms (by
      have h := p.upper_area.1
      norm_num [C73.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    (by rw [← C74.index_eq]; exact equation_clause hs C74.rel true (by decide) (by decide +kernel)),
    (by rw [← C75.index_eq]; exact equation_clause hs C75.rel false (by decide) (by decide +kernel)),
    (by rw [← C76.index_eq]; exact equation_clause hs C76.rel false (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [53, 51, 29], ⟨125, true, (40423/125000)⟩⟩, ⟨.polynomial 1, [6, 44, 39], ⟨347, false, (355697/1000000)⟩⟩, ⟨.polynomial 2, [5, 45, 27], ⟨378, false, (331479/1000000)⟩⟩, ⟨.polynomial 3, [78, 65, 77, 70, 19], ⟨56, true, (5383/40000)⟩⟩, ⟨.polynomial 4, [83, 58, 81, 59, 26], ⟨128, true, (314923/1000000)⟩⟩, ⟨.polynomial 5, [65, 59, 62, 60, 12], ⟨234, true, (54257/500000)⟩⟩, ⟨.polynomial 6, [81, 47, 80, 50, 23], ⟨356, true, (70633/500000)⟩⟩, ⟨.polynomial 7, [67, 49, 64, 51, 9], ⟨235, true, (174279/1000000)⟩⟩]
def state0 : List Endpoint := [⟨235, true, (174279/1000000)⟩, ⟨356, true, (70633/500000)⟩, ⟨234, true, (54257/500000)⟩, ⟨128, true, (314923/1000000)⟩, ⟨56, true, (5383/40000)⟩, ⟨378, false, (331479/1000000)⟩, ⟨347, false, (355697/1000000)⟩, ⟨125, true, (40423/125000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [88, 42, 77, 63, 22], ⟨247, true, (121981/1000000)⟩⟩, ⟨.polynomial 9, [64, 46, 63, 48, 20], ⟨148, true, (112449/1000000)⟩⟩, ⟨.polynomial 10, [85, 35, 77, 53, 13], ⟨57, true, (28651/200000)⟩⟩, ⟨.polynomial 11, [67, 38, 10, 47, 12], ⟨259, true, (10389/100000)⟩⟩, ⟨.polynomial 12, [59, 39, 56, 48, 13], ⟨359, true, (126769/1000000)⟩⟩, ⟨.polynomial 13, [57, 38, 56, 41, 16], ⟨157, true, (30901/250000)⟩⟩, ⟨.polynomial 14, [69, 41, 64, 53, 22], ⟨149, true, (12887/100000)⟩⟩, ⟨.polynomial 15, [10, 42, 65, 43, 23], ⟨189, true, (29189/250000)⟩⟩]
def state1 : List Endpoint := [⟨189, true, (29189/250000)⟩, ⟨149, true, (12887/100000)⟩, ⟨157, true, (30901/250000)⟩, ⟨359, true, (126769/1000000)⟩, ⟨259, true, (10389/100000)⟩, ⟨57, true, (28651/200000)⟩, ⟨148, true, (112449/1000000)⟩, ⟨247, true, (121981/1000000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 16, [89, 47, 85, 56, 14], ⟨78, true, (48631/500000)⟩⟩, ⟨.polynomial 17, [89, 48, 0, 62, 14], ⟨48, true, (26391/250000)⟩⟩, ⟨.polynomial 18, [69, 86, 66, 89, 68, 88, 40], ⟨169, true, (121191/1000000)⟩⟩, ⟨.polynomial 19, [62, 87, 43, 95, 6, 88, 34], ⟨379, true, (94793/1000000)⟩⟩, ⟨.polynomial 20, [75, 82, 10, 98, 74, 85, 27], ⟨46, true, (100311/1000000)⟩⟩, ⟨.polynomial 21, [65, 12, 7, 15, 64, 76, 32], ⟨137, true, (96799/500000)⟩⟩, ⟨.polynomial 22, [96, 74, 84, 14, 94, 75, 43], ⟨368, true, (103249/1000000)⟩⟩, ⟨.polynomial 23, [65, 101, 90, 82, 95, 76, 41], ⟨268, true, (4719/50000)⟩⟩]
def state2 : List Endpoint := [⟨268, true, (4719/50000)⟩, ⟨368, true, (103249/1000000)⟩, ⟨137, true, (96799/500000)⟩, ⟨46, true, (100311/1000000)⟩, ⟨379, true, (94793/1000000)⟩, ⟨169, true, (121191/1000000)⟩, ⟨48, true, (26391/250000)⟩, ⟨78, true, (48631/500000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 24, [95, 67, 58, 99, 93, 68, 29], ⟨17, true, (423/2000)⟩⟩, ⟨.polynomial 25, [94, 67, 56, 100, 7, 68, 30], ⟨78, true, (15133/100000)⟩⟩, ⟨.polynomial 26, [95, 13, 56, 101, 94, 69, 31], ⟨79, true, (15497/100000)⟩⟩, ⟨.polynomial 27, [62, 70, 60, 71, 61, 20, 32], ⟨167, true, (75223/500000)⟩⟩, ⟨.polynomial 28, [66, 100, 17, 73, 97, 70, 43], ⟨378, true, (23629/250000)⟩⟩, ⟨.polynomial 29, [104, 60, 71, 98, 101, 67, 42], ⟨347, true, (59863/500000)⟩⟩, ⟨.polynomial 30, [24, 16, 85, 73, 90, 68, 34], ⟨257, true, (121177/1000000)⟩⟩, ⟨.polynomial 31, [25, 3, 77, 80, 91, 64, 41], ⟨367, true, (6131/62500)⟩⟩]
def state3 : List Endpoint := [⟨367, true, (6131/62500)⟩, ⟨257, true, (121177/1000000)⟩, ⟨347, true, (59863/500000)⟩, ⟨378, true, (23629/250000)⟩, ⟨167, true, (75223/500000)⟩, ⟨79, true, (15497/100000)⟩, ⟨78, true, (15133/100000)⟩, ⟨17, true, (423/2000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.polynomial 32, [26, 13, 78, 80, 92, 64, 42], ⟨369, true, (154241/1000000)⟩⟩, ⟨.polynomial 33, [71, 0, 76, 65, 3, 59, 38], ⟨679, true, (47467/500000)⟩⟩, ⟨.polynomial 34, [28, 57, 89, 14, 94, 64, 38], ⟨279, true, (23751/200000)⟩⟩, ⟨.polynomial 35, [109, 98, 3], ⟨37, true, (4439/15625)⟩⟩, ⟨.polynomial 36, [110, 98, 13], ⟨38, true, (289249/1000000)⟩⟩, ⟨.polynomial 37, [111, 98, 4], ⟨39, true, (340241/1000000)⟩⟩, ⟨.polynomial 38, [107, 13, 72], ⟨14, true, (159/400)⟩⟩, ⟨.polynomial 39, [108, 12, 69], ⟨49, true, (34097/100000)⟩⟩]
def state4 : List Endpoint := [⟨49, true, (34097/100000)⟩, ⟨14, true, (159/400)⟩, ⟨39, true, (340241/1000000)⟩, ⟨38, true, (289249/1000000)⟩, ⟨37, true, (4439/15625)⟩, ⟨279, true, (23751/200000)⟩, ⟨679, true, (47467/500000)⟩, ⟨369, true, (154241/1000000)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def steps5 : List Step := [⟨.polynomial 40, [29, 14, 65], ⟨58, true, (77517/200000)⟩⟩, ⟨.polynomial 41, [32, 6, 71], ⟨249, true, (41717/125000)⟩⟩, ⟨.polynomial 42, [93, 91, 14], ⟨127, true, (168223/500000)⟩⟩, ⟨.polynomial 43, [94, 91, 24], ⟨129, true, (307191/1000000)⟩⟩, ⟨.polynomial 44, [14, 87, 82], ⟨345, true, (152863/500000)⟩⟩, ⟨.polynomial 45, [15, 25, 75], ⟨349, true, (307519/1000000)⟩⟩, ⟨.polynomial 46, [89, 17, 71], ⟨358, true, (70129/250000)⟩⟩, ⟨.polynomial 47, [81, 80, 19], ⟨146, true, (168223/500000)⟩⟩]
def state5 : List Endpoint := [⟨146, true, (168223/500000)⟩, ⟨358, true, (70129/250000)⟩, ⟨349, true, (307519/1000000)⟩, ⟨345, true, (152863/500000)⟩, ⟨129, true, (307191/1000000)⟩, ⟨127, true, (168223/500000)⟩, ⟨249, true, (41717/125000)⟩, ⟨58, true, (77517/200000)⟩] ++ state4
theorem checked5 : replayWithCorners facts clauses state4 steps5 = some state5 := by
  decide +kernel

def kept6 : List Endpoint := [⟨146, true, (168223/500000)⟩, ⟨358, true, (70129/250000)⟩, ⟨349, true, (307519/1000000)⟩, ⟨345, true, (152863/500000)⟩, ⟨129, true, (307191/1000000)⟩, ⟨127, true, (168223/500000)⟩, ⟨249, true, (41717/125000)⟩, ⟨58, true, (77517/200000)⟩, ⟨49, true, (34097/100000)⟩, ⟨14, true, (159/400)⟩, ⟨39, true, (340241/1000000)⟩, ⟨38, true, (289249/1000000)⟩, ⟨37, true, (4439/15625)⟩, ⟨679, true, (47467/500000)⟩, ⟨369, true, (154241/1000000)⟩, ⟨257, true, (121177/1000000)⟩, ⟨347, true, (59863/500000)⟩, ⟨78, true, (15133/100000)⟩, ⟨268, true, (4719/50000)⟩, ⟨137, true, (96799/500000)⟩, ⟨46, true, (100311/1000000)⟩, ⟨379, true, (94793/1000000)⟩, ⟨48, true, (26391/250000)⟩, ⟨189, true, (29189/250000)⟩, ⟨149, true, (12887/100000)⟩, ⟨157, true, (30901/250000)⟩, ⟨359, true, (126769/1000000)⟩, ⟨259, true, (10389/100000)⟩, ⟨57, true, (28651/200000)⟩, ⟨148, true, (112449/1000000)⟩, ⟨247, true, (121981/1000000)⟩, ⟨235, true, (174279/1000000)⟩, ⟨234, true, (54257/500000)⟩, ⟨56, true, (5383/40000)⟩, ⟨378, false, (331479/1000000)⟩, ⟨149, false, (1755576091/3437500000)⟩, ⟨145, false, (2696185227/5000000000)⟩, ⟨138, false, (69/100)⟩, ⟨358, false, (7115326219/13750000000)⟩, ⟨134, false, (857432085479/1000000000000)⟩, ⟨345, false, (5416969859/10000000000)⟩, ⟨129, false, (97858604699/171875000000)⟩, ⟨128, false, (573297750043/687500000000)⟩, ⟨125, false, (12571664809/15625000000)⟩, ⟨249, false, (437317/500000)⟩, ⟨124, false, (433874069129/500000000000)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (1225245609/1953125000)⟩, ⟨58, false, (163881390267/200000000000)⟩, ⟨45, false, (69/100)⟩, ⟨38, false, (242376661589/440000000000)⟩, ⟨13, false, (392088757/625000000)⟩, ⟨35, false, (33827/40000)⟩, ⟨29, false, (6021394476839/11000000000000)⟩, ⟨28, false, (5498445916439/11000000000000)⟩, ⟨25, false, (329793106087/500000000000)⟩, ⟨24, false, (80287456453/125000000000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (318629844607/1375000000000)⟩, ⟨479, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (28060992641/200000000000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (7125625981/15625000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (2303814773/5000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨248, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨59, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (124222057629/250000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked6 : references state5 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15, 17, 18, 22, 24, 26, 27, 28, 30, 32, 33, 34, 35, 36, 37, 38, 39, 40, 42, 44, 45, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 63, 64, 65, 66, 67, 68, 69, 70, 73, 75, 76, 78, 79, 81, 82, 84, 85, 86, 87, 89, 91, 92, 93, 94, 96, 99, 101, 102, 103, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 117, 122, 123, 126, 127, 129] = some kept6 := by decide +kernel

def steps6 : List Step := [⟨.polynomial 48, [62, 60, 13], ⟨469, true, (140467/500000)⟩⟩, ⟨.polynomial 49, [10, 50], ⟨15, true, (129391/1000000)⟩⟩, ⟨.polynomial 50, [7, 43], ⟨279, true, (74597/500000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 3,8, false⟩, [58, 78, 36, 94, 14, 81, 4], ⟨368, true, (147109/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 2,4, true⟩, [58, 22, 87, 95, 60, 80], ⟨246, false, (192997/500000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [59, 23, 88, 96, 93, 35, 66], ⟨467, true, (98391/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 1,9, true⟩, [60, 24, 89, 97, 91, 10, 29], ⟨169, true, (13727/100000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,5, false⟩, [60, 80, 89, 98, 97, 38, 33], ⟨356, true, (197721/1000000)⟩⟩]
def state6 : List Endpoint := [⟨356, true, (197721/1000000)⟩, ⟨169, true, (13727/100000)⟩, ⟨467, true, (98391/1000000)⟩, ⟨246, false, (192997/500000)⟩, ⟨368, true, (147109/1000000)⟩, ⟨279, true, (74597/500000)⟩, ⟨15, true, (129391/1000000)⟩, ⟨469, true, (140467/500000)⟩] ++ kept6
theorem checked6 : replayWithCorners facts clauses kept6 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.barycentric ⟨(0,2,9), 6, 3,7, false⟩, [61, 81, 90, 99, 20, 87, 29], ⟨367, true, (12577/100000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,8, true⟩, [60, 77, 95, 98, 31, 80, 38], ⟨468, true, (19549/200000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 5,1, false⟩, [60, 6, 93, 99, 8, 80, 69], ⟨156, true, (25227/125000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 3,8, false⟩, [60, 77, 39, 99, 22, 82, 12], ⟨378, true, (36181/250000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 5,9, false⟩, [59, 80, 86, 92, 39, 38, 70], ⟨569, true, (4981/50000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 2,4, false⟩, [54, 6, 86, 87, 90, 19], ⟨246, true, (167871/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 3,4, false⟩, [55, 7, 87, 88, 46, 86, 16], ⟨346, true, (49639/250000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 4,1, true⟩, [56, 8, 88, 89, 60, 39], ⟨146, false, (28161/50000)⟩⟩]
def state7 : List Endpoint := [⟨146, false, (28161/50000)⟩, ⟨346, true, (49639/250000)⟩, ⟨246, true, (167871/1000000)⟩, ⟨569, true, (4981/50000)⟩, ⟨378, true, (36181/250000)⟩, ⟨156, true, (25227/125000)⟩, ⟨468, true, (19549/200000)⟩, ⟨367, true, (12577/100000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.barycentric ⟨(3,4,5), 7, 0,9, true⟩, [56, 82, 85, 32, 26, 24, 103], ⟨79, true, (178019/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 1,6, false⟩, [57, 83, 86, 33, 85, 17, 6], ⟨167, true, (79423/500000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 6,9, true⟩, [58, 84, 87, 34, 32, 17, 5], ⟨679, true, (1121/8000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,9, false⟩, [58, 82, 38, 35, 45, 83, 77], ⟨579, true, (48331/500000)⟩⟩, ⟨.barycentric ⟨(3,8,5), 7, 0,3, true⟩, [58, 77, 8, 89, 72, 70], ⟨37, false, (640709/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,5), 7, 0,5, true⟩, [59, 78, 9, 90, 111, 28], ⟨57, true, (31791/200000)⟩⟩, ⟨.barycentric ⟨(3,8,5), 7, 3,4, true⟩, [60, 79, 10, 91, 62, 93], ⟨347, false, (330279/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 2,3, false⟩, [7, 5, 17, 86, 55, 104, 103], ⟨237, true, (32467/250000)⟩⟩]
def state8 : List Endpoint := [⟨237, true, (32467/250000)⟩, ⟨347, false, (330279/1000000)⟩, ⟨57, true, (31791/200000)⟩, ⟨37, false, (640709/1000000)⟩, ⟨579, true, (48331/500000)⟩, ⟨679, true, (1121/8000)⟩, ⟨167, true, (79423/500000)⟩, ⟨79, true, (178019/1000000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def kept9 : List Endpoint := [⟨237, true, (32467/250000)⟩, ⟨347, false, (330279/1000000)⟩, ⟨57, true, (31791/200000)⟩, ⟨37, false, (640709/1000000)⟩, ⟨579, true, (48331/500000)⟩, ⟨679, true, (1121/8000)⟩, ⟨167, true, (79423/500000)⟩, ⟨79, true, (178019/1000000)⟩, ⟨146, false, (28161/50000)⟩, ⟨346, true, (49639/250000)⟩, ⟨246, true, (167871/1000000)⟩, ⟨378, true, (36181/250000)⟩, ⟨468, true, (19549/200000)⟩, ⟨367, true, (12577/100000)⟩, ⟨356, true, (197721/1000000)⟩, ⟨169, true, (13727/100000)⟩, ⟨467, true, (98391/1000000)⟩, ⟨246, false, (192997/500000)⟩, ⟨368, true, (147109/1000000)⟩, ⟨279, true, (74597/500000)⟩, ⟨345, true, (152863/500000)⟩, ⟨14, true, (159/400)⟩, ⟨257, true, (121177/1000000)⟩, ⟨78, true, (15133/100000)⟩, ⟨46, true, (100311/1000000)⟩, ⟨157, true, (30901/250000)⟩, ⟨234, true, (54257/500000)⟩, ⟨378, false, (331479/1000000)⟩, ⟨149, false, (1755576091/3437500000)⟩, ⟨145, false, (2696185227/5000000000)⟩, ⟨138, false, (69/100)⟩, ⟨358, false, (7115326219/13750000000)⟩, ⟨134, false, (857432085479/1000000000000)⟩, ⟨345, false, (5416969859/10000000000)⟩, ⟨129, false, (97858604699/171875000000)⟩, ⟨128, false, (573297750043/687500000000)⟩, ⟨125, false, (12571664809/15625000000)⟩, ⟨249, false, (437317/500000)⟩, ⟨124, false, (433874069129/500000000000)⟩, ⟨245, false, (69/100)⟩, ⟨58, false, (163881390267/200000000000)⟩, ⟨45, false, (69/100)⟩, ⟨38, false, (242376661589/440000000000)⟩, ⟨35, false, (33827/40000)⟩, ⟨29, false, (6021394476839/11000000000000)⟩, ⟨28, false, (5498445916439/11000000000000)⟩, ⟨25, false, (329793106087/500000000000)⟩, ⟨24, false, (80287456453/125000000000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (28060992641/200000000000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (7125625981/15625000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (2303814773/5000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨59, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (124222057629/250000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked9 : references state8 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 14, 15, 16, 17, 18, 19, 20, 21, 27, 33, 39, 41, 44, 49, 56, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 72, 73, 74, 76, 77, 78, 79, 80, 81, 82, 84, 85, 87, 88, 89, 90, 91, 93, 94, 95, 96, 97, 98, 99, 101, 102, 104, 105, 107, 108, 111, 112, 113, 114, 115, 116, 117] = some kept9 := by decide +kernel

def steps9 : List Step := [⟨.barycentric ⟨(4,1,6), 7, 2,4, false⟩, [8, 6, 16, 52, 64, 10], ⟨247, true, (37239/250000)⟩⟩, ⟨.polynomial 51, [73, 25, 10], ⟨34, true, (391867/1000000)⟩⟩, ⟨.polynomial 52, [74, 71, 15], ⟨37, true, (31177/100000)⟩⟩, ⟨.polynomial 53, [75, 71, 21], ⟨38, true, (333109/1000000)⟩⟩, ⟨.polynomial 54, [75, 11, 54], ⟨49, true, (364019/1000000)⟩⟩, ⟨.polynomial 55, [7, 28, 53], ⟨58, true, (80657/200000)⟩⟩, ⟨.polynomial 56, [5, 25, 56], ⟨249, true, (7823/20000)⟩⟩, ⟨.polynomial 57, [69, 68, 22], ⟨129, true, (32327/100000)⟩⟩]
def state9 : List Endpoint := [⟨129, true, (32327/100000)⟩, ⟨249, true, (7823/20000)⟩, ⟨58, true, (80657/200000)⟩, ⟨49, true, (364019/1000000)⟩, ⟨38, true, (333109/1000000)⟩, ⟨37, true, (31177/100000)⟩, ⟨34, true, (391867/1000000)⟩, ⟨247, true, (37239/250000)⟩] ++ kept9
theorem checked9 : replayWithCorners facts clauses kept9 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.polynomial 2, [65, 19, 56], ⟨358, true, (82681/250000)⟩⟩, ⟨.polynomial 58, [61, 25, 15], ⟨146, true, (350237/1000000)⟩⟩, ⟨.polynomial 59, [26, 60, 15], ⟨469, true, (82879/250000)⟩⟩, ⟨.polynomial 3, [84, 79, 83, 5, 53], ⟨56, true, (75987/500000)⟩⟩, ⟨.polynomial 60, [38, 4, 79, 5, 50], ⟨239, true, (41547/250000)⟩⟩, ⟨.polynomial 61, [77, 74, 6, 75, 47], ⟨246, true, (709/4000)⟩⟩, ⟨.polynomial 7, [81, 5, 79, 72, 44], ⟨235, true, (195193/1000000)⟩⟩, ⟨.polynomial 62, [13, 66, 86, 74, 16], ⟨48, true, (8533/62500)⟩⟩]
def state10 : List Endpoint := [⟨48, true, (8533/62500)⟩, ⟨235, true, (195193/1000000)⟩, ⟨246, true, (709/4000)⟩, ⟨239, true, (41547/250000)⟩, ⟨56, true, (75987/500000)⟩, ⟨469, true, (82879/250000)⟩, ⟨146, true, (350237/1000000)⟩, ⟨358, true, (82681/250000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.polynomial 63, [80, 32, 2, 68, 24], ⟨247, true, (30101/200000)⟩⟩, ⟨.polynomial 10, [90, 65, 11, 74, 48], ⟨57, true, (161777/1000000)⟩⟩, ⟨.polynomial 12, [38, 67, 76, 71, 47], ⟨359, true, (65689/500000)⟩⟩, ⟨.polynomial 14, [83, 68, 11, 75, 55], ⟨149, true, (136589/1000000)⟩⟩, ⟨.polynomial 64, [82, 9, 81, 10, 37], ⟨169, true, (164259/1000000)⟩⟩, ⟨.polynomial 65, [14, 70, 13, 74, 49], ⟨259, true, (65047/500000)⟩⟩, ⟨.polynomial 19, [79, 17, 26, 20, 3, 93, 63], ⟨379, true, (121667/1000000)⟩⟩, ⟨.polynomial 21, [81, 6, 48, 49, 80, 87, 62], ⟨137, true, (4249/20000)⟩⟩]
def state11 : List Endpoint := [⟨137, true, (4249/20000)⟩, ⟨379, true, (121667/1000000)⟩, ⟨259, true, (65047/500000)⟩, ⟨169, true, (164259/1000000)⟩, ⟨149, true, (136589/1000000)⟩, ⟨359, true, (65689/500000)⟩, ⟨57, true, (161777/1000000)⟩, ⟨247, true, (30101/200000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.polynomial 66, [36, 99, 92, 88, 8, 86, 59], ⟨46, true, (51763/500000)⟩⟩, ⟨.polynomial 67, [0, 17, 14, 100, 20, 87, 63], ⟨69, true, (11311/100000)⟩⟩, ⟨.polynomial 23, [17, 100, 20, 92, 22, 89, 69], ⟨268, true, (14669/125000)⟩⟩, ⟨.polynomial 24, [48, 84, 79, 100, 98, 85, 60], ⟨17, true, (46369/200000)⟩⟩, ⟨.polynomial 25, [99, 19, 79, 101, 12, 85, 61], ⟨78, true, (82763/500000)⟩⟩, ⟨.polynomial 27, [19, 86, 45, 87, 81, 43, 62], ⟨167, true, (176907/1000000)⟩⟩, ⟨.polynomial 29, [103, 81, 21, 101, 26, 85, 70], ⟨347, true, (65869/500000)⟩⟩, ⟨.polynomial 68, [95, 35, 11, 53, 23, 86, 68], ⟨157, true, (32499/250000)⟩⟩]
def state12 : List Endpoint := [⟨157, true, (32499/250000)⟩, ⟨347, true, (65869/500000)⟩, ⟨167, true, (176907/1000000)⟩, ⟨78, true, (82763/500000)⟩, ⟨17, true, (46369/200000)⟩, ⟨268, true, (14669/125000)⟩, ⟨69, true, (11311/100000)⟩, ⟨46, true, (51763/500000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.polynomial 32, [58, 11, 92, 93, 99, 21, 70], ⟨369, true, (2758/15625)⟩⟩, ⟨.polynomial 37, [105, 7, 0], ⟨39, true, (191311/500000)⟩⟩, ⟨.polynomial 38, [105, 6, 86], ⟨14, true, (83569/200000)⟩⟩, ⟨.polynomial 40, [17, 6, 83], ⟨58, true, (420303/1000000)⟩⟩, ⟨.polynomial 41, [19, 55, 86], ⟨249, true, (392699/1000000)⟩⟩, ⟨.polynomial 43, [99, 98, 16], ⟨129, true, (350259/1000000)⟩⟩, ⟨.polynomial 44, [7, 95, 93], ⟨345, true, (158869/500000)⟩⟩, ⟨.polynomial 45, [8, 16, 89], ⟨349, true, (69281/200000)⟩⟩]
def state13 : List Endpoint := [⟨349, true, (69281/200000)⟩, ⟨345, true, (158869/500000)⟩, ⟨129, true, (350259/1000000)⟩, ⟨249, true, (392699/1000000)⟩, ⟨58, true, (420303/1000000)⟩, ⟨14, true, (83569/200000)⟩, ⟨39, true, (191311/500000)⟩, ⟨369, true, (2758/15625)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def steps14 : List Step := [⟨.polynomial 47, [92, 56, 10], ⟨146, true, (184149/500000)⟩⟩, ⟨.polynomial 49, [6, 82], ⟨15, true, (68007/500000)⟩⟩, ⟨.polynomial 69, [3], ⟨135, false, (341131/500000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 3,8, false⟩, [89, 106, 31, 117, 39, 108, 34], ⟨368, true, (160373/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [89, 17, 112, 118, 115, 27, 95], ⟨467, true, (51849/500000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,5, false⟩, [89, 106, 19, 119, 118, 30, 26], ⟨356, true, (103331/500000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,7, false⟩, [90, 107, 20, 120, 43, 46, 23], ⟨367, true, (77829/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 4,8, true⟩, [90, 1, 35, 119, 31, 106, 101], ⟨468, true, (103637/1000000)⟩⟩]
def state14 : List Endpoint := [⟨468, true, (103637/1000000)⟩, ⟨367, true, (77829/500000)⟩, ⟨356, true, (103331/500000)⟩, ⟨467, true, (51849/500000)⟩, ⟨368, true, (160373/1000000)⟩, ⟨135, false, (341131/500000)⟩, ⟨15, true, (68007/500000)⟩, ⟨146, true, (184149/500000)⟩] ++ state13
theorem checked14 : replayWithCorners facts clauses state13 steps14 = some state14 := by
  decide +kernel

def kept15 : List Endpoint := [⟨468, true, (103637/1000000)⟩, ⟨367, true, (77829/500000)⟩, ⟨356, true, (103331/500000)⟩, ⟨467, true, (51849/500000)⟩, ⟨368, true, (160373/1000000)⟩, ⟨135, false, (341131/500000)⟩, ⟨15, true, (68007/500000)⟩, ⟨146, true, (184149/500000)⟩, ⟨349, true, (69281/200000)⟩, ⟨345, true, (158869/500000)⟩, ⟨129, true, (350259/1000000)⟩, ⟨249, true, (392699/1000000)⟩, ⟨58, true, (420303/1000000)⟩, ⟨14, true, (83569/200000)⟩, ⟨39, true, (191311/500000)⟩, ⟨369, true, (2758/15625)⟩, ⟨157, true, (32499/250000)⟩, ⟨347, true, (65869/500000)⟩, ⟨167, true, (176907/1000000)⟩, ⟨78, true, (82763/500000)⟩, ⟨46, true, (51763/500000)⟩, ⟨137, true, (4249/20000)⟩, ⟨259, true, (65047/500000)⟩, ⟨169, true, (164259/1000000)⟩, ⟨149, true, (136589/1000000)⟩, ⟨359, true, (65689/500000)⟩, ⟨57, true, (161777/1000000)⟩, ⟨246, true, (709/4000)⟩, ⟨239, true, (41547/250000)⟩, ⟨469, true, (82879/250000)⟩, ⟨358, true, (82681/250000)⟩, ⟨49, true, (364019/1000000)⟩, ⟨38, true, (333109/1000000)⟩, ⟨37, false, (640709/1000000)⟩, ⟨246, false, (192997/500000)⟩, ⟨234, true, (54257/500000)⟩, ⟨378, false, (331479/1000000)⟩, ⟨149, false, (1755576091/3437500000)⟩, ⟨145, false, (2696185227/5000000000)⟩, ⟨138, false, (69/100)⟩, ⟨358, false, (7115326219/13750000000)⟩, ⟨134, false, (857432085479/1000000000000)⟩, ⟨345, false, (5416969859/10000000000)⟩, ⟨129, false, (97858604699/171875000000)⟩, ⟨128, false, (573297750043/687500000000)⟩, ⟨125, false, (12571664809/15625000000)⟩, ⟨249, false, (437317/500000)⟩, ⟨124, false, (433874069129/500000000000)⟩, ⟨58, false, (163881390267/200000000000)⟩, ⟨45, false, (69/100)⟩, ⟨35, false, (33827/40000)⟩, ⟨29, false, (6021394476839/11000000000000)⟩, ⟨28, false, (5498445916439/11000000000000)⟩, ⟨24, false, (80287456453/125000000000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (28060992641/200000000000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (7125625981/15625000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (2303814773/5000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨59, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (124222057629/250000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked15 : references state14 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 23, 24, 26, 27, 28, 29, 30, 34, 35, 37, 39, 43, 44, 51, 65, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 88, 89, 91, 92, 93, 95, 96, 97, 98, 99, 100, 101, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124] = some kept15 := by decide +kernel

def steps15 : List Step := [⟨.barycentric ⟨(0,4,5), 7, 3,8, false⟩, [49, 60, 26, 76, 32, 64, 30], ⟨378, true, (157403/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 5,9, false⟩, [48, 8, 68, 28, 23, 60, 56], ⟨569, true, (108743/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 2,4, false⟩, [45, 25, 68, 69, 71, 13], ⟨246, true, (177503/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 3,4, false⟩, [46, 26, 69, 70, 38, 68, 11], ⟨346, true, (51227/250000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 4,1, true⟩, [47, 27, 70, 71, 51, 28], ⟨146, false, (561959/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 0,9, true⟩, [47, 65, 67, 22, 19, 36, 80], ⟨79, true, (47313/250000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,6, true⟩, [48, 66, 68, 23, 77, 3, 74], ⟨267, true, (107507/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,9, true⟩, [49, 67, 69, 24, 35, 18, 29], ⟨279, true, (1451/8000)⟩⟩]
def state15 : List Endpoint := [⟨279, true, (1451/8000)⟩, ⟨267, true, (107507/1000000)⟩, ⟨79, true, (47313/250000)⟩, ⟨146, false, (561959/1000000)⟩, ⟨346, true, (51227/250000)⟩, ⟨246, true, (177503/1000000)⟩, ⟨569, true, (108743/1000000)⟩, ⟨378, true, (157403/1000000)⟩] ++ kept15
theorem checked15 : replayWithCorners facts clauses kept15 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.barycentric ⟨(3,4,5), 7, 6,9, true⟩, [50, 68, 70, 25, 23, 37, 6], ⟨679, true, (4957/31250)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,9, false⟩, [50, 67, 30, 26, 34, 68, 64], ⟨579, true, (48581/500000)⟩⟩, ⟨.barycentric ⟨(3,8,5), 7, 0,5, true⟩, [50, 64, 9, 72, 88, 22], ⟨57, true, (32967/200000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 2,3, false⟩, [6, 29, 14, 69, 46, 83, 82], ⟨237, true, (66103/500000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 2,4, false⟩, [7, 30, 15, 70, 81, 9], ⟨247, true, (78719/500000)⟩⟩, ⟨.polynomial 51, [90, 33, 9], ⟨34, true, (200717/500000)⟩⟩, ⟨.polynomial 52, [91, 88, 15], ⟨37, true, (170829/500000)⟩⟩, ⟨.polynomial 53, [92, 88, 19], ⟨38, true, (346373/1000000)⟩⟩]
def state16 : List Endpoint := [⟨38, true, (346373/1000000)⟩, ⟨37, true, (170829/500000)⟩, ⟨34, true, (200717/500000)⟩, ⟨247, true, (78719/500000)⟩, ⟨237, true, (66103/500000)⟩, ⟨57, true, (32967/200000)⟩, ⟨579, true, (48581/500000)⟩, ⟨679, true, (4957/31250)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.polynomial 54, [92, 10, 72], ⟨49, true, (93813/250000)⟩⟩, ⟨.polynomial 55, [6, 36, 71], ⟨58, true, (423361/1000000)⟩⟩, ⟨.polynomial 56, [5, 10, 74], ⟨249, true, (431813/1000000)⟩⟩, ⟨.polynomial 2, [81, 18, 73], ⟨358, true, (343403/1000000)⟩⟩, ⟨.polynomial 58, [78, 23, 38], ⟨146, true, (74721/200000)⟩⟩, ⟨.polynomial 59, [24, 77, 12], ⟨469, true, (177661/500000)⟩⟩, ⟨.polynomial 60, [57, 32, 94, 3, 69], ⟨239, true, (91319/500000)⟩⟩, ⟨.polynomial 61, [92, 89, 4, 90, 66], ⟨246, true, (45973/250000)⟩⟩]
def state17 : List Endpoint := [⟨246, true, (45973/250000)⟩, ⟨239, true, (91319/500000)⟩, ⟨469, true, (177661/500000)⟩, ⟨146, true, (74721/200000)⟩, ⟨358, true, (343403/1000000)⟩, ⟨249, true, (431813/1000000)⟩, ⟨58, true, (423361/1000000)⟩, ⟨49, true, (93813/250000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def steps18 : List Step := [⟨.polynomial 7, [96, 4, 94, 87, 63], ⟨235, true, (626/3125)⟩⟩, ⟨.polynomial 63, [94, 28, 1, 83, 20], ⟨247, true, (4953/31250)⟩⟩, ⟨.polynomial 70, [104, 81, 32, 51, 31], ⟨59, true, (46961/500000)⟩⟩, ⟨.polynomial 10, [105, 81, 9, 89, 67], ⟨57, true, (33077/200000)⟩⟩, ⟨.polynomial 12, [37, 83, 91, 87, 66], ⟨359, true, (2669/20000)⟩⟩, ⟨.polynomial 14, [98, 84, 39, 90, 74], ⟨149, true, (8831/62500)⟩⟩, ⟨.polynomial 64, [97, 8, 96, 9, 64], ⟨169, true, (281/1600)⟩⟩, ⟨.polynomial 17, [15, 88, 50, 95, 67], ⟨48, true, (71809/500000)⟩⟩]
def state18 : List Endpoint := [⟨48, true, (71809/500000)⟩, ⟨169, true, (281/1600)⟩, ⟨149, true, (8831/62500)⟩, ⟨359, true, (2669/20000)⟩, ⟨57, true, (33077/200000)⟩, ⟨59, true, (46961/500000)⟩, ⟨247, true, (4953/31250)⟩, ⟨235, true, (626/3125)⟩] ++ state17
theorem checked18 : replayWithCorners facts clauses state17 steps18 = some state18 := by
  decide +kernel

def kept19 : List Endpoint := [⟨48, true, (71809/500000)⟩, ⟨169, true, (281/1600)⟩, ⟨149, true, (8831/62500)⟩, ⟨359, true, (2669/20000)⟩, ⟨57, true, (33077/200000)⟩, ⟨59, true, (46961/500000)⟩, ⟨247, true, (4953/31250)⟩, ⟨235, true, (626/3125)⟩, ⟨246, true, (45973/250000)⟩, ⟨239, true, (91319/500000)⟩, ⟨469, true, (177661/500000)⟩, ⟨146, true, (74721/200000)⟩, ⟨358, true, (343403/1000000)⟩, ⟨249, true, (431813/1000000)⟩, ⟨58, true, (423361/1000000)⟩, ⟨49, true, (93813/250000)⟩, ⟨38, true, (346373/1000000)⟩, ⟨37, true, (170829/500000)⟩, ⟨34, true, (200717/500000)⟩, ⟨237, true, (66103/500000)⟩, ⟨579, true, (48581/500000)⟩, ⟨279, true, (1451/8000)⟩, ⟨267, true, (107507/1000000)⟩, ⟨468, true, (103637/1000000)⟩, ⟨356, true, (103331/500000)⟩, ⟨467, true, (51849/500000)⟩, ⟨129, true, (350259/1000000)⟩, ⟨14, true, (83569/200000)⟩, ⟨157, true, (32499/250000)⟩, ⟨37, false, (640709/1000000)⟩, ⟨246, false, (192997/500000)⟩, ⟨234, true, (54257/500000)⟩, ⟨378, false, (331479/1000000)⟩, ⟨149, false, (1755576091/3437500000)⟩, ⟨145, false, (2696185227/5000000000)⟩, ⟨138, false, (69/100)⟩, ⟨358, false, (7115326219/13750000000)⟩, ⟨134, false, (857432085479/1000000000000)⟩, ⟨345, false, (5416969859/10000000000)⟩, ⟨129, false, (97858604699/171875000000)⟩, ⟨128, false, (573297750043/687500000000)⟩, ⟨125, false, (12571664809/15625000000)⟩, ⟨249, false, (437317/500000)⟩, ⟨124, false, (433874069129/500000000000)⟩, ⟨58, false, (163881390267/200000000000)⟩, ⟨45, false, (69/100)⟩, ⟨35, false, (33827/40000)⟩, ⟨29, false, (6021394476839/11000000000000)⟩, ⟨28, false, (5498445916439/11000000000000)⟩, ⟨24, false, (80287456453/125000000000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (28060992641/200000000000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (7125625981/15625000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (2303814773/5000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (124222057629/250000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked19 : references state18 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 20, 22, 24, 25, 32, 34, 35, 42, 45, 48, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 108, 109, 110, 111, 112, 113] = some kept19 := by decide +kernel

def steps19 : List Step := [⟨.polynomial 65, [13, 51, 26, 55, 33], ⟨259, true, (71207/500000)⟩⟩, ⟨.polynomial 19, [59, 16, 21, 19, 4, 72, 46], ⟨379, true, (125091/1000000)⟩⟩, ⟨.polynomial 66, [25, 77, 71, 67, 2, 65, 42], ⟨46, true, (52487/500000)⟩⟩, ⟨.polynomial 67, [0, 29, 13, 78, 18, 66, 46], ⟨69, true, (12067/100000)⟩⟩, ⟨.polynomial 23, [16, 78, 18, 71, 20, 68, 50], ⟨268, true, (122413/1000000)⟩⟩, ⟨.polynomial 24, [32, 63, 59, 78, 76, 64, 43], ⟨17, true, (117669/500000)⟩⟩, ⟨.polynomial 25, [77, 18, 59, 79, 6, 64, 44], ⟨78, true, (4223/25000)⟩⟩, ⟨.polynomial 27, [18, 65, 32, 66, 61, 31, 45], ⟨167, true, (93461/500000)⟩⟩]
def state19 : List Endpoint := [⟨167, true, (93461/500000)⟩, ⟨78, true, (4223/25000)⟩, ⟨17, true, (117669/500000)⟩, ⟨268, true, (122413/1000000)⟩, ⟨69, true, (12067/100000)⟩, ⟨46, true, (52487/500000)⟩, ⟨379, true, (125091/1000000)⟩, ⟨259, true, (71207/500000)⟩] ++ kept19
theorem checked19 : replayWithCorners facts clauses kept19 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.polynomial 29, [81, 61, 20, 79, 24, 64, 52], ⟨347, true, (67341/500000)⟩⟩, ⟨.polynomial 30, [40, 37, 74, 67, 77, 65, 46], ⟨257, true, (60993/500000)⟩⟩, ⟨.polynomial 68, [75, 30, 12, 0, 36, 66, 52], ⟨157, true, (26809/200000)⟩⟩, ⟨.polynomial 32, [42, 12, 72, 73, 79, 21, 54], ⟨369, true, (185587/1000000)⟩⟩, ⟨.polynomial 37, [84, 8, 0], ⟨39, true, (399257/1000000)⟩⟩, ⟨.polynomial 38, [84, 7, 67], ⟨14, true, (210669/500000)⟩⟩, ⟨.polynomial 40, [18, 7, 64], ⟨58, true, (85461/200000)⟩⟩, ⟨.polynomial 41, [21, 36, 67], ⟨249, true, (432871/1000000)⟩⟩]
def state20 : List Endpoint := [⟨249, true, (432871/1000000)⟩, ⟨58, true, (85461/200000)⟩, ⟨14, true, (210669/500000)⟩, ⟨39, true, (399257/1000000)⟩, ⟨369, true, (185587/1000000)⟩, ⟨157, true, (26809/200000)⟩, ⟨257, true, (60993/500000)⟩, ⟨347, true, (67341/500000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.polynomial 42, [79, 38, 8], ⟨127, true, (387429/1000000)⟩⟩, ⟨.polynomial 43, [80, 79, 18], ⟨129, true, (2893/8000)⟩⟩, ⟨.polynomial 44, [9, 76, 74], ⟨345, true, (160341/500000)⟩⟩, ⟨.polynomial 45, [10, 17, 71], ⟨349, true, (352773/1000000)⟩⟩, ⟨.polynomial 47, [74, 45, 12], ⟨146, true, (19181/50000)⟩⟩, ⟨.polynomial 49, [7, 66], ⟨15, true, (137151/1000000)⟩⟩, ⟨.polynomial 69, [3], ⟨135, false, (339659/500000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 3,8, false⟩, [72, 31, 20, 97, 39, 89, 83], ⟨368, true, (165541/1000000)⟩⟩]
def state21 : List Endpoint := [⟨368, true, (165541/1000000)⟩, ⟨135, false, (339659/500000)⟩, ⟨15, true, (137151/1000000)⟩, ⟨146, true, (19181/50000)⟩, ⟨349, true, (352773/1000000)⟩, ⟨345, true, (160341/500000)⟩, ⟨129, true, (2893/8000)⟩, ⟨127, true, (387429/1000000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def steps22 : List Step := [⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [72, 19, 93, 98, 95, 30, 77], ⟨467, true, (21037/200000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,5, false⟩, [72, 87, 21, 99, 98, 32, 28], ⟨356, true, (209937/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,7, false⟩, [73, 88, 22, 100, 43, 45, 24], ⟨367, true, (40863/250000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 4,8, true⟩, [56, 0, 97, 99, 27, 87, 80], ⟨468, true, (105913/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 3,8, false⟩, [73, 84, 32, 99, 44, 88, 40], ⟨378, true, (1609/10000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 5,9, false⟩, [72, 8, 92, 37, 28, 84, 80], ⟨569, true, (22969/200000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 5,9, false⟩, [73, 84, 13, 36, 29, 85, 81], ⟨579, true, (19659/200000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 2,4, false⟩, [70, 32, 93, 94, 96, 15], ⟨246, true, (2876/15625)⟩⟩]
def state22 : List Endpoint := [⟨246, true, (2876/15625)⟩, ⟨579, true, (19659/200000)⟩, ⟨569, true, (22969/200000)⟩, ⟨378, true, (1609/10000)⟩, ⟨468, true, (105913/1000000)⟩, ⟨367, true, (40863/250000)⟩, ⟨356, true, (209937/1000000)⟩, ⟨467, true, (21037/200000)⟩] ++ state21
theorem checked22 : replayWithCorners facts clauses state21 steps22 = some state22 := by
  decide +kernel

def steps23 : List Step := [⟨.barycentric ⟨(2,9,1), 6, 3,4, false⟩, [71, 33, 94, 95, 63, 93, 12], ⟨346, true, (51487/250000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 4,1, true⟩, [72, 34, 95, 96, 76, 35], ⟨146, false, (561191/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 0,9, true⟩, [72, 90, 92, 25, 21, 49, 39], ⟨79, true, (97321/500000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,6, true⟩, [73, 91, 93, 26, 102, 3, 99], ⟨267, true, (54317/500000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,9, true⟩, [74, 92, 94, 27, 45, 20, 35], ⟨279, true, (99593/500000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 6,9, true⟩, [75, 93, 95, 28, 25, 47, 7], ⟨679, true, (6731/40000)⟩⟩, ⟨.barycentric ⟨(3,8,5), 7, 0,5, true⟩, [74, 88, 9, 96, 111, 23], ⟨57, true, (166093/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 2,3, false⟩, [5, 31, 14, 93, 70, 107, 106], ⟨237, true, (133029/1000000)⟩⟩]
def state23 : List Endpoint := [⟨237, true, (133029/1000000)⟩, ⟨57, true, (166093/1000000)⟩, ⟨679, true, (6731/40000)⟩, ⟨279, true, (99593/500000)⟩, ⟨267, true, (54317/500000)⟩, ⟨79, true, (97321/500000)⟩, ⟨146, false, (561191/1000000)⟩, ⟨346, true, (51487/250000)⟩] ++ state22
theorem checked23 : replayWithCorners facts clauses state22 steps23 = some state23 := by
  decide +kernel

def kept24 : List Endpoint := [⟨237, true, (133029/1000000)⟩, ⟨57, true, (166093/1000000)⟩, ⟨679, true, (6731/40000)⟩, ⟨279, true, (99593/500000)⟩, ⟨267, true, (54317/500000)⟩, ⟨79, true, (97321/500000)⟩, ⟨146, false, (561191/1000000)⟩, ⟨346, true, (51487/250000)⟩, ⟨246, true, (2876/15625)⟩, ⟨579, true, (19659/200000)⟩, ⟨378, true, (1609/10000)⟩, ⟨468, true, (105913/1000000)⟩, ⟨367, true, (40863/250000)⟩, ⟨356, true, (209937/1000000)⟩, ⟨467, true, (21037/200000)⟩, ⟨368, true, (165541/1000000)⟩, ⟨135, false, (339659/500000)⟩, ⟨15, true, (137151/1000000)⟩, ⟨345, true, (160341/500000)⟩, ⟨129, true, (2893/8000)⟩, ⟨14, true, (210669/500000)⟩, ⟨157, true, (26809/200000)⟩, ⟨257, true, (60993/500000)⟩, ⟨167, true, (93461/500000)⟩, ⟨78, true, (4223/25000)⟩, ⟨46, true, (52487/500000)⟩, ⟨359, true, (2669/20000)⟩, ⟨37, false, (640709/1000000)⟩, ⟨246, false, (192997/500000)⟩, ⟨234, true, (54257/500000)⟩, ⟨378, false, (331479/1000000)⟩, ⟨149, false, (1755576091/3437500000)⟩, ⟨145, false, (2696185227/5000000000)⟩, ⟨138, false, (69/100)⟩, ⟨358, false, (7115326219/13750000000)⟩, ⟨134, false, (857432085479/1000000000000)⟩, ⟨345, false, (5416969859/10000000000)⟩, ⟨129, false, (97858604699/171875000000)⟩, ⟨128, false, (573297750043/687500000000)⟩, ⟨125, false, (12571664809/15625000000)⟩, ⟨249, false, (437317/500000)⟩, ⟨124, false, (433874069129/500000000000)⟩, ⟨58, false, (163881390267/200000000000)⟩, ⟨45, false, (69/100)⟩, ⟨35, false, (33827/40000)⟩, ⟨29, false, (6021394476839/11000000000000)⟩, ⟨28, false, (5498445916439/11000000000000)⟩, ⟨24, false, (80287456453/125000000000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (28060992641/200000000000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (7125625981/15625000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (2303814773/5000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (124222057629/250000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked24 : references state23 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 14, 15, 16, 17, 18, 21, 22, 26, 29, 30, 32, 33, 37, 43, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116] = some kept24 := by decide +kernel

def steps24 : List Step := [⟨.barycentric ⟨(4,1,6), 7, 2,4, false⟩, [6, 23, 14, 52, 63, 8], ⟨247, true, (8029/50000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 2,9, false⟩, [7, 24, 15, 53, 41, 20, 61], ⟨279, false, (96513/200000)⟩⟩, ⟨.polynomial 51, [72, 27, 9], ⟨34, true, (201961/500000)⟩⟩, ⟨.polynomial 52, [73, 71, 15], ⟨37, true, (87363/250000)⟩⟩, ⟨.polynomial 53, [74, 71, 19], ⟨38, true, (351541/1000000)⟩⟩, ⟨.polynomial 54, [74, 10, 55], ⟨49, true, (190321/500000)⟩⟩, ⟨.polynomial 55, [7, 30, 54], ⟨58, true, (428013/1000000)⟩⟩, ⟨.polynomial 56, [6, 10, 57], ⟨249, true, (226383/500000)⟩⟩]
def state24 : List Endpoint := [⟨249, true, (226383/500000)⟩, ⟨58, true, (428013/1000000)⟩, ⟨49, true, (190321/500000)⟩, ⟨38, true, (351541/1000000)⟩, ⟨37, true, (87363/250000)⟩, ⟨34, true, (201961/500000)⟩, ⟨279, false, (96513/200000)⟩, ⟨247, true, (8029/50000)⟩] ++ kept24
theorem checked24 : replayWithCorners facts clauses kept24 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.polynomial 71, [69, 12, 31], ⟨127, true, (97139/250000)⟩⟩, ⟨.polynomial 2, [65, 19, 57], ⟨358, true, (3469/10000)⟩⟩, ⟨.polynomial 58, [62, 24, 33], ⟨146, true, (385107/1000000)⟩⟩, ⟨.polynomial 59, [25, 61, 13], ⟨469, true, (18323/50000)⟩⟩, ⟨.polynomial 60, [41, 31, 78, 4, 53], ⟨239, true, (47699/250000)⟩⟩, ⟨.polynomial 61, [76, 73, 5, 74, 50], ⟨246, true, (93657/500000)⟩⟩, ⟨.polynomial 7, [80, 4, 78, 71, 47], ⟨235, true, (100867/500000)⟩⟩, ⟨.polynomial 63, [78, 29, 1, 67, 21], ⟨247, true, (161119/1000000)⟩⟩]
def state25 : List Endpoint := [⟨247, true, (161119/1000000)⟩, ⟨235, true, (100867/500000)⟩, ⟨246, true, (93657/500000)⟩, ⟨239, true, (47699/250000)⟩, ⟨469, true, (18323/50000)⟩, ⟨146, true, (385107/1000000)⟩, ⟨358, true, (3469/10000)⟩, ⟨127, true, (97139/250000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def steps26 : List Step := [⟨.polynomial 70, [87, 65, 33, 42, 32], ⟨59, true, (94967/1000000)⟩⟩, ⟨.polynomial 10, [88, 65, 10, 73, 51], ⟨57, true, (166221/1000000)⟩⟩, ⟨.polynomial 12, [36, 67, 75, 71, 50], ⟨359, true, (66979/500000)⟩⟩, ⟨.polynomial 14, [82, 68, 38, 74, 58], ⟨149, true, (71639/500000)⟩⟩, ⟨.polynomial 64, [81, 8, 80, 9, 48], ⟨169, true, (181079/1000000)⟩⟩, ⟨.polynomial 17, [16, 72, 45, 79, 51], ⟨48, true, (7301/50000)⟩⟩, ⟨.polynomial 65, [14, 71, 41, 75, 53], ⟨259, true, (148299/1000000)⟩⟩, ⟨.polynomial 19, [79, 17, 32, 20, 4, 92, 66], ⟨379, true, (1269/10000)⟩⟩]
def state26 : List Endpoint := [⟨379, true, (1269/10000)⟩, ⟨259, true, (148299/1000000)⟩, ⟨48, true, (7301/50000)⟩, ⟨169, true, (181079/1000000)⟩, ⟨149, true, (71639/500000)⟩, ⟨359, true, (66979/500000)⟩, ⟨57, true, (166221/1000000)⟩, ⟨59, true, (94967/1000000)⟩] ++ state25
theorem checked26 : replayWithCorners facts clauses state25 steps26 = some state26 := by
  decide +kernel

def steps27 : List Step := [⟨.polynomial 66, [35, 97, 91, 87, 2, 85, 62], ⟨46, true, (21099/200000)⟩⟩, ⟨.polynomial 67, [0, 44, 13, 98, 19, 86, 66], ⟨69, true, (124033/1000000)⟩⟩, ⟨.polynomial 23, [16, 98, 19, 91, 21, 88, 70], ⟨268, true, (123877/1000000)⟩⟩, ⟨.polynomial 72, [76, 11, 7, 49, 80, 18, 25], ⟨145, true, (17769/125000)⟩⟩, ⟨.polynomial 24, [48, 84, 80, 99, 97, 85, 64], ⟨17, true, (235937/1000000)⟩⟩, ⟨.polynomial 25, [98, 19, 80, 100, 7, 85, 65], ⟨78, true, (42483/250000)⟩⟩, ⟨.polynomial 27, [19, 86, 44, 87, 82, 43, 66], ⟨167, true, (190711/1000000)⟩⟩, ⟨.polynomial 29, [102, 82, 21, 100, 26, 85, 73], ⟨347, true, (27133/200000)⟩⟩]
def state27 : List Endpoint := [⟨347, true, (27133/200000)⟩, ⟨167, true, (190711/1000000)⟩, ⟨78, true, (42483/250000)⟩, ⟨17, true, (235937/1000000)⟩, ⟨145, true, (17769/125000)⟩, ⟨268, true, (123877/1000000)⟩, ⟨69, true, (124033/1000000)⟩, ⟨46, true, (21099/200000)⟩] ++ state26
theorem checked27 : replayWithCorners facts clauses state26 steps27 = some state27 := by
  decide +kernel

def steps28 : List Step := [⟨.polynomial 30, [61, 53, 95, 88, 98, 86, 67], ⟨257, true, (122499/1000000)⟩⟩, ⟨.polynomial 68, [96, 42, 13, 0, 52, 87, 73], ⟨157, true, (136513/1000000)⟩⟩, ⟨.polynomial 32, [63, 13, 93, 94, 100, 22, 75], ⟨369, true, (189851/1000000)⟩⟩, ⟨.polynomial 37, [105, 9, 0], ⟨39, true, (101721/250000)⟩⟩, ⟨.polynomial 38, [105, 7, 88], ⟨14, true, (421937/1000000)⟩⟩, ⟨.polynomial 40, [19, 7, 85], ⟨58, true, (429153/1000000)⟩⟩, ⟨.polynomial 41, [22, 41, 88], ⟨249, true, (90661/200000)⟩⟩, ⟨.polynomial 42, [100, 43, 8], ⟨127, true, (78469/200000)⟩⟩]
def state28 : List Endpoint := [⟨127, true, (78469/200000)⟩, ⟨249, true, (90661/200000)⟩, ⟨58, true, (429153/1000000)⟩, ⟨14, true, (421937/1000000)⟩, ⟨39, true, (101721/250000)⟩, ⟨369, true, (189851/1000000)⟩, ⟨157, true, (136513/1000000)⟩, ⟨257, true, (122499/1000000)⟩] ++ state27
theorem checked28 : replayWithCorners facts clauses state27 steps28 = some state28 := by
  decide +kernel

def kept29 : List Endpoint := [⟨127, true, (78469/200000)⟩, ⟨249, true, (90661/200000)⟩, ⟨58, true, (429153/1000000)⟩, ⟨14, true, (421937/1000000)⟩, ⟨39, true, (101721/250000)⟩, ⟨369, true, (189851/1000000)⟩, ⟨157, true, (136513/1000000)⟩, ⟨257, true, (122499/1000000)⟩, ⟨347, true, (27133/200000)⟩, ⟨167, true, (190711/1000000)⟩, ⟨78, true, (42483/250000)⟩, ⟨145, true, (17769/125000)⟩, ⟨268, true, (123877/1000000)⟩, ⟨69, true, (124033/1000000)⟩, ⟨46, true, (21099/200000)⟩, ⟨379, true, (1269/10000)⟩, ⟨259, true, (148299/1000000)⟩, ⟨48, true, (7301/50000)⟩, ⟨169, true, (181079/1000000)⟩, ⟨149, true, (71639/500000)⟩, ⟨359, true, (66979/500000)⟩, ⟨57, true, (166221/1000000)⟩, ⟨59, true, (94967/1000000)⟩, ⟨247, true, (161119/1000000)⟩, ⟨235, true, (100867/500000)⟩, ⟨246, true, (93657/500000)⟩, ⟨239, true, (47699/250000)⟩, ⟨469, true, (18323/50000)⟩, ⟨358, true, (3469/10000)⟩, ⟨49, true, (190321/500000)⟩, ⟨38, true, (351541/1000000)⟩, ⟨37, true, (87363/250000)⟩, ⟨237, true, (133029/1000000)⟩, ⟨467, true, (21037/200000)⟩, ⟨37, false, (640709/1000000)⟩, ⟨234, true, (54257/500000)⟩, ⟨378, false, (331479/1000000)⟩, ⟨149, false, (1755576091/3437500000)⟩, ⟨145, false, (2696185227/5000000000)⟩, ⟨138, false, (69/100)⟩, ⟨358, false, (7115326219/13750000000)⟩, ⟨134, false, (857432085479/1000000000000)⟩, ⟨345, false, (5416969859/10000000000)⟩, ⟨129, false, (97858604699/171875000000)⟩, ⟨128, false, (573297750043/687500000000)⟩, ⟨125, false, (12571664809/15625000000)⟩, ⟨249, false, (437317/500000)⟩, ⟨124, false, (433874069129/500000000000)⟩, ⟨58, false, (163881390267/200000000000)⟩, ⟨45, false, (69/100)⟩, ⟨35, false, (33827/40000)⟩, ⟨29, false, (6021394476839/11000000000000)⟩, ⟨28, false, (5498445916439/11000000000000)⟩, ⟨24, false, (80287456453/125000000000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (7125625981/15625000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (2303814773/5000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (124222057629/250000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked29 : references state28 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 30, 34, 35, 36, 40, 54, 67, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114] = some kept29 := by decide +kernel

def steps29 : List Step := [⟨.polynomial 43, [66, 65, 18], ⟨129, true, (367079/1000000)⟩⟩, ⟨.polynomial 44, [9, 62, 61], ⟨345, true, (64333/200000)⟩⟩, ⟨.polynomial 45, [10, 17, 58], ⟨349, true, (71113/200000)⟩⟩, ⟨.polynomial 47, [61, 36, 12], ⟨146, true, (12153/31250)⟩⟩, ⟨.polynomial 49, [7, 53], ⟨15, true, (68673/500000)⟩⟩, ⟨.polynomial 69, [3], ⟨135, false, (135667/200000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 3,8, false⟩, [59, 31, 20, 83, 36, 75, 69], ⟨368, true, (84199/500000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [59, 19, 79, 84, 81, 30, 64], ⟨467, true, (105673/1000000)⟩⟩]
def state29 : List Endpoint := [⟨467, true, (105673/1000000)⟩, ⟨368, true, (84199/500000)⟩, ⟨135, false, (135667/200000)⟩, ⟨15, true, (68673/500000)⟩, ⟨146, true, (12153/31250)⟩, ⟨349, true, (71113/200000)⟩, ⟨345, true, (64333/200000)⟩, ⟨129, true, (367079/1000000)⟩] ++ kept29
theorem checked29 : replayWithCorners facts clauses kept29 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.barycentric ⟨(0,2,9), 6, 3,5, false⟩, [59, 73, 21, 85, 84, 32, 28], ⟨356, true, (105487/500000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,7, false⟩, [60, 74, 22, 86, 40, 41, 24], ⟨367, true, (166099/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 4,8, true⟩, [44, 0, 83, 85, 27, 73, 67], ⟨468, true, (21349/200000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 3,8, false⟩, [60, 71, 32, 85, 41, 74, 39], ⟨378, true, (40517/250000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 2,4, true⟩, [59, 8, 78, 37, 59], ⟨246, false, (385853/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 5,9, false⟩, [60, 9, 79, 38, 29, 72, 68], ⟨569, true, (117783/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 5,9, false⟩, [61, 72, 14, 37, 30, 73, 69], ⟨579, true, (49463/500000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 2,4, false⟩, [58, 33, 80, 81, 83, 16], ⟨246, true, (93701/500000)⟩⟩]
def state30 : List Endpoint := [⟨246, true, (93701/500000)⟩, ⟨579, true, (49463/500000)⟩, ⟨569, true, (117783/1000000)⟩, ⟨246, false, (385853/1000000)⟩, ⟨378, true, (40517/250000)⟩, ⟨468, true, (21349/200000)⟩, ⟨367, true, (166099/1000000)⟩, ⟨356, true, (105487/500000)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

def steps31 : List Step := [⟨.barycentric ⟨(2,9,1), 6, 3,4, false⟩, [59, 34, 81, 82, 51, 80, 13], ⟨346, true, (51601/250000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 4,1, true⟩, [60, 35, 82, 83, 64, 36], ⟨146, false, (560867/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 0,9, true⟩, [60, 78, 79, 26, 22, 47, 40], ⟨79, true, (197563/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,6, true⟩, [61, 79, 80, 27, 89, 3, 86], ⟨267, true, (109207/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,9, true⟩, [62, 80, 81, 28, 46, 21, 36], ⟨279, true, (207959/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 6,9, true⟩, [63, 81, 82, 29, 26, 48, 7], ⟨679, true, (172849/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,5), 7, 0,5, true⟩, [62, 76, 10, 83, 98, 24], ⟨57, true, (6657/40000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 2,3, false⟩, [5, 32, 15, 81, 58, 94, 93], ⟨237, true, (133319/1000000)⟩⟩]
def state31 : List Endpoint := [⟨237, true, (133319/1000000)⟩, ⟨57, true, (6657/40000)⟩, ⟨679, true, (172849/1000000)⟩, ⟨279, true, (207959/1000000)⟩, ⟨267, true, (109207/1000000)⟩, ⟨79, true, (197563/1000000)⟩, ⟨146, false, (560867/1000000)⟩, ⟨346, true, (51601/250000)⟩] ++ state30
theorem checked31 : replayWithCorners facts clauses state30 steps31 = some state31 := by
  decide +kernel

def steps32 : List Step := [⟨.barycentric ⟨(4,1,6), 7, 2,4, false⟩, [6, 33, 16, 82, 92, 8], ⟨247, true, (16183/100000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 2,9, false⟩, [7, 34, 17, 83, 71, 24, 90], ⟨279, false, (96047/200000)⟩⟩, ⟨.polynomial 51, [101, 40, 9], ⟨34, true, (404899/1000000)⟩⟩, ⟨.polynomial 52, [102, 100, 17], ⟨37, true, (352099/1000000)⟩⟩, ⟨.polynomial 53, [103, 100, 21], ⟨38, true, (177199/500000)⟩⟩, ⟨.polynomial 54, [103, 10, 85], ⟨49, true, (383563/1000000)⟩⟩, ⟨.polynomial 55, [7, 40, 84], ⟨58, true, (429357/1000000)⟩⟩, ⟨.polynomial 56, [6, 10, 87], ⟨249, true, (462789/1000000)⟩⟩]
def state32 : List Endpoint := [⟨249, true, (462789/1000000)⟩, ⟨58, true, (429357/1000000)⟩, ⟨49, true, (383563/1000000)⟩, ⟨38, true, (177199/500000)⟩, ⟨37, true, (352099/1000000)⟩, ⟨34, true, (404899/1000000)⟩, ⟨279, false, (96047/200000)⟩, ⟨247, true, (16183/100000)⟩] ++ state31
theorem checked32 : replayWithCorners facts clauses state31 steps32 = some state32 := by
  decide +kernel

def kept33 : List Endpoint := [⟨249, true, (462789/1000000)⟩, ⟨58, true, (429357/1000000)⟩, ⟨49, true, (383563/1000000)⟩, ⟨38, true, (177199/500000)⟩, ⟨37, true, (352099/1000000)⟩, ⟨34, true, (404899/1000000)⟩, ⟨279, false, (96047/200000)⟩, ⟨237, true, (133319/1000000)⟩, ⟨679, true, (172849/1000000)⟩, ⟨279, true, (207959/1000000)⟩, ⟨267, true, (109207/1000000)⟩, ⟨146, false, (560867/1000000)⟩, ⟨579, true, (49463/500000)⟩, ⟨246, false, (385853/1000000)⟩, ⟨378, true, (40517/250000)⟩, ⟨468, true, (21349/200000)⟩, ⟨356, true, (105487/500000)⟩, ⟨467, true, (105673/1000000)⟩, ⟨135, false, (135667/200000)⟩, ⟨15, true, (68673/500000)⟩, ⟨345, true, (64333/200000)⟩, ⟨129, true, (367079/1000000)⟩, ⟨14, true, (421937/1000000)⟩, ⟨157, true, (136513/1000000)⟩, ⟨257, true, (122499/1000000)⟩, ⟨167, true, (190711/1000000)⟩, ⟨78, true, (42483/250000)⟩, ⟨145, true, (17769/125000)⟩, ⟨359, true, (66979/500000)⟩, ⟨37, false, (640709/1000000)⟩, ⟨234, true, (54257/500000)⟩, ⟨378, false, (331479/1000000)⟩, ⟨149, false, (1755576091/3437500000)⟩, ⟨145, false, (2696185227/5000000000)⟩, ⟨138, false, (69/100)⟩, ⟨358, false, (7115326219/13750000000)⟩, ⟨134, false, (857432085479/1000000000000)⟩, ⟨345, false, (5416969859/10000000000)⟩, ⟨129, false, (97858604699/171875000000)⟩, ⟨128, false, (573297750043/687500000000)⟩, ⟨125, false, (12571664809/15625000000)⟩, ⟨249, false, (437317/500000)⟩, ⟨124, false, (433874069129/500000000000)⟩, ⟨58, false, (163881390267/200000000000)⟩, ⟨45, false, (69/100)⟩, ⟨35, false, (33827/40000)⟩, ⟨29, false, (6021394476839/11000000000000)⟩, ⟨28, false, (5498445916439/11000000000000)⟩, ⟨24, false, (80287456453/125000000000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (7125625981/15625000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (2303814773/5000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (124222057629/250000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked33 : references state32 [0, 1, 2, 3, 4, 5, 6, 8, 10, 11, 12, 14, 17, 19, 20, 21, 23, 24, 26, 27, 30, 31, 35, 38, 39, 41, 42, 43, 52, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111] = some kept33 := by decide +kernel

def steps33 : List Step := [⟨.polynomial 71, [61, 10, 25], ⟨127, true, (196459/500000)⟩⟩, ⟨.polynomial 2, [57, 15, 50], ⟨358, true, (87017/250000)⟩⟩, ⟨.polynomial 58, [55, 19, 27], ⟨146, true, (48673/125000)⟩⟩, ⟨.polynomial 59, [20, 54, 11], ⟨469, true, (185761/500000)⟩⟩, ⟨.polynomial 60, [34, 25, 70, 4, 46], ⟨239, true, (1947/10000)⟩⟩, ⟨.polynomial 61, [68, 65, 5, 66, 43], ⟨246, true, (188951/1000000)⟩⟩, ⟨.polynomial 7, [72, 4, 70, 63, 40], ⟨235, true, (101103/500000)⟩⟩, ⟨.polynomial 63, [70, 24, 1, 60, 18], ⟨247, true, (162087/1000000)⟩⟩]
def state33 : List Endpoint := [⟨247, true, (162087/1000000)⟩, ⟨235, true, (101103/500000)⟩, ⟨246, true, (188951/1000000)⟩, ⟨239, true, (1947/10000)⟩, ⟨469, true, (185761/500000)⟩, ⟨146, true, (48673/125000)⟩, ⟨358, true, (87017/250000)⟩, ⟨127, true, (196459/500000)⟩] ++ kept33
theorem checked33 : replayWithCorners facts clauses kept33 steps33 = some state33 := by
  decide +kernel

def steps34 : List Step := [⟨.polynomial 70, [79, 58, 27, 36, 26], ⟨59, true, (47623/500000)⟩⟩, ⟨.polynomial 10, [80, 58, 10, 65, 44], ⟨57, true, (83231/500000)⟩⟩, ⟨.polynomial 12, [30, 60, 67, 64, 43], ⟨359, true, (134127/1000000)⟩⟩, ⟨.polynomial 14, [74, 61, 32, 38, 51], ⟨149, true, (9067/62500)⟩⟩, ⟨.polynomial 64, [73, 8, 72, 9, 25], ⟨169, true, (45849/250000)⟩⟩, ⟨.polynomial 17, [16, 65, 39, 71, 44], ⟨48, true, (73553/500000)⟩⟩, ⟨.polynomial 65, [14, 64, 35, 68, 46], ⟨259, true, (151117/1000000)⟩⟩, ⟨.polynomial 19, [71, 17, 27, 20, 4, 84, 59], ⟨379, true, (63913/500000)⟩⟩]
def state34 : List Endpoint := [⟨379, true, (63913/500000)⟩, ⟨259, true, (151117/1000000)⟩, ⟨48, true, (73553/500000)⟩, ⟨169, true, (45849/250000)⟩, ⟨149, true, (9067/62500)⟩, ⟨359, true, (134127/1000000)⟩, ⟨57, true, (83231/500000)⟩, ⟨59, true, (47623/500000)⟩] ++ state33
theorem checked34 : replayWithCorners facts clauses state33 steps34 = some state34 := by
  decide +kernel

def steps35 : List Step := [⟨.polynomial 66, [31, 89, 83, 79, 2, 77, 55], ⟨46, true, (105709/1000000)⟩⟩, ⟨.polynomial 67, [0, 38, 13, 90, 19, 78, 59], ⟨69, true, (62821/500000)⟩⟩, ⟨.polynomial 23, [16, 90, 19, 83, 21, 80, 63], ⟨268, true, (31117/250000)⟩⟩, ⟨.polynomial 72, [69, 11, 7, 43, 73, 18, 25], ⟨145, true, (36121/250000)⟩⟩, ⟨.polynomial 24, [42, 76, 73, 91, 89, 77, 57], ⟨17, true, (5901/25000)⟩⟩, ⟨.polynomial 25, [90, 19, 73, 92, 7, 77, 58], ⟨78, true, (170319/1000000)⟩⟩, ⟨.polynomial 27, [19, 78, 39, 79, 75, 38, 59], ⟨167, true, (96017/500000)⟩⟩, ⟨.polynomial 29, [94, 75, 21, 92, 26, 78, 66], ⟨347, true, (68061/500000)⟩⟩]
def state35 : List Endpoint := [⟨347, true, (68061/500000)⟩, ⟨167, true, (96017/500000)⟩, ⟨78, true, (170319/1000000)⟩, ⟨17, true, (5901/25000)⟩, ⟨145, true, (36121/250000)⟩, ⟨268, true, (31117/250000)⟩, ⟨69, true, (62821/500000)⟩, ⟨46, true, (105709/1000000)⟩] ++ state34
theorem checked35 : replayWithCorners facts clauses state34 steps35 = some state35 := by
  decide +kernel

def steps36 : List Step := [⟨.polynomial 30, [54, 47, 87, 80, 90, 79, 60], ⟨257, true, (122811/1000000)⟩⟩, ⟨.polynomial 68, [88, 37, 13, 0, 46, 80, 66], ⟨157, true, (137897/1000000)⟩⟩, ⟨.polynomial 32, [56, 13, 85, 86, 92, 22, 68], ⟨369, true, (23971/125000)⟩⟩, ⟨.polynomial 37, [97, 9, 0], ⟨39, true, (41041/100000)⟩⟩, ⟨.polynomial 38, [97, 7, 81], ⟨14, true, (10551/25000)⟩⟩, ⟨.polynomial 40, [19, 7, 78], ⟨58, true, (429781/1000000)⟩⟩, ⟨.polynomial 41, [22, 39, 81], ⟨249, true, (231523/500000)⟩⟩, ⟨.polynomial 42, [92, 41, 8], ⟨127, true, (394241/1000000)⟩⟩]
def state36 : List Endpoint := [⟨127, true, (394241/1000000)⟩, ⟨249, true, (231523/500000)⟩, ⟨58, true, (429781/1000000)⟩, ⟨14, true, (10551/25000)⟩, ⟨39, true, (41041/100000)⟩, ⟨369, true, (23971/125000)⟩, ⟨157, true, (137897/1000000)⟩, ⟨257, true, (122811/1000000)⟩] ++ state35
theorem checked36 : replayWithCorners facts clauses state35 steps36 = some state36 := by
  decide +kernel

def steps37 : List Step := [⟨.polynomial 43, [93, 92, 19], ⟨129, true, (92349/250000)⟩⟩, ⟨.polynomial 44, [9, 89, 88], ⟨345, true, (161061/500000)⟩⟩, ⟨.polynomial 45, [10, 18, 85], ⟨349, true, (89237/250000)⟩⟩, ⟨.polynomial 47, [88, 52, 12], ⟨146, true, (390707/1000000)⟩⟩, ⟨.polynomial 49, [7, 80], ⟨15, true, (137379/1000000)⟩⟩, ⟨.polynomial 73, [17], ⟨134, false, (213879/250000)⟩⟩, ⟨.polynomial 69, [4], ⟨135, false, (338939/500000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 3,8, false⟩, [87, 33, 22, 111, 42, 103, 97], ⟨368, true, (169897/1000000)⟩⟩]
def state37 : List Endpoint := [⟨368, true, (169897/1000000)⟩, ⟨135, false, (338939/500000)⟩, ⟨134, false, (213879/250000)⟩, ⟨15, true, (137379/1000000)⟩, ⟨146, true, (390707/1000000)⟩, ⟨349, true, (89237/250000)⟩, ⟨345, true, (161061/500000)⟩, ⟨129, true, (92349/250000)⟩] ++ state36
theorem checked37 : replayWithCorners facts clauses state36 steps37 = some state37 := by
  decide +kernel

def steps38 : List Step := [⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [87, 21, 107, 112, 109, 32, 92], ⟨467, true, (105853/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,5, false⟩, [87, 101, 23, 113, 112, 34, 30], ⟨356, true, (211383/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,7, false⟩, [88, 102, 24, 114, 46, 49, 26], ⟨367, true, (167189/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 4,8, true⟩, [72, 0, 111, 113, 29, 101, 95], ⟨468, true, (53559/500000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 3,8, false⟩, [88, 99, 34, 113, 47, 102, 42], ⟨378, true, (16261/100000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 2,4, true⟩, [87, 9, 106, 39, 87], ⟨246, false, (192021/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 5,9, false⟩, [88, 10, 107, 40, 31, 100, 96], ⟨569, true, (119167/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 5,9, false⟩, [89, 100, 15, 39, 32, 101, 97], ⟨579, true, (24807/250000)⟩⟩]
def state38 : List Endpoint := [⟨579, true, (24807/250000)⟩, ⟨569, true, (119167/1000000)⟩, ⟨246, false, (192021/500000)⟩, ⟨378, true, (16261/100000)⟩, ⟨468, true, (53559/500000)⟩, ⟨367, true, (167189/1000000)⟩, ⟨356, true, (211383/1000000)⟩, ⟨467, true, (105853/1000000)⟩] ++ state37
theorem checked38 : replayWithCorners facts clauses state37 steps38 = some state38 := by
  decide +kernel

def kept39 : List Endpoint := [⟨579, true, (24807/250000)⟩, ⟨569, true, (119167/1000000)⟩, ⟨246, false, (192021/500000)⟩, ⟨378, true, (16261/100000)⟩, ⟨468, true, (53559/500000)⟩, ⟨367, true, (167189/1000000)⟩, ⟨356, true, (211383/1000000)⟩, ⟨467, true, (105853/1000000)⟩, ⟨368, true, (169897/1000000)⟩, ⟨135, false, (338939/500000)⟩, ⟨134, false, (213879/250000)⟩, ⟨15, true, (137379/1000000)⟩, ⟨349, true, (89237/250000)⟩, ⟨345, true, (161061/500000)⟩, ⟨129, true, (92349/250000)⟩, ⟨249, true, (231523/500000)⟩, ⟨58, true, (429781/1000000)⟩, ⟨14, true, (10551/25000)⟩, ⟨39, true, (41041/100000)⟩, ⟨369, true, (23971/125000)⟩, ⟨157, true, (137897/1000000)⟩, ⟨257, true, (122811/1000000)⟩, ⟨347, true, (68061/500000)⟩, ⟨167, true, (96017/500000)⟩, ⟨78, true, (170319/1000000)⟩, ⟨145, true, (36121/250000)⟩, ⟨46, true, (105709/1000000)⟩, ⟨259, true, (151117/1000000)⟩, ⟨169, true, (45849/250000)⟩, ⟨149, true, (9067/62500)⟩, ⟨359, true, (134127/1000000)⟩, ⟨59, true, (47623/500000)⟩, ⟨239, true, (1947/10000)⟩, ⟨469, true, (185761/500000)⟩, ⟨49, true, (383563/1000000)⟩, ⟨37, false, (640709/1000000)⟩, ⟨234, true, (54257/500000)⟩, ⟨378, false, (331479/1000000)⟩, ⟨149, false, (1755576091/3437500000)⟩, ⟨145, false, (2696185227/5000000000)⟩, ⟨138, false, (69/100)⟩, ⟨358, false, (7115326219/13750000000)⟩, ⟨345, false, (5416969859/10000000000)⟩, ⟨129, false, (97858604699/171875000000)⟩, ⟨128, false, (573297750043/687500000000)⟩, ⟨125, false, (12571664809/15625000000)⟩, ⟨249, false, (437317/500000)⟩, ⟨124, false, (433874069129/500000000000)⟩, ⟨58, false, (163881390267/200000000000)⟩, ⟨45, false, (69/100)⟩, ⟨35, false, (33827/40000)⟩, ⟨29, false, (6021394476839/11000000000000)⟩, ⟨28, false, (5498445916439/11000000000000)⟩, ⟨24, false, (80287456453/125000000000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (7125625981/15625000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (2303814773/5000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (124222057629/250000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked39 : references state38 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 14, 15, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 28, 31, 33, 35, 36, 37, 39, 43, 44, 50, 77, 78, 79, 80, 81, 82, 83, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122] = some kept39 := by decide +kernel

def steps39 : List Step := [⟨.barycentric ⟨(2,9,1), 6, 2,4, false⟩, [43, 28, 65, 66, 68, 15], ⟨246, true, (188993/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 3,4, false⟩, [44, 29, 66, 67, 37, 65, 13], ⟨346, true, (20663/100000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 4,1, true⟩, [45, 30, 67, 68, 49, 31], ⟨146, false, (280287/500000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 0,9, true⟩, [45, 63, 64, 25, 21, 37, 34], ⟨79, true, (198853/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,6, true⟩, [46, 64, 65, 26, 74, 3, 71], ⟨267, true, (2737/25000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,9, true⟩, [47, 65, 66, 27, 37, 20, 32], ⟨279, true, (26519/125000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 6,9, true⟩, [48, 66, 67, 28, 25, 39, 7], ⟨679, true, (43739/250000)⟩⟩, ⟨.barycentric ⟨(3,8,5), 7, 0,5, true⟩, [48, 61, 10, 68, 83, 23], ⟨57, true, (83269/500000)⟩⟩]
def state39 : List Endpoint := [⟨57, true, (83269/500000)⟩, ⟨679, true, (43739/250000)⟩, ⟨279, true, (26519/125000)⟩, ⟨267, true, (2737/25000)⟩, ⟨79, true, (198853/1000000)⟩, ⟨146, false, (280287/500000)⟩, ⟨346, true, (20663/100000)⟩, ⟨246, true, (188993/1000000)⟩] ++ kept39
theorem checked39 : replayWithCorners facts clauses kept39 steps39 = some state39 := by
  decide +kernel

def steps40 : List Step := [⟨.barycentric ⟨(4,1,6), 7, 2,3, false⟩, [5, 31, 15, 66, 44, 79, 78], ⟨237, true, (33359/250000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 2,4, false⟩, [6, 32, 16, 67, 77, 8], ⟨247, true, (162401/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 2,9, false⟩, [7, 33, 17, 68, 56, 24, 75], ⟨279, false, (479193/1000000)⟩⟩, ⟨.polynomial 51, [86, 37, 9], ⟨34, true, (405339/1000000)⟩⟩, ⟨.polynomial 52, [87, 85, 17], ⟨37, true, (353189/1000000)⟩⟩, ⟨.polynomial 53, [88, 85, 21], ⟨38, true, (355897/1000000)⟩⟩, ⟨.polynomial 54, [88, 10, 70], ⟨49, true, (384853/1000000)⟩⟩, ⟨.polynomial 55, [7, 39, 69], ⟨58, true, (429857/1000000)⟩⟩]
def state40 : List Endpoint := [⟨58, true, (429857/1000000)⟩, ⟨49, true, (384853/1000000)⟩, ⟨38, true, (355897/1000000)⟩, ⟨37, true, (353189/1000000)⟩, ⟨34, true, (405339/1000000)⟩, ⟨279, false, (479193/1000000)⟩, ⟨247, true, (162401/1000000)⟩, ⟨237, true, (33359/250000)⟩] ++ state39
theorem checked40 : replayWithCorners facts clauses state39 steps40 = some state40 := by
  decide +kernel

def steps41 : List Step := [⟨.polynomial 56, [6, 10, 72], ⟨249, true, (467553/1000000)⟩⟩, ⟨.polynomial 71, [83, 12, 40], ⟨127, true, (197257/500000)⟩⟩, ⟨.polynomial 2, [79, 21, 72], ⟨358, true, (34861/100000)⟩⟩, ⟨.polynomial 58, [77, 26, 42], ⟨146, true, (390887/1000000)⟩⟩, ⟨.polynomial 59, [27, 76, 13], ⟨469, true, (373809/1000000)⟩⟩, ⟨.polynomial 60, [57, 35, 92, 4, 68], ⟨239, true, (98261/500000)⟩⟩, ⟨.polynomial 61, [90, 87, 5, 88, 65], ⟨246, true, (189729/1000000)⟩⟩, ⟨.polynomial 7, [94, 4, 92, 85, 63], ⟨235, true, (8097/40000)⟩⟩]
def state41 : List Endpoint := [⟨235, true, (8097/40000)⟩, ⟨246, true, (189729/1000000)⟩, ⟨239, true, (98261/500000)⟩, ⟨469, true, (373809/1000000)⟩, ⟨146, true, (390887/1000000)⟩, ⟨358, true, (34861/100000)⟩, ⟨127, true, (197257/500000)⟩, ⟨249, true, (467553/1000000)⟩] ++ state40
theorem checked41 : replayWithCorners facts clauses state40 steps41 = some state41 := by
  decide +kernel

def steps42 : List Step := [⟨.polynomial 63, [92, 31, 1, 82, 21], ⟨247, true, (40631/250000)⟩⟩, ⟨.polynomial 70, [101, 80, 36, 55, 34], ⟨59, true, (95351/1000000)⟩⟩, ⟨.polynomial 10, [102, 80, 10, 87, 67], ⟨57, true, (20819/125000)⟩⟩, ⟨.polynomial 12, [40, 82, 89, 86, 66], ⟨359, true, (67103/500000)⟩⟩, ⟨.polynomial 14, [96, 83, 42, 53, 73], ⟨149, true, (18319/125000)⟩⟩, ⟨.polynomial 64, [95, 8, 94, 9, 31], ⟨169, true, (185179/1000000)⟩⟩, ⟨.polynomial 17, [16, 87, 54, 93, 67], ⟨48, true, (29527/200000)⟩⟩, ⟨.polynomial 65, [14, 86, 45, 90, 69], ⟨259, true, (152407/1000000)⟩⟩]
def state42 : List Endpoint := [⟨259, true, (152407/1000000)⟩, ⟨48, true, (29527/200000)⟩, ⟨169, true, (185179/1000000)⟩, ⟨149, true, (18319/125000)⟩, ⟨359, true, (67103/500000)⟩, ⟨57, true, (20819/125000)⟩, ⟨59, true, (95351/1000000)⟩, ⟨247, true, (40631/250000)⟩] ++ state41
theorem checked42 : replayWithCorners facts clauses state41 steps42 = some state42 := by
  decide +kernel

def kept43 : List Endpoint := [⟨259, true, (152407/1000000)⟩, ⟨48, true, (29527/200000)⟩, ⟨169, true, (185179/1000000)⟩, ⟨149, true, (18319/125000)⟩, ⟨359, true, (67103/500000)⟩, ⟨57, true, (20819/125000)⟩, ⟨59, true, (95351/1000000)⟩, ⟨247, true, (40631/250000)⟩, ⟨235, true, (8097/40000)⟩, ⟨246, true, (189729/1000000)⟩, ⟨239, true, (98261/500000)⟩, ⟨469, true, (373809/1000000)⟩, ⟨146, true, (390887/1000000)⟩, ⟨358, true, (34861/100000)⟩, ⟨127, true, (197257/500000)⟩, ⟨58, true, (429857/1000000)⟩, ⟨49, true, (384853/1000000)⟩, ⟨38, true, (355897/1000000)⟩, ⟨37, true, (353189/1000000)⟩, ⟨34, true, (405339/1000000)⟩, ⟨279, false, (479193/1000000)⟩, ⟨237, true, (33359/250000)⟩, ⟨279, true, (26519/125000)⟩, ⟨267, true, (2737/25000)⟩, ⟨579, true, (24807/250000)⟩, ⟨468, true, (53559/500000)⟩, ⟨356, true, (211383/1000000)⟩, ⟨467, true, (105853/1000000)⟩, ⟨134, false, (213879/250000)⟩, ⟨129, true, (92349/250000)⟩, ⟨14, true, (10551/25000)⟩, ⟨157, true, (137897/1000000)⟩, ⟨257, true, (122811/1000000)⟩, ⟨37, false, (640709/1000000)⟩, ⟨234, true, (54257/500000)⟩, ⟨378, false, (331479/1000000)⟩, ⟨149, false, (1755576091/3437500000)⟩, ⟨145, false, (2696185227/5000000000)⟩, ⟨138, false, (69/100)⟩, ⟨358, false, (7115326219/13750000000)⟩, ⟨345, false, (5416969859/10000000000)⟩, ⟨129, false, (97858604699/171875000000)⟩, ⟨128, false, (573297750043/687500000000)⟩, ⟨125, false, (12571664809/15625000000)⟩, ⟨249, false, (437317/500000)⟩, ⟨124, false, (433874069129/500000000000)⟩, ⟨58, false, (163881390267/200000000000)⟩, ⟨45, false, (69/100)⟩, ⟨35, false, (33827/40000)⟩, ⟨29, false, (6021394476839/11000000000000)⟩, ⟨28, false, (5498445916439/11000000000000)⟩, ⟨24, false, (80287456453/125000000000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (7125625981/15625000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (2303814773/5000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (124222057629/250000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked43 : references state42 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 17, 18, 19, 20, 21, 23, 26, 27, 32, 36, 38, 39, 42, 46, 49, 52, 53, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111] = some kept43 := by decide +kernel

def steps43 : List Step := [⟨.polynomial 19, [59, 16, 24, 19, 4, 72, 47], ⟨379, true, (128251/1000000)⟩⟩, ⟨.polynomial 66, [26, 77, 71, 67, 2, 65, 43], ⟨46, true, (10581/100000)⟩⟩, ⟨.polynomial 67, [0, 31, 13, 78, 18, 66, 47], ⟨69, true, (126351/1000000)⟩⟩, ⟨.polynomial 23, [16, 78, 18, 71, 20, 68, 51], ⟨268, true, (124747/1000000)⟩⟩, ⟨.polynomial 72, [57, 11, 7, 36, 61, 18, 24], ⟨145, true, (145667/1000000)⟩⟩, ⟨.polynomial 24, [35, 64, 61, 79, 77, 65, 45], ⟨17, true, (118029/500000)⟩⟩, ⟨.polynomial 25, [78, 19, 61, 80, 7, 65, 46], ⟨78, true, (170503/1000000)⟩⟩, ⟨.polynomial 27, [19, 66, 34, 67, 63, 33, 47], ⟨167, true, (96257/500000)⟩⟩]
def state43 : List Endpoint := [⟨167, true, (96257/500000)⟩, ⟨78, true, (170503/1000000)⟩, ⟨17, true, (118029/500000)⟩, ⟨145, true, (145667/1000000)⟩, ⟨268, true, (124747/1000000)⟩, ⟨69, true, (126351/1000000)⟩, ⟨46, true, (10581/100000)⟩, ⟨379, true, (128251/1000000)⟩] ++ kept43
theorem checked43 : replayWithCorners facts clauses kept43 steps43 = some state43 := by
  decide +kernel

def steps44 : List Step := [⟨.polynomial 29, [82, 63, 21, 80, 25, 66, 54], ⟨347, true, (68177/500000)⟩⟩, ⟨.polynomial 30, [43, 40, 75, 68, 78, 67, 37], ⟨257, true, (61631/500000)⟩⟩, ⟨.polynomial 68, [76, 34, 13, 0, 39, 68, 54], ⟨157, true, (69333/500000)⟩⟩, ⟨.polynomial 32, [45, 13, 73, 74, 80, 22, 56], ⟨369, true, (96363/500000)⟩⟩, ⟨.polynomial 37, [85, 9, 0], ⟨39, true, (412077/1000000)⟩⟩, ⟨.polynomial 38, [85, 7, 69], ⟨14, true, (211029/500000)⟩⟩, ⟨.polynomial 40, [19, 7, 66], ⟨58, true, (86011/200000)⟩⟩, ⟨.polynomial 41, [22, 37, 69], ⟨249, true, (116919/250000)⟩⟩]
def state44 : List Endpoint := [⟨249, true, (116919/250000)⟩, ⟨58, true, (86011/200000)⟩, ⟨14, true, (211029/500000)⟩, ⟨39, true, (412077/1000000)⟩, ⟨369, true, (96363/500000)⟩, ⟨157, true, (69333/500000)⟩, ⟨257, true, (61631/500000)⟩, ⟨347, true, (68177/500000)⟩] ++ state43
theorem checked44 : replayWithCorners facts clauses state43 steps44 = some state44 := by
  decide +kernel

def steps45 : List Step := [⟨.polynomial 42, [80, 39, 8], ⟨127, true, (197497/500000)⟩⟩, ⟨.polynomial 43, [81, 80, 19], ⟨129, true, (371179/1000000)⟩⟩, ⟨.polynomial 44, [9, 77, 76], ⟨345, true, (161177/500000)⟩⟩, ⟨.polynomial 45, [10, 18, 73], ⟨349, true, (71521/200000)⟩⟩, ⟨.polynomial 47, [76, 47, 12], ⟨146, true, (391367/1000000)⟩⟩, ⟨.polynomial 49, [7, 68], ⟨15, true, (27477/200000)⟩⟩, ⟨.polynomial 73, [17], ⟨134, false, (854333/1000000)⟩⟩, ⟨.polynomial 69, [4], ⟨135, false, (338823/500000)⟩⟩]
def state45 : List Endpoint := [⟨135, false, (338823/500000)⟩, ⟨134, false, (854333/1000000)⟩, ⟨15, true, (27477/200000)⟩, ⟨146, true, (391367/1000000)⟩, ⟨349, true, (71521/200000)⟩, ⟨345, true, (161177/500000)⟩, ⟨129, true, (371179/1000000)⟩, ⟨127, true, (197497/500000)⟩] ++ state44
theorem checked45 : replayWithCorners facts clauses state44 steps45 = some state45 := by
  decide +kernel

def steps46 : List Step := [⟨.barycentric ⟨(0,2,4), 6, 3,8, false⟩, [75, 33, 22, 99, 41, 91, 85], ⟨368, true, (170657/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [75, 21, 95, 100, 97, 32, 80], ⟨467, true, (21187/200000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,5, false⟩, [75, 89, 23, 101, 100, 34, 30], ⟨356, true, (211569/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,7, false⟩, [76, 90, 24, 102, 45, 48, 26], ⟨367, true, (167663/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 4,8, true⟩, [61, 0, 99, 101, 29, 89, 83], ⟨468, true, (107297/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 3,8, false⟩, [76, 87, 34, 101, 46, 90, 42], ⟨378, true, (32577/200000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 2,4, true⟩, [75, 9, 94, 39, 75], ⟨246, false, (191691/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 5,9, false⟩, [76, 10, 95, 40, 31, 88, 84], ⟨569, true, (119793/1000000)⟩⟩]
def state46 : List Endpoint := [⟨569, true, (119793/1000000)⟩, ⟨246, false, (191691/500000)⟩, ⟨378, true, (32577/200000)⟩, ⟨468, true, (107297/1000000)⟩, ⟨367, true, (167663/1000000)⟩, ⟨356, true, (211569/1000000)⟩, ⟨467, true, (21187/200000)⟩, ⟨368, true, (170657/1000000)⟩] ++ state45
theorem checked46 : replayWithCorners facts clauses state45 steps46 = some state46 := by
  decide +kernel

def steps47 : List Step := [⟨.barycentric ⟨(2,4,1), 7, 5,9, false⟩, [77, 88, 15, 39, 32, 89, 85], ⟨579, true, (49683/500000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 2,4, false⟩, [74, 35, 96, 97, 99, 17], ⟨246, true, (189749/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 3,4, false⟩, [75, 36, 97, 98, 68, 96, 14], ⟨346, true, (206737/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 4,1, true⟩, [76, 37, 98, 99, 80, 38], ⟨146, false, (140083/250000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 0,9, true⟩, [76, 94, 95, 27, 23, 52, 42], ⟨79, true, (199429/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,6, true⟩, [77, 95, 96, 28, 105, 3, 102], ⟨267, true, (10961/100000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,9, true⟩, [78, 96, 97, 29, 48, 22, 38], ⟨279, true, (214107/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 6,9, true⟩, [79, 97, 98, 30, 27, 50, 7], ⟨679, true, (43981/250000)⟩⟩]
def state47 : List Endpoint := [⟨679, true, (43981/250000)⟩, ⟨279, true, (214107/1000000)⟩, ⟨267, true, (10961/100000)⟩, ⟨79, true, (199429/1000000)⟩, ⟨146, false, (140083/250000)⟩, ⟨346, true, (206737/1000000)⟩, ⟨246, true, (189749/1000000)⟩, ⟨579, true, (49683/500000)⟩] ++ state46
theorem checked47 : replayWithCorners facts clauses state46 steps47 = some state47 := by
  decide +kernel

def kept48 : List Endpoint := [⟨679, true, (43981/250000)⟩, ⟨279, true, (214107/1000000)⟩, ⟨267, true, (10961/100000)⟩, ⟨79, true, (199429/1000000)⟩, ⟨146, false, (140083/250000)⟩, ⟨346, true, (206737/1000000)⟩, ⟨246, true, (189749/1000000)⟩, ⟨579, true, (49683/500000)⟩, ⟨246, false, (191691/500000)⟩, ⟨378, true, (32577/200000)⟩, ⟨468, true, (107297/1000000)⟩, ⟨367, true, (167663/1000000)⟩, ⟨356, true, (211569/1000000)⟩, ⟨467, true, (21187/200000)⟩, ⟨368, true, (170657/1000000)⟩, ⟨135, false, (338823/500000)⟩, ⟨134, false, (854333/1000000)⟩, ⟨15, true, (27477/200000)⟩, ⟨345, true, (161177/500000)⟩, ⟨129, true, (371179/1000000)⟩, ⟨58, true, (86011/200000)⟩, ⟨14, true, (211029/500000)⟩, ⟨157, true, (69333/500000)⟩, ⟨257, true, (61631/500000)⟩, ⟨167, true, (96257/500000)⟩, ⟨78, true, (170503/1000000)⟩, ⟨145, true, (145667/1000000)⟩, ⟨46, true, (10581/100000)⟩, ⟨359, true, (67103/500000)⟩, ⟨37, false, (640709/1000000)⟩, ⟨234, true, (54257/500000)⟩, ⟨378, false, (331479/1000000)⟩, ⟨149, false, (1755576091/3437500000)⟩, ⟨145, false, (2696185227/5000000000)⟩, ⟨138, false, (69/100)⟩, ⟨358, false, (7115326219/13750000000)⟩, ⟨345, false, (5416969859/10000000000)⟩, ⟨129, false, (97858604699/171875000000)⟩, ⟨128, false, (573297750043/687500000000)⟩, ⟨125, false, (12571664809/15625000000)⟩, ⟨249, false, (437317/500000)⟩, ⟨124, false, (433874069129/500000000000)⟩, ⟨58, false, (163881390267/200000000000)⟩, ⟨45, false, (69/100)⟩, ⟨35, false, (33827/40000)⟩, ⟨29, false, (6021394476839/11000000000000)⟩, ⟨28, false, (5498445916439/11000000000000)⟩, ⟨24, false, (80287456453/125000000000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (7125625981/15625000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (2303814773/5000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (124222057629/250000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked48 : references state47 [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 21, 22, 25, 26, 29, 30, 32, 33, 35, 38, 44, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117] = some kept48 := by decide +kernel

def steps48 : List Step := [⟨.barycentric ⟨(3,8,5), 7, 0,5, true⟩, [35, 48, 9, 55, 70, 20], ⟨57, true, (41647/250000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 2,3, false⟩, [5, 25, 14, 53, 31, 66, 65], ⟨237, true, (66747/500000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 2,4, false⟩, [6, 26, 15, 54, 64, 8], ⟨247, true, (162699/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 2,9, false⟩, [7, 27, 16, 55, 43, 22, 62], ⟨279, false, (478503/1000000)⟩⟩, ⟨.polynomial 51, [73, 31, 9], ⟨34, true, (405547/1000000)⟩⟩, ⟨.polynomial 52, [74, 72, 16], ⟨37, true, (353663/1000000)⟩⟩, ⟨.polynomial 53, [75, 72, 20], ⟨38, true, (356657/1000000)⟩⟩, ⟨.polynomial 54, [75, 10, 57], ⟨49, true, (385429/1000000)⟩⟩]
def state48 : List Endpoint := [⟨49, true, (385429/1000000)⟩, ⟨38, true, (356657/1000000)⟩, ⟨37, true, (353663/1000000)⟩, ⟨34, true, (405547/1000000)⟩, ⟨279, false, (478503/1000000)⟩, ⟨247, true, (162699/1000000)⟩, ⟨237, true, (66747/500000)⟩, ⟨57, true, (41647/250000)⟩] ++ kept48
theorem checked48 : replayWithCorners facts clauses kept48 steps48 = some state48 := by
  decide +kernel

def steps49 : List Step := [⟨.polynomial 55, [7, 33, 56], ⟨58, true, (430091/1000000)⟩⟩, ⟨.polynomial 56, [6, 10, 59], ⟨249, true, (234903/500000)⟩⟩, ⟨.polynomial 71, [70, 12, 34], ⟨127, true, (98781/250000)⟩⟩, ⟨.polynomial 2, [66, 20, 59], ⟨358, true, (69777/200000)⟩⟩, ⟨.polynomial 58, [64, 25, 36], ⟨146, true, (391449/1000000)⟩⟩, ⟨.polynomial 59, [26, 63, 13], ⟨469, true, (374859/1000000)⟩⟩, ⟨.polynomial 60, [44, 33, 79, 4, 55], ⟨239, true, (197469/1000000)⟩⟩, ⟨.polynomial 61, [77, 74, 5, 75, 52], ⟨246, true, (190097/1000000)⟩⟩]
def state49 : List Endpoint := [⟨246, true, (190097/1000000)⟩, ⟨239, true, (197469/1000000)⟩, ⟨469, true, (374859/1000000)⟩, ⟨146, true, (391449/1000000)⟩, ⟨358, true, (69777/200000)⟩, ⟨127, true, (98781/250000)⟩, ⟨249, true, (234903/500000)⟩, ⟨58, true, (430091/1000000)⟩] ++ state48
theorem checked49 : replayWithCorners facts clauses state48 steps49 = some state49 := by
  decide +kernel

def steps50 : List Step := [⟨.polynomial 7, [81, 4, 79, 72, 50], ⟨235, true, (202537/1000000)⟩⟩, ⟨.polynomial 63, [79, 30, 1, 69, 21], ⟨247, true, (40689/250000)⟩⟩, ⟨.polynomial 70, [88, 67, 35, 46, 33], ⟨59, true, (95401/1000000)⟩⟩, ⟨.polynomial 10, [89, 67, 10, 74, 54], ⟨57, true, (83297/500000)⟩⟩, ⟨.polynomial 12, [38, 69, 76, 73, 53], ⟨359, true, (67123/500000)⟩⟩, ⟨.polynomial 14, [83, 70, 40, 47, 60], ⟨149, true, (147417/1000000)⟩⟩, ⟨.polynomial 64, [82, 8, 81, 9, 30], ⟨169, true, (185889/1000000)⟩⟩, ⟨.polynomial 17, [16, 74, 48, 80, 54], ⟨48, true, (1479/10000)⟩⟩]
def state50 : List Endpoint := [⟨48, true, (1479/10000)⟩, ⟨169, true, (185889/1000000)⟩, ⟨149, true, (147417/1000000)⟩, ⟨359, true, (67123/500000)⟩, ⟨57, true, (83297/500000)⟩, ⟨59, true, (95401/1000000)⟩, ⟨247, true, (40689/250000)⟩, ⟨235, true, (202537/1000000)⟩] ++ state49
theorem checked50 : replayWithCorners facts clauses state49 steps50 = some state50 := by
  decide +kernel

def steps51 : List Step := [⟨.polynomial 65, [14, 73, 43, 77, 56], ⟨259, true, (153141/1000000)⟩⟩, ⟨.polynomial 19, [80, 17, 32, 20, 4, 93, 68], ⟨379, true, (25689/200000)⟩⟩, ⟨.polynomial 66, [36, 98, 92, 88, 2, 86, 64], ⟨46, true, (105859/1000000)⟩⟩, ⟨.polynomial 67, [0, 46, 13, 99, 19, 87, 68], ⟨69, true, (31691/250000)⟩⟩, ⟨.polynomial 23, [16, 99, 19, 92, 21, 89, 72], ⟨268, true, (124887/1000000)⟩⟩, ⟨.polynomial 72, [78, 11, 7, 52, 82, 18, 25], ⟨145, true, (146401/1000000)⟩⟩, ⟨.polynomial 24, [51, 85, 82, 100, 98, 86, 66], ⟨17, true, (236061/1000000)⟩⟩, ⟨.polynomial 25, [99, 19, 82, 101, 7, 86, 67], ⟨78, true, (42649/250000)⟩⟩]
def state51 : List Endpoint := [⟨78, true, (42649/250000)⟩, ⟨17, true, (236061/1000000)⟩, ⟨145, true, (146401/1000000)⟩, ⟨268, true, (124887/1000000)⟩, ⟨69, true, (31691/250000)⟩, ⟨46, true, (105859/1000000)⟩, ⟨379, true, (25689/200000)⟩, ⟨259, true, (153141/1000000)⟩] ++ state50
theorem checked51 : replayWithCorners facts clauses state50 steps51 = some state51 := by
  decide +kernel

def steps52 : List Step := [⟨.polynomial 27, [19, 87, 45, 88, 84, 44, 68], ⟨167, true, (192711/1000000)⟩⟩, ⟨.polynomial 29, [103, 84, 21, 101, 26, 87, 75], ⟨347, true, (136471/1000000)⟩⟩, ⟨.polynomial 30, [64, 56, 96, 89, 99, 88, 50], ⟨257, true, (12353/100000)⟩⟩, ⟨.polynomial 68, [97, 42, 13, 0, 54, 89, 75], ⟨157, true, (34783/250000)⟩⟩, ⟨.polynomial 32, [66, 13, 94, 95, 101, 22, 77], ⟨369, true, (193153/1000000)⟩⟩, ⟨.polynomial 37, [106, 9, 0], ⟨39, true, (412917/1000000)⟩⟩, ⟨.polynomial 38, [106, 7, 90], ⟨14, true, (422061/1000000)⟩⟩, ⟨.polynomial 40, [19, 7, 87], ⟨58, true, (43019/100000)⟩⟩]
def state52 : List Endpoint := [⟨58, true, (43019/100000)⟩, ⟨14, true, (422061/1000000)⟩, ⟨39, true, (412917/1000000)⟩, ⟨369, true, (193153/1000000)⟩, ⟨157, true, (34783/250000)⟩, ⟨257, true, (12353/100000)⟩, ⟨347, true, (136471/1000000)⟩, ⟨167, true, (192711/1000000)⟩] ++ state51
theorem checked52 : replayWithCorners facts clauses state51 steps52 = some state52 := by
  decide +kernel

def kept53 : List Endpoint := [⟨58, true, (43019/100000)⟩, ⟨14, true, (422061/1000000)⟩, ⟨39, true, (412917/1000000)⟩, ⟨369, true, (193153/1000000)⟩, ⟨157, true, (34783/250000)⟩, ⟨257, true, (12353/100000)⟩, ⟨347, true, (136471/1000000)⟩, ⟨167, true, (192711/1000000)⟩, ⟨78, true, (42649/250000)⟩, ⟨145, true, (146401/1000000)⟩, ⟨268, true, (124887/1000000)⟩, ⟨69, true, (31691/250000)⟩, ⟨46, true, (105859/1000000)⟩, ⟨379, true, (25689/200000)⟩, ⟨259, true, (153141/1000000)⟩, ⟨48, true, (1479/10000)⟩, ⟨169, true, (185889/1000000)⟩, ⟨149, true, (147417/1000000)⟩, ⟨359, true, (67123/500000)⟩, ⟨57, true, (83297/500000)⟩, ⟨59, true, (95401/1000000)⟩, ⟨247, true, (40689/250000)⟩, ⟨235, true, (202537/1000000)⟩, ⟨246, true, (190097/1000000)⟩, ⟨239, true, (197469/1000000)⟩, ⟨469, true, (374859/1000000)⟩, ⟨358, true, (69777/200000)⟩, ⟨49, true, (385429/1000000)⟩, ⟨38, true, (356657/1000000)⟩, ⟨37, true, (353663/1000000)⟩, ⟨237, true, (66747/500000)⟩, ⟨279, true, (214107/1000000)⟩, ⟨267, true, (10961/100000)⟩, ⟨467, true, (21187/200000)⟩, ⟨37, false, (640709/1000000)⟩, ⟨234, true, (54257/500000)⟩, ⟨378, false, (331479/1000000)⟩, ⟨149, false, (1755576091/3437500000)⟩, ⟨145, false, (2696185227/5000000000)⟩, ⟨138, false, (69/100)⟩, ⟨358, false, (7115326219/13750000000)⟩, ⟨345, false, (5416969859/10000000000)⟩, ⟨129, false, (97858604699/171875000000)⟩, ⟨128, false, (573297750043/687500000000)⟩, ⟨125, false, (12571664809/15625000000)⟩, ⟨249, false, (437317/500000)⟩, ⟨124, false, (433874069129/500000000000)⟩, ⟨58, false, (163881390267/200000000000)⟩, ⟨45, false, (69/100)⟩, ⟨35, false, (33827/40000)⟩, ⟨29, false, (6021394476839/11000000000000)⟩, ⟨28, false, (5498445916439/11000000000000)⟩, ⟨24, false, (80287456453/125000000000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (7125625981/15625000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (2303814773/5000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (124222057629/250000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked53 : references state52 [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 28, 32, 33, 34, 38, 41, 42, 53, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113] = some kept53 := by decide +kernel

def steps53 : List Step := [⟨.polynomial 41, [21, 31, 55], ⟨249, true, (469863/1000000)⟩⟩, ⟨.polynomial 42, [66, 33, 8], ⟨127, true, (395321/1000000)⟩⟩, ⟨.polynomial 43, [67, 66, 18], ⟨129, true, (371889/1000000)⟩⟩, ⟨.polynomial 44, [9, 63, 62], ⟨345, true, (322471/1000000)⟩⟩, ⟨.polynomial 45, [10, 17, 59], ⟨349, true, (89479/250000)⟩⟩, ⟨.polynomial 47, [62, 38, 12], ⟨146, true, (195823/500000)⟩⟩, ⟨.polynomial 49, [7, 54], ⟨15, true, (68693/500000)⟩⟩, ⟨.polynomial 73, [16], ⟨134, false, (853599/1000000)⟩⟩]
def state53 : List Endpoint := [⟨134, false, (853599/1000000)⟩, ⟨15, true, (68693/500000)⟩, ⟨146, true, (195823/500000)⟩, ⟨349, true, (89479/250000)⟩, ⟨345, true, (322471/1000000)⟩, ⟨129, true, (371889/1000000)⟩, ⟨127, true, (395321/1000000)⟩, ⟨249, true, (469863/1000000)⟩] ++ kept53
theorem checked53 : replayWithCorners facts clauses kept53 steps53 = some state53 := by
  decide +kernel

def steps54 : List Step := [⟨.polynomial 69, [4], ⟨135, false, (677529/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 3,8, false⟩, [61, 32, 21, 85, 37, 77, 71], ⟨368, true, (21379/125000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [61, 20, 81, 86, 83, 31, 66], ⟨467, true, (52989/500000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,5, false⟩, [61, 75, 22, 87, 86, 33, 29], ⟨356, true, (211671/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,7, false⟩, [62, 76, 23, 88, 41, 42, 25], ⟨367, true, (167877/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 4,8, true⟩, [47, 0, 85, 87, 28, 75, 69], ⟨468, true, (13423/125000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 3,8, false⟩, [62, 73, 33, 87, 42, 76, 40], ⟨378, true, (6521/40000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 2,4, true⟩, [61, 9, 80, 38, 61], ⟨246, false, (383103/1000000)⟩⟩]
def state54 : List Endpoint := [⟨246, false, (383103/1000000)⟩, ⟨378, true, (6521/40000)⟩, ⟨468, true, (13423/125000)⟩, ⟨367, true, (167877/1000000)⟩, ⟨356, true, (211671/1000000)⟩, ⟨467, true, (52989/500000)⟩, ⟨368, true, (21379/125000)⟩, ⟨135, false, (677529/1000000)⟩] ++ state53
theorem checked54 : replayWithCorners facts clauses state53 steps54 = some state54 := by
  decide +kernel

def steps55 : List Step := [⟨.barycentric ⟨(2,4,1), 6, 5,9, false⟩, [62, 10, 81, 39, 30, 74, 70], ⟨569, true, (120143/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 5,9, false⟩, [63, 74, 15, 38, 31, 75, 71], ⟨579, true, (19889/200000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 2,4, false⟩, [60, 34, 82, 83, 85, 17], ⟨246, true, (190107/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 3,4, false⟩, [61, 35, 83, 84, 54, 82, 14], ⟨346, true, (51697/250000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 4,1, true⟩, [62, 36, 84, 85, 66, 37], ⟨146, false, (560191/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 0,9, true⟩, [62, 80, 81, 27, 23, 48, 41], ⟨79, true, (39941/200000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,6, true⟩, [63, 81, 82, 28, 91, 3, 88], ⟨267, true, (109671/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,9, true⟩, [64, 82, 83, 29, 47, 22, 37], ⟨279, true, (215127/1000000)⟩⟩]
def state55 : List Endpoint := [⟨279, true, (215127/1000000)⟩, ⟨267, true, (109671/1000000)⟩, ⟨79, true, (39941/200000)⟩, ⟨146, false, (560191/1000000)⟩, ⟨346, true, (51697/250000)⟩, ⟨246, true, (190107/1000000)⟩, ⟨579, true, (19889/200000)⟩, ⟨569, true, (120143/1000000)⟩] ++ state54
theorem checked55 : replayWithCorners facts clauses state54 steps55 = some state55 := by
  decide +kernel

def steps56 : List Step := [⟨.barycentric ⟨(3,4,5), 7, 6,9, true⟩, [65, 83, 84, 30, 27, 49, 7], ⟨679, true, (176407/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,5), 7, 0,5, true⟩, [65, 78, 10, 85, 100, 25], ⟨57, true, (41653/250000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 2,3, false⟩, [5, 33, 15, 83, 61, 96, 95], ⟨237, true, (33381/250000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 2,4, false⟩, [6, 34, 16, 84, 94, 8], ⟨247, true, (40713/250000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 2,9, false⟩, [7, 35, 17, 85, 73, 25, 92], ⟨279, false, (478173/1000000)⟩⟩, ⟨.polynomial 51, [103, 41, 9], ⟨34, true, (405647/1000000)⟩⟩, ⟨.polynomial 52, [104, 102, 17], ⟨37, true, (353877/1000000)⟩⟩, ⟨.polynomial 53, [105, 102, 21], ⟨38, true, (44629/125000)⟩⟩]
def state56 : List Endpoint := [⟨38, true, (44629/125000)⟩, ⟨37, true, (353877/1000000)⟩, ⟨34, true, (405647/1000000)⟩, ⟨279, false, (478173/1000000)⟩, ⟨247, true, (40713/250000)⟩, ⟨237, true, (33381/250000)⟩, ⟨57, true, (41653/250000)⟩, ⟨679, true, (176407/1000000)⟩] ++ state55
theorem checked56 : replayWithCorners facts clauses state55 steps56 = some state56 := by
  decide +kernel

def kept57 : List Endpoint := [⟨38, true, (44629/125000)⟩, ⟨37, true, (353877/1000000)⟩, ⟨34, true, (405647/1000000)⟩, ⟨279, false, (478173/1000000)⟩, ⟨247, true, (40713/250000)⟩, ⟨237, true, (33381/250000)⟩, ⟨57, true, (41653/250000)⟩, ⟨679, true, (176407/1000000)⟩, ⟨279, true, (215127/1000000)⟩, ⟨267, true, (109671/1000000)⟩, ⟨79, true, (39941/200000)⟩, ⟨146, false, (560191/1000000)⟩, ⟨579, true, (19889/200000)⟩, ⟨246, false, (383103/1000000)⟩, ⟨378, true, (6521/40000)⟩, ⟨468, true, (13423/125000)⟩, ⟨356, true, (211671/1000000)⟩, ⟨467, true, (52989/500000)⟩, ⟨135, false, (677529/1000000)⟩, ⟨134, false, (853599/1000000)⟩, ⟨15, true, (68693/500000)⟩, ⟨345, true, (322471/1000000)⟩, ⟨129, true, (371889/1000000)⟩, ⟨14, true, (422061/1000000)⟩, ⟨157, true, (34783/250000)⟩, ⟨257, true, (12353/100000)⟩, ⟨167, true, (192711/1000000)⟩, ⟨78, true, (42649/250000)⟩, ⟨145, true, (146401/1000000)⟩, ⟨359, true, (67123/500000)⟩, ⟨37, false, (640709/1000000)⟩, ⟨234, true, (54257/500000)⟩, ⟨378, false, (331479/1000000)⟩, ⟨149, false, (1755576091/3437500000)⟩, ⟨145, false, (2696185227/5000000000)⟩, ⟨138, false, (69/100)⟩, ⟨358, false, (7115326219/13750000000)⟩, ⟨345, false, (5416969859/10000000000)⟩, ⟨129, false, (97858604699/171875000000)⟩, ⟨128, false, (573297750043/687500000000)⟩, ⟨125, false, (12571664809/15625000000)⟩, ⟨249, false, (437317/500000)⟩, ⟨124, false, (433874069129/500000000000)⟩, ⟨58, false, (163881390267/200000000000)⟩, ⟨45, false, (69/100)⟩, ⟨35, false, (33827/40000)⟩, ⟨29, false, (6021394476839/11000000000000)⟩, ⟨28, false, (5498445916439/11000000000000)⟩, ⟨24, false, (80287456453/125000000000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (7125625981/15625000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (2303814773/5000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (124222057629/250000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked57 : references state56 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 14, 16, 17, 18, 20, 21, 23, 24, 25, 28, 29, 33, 36, 37, 39, 40, 41, 50, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110] = some kept57 := by decide +kernel

def steps57 : List Step := [⟨.polynomial 54, [69, 10, 51], ⟨49, true, (77141/200000)⟩⟩, ⟨.polynomial 55, [7, 28, 50], ⟨58, true, (6722/15625)⟩⟩, ⟨.polynomial 56, [6, 10, 53], ⟨249, true, (470979/1000000)⟩⟩, ⟨.polynomial 71, [64, 12, 29], ⟨127, true, (197691/500000)⟩⟩, ⟨.polynomial 2, [60, 18, 53], ⟨358, true, (13961/40000)⟩⟩, ⟨.polynomial 58, [58, 22, 31], ⟨146, true, (391689/1000000)⟩⟩, ⟨.polynomial 59, [23, 57, 13], ⟨469, true, (75077/200000)⟩⟩, ⟨.polynomial 60, [38, 29, 73, 4, 49], ⟨239, true, (39587/200000)⟩⟩]
def state57 : List Endpoint := [⟨239, true, (39587/200000)⟩, ⟨469, true, (75077/200000)⟩, ⟨146, true, (391689/1000000)⟩, ⟨358, true, (13961/40000)⟩, ⟨127, true, (197691/500000)⟩, ⟨249, true, (470979/1000000)⟩, ⟨58, true, (6722/15625)⟩, ⟨49, true, (77141/200000)⟩] ++ kept57
theorem checked57 : replayWithCorners facts clauses kept57 steps57 = some state57 := by
  decide +kernel

def steps58 : List Step := [⟨.polynomial 61, [71, 68, 5, 69, 46], ⟨246, true, (190289/1000000)⟩⟩, ⟨.polynomial 7, [75, 4, 73, 66, 44], ⟨235, true, (202593/1000000)⟩⟩, ⟨.polynomial 63, [73, 27, 1, 63, 21], ⟨247, true, (162883/1000000)⟩⟩, ⟨.polynomial 70, [82, 61, 31, 40, 29], ⟨59, true, (47713/500000)⟩⟩, ⟨.polynomial 10, [83, 61, 10, 68, 48], ⟨57, true, (33323/200000)⟩⟩, ⟨.polynomial 12, [34, 63, 70, 67, 47], ⟨359, true, (67133/500000)⟩⟩, ⟨.polynomial 14, [77, 64, 36, 42, 54], ⟨149, true, (29577/200000)⟩⟩, ⟨.polynomial 64, [76, 8, 75, 9, 28], ⟨169, true, (18621/100000)⟩⟩]
def state58 : List Endpoint := [⟨169, true, (18621/100000)⟩, ⟨149, true, (29577/200000)⟩, ⟨359, true, (67133/500000)⟩, ⟨57, true, (33323/200000)⟩, ⟨59, true, (47713/500000)⟩, ⟨247, true, (162883/1000000)⟩, ⟨235, true, (202593/1000000)⟩, ⟨246, true, (190289/1000000)⟩] ++ state57
theorem checked58 : replayWithCorners facts clauses state57 steps58 = some state58 := by
  decide +kernel

def steps59 : List Step := [⟨.polynomial 17, [16, 68, 43, 74, 48], ⟨48, true, (148031/1000000)⟩⟩, ⟨.polynomial 65, [14, 67, 39, 71, 50], ⟨259, true, (38371/250000)⟩⟩, ⟨.polynomial 19, [74, 17, 30, 20, 4, 87, 62], ⟨379, true, (64273/500000)⟩⟩, ⟨.polynomial 66, [34, 92, 86, 82, 2, 80, 58], ⟨46, true, (26471/250000)⟩⟩, ⟨.polynomial 67, [0, 42, 13, 93, 19, 81, 62], ⟨69, true, (126947/1000000)⟩⟩, ⟨.polynomial 23, [16, 93, 19, 86, 21, 83, 66], ⟨268, true, (31239/250000)⟩⟩, ⟨.polynomial 72, [72, 11, 7, 47, 76, 18, 25], ⟨145, true, (146781/1000000)⟩⟩, ⟨.polynomial 25, [92, 18, 75, 94, 6, 79, 60], ⟨78, true, (170643/1000000)⟩⟩]
def state59 : List Endpoint := [⟨78, true, (170643/1000000)⟩, ⟨145, true, (146781/1000000)⟩, ⟨268, true, (31239/250000)⟩, ⟨69, true, (126947/1000000)⟩, ⟨46, true, (26471/250000)⟩, ⟨379, true, (64273/500000)⟩, ⟨259, true, (38371/250000)⟩, ⟨48, true, (148031/1000000)⟩] ++ state58
theorem checked59 : replayWithCorners facts clauses state58 steps59 = some state59 := by
  decide +kernel

def steps60 : List Step := [⟨.polynomial 27, [18, 80, 41, 81, 77, 40, 61], ⟨167, true, (96403/500000)⟩⟩, ⟨.polynomial 29, [96, 77, 20, 94, 25, 80, 68], ⟨347, true, (13653/100000)⟩⟩, ⟨.polynomial 30, [57, 50, 89, 82, 92, 81, 45], ⟨257, true, (24739/200000)⟩⟩, ⟨.polynomial 32, [58, 11, 86, 87, 93, 20, 69], ⟨369, true, (96681/500000)⟩⟩, ⟨.polynomial 37, [98, 7, 0], ⟨39, true, (413309/1000000)⟩⟩, ⟨.polynomial 40, [16, 5, 78], ⟨58, true, (215129/500000)⟩⟩, ⟨.polynomial 41, [19, 38, 81], ⟨249, true, (47101/100000)⟩⟩, ⟨.polynomial 42, [92, 40, 6], ⟨127, true, (395477/1000000)⟩⟩]
def state60 : List Endpoint := [⟨127, true, (395477/1000000)⟩, ⟨249, true, (47101/100000)⟩, ⟨58, true, (215129/500000)⟩, ⟨39, true, (413309/1000000)⟩, ⟨369, true, (96681/500000)⟩, ⟨257, true, (24739/200000)⟩, ⟨347, true, (13653/100000)⟩, ⟨167, true, (96403/500000)⟩] ++ state59
theorem checked60 : replayWithCorners facts clauses state59 steps60 = some state60 := by
  decide +kernel

def steps61 : List Step := [⟨.polynomial 43, [93, 92, 16], ⟨129, true, (37221/100000)⟩⟩, ⟨.polynomial 44, [7, 89, 88], ⟨345, true, (32253/100000)⟩⟩, ⟨.polynomial 45, [8, 15, 85], ⟨349, true, (89519/250000)⟩⟩, ⟨.polynomial 47, [88, 52, 10], ⟨146, true, (48973/125000)⟩⟩, ⟨.polynomial 69, [2], ⟨135, false, (67747/100000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 3,8, false⟩, [85, 28, 17, 109, 37, 101, 95], ⟨368, true, (85611/500000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [85, 16, 105, 110, 107, 27, 90], ⟨467, true, (106001/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,5, false⟩, [85, 99, 18, 111, 110, 29, 25], ⟨356, true, (211719/1000000)⟩⟩]
def state61 : List Endpoint := [⟨356, true, (211719/1000000)⟩, ⟨467, true, (106001/1000000)⟩, ⟨368, true, (85611/500000)⟩, ⟨135, false, (67747/100000)⟩, ⟨146, true, (48973/125000)⟩, ⟨349, true, (89519/250000)⟩, ⟨345, true, (32253/100000)⟩, ⟨129, true, (37221/100000)⟩] ++ state60
theorem checked61 : replayWithCorners facts clauses state60 steps61 = some state61 := by
  decide +kernel

def steps62 : List Step := [⟨.barycentric ⟨(0,2,9), 6, 3,7, false⟩, [86, 100, 19, 112, 41, 45, 21], ⟨367, true, (83991/500000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 4,8, true⟩, [71, 0, 109, 111, 24, 99, 93], ⟨468, true, (26857/250000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 3,8, false⟩, [86, 97, 29, 111, 42, 100, 37], ⟨378, true, (81547/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 2,4, true⟩, [85, 7, 104, 34, 85], ⟨246, false, (76593/200000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 5,9, false⟩, [86, 8, 105, 35, 26, 98, 94], ⟨569, true, (30077/250000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 5,9, false⟩, [87, 98, 13, 34, 27, 99, 95], ⟨579, true, (49741/500000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 2,4, false⟩, [84, 30, 106, 107, 109, 15], ⟨246, true, (95147/500000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 3,4, false⟩, [85, 31, 107, 108, 78, 106, 12], ⟨346, true, (103407/500000)⟩⟩]
def state62 : List Endpoint := [⟨346, true, (103407/500000)⟩, ⟨246, true, (95147/500000)⟩, ⟨579, true, (49741/500000)⟩, ⟨569, true, (30077/250000)⟩, ⟨246, false, (76593/200000)⟩, ⟨378, true, (81547/500000)⟩, ⟨468, true, (26857/250000)⟩, ⟨367, true, (83991/500000)⟩] ++ state61
theorem checked62 : replayWithCorners facts clauses state61 steps62 = some state62 := by
  decide +kernel

def kept63 : List Endpoint := [⟨346, true, (103407/500000)⟩, ⟨246, true, (95147/500000)⟩, ⟨579, true, (49741/500000)⟩, ⟨569, true, (30077/250000)⟩, ⟨246, false, (76593/200000)⟩, ⟨378, true, (81547/500000)⟩, ⟨468, true, (26857/250000)⟩, ⟨367, true, (83991/500000)⟩, ⟨356, true, (211719/1000000)⟩, ⟨467, true, (106001/1000000)⟩, ⟨368, true, (85611/500000)⟩, ⟨135, false, (67747/100000)⟩, ⟨345, true, (32253/100000)⟩, ⟨129, true, (37221/100000)⟩, ⟨249, true, (47101/100000)⟩, ⟨58, true, (215129/500000)⟩, ⟨39, true, (413309/1000000)⟩, ⟨369, true, (96681/500000)⟩, ⟨257, true, (24739/200000)⟩, ⟨347, true, (13653/100000)⟩, ⟨167, true, (96403/500000)⟩, ⟨78, true, (170643/1000000)⟩, ⟨145, true, (146781/1000000)⟩, ⟨46, true, (26471/250000)⟩, ⟨259, true, (38371/250000)⟩, ⟨169, true, (18621/100000)⟩, ⟨149, true, (29577/200000)⟩, ⟨359, true, (67133/500000)⟩, ⟨59, true, (47713/500000)⟩, ⟨239, true, (39587/200000)⟩, ⟨469, true, (75077/200000)⟩, ⟨49, true, (77141/200000)⟩, ⟨15, true, (68693/500000)⟩, ⟨14, true, (422061/1000000)⟩, ⟨37, false, (640709/1000000)⟩, ⟨234, true, (54257/500000)⟩, ⟨378, false, (331479/1000000)⟩, ⟨149, false, (1755576091/3437500000)⟩, ⟨145, false, (2696185227/5000000000)⟩, ⟨138, false, (69/100)⟩, ⟨358, false, (7115326219/13750000000)⟩, ⟨345, false, (5416969859/10000000000)⟩, ⟨129, false, (97858604699/171875000000)⟩, ⟨128, false, (573297750043/687500000000)⟩, ⟨125, false, (12571664809/15625000000)⟩, ⟨249, false, (437317/500000)⟩, ⟨124, false, (433874069129/500000000000)⟩, ⟨58, false, (163881390267/200000000000)⟩, ⟨45, false, (69/100)⟩, ⟨35, false, (33827/40000)⟩, ⟨29, false, (6021394476839/11000000000000)⟩, ⟨28, false, (5498445916439/11000000000000)⟩, ⟨24, false, (80287456453/125000000000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (7125625981/15625000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (2303814773/5000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (124222057629/250000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked63 : references state62 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 14, 15, 17, 18, 19, 20, 21, 22, 23, 24, 25, 28, 30, 32, 33, 34, 36, 40, 41, 47, 68, 71, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122] = some kept63 := by decide +kernel

def steps63 : List Step := [⟨.barycentric ⟨(2,9,1), 6, 4,1, true⟩, [42, 25, 64, 65, 46, 26], ⟨146, false, (280057/500000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 0,9, true⟩, [42, 60, 61, 20, 17, 32, 29], ⟨79, true, (49959/250000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,6, true⟩, [43, 61, 62, 21, 71, 3, 68], ⟨267, true, (109703/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,9, true⟩, [44, 62, 63, 22, 32, 17, 27], ⟨279, true, (215629/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 6,9, true⟩, [45, 63, 64, 23, 21, 34, 7], ⟨679, true, (88321/500000)⟩⟩, ⟨.barycentric ⟨(3,8,5), 7, 0,5, true⟩, [45, 58, 10, 65, 80, 20], ⟨57, true, (5207/31250)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 2,3, false⟩, [5, 26, 15, 63, 41, 76, 75], ⟨237, true, (6677/50000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 2,4, false⟩, [6, 27, 16, 64, 74, 8], ⟨247, true, (81467/500000)⟩⟩]
def state63 : List Endpoint := [⟨247, true, (81467/500000)⟩, ⟨237, true, (6677/50000)⟩, ⟨57, true, (5207/31250)⟩, ⟨679, true, (88321/500000)⟩, ⟨279, true, (215629/1000000)⟩, ⟨267, true, (109703/1000000)⟩, ⟨79, true, (49959/250000)⟩, ⟨146, false, (280057/500000)⟩] ++ kept63
theorem checked63 : replayWithCorners facts clauses kept63 steps63 = some state63 := by
  decide +kernel

def steps64 : List Step := [⟨.barycentric ⟨(4,1,6), 7, 2,9, false⟩, [7, 28, 17, 65, 53, 21, 72], ⟨279, false, (478007/1000000)⟩⟩, ⟨.polynomial 51, [83, 32, 9], ⟨34, true, (202849/500000)⟩⟩, ⟨.polynomial 52, [84, 82, 17], ⟨37, true, (176991/500000)⟩⟩, ⟨.polynomial 53, [85, 82, 21], ⟨38, true, (178611/500000)⟩⟩, ⟨.polynomial 54, [85, 10, 67], ⟨49, true, (96459/250000)⟩⟩, ⟨.polynomial 55, [7, 34, 66], ⟨58, true, (430267/1000000)⟩⟩, ⟨.polynomial 56, [6, 10, 69], ⟨249, true, (471563/1000000)⟩⟩, ⟨.polynomial 71, [80, 12, 35], ⟨127, true, (395509/1000000)⟩⟩]
def state64 : List Endpoint := [⟨127, true, (395509/1000000)⟩, ⟨249, true, (471563/1000000)⟩, ⟨58, true, (430267/1000000)⟩, ⟨49, true, (96459/250000)⟩, ⟨38, true, (178611/500000)⟩, ⟨37, true, (176991/500000)⟩, ⟨34, true, (202849/500000)⟩, ⟨279, false, (478007/1000000)⟩] ++ state63
theorem checked64 : replayWithCorners facts clauses state63 steps64 = some state64 := by
  decide +kernel

def steps65 : List Step := [⟨.polynomial 2, [76, 21, 69], ⟨358, true, (174547/500000)⟩⟩, ⟨.polynomial 58, [74, 26, 37], ⟨146, true, (391807/1000000)⟩⟩, ⟨.polynomial 59, [27, 73, 13], ⟨469, true, (375643/1000000)⟩⟩, ⟨.polynomial 60, [54, 32, 89, 4, 65], ⟨239, true, (198163/1000000)⟩⟩, ⟨.polynomial 61, [87, 84, 5, 85, 62], ⟨246, true, (11899/62500)⟩⟩, ⟨.polynomial 7, [91, 4, 89, 82, 60], ⟨235, true, (202621/1000000)⟩⟩, ⟨.polynomial 63, [89, 31, 1, 79, 21], ⟨247, true, (162949/1000000)⟩⟩, ⟨.polynomial 70, [98, 77, 55, 50, 34], ⟨59, true, (47719/500000)⟩⟩]
def state65 : List Endpoint := [⟨59, true, (47719/500000)⟩, ⟨247, true, (162949/1000000)⟩, ⟨235, true, (202621/1000000)⟩, ⟨246, true, (11899/62500)⟩, ⟨239, true, (198163/1000000)⟩, ⟨469, true, (375643/1000000)⟩, ⟨146, true, (391807/1000000)⟩, ⟨358, true, (174547/500000)⟩] ++ state64
theorem checked65 : replayWithCorners facts clauses state64 steps65 = some state65 := by
  decide +kernel

def steps66 : List Step := [⟨.polynomial 10, [99, 77, 10, 84, 64], ⟨57, true, (83313/500000)⟩⟩, ⟨.polynomial 12, [37, 79, 86, 83, 63], ⟨359, true, (33569/250000)⟩⟩, ⟨.polynomial 14, [93, 80, 39, 48, 70], ⟨149, true, (148119/1000000)⟩⟩, ⟨.polynomial 64, [92, 8, 91, 9, 31], ⟨169, true, (186369/1000000)⟩⟩, ⟨.polynomial 17, [16, 84, 49, 90, 64], ⟨48, true, (74049/500000)⟩⟩, ⟨.polynomial 65, [14, 83, 42, 87, 66], ⟨259, true, (153649/1000000)⟩⟩, ⟨.polynomial 19, [90, 17, 32, 20, 4, 103, 78], ⟨379, true, (64297/500000)⟩⟩, ⟨.polynomial 66, [37, 108, 102, 98, 2, 96, 74], ⟨46, true, (13237/125000)⟩⟩]
def state66 : List Endpoint := [⟨46, true, (13237/125000)⟩, ⟨379, true, (64297/500000)⟩, ⟨259, true, (153649/1000000)⟩, ⟨48, true, (74049/500000)⟩, ⟨169, true, (186369/1000000)⟩, ⟨149, true, (148119/1000000)⟩, ⟨359, true, (33569/250000)⟩, ⟨57, true, (83313/500000)⟩] ++ state65
theorem checked66 : replayWithCorners facts clauses state65 steps66 = some state66 := by
  decide +kernel

def kept67 : List Endpoint := [⟨46, true, (13237/125000)⟩, ⟨379, true, (64297/500000)⟩, ⟨259, true, (153649/1000000)⟩, ⟨48, true, (74049/500000)⟩, ⟨169, true, (186369/1000000)⟩, ⟨149, true, (148119/1000000)⟩, ⟨359, true, (33569/250000)⟩, ⟨57, true, (83313/500000)⟩, ⟨59, true, (47719/500000)⟩, ⟨247, true, (162949/1000000)⟩, ⟨235, true, (202621/1000000)⟩, ⟨246, true, (11899/62500)⟩, ⟨239, true, (198163/1000000)⟩, ⟨469, true, (375643/1000000)⟩, ⟨146, true, (391807/1000000)⟩, ⟨358, true, (174547/500000)⟩, ⟨127, true, (395509/1000000)⟩, ⟨58, true, (430267/1000000)⟩, ⟨49, true, (96459/250000)⟩, ⟨38, true, (178611/500000)⟩, ⟨37, true, (176991/500000)⟩, ⟨279, false, (478007/1000000)⟩, ⟨237, true, (6677/50000)⟩, ⟨279, true, (215629/1000000)⟩, ⟨356, true, (211719/1000000)⟩, ⟨467, true, (106001/1000000)⟩, ⟨129, true, (37221/100000)⟩, ⟨257, true, (24739/200000)⟩, ⟨14, true, (422061/1000000)⟩, ⟨37, false, (640709/1000000)⟩, ⟨234, true, (54257/500000)⟩, ⟨378, false, (331479/1000000)⟩, ⟨149, false, (1755576091/3437500000)⟩, ⟨358, false, (7115326219/13750000000)⟩, ⟨345, false, (5416969859/10000000000)⟩, ⟨129, false, (97858604699/171875000000)⟩, ⟨128, false, (573297750043/687500000000)⟩, ⟨125, false, (12571664809/15625000000)⟩, ⟨124, false, (433874069129/500000000000)⟩, ⟨58, false, (163881390267/200000000000)⟩, ⟨45, false, (69/100)⟩, ⟨35, false, (33827/40000)⟩, ⟨29, false, (6021394476839/11000000000000)⟩, ⟨28, false, (5498445916439/11000000000000)⟩, ⟨24, false, (80287456453/125000000000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (7125625981/15625000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (2303814773/5000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (124222057629/250000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked67 : references state66 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 18, 19, 20, 21, 23, 25, 28, 40, 41, 45, 50, 65, 66, 67, 68, 69, 72, 73, 74, 75, 76, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110] = some kept67 := by decide +kernel

def steps67 : List Step := [⟨.polynomial 67, [0, 26, 13, 69, 18, 57, 38], ⟨69, true, (127033/1000000)⟩⟩, ⟨.polynomial 23, [16, 69, 18, 62, 20, 59, 42], ⟨268, true, (124991/1000000)⟩⟩, ⟨.polynomial 72, [48, 11, 7, 29, 52, 18, 23], ⟨145, true, (146981/1000000)⟩⟩, ⟨.polynomial 25, [68, 18, 51, 70, 6, 55, 37], ⟨78, true, (85333/500000)⟩⟩, ⟨.polynomial 27, [18, 56, 29, 57, 53, 28, 38], ⟨167, true, (96427/500000)⟩⟩, ⟨.polynomial 29, [72, 53, 20, 70, 24, 56, 44], ⟨347, true, (136559/1000000)⟩⟩, ⟨.polynomial 32, [36, 10, 61, 62, 68, 19, 44], ⟨369, true, (38693/200000)⟩⟩, ⟨.polynomial 37, [73, 6, 0], ⟨39, true, (206749/500000)⟩⟩]
def state67 : List Endpoint := [⟨39, true, (206749/500000)⟩, ⟨369, true, (38693/200000)⟩, ⟨347, true, (136559/1000000)⟩, ⟨167, true, (96427/500000)⟩, ⟨78, true, (85333/500000)⟩, ⟨145, true, (146981/1000000)⟩, ⟨268, true, (124991/1000000)⟩, ⟨69, true, (127033/1000000)⟩] ++ kept67
theorem checked67 : replayWithCorners facts clauses kept67 steps67 = some state67 := by
  decide +kernel

def steps68 : List Step := [⟨.polynomial 40, [15, 4, 53], ⟨58, true, (107573/250000)⟩⟩, ⟨.polynomial 41, [18, 32, 56], ⟨249, true, (235789/500000)⟩⟩, ⟨.polynomial 43, [67, 66, 14], ⟨129, true, (372369/1000000)⟩⟩, ⟨.polynomial 47, [60, 36, 6], ⟨146, true, (78371/200000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 3,8, false⟩, [56, 23, 12, 80, 31, 72, 66], ⟨368, true, (85659/500000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [56, 11, 76, 81, 78, 22, 61], ⟨467, true, (53007/500000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,5, false⟩, [56, 70, 13, 82, 81, 24, 20], ⟨356, true, (105871/500000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,7, false⟩, [57, 71, 14, 83, 35, 37, 16], ⟨367, true, (168033/1000000)⟩⟩]
def state68 : List Endpoint := [⟨367, true, (168033/1000000)⟩, ⟨356, true, (105871/500000)⟩, ⟨467, true, (53007/500000)⟩, ⟨368, true, (85659/500000)⟩, ⟨146, true, (78371/200000)⟩, ⟨129, true, (372369/1000000)⟩, ⟨249, true, (235789/500000)⟩, ⟨58, true, (107573/250000)⟩] ++ state67
theorem checked68 : replayWithCorners facts clauses state67 steps68 = some state68 := by
  decide +kernel

def steps69 : List Step := [⟨.barycentric ⟨(0,3,7), 6, 4,8, true⟩, [45, 0, 80, 82, 19, 70, 64], ⟨468, true, (2149/20000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 3,8, false⟩, [57, 68, 24, 82, 36, 71, 32], ⟨378, true, (163129/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 2,4, true⟩, [56, 6, 75, 29, 56], ⟨246, false, (191447/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 5,9, false⟩, [57, 7, 76, 30, 21, 69, 65], ⟨569, true, (120387/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 2,4, false⟩, [55, 24, 76, 77, 79, 10], ⟨246, true, (190387/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 4,1, true⟩, [56, 25, 77, 78, 59, 26], ⟨146, false, (140019/250000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 0,9, true⟩, [56, 73, 74, 16, 14, 40, 30], ⟨79, true, (199899/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,9, true⟩, [57, 74, 75, 17, 35, 13, 25], ⟨279, true, (107937/500000)⟩⟩]
def state69 : List Endpoint := [⟨279, true, (107937/500000)⟩, ⟨79, true, (199899/1000000)⟩, ⟨146, false, (140019/250000)⟩, ⟨246, true, (190387/1000000)⟩, ⟨569, true, (120387/1000000)⟩, ⟨246, false, (191447/500000)⟩, ⟨378, true, (163129/1000000)⟩, ⟨468, true, (2149/20000)⟩] ++ state68
theorem checked69 : replayWithCorners facts clauses state68 steps69 = some state69 := by
  decide +kernel

def kept70 : List Endpoint := [⟨279, true, (107937/500000)⟩, ⟨79, true, (199899/1000000)⟩, ⟨146, false, (140019/250000)⟩, ⟨246, true, (190387/1000000)⟩, ⟨569, true, (120387/1000000)⟩, ⟨246, false, (191447/500000)⟩, ⟨378, true, (163129/1000000)⟩, ⟨468, true, (2149/20000)⟩, ⟨367, true, (168033/1000000)⟩, ⟨356, true, (105871/500000)⟩, ⟨467, true, (53007/500000)⟩, ⟨368, true, (85659/500000)⟩, ⟨129, true, (372369/1000000)⟩, ⟨58, true, (107573/250000)⟩, ⟨369, true, (38693/200000)⟩, ⟨347, true, (136559/1000000)⟩, ⟨167, true, (96427/500000)⟩, ⟨78, true, (85333/500000)⟩, ⟨145, true, (146981/1000000)⟩, ⟨469, true, (375643/1000000)⟩, ⟨14, true, (422061/1000000)⟩, ⟨234, true, (54257/500000)⟩, ⟨378, false, (331479/1000000)⟩, ⟨149, false, (1755576091/3437500000)⟩, ⟨358, false, (7115326219/13750000000)⟩, ⟨345, false, (5416969859/10000000000)⟩, ⟨129, false, (97858604699/171875000000)⟩, ⟨128, false, (573297750043/687500000000)⟩, ⟨125, false, (12571664809/15625000000)⟩, ⟨124, false, (433874069129/500000000000)⟩, ⟨58, false, (163881390267/200000000000)⟩, ⟨35, false, (33827/40000)⟩, ⟨28, false, (5498445916439/11000000000000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (7125625981/15625000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (2303814773/5000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨236, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (124222057629/250000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked70 : references state69 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 15, 17, 18, 19, 20, 21, 37, 52, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 65, 67, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94] = some kept70 := by decide +kernel

def steps70 : List Step := [⟨.barycentric ⟨(3,4,5), 7, 6,9, true⟩, [25, 39, 40, 15, 14, 19, 4], ⟨679, true, (44189/250000)⟩⟩, ⟨.barycentric ⟨(3,8,5), 7, 0,5, true⟩, [25, 34, 7, 41, 55, 14], ⟨57, true, (16663/100000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 2,4, false⟩, [4, 18, 12, 39, 49, 5], ⟨247, true, (162977/1000000)⟩⟩, ⟨.polynomial 52, [56, 54, 11], ⟨37, true, (354033/1000000)⟩⟩, ⟨.polynomial 53, [57, 54, 15], ⟨38, true, (178659/500000)⟩⟩, ⟨.polynomial 54, [57, 6, 40], ⟨49, true, (385899/1000000)⟩⟩, ⟨.polynomial 55, [4, 23, 39], ⟨58, true, (53787/125000)⟩⟩, ⟨.polynomial 56, [4, 7, 42], ⟨249, true, (471851/1000000)⟩⟩]
def state70 : List Endpoint := [⟨249, true, (471851/1000000)⟩, ⟨58, true, (53787/125000)⟩, ⟨49, true, (385899/1000000)⟩, ⟨38, true, (178659/500000)⟩, ⟨37, true, (354033/1000000)⟩, ⟨247, true, (162977/1000000)⟩, ⟨57, true, (16663/100000)⟩, ⟨679, true, (44189/250000)⟩] ++ kept70
theorem checked70 : replayWithCorners facts clauses kept70 steps70 = some state70 := by
  decide +kernel

def steps71 : List Step := [⟨.polynomial 2, [48, 14, 41], ⟨358, true, (349129/1000000)⟩⟩, ⟨.polynomial 58, [46, 19, 25], ⟨146, true, (97967/250000)⟩⟩, ⟨.polynomial 59, [20, 45, 9], ⟨469, true, (37577/100000)⟩⟩, ⟨.polynomial 61, [58, 55, 3, 56, 37], ⟨246, true, (190431/1000000)⟩⟩, ⟨.polynomial 63, [59, 22, 0, 49, 14], ⟨247, true, (20373/125000)⟩⟩, ⟨.polynomial 14, [60, 47, 25, 31, 41], ⟨149, true, (148241/1000000)⟩⟩, ⟨.polynomial 64, [59, 3, 58, 4, 19], ⟨169, true, (186449/1000000)⟩⟩, ⟨.polynomial 17, [10, 51, 32, 57, 37], ⟨48, true, (148131/1000000)⟩⟩]
def state71 : List Endpoint := [⟨48, true, (148131/1000000)⟩, ⟨169, true, (186449/1000000)⟩, ⟨149, true, (148241/1000000)⟩, ⟨247, true, (20373/125000)⟩, ⟨246, true, (190431/1000000)⟩, ⟨469, true, (37577/100000)⟩, ⟨146, true, (97967/250000)⟩, ⟨358, true, (349129/1000000)⟩] ++ state70
theorem checked71 : replayWithCorners facts clauses state70 steps71 = some state71 := by
  decide +kernel

def steps72 : List Step := [⟨.polynomial 65, [8, 50, 28, 54, 39], ⟨259, true, (153731/1000000)⟩⟩, ⟨.polynomial 66, [24, 73, 67, 64, 1, 62, 44], ⟨46, true, (52951/500000)⟩⟩, ⟨.polynomial 67, [0, 30, 7, 74, 12, 63, 47], ⟨69, true, (5083/40000)⟩⟩, ⟨.polynomial 23, [10, 74, 12, 67, 14, 65, 50], ⟨268, true, (125009/1000000)⟩⟩, ⟨.polynomial 27, [10, 60, 30, 61, 57, 29, 45], ⟨167, true, (192879/1000000)⟩⟩, ⟨.polynomial 29, [75, 57, 12, 73, 16, 60, 51], ⟨347, true, (68287/500000)⟩⟩, ⟨.polynomial 32, [43, 7, 65, 66, 71, 11, 51], ⟨369, true, (38703/200000)⟩⟩, ⟨.polynomial 74, [78, 5, 11], ⟨24, true, (389333/1000000)⟩⟩]
def state72 : List Endpoint := [⟨24, true, (389333/1000000)⟩, ⟨369, true, (38703/200000)⟩, ⟨347, true, (68287/500000)⟩, ⟨167, true, (192879/1000000)⟩, ⟨268, true, (125009/1000000)⟩, ⟨69, true, (5083/40000)⟩, ⟨46, true, (52951/500000)⟩, ⟨259, true, (153731/1000000)⟩] ++ state71
theorem checked72 : replayWithCorners facts clauses state71 steps72 = some state72 := by
  decide +kernel

def kept73 : List Endpoint := [⟨24, true, (389333/1000000)⟩, ⟨369, true, (38703/200000)⟩, ⟨347, true, (68287/500000)⟩, ⟨167, true, (192879/1000000)⟩, ⟨268, true, (125009/1000000)⟩, ⟨69, true, (5083/40000)⟩, ⟨259, true, (153731/1000000)⟩, ⟨48, true, (148131/1000000)⟩, ⟨169, true, (186449/1000000)⟩, ⟨149, true, (148241/1000000)⟩, ⟨247, true, (20373/125000)⟩, ⟨246, true, (190431/1000000)⟩, ⟨469, true, (37577/100000)⟩, ⟨358, true, (349129/1000000)⟩, ⟨38, true, (178659/500000)⟩, ⟨37, true, (354033/1000000)⟩, ⟨279, true, (107937/500000)⟩, ⟨467, true, (53007/500000)⟩, ⟨14, true, (422061/1000000)⟩, ⟨345, false, (5416969859/10000000000)⟩, ⟨129, false, (97858604699/171875000000)⟩, ⟨124, false, (433874069129/500000000000)⟩, ⟨28, false, (5498445916439/11000000000000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨123, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked73 : references state72 [0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 11, 12, 13, 15, 19, 20, 24, 34, 44, 49, 50, 53, 56, 58, 59, 60, 61, 62, 63, 64, 66, 68, 69, 71, 73, 74, 76, 77, 79, 80, 81] = some kept73 := by decide +kernel

def steps73 : List Step := [⟨.polynomial 75, [38, 35, 4], ⟨28, true, (311009/1000000)⟩⟩, ⟨.polynomial 76, [39, 6, 32], ⟨29, true, (12523/40000)⟩⟩, ⟨.polynomial 41, [12, 18, 26], ⟨249, true, (235929/500000)⟩⟩, ⟨.polynomial 43, [35, 34, 11], ⟨129, true, (372449/1000000)⟩⟩, ⟨.polynomial 44, [6, 33, 32], ⟨345, true, (161287/500000)⟩⟩, ⟨.polynomial 47, [31, 22, 8], ⟨146, true, (391893/1000000)⟩⟩, ⟨.polynomial 69, [1], ⟨135, false, (338713/500000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [29, 11, 42, 45, 43, 17, 32], ⟨467, true, (5301/50000)⟩⟩]
def state73 : List Endpoint := [⟨467, true, (5301/50000)⟩, ⟨135, false, (338713/500000)⟩, ⟨146, true, (391893/1000000)⟩, ⟨345, true, (161287/500000)⟩, ⟨129, true, (372449/1000000)⟩, ⟨249, true, (235929/500000)⟩, ⟨29, true, (12523/40000)⟩, ⟨28, true, (311009/1000000)⟩] ++ kept73
theorem checked73 : replayWithCorners facts clauses kept73 steps73 = some state73 := by
  decide +kernel

def steps74 : List Step := [⟨.barycentric ⟨(2,4,1), 6, 5,9, false⟩, [29, 2, 40, 19, 14, 35, 31], ⟨569, true, (120427/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 2,4, false⟩, [29, 17, 40, 41, 42, 6], ⟨246, true, (190433/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 4,1, true⟩, [30, 18, 41, 42, 31, 19], ⟨146, false, (70007/125000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 6,9, true⟩, [30, 39, 40, 13, 12, 23, 2], ⟨679, true, (44203/250000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 2,4, false⟩, [1, 15, 4, 38, 45, 2], ⟨247, true, (81499/500000)⟩⟩]
def state74 : List Endpoint := [⟨247, true, (81499/500000)⟩, ⟨679, true, (44203/250000)⟩, ⟨146, false, (70007/125000)⟩, ⟨246, true, (190433/1000000)⟩, ⟨569, true, (120427/1000000)⟩] ++ state73
theorem checked74 : replayWithCorners facts clauses state73 steps74 = some state74 := by
  decide +kernel

def factor0 : Polynomial := [(-1,[0, 1]), (1,[0, 2]), ((-93/1000),[])]
def factor1 : Polynomial := [(1,[1, 13]), (-1,[0, 1]), (1,[0, 12]), ((-12523/40000),[])]
def factor2 : Polynomial := [(1,[2, 11]), (-1,[0, 2]), (1,[0, 10]), ((-178659/500000),[])]
def factor3 : Polynomial := [(-1,[11]), (1,[0]), (1,[3, 10]), (-1,[0, 10]), ((-148131/1000000),[])]
def factor4 : Polynomial := [(1,[5]), (-1,[0]), ((-422061/1000000),[])]
def factor5 : Polynomial := [(1,[2, 5]), (-1,[1, 5]), ((-279/1000),[])]
def factor6 : Polynomial := [(1,[1, 13]), (1,[5, 12]), (-1,[1, 5]), ((-372449/1000000),[])]
def factor7 : Polynomial := [(-1,[11]), (1,[2, 11]), (1,[3, 10]), (-1,[2, 3]), ((-93/1000),[])]
def factor8 : Polynomial := [(-1,[4, 11]), (1,[2, 11]), (1,[10]), (-1,[2]), ((-349129/1000000),[])]
def factor9 : Polynomial := [((338713/500000),[]), (-1,[2]), (-1,[3, 4]), (1,[2, 3])]
def factor10 : Polynomial := [(-1,[4, 5]), (1,[2, 5]), (-1,[2]), ((338713/500000),[])]
def factor11 : Polynomial := [(1,[4, 13]), (1,[5, 12]), (-1,[4, 5]), (-1,[12]), ((-93/1000),[])]
def factor12 : Polynomial := [(1,[7]), (-1,[1, 7]), (-1,[3, 6]), (1,[1, 3]), ((-190433/1000000),[])]
def factor13 : Polynomial := [(1,[8, 11]), (-1,[3, 8]), (-1,[11]), (-1,[9, 10]), (1,[9]), (1,[3, 10]), ((-93/1000),[])]
def factor14 : Polynomial := [(1,[8, 13]), (-1,[7, 8]), (-1,[6, 13]), (-1,[9, 12]), (1,[6, 9]), (1,[7, 12]), ((-44203/250000),[])]
def factor15 : Polynomial := [(-1,[9]), (-1,[5, 8]), (1,[5]), (1,[3, 8]), ((-93/1000),[])]
def factor16 : Polynomial := [(1,[2, 7]), (-1,[0, 2]), (1,[0, 6]), ((-93/1000),[])]
def factor17 : Polynomial := [(1,[6, 11]), (-1,[0, 6]), (-1,[7, 10]), (1,[0, 10]), ((-93/1000),[])]
def factor18 : Polynomial := [(1,[1, 7]), (1,[5, 6]), (-1,[1, 5]), ((-93/1000),[])]
def factor19 : Polynomial := [(-1,[6, 13]), (1,[1, 13]), (1,[7, 12]), (-1,[1, 7]), ((-93/1000),[])]
def factor20 : Polynomial := [(-1,[4, 9]), (1,[2, 9]), (1,[8]), (-1,[2]), ((-93/1000),[])]
def factor21 : Polynomial := [(1,[2, 9]), (-1,[0, 2]), (1,[0, 8]), ((-354033/1000000),[])]
def factor22 : Polynomial := [(1,[9]), (-1,[0]), (-1,[3, 8]), (1,[0, 8]), ((-93/1000),[])]
def factor23 : Polynomial := [(1,[5]),(-1,[3])]
def factor24 : Polynomial := [(1,[0, 2]), (-1,[0, 1]), ((-93/1000),[])]
def factor25 : Polynomial := [(1,[3]), (-1,[11]), (-1,[2, 3]), (1,[2, 11]), ((-93/1000),[])]
def factor26 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor27 : Polynomial := [(1,[6]), (-1,[1])]
def factor28 : Polynomial := [(1,[7]), (-1,[0])]
def factor29 : Polynomial := [(1,[4]),(-1,[3])]
namespace CoordinateRelation30
def rel : Relation := Relation.quad (0,2,3,1) [6] false
end CoordinateRelation30
def factor30 : Polynomial := [(-1,[0, 1]), (1,[2, 5]), ((-449/1000),[])]
namespace CoordinateRelation31
def rel : Relation := Relation.quad (0,2,4,7) [6] false
end CoordinateRelation31
def factor31 : Polynomial := [(1,[1, 3]), (-1,[0, 1]), (1,[9]), (-1,[3, 8]), (1,[0, 8]), ((-449/1000),[])]
def factor32 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor33 : Polynomial := [(1,[5]), (-1,[1, 5]), (1,[1, 3]), ((-347/500),[])]
def factor34 : Polynomial := [(1,[1, 11]), (-1,[0, 1]), (1,[0, 10]), ((-311009/1000000),[])]
def factor35 : Polynomial := [(1,[1, 3]), (-1,[0, 1]), (1,[0]), ((-389333/1000000),[])]
def factor36 : Polynomial := [(1,[9]), (-1,[1, 9]), (-1,[3, 8]), (1,[1, 3]), ((-81499/500000),[])]
def factor37 : Polynomial := [(-1,[6, 9]), (1,[3, 6]), (1,[9]), (1,[7, 8]), (-1,[7]), (-1,[3, 8]), ((-5301/50000),[])]
def factor38 : Polynomial := [(1,[2]),(-1,[4])]
namespace CoordinateRelation39
def rel : Relation := Relation.quad (3,8,4,5) [7] false
end CoordinateRelation39
def factor39 : Polynomial := [((551/1000),[]), (-1,[2]), (-1,[3, 4]), (-1,[11]), (1,[2, 11]), (1,[3, 10])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13, factor14, factor15, factor16, factor17, factor18, factor19, factor20, factor21, factor22, factor23, factor24, factor25, factor26, factor27, factor28, factor29, factor30, factor31, factor32, factor33, factor34, factor35, factor36, factor37, factor38, factor39]
theorem coordinateFactors_hold (p : MixedSigns.AB_EF.RegionalPlacement .good a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state74, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
  · have he := hb (⟨23, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,3) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,3)) at he
    rw [← hsg] at he
    unfold factor0
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨29, true, (12523/40000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,9) true hs (by decide) (by decide +kernel)
    change (((12523/40000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,9)) at he
    rw [← hsg] at he
    unfold factor1
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨38, true, (178659/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,8) true hs (by decide) (by decide +kernel)
    change (((178659/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,8)) at he
    rw [← hsg] at he
    unfold factor2
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨48, true, (148131/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,8) false hs (by decide) (by decide +kernel)
    change (((148131/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,8)) at he
    rw [← hsg] at he
    unfold factor3
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨14, true, (422061/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,1) true hs (by decide) (by decide +kernel)
    change (((422061/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,1)) at he
    rw [← hsg] at he
    unfold factor4
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨123, true, (279/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,1) true hs (by decide) (by decide +kernel)
    change (((279/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,1)) at he
    rw [← hsg] at he
    unfold factor5
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨129, true, (372449/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,1,9) false hs (by decide) (by decide +kernel)
    change (((372449/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,1,9)) at he
    rw [← hsg] at he
    unfold factor6
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨348, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,8) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,8)) at he
    rw [← hsg] at he
    unfold factor7
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨358, true, (349129/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,5,8) false hs (by decide) (by decide +kernel)
    change (((349129/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,5,8)) at he
    rw [← hsg] at he
    unfold factor8
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨345, true, (161287/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,5) true hs (by decide) (by decide +kernel)
    change (((161287/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,5)) at he
    rw [← hsg] at he
    unfold factor9
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨135, false, (338713/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,5,1) true hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (3,5,1)) ≤ (((338713/500000):ℚ):ℝ) at he
    rw [← hsg] at he
    unfold factor10
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨159, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,1,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,1,9)) at he
    rw [← hsg] at he
    unfold factor11
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨246, true, (190433/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,6) true hs (by decide) (by decide +kernel)
    change (((190433/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,6)) at he
    rw [← hsg] at he
    unfold factor12
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨478, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,7,8) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,7,8)) at he
    rw [← hsg] at he
    unfold factor13
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨679, true, (44203/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (6,7,9) true hs (by decide) (by decide +kernel)
    change (((44203/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (6,7,9)) at he
    rw [← hsg] at he
    unfold factor14
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨147, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,7)) at he
    rw [← hsg] at he
    unfold factor15
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨36, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,6)) at he
    rw [← hsg] at he
    unfold factor16
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨68, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,6,8) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,6,8)) at he
    rw [← hsg] at he
    unfold factor17
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨126, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,1,6) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,1,6)) at he
    rw [← hsg] at he
    unfold factor18
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨269, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,6,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,6,9)) at he
    rw [← hsg] at he
    unfold factor19
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨357, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,5,7) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,5,7)) at he
    rw [← hsg] at he
    unfold factor20
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨37, true, (354033/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,7) true hs (by decide) (by decide +kernel)
    change (((354033/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,7)) at he
    rw [← hsg] at he
    unfold factor21
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨47, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,7)) at he
    rw [← hsg] at he
    unfold factor22
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.1
    unfold factor23
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.projected_budgets.2.t2
    unfold factor24
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t4
    unfold factor25
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t1
    unfold factor26
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.order.1
    unfold factor27
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.order.2
    unfold factor28
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.contact_order
    unfold factor29
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have hr := quad_cost_clause p.domain hs (0,2,3,1) [6] false (by decide +kernel)
    change Clause.Holds (areaVars W) [(CoordinateRelation30.rel.index facts true).getD []] at hr
    have hel : (CoordinateRelation30.rel.index facts true).getD [] = (CoordinateRelation30.rel.terms.index facts).getD [] := by decide +kernel
    rw [hel] at hr
    have hrel := nonneg_of_index_clause (p := CoordinateRelation30.rel.terms) hs (by decide +kernel) hr
    unfold factor30
    norm_num [CoordinateRelation30.rel,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]
  · have hr := quad_cost_clause p.domain hs (0,2,4,7) [6] false (by decide +kernel)
    change Clause.Holds (areaVars W) [(CoordinateRelation31.rel.index facts true).getD []] at hr
    have hel : (CoordinateRelation31.rel.index facts true).getD [] = (CoordinateRelation31.rel.terms.index facts).getD [] := by decide +kernel
    rw [hel] at hr
    have hrel := nonneg_of_index_clause (p := CoordinateRelation31.rel.terms) hs (by decide +kernel) hr
    unfold factor31
    norm_num [CoordinateRelation31.rel,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]
  · have he := hb (⟨12, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,1) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,1)) at he
    rw [← hsg] at he
    unfold factor32
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨124, true, (347/500)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,1) true hs (by decide) (by decide +kernel)
    change (((347/500):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,1)) at he
    rw [← hsg] at he
    unfold factor33
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨28, true, (311009/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,8) true hs (by decide) (by decide +kernel)
    change (((311009/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,8)) at he
    rw [← hsg] at he
    unfold factor34
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨24, true, (389333/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,4) true hs (by decide) (by decide +kernel)
    change (((389333/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,4)) at he
    rw [← hsg] at he
    unfold factor35
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨247, true, (81499/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,7) true hs (by decide) (by decide +kernel)
    change (((81499/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,7)) at he
    rw [← hsg] at he
    unfold factor36
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨467, true, (5301/50000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,6,7) false hs (by decide) (by decide +kernel)
    change (((5301/50000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,6,7)) at he
    rw [← hsg] at he
    unfold factor37
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.2.2
    unfold factor38
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have hr := quad_cost_clause p.domain hs (3,8,4,5) [7] false (by decide +kernel)
    change Clause.Holds (areaVars W) [(CoordinateRelation39.rel.index facts true).getD []] at hr
    have hel : (CoordinateRelation39.rel.index facts true).getD [] = (CoordinateRelation39.rel.terms.index facts).getD [] := by decide +kernel
    rw [hel] at hr
    have hrel := nonneg_of_index_clause (p := CoordinateRelation39.rel.terms) hs (by decide +kernel) hr
    unfold factor39
    norm_num [CoordinateRelation39.rel,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]

def terminalBox : Box := [((97419/500000),(157197/500000)), ((271057/1000000),(309473/1000000)), ((21333/31250),(711463/1000000)), ((330291/500000),(713769/1000000)), ((639793/1000000),(333317/500000)), ((335267/500000),(735087/1000000)), ((271057/1000000),(309473/1000000)), ((3204/15625),(157197/500000)), ((713227/1000000),(776241/1000000)), ((561537/1000000),(654101/1000000)), ((973159/1000000),1), ((167469/500000),(98827/250000)), ((91781/250000),(445513/1000000)), ((240693/250000),1)]

def box0 : Box := [((129111/1000000),(415363/1000000)), ((126573/1000000),(262661/500000)), ((534133/1000000),(413727/500000)), ((227411/500000),(33827/40000)), ((88893/200000),(33827/40000)), ((137793/250000),(13608/15625)), ((86137/500000),(567383/1000000)), ((14447/100000),(415363/1000000)), ((197971/500000),(220/251)), ((21937/62500),(192253/250000)), ((389141/500000),1), ((306691/1000000),(31657/55000)), ((123981/500000),(31657/55000)), ((725151/1000000),1)]
def cutGroup0 : List Cut := [⟨0,0,true,(129111/1000000)⟩, ⟨1,1,true,(126573/1000000)⟩, ⟨2,11,true,(306691/1000000)⟩, ⟨3,3,true,(227411/500000)⟩, ⟨4,5,true,(137793/250000)⟩, ⟨5,1,false,(262661/500000)⟩, ⟨6,12,true,(123981/500000)⟩, ⟨7,2,false,(413727/500000)⟩]
theorem cutCheck0 : refineBox coordinateFactors BoundsRppmpm.Stage1.terminalBox cutGroup0 = some box0 := by
  decide +kernel

def box1 : Box := [((129111/1000000),(415363/1000000)), ((126573/1000000),(262661/500000)), ((534133/1000000),(413727/500000)), ((253159/500000),(33827/40000)), ((7112/15625),(12408/15625)), ((137793/250000),(414859/500000)), ((86137/500000),(567383/1000000)), ((14447/100000),(415363/1000000)), ((197971/500000),(220/251)), ((21937/62500),(192253/250000)), ((16633/20000),1), ((306691/1000000),(31657/55000)), ((123981/500000),(31657/55000)), ((80843/100000),1)]
def cutGroup1 : List Cut := [⟨7,3,true,(253159/500000)⟩, ⟨7,10,true,(406527/500000)⟩, ⟨8,10,true,(16633/20000)⟩, ⟨9,4,false,(817143/1000000)⟩, ⟨10,4,false,(12408/15625)⟩, ⟨11,4,true,(7112/15625)⟩, ⟨11,5,false,(414859/500000)⟩, ⟨11,13,true,(80843/100000)⟩]
theorem cutCheck1 : refineBox coordinateFactors box0 cutGroup1 = some box1 := by
  decide +kernel

def box2 : Box := [((129111/1000000),(415363/1000000)), ((126573/1000000),(262661/500000)), ((534133/1000000),(413727/500000)), ((253159/500000),(33827/40000)), ((7112/15625),(12408/15625)), ((137793/250000),(414859/500000)), ((88159/500000),(226431/500000)), ((157461/1000000),(20433/50000)), ((198607/500000),(413727/500000)), ((21937/62500),(374961/500000)), ((16633/20000),1), ((306691/1000000),(31657/55000)), ((123981/500000),(31657/55000)), ((80843/100000),1)]
def cutGroup2 : List Cut := [⟨12,6,false,(67327/125000)⟩, ⟨13,8,false,(413727/500000)⟩, ⟨14,8,true,(198607/500000)⟩, ⟨15,9,false,(374961/500000)⟩, ⟨16,7,true,(157461/1000000)⟩, ⟨17,7,false,(20433/50000)⟩, ⟨18,6,true,(88159/500000)⟩, ⟨19,6,false,(226431/500000)⟩]
theorem cutCheck2 : refineBox coordinateFactors box1 cutGroup2 = some box2 := by
  decide +kernel

def box3 : Box := [((13269/100000),(415363/1000000)), ((133423/1000000),(226431/500000)), ((534133/1000000),(822189/1000000)), ((253159/500000),(414859/500000)), ((7112/15625),(12408/15625)), ((137793/250000),(414859/500000)), ((88159/500000),(226431/500000)), ((157461/1000000),(20433/50000)), ((113583/200000),(413727/500000)), ((109083/250000),(374961/500000)), ((16633/20000),1), ((306691/1000000),(31657/55000)), ((123981/500000),(31657/55000)), ((80843/100000),1)]
def cutGroup3 : List Cut := [⟨20,8,true,(113583/200000)⟩, ⟨21,9,true,(213929/500000)⟩, ⟨22,9,true,(109083/250000)⟩, ⟨23,3,false,(414859/500000)⟩, ⟨24,0,true,(13269/100000)⟩, ⟨25,2,false,(822189/1000000)⟩, ⟨26,1,true,(133423/1000000)⟩, ⟨27,1,false,(226431/500000)⟩]
theorem cutCheck3 : refineBox coordinateFactors box2 cutGroup3 = some box3 := by
  decide +kernel

def box4 : Box := [((8439/62500),(20433/50000)), ((133871/1000000),(226431/500000)), ((140621/250000),(822189/1000000)), ((253159/500000),(12408/15625)), ((253159/500000),(12408/15625)), ((113527/200000),(414859/500000)), ((88159/500000),(226431/500000)), ((157461/1000000),(20433/50000)), ((113583/200000),(413727/500000)), ((92047/200000),(374961/500000)), ((16633/20000),1), ((306691/1000000),(31657/55000)), ((123981/500000),(31657/55000)), ((80843/100000),1)]
def cutGroup4 : List Cut := [⟨28,0,false,(20433/50000)⟩, ⟨29,3,false,(12408/15625)⟩, ⟨29,4,true,(253159/500000)⟩, ⟨30,2,true,(140621/250000)⟩, ⟨30,5,true,(113527/200000)⟩, ⟨31,9,true,(92047/200000)⟩, ⟨0,0,true,(8439/62500)⟩, ⟨32,1,true,(133871/1000000)⟩]
theorem cutCheck4 : refineBox coordinateFactors box3 cutGroup4 = some box4 := by
  decide +kernel

def box5 : Box := [((8439/62500),(407657/1000000)), ((133871/1000000),(226431/500000)), ((140621/250000),(402461/500000)), ((105989/200000),(12408/15625)), ((253159/500000),(12408/15625)), ((305569/500000),(414859/500000)), ((88159/500000),(226431/500000)), ((157461/1000000),(20433/50000)), ((113583/200000),(413727/500000)), ((92047/200000),(374961/500000)), ((219821/250000),1), ((158691/500000),(31657/55000)), ((160641/500000),(31657/55000)), ((80843/100000),1)]
def cutGroup5 : List Cut := [⟨2,11,true,(158691/500000)⟩, ⟨4,0,false,(407657/1000000)⟩, ⟨33,5,true,(305569/500000)⟩, ⟨6,12,true,(160641/500000)⟩, ⟨7,2,false,(402461/500000)⟩, ⟨7,3,true,(105989/200000)⟩, ⟨7,10,true,(854457/1000000)⟩, ⟨8,10,true,(219821/250000)⟩]
theorem cutCheck5 : refineBox coordinateFactors box4 cutGroup5 = some box5 := by
  decide +kernel

def box6 : Box := [((8439/62500),(407657/1000000)), ((133871/1000000),(226431/500000)), ((140621/250000),(402461/500000)), ((105989/200000),(12408/15625)), ((560441/1000000),(750563/1000000)), ((305569/500000),(783359/1000000)), ((88159/500000),(226431/500000)), ((157461/1000000),(20433/50000)), ((113583/200000),(402461/500000)), ((92047/200000),(139803/200000)), ((219821/250000),1), ((158691/500000),(31657/55000)), ((160641/500000),(127851/250000)), ((901499/1000000),1)]
def cutGroup6 : List Cut := [⟨9,4,false,(779379/1000000)⟩, ⟨10,4,false,(750563/1000000)⟩, ⟨11,4,true,(560441/1000000)⟩, ⟨11,5,false,(783359/1000000)⟩, ⟨11,12,false,(127851/250000)⟩, ⟨11,13,true,(901499/1000000)⟩, ⟨13,8,false,(402461/500000)⟩, ⟨15,9,false,(139803/200000)⟩]
theorem cutCheck6 : refineBox coordinateFactors box5 cutGroup6 = some box6 := by
  decide +kernel

def box7 : Box := [((34647/250000),(407657/1000000)), ((133871/1000000),(226431/500000)), ((140621/250000),(402461/500000)), ((105989/200000),(783359/1000000)), ((560441/1000000),(750563/1000000)), ((305569/500000),(783359/1000000)), ((185821/1000000),(76547/200000)), ((43649/250000),(24419/62500)), ((130811/200000),(402461/500000)), ((121581/250000),(139803/200000)), ((219821/250000),1), ((158691/500000),(31657/55000)), ((160641/500000),(127851/250000)), ((901499/1000000),1)]
def cutGroup7 : List Cut := [⟨16,7,true,(43649/250000)⟩, ⟨17,7,false,(24419/62500)⟩, ⟨18,6,true,(185821/1000000)⟩, ⟨19,6,false,(76547/200000)⟩, ⟨20,8,true,(130811/200000)⟩, ⟨22,9,true,(121581/250000)⟩, ⟨23,3,false,(783359/1000000)⟩, ⟨24,0,true,(34647/250000)⟩]
theorem cutCheck7 : refineBox coordinateFactors box6 cutGroup7 = some box7 := by
  decide +kernel

def box8 : Box := [((34647/250000),(24419/62500)), ((144237/1000000),(76547/200000)), ((59869/100000),(40021/50000)), ((105989/200000),(750563/1000000)), ((560441/1000000),(750563/1000000)), ((305569/500000),(783359/1000000)), ((185821/1000000),(76547/200000)), ((43649/250000),(24419/62500)), ((130811/200000),(402461/500000)), ((243389/500000),(139803/200000)), ((219821/250000),1), ((158691/500000),(142699/250000)), ((160641/500000),(127851/250000)), ((901499/1000000),1)]
def cutGroup8 : List Cut := [⟨25,2,false,(40021/50000)⟩, ⟨25,11,false,(142699/250000)⟩, ⟨26,1,true,(144237/1000000)⟩, ⟨27,1,false,(76547/200000)⟩, ⟨28,0,false,(24419/62500)⟩, ⟨29,3,false,(750563/1000000)⟩, ⟨30,2,true,(59869/100000)⟩, ⟨31,9,true,(243389/500000)⟩]
theorem cutCheck8 : refineBox coordinateFactors box7 cutGroup8 = some box8 := by
  decide +kernel

def box9 : Box := [((20669/125000),(180649/500000)), ((92949/500000),(76547/200000)), ((59869/100000),(40021/50000)), ((105989/200000),(750563/1000000)), ((560441/1000000),(750563/1000000)), ((41183/62500),(783359/1000000)), ((185821/1000000),(76547/200000)), ((43649/250000),(24419/62500)), ((130811/200000),(402461/500000)), ((243389/500000),(139803/200000)), ((219821/250000),1), ((167469/500000),(142699/250000)), ((91781/250000),(127851/250000)), ((901499/1000000),1)]
def cutGroup9 : List Cut := [⟨0,0,true,(4429/31250)⟩, ⟨34,0,true,(18741/125000)⟩, ⟨35,0,true,(20669/125000)⟩, ⟨1,1,true,(92949/500000)⟩, ⟨2,11,true,(167469/500000)⟩, ⟨4,0,false,(180649/500000)⟩, ⟨33,5,true,(41183/62500)⟩, ⟨6,12,true,(91781/250000)⟩]
theorem cutCheck9 : refineBox coordinateFactors box8 cutGroup9 = some box9 := by
  decide +kernel

def box10 : Box := [((20669/125000),(180649/500000)), ((92949/500000),(76547/200000)), ((59869/100000),(93547/125000)), ((566679/1000000),(750563/1000000)), ((560441/1000000),(359091/500000)), ((41183/62500),(783359/1000000)), ((185821/1000000),(76547/200000)), ((43649/250000),(24419/62500)), ((130811/200000),(402461/500000)), ((243389/500000),(139803/200000)), ((463987/500000),1), ((167469/500000),(259411/500000)), ((91781/250000),(127851/250000)), ((901499/1000000),1)]
def cutGroup10 : List Cut := [⟨7,2,false,(776241/1000000)⟩, ⟨7,3,true,(566679/1000000)⟩, ⟨7,10,true,(901681/1000000)⟩, ⟨7,11,false,(259411/500000)⟩, ⟨8,2,false,(93547/125000)⟩, ⟨8,10,true,(463987/500000)⟩, ⟨9,4,false,(737633/1000000)⟩, ⟨10,4,false,(359091/500000)⟩]
theorem cutCheck10 : refineBox coordinateFactors box9 cutGroup10 = some box10 := by
  decide +kernel

def box11 : Box := [((20669/125000),(180649/500000)), ((92949/500000),(76547/200000)), ((59869/100000),(93547/125000)), ((578721/1000000),(750563/1000000)), ((639793/1000000),(359091/500000)), ((41183/62500),(735087/1000000)), ((185821/1000000),(76547/200000)), ((43649/250000),(24419/62500)), ((130811/200000),(776241/1000000)), ((259221/500000),(139803/200000)), ((463987/500000),1), ((167469/500000),(96347/200000)), ((91781/250000),(445513/1000000)), ((240693/250000),1)]
def cutGroup11 : List Cut := [⟨11,4,true,(639793/1000000)⟩, ⟨11,5,false,(735087/1000000)⟩, ⟨11,12,false,(445513/1000000)⟩, ⟨11,13,true,(240693/250000)⟩, ⟨13,3,true,(578721/1000000)⟩, ⟨13,8,false,(776241/1000000)⟩, ⟨13,11,false,(96347/200000)⟩, ⟨36,9,true,(259221/500000)⟩]
theorem cutCheck11 : refineBox coordinateFactors box10 cutGroup11 = some box11 := by
  decide +kernel

def box12 : Box := [((90703/500000),(180649/500000)), ((271057/1000000),(76547/200000)), ((59869/100000),(93547/125000)), ((578721/1000000),(750563/1000000)), ((639793/1000000),(359091/500000)), ((41183/62500),(735087/1000000)), ((46581/200000),(309473/1000000)), ((3204/15625),(157197/500000)), ((130811/200000),(776241/1000000)), ((523987/1000000),(654101/1000000)), ((463987/500000),1), ((167469/500000),(96347/200000)), ((91781/250000),(445513/1000000)), ((240693/250000),1)]
def cutGroup12 : List Cut := [⟨37,9,true,(523987/1000000)⟩, ⟨15,9,false,(654101/1000000)⟩, ⟨16,7,true,(3204/15625)⟩, ⟨17,0,true,(90703/500000)⟩, ⟨17,7,false,(157197/500000)⟩, ⟨18,6,true,(46581/200000)⟩, ⟨19,1,true,(271057/1000000)⟩, ⟨19,6,false,(309473/1000000)⟩]
theorem cutCheck12 : refineBox coordinateFactors box11 cutGroup12 = some box12 := by
  decide +kernel

def box13 : Box := [((97419/500000),(180649/500000)), ((271057/1000000),(309473/1000000)), ((639793/1000000),(93547/125000)), ((296561/500000),(713769/1000000)), ((639793/1000000),(359091/500000)), ((41183/62500),(735087/1000000)), ((46581/200000),(309473/1000000)), ((3204/15625),(157197/500000)), ((713227/1000000),(776241/1000000)), ((557781/1000000),(654101/1000000)), ((463987/500000),1), ((167469/500000),(91117/200000)), ((91781/250000),(445513/1000000)), ((240693/250000),1)]
def cutGroup13 : List Cut := [⟨20,8,true,(713227/1000000)⟩, ⟨22,3,false,(713769/1000000)⟩, ⟨22,9,true,(557781/1000000)⟩, ⟨38,2,true,(639793/1000000)⟩, ⟨24,0,true,(97419/500000)⟩, ⟨25,3,true,(296561/500000)⟩, ⟨25,11,false,(91117/200000)⟩, ⟨27,1,false,(309473/1000000)⟩]
theorem cutCheck13 : refineBox coordinateFactors box12 cutGroup13 = some box13 := by
  decide +kernel

def box14 : Box := [((97419/500000),(157197/500000)), ((271057/1000000),(309473/1000000)), ((21333/31250),(711463/1000000)), ((330291/500000),(713769/1000000)), ((639793/1000000),(333317/500000)), ((335267/500000),(735087/1000000)), ((271057/1000000),(309473/1000000)), ((3204/15625),(157197/500000)), ((713227/1000000),(776241/1000000)), ((561537/1000000),(654101/1000000)), ((463987/500000),1), ((167469/500000),(91117/200000)), ((91781/250000),(445513/1000000)), ((240693/250000),1)]
def cutGroup14 : List Cut := [⟨27,6,true,(271057/1000000)⟩, ⟨28,0,false,(157197/500000)⟩, ⟨30,2,true,(21333/31250)⟩, ⟨30,5,true,(335267/500000)⟩, ⟨31,9,true,(561537/1000000)⟩, ⟨39,2,false,(711463/1000000)⟩, ⟨39,3,true,(330291/500000)⟩, ⟨39,4,false,(333317/500000)⟩]
theorem cutCheck14 : refineBox coordinateFactors box13 cutGroup14 = some box14 := by
  decide +kernel

def cutGroup15 : List Cut := [⟨39,10,true,(973159/1000000)⟩, ⟨39,11,false,(98827/250000)⟩]
theorem cutCheck15 : refineBox coordinateFactors box14 cutGroup15 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : MixedSigns.AB_EF.RegionalPlacement .good a h b c e f X) (hbox : BoundsRppmpm.Stage1.terminalBox.Holds (coords a h b c e f X))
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
  have hbox := refineBox_sound hbox hf cutCheck9
  have hbox := refineBox_sound hbox hf cutCheck10
  have hbox := refineBox_sound hbox hf cutCheck11
  have hbox := refineBox_sound hbox hf cutCheck12
  have hbox := refineBox_sound hbox hf cutCheck13
  have hbox := refineBox_sound hbox hf cutCheck14
  have hbox := refineBox_sound hbox hf cutCheck15
  exact hbox

theorem phaseOne_box (p : MixedSigns.AB_EF.RegionalPlacement .good a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 0 4)
    (hbox : BoundsRppmpm.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAPR : OrientHolds true (Bracket.eval W (0,6,8)))
    (hBHP : OrientHolds false (Bracket.eval W (2,1,6)))
    (hBPS : OrientHolds false (Bracket.eval W (2,6,9)))
    (hCFQ : OrientHolds false (Bracket.eval W (3,5,7)))
    (hFQR : OrientHolds true (Bracket.eval W (5,7,8))) : terminalBox.Holds (coords a h b c e f X) := by
  have hs := signs_hold p hc hbox hEHQ hACP hAEP hAPR hBHP hBPS hCFQ hFQR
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
  have hkept9 := retain_endpoints hstate8 retainChecked9
  have hstate9 := replayWithCorners_sound hs hx hr hkept9 checked9
  have hstate10 := replayWithCorners_sound hs hx hr hstate9 checked10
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
  have hkept43 := retain_endpoints hstate42 retainChecked43
  have hstate43 := replayWithCorners_sound hs hx hr hkept43 checked43
  have hstate44 := replayWithCorners_sound hs hx hr hstate43 checked44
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
  have hkept70 := retain_endpoints hstate69 retainChecked70
  have hstate70 := replayWithCorners_sound hs hx hr hkept70 checked70
  have hstate71 := replayWithCorners_sound hs hx hr hstate70 checked71
  have hstate72 := replayWithCorners_sound hs hx hr hstate71 checked72
  have hkept73 := retain_endpoints hstate72 retainChecked73
  have hstate73 := replayWithCorners_sound hs hx hr hkept73 checked73
  have hstate74 := replayWithCorners_sound hs hx hr hstate73 checked74
  exact coordinate_bounds p hbox hs hstate74


end Stage0

namespace Stage1

def facts : List SFact := [Bracket.fact (6,8,9) true, Bracket.fact (1,7,8) false, Bracket.fact (1,6,8) true, Bracket.fact (5,6,8) true, Bracket.fact (4,7,9) false, Bracket.fact (4,6,9) false, Bracket.fact (4,1,6) true, Bracket.fact (3,7,9) true, Bracket.fact (3,6,9) false, Bracket.fact (3,5,6) true, Bracket.fact (2,7,9) true, Bracket.fact (2,7,8) false, Bracket.fact (2,6,8) false, Bracket.fact (2,1,7) false, Bracket.fact (2,5,7) false, Bracket.fact (2,5,6) true, Bracket.fact (0,7,9) true, Bracket.fact (0,7,8) false, Bracket.fact (0,6,9) true, Bracket.fact (0,4,7) true, Bracket.fact (0,3,7) true, Bracket.fact (4,1,7) true, Bracket.fact (0,3,6) true, Bracket.fact (0,4,6) false, Bracket.fact (0,6,8) true, Bracket.fact (2,1,6) false, Bracket.fact (2,6,9) false, Bracket.fact (3,5,7) false, Bracket.fact (5,7,8) true] ++ base

theorem signs_hold (p : MixedSigns.AB_EF.RegionalPlacement .good a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 0 4)
    (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAPR : OrientHolds true (Bracket.eval W (0,6,8)))
    (hBHP : OrientHolds false (Bracket.eval W (2,1,6)))
    (hBPS : OrientHolds false (Bracket.eval W (2,6,9)))
    (hCFQ : OrientHolds false (Bracket.eval W (3,5,7)))
    (hFQR : OrientHolds true (Bracket.eval W (5,7,8))) : AllHold (SFact.Holds W) facts := by
  have hP := p.lower_in_radial_octagon
  have hQ := p.upper_in_radial_octagon
  let tb0 := Bracket.fact (4,1,7) true :: Bracket.fact (0,3,6) true :: Bracket.fact (0,4,6) false :: Bracket.fact (0,6,8) true :: Bracket.fact (2,1,6) false :: Bracket.fact (2,6,9) false :: Bracket.fact (3,5,7) false :: Bracket.fact (5,7,8) true :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) true hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,3,6) true hACP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,6) false hAEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,8) true hAPR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,1,6) false hBHP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,6,9) false hBPS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,5,7) false hCFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (5,7,8) true hFQR, base_holds p.toMixedPlacement hc⟩⟩⟩⟩⟩⟩⟩⟩
  have hf0 : SFact.Holds W (Bracket.fact (0,3,7) true) := by
    apply Bracket.fact_intro (0,3,7) true
    have hl := p.domain.abs_clearance (a := 0) (b := 3) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 7 false
            [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((-38929299477/100000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb1 := (Bracket.fact (0,3,7) true) :: tb0
  have ht1 : AllHold (SFact.Holds W) tb1 :=
    List.forall_mem_cons.mpr ⟨hf0,ht0⟩
  have hf1 : SFact.Holds W (Bracket.fact (0,4,7) true) := by
    apply Bracket.fact_intro (0,4,7) true
    have hl := p.domain.abs_clearance (a := 0) (b := 4) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 4 7 false
            [(-1,[9]), (1,[0]), (1,[3, 8]), (-1,[0, 8])] ((100589199/1600000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb2 := (Bracket.fact (0,4,7) true) :: tb1
  have ht2 : AllHold (SFact.Holds W) tb2 :=
    List.forall_mem_cons.mpr ⟨hf1,ht1⟩
  have hf2 : SFact.Holds W (Bracket.fact (0,6,9) true) := by
    apply Bracket.fact_intro (0,6,9) true
    have hl := p.domain.abs_clearance (a := 0) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 6 9 false
            [(-1,[6, 13]), (1,[0, 6]), (1,[7, 12]), (-1,[0, 12])] ((-15489013401/100000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb3 := (Bracket.fact (0,6,9) true) :: tb2
  have ht3 : AllHold (SFact.Holds W) tb3 :=
    List.forall_mem_cons.mpr ⟨hf2,ht2⟩
  have hf3 : SFact.Holds W (Bracket.fact (0,7,8) false) := by
    apply Bracket.fact_intro (0,7,8) false
    have hl := p.domain.abs_clearance (a := 0) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 7 8 true
            [(1,[8, 11]), (-1,[0, 8]), (-1,[9, 10]), (1,[0, 10])] ((-177700670463/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb4 := (Bracket.fact (0,7,8) false) :: tb3
  have ht4 : AllHold (SFact.Holds W) tb4 :=
    List.forall_mem_cons.mpr ⟨hf3,ht3⟩
  have hf4 : SFact.Holds W (Bracket.fact (0,7,9) true) := by
    apply Bracket.fact_intro (0,7,9) true
    have hl := p.domain.abs_clearance (a := 0) (b := 7) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 7 9 false
            [(-1,[8, 13]), (1,[0, 8]), (1,[9, 12]), (-1,[0, 12])] ((-62219362223/200000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb5 := (Bracket.fact (0,7,9) true) :: tb4
  have ht5 : AllHold (SFact.Holds W) tb5 :=
    List.forall_mem_cons.mpr ⟨hf4,ht4⟩
  have hf5 : SFact.Holds W (Bracket.fact (2,5,6) true) := by
    apply Bracket.fact_intro (2,5,6) true
    have hl := p.domain.abs_clearance (a := 2) (b := 5) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 5 6 false
            [(-1,[4, 7]), (1,[1, 7]), (1,[6]), (-1,[1])] ((-36323759/976562500))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb6 := (Bracket.fact (2,5,6) true) :: tb5
  have ht6 : AllHold (SFact.Holds W) tb6 :=
    List.forall_mem_cons.mpr ⟨hf5,ht5⟩
  have hf6 : SFact.Holds W (Bracket.fact (2,5,7) false) := by
    apply Bracket.fact_intro (2,5,7) false
    have hl := p.domain.abs_clearance (a := 2) (b := 5) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 5 7 true
            [(1,[4, 9]), (-1,[1, 9]), (-1,[8]), (1,[1])] ((-170134632739/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb7 := (Bracket.fact (2,5,7) false) :: tb6
  have ht7 : AllHold (SFact.Holds W) tb7 :=
    List.forall_mem_cons.mpr ⟨hf6,ht6⟩
  have hf7 : SFact.Holds W (Bracket.fact (2,1,7) false) := by
    apply Bracket.fact_intro (2,1,7) false
    have hl := p.domain.abs_clearance (a := 2) (b := 1) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 1 7 true
            [(-1,[1, 9]), (-1,[5, 8]), (1,[1, 5])] ((-444511324637/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb8 := (Bracket.fact (2,1,7) false) :: tb7
  have ht8 : AllHold (SFact.Holds W) tb8 :=
    List.forall_mem_cons.mpr ⟨hf7,ht7⟩
  have hf8 : SFact.Holds W (Bracket.fact (2,6,8) false) := by
    apply Bracket.fact_intro (2,6,8) false
    have hl := p.domain.abs_clearance (a := 2) (b := 6) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 6 8 true
            [(1,[6, 11]), (-1,[1, 11]), (-1,[7, 10]), (1,[1, 7])] ((-2012251181/15625000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb9 := (Bracket.fact (2,6,8) false) :: tb8
  have ht9 : AllHold (SFact.Holds W) tb9 :=
    List.forall_mem_cons.mpr ⟨hf8,ht8⟩
  have hf9 : SFact.Holds W (Bracket.fact (2,7,8) false) := by
    apply Bracket.fact_intro (2,7,8) false
    have hl := p.domain.abs_clearance (a := 2) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 7 8 true
            [(1,[8, 11]), (-1,[1, 11]), (-1,[9, 10]), (1,[1, 9])] ((-94083560419/500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb10 := (Bracket.fact (2,7,8) false) :: tb9
  have ht10 : AllHold (SFact.Holds W) tb10 :=
    List.forall_mem_cons.mpr ⟨hf9,ht9⟩
  have hf10 : SFact.Holds W (Bracket.fact (2,7,9) true) := by
    apply Bracket.fact_intro (2,7,9) true
    have hl := p.domain.abs_clearance (a := 2) (b := 7) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 7 9 false
            [(-1,[8, 13]), (1,[1, 13]), (1,[9, 12]), (-1,[1, 9])] ((-4683424157/15625000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb11 := (Bracket.fact (2,7,9) true) :: tb10
  have ht11 : AllHold (SFact.Holds W) tb11 :=
    List.forall_mem_cons.mpr ⟨hf10,ht10⟩
  have hf11 : SFact.Holds W (Bracket.fact (3,5,6) true) := by
    apply Bracket.fact_intro (3,5,6) true
    have hl := p.domain.abs_clearance (a := 3) (b := 5) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 6 false
            [(-1,[4, 7]), (1,[2, 7]), (1,[6]), (-1,[2])] ((-179853564989/500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb12 := (Bracket.fact (3,5,6) true) :: tb11
  have ht12 : AllHold (SFact.Holds W) tb12 :=
    List.forall_mem_cons.mpr ⟨hf11,ht11⟩
  have hf12 : SFact.Holds W (Bracket.fact (3,6,9) false) := by
    apply Bracket.fact_intro (3,6,9) false
    have hl := p.domain.abs_clearance (a := 3) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 6 9 true
            [(1,[6, 13]), (-1,[2, 13]), (-1,[7, 12]), (1,[2, 7])] ((-65022193917/250000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb13 := (Bracket.fact (3,6,9) false) :: tb12
  have ht13 : AllHold (SFact.Holds W) tb13 :=
    List.forall_mem_cons.mpr ⟨hf12,ht12⟩
  have hf13 : SFact.Holds W (Bracket.fact (3,7,9) true) := by
    apply Bracket.fact_intro (3,7,9) true
    have hl := p.domain.abs_clearance (a := 3) (b := 7) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 7 9 false
            [(-1,[8, 13]), (1,[2, 13]), (1,[9, 12]), (-1,[2, 9])] ((-75519547479/500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb14 := (Bracket.fact (3,7,9) true) :: tb13
  have ht14 : AllHold (SFact.Holds W) tb14 :=
    List.forall_mem_cons.mpr ⟨hf13,ht13⟩
  have hf14 : SFact.Holds W (Bracket.fact (4,1,6) true) := by
    apply Bracket.fact_intro (4,1,6) true
    have hl := p.domain.abs_clearance (a := 4) (b := 1) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 1 6 false
            [(1,[7]), (1,[5, 6]), (-1,[5]), (-1,[3, 6])] ((-11033128897/31250000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb15 := (Bracket.fact (4,1,6) true) :: tb14
  have ht15 : AllHold (SFact.Holds W) tb15 :=
    List.forall_mem_cons.mpr ⟨hf14,ht14⟩
  have hf15 : SFact.Holds W (Bracket.fact (4,6,9) false) := by
    apply Bracket.fact_intro (4,6,9) false
    have hl := p.domain.abs_clearance (a := 4) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 6 9 true
            [(1,[6, 13]), (-1,[3, 6]), (-1,[13]), (-1,[7, 12]), (1,[7]), (1,[3, 12])] ((-196695770103/500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb16 := (Bracket.fact (4,6,9) false) :: tb15
  have ht16 : AllHold (SFact.Holds W) tb16 :=
    List.forall_mem_cons.mpr ⟨hf15,ht15⟩
  have hf16 : SFact.Holds W (Bracket.fact (4,7,9) false) := by
    apply Bracket.fact_intro (4,7,9) false
    have hl := p.domain.abs_clearance (a := 4) (b := 7) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 7 9 true
            [(1,[8, 13]), (-1,[3, 8]), (-1,[13]), (-1,[9, 12]), (1,[9]), (1,[3, 12])] ((-71211362457/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb17 := (Bracket.fact (4,7,9) false) :: tb16
  have ht17 : AllHold (SFact.Holds W) tb17 :=
    List.forall_mem_cons.mpr ⟨hf16,ht16⟩
  have hf17 : SFact.Holds W (Bracket.fact (5,6,8) true) := by
    apply Bracket.fact_intro (5,6,8) true
    have hl := p.domain.abs_clearance (a := 5) (b := 6) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 6 8 false
            [(-1,[6, 11]), (1,[6]), (1,[4, 11]), (1,[7, 10]), (-1,[4, 7]), (-1,[10])] ((-213063889281/500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb18 := (Bracket.fact (5,6,8) true) :: tb17
  have ht18 : AllHold (SFact.Holds W) tb18 :=
    List.forall_mem_cons.mpr ⟨hf17,ht17⟩
  have hf18 : SFact.Holds W (Bracket.fact (1,6,8) true) := by
    apply Bracket.fact_intro (1,6,8) true
    have hl := p.domain.abs_clearance (a := 1) (b := 6) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 1 6 8 false
            [(-1,[6, 11]), (1,[5, 6]), (1,[7, 10]), (-1,[5, 10])] ((-30340368169/125000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb19 := (Bracket.fact (1,6,8) true) :: tb18
  have ht19 : AllHold (SFact.Holds W) tb19 :=
    List.forall_mem_cons.mpr ⟨hf18,ht18⟩
  have hf19 : SFact.Holds W (Bracket.fact (1,7,8) false) := by
    apply Bracket.fact_intro (1,7,8) false
    have hl := p.domain.abs_clearance (a := 1) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 1 7 8 true
            [(1,[8, 11]), (-1,[5, 8]), (-1,[9, 10]), (1,[5, 10])] ((-68789556833/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb20 := (Bracket.fact (1,7,8) false) :: tb19
  have ht20 : AllHold (SFact.Holds W) tb20 :=
    List.forall_mem_cons.mpr ⟨hf19,ht19⟩
  have hf20 : SFact.Holds W (Bracket.fact (6,8,9) true) := by
    apply Bracket.fact_intro (6,8,9) true
    have hl := p.domain.abs_clearance (a := 6) (b := 8) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 6 8 9 false
            [(-1,[10, 13]), (1,[7, 10]), (1,[6, 13]), (1,[11, 12]), (-1,[6, 11]), (-1,[7, 12])] ((-104827965187/250000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb21 := (Bracket.fact (6,8,9) true) :: tb20
  have ht21 : AllHold (SFact.Holds W) tb21 :=
    List.forall_mem_cons.mpr ⟨hf20,ht20⟩
  exact ht21

theorem excluded (p : MixedSigns.AB_EF.RegionalPlacement .good a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 0 4)
    (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAPR : OrientHolds true (Bracket.eval W (0,6,8)))
    (hBHP : OrientHolds false (Bracket.eval W (2,1,6)))
    (hBPS : OrientHolds false (Bracket.eval W (2,6,9)))
    (hCFQ : OrientHolds false (Bracket.eval W (3,5,7)))
    (hFQR : OrientHolds true (Bracket.eval W (5,7,8))) : False := by
  have hp := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 7 8 9 true
      [(1,[10, 13]), (-1,[9, 10]), (-1,[8, 13]), (-1,[11, 12]), (1,[8, 11]), (1,[9, 12])] ((81237519393/1000000000000))
      (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
      (by decide +kernel) (by decide +kernel) hbox
  have hn := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 7 8 9 false
      [(-1,[10, 13]), (1,[9, 10]), (1,[8, 13]), (1,[11, 12]), (-1,[8, 11]), (-1,[9, 12])] ((69792133093/1000000000000))
      (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
      (by decide +kernel) (by decide +kernel) hbox
  have hm := p.domain.abs_clearance (a := 7) (b := 8) (c := 9)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  change (93/1000:ℝ) ≤ |sarea (W 7) (W 8) (W 9)| at hm
  norm_num [vertices,sixConfig,nConfig] at hm hp hn
  rw [le_abs] at hm
  rcases hm with h | h <;> linarith only [h,hp,hn]


end Stage1

theorem excluded (p : MixedSigns.AB_EF.RegionalPlacement .good a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 0 4)
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAPR : OrientHolds true (Bracket.eval W (0,6,8)))
    (hBHP : OrientHolds false (Bracket.eval W (2,1,6)))
    (hBPS : OrientHolds false (Bracket.eval W (2,6,9)))
    (hCFQ : OrientHolds false (Bracket.eval W (3,5,7)))
    (hFQR : OrientHolds true (Bracket.eval W (5,7,8))) : False := by
  have hbox := BoundsRppmpm.bounds_hold p hc  hEHQ hACP hAEP hAPR hBHP
  have hbox := Stage0.phaseOne_box p hc hbox hEHQ hACP hAEP hAPR hBHP hBPS hCFQ hFQR
  exact Stage1.excluded p hc hbox hEHQ hACP hAEP hAPR hBHP hBPS hCFQ hFQR

end Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.AB_EF.RegionGood.Rppmpmmmp
