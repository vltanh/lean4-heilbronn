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
public import Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.ABEFlowyBoundsRpppmm

/-! The scalar contradiction of the AB/EF route Rpppmmm. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.AB_EF.RegionLowy.Rpppmmm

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

def facts : List SFact := [Bracket.fact (0,8,7) true, Bracket.fact (0,4,7) true, Bracket.fact (7,9,4) false, Bracket.fact (7,9,3) true, Bracket.fact (7,9,2) true, Bracket.fact (5,6,2) true, Bracket.fact (4,6,0) false, Bracket.fact (7,2,8) true, Bracket.fact (7,2,5) false, Bracket.fact (6,8,9) true, Bracket.fact (1,6,8) true, Bracket.fact (5,6,8) true, Bracket.fact (4,6,9) false, Bracket.fact (4,1,6) true, Bracket.fact (3,6,9) false, Bracket.fact (3,5,6) true, Bracket.fact (2,6,8) false, Bracket.fact (2,1,7) false, Bracket.fact (0,7,9) true, Bracket.fact (0,6,9) true, Bracket.fact (0,3,7) true, Bracket.fact (4,1,7) true, Bracket.fact (0,3,6) true, Bracket.fact (0,6,8) true, Bracket.fact (2,1,6) false, Bracket.fact (2,6,9) false, Bracket.fact (3,5,7) false] ++ base

theorem signs_hold (p : MixedSigns.AB_EF.RegionalPlacement .lowy a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 0 4)
    (hbox : BoundsRpppmm.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAPR : OrientHolds true (Bracket.eval W (0,6,8)))
    (hBHP : OrientHolds false (Bracket.eval W (2,1,6)))
    (hBPS : OrientHolds false (Bracket.eval W (2,6,9)))
    (hCFQ : OrientHolds false (Bracket.eval W (3,5,7))) : AllHold (SFact.Holds W) facts := by
  have hP := p.lower_in_radial_octagon
  have hQ := p.upper_in_radial_octagon
  let tb0 := Bracket.fact (4,1,7) true :: Bracket.fact (0,3,6) true :: Bracket.fact (0,6,8) true :: Bracket.fact (2,1,6) false :: Bracket.fact (2,6,9) false :: Bracket.fact (3,5,7) false :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) true hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,3,6) true hACP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,8) true hAPR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,1,6) false hBHP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,6,9) false hBPS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,5,7) false hCFQ, base_holds p.toMixedPlacement hc⟩⟩⟩⟩⟩⟩
  have hf0 : SFact.Holds W (Bracket.fact (0,3,7) true) := by
    apply Bracket.fact_intro (0,3,7) true
    have hl := p.domain.abs_clearance (a := 0) (b := 3) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpppmm.Stage1.terminalBox 0 3 7 false
            [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((-38907272511/250000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpppmm.Stage1.terminalBox 0 6 9 false
            [(-1,[6, 13]), (1,[0, 6]), (1,[7, 12]), (-1,[0, 12])] ((-169334849/88000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb2 := (Bracket.fact (0,6,9) true) :: tb1
  have ht2 : AllHold (SFact.Holds W) tb2 :=
    List.forall_mem_cons.mpr ⟨hf1,ht1⟩
  have hf2 : SFact.Holds W (Bracket.fact (0,7,9) true) := by
    apply Bracket.fact_intro (0,7,9) true
    have hl := p.domain.abs_clearance (a := 0) (b := 7) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpppmm.Stage1.terminalBox 0 7 9 false
            [(-1,[8, 13]), (1,[0, 8]), (1,[9, 12]), (-1,[0, 12])] ((46947517701/2200000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb3 := (Bracket.fact (0,7,9) true) :: tb2
  have ht3 : AllHold (SFact.Holds W) tb3 :=
    List.forall_mem_cons.mpr ⟨hf2,ht2⟩
  have hf3 : SFact.Holds W (Bracket.fact (2,1,7) false) := by
    apply Bracket.fact_intro (2,1,7) false
    have hl := p.domain.abs_clearance (a := 2) (b := 1) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpppmm.Stage1.terminalBox 2 1 7 true
            [(-1,[1, 9]), (-1,[5, 8]), (1,[1, 5])] ((-96003216031/500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb4 := (Bracket.fact (2,1,7) false) :: tb3
  have ht4 : AllHold (SFact.Holds W) tb4 :=
    List.forall_mem_cons.mpr ⟨hf3,ht3⟩
  have hf4 : SFact.Holds W (Bracket.fact (2,6,8) false) := by
    apply Bracket.fact_intro (2,6,8) false
    have hl := p.domain.abs_clearance (a := 2) (b := 6) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpppmm.Stage1.terminalBox 2 6 8 true
            [(1,[6, 11]), (-1,[1, 11]), (-1,[7, 10]), (1,[1, 7])] ((-40136248281/1375000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb5 := (Bracket.fact (2,6,8) false) :: tb4
  have ht5 : AllHold (SFact.Holds W) tb5 :=
    List.forall_mem_cons.mpr ⟨hf4,ht4⟩
  have hf5 : SFact.Holds W (Bracket.fact (3,5,6) true) := by
    apply Bracket.fact_intro (3,5,6) true
    have hl := p.domain.abs_clearance (a := 3) (b := 5) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpppmm.Stage1.terminalBox 3 5 6 false
            [(-1,[4, 7]), (1,[2, 7]), (1,[6]), (-1,[2])] ((-1588445261/7812500000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb6 := (Bracket.fact (3,5,6) true) :: tb5
  have ht6 : AllHold (SFact.Holds W) tb6 :=
    List.forall_mem_cons.mpr ⟨hf5,ht5⟩
  have hf6 : SFact.Holds W (Bracket.fact (3,6,9) false) := by
    apply Bracket.fact_intro (3,6,9) false
    have hl := p.domain.abs_clearance (a := 3) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpppmm.Stage1.terminalBox 3 6 9 true
            [(1,[6, 13]), (-1,[2, 13]), (-1,[7, 12]), (1,[2, 7])] ((-33189315049/500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb7 := (Bracket.fact (3,6,9) false) :: tb6
  have ht7 : AllHold (SFact.Holds W) tb7 :=
    List.forall_mem_cons.mpr ⟨hf6,ht6⟩
  have hf7 : SFact.Holds W (Bracket.fact (4,1,6) true) := by
    apply Bracket.fact_intro (4,1,6) true
    have hl := p.domain.abs_clearance (a := 4) (b := 1) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpppmm.Stage1.terminalBox 4 1 6 false
            [(1,[7]), (1,[5, 6]), (-1,[5]), (-1,[3, 6])] ((-26481992093/200000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpppmm.Stage1.terminalBox 4 6 9 true
            [(1,[6, 13]), (-1,[3, 6]), (-1,[13]), (-1,[7, 12]), (1,[7]), (1,[3, 12])] ((-538666861559/2750000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpppmm.Stage1.terminalBox 5 6 8 false
            [(-1,[6, 11]), (1,[6]), (1,[4, 11]), (1,[7, 10]), (-1,[4, 7]), (-1,[10])] ((-245811876747/1375000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb10 := (Bracket.fact (5,6,8) true) :: tb9
  have ht10 : AllHold (SFact.Holds W) tb10 :=
    List.forall_mem_cons.mpr ⟨hf9,ht9⟩
  have hf10 : SFact.Holds W (Bracket.fact (1,6,8) true) := by
    apply Bracket.fact_intro (1,6,8) true
    have hl := p.domain.abs_clearance (a := 1) (b := 6) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpppmm.Stage1.terminalBox 1 6 8 false
            [(-1,[6, 11]), (1,[5, 6]), (1,[7, 10]), (-1,[5, 10])] ((-13820754869/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb11 := (Bracket.fact (1,6,8) true) :: tb10
  have ht11 : AllHold (SFact.Holds W) tb11 :=
    List.forall_mem_cons.mpr ⟨hf10,ht10⟩
  have hf11 : SFact.Holds W (Bracket.fact (6,8,9) true) := by
    apply Bracket.fact_intro (6,8,9) true
    have hl := p.domain.abs_clearance (a := 6) (b := 8) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpppmm.Stage1.terminalBox 6 8 9 false
            [(-1,[10, 13]), (1,[7, 10]), (1,[6, 13]), (1,[11, 12]), (-1,[6, 11]), (-1,[7, 12])] ((-20058798773493/121000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb12 := (Bracket.fact (6,8,9) true) :: tb11
  have ht12 : AllHold (SFact.Holds W) tb12 :=
    List.forall_mem_cons.mpr ⟨hf11,ht11⟩
  let tb19 := (Bracket.fact (7,9,4) false) :: (Bracket.fact (7,9,3) true) :: (Bracket.fact (7,9,2) true) :: (Bracket.fact (5,6,2) true) :: (Bracket.fact (4,6,0) false) :: (Bracket.fact (7,2,8) true) :: (Bracket.fact (7,2,5) false) :: tb12
  have ht19 : AllHold (SFact.Holds W) tb19 :=
    applyExtremeSteps_sound p.toMixedPlacement.toPlacement hP hQ (steps := [⟨5, .central true, .hull 4, .hull 5, false, false⟩, ⟨3, .hull 6, .central true, .central false, false, true⟩, ⟨0, .hull 4, .central false, .hull 3, false, false⟩, ⟨1, .central false, .hull 4, .hull 5, false, true⟩, ⟨1, .hull 5, .central true, .hull 4, false, true⟩, ⟨2, .hull 4, .central true, .hull 3, false, true⟩, ⟨4, .central true, .hull 2, .hull 3, false, false⟩]) ht12 (by rfl)
  have hf19 : SFact.Holds W (Bracket.fact (0,4,7) true) := by
    have hout : ¬ InTriangle (W 7) (V 4) (V 0) (V 1) := by
      intro hfar
      have hnear := hc.triangle_at_entry hP (by simp) (by change V 1 ∈ _; simp) hfar
      have hc := p.two_triangle_cost (i := 4) (j := 0) (k := 1) (by decide) (by decide) (by decide) hnear hfar
      have hcap := p.long_triangle_caps.2.2.1
      rw [← sarea_cycle (V 4) (V 0) (V 1)] at hc
      exact (hcap.trans (by norm_num : (69/100:ℝ) < 347/500)).not_ge hc
    have h := negative_of_triangle_outside hout
      (p.actual_noncollinear 4 0 7 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (0,2,7)) (sg := true) ht19 (by decide)) (Bracket.read_sound (b := (2,4,7)) (sg := true) ht19 (by decide))
    apply Bracket.fact_intro (0,4,7) true
    change 0 < sarea (W 0) (W 4) (W 7)
    rw [sarea_swap₁₂]
    exact neg_pos.mpr h
  let tb20 := (Bracket.fact (0,4,7) true) :: tb19
  have ht20 : AllHold (SFact.Holds W) tb20 :=
    List.forall_mem_cons.mpr ⟨hf19,ht19⟩
  have hf20 : SFact.Holds W (Bracket.fact (0,8,7) true) := by
    apply Bracket.fact_intro (0,8,7) true
    exact p.entry_cap_outside (k := 0) hc hP hQ
      (p.interior 2).2.1 (p.interior 3).2.2.2 (by decide) (by decide)
  let tb21 := (Bracket.fact (0,8,7) true) :: tb20
  have ht21 : AllHold (SFact.Holds W) tb21 :=
    List.forall_mem_cons.mpr ⟨hf20,ht20⟩
  exact ht21

def seeds : List Endpoint := [⟨149, false, (5128436581/11000000000)⟩, ⟨145, false, (102223188881/200000000000)⟩, ⟨139, false, (7412217900707/11000000000000)⟩, ⟨358, false, (2953541813/6875000000)⟩, ⟨134, false, (826321/1000000)⟩, ⟨345, false, (6824926183/15625000000)⟩, ⟨129, false, (5940703705451/11000000000000)⟩, ⟨128, false, (4332199101961/5500000000000)⟩, ⟨125, false, (380005057819/500000000000)⟩, ⟨249, false, (387769360353/500000000000)⟩, ⟨124, false, (826321/1000000)⟩, ⟨18, false, (118597/200000)⟩, ⟨49, false, (348283656019/500000000000)⟩, ⟨14, false, (118597/200000)⟩, ⟨45, false, (12778194859/20000000000)⟩, ⟨38, false, (248026543579/440000000000)⟩, ⟨13, false, (99829854929/200000000000)⟩, ⟨35, false, (841757/1000000)⟩, ⟨34, false, (387379075711/500000000000)⟩, ⟨29, false, (208308121089/440000000000)⟩, ⟨28, false, (232472047713/440000000000)⟩, ⟨12, false, (44008856163/200000000000)⟩, ⟨25, false, (12132831441/20000000000)⟩, ⟨24, false, (310694803917/500000000000)⟩, ⟨169, true, (26181911293/250000000000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨469, true, (279/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨146, true, (279/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (173679/1000000)⟩, ⟨368, true, (101102777083/1000000000000)⟩, ⟨139, true, (281238265301/1000000000000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (8800073817/15625000000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (1961415863/10000000000)⟩, ⟨134, true, (97776811119/200000000000)⟩, ⟨345, true, (279/1000)⟩, ⟨289, true, (32652608350149/121000000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨128, true, (73755098521/200000000000)⟩, ⟨126, true, (93/1000)⟩, ⟨249, true, (1047382027709/2750000000000)⟩, ⟨248, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨239, true, (94342356793/500000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨235, true, (107909/500000)⟩, ⟨89, true, (3950427036099/15125000000000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨59, true, (93/1000)⟩, ⟨49, true, (279/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨45, true, (279/1000)⟩, ⟨39, true, (372673259669/1000000000000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨35, true, (357842113/625000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (279/1000)⟩]
theorem seeds_hold (p : MixedSigns.AB_EF.RegionalPlacement .lowy a h b c e f X) (hbox : BoundsRpppmm.Stage1.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (4,1,9) false (5128436581/11000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpppmm.Stage1.terminalBox 4 1 9 false
              [(1,[13]), (1,[5, 12]), (-1,[5]), (-1,[3, 12])] ((5128436581/11000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,5,1) true (102223188881/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpppmm.Stage1.terminalBox 4 5 1 true
              [(1,[4, 5]), (-1,[3, 4]), (-1,[5]), (1,[])] ((102223188881/200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,1,9) false (7412217900707/11000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpppmm.Stage1.terminalBox 3 1 9 false
              [(1,[2, 13]), (1,[5, 12]), (-1,[2, 5])] ((7412217900707/11000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,8) false (2953541813/6875000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpppmm.Stage1.terminalBox 3 5 8 false
              [(-1,[4, 11]), (1,[2, 11]), (1,[10]), (-1,[2])] ((2953541813/6875000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,1) true (826321/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpppmm.Stage1.terminalBox 3 4 1 true
              [(1,[5]), (-1,[2, 5]), (1,[2, 3])] ((826321/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,5) true (6824926183/15625000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpppmm.Stage1.terminalBox 3 4 5 true
              [(1,[]), (-1,[2]), (-1,[3, 4]), (1,[2, 3])] ((6824926183/15625000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,1,9) false (5940703705451/11000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpppmm.Stage1.terminalBox 2 1 9 false
              [(1,[1, 13]), (1,[5, 12]), (-1,[1, 5])] ((5940703705451/11000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,1,8) false (4332199101961/5500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpppmm.Stage1.terminalBox 2 1 8 false
              [(1,[1, 11]), (1,[5, 10]), (-1,[1, 5])] ((4332199101961/5500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,1) true (380005057819/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpppmm.Stage1.terminalBox 2 5 1 true
              [(1,[4, 5]), (-1,[1, 5]), (1,[1])] ((380005057819/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,9) true (387769360353/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpppmm.Stage1.terminalBox 2 4 9 true
              [(1,[13]), (-1,[1, 13]), (-1,[3, 12]), (1,[1, 3])] ((387769360353/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,1) true (826321/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpppmm.Stage1.terminalBox 2 4 1 true
              [(1,[5]), (-1,[1, 5]), (1,[1, 3])] ((826321/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,1,8) false (118597/200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpppmm.Stage1.terminalBox 0 1 8 false
              [(1,[5, 10]), (-1,[0, 10])] ((118597/200000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,9) true (348283656019/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpppmm.Stage1.terminalBox 0 4 9 true
              [(1,[13]), (-1,[0]), (-1,[3, 12]), (1,[0, 12])] ((348283656019/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,1) true (118597/200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpppmm.Stage1.terminalBox 0 4 1 true
              [(1,[5]), (-1,[0])] ((118597/200000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,5) true (12778194859/20000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpppmm.Stage1.terminalBox 0 4 5 true
              [(1,[]), (-1,[0]), (-1,[3, 4]), (1,[0, 4])] ((12778194859/20000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,8) true (248026543579/440000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpppmm.Stage1.terminalBox 0 3 8 true
              [(1,[2, 11]), (-1,[0, 2]), (1,[0, 10])] ((248026543579/440000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,1) true (99829854929/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpppmm.Stage1.terminalBox 0 3 1 true
              [(1,[2, 5]), (-1,[0, 2])] ((99829854929/200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,5) true (841757/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpppmm.Stage1.terminalBox 0 3 5 true
              [(1,[2]), (-1,[0, 2]), (1,[0, 4])] ((841757/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,4) true (387379075711/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpppmm.Stage1.terminalBox 0 3 4 true
              [(1,[2, 3]), (-1,[0, 2]), (1,[0])] ((387379075711/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,9) true (208308121089/440000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpppmm.Stage1.terminalBox 0 2 9 true
              [(1,[1, 13]), (-1,[0, 1]), (1,[0, 12])] ((208308121089/440000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,8) true (232472047713/440000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpppmm.Stage1.terminalBox 0 2 8 true
              [(1,[1, 11]), (-1,[0, 1]), (1,[0, 10])] ((232472047713/440000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,1) true (44008856163/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpppmm.Stage1.terminalBox 0 2 1 true
              [(1,[1, 5]), (-1,[0, 1])] ((44008856163/200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,5) true (12132831441/20000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpppmm.Stage1.terminalBox 0 2 5 true
              [(1,[1]), (-1,[0, 1]), (1,[0, 4])] ((12132831441/20000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,4) true (310694803917/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpppmm.Stage1.terminalBox 0 2 4 true
              [(1,[1, 3]), (-1,[0, 1]), (1,[0])] ((310694803917/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    floor_seed hs (1,6,9) true (26181911293/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpppmm.Stage1.terminalBox 1 6 9 false
              [(-1,[6, 13]), (1,[5, 6]), (1,[7, 12]), (-1,[5, 12])] ((-26181911293/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (5,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,6) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (4,5,1) true (173679/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpppmm.Stage1.terminalBox 4 5 1 false
              [(-1,[4, 5]), (1,[3, 4]), (1,[5]), (-1,[])] ((-173679/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,6,8) false (101102777083/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpppmm.Stage1.terminalBox 3 6 8 true
              [(1,[6, 11]), (-1,[2, 11]), (-1,[7, 10]), (1,[2, 7])] ((-101102777083/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,1,9) false (281238265301/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpppmm.Stage1.terminalBox 3 1 9 true
              [(-1,[2, 13]), (-1,[5, 12]), (1,[2, 5])] ((-281238265301/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,1,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,5,1) true (8800073817/15625000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpppmm.Stage1.terminalBox 3 5 1 false
              [(-1,[4, 5]), (1,[2, 5]), (-1,[2])] ((-8800073817/15625000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,4,6) true (1961415863/10000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpppmm.Stage1.terminalBox 3 4 6 false
              [(-1,[7]), (1,[2, 7]), (1,[3, 6]), (-1,[2, 3])] ((-1961415863/10000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,4,1) true (97776811119/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpppmm.Stage1.terminalBox 3 4 1 false
              [(-1,[5]), (1,[2, 5]), (-1,[2, 3])] ((-97776811119/200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,8,9) true (32652608350149/121000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpppmm.Stage1.terminalBox 2 8 9 false
              [(-1,[10, 13]), (1,[1, 13]), (1,[11, 12]), (-1,[1, 11])] ((-32652608350149/121000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,6,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,1,8) false (73755098521/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpppmm.Stage1.terminalBox 2 1 8 true
              [(-1,[1, 11]), (-1,[5, 10]), (1,[1, 5])] ((-73755098521/200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,4,9) true (1047382027709/2750000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpppmm.Stage1.terminalBox 2 4 9 false
              [(-1,[13]), (1,[1, 13]), (1,[3, 12]), (-1,[1, 3])] ((-1047382027709/2750000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,1) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,3,9) true (94342356793/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpppmm.Stage1.terminalBox 2 3 9 false
              [(-1,[2, 13]), (1,[1, 13])] ((-94342356793/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,1) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,3,5) true (107909/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpppmm.Stage1.terminalBox 2 3 5 false
              [(-1,[2]), (1,[1])] ((-107909/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,8,9) true (3950427036099/15125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpppmm.Stage1.terminalBox 0 8 9 false
              [(-1,[10, 13]), (1,[0, 10]), (1,[11, 12]), (-1,[0, 12])] ((-3950427036099/15125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,3,9) true (372673259669/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpppmm.Stage1.terminalBox 0 3 9 false
              [(-1,[2, 13]), (1,[0, 2]), (-1,[0, 12])] ((-372673259669/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,1) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,3,5) true (357842113/625000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpppmm.Stage1.terminalBox 0 3 5 false
              [(-1,[2]), (1,[0, 2]), (-1,[0, 4])] ((-357842113/625000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,4) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def rel : Relation := Relation.fan (0,3,4) 6
def clause : Clause := [[(1,[34]), (-1,[36]), (-1,[346]), (-1,[46])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C0

namespace C1
def rel : Relation := Relation.fan (0,3,8) 6
def clause : Clause := [[(1,[38]), (-1,[36]), (-1,[368]), (-1,[68])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.fan (0,4,1) 7
def clause : Clause := [[(1,[14]), (-1,[47]), (-1,[147]), (-1,[17])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.fan (2,1,9) 6
def clause : Clause := [[(1,[129]), (-1,[126]), (-1,[169]), (-1,[269])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.fan (3,4,5) 7
def clause : Clause := [[(1,[345]), (-1,[347]), (-1,[457]), (-1,[357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨0,3,6,8,9⟩
def clause : Clause := [[(-1,[36, 89]), (1,[38, 69]), (-1,[39, 68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨2,3,4,1,8⟩
def clause : Clause := [[(1,[234, 128]), (-1,[123, 248]), (-1,[238, 124])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨2,4,1,6,9⟩
def clause : Clause := [[(-1,[124, 269]), (1,[246, 129]), (-1,[249, 126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨2,1,6,8,9⟩
def clause : Clause := [[(-1,[126, 289]), (-1,[128, 269]), (1,[129, 268])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨3,0,4,5,8⟩
def clause : Clause := [[(1,[34, 358]), (-1,[35, 348]), (-1,[38, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨3,0,5,1,6⟩
def clause : Clause := [[(-1,[35, 136]), (1,[13, 356]), (-1,[36, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.plucker ⟨4,0,2,1,7⟩
def clause : Clause := [[(-1,[24, 147]), (1,[14, 247]), (-1,[47, 124])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.plucker ⟨4,0,3,1,7⟩
def clause : Clause := [[(-1,[34, 147]), (1,[14, 347]), (-1,[47, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.plucker ⟨4,0,3,7,8⟩
def clause : Clause := [[(-1,[34, 478]), (-1,[47, 348]), (1,[48, 347])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.plucker ⟨4,2,3,7,8⟩
def clause : Clause := [[(-1,[234, 478]), (-1,[247, 348]), (1,[248, 347])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.plucker ⟨4,3,6,7,8⟩
def clause : Clause := [[(-1,[346, 478]), (1,[347, 468]), (-1,[348, 467])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.plucker ⟨5,0,3,4,7⟩
def clause : Clause := [[(-1,[35, 457]), (-1,[45, 357]), (1,[57, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.plucker ⟨5,3,4,1,7⟩
def clause : Clause := [[(1,[345, 157]), (-1,[135, 457]), (-1,[357, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.plucker ⟨5,3,4,1,9⟩
def clause : Clause := [[(-1,[345, 159]), (-1,[135, 459]), (1,[359, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.plucker ⟨1,2,4,5,9⟩
def clause : Clause := [[(-1,[124, 159]), (1,[125, 149]), (-1,[129, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.plucker ⟨9,2,4,5,1⟩
def clause : Clause := [[(-1,[249, 159]), (1,[259, 149]), (-1,[129, 459])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.six 0 4 2 1 6 9
def clause : Clause := [[(-1,[126, 49]), (1,[169, 24]), (-1,[269, 14]), (-1,[129, 46])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.six 0 4 3 5 7 9
def clause : Clause := [[(-1,[357, 49]), (-1,[579, 34]), (1,[379, 45]), (-1,[359, 47])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.six 2 1 0 4 6 8
def clause : Clause := [[(1,[46, 128]), (-1,[468, 12]), (-1,[68, 124]), (-1,[48, 126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.six 2 6 3 5 1 9
def clause : Clause := [[(-1,[135, 269]), (-1,[159, 236]), (1,[139, 256]), (-1,[359, 126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.six 2 9 0 3 6 8
def clause : Clause := [[(-1,[36, 289]), (1,[368, 29]), (-1,[68, 239]), (-1,[38, 269])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.six 3 5 0 4 1 7
def clause : Clause := [[(-1,[14, 357]), (-1,[147, 35]), (1,[17, 345]), (-1,[47, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.six 3 5 0 4 7 9
def clause : Clause := [[(-1,[47, 359]), (-1,[479, 35]), (1,[79, 345]), (-1,[49, 357])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.six 3 5 2 4 7 9
def clause : Clause := [[(-1,[247, 359]), (-1,[479, 235]), (1,[279, 345]), (-1,[249, 357])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.six 3 5 4 1 6 7
def clause : Clause := [[(-1,[146, 357]), (1,[167, 345]), (-1,[467, 135]), (-1,[147, 356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.six 3 5 4 6 7 9
def clause : Clause := [[(-1,[467, 359]), (1,[679, 345]), (-1,[479, 356]), (-1,[469, 357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.six 4 7 0 3 5 8
def clause : Clause := [[(-1,[35, 478]), (-1,[358, 47]), (1,[58, 347]), (-1,[38, 457])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.six 5 7 2 3 4 1
def clause : Clause := [[(-1,[234, 157]), (1,[134, 257]), (-1,[124, 357]), (-1,[123, 457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.six 6 9 2 3 4 1
def clause : Clause := [[(-1,[234, 169]), (-1,[134, 269]), (1,[124, 369]), (-1,[123, 469])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.affine (0,2,6,9)
def clause : Clause := [[(-1,[26]), (-1,[69]), (1,[29]), (-1,[269])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.affine (0,3,4,6)
def clause : Clause := [[(1,[34]), (-1,[46]), (-1,[36]), (-1,[346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.affine (0,3,6,8)
def clause : Clause := [[(-1,[36]), (-1,[68]), (1,[38]), (-1,[368])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.affine (0,4,1,7)
def clause : Clause := [[(1,[14]), (-1,[17]), (-1,[47]), (-1,[147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C37

namespace C38
def rel : Relation := Relation.affine (0,4,7,9)
def clause : Clause := [[(-1,[47]), (-1,[79]), (1,[49]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C38

namespace C39
def rel : Relation := Relation.affine (2,4,5,7)
def clause : Clause := [[(1,[245]), (-1,[257]), (-1,[247]), (-1,[457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C39

namespace C40
def rel : Relation := Relation.affine (2,4,7,9)
def clause : Clause := [[(-1,[247]), (-1,[279]), (1,[249]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C40

namespace C41
def rel : Relation := Relation.affine (2,1,6,9)
def clause : Clause := [[(-1,[126]), (-1,[269]), (1,[129]), (-1,[169])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C41

namespace C42
def rel : Relation := Relation.affine (3,4,7,9)
def clause : Clause := [[(-1,[347]), (-1,[379]), (1,[349]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C42

namespace C43
def rel : Relation := Relation.affine (4,1,6,7)
def clause : Clause := [[(1,[146]), (-1,[467]), (-1,[147]), (-1,[167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C43

namespace C44
def rel : Relation := Relation.affine (4,6,7,9)
def clause : Clause := [[(-1,[467]), (-1,[479]), (1,[469]), (-1,[679])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C44

namespace C45
def rel : Relation := Relation.supportPent (0,1,9,5,4) false
def clause : Clause := [(rel.index facts true).getD []]
end C45

namespace C46
def terms : SignedPoly := [(1,[]),(-1,[(1,3,5)]),(-1,[(3,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C46

namespace C47
def terms : SignedPoly := [((-10137/20000),[]), (1,[(1,2,4)]), (1,[(2,6,7)]), (1,[(4,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C47

namespace C48
def rel : Relation := Relation.fan (0,2,4) 6
def clause : Clause := [[(1,[24]), (-1,[26]), (-1,[246]), (-1,[46])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C48

namespace C49
def rel : Relation := Relation.fan (0,3,1) 6
def clause : Clause := [[(1,[13]), (-1,[36]), (-1,[136]), (-1,[16])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C49

namespace C50
def rel : Relation := Relation.fan (0,4,9) 7
def clause : Clause := [[(1,[49]), (-1,[47]), (-1,[479]), (-1,[79])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C50

namespace C51
def rel : Relation := Relation.fan (2,4,9) 7
def clause : Clause := [[(1,[249]), (-1,[247]), (-1,[479]), (-1,[279])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C51

namespace C52
def rel : Relation := Relation.fan (2,1,7) 6
def clause : Clause := [[(1,[127]), (-1,[126]), (-1,[167]), (-1,[267])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C52

namespace C53
def rel : Relation := Relation.fan (3,4,1) 7
def clause : Clause := [[(1,[134]), (-1,[347]), (-1,[147]), (-1,[137])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C53

namespace C54
def rel : Relation := Relation.fan (4,5,6) 7
def clause : Clause := [[(1,[456]), (-1,[457]), (-1,[567]), (-1,[467])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C54

namespace C55
def rel : Relation := Relation.fan (4,1,6) 7
def clause : Clause := [[(1,[146]), (-1,[147]), (-1,[167]), (-1,[467])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C55

namespace C56
def rel : Relation := Relation.fan (4,6,9) 7
def clause : Clause := [[(1,[469]), (-1,[467]), (-1,[679]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C56

namespace C57
def rel : Relation := Relation.plucker ⟨2,3,4,1,9⟩
def clause : Clause := [[(-1,[234, 129]), (-1,[123, 249]), (1,[239, 124])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C57

namespace C58
def rel : Relation := Relation.plucker ⟨3,0,5,1,8⟩
def clause : Clause := [[(1,[35, 138]), (-1,[13, 358]), (-1,[38, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C58

namespace C59
def rel : Relation := Relation.plucker ⟨3,4,5,1,7⟩
def clause : Clause := [[(1,[345, 137]), (-1,[134, 357]), (-1,[347, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C59

namespace C60
def rel : Relation := Relation.plucker ⟨4,2,1,6,7⟩
def clause : Clause := [[(-1,[124, 467]), (-1,[246, 147]), (1,[247, 146])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C60

namespace C61
def rel : Relation := Relation.plucker ⟨5,0,3,1,9⟩
def clause : Clause := [[(-1,[35, 159]), (-1,[15, 359]), (1,[59, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C61

namespace C62
def rel : Relation := Relation.plucker ⟨5,0,3,7,9⟩
def clause : Clause := [[(-1,[35, 579]), (1,[57, 359]), (-1,[59, 357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C62

namespace C63
def rel : Relation := Relation.plucker ⟨6,2,4,1,9⟩
def clause : Clause := [[(1,[246, 169]), (-1,[126, 469]), (-1,[269, 146])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C63

namespace C64
def rel : Relation := Relation.plucker ⟨7,4,1,6,9⟩
def clause : Clause := [[(-1,[147, 679]), (-1,[467, 179]), (1,[479, 167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C64

namespace C65
def rel : Relation := Relation.six 0 6 3 4 5 8
def clause : Clause := [[(-1,[345, 68]), (-1,[458, 36]), (1,[358, 46]), (-1,[348, 56])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C65

namespace C66
def rel : Relation := Relation.six 2 1 0 4 6 9
def clause : Clause := [[(-1,[46, 129]), (-1,[469, 12]), (1,[69, 124]), (-1,[49, 126])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C66

namespace C67
def rel : Relation := Relation.six 2 6 0 3 4 8
def clause : Clause := [[(1,[34, 268]), (-1,[348, 26]), (-1,[48, 236]), (-1,[38, 246])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C67

namespace C68
def rel : Relation := Relation.six 2 6 4 5 1 9
def clause : Clause := [[(-1,[145, 269]), (-1,[159, 246]), (1,[149, 256]), (-1,[459, 126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C68

namespace C69
def rel : Relation := Relation.six 2 7 4 5 1 9
def clause : Clause := [[(1,[145, 279]), (-1,[159, 247]), (-1,[149, 257]), (-1,[459, 127])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C69

namespace C70
def rel : Relation := Relation.six 2 9 0 3 4 6
def clause : Clause := [[(-1,[34, 269]), (1,[346, 29]), (-1,[46, 239]), (-1,[36, 249])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C70

namespace C71
def rel : Relation := Relation.six 4 1 2 3 5 7
def clause : Clause := [[(-1,[235, 147]), (-1,[357, 124]), (1,[257, 134]), (-1,[237, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C71

namespace C72
def rel : Relation := Relation.six 4 7 0 3 1 8
def clause : Clause := [[(-1,[13, 478]), (-1,[138, 47]), (1,[18, 347]), (-1,[38, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C72

namespace C73
def rel : Relation := Relation.six 6 7 2 3 4 1
def clause : Clause := [[(-1,[234, 167]), (-1,[134, 267]), (1,[124, 367]), (-1,[123, 467])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C73

namespace C74
def rel : Relation := Relation.affine (0,2,4,1)
def clause : Clause := [[(-1,[24]), (-1,[14]), (1,[12]), (1,[124])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C74

namespace C75
def rel : Relation := Relation.affine (0,2,6,8)
def clause : Clause := [[(-1,[26]), (-1,[68]), (1,[28]), (-1,[268])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C75

namespace C76
def rel : Relation := Relation.affine (0,3,6,7)
def clause : Clause := [[(-1,[36]), (-1,[67]), (1,[37]), (-1,[367])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C76

namespace C77
def rel : Relation := Relation.affine (0,1,6,7)
def clause : Clause := [[(1,[16]), (-1,[67]), (-1,[17]), (1,[167])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C77

namespace C78
def rel : Relation := Relation.affine (3,4,1,7)
def clause : Clause := [[(1,[134]), (-1,[137]), (-1,[347]), (-1,[147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C78

namespace C79
def rel : Relation := Relation.supportPent (0,1,9,5,7) false
def clause : Clause := [(rel.index facts true).getD []]
end C79

namespace C80
def terms : SignedPoly := [(1,[]),(-1,[(1,3,4)]),(-1,[(1,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C80

namespace C81
def terms : SignedPoly := earSupportTerms (1,2,3,7,5) true (323761/250000)
def clause : Clause := [(terms.index facts).getD []]
end C81

namespace C82
def rel : Relation := Relation.fan (0,2,7) 6
def clause : Clause := [[(1,[27]), (-1,[26]), (-1,[267]), (-1,[67])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C82

namespace C83
def rel : Relation := Relation.fan (0,3,7) 6
def clause : Clause := [[(1,[37]), (-1,[36]), (-1,[367]), (-1,[67])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C83

namespace C84
def rel : Relation := Relation.fan (2,4,5) 7
def clause : Clause := [[(1,[245]), (-1,[247]), (-1,[457]), (-1,[257])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C84

namespace C85
def rel : Relation := Relation.fan (2,4,1) 6
def clause : Clause := [[(1,[124]), (-1,[246]), (-1,[146]), (-1,[126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C85

namespace C86
def rel : Relation := Relation.plucker ⟨2,3,6,7,9⟩
def clause : Clause := [[(-1,[236, 279]), (-1,[237, 269]), (1,[239, 267])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C86

namespace C87
def rel : Relation := Relation.plucker ⟨2,5,1,6,7⟩
def clause : Clause := [[(1,[125, 267]), (-1,[256, 127]), (-1,[257, 126])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C87

namespace C88
def rel : Relation := Relation.plucker ⟨2,5,1,7,9⟩
def clause : Clause := [[(1,[125, 279]), (-1,[257, 129]), (-1,[259, 127])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C88

namespace C89
def rel : Relation := Relation.plucker ⟨2,1,6,7,9⟩
def clause : Clause := [[(-1,[126, 279]), (-1,[127, 269]), (1,[129, 267])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C89

namespace C90
def rel : Relation := Relation.plucker ⟨5,2,4,1,9⟩
def clause : Clause := [[(-1,[245, 159]), (-1,[125, 459]), (1,[259, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C90

namespace C91
def rel : Relation := Relation.plucker ⟨1,2,4,5,7⟩
def clause : Clause := [[(1,[124, 157]), (-1,[125, 147]), (-1,[127, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C91

namespace C92
def rel : Relation := Relation.plucker ⟨1,2,4,7,9⟩
def clause : Clause := [[(1,[124, 179]), (-1,[127, 149]), (-1,[129, 147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C92

namespace C93
def rel : Relation := Relation.plucker ⟨6,2,3,1,7⟩
def clause : Clause := [[(1,[236, 167]), (-1,[126, 367]), (-1,[267, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C93

namespace C94
def rel : Relation := Relation.plucker ⟨6,2,3,7,9⟩
def clause : Clause := [[(-1,[236, 679]), (1,[267, 369]), (-1,[269, 367])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C94

namespace C95
def rel : Relation := Relation.plucker ⟨6,2,1,7,9⟩
def clause : Clause := [[(-1,[126, 679]), (1,[267, 169]), (-1,[269, 167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C95

namespace C96
def rel : Relation := Relation.plucker ⟨7,0,2,1,9⟩
def clause : Clause := [[(-1,[27, 179]), (-1,[17, 279]), (1,[79, 127])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C96

namespace C97
def rel : Relation := Relation.plucker ⟨7,0,3,5,9⟩
def clause : Clause := [[(-1,[37, 579]), (1,[57, 379]), (-1,[79, 357])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C97

namespace C98
def rel : Relation := Relation.plucker ⟨7,2,3,5,1⟩
def clause : Clause := [[(-1,[237, 157]), (1,[257, 137]), (-1,[127, 357])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C98

namespace C99
def rel : Relation := Relation.plucker ⟨7,2,3,1,9⟩
def clause : Clause := [[(-1,[237, 179]), (-1,[127, 379]), (1,[279, 137])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C99

namespace C100
def rel : Relation := Relation.plucker ⟨7,2,4,1,6⟩
def clause : Clause := [[(1,[247, 167]), (-1,[127, 467]), (-1,[267, 147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C100

namespace C101
def rel : Relation := Relation.plucker ⟨7,2,5,1,9⟩
def clause : Clause := [[(-1,[257, 179]), (-1,[127, 579]), (1,[279, 157])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C101

namespace C102
def rel : Relation := Relation.plucker ⟨7,3,4,1,6⟩
def clause : Clause := [[(1,[347, 167]), (-1,[137, 467]), (-1,[367, 147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C102

namespace C103
def rel : Relation := Relation.plucker ⟨7,3,5,6,9⟩
def clause : Clause := [[(-1,[357, 679]), (-1,[367, 579]), (1,[379, 567])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C103

namespace C104
def rel : Relation := Relation.plucker ⟨7,4,5,1,6⟩
def clause : Clause := [[(1,[457, 167]), (-1,[147, 567]), (-1,[467, 157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C104

namespace C105
def rel : Relation := Relation.plucker ⟨9,2,3,1,7⟩
def clause : Clause := [[(-1,[239, 179]), (-1,[129, 379]), (1,[279, 139])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C105

namespace C106
def rel : Relation := Relation.plucker ⟨9,2,5,1,6⟩
def clause : Clause := [[(-1,[259, 169]), (1,[129, 569]), (-1,[269, 159])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C106

namespace C107
def rel : Relation := Relation.plucker ⟨9,3,5,6,7⟩
def clause : Clause := [[(1,[359, 679]), (-1,[369, 579]), (-1,[379, 569])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C107

namespace C108
def rel : Relation := Relation.six 0 4 3 5 1 7
def clause : Clause := [[(-1,[135, 47]), (-1,[157, 34]), (1,[137, 45]), (-1,[357, 14])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C108

namespace C109
def rel : Relation := Relation.six 0 4 3 5 1 9
def clause : Clause := [[(1,[135, 49]), (-1,[159, 34]), (-1,[139, 45]), (-1,[359, 14])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C109

namespace C110
def rel : Relation := Relation.six 2 4 3 1 7 9
def clause : Clause := [[(1,[137, 249]), (-1,[179, 234]), (-1,[379, 124]), (-1,[139, 247])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C110

namespace C111
def rel : Relation := Relation.six 2 6 0 4 5 9
def clause : Clause := [[(-1,[45, 269]), (-1,[459, 26]), (-1,[59, 246]), (1,[49, 256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C111

namespace C112
def rel : Relation := Relation.six 2 6 3 4 5 7
def clause : Clause := [[(1,[345, 267]), (-1,[457, 236]), (-1,[357, 246]), (-1,[347, 256])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C112

namespace C113
def rel : Relation := Relation.six 2 6 3 1 7 9
def clause : Clause := [[(-1,[137, 269]), (-1,[179, 236]), (-1,[379, 126]), (1,[139, 267])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C113

namespace C114
def rel : Relation := Relation.six 2 6 5 1 7 9
def clause : Clause := [[(-1,[157, 269]), (1,[179, 256]), (-1,[579, 126]), (-1,[159, 267])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C114

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause, C63.clause, C64.clause, C65.clause, C66.clause, C67.clause, C68.clause, C69.clause, C70.clause, C71.clause, C72.clause, C73.clause, C74.clause, C75.clause, C76.clause, C77.clause, C78.clause, C79.clause, C80.clause, C81.clause, C82.clause, C83.clause, C84.clause, C85.clause, C86.clause, C87.clause, C88.clause, C89.clause, C90.clause, C91.clause, C92.clause, C93.clause, C94.clause, C95.clause, C96.clause, C97.clause, C98.clause, C99.clause, C100.clause, C101.clause, C102.clause, C103.clause, C104.clause, C105.clause, C106.clause, C107.clause, C108.clause, C109.clause, C110.clause, C111.clause, C112.clause, C113.clause, C114.clause]
theorem clauses_hold (p : MixedSigns.AB_EF.RegionalPlacement .lowy a h b c e f X) (hbox : BoundsRpppmm.Stage1.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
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
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel true (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel true (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel true (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel false (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel false (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel false (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel false (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel true (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel true (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel true (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel true (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel false (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel true (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel true (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel true (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel true (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel true (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel true (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel true (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel false (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel false (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel true (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel true (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel false (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel true (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel false (by decide) (by decide +kernel)),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel false (by decide) (by decide +kernel)),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel true (by decide) (by decide +kernel)),
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel false (by decide) (by decide +kernel)),
    (by rw [← C37.index_eq]; exact equation_clause hs C37.rel true (by decide) (by decide +kernel)),
    (by rw [← C38.index_eq]; exact equation_clause hs C38.rel false (by decide) (by decide +kernel)),
    (by rw [← C39.index_eq]; exact equation_clause hs C39.rel true (by decide) (by decide +kernel)),
    (by rw [← C40.index_eq]; exact equation_clause hs C40.rel false (by decide) (by decide +kernel)),
    (by rw [← C41.index_eq]; exact equation_clause hs C41.rel true (by decide) (by decide +kernel)),
    (by rw [← C42.index_eq]; exact equation_clause hs C42.rel false (by decide) (by decide +kernel)),
    (by rw [← C43.index_eq]; exact equation_clause hs C43.rel true (by decide) (by decide +kernel)),
    (by rw [← C44.index_eq]; exact equation_clause hs C44.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (0,1,9,5,4) false (by decide +kernel) (by decide +kernel),
    signed_clause hs C46.terms (by
      have h := p.upper_area.2
      norm_num [C46.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    signed_clause hs C47.terms (by
      have hS := p.triangle_spread (i := 7) (j := 1) (k := 4) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 1) (b := 2) (c := 4) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 1) (b := 2) (c := 4) (x := 7) hs (by decide +kernel)) (Or.inl ⟨Bracket.read_sound (b := (6,7,1)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,2)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,4)) (sg := false) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 2)|+|sarea (W 6) (W 7) (W 4)| ≤ sarea (W 1) (W 2) (W 4) at hS
      have hb : sarea (W 6) (W 7) (W 2) < 0 := Bracket.read_sound (b := (6,7,2)) (sg := false) hs (by decide +kernel)
      have hc : sarea (W 6) (W 7) (W 4) < 0 := Bracket.read_sound (b := (6,7,4)) (sg := false) hs (by decide +kernel)
      rw [abs_of_neg hb,abs_of_neg hc] at hS
      norm_num [C47.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 2) (W 6) (W 7),sarea_cycle (W 4) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    (by rw [← C48.index_eq]; exact equation_clause hs C48.rel true (by decide) (by decide +kernel)),
    (by rw [← C49.index_eq]; exact equation_clause hs C49.rel true (by decide) (by decide +kernel)),
    (by rw [← C50.index_eq]; exact equation_clause hs C50.rel true (by decide) (by decide +kernel)),
    (by rw [← C51.index_eq]; exact equation_clause hs C51.rel true (by decide) (by decide +kernel)),
    (by rw [← C52.index_eq]; exact equation_clause hs C52.rel false (by decide) (by decide +kernel)),
    (by rw [← C53.index_eq]; exact equation_clause hs C53.rel true (by decide) (by decide +kernel)),
    (by rw [← C54.index_eq]; exact equation_clause hs C54.rel true (by decide) (by decide +kernel)),
    (by rw [← C55.index_eq]; exact equation_clause hs C55.rel true (by decide) (by decide +kernel)),
    (by rw [← C56.index_eq]; exact equation_clause hs C56.rel false (by decide) (by decide +kernel)),
    (by rw [← C57.index_eq]; exact equation_clause hs C57.rel true (by decide) (by decide +kernel)),
    (by rw [← C58.index_eq]; exact equation_clause hs C58.rel true (by decide) (by decide +kernel)),
    (by rw [← C59.index_eq]; exact equation_clause hs C59.rel false (by decide) (by decide +kernel)),
    (by rw [← C60.index_eq]; exact equation_clause hs C60.rel false (by decide) (by decide +kernel)),
    (by rw [← C61.index_eq]; exact equation_clause hs C61.rel true (by decide) (by decide +kernel)),
    (by rw [← C62.index_eq]; exact equation_clause hs C62.rel true (by decide) (by decide +kernel)),
    (by rw [← C63.index_eq]; exact equation_clause hs C63.rel false (by decide) (by decide +kernel)),
    (by rw [← C64.index_eq]; exact equation_clause hs C64.rel true (by decide) (by decide +kernel)),
    (by rw [← C65.index_eq]; exact equation_clause hs C65.rel false (by decide) (by decide +kernel)),
    (by rw [← C66.index_eq]; exact equation_clause hs C66.rel false (by decide) (by decide +kernel)),
    (by rw [← C67.index_eq]; exact equation_clause hs C67.rel false (by decide) (by decide +kernel)),
    (by rw [← C68.index_eq]; exact equation_clause hs C68.rel true (by decide) (by decide +kernel)),
    (by rw [← C69.index_eq]; exact equation_clause hs C69.rel true (by decide) (by decide +kernel)),
    (by rw [← C70.index_eq]; exact equation_clause hs C70.rel false (by decide) (by decide +kernel)),
    (by rw [← C71.index_eq]; exact equation_clause hs C71.rel false (by decide) (by decide +kernel)),
    (by rw [← C72.index_eq]; exact equation_clause hs C72.rel false (by decide) (by decide +kernel)),
    (by rw [← C73.index_eq]; exact equation_clause hs C73.rel false (by decide) (by decide +kernel)),
    (by rw [← C74.index_eq]; exact equation_clause hs C74.rel false (by decide) (by decide +kernel)),
    (by rw [← C75.index_eq]; exact equation_clause hs C75.rel false (by decide) (by decide +kernel)),
    (by rw [← C76.index_eq]; exact equation_clause hs C76.rel false (by decide) (by decide +kernel)),
    (by rw [← C77.index_eq]; exact equation_clause hs C77.rel false (by decide) (by decide +kernel)),
    (by rw [← C78.index_eq]; exact equation_clause hs C78.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (0,1,9,5,7) false (by decide +kernel) (by decide +kernel),
    signed_clause hs C80.terms (by
      have h := p.upper_area.1
      norm_num [C80.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    ear_support_clause hs 1 2 3 7 5 true (66/125) (153/500) (38/125) (323761/250000) (by decide +kernel) (by norm_num)
      (square_floor hs (1,2,3) true (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (1,2,3) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (2,3,7) true (153/500) (5886328041/62500000000) (by decide) (by decide +kernel) (by norm_num) (floor_seed hs (2,3,7) true (5886328041/62500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpppmm.Stage1.terminalBox 2 3 7 false
              [(-1,[2, 9]), (1,[1, 9])] ((-5886328041/62500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh])))
      (square_floor hs (3,7,5) true (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (3,7,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]))) (by decide +kernel),
    (by rw [← C82.index_eq]; exact equation_clause hs C82.rel true (by decide) (by decide +kernel)),
    (by rw [← C83.index_eq]; exact equation_clause hs C83.rel true (by decide) (by decide +kernel)),
    (by rw [← C84.index_eq]; exact equation_clause hs C84.rel true (by decide) (by decide +kernel)),
    (by rw [← C85.index_eq]; exact equation_clause hs C85.rel true (by decide) (by decide +kernel)),
    (by rw [← C86.index_eq]; exact equation_clause hs C86.rel false (by decide) (by decide +kernel)),
    (by rw [← C87.index_eq]; exact equation_clause hs C87.rel false (by decide) (by decide +kernel)),
    (by rw [← C88.index_eq]; exact equation_clause hs C88.rel true (by decide) (by decide +kernel)),
    (by rw [← C89.index_eq]; exact equation_clause hs C89.rel true (by decide) (by decide +kernel)),
    (by rw [← C90.index_eq]; exact equation_clause hs C90.rel true (by decide) (by decide +kernel)),
    (by rw [← C91.index_eq]; exact equation_clause hs C91.rel false (by decide) (by decide +kernel)),
    (by rw [← C92.index_eq]; exact equation_clause hs C92.rel true (by decide) (by decide +kernel)),
    (by rw [← C93.index_eq]; exact equation_clause hs C93.rel false (by decide) (by decide +kernel)),
    (by rw [← C94.index_eq]; exact equation_clause hs C94.rel false (by decide) (by decide +kernel)),
    (by rw [← C95.index_eq]; exact equation_clause hs C95.rel true (by decide) (by decide +kernel)),
    (by rw [← C96.index_eq]; exact equation_clause hs C96.rel true (by decide) (by decide +kernel)),
    (by rw [← C97.index_eq]; exact equation_clause hs C97.rel false (by decide) (by decide +kernel)),
    (by rw [← C98.index_eq]; exact equation_clause hs C98.rel false (by decide) (by decide +kernel)),
    (by rw [← C99.index_eq]; exact equation_clause hs C99.rel true (by decide) (by decide +kernel)),
    (by rw [← C100.index_eq]; exact equation_clause hs C100.rel true (by decide) (by decide +kernel)),
    (by rw [← C101.index_eq]; exact equation_clause hs C101.rel false (by decide) (by decide +kernel)),
    (by rw [← C102.index_eq]; exact equation_clause hs C102.rel true (by decide) (by decide +kernel)),
    (by rw [← C103.index_eq]; exact equation_clause hs C103.rel false (by decide) (by decide +kernel)),
    (by rw [← C104.index_eq]; exact equation_clause hs C104.rel true (by decide) (by decide +kernel)),
    (by rw [← C105.index_eq]; exact equation_clause hs C105.rel false (by decide) (by decide +kernel)),
    (by rw [← C106.index_eq]; exact equation_clause hs C106.rel false (by decide) (by decide +kernel)),
    (by rw [← C107.index_eq]; exact equation_clause hs C107.rel true (by decide) (by decide +kernel)),
    (by rw [← C108.index_eq]; exact equation_clause hs C108.rel false (by decide) (by decide +kernel)),
    (by rw [← C109.index_eq]; exact equation_clause hs C109.rel true (by decide) (by decide +kernel)),
    (by rw [← C110.index_eq]; exact equation_clause hs C110.rel false (by decide) (by decide +kernel)),
    (by rw [← C111.index_eq]; exact equation_clause hs C111.rel true (by decide) (by decide +kernel)),
    (by rw [← C112.index_eq]; exact equation_clause hs C112.rel false (by decide) (by decide +kernel)),
    (by rw [← C113.index_eq]; exact equation_clause hs C113.rel false (by decide) (by decide +kernel)),
    (by rw [← C114.index_eq]; exact equation_clause hs C114.rel true (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [67, 64, 43], ⟨34, true, (382141/1000000)⟩⟩, ⟨.polynomial 1, [68, 60, 38], ⟨38, true, (143551/500000)⟩⟩, ⟨.polynomial 2, [15, 65, 33], ⟨17, false, (81397/200000)⟩⟩, ⟨.polynomial 3, [52, 50, 27], ⟨129, true, (290727/1000000)⟩⟩, ⟨.polynomial 3, [10, 53, 51], ⟨169, false, (22129/62500)⟩⟩, ⟨.polynomial 4, [10, 45, 40], ⟨347, false, (62699/250000)⟩⟩, ⟨.polynomial 5, [73, 64, 72, 65, 21], ⟨69, true, (4183/40000)⟩⟩, ⟨.polynomial 6, [63, 58, 61, 59, 14], ⟨234, true, (114881/1000000)⟩⟩]
def state0 : List Endpoint := [⟨234, true, (114881/1000000)⟩, ⟨69, true, (4183/40000)⟩, ⟨347, false, (62699/250000)⟩, ⟨169, false, (22129/62500)⟩, ⟨129, true, (290727/1000000)⟩, ⟨17, false, (81397/200000)⟩, ⟨38, true, (143551/500000)⟩, ⟨34, true, (382141/1000000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 7, [60, 55, 58, 57, 14], ⟨246, true, (185093/1000000)⟩⟩, ⟨.polynomial 8, [58, 55, 57, 56, 15], ⟨268, true, (109973/1000000)⟩⟩, ⟨.polynomial 9, [79, 52, 8, 55, 28], ⟨358, true, (43029/250000)⟩⟩, ⟨.polynomial 10, [80, 50, 78, 52, 27], ⟨356, true, (211609/1000000)⟩⟩, ⟨.polynomial 11, [84, 43, 75, 64, 25], ⟨247, true, (152599/1000000)⟩⟩, ⟨.polynomial 12, [12, 44, 76, 57, 7], ⟨14, true, (20187/62500)⟩⟩, ⟨.polynomial 12, [13, 45, 77, 58, 27], ⟨347, true, (68303/500000)⟩⟩, ⟨.polynomial 13, [14, 43, 78, 57, 9], ⟨48, true, (176191/1000000)⟩⟩]
def state1 : List Endpoint := [⟨48, true, (176191/1000000)⟩, ⟨347, true, (68303/500000)⟩, ⟨14, true, (20187/62500)⟩, ⟨247, true, (152599/1000000)⟩, ⟨356, true, (211609/1000000)⟩, ⟨358, true, (43029/250000)⟩, ⟨268, true, (109973/1000000)⟩, ⟨246, true, (185093/1000000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 14, [8, 44, 3, 58, 10], ⟨248, true, (49593/500000)⟩⟩, ⟨.polynomial 15, [60, 45, 59, 47, 11], ⟨468, true, (107219/1000000)⟩⟩, ⟨.polynomial 16, [87, 53, 83, 58, 23], ⟨57, true, (90653/500000)⟩⟩, ⟨.polynomial 17, [60, 54, 59, 55, 24], ⟨157, true, (156893/1000000)⟩⟩, ⟨.polynomial 18, [65, 46, 61, 53, 21], ⟨359, true, (153243/1000000)⟩⟩, ⟨.polynomial 19, [73, 47, 17, 57, 29], ⟨149, true, (473/3125)⟩⟩, ⟨.polynomial 20, [72, 48, 18, 55, 22], ⟨259, true, (66983/500000)⟩⟩, ⟨.polynomial 21, [72, 85, 70, 9, 19, 87, 46], ⟨169, true, (16701/125000)⟩⟩]
def state2 : List Endpoint := [⟨169, true, (16701/125000)⟩, ⟨259, true, (66983/500000)⟩, ⟨149, true, (473/3125)⟩, ⟨359, true, (153243/1000000)⟩, ⟨157, true, (156893/1000000)⟩, ⟨57, true, (90653/500000)⟩, ⟨468, true, (107219/1000000)⟩, ⟨248, true, (49593/500000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 22, [64, 86, 49, 23, 3, 87, 38], ⟨379, true, (59271/500000)⟩⟩, ⟨.polynomial 23, [7, 96, 84, 77, 9, 74, 32], ⟨46, true, (57701/500000)⟩⟩, ⟨.polynomial 24, [67, 73, 52, 81, 5, 75, 28], ⟨256, true, (27929/250000)⟩⟩, ⟨.polynomial 25, [94, 73, 86, 80, 25, 74, 46], ⟨368, true, (146473/1000000)⟩⟩, ⟨.polynomial 26, [14, 68, 59, 97, 91, 69, 33], ⟨17, true, (310587/1000000)⟩⟩, ⟨.polynomial 26, [15, 69, 60, 98, 92, 70, 26], ⟨345, true, (333337/1000000)⟩⟩, ⟨.polynomial 27, [93, 9, 57, 99, 92, 70, 35], ⟨79, true, (106967/500000)⟩⟩, ⟨.polynomial 28, [18, 10, 58, 88, 81, 71, 36], ⟨279, true, (180579/1000000)⟩⟩]
def state3 : List Endpoint := [⟨279, true, (180579/1000000)⟩, ⟨79, true, (106967/500000)⟩, ⟨345, true, (333337/1000000)⟩, ⟨17, true, (310587/1000000)⟩, ⟨368, true, (146473/1000000)⟩, ⟨256, true, (27929/250000)⟩, ⟨46, true, (57701/500000)⟩, ⟨379, true, (59271/500000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.polynomial 29, [64, 72, 62, 73, 63, 20, 37], ⟨167, true, (56093/250000)⟩⟩, ⟨.polynomial 30, [63, 12, 60, 21, 62, 73, 38], ⟨679, true, (27417/200000)⟩⟩, ⟨.polynomial 31, [103, 62, 23, 97, 32, 69, 28], ⟨58, true, (191299/500000)⟩⟩, ⟨.polynomial 32, [27, 15, 87, 75, 91, 70, 39], ⟨257, true, (3283/25000)⟩⟩, ⟨.polynomial 33, [28, 12, 80, 83, 92, 65, 46], ⟨369, true, (167799/1000000)⟩⟩, ⟨.polynomial 34, [107, 30, 84], ⟨29, true, (11623/40000)⟩⟩, ⟨.polynomial 35, [105, 12, 81], ⟨34, true, (404543/1000000)⟩⟩, ⟨.polynomial 36, [106, 98, 11], ⟨38, true, (332473/1000000)⟩⟩]
def state4 : List Endpoint := [⟨38, true, (332473/1000000)⟩, ⟨34, true, (404543/1000000)⟩, ⟨29, true, (11623/40000)⟩, ⟨369, true, (167799/1000000)⟩, ⟨257, true, (3283/25000)⟩, ⟨58, true, (191299/500000)⟩, ⟨679, true, (27417/200000)⟩, ⟨167, true, (56093/250000)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def steps5 : List Step := [⟨.polynomial 37, [103, 11, 71], ⟨14, true, (496587/1000000)⟩⟩, ⟨.polynomial 38, [104, 10, 68], ⟨49, true, (199967/500000)⟩⟩, ⟨.polynomial 39, [29, 6, 77], ⟨245, true, (376919/1000000)⟩⟩, ⟨.polynomial 40, [30, 11, 70], ⟨249, true, (213089/500000)⟩⟩, ⟨.polynomial 41, [93, 91, 20], ⟨129, true, (39951/125000)⟩⟩, ⟨.polynomial 42, [30, 20, 72], ⟨349, true, (87037/250000)⟩⟩, ⟨.polynomial 43, [77, 76, 13], ⟨146, true, (102593/250000)⟩⟩, ⟨.polynomial 44, [77, 74, 13], ⟨469, true, (64617/200000)⟩⟩]
def state5 : List Endpoint := [⟨469, true, (64617/200000)⟩, ⟨146, true, (102593/250000)⟩, ⟨349, true, (87037/250000)⟩, ⟨129, true, (39951/125000)⟩, ⟨249, true, (213089/500000)⟩, ⟨245, true, (376919/1000000)⟩, ⟨49, true, (199967/500000)⟩, ⟨14, true, (496587/1000000)⟩] ++ state4
theorem checked5 : replayWithCorners facts clauses state4 steps5 = some state5 := by
  decide +kernel

def kept6 : List Endpoint := [⟨469, true, (64617/200000)⟩, ⟨146, true, (102593/250000)⟩, ⟨349, true, (87037/250000)⟩, ⟨129, true, (39951/125000)⟩, ⟨249, true, (213089/500000)⟩, ⟨245, true, (376919/1000000)⟩, ⟨49, true, (199967/500000)⟩, ⟨14, true, (496587/1000000)⟩, ⟨38, true, (332473/1000000)⟩, ⟨34, true, (404543/1000000)⟩, ⟨29, true, (11623/40000)⟩, ⟨369, true, (167799/1000000)⟩, ⟨257, true, (3283/25000)⟩, ⟨58, true, (191299/500000)⟩, ⟨167, true, (56093/250000)⟩, ⟨345, true, (333337/1000000)⟩, ⟨17, true, (310587/1000000)⟩, ⟨256, true, (27929/250000)⟩, ⟨46, true, (57701/500000)⟩, ⟨259, true, (66983/500000)⟩, ⟨149, true, (473/3125)⟩, ⟨359, true, (153243/1000000)⟩, ⟨157, true, (156893/1000000)⟩, ⟨57, true, (90653/500000)⟩, ⟨248, true, (49593/500000)⟩, ⟨247, true, (152599/1000000)⟩, ⟨268, true, (109973/1000000)⟩, ⟨246, true, (185093/1000000)⟩, ⟨234, true, (114881/1000000)⟩, ⟨347, false, (62699/250000)⟩, ⟨169, false, (22129/62500)⟩, ⟨149, false, (5128436581/11000000000)⟩, ⟨139, false, (7412217900707/11000000000000)⟩, ⟨358, false, (2953541813/6875000000)⟩, ⟨134, false, (826321/1000000)⟩, ⟨345, false, (6824926183/15625000000)⟩, ⟨129, false, (5940703705451/11000000000000)⟩, ⟨128, false, (4332199101961/5500000000000)⟩, ⟨125, false, (380005057819/500000000000)⟩, ⟨249, false, (387769360353/500000000000)⟩, ⟨124, false, (826321/1000000)⟩, ⟨18, false, (118597/200000)⟩, ⟨49, false, (348283656019/500000000000)⟩, ⟨14, false, (118597/200000)⟩, ⟨45, false, (12778194859/20000000000)⟩, ⟨38, false, (248026543579/440000000000)⟩, ⟨13, false, (99829854929/200000000000)⟩, ⟨35, false, (841757/1000000)⟩, ⟨34, false, (387379075711/500000000000)⟩, ⟨29, false, (208308121089/440000000000)⟩, ⟨28, false, (232472047713/440000000000)⟩, ⟨12, false, (44008856163/200000000000)⟩, ⟨25, false, (12132831441/20000000000)⟩, ⟨24, false, (310694803917/500000000000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (173679/1000000)⟩, ⟨139, true, (281238265301/1000000000000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (8800073817/15625000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (97776811119/200000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨239, true, (94342356793/500000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨235, true, (107909/500000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨59, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨39, true, (372673259669/1000000000000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨35, true, (357842113/625000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked6 : references state5 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 18, 19, 21, 22, 25, 26, 27, 28, 29, 31, 35, 38, 39, 40, 42, 43, 48, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 74, 75, 76, 79, 81, 82, 83, 84, 86, 87, 88, 89, 90, 92, 95, 97, 100, 101, 102, 103, 104, 105, 107, 108, 109, 111, 114, 115, 116, 117, 118, 119] = some kept6 := by decide +kernel

def steps6 : List Step := [⟨.polynomial 45, [7, 44], ⟨15, true, (37289/200000)⟩⟩, ⟨.polynomial 46, [16], ⟨135, false, (666663/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 0,9, true⟩, [55, 29, 20, 86, 12, 8], ⟨69, true, (5691/50000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 3,8, false⟩, [56, 30, 21, 87, 11, 75, 69], ⟨368, true, (164331/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [54, 30, 80, 88, 83, 29, 60], ⟨467, true, (10349/100000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,4, false⟩, [54, 73, 2, 89, 14, 33, 7], ⟨346, true, (43521/200000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,5, false⟩, [55, 74, 3, 90, 89, 81, 27], ⟨356, true, (50131/200000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 0,1, true⟩, [55, 1, 25, 88, 89, 14], ⟨16, true, (50583/500000)⟩⟩]
def state6 : List Endpoint := [⟨16, true, (50583/500000)⟩, ⟨356, true, (50131/200000)⟩, ⟨346, true, (43521/200000)⟩, ⟨467, true, (10349/100000)⟩, ⟨368, true, (164331/1000000)⟩, ⟨69, true, (5691/50000)⟩, ⟨135, false, (666663/1000000)⟩, ⟨15, true, (37289/200000)⟩] ++ kept6
theorem checked6 : replayWithCorners facts clauses kept6 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.barycentric ⟨(0,3,1), 6, 5,7, true⟩, [54, 71, 0, 89, 31, 72, 30], ⟨567, true, (121357/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 0,5, true⟩, [54, 5, 85, 90, 92, 22], ⟨56, true, (78791/500000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 0,5, false⟩, [53, 67, 26, 89, 54, 9], ⟨57, false, (25579/62500)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 3,4, false⟩, [54, 68, 27, 90, 20, 78], ⟨347, true, (140119/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 0,1, true⟩, [52, 13, 81, 39, 97, 19], ⟨16, true, (4083/40000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 2,4, true⟩, [53, 14, 82, 40, 53], ⟨246, false, (322949/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 2,5, true⟩, [54, 15, 83, 41, 19, 52], ⟨256, false, (63653/250000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 5,9, false⟩, [55, 16, 84, 42, 34, 73, 69], ⟨569, true, (1771/15625)⟩⟩]
def state7 : List Endpoint := [⟨569, true, (1771/15625)⟩, ⟨256, false, (63653/250000)⟩, ⟨246, false, (322949/1000000)⟩, ⟨16, true, (4083/40000)⟩, ⟨347, true, (140119/1000000)⟩, ⟨57, false, (25579/62500)⟩, ⟨56, true, (78791/500000)⟩, ⟨567, true, (121357/1000000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.barycentric ⟨(2,4,1), 6, 1,9, true⟩, [56, 17, 85, 43, 19, 36], ⟨169, true, (2197/12500)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 2,4, false⟩, [53, 0, 85, 86, 87, 21], ⟨246, true, (3014/15625)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 3,4, false⟩, [54, 1, 86, 87, 46, 85, 20], ⟨346, true, (109727/500000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 4,1, true⟩, [55, 2, 87, 88, 59, 39], ⟨146, false, (515669/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 0,9, true⟩, [55, 80, 84, 8, 100, 26, 98], ⟨79, true, (217897/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,6, true⟩, [56, 81, 85, 9, 94, 3, 38], ⟨267, true, (120273/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,9, true⟩, [57, 82, 86, 10, 93, 26, 41], ⟨279, true, (25979/125000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 3,1, true⟩, [58, 83, 87, 11, 90, 88], ⟨137, true, (7119/25000)⟩⟩]
def state8 : List Endpoint := [⟨137, true, (7119/25000)⟩, ⟨279, true, (25979/125000)⟩, ⟨267, true, (120273/1000000)⟩, ⟨79, true, (217897/1000000)⟩, ⟨146, false, (515669/1000000)⟩, ⟨346, true, (109727/500000)⟩, ⟨246, true, (3014/15625)⟩, ⟨169, true, (2197/12500)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def steps9 : List Step := [⟨.barycentric ⟨(3,4,5), 7, 1,9, true⟩, [59, 84, 88, 12, 86, 44, 78], ⟨179, true, (4547/31250)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 6,9, true⟩, [60, 85, 89, 13, 36, 25, 9], ⟨679, true, (33919/200000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,9, false⟩, [60, 83, 2, 14, 47, 84, 80], ⟨579, true, (4989/50000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 2,3, false⟩, [7, 41, 22, 84, 55, 101, 100], ⟨237, true, (139849/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 2,4, false⟩, [8, 42, 23, 85, 98, 10], ⟨247, true, (174067/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 2,9, false⟩, [9, 43, 24, 86, 68, 32, 97], ⟨279, false, (199557/500000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 1,6, true⟩, [10, 44, 25, 87, 10], ⟨167, false, (319179/1000000)⟩⟩, ⟨.polynomial 47, [9, 26], ⟨124, true, (730613/1000000)⟩⟩]
def state9 : List Endpoint := [⟨124, true, (730613/1000000)⟩, ⟨167, false, (319179/1000000)⟩, ⟨279, false, (199557/500000)⟩, ⟨247, true, (174067/1000000)⟩, ⟨237, true, (139849/1000000)⟩, ⟨579, true, (4989/50000)⟩, ⟨679, true, (33919/200000)⟩, ⟨179, true, (4547/31250)⟩] ++ state8
theorem checked9 : replayWithCorners facts clauses state8 steps9 = some state9 := by
  decide +kernel

def kept10 : List Endpoint := [⟨124, true, (730613/1000000)⟩, ⟨167, false, (319179/1000000)⟩, ⟨279, false, (199557/500000)⟩, ⟨247, true, (174067/1000000)⟩, ⟨237, true, (139849/1000000)⟩, ⟨579, true, (4989/50000)⟩, ⟨679, true, (33919/200000)⟩, ⟨179, true, (4547/31250)⟩, ⟨137, true, (7119/25000)⟩, ⟨279, true, (25979/125000)⟩, ⟨267, true, (120273/1000000)⟩, ⟨79, true, (217897/1000000)⟩, ⟨146, false, (515669/1000000)⟩, ⟨346, true, (109727/500000)⟩, ⟨246, true, (3014/15625)⟩, ⟨169, true, (2197/12500)⟩, ⟨256, false, (63653/250000)⟩, ⟨246, false, (322949/1000000)⟩, ⟨16, true, (4083/40000)⟩, ⟨347, true, (140119/1000000)⟩, ⟨57, false, (25579/62500)⟩, ⟨56, true, (78791/500000)⟩, ⟨567, true, (121357/1000000)⟩, ⟨356, true, (50131/200000)⟩, ⟨467, true, (10349/100000)⟩, ⟨368, true, (164331/1000000)⟩, ⟨135, false, (666663/1000000)⟩, ⟨15, true, (37289/200000)⟩, ⟨14, true, (496587/1000000)⟩, ⟨257, true, (3283/25000)⟩, ⟨167, true, (56093/250000)⟩, ⟨345, true, (333337/1000000)⟩, ⟨46, true, (57701/500000)⟩, ⟨359, true, (153243/1000000)⟩, ⟨248, true, (49593/500000)⟩, ⟨347, false, (62699/250000)⟩, ⟨169, false, (22129/62500)⟩, ⟨149, false, (5128436581/11000000000)⟩, ⟨139, false, (7412217900707/11000000000000)⟩, ⟨358, false, (2953541813/6875000000)⟩, ⟨134, false, (826321/1000000)⟩, ⟨345, false, (6824926183/15625000000)⟩, ⟨129, false, (5940703705451/11000000000000)⟩, ⟨128, false, (4332199101961/5500000000000)⟩, ⟨249, false, (387769360353/500000000000)⟩, ⟨124, false, (826321/1000000)⟩, ⟨18, false, (118597/200000)⟩, ⟨49, false, (348283656019/500000000000)⟩, ⟨14, false, (118597/200000)⟩, ⟨45, false, (12778194859/20000000000)⟩, ⟨35, false, (841757/1000000)⟩, ⟨34, false, (387379075711/500000000000)⟩, ⟨29, false, (208308121089/440000000000)⟩, ⟨28, false, (232472047713/440000000000)⟩, ⟨12, false, (44008856163/200000000000)⟩, ⟨25, false, (12132831441/20000000000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (173679/1000000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (8800073817/15625000000)⟩, ⟨348, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨235, true, (107909/500000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (357842113/625000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked10 : references state9 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17, 18, 19, 20, 21, 22, 23, 25, 27, 28, 30, 31, 39, 44, 46, 47, 50, 53, 56, 61, 62, 63, 64, 65, 66, 67, 68, 69, 71, 72, 73, 74, 75, 76, 79, 80, 81, 82, 83, 84, 86, 87, 88, 89, 90, 91, 92, 93, 95, 96, 97, 98, 100, 101, 104, 105, 106, 107, 108, 109, 111, 113, 115, 116, 117] = some kept10 := by decide +kernel

def steps10 : List Step := [⟨.polynomial 48, [79, 32, 14], ⟨24, true, (200649/500000)⟩⟩, ⟨.polynomial 0, [78, 33, 14], ⟨34, true, (26741/62500)⟩⟩, ⟨.polynomial 49, [79, 20, 66], ⟨13, true, (11523/40000)⟩⟩, ⟨.polynomial 1, [80, 77, 28], ⟨38, true, (350331/1000000)⟩⟩, ⟨.polynomial 50, [80, 15, 61], ⟨49, true, (403897/1000000)⟩⟩, ⟨.polynomial 51, [8, 14, 62], ⟨249, true, (474899/1000000)⟩⟩, ⟨.polynomial 52, [75, 16, 36], ⟨127, true, (87529/200000)⟩⟩, ⟨.polynomial 3, [76, 75, 22], ⟨129, true, (2261/6250)⟩⟩]
def state10 : List Endpoint := [⟨129, true, (2261/6250)⟩, ⟨127, true, (87529/200000)⟩, ⟨249, true, (474899/1000000)⟩, ⟨49, true, (403897/1000000)⟩, ⟨38, true, (350331/1000000)⟩, ⟨13, true, (11523/40000)⟩, ⟨34, true, (26741/62500)⟩, ⟨24, true, (200649/500000)⟩] ++ kept10
theorem checked10 : replayWithCorners facts clauses kept10 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.polynomial 53, [27, 16, 67], ⟨134, true, (517879/1000000)⟩⟩, ⟨.polynomial 54, [71, 33, 31], ⟨456, true, (317847/1000000)⟩⟩, ⟨.polynomial 55, [69, 34, 40], ⟨146, true, (210431/500000)⟩⟩, ⟨.polynomial 56, [35, 68, 17], ⟨469, true, (73217/200000)⟩⟩, ⟨.polynomial 6, [84, 46, 82, 12, 55], ⟨234, true, (24279/200000)⟩⟩, ⟨.polynomial 57, [0, 5, 85, 7, 58], ⟨239, true, (213491/1000000)⟩⟩, ⟨.polynomial 7, [14, 82, 8, 83, 56], ⟨246, true, (207591/1000000)⟩⟩, ⟨.polynomial 9, [93, 82, 11, 46, 66], ⟨358, true, (43891/200000)⟩⟩]
def state11 : List Endpoint := [⟨358, true, (43891/200000)⟩, ⟨246, true, (207591/1000000)⟩, ⟨239, true, (213491/1000000)⟩, ⟨234, true, (24279/200000)⟩, ⟨469, true, (73217/200000)⟩, ⟨146, true, (210431/500000)⟩, ⟨456, true, (317847/1000000)⟩, ⟨134, true, (517879/1000000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.polynomial 58, [13, 0, 12, 82, 66], ⟨138, true, (4836/15625)⟩⟩, ⟨.polynomial 59, [8, 82, 36, 83, 58], ⟨137, true, (290933/1000000)⟩⟩, ⟨.polynomial 11, [17, 77, 94, 18, 66], ⟨247, true, (177521/1000000)⟩⟩, ⟨.polynomial 13, [17, 77, 95, 86, 54], ⟨48, true, (193143/1000000)⟩⟩, ⟨.polynomial 14, [7, 78, 1, 87, 55], ⟨248, true, (110843/1000000)⟩⟩, ⟨.polynomial 60, [21, 45, 6, 80, 33], ⟨247, true, (36813/200000)⟩⟩, ⟨.polynomial 61, [100, 78, 49, 55, 48], ⟨59, true, (15341/125000)⟩⟩, ⟨.polynomial 62, [101, 28, 0, 88, 43], ⟨359, true, (167477/1000000)⟩⟩]
def state12 : List Endpoint := [⟨359, true, (167477/1000000)⟩, ⟨59, true, (15341/125000)⟩, ⟨247, true, (36813/200000)⟩, ⟨248, true, (110843/1000000)⟩, ⟨48, true, (193143/1000000)⟩, ⟨247, true, (177521/1000000)⟩, ⟨137, true, (290933/1000000)⟩, ⟨138, true, (4836/15625)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.polynomial 63, [93, 12, 92, 13, 41], ⟨169, true, (113309/500000)⟩⟩, ⟨.polynomial 64, [84, 31, 49, 32, 26], ⟨479, true, (96593/1000000)⟩⟩, ⟨.polynomial 20, [20, 82, 18, 86, 63], ⟨259, true, (166893/1000000)⟩⟩, ⟨.polynomial 22, [92, 22, 32, 25, 3, 103, 76], ⟨379, true, (37497/250000)⟩⟩, ⟨.polynomial 65, [59, 102, 89, 105, 95, 49, 67], ⟨46, true, (25281/200000)⟩⟩, ⟨.polynomial 66, [0, 21, 17, 109, 24, 98, 74], ⟨69, true, (70999/500000)⟩⟩, ⟨.polynomial 67, [97, 109, 10, 101, 26, 15, 81], ⟨268, true, (16027/125000)⟩⟩, ⟨.polynomial 24, [97, 99, 87, 102, 7, 100, 69], ⟨256, true, (1421/12500)⟩⟩]
def state13 : List Endpoint := [⟨256, true, (1421/12500)⟩, ⟨268, true, (16027/125000)⟩, ⟨69, true, (70999/500000)⟩, ⟨46, true, (25281/200000)⟩, ⟨379, true, (37497/250000)⟩, ⟨259, true, (166893/1000000)⟩, ⟨479, true, (96593/1000000)⟩, ⟨169, true, (113309/500000)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def kept14 : List Endpoint := [⟨256, true, (1421/12500)⟩, ⟨268, true, (16027/125000)⟩, ⟨69, true, (70999/500000)⟩, ⟨46, true, (25281/200000)⟩, ⟨379, true, (37497/250000)⟩, ⟨259, true, (166893/1000000)⟩, ⟨479, true, (96593/1000000)⟩, ⟨169, true, (113309/500000)⟩, ⟨359, true, (167477/1000000)⟩, ⟨59, true, (15341/125000)⟩, ⟨247, true, (36813/200000)⟩, ⟨248, true, (110843/1000000)⟩, ⟨137, true, (290933/1000000)⟩, ⟨138, true, (4836/15625)⟩, ⟨246, true, (207591/1000000)⟩, ⟨239, true, (213491/1000000)⟩, ⟨234, true, (24279/200000)⟩, ⟨469, true, (73217/200000)⟩, ⟨146, true, (210431/500000)⟩, ⟨456, true, (317847/1000000)⟩, ⟨134, true, (517879/1000000)⟩, ⟨127, true, (87529/200000)⟩, ⟨249, true, (474899/1000000)⟩, ⟨49, true, (403897/1000000)⟩, ⟨38, true, (350331/1000000)⟩, ⟨13, true, (11523/40000)⟩, ⟨34, true, (26741/62500)⟩, ⟨124, true, (730613/1000000)⟩, ⟨167, false, (319179/1000000)⟩, ⟨279, false, (199557/500000)⟩, ⟨237, true, (139849/1000000)⟩, ⟨267, true, (120273/1000000)⟩, ⟨256, false, (63653/250000)⟩, ⟨57, false, (25579/62500)⟩, ⟨356, true, (50131/200000)⟩, ⟨467, true, (10349/100000)⟩, ⟨14, true, (496587/1000000)⟩, ⟨257, true, (3283/25000)⟩, ⟨169, false, (22129/62500)⟩, ⟨149, false, (5128436581/11000000000)⟩, ⟨134, false, (826321/1000000)⟩, ⟨345, false, (6824926183/15625000000)⟩, ⟨129, false, (5940703705451/11000000000000)⟩, ⟨128, false, (4332199101961/5500000000000)⟩, ⟨249, false, (387769360353/500000000000)⟩, ⟨124, false, (826321/1000000)⟩, ⟨18, false, (118597/200000)⟩, ⟨49, false, (348283656019/500000000000)⟩, ⟨14, false, (118597/200000)⟩, ⟨45, false, (12778194859/20000000000)⟩, ⟨29, false, (208308121089/440000000000)⟩, ⟨28, false, (232472047713/440000000000)⟩, ⟨12, false, (44008856163/200000000000)⟩, ⟨25, false, (12132831441/20000000000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (173679/1000000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (8800073817/15625000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨235, true, (107909/500000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (357842113/625000000)⟩, ⟨26, true, (93/1000)⟩]
theorem retainChecked14 : references state13 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 14, 15, 17, 18, 19, 20, 21, 22, 23, 25, 26, 27, 28, 29, 30, 32, 33, 34, 36, 42, 48, 52, 55, 56, 60, 61, 68, 69, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 84, 85, 86, 87, 88, 90, 91, 92, 94, 95, 96, 97, 98, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111] = some kept14 := by decide +kernel

def steps14 : List Step := [⟨.polynomial 68, [59, 63, 54, 14, 57, 64, 32], ⟨149, true, (10827/62500)⟩⟩, ⟨.polynomial 69, [55, 11, 0, 38, 58, 22, 30], ⟨145, true, (100933/500000)⟩⟩, ⟨.polynomial 70, [28, 65, 5, 17, 74, 24, 52], ⟨346, true, (234339/1000000)⟩⟩, ⟨.polynomial 26, [39, 64, 59, 76, 74, 65, 44], ⟨17, true, (86887/250000)⟩⟩, ⟨.polynomial 27, [75, 12, 10, 77, 27, 65, 45], ⟨79, true, (124133/500000)⟩⟩, ⟨.polynomial 28, [15, 13, 11, 73, 27, 66, 46], ⟨279, true, (219413/1000000)⟩⟩, ⟨.polynomial 29, [24, 67, 41, 68, 62, 40, 47], ⟨167, true, (55283/200000)⟩⟩, ⟨.polynomial 29, [25, 68, 42, 69, 63, 41, 35], ⟨345, true, (189137/500000)⟩⟩]
def state14 : List Endpoint := [⟨345, true, (189137/500000)⟩, ⟨167, true, (55283/200000)⟩, ⟨279, true, (219413/1000000)⟩, ⟨79, true, (124133/500000)⟩, ⟨17, true, (86887/250000)⟩, ⟨346, true, (234339/1000000)⟩, ⟨145, true, (100933/500000)⟩, ⟨149, true, (10827/62500)⟩] ++ kept14
theorem checked14 : replayWithCorners facts clauses kept14 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.polynomial 30, [43, 16, 14, 42, 25, 69, 49], ⟨679, true, (34611/200000)⟩⟩, ⟨.polynomial 71, [77, 65, 70, 36, 39, 7, 49], ⟨257, true, (70341/500000)⟩⟩, ⟨.polynomial 72, [35, 65, 23, 81, 34, 66, 56], ⟨347, true, (18583/125000)⟩⟩, ⟨.polynomial 73, [27, 4, 31, 42, 78, 46, 56], ⟨367, true, (150929/1000000)⟩⟩, ⟨.polynomial 33, [28, 19, 32, 75, 79, 29, 57], ⟨369, true, (215183/1000000)⟩⟩, ⟨.polynomial 74, [65, 49, 58], ⟨24, false, (549779/1000000)⟩⟩, ⟨.polynomial 75, [88, 83, 15], ⟨28, true, (39277/125000)⟩⟩, ⟨.polynomial 34, [89, 17, 78], ⟨29, true, (163999/500000)⟩⟩]
def state15 : List Endpoint := [⟨29, true, (163999/500000)⟩, ⟨28, true, (39277/125000)⟩, ⟨24, false, (549779/1000000)⟩, ⟨369, true, (215183/1000000)⟩, ⟨367, true, (150929/1000000)⟩, ⟨347, true, (18583/125000)⟩, ⟨257, true, (70341/500000)⟩, ⟨679, true, (34611/200000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.polynomial 35, [88, 19, 13], ⟨34, true, (28359/62500)⟩⟩, ⟨.polynomial 76, [89, 87, 5], ⟨37, true, (336929/1000000)⟩⟩, ⟨.polynomial 37, [89, 14, 74], ⟨14, true, (133387/250000)⟩⟩, ⟨.polynomial 38, [90, 14, 25], ⟨49, true, (437859/1000000)⟩⟩, ⟨.polynomial 77, [16, 90, 48], ⟨16, true, (121369/1000000)⟩⟩, ⟨.polynomial 40, [31, 15, 27], ⟨249, true, (500071/1000000)⟩⟩, ⟨.polynomial 41, [86, 85, 29], ⟨129, true, (206309/500000)⟩⟩, ⟨.polynomial 78, [12, 35, 79], ⟨134, true, (532597/1000000)⟩⟩]
def state16 : List Endpoint := [⟨134, true, (532597/1000000)⟩, ⟨129, true, (206309/500000)⟩, ⟨249, true, (500071/1000000)⟩, ⟨16, true, (121369/1000000)⟩, ⟨49, true, (437859/1000000)⟩, ⟨14, true, (133387/250000)⟩, ⟨37, true, (336929/1000000)⟩, ⟨34, true, (28359/62500)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.polynomial 42, [13, 28, 30], ⟨349, true, (79049/200000)⟩⟩, ⟨.polynomial 43, [81, 60, 18], ⟨146, true, (94581/200000)⟩⟩, ⟨.polynomial 44, [61, 32, 17], ⟨469, true, (186569/500000)⟩⟩, ⟨.polynomial 79, [23, 60], ⟨15, true, (208507/1000000)⟩⟩, ⟨.polynomial 80, [26], ⟨134, false, (399067/500000)⟩⟩, ⟨.polynomial 80, [5], ⟨145, false, (467403/1000000)⟩⟩, ⟨.polynomial 46, [22], ⟨135, false, (310863/500000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 0,9, true⟩, [17, 45, 34, 105, 15, 11], ⟨69, true, (3737/25000)⟩⟩]
def state17 : List Endpoint := [⟨69, true, (3737/25000)⟩, ⟨135, false, (310863/500000)⟩, ⟨145, false, (467403/1000000)⟩, ⟨134, false, (399067/500000)⟩, ⟨15, true, (208507/1000000)⟩, ⟨469, true, (186569/500000)⟩, ⟨146, true, (94581/200000)⟩, ⟨349, true, (79049/200000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def kept18 : List Endpoint := [⟨69, true, (3737/25000)⟩, ⟨135, false, (310863/500000)⟩, ⟨145, false, (467403/1000000)⟩, ⟨134, false, (399067/500000)⟩, ⟨15, true, (208507/1000000)⟩, ⟨469, true, (186569/500000)⟩, ⟨146, true, (94581/200000)⟩, ⟨349, true, (79049/200000)⟩, ⟨134, true, (532597/1000000)⟩, ⟨129, true, (206309/500000)⟩, ⟨249, true, (500071/1000000)⟩, ⟨16, true, (121369/1000000)⟩, ⟨14, true, (133387/250000)⟩, ⟨37, true, (336929/1000000)⟩, ⟨34, true, (28359/62500)⟩, ⟨28, true, (39277/125000)⟩, ⟨24, false, (549779/1000000)⟩, ⟨369, true, (215183/1000000)⟩, ⟨257, true, (70341/500000)⟩, ⟨167, true, (55283/200000)⟩, ⟨17, true, (86887/250000)⟩, ⟨145, true, (100933/500000)⟩, ⟨149, true, (10827/62500)⟩, ⟨256, true, (1421/12500)⟩, ⟨46, true, (25281/200000)⟩, ⟨379, true, (37497/250000)⟩, ⟨259, true, (166893/1000000)⟩, ⟨359, true, (167477/1000000)⟩, ⟨59, true, (15341/125000)⟩, ⟨247, true, (36813/200000)⟩, ⟨248, true, (110843/1000000)⟩, ⟨246, true, (207591/1000000)⟩, ⟨239, true, (213491/1000000)⟩, ⟨234, true, (24279/200000)⟩, ⟨456, true, (317847/1000000)⟩, ⟨124, true, (730613/1000000)⟩, ⟨237, true, (139849/1000000)⟩, ⟨169, false, (22129/62500)⟩, ⟨149, false, (5128436581/11000000000)⟩, ⟨345, false, (6824926183/15625000000)⟩, ⟨129, false, (5940703705451/11000000000000)⟩, ⟨128, false, (4332199101961/5500000000000)⟩, ⟨249, false, (387769360353/500000000000)⟩, ⟨124, false, (826321/1000000)⟩, ⟨49, false, (348283656019/500000000000)⟩, ⟨14, false, (118597/200000)⟩, ⟨45, false, (12778194859/20000000000)⟩, ⟨29, false, (208308121089/440000000000)⟩, ⟨28, false, (232472047713/440000000000)⟩, ⟨25, false, (12132831441/20000000000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (8800073817/15625000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (357842113/625000000)⟩, ⟨26, true, (93/1000)⟩]
theorem retainChecked18 : references state17 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 14, 15, 17, 18, 19, 22, 25, 28, 30, 31, 32, 35, 36, 37, 40, 41, 42, 43, 46, 47, 48, 51, 59, 62, 70, 71, 73, 74, 75, 76, 77, 79, 80, 81, 82, 83, 85, 86, 87, 88, 89, 90, 92, 93, 94, 95, 96, 97, 98, 99, 101, 103, 104, 105, 106] = some kept18 := by decide +kernel

def steps18 : List Step := [⟨.barycentric ⟨(0,2,4), 6, 2,8, false⟩, [16, 31, 24, 67, 15, 30], ⟨268, true, (68697/500000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [49, 0, 64, 68, 65, 30, 52], ⟨467, true, (109029/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,4, false⟩, [49, 60, 2, 69, 16, 35, 9], ⟨346, true, (60119/250000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,7, false⟩, [50, 61, 3, 70, 16, 39, 28], ⟨367, true, (36111/200000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 3,4, false⟩, [49, 56, 24, 68, 18, 12], ⟨347, true, (154691/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 2,4, true⟩, [48, 11, 64, 36, 48], ⟨246, false, (4069/15625)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 2,1, false⟩, [49, 12, 65, 37, 49], ⟨126, false, (5833/40000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 5,9, false⟩, [50, 13, 66, 38, 33, 60, 57], ⟨569, true, (135289/1000000)⟩⟩]
def state18 : List Endpoint := [⟨569, true, (135289/1000000)⟩, ⟨126, false, (5833/40000)⟩, ⟨246, false, (4069/15625)⟩, ⟨347, true, (154691/1000000)⟩, ⟨367, true, (36111/200000)⟩, ⟨346, true, (60119/250000)⟩, ⟨467, true, (109029/1000000)⟩, ⟨268, true, (68697/500000)⟩] ++ kept18
theorem checked18 : replayWithCorners facts clauses kept18 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.barycentric ⟨(2,4,1), 6, 1,9, true⟩, [51, 14, 67, 39, 17, 30], ⟨169, true, (127819/500000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 0,5, false⟩, [49, 0, 67, 68, 58, 13, 37], ⟨56, false, (340673/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 2,4, false⟩, [50, 1, 68, 69, 45, 20], ⟨246, true, (105963/500000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 4,1, true⟩, [51, 2, 69, 70, 54, 33], ⟨146, false, (511903/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,6, true⟩, [51, 66, 68, 7, 73, 1, 35], ⟨267, true, (31411/250000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,9, true⟩, [52, 67, 69, 8, 45, 23, 39], ⟨279, true, (30969/125000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 3,1, true⟩, [53, 68, 70, 9, 22, 71], ⟨137, true, (39107/125000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 5,1, true⟩, [54, 69, 71, 10, 16, 17], ⟨157, false, (73737/200000)⟩⟩]
def state19 : List Endpoint := [⟨157, false, (73737/200000)⟩, ⟨137, true, (39107/125000)⟩, ⟨279, true, (30969/125000)⟩, ⟨267, true, (31411/250000)⟩, ⟨146, false, (511903/1000000)⟩, ⟨246, true, (105963/500000)⟩, ⟨56, false, (340673/1000000)⟩, ⟨169, true, (127819/500000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.barycentric ⟨(3,4,5), 7, 6,9, true⟩, [55, 70, 72, 11, 33, 21, 8], ⟨679, true, (202941/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,9, false⟩, [20, 69, 2, 12, 44, 70, 67], ⟨579, true, (50839/500000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 0,5, false⟩, [6, 37, 16, 70, 64, 22, 8], ⟨57, false, (404239/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 0,6, false⟩, [7, 38, 17, 71, 43, 30], ⟨67, true, (18821/200000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 2,3, false⟩, [8, 39, 18, 72, 53, 82, 81], ⟨237, true, (36987/250000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 2,4, false⟩, [9, 40, 19, 73, 56, 10], ⟨247, true, (194113/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 2,1, false⟩, [10, 41, 20, 74, 65, 15], ⟨127, false, (65837/125000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 2,6, false⟩, [11, 42, 21, 75, 17, 82], ⟨267, false, (17229/125000)⟩⟩]
def state20 : List Endpoint := [⟨267, false, (17229/125000)⟩, ⟨127, false, (65837/125000)⟩, ⟨247, true, (194113/1000000)⟩, ⟨237, true, (36987/250000)⟩, ⟨67, true, (18821/200000)⟩, ⟨57, false, (404239/1000000)⟩, ⟨579, true, (50839/500000)⟩, ⟨679, true, (202941/1000000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def kept21 : List Endpoint := [⟨267, false, (17229/125000)⟩, ⟨127, false, (65837/125000)⟩, ⟨247, true, (194113/1000000)⟩, ⟨237, true, (36987/250000)⟩, ⟨67, true, (18821/200000)⟩, ⟨57, false, (404239/1000000)⟩, ⟨579, true, (50839/500000)⟩, ⟨679, true, (202941/1000000)⟩, ⟨157, false, (73737/200000)⟩, ⟨279, true, (30969/125000)⟩, ⟨267, true, (31411/250000)⟩, ⟨146, false, (511903/1000000)⟩, ⟨246, true, (105963/500000)⟩, ⟨246, false, (4069/15625)⟩, ⟨367, true, (36111/200000)⟩, ⟨346, true, (60119/250000)⟩, ⟨467, true, (109029/1000000)⟩, ⟨135, false, (310863/500000)⟩, ⟨134, false, (399067/500000)⟩, ⟨15, true, (208507/1000000)⟩, ⟨469, true, (186569/500000)⟩, ⟨146, true, (94581/200000)⟩, ⟨129, true, (206309/500000)⟩, ⟨14, true, (133387/250000)⟩, ⟨257, true, (70341/500000)⟩, ⟨167, true, (55283/200000)⟩, ⟨17, true, (86887/250000)⟩, ⟨145, true, (100933/500000)⟩, ⟨149, true, (10827/62500)⟩, ⟨256, true, (1421/12500)⟩, ⟨46, true, (25281/200000)⟩, ⟨359, true, (167477/1000000)⟩, ⟨248, true, (110843/1000000)⟩, ⟨456, true, (317847/1000000)⟩, ⟨169, false, (22129/62500)⟩, ⟨149, false, (5128436581/11000000000)⟩, ⟨345, false, (6824926183/15625000000)⟩, ⟨129, false, (5940703705451/11000000000000)⟩, ⟨128, false, (4332199101961/5500000000000)⟩, ⟨249, false, (387769360353/500000000000)⟩, ⟨124, false, (826321/1000000)⟩, ⟨49, false, (348283656019/500000000000)⟩, ⟨45, false, (12778194859/20000000000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (8800073817/15625000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (357842113/625000000)⟩, ⟨26, true, (93/1000)⟩]
theorem retainChecked21 : references state20 [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 12, 13, 18, 20, 21, 22, 25, 27, 28, 29, 30, 33, 36, 42, 43, 44, 45, 46, 47, 48, 51, 54, 58, 61, 62, 63, 64, 65, 66, 67, 68, 70, 74, 76, 77, 79, 80, 81, 82, 83, 84, 85, 86, 88, 89, 90, 91] = some kept21 := by decide +kernel

def steps21 : List Step := [⟨.barycentric ⟨(4,1,6), 7, 2,9, false⟩, [11, 25, 16, 44, 39, 22, 49], ⟨279, false, (72937/200000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 3,1, false⟩, [12, 26, 17, 45, 19, 47], ⟨137, false, (93249/200000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 4,5, false⟩, [13, 27, 18, 46, 29, 35], ⟨457, true, (100739/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 4,9, false⟩, [14, 28, 19, 47, 31, 23], ⟨479, true, (52343/500000)⟩⟩, ⟨.polynomial 81, [5, 12], ⟨125, false, (368159/500000)⟩⟩, ⟨.polynomial 82, [62, 9, 15], ⟨27, true, (312749/1000000)⟩⟩, ⟨.polynomial 0, [61, 36, 21], ⟨34, true, (459881/1000000)⟩⟩, ⟨.polynomial 83, [62, 11, 21], ⟨37, true, (18383/50000)⟩⟩]
def state21 : List Endpoint := [⟨37, true, (18383/50000)⟩, ⟨34, true, (459881/1000000)⟩, ⟨27, true, (312749/1000000)⟩, ⟨125, false, (368159/500000)⟩, ⟨479, true, (52343/500000)⟩, ⟨457, true, (100739/1000000)⟩, ⟨137, false, (93249/200000)⟩, ⟨279, false, (72937/200000)⟩] ++ kept21
theorem checked21 : replayWithCorners facts clauses kept21 steps21 = some state21 := by
  decide +kernel

def steps22 : List Step := [⟨.polynomial 84, [10, 32, 5], ⟨245, true, (217767/500000)⟩⟩, ⟨.polynomial 85, [21, 59, 30], ⟨124, true, (777831/1000000)⟩⟩, ⟨.polynomial 51, [12, 19, 6], ⟨249, true, (546551/1000000)⟩⟩, ⟨.polynomial 52, [61, 21, 36], ⟨127, true, (495059/1000000)⟩⟩, ⟨.polynomial 52, [13, 62, 22], ⟨167, false, (77013/250000)⟩⟩, ⟨.polynomial 55, [57, 29, 38], ⟨146, true, (119611/250000)⟩⟩, ⟨.polynomial 56, [30, 10, 21], ⟨469, true, (26041/62500)⟩⟩, ⟨.polynomial 6, [68, 47, 66, 5, 53], ⟨234, true, (131099/1000000)⟩⟩]
def state22 : List Endpoint := [⟨234, true, (131099/1000000)⟩, ⟨469, true, (26041/62500)⟩, ⟨146, true, (119611/250000)⟩, ⟨167, false, (77013/250000)⟩, ⟨127, true, (495059/1000000)⟩, ⟨249, true, (546551/1000000)⟩, ⟨124, true, (777831/1000000)⟩, ⟨245, true, (217767/500000)⟩] ++ state21
theorem checked22 : replayWithCorners facts clauses state21 steps22 = some state22 := by
  decide +kernel

def steps23 : List Step := [⟨.polynomial 86, [68, 25, 19, 65, 16], ⟨239, true, (16687/62500)⟩⟩, ⟨.polynomial 7, [7, 66, 6, 67, 30], ⟨129, true, (118241/250000)⟩⟩, ⟨.polynomial 7, [31, 55, 8, 67, 68], ⟨249, false, (367221/500000)⟩⟩, ⟨.polynomial 87, [48, 7, 43, 69, 19], ⟨125, true, (503233/1000000)⟩⟩, ⟨.polynomial 88, [15, 19, 44, 2, 8], ⟨259, false, (204003/500000)⟩⟩, ⟨.polynomial 89, [71, 30, 9, 70, 21], ⟨129, true, (1253/2500)⟩⟩, ⟨.polynomial 89, [72, 31, 10, 71, 59], ⟨267, true, (127913/1000000)⟩⟩, ⟨.polynomial 89, [60, 23, 11, 72, 73], ⟨279, false, (305351/1000000)⟩⟩]
def state23 : List Endpoint := [⟨279, false, (305351/1000000)⟩, ⟨267, true, (127913/1000000)⟩, ⟨129, true, (1253/2500)⟩, ⟨259, false, (204003/500000)⟩, ⟨125, true, (503233/1000000)⟩, ⟨249, false, (367221/500000)⟩, ⟨129, true, (118241/250000)⟩, ⟨239, true, (16687/62500)⟩] ++ state22
theorem checked23 : replayWithCorners facts clauses state22 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.polynomial 61, [80, 67, 43, 55, 41], ⟨59, true, (14181/100000)⟩⟩, ⟨.polynomial 90, [16, 68, 5, 70, 4], ⟨145, true, (10699/50000)⟩⟩, ⟨.polynomial 91, [6, 70, 14, 0, 66], ⟨157, true, (36967/200000)⟩⟩, ⟨.polynomial 19, [17, 70, 5, 1, 22], ⟨149, true, (30487/125000)⟩⟩, ⟨.polynomial 92, [16, 0, 6, 72, 68], ⟨179, true, (202529/1000000)⟩⟩, ⟨.polynomial 93, [79, 43, 6, 75, 16], ⟨236, true, (149/1600)⟩⟩, ⟨.polynomial 94, [0, 37, 79, 44, 30], ⟨369, true, (129471/500000)⟩⟩, ⟨.polynomial 63, [81, 16, 80, 17, 65], ⟨246, true, (23511/100000)⟩⟩]
def state24 : List Endpoint := [⟨246, true, (23511/100000)⟩, ⟨369, true, (129471/500000)⟩, ⟨236, true, (149/1600)⟩, ⟨179, true, (202529/1000000)⟩, ⟨149, true, (30487/125000)⟩, ⟨157, true, (36967/200000)⟩, ⟨145, true, (10699/50000)⟩, ⟨59, true, (14181/100000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def kept25 : List Endpoint := [⟨246, true, (23511/100000)⟩, ⟨369, true, (129471/500000)⟩, ⟨236, true, (149/1600)⟩, ⟨179, true, (202529/1000000)⟩, ⟨157, true, (36967/200000)⟩, ⟨59, true, (14181/100000)⟩, ⟨279, false, (305351/1000000)⟩, ⟨267, true, (127913/1000000)⟩, ⟨129, true, (1253/2500)⟩, ⟨249, false, (367221/500000)⟩, ⟨239, true, (16687/62500)⟩, ⟨234, true, (131099/1000000)⟩, ⟨167, false, (77013/250000)⟩, ⟨127, true, (495059/1000000)⟩, ⟨249, true, (546551/1000000)⟩, ⟨124, true, (777831/1000000)⟩, ⟨37, true, (18383/50000)⟩, ⟨34, true, (459881/1000000)⟩, ⟨27, true, (312749/1000000)⟩, ⟨137, false, (93249/200000)⟩, ⟨267, false, (17229/125000)⟩, ⟨127, false, (65837/125000)⟩, ⟨237, true, (36987/250000)⟩, ⟨57, false, (404239/1000000)⟩, ⟨579, true, (50839/500000)⟩, ⟨679, true, (202941/1000000)⟩, ⟨279, true, (30969/125000)⟩, ⟨367, true, (36111/200000)⟩, ⟨467, true, (109029/1000000)⟩, ⟨135, false, (310863/500000)⟩, ⟨14, true, (133387/250000)⟩, ⟨167, true, (55283/200000)⟩, ⟨17, true, (86887/250000)⟩, ⟨169, false, (22129/62500)⟩, ⟨149, false, (5128436581/11000000000)⟩, ⟨345, false, (6824926183/15625000000)⟩, ⟨129, false, (5940703705451/11000000000000)⟩, ⟨49, false, (348283656019/500000000000)⟩, ⟨45, false, (12778194859/20000000000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (8800073817/15625000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩]
theorem retainChecked25 : references state24 [0, 1, 2, 3, 5, 7, 8, 9, 10, 13, 15, 16, 19, 20, 21, 22, 24, 25, 26, 30, 32, 33, 35, 37, 38, 39, 41, 46, 48, 49, 55, 57, 58, 66, 67, 68, 69, 73, 74, 75, 76, 77, 79, 80, 81, 82, 86, 89] = some kept25 := by decide +kernel

def steps25 : List Step := [⟨.polynomial 95, [45, 25, 44, 31, 20], ⟨169, true, (161719/500000)⟩⟩, ⟨.polynomial 95, [21, 34, 45, 32, 46], ⟨679, false, (248331/1000000)⟩⟩, ⟨.polynomial 96, [20, 5, 34, 28, 23], ⟨79, true, (283743/1000000)⟩⟩, ⟨.polynomial 97, [19, 27, 0, 45, 26], ⟨379, true, (31551/200000)⟩⟩, ⟨.polynomial 98, [26, 8, 17, 46, 23], ⟨257, true, (78699/500000)⟩⟩, ⟨.polynomial 99, [27, 8, 18, 1, 11], ⟨137, true, (353893/1000000)⟩⟩, ⟨.polynomial 99, [12, 25, 28, 9, 19], ⟨379, false, (227053/1000000)⟩⟩, ⟨.polynomial 100, [20, 35, 14, 47, 19], ⟨247, true, (213833/1000000)⟩⟩]
def state25 : List Endpoint := [⟨247, true, (213833/1000000)⟩, ⟨379, false, (227053/1000000)⟩, ⟨137, true, (353893/1000000)⟩, ⟨257, true, (78699/500000)⟩, ⟨379, true, (31551/200000)⟩, ⟨79, true, (283743/1000000)⟩, ⟨679, false, (248331/1000000)⟩, ⟨169, true, (161719/500000)⟩] ++ kept25
theorem checked25 : replayWithCorners facts clauses kept25 steps25 = some state25 := by
  decide +kernel

def steps26 : List Step := [⟨.polynomial 101, [3, 11, 21, 32, 14], ⟨157, true, (53849/200000)⟩⟩, ⟨.polynomial 102, [3, 37, 36, 49, 21], ⟨347, true, (89881/500000)⟩⟩, ⟨.polynomial 103, [52, 35, 37, 34, 3], ⟨567, true, (163979/1000000)⟩⟩, ⟨.polynomial 104, [51, 0, 39, 2, 23], ⟨457, true, (72399/500000)⟩⟩, ⟨.polynomial 105, [22, 15, 20, 8, 18], ⟨139, true, (54503/125000)⟩⟩, ⟨.polynomial 20, [27, 52, 21, 54, 47], ⟨259, true, (209001/1000000)⟩⟩, ⟨.polynomial 106, [0, 13, 58, 53, 50], ⟨569, true, (141183/1000000)⟩⟩, ⟨.polynomial 107, [16, 39, 11, 0, 13], ⟨359, true, (19571/100000)⟩⟩]
def state26 : List Endpoint := [⟨359, true, (19571/100000)⟩, ⟨569, true, (141183/1000000)⟩, ⟨259, true, (209001/1000000)⟩, ⟨139, true, (54503/125000)⟩, ⟨457, true, (72399/500000)⟩, ⟨567, true, (163979/1000000)⟩, ⟨347, true, (89881/500000)⟩, ⟨157, true, (53849/200000)⟩] ++ state25
theorem checked26 : replayWithCorners facts clauses state25 steps26 = some state26 := by
  decide +kernel

def kept27 : List Endpoint := [⟨359, true, (19571/100000)⟩, ⟨139, true, (54503/125000)⟩, ⟨457, true, (72399/500000)⟩, ⟨347, true, (89881/500000)⟩, ⟨157, true, (53849/200000)⟩, ⟨247, true, (213833/1000000)⟩, ⟨379, false, (227053/1000000)⟩, ⟨246, true, (23511/100000)⟩, ⟨236, true, (149/1600)⟩, ⟨179, true, (202529/1000000)⟩, ⟨59, true, (14181/100000)⟩, ⟨249, false, (367221/500000)⟩, ⟨234, true, (131099/1000000)⟩, ⟨124, true, (777831/1000000)⟩, ⟨34, true, (459881/1000000)⟩, ⟨137, false, (93249/200000)⟩, ⟨267, false, (17229/125000)⟩, ⟨579, true, (50839/500000)⟩, ⟨135, false, (310863/500000)⟩, ⟨14, true, (133387/250000)⟩, ⟨345, false, (6824926183/15625000000)⟩, ⟨49, false, (348283656019/500000000000)⟩, ⟨45, false, (12778194859/20000000000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (8800073817/15625000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩]
theorem retainChecked27 : references state26 [0, 3, 4, 6, 7, 8, 9, 16, 18, 19, 21, 25, 27, 31, 33, 35, 36, 40, 45, 46, 51, 53, 54, 55, 57, 58, 59, 60, 61, 62, 63] = some kept27 := by decide +kernel

def steps27 : List Step := [⟨.polynomial 108, [26, 29, 4, 14, 25, 19, 15], ⟨45, true, (242167/500000)⟩⟩, ⟨.polynomial 109, [24, 15, 2, 0, 1, 20, 19], ⟨49, true, (144103/250000)⟩⟩, ⟨.polynomial 109, [20, 23, 25, 16, 2, 21, 1], ⟨139, false, (590263/1000000)⟩⟩, ⟨.polynomial 22, [28, 1, 20, 17, 3, 32, 25], ⟨379, true, (185577/1000000)⟩⟩, ⟨.polynomial 22, [29, 2, 21, 18, 4, 33, 10], ⟨45, true, (2611/5000)⟩⟩, ⟨.polynomial 110, [14, 17, 1, 18, 6, 10, 16], ⟨137, true, (8991/25000)⟩⟩, ⟨.polynomial 111, [1, 33, 30, 36, 16, 13, 27], ⟨256, true, (130001/1000000)⟩⟩, ⟨.polynomial 112, [9, 15, 32, 14, 10, 0, 27], ⟨267, true, (13443/100000)⟩⟩]
def state27 : List Endpoint := [⟨267, true, (13443/100000)⟩, ⟨256, true, (130001/1000000)⟩, ⟨137, true, (8991/25000)⟩, ⟨45, true, (2611/5000)⟩, ⟨379, true, (185577/1000000)⟩, ⟨139, false, (590263/1000000)⟩, ⟨49, true, (144103/250000)⟩, ⟨45, true, (242167/500000)⟩] ++ kept27
theorem checked27 : replayWithCorners facts clauses kept27 steps27 = some state27 := by
  decide +kernel

def steps28 : List Step := [⟨.polynomial 112, [28, 24, 10, 16, 33, 15, 11], ⟨256, false, (69133/500000)⟩⟩, ⟨.polynomial 113, [6, 25, 3, 36, 5, 37, 17], ⟨179, false, (329149/1000000)⟩⟩, ⟨.polynomial 114, [0, 1, 27, 38, 33, 2, 37], ⟨157, false, (253249/1000000)⟩⟩]
def state28 : List Endpoint := [⟨157, false, (253249/1000000)⟩, ⟨179, false, (329149/1000000)⟩, ⟨256, false, (69133/500000)⟩] ++ state27
theorem checked28 : replayWithCorners facts clauses state27 steps28 = some state28 := by
  decide +kernel

theorem excluded (p : MixedSigns.AB_EF.RegionalPlacement .lowy a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 0 4)
    (hbox : BoundsRpppmm.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAPR : OrientHolds true (Bracket.eval W (0,6,8)))
    (hBHP : OrientHolds false (Bracket.eval W (2,1,6)))
    (hBPS : OrientHolds false (Bracket.eval W (2,6,9)))
    (hCFQ : OrientHolds false (Bracket.eval W (3,5,7))) : False := by
  have hs := signs_hold p hc hbox hEHQ hACP hAPR hBHP hBPS hCFQ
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
  have hkept10 := retain_endpoints hstate9 retainChecked10
  have hstate10 := replayWithCorners_sound hs hx hr hkept10 checked10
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
  have hkept21 := retain_endpoints hstate20 retainChecked21
  have hstate21 := replayWithCorners_sound hs hx hr hkept21 checked21
  have hstate22 := replayWithCorners_sound hs hx hr hstate21 checked22
  have hstate23 := replayWithCorners_sound hs hx hr hstate22 checked23
  have hstate24 := replayWithCorners_sound hs hx hr hstate23 checked24
  have hkept25 := retain_endpoints hstate24 retainChecked25
  have hstate25 := replayWithCorners_sound hs hx hr hkept25 checked25
  have hstate26 := replayWithCorners_sound hs hx hr hstate25 checked26
  have hkept27 := retain_endpoints hstate26 retainChecked27
  have hstate27 := replayWithCorners_sound hs hx hr hkept27 checked27
  have hstate28 := replayWithCorners_sound hs hx hr hstate27 checked28
  exact false_of_endpoints (index := areaIndex (5,1,7))
    (l := 15) (u := 0) (low := (53849/200000)) (high := (253249/1000000))
    hstate28 (by decide +kernel) (by decide +kernel) (by norm_num)


end Stage0

theorem excluded (p : MixedSigns.AB_EF.RegionalPlacement .lowy a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 0 4)
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAPR : OrientHolds true (Bracket.eval W (0,6,8)))
    (hBHP : OrientHolds false (Bracket.eval W (2,1,6)))
    (hBPS : OrientHolds false (Bracket.eval W (2,6,9)))
    (hCFQ : OrientHolds false (Bracket.eval W (3,5,7))) : False := by
  have hbox := BoundsRpppmm.bounds_hold p hc  hEHQ hACP hAPR hBHP hBPS
  exact Stage0.excluded p hc hbox hEHQ hACP hAPR hBHP hBPS hCFQ

end Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.AB_EF.RegionLowy.Rpppmmm
