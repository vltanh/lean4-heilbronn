module

public import Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.REHA
public import Heilbronn.Ten.SixBoundary.OppositeCaps.SignGeometry
public import Heilbronn.Ten.SixBoundary.OppositeCaps.ExtremeSigns
public import Heilbronn.Ten.SixBoundary.OppositeCaps.LineOrder
public import Heilbronn.Ten.SixBoundary.OppositeCaps.ScalarModel
public import Heilbronn.Ten.SixBoundary.OppositeCaps.SpreadFactors
public import Heilbronn.Ten.SixBoundary.OppositeCaps.Separation
public import Heilbronn.Ten.SixBoundary.OppositeCaps.CaseTree
public import Heilbronn.Ten.OneCorner.CentralPairThreeCaps.PhysicalTerminal
public import Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.REHABoundsRmpppm

/-! The scalar contradiction of the HA/RE route BoundsRmpppmmpp. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.RE_HA.BoundsRmpppmmpp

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

open MixedSigns.RE_HA (base)

namespace Stage0

def facts : List SFact := [Bracket.fact (0,7,9) true, Bracket.fact (0,4,7) false, Bracket.fact (2,5,7) false, Bracket.fact (5,0,7) true, Bracket.fact (7,9,4) false, Bracket.fact (6,9,0) true, Bracket.fact (7,8,5) true, Bracket.fact (6,8,1) true, Bracket.fact (6,8,9) true, Bracket.fact (7,2,9) false, Bracket.fact (3,6,9) false, Bracket.fact (7,0,3) true, Bracket.fact (2,7,8) false, Bracket.fact (2,6,4) false, Bracket.fact (5,6,8) true, Bracket.fact (4,6,9) false, Bracket.fact (3,5,6) true, Bracket.fact (2,6,8) false, Bracket.fact (2,1,7) false, Bracket.fact (0,5,6) false, Bracket.fact (0,4,6) true, Bracket.fact (2,4,7) true, Bracket.fact (2,5,6) true, Bracket.fact (2,1,6) false, Bracket.fact (2,6,9) false, Bracket.fact (3,5,7) true, Bracket.fact (3,7,9) true] ++ base

theorem signs_hold (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 7 3)
    (hbox : BoundsRmpppm.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAEP : OrientHolds true (Bracket.eval W (0,4,6)))
    (hBEQ : OrientHolds true (Bracket.eval W (2,4,7)))
    (hBFP : OrientHolds true (Bracket.eval W (2,5,6)))
    (hBHP : OrientHolds false (Bracket.eval W (2,1,6)))
    (hBPS : OrientHolds false (Bracket.eval W (2,6,9)))
    (hCFQ : OrientHolds true (Bracket.eval W (3,5,7)))
    (hCQS : OrientHolds true (Bracket.eval W (3,7,9))) : AllHold (SFact.Holds W) facts := by
  have hP := p.lower_in_radial_octagon
  have hQ := p.upper_in_radial_octagon
  let tb0 := Bracket.fact (0,5,6) false :: Bracket.fact (0,4,6) true :: Bracket.fact (2,4,7) true :: Bracket.fact (2,5,6) true :: Bracket.fact (2,1,6) false :: Bracket.fact (2,6,9) false :: Bracket.fact (3,5,7) true :: Bracket.fact (3,7,9) true :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) false hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,6) true hAEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,4,7) true hBEQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,5,6) true hBFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,1,6) false hBHP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,6,9) false hBPS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,5,7) true hCFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,7,9) true hCQS, base_holds p hc⟩⟩⟩⟩⟩⟩⟩⟩
  have hf0 : SFact.Holds W (Bracket.fact (2,1,7) false) := by
    apply Bracket.fact_intro (2,1,7) false
    have hl := p.domain.abs_clearance (a := 2) (b := 1) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpppm.Stage1.terminalBox 2 1 7 true
            [(-1,[1, 9]), (-1,[5, 8]), (1,[1, 5])] ((764425690369/15687500000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb1 := (Bracket.fact (2,1,7) false) :: tb0
  have ht1 : AllHold (SFact.Holds W) tb1 :=
    List.forall_mem_cons.mpr ⟨hf0,ht0⟩
  have hf1 : SFact.Holds W (Bracket.fact (2,6,8) false) := by
    apply Bracket.fact_intro (2,6,8) false
    have hl := p.domain.abs_clearance (a := 2) (b := 6) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpppm.Stage1.terminalBox 2 6 8 true
            [(1,[6, 11]), (-1,[1, 11]), (-1,[7, 10]), (1,[1, 7])] ((1825412263899/25100000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb2 := (Bracket.fact (2,6,8) false) :: tb1
  have ht2 : AllHold (SFact.Holds W) tb2 :=
    List.forall_mem_cons.mpr ⟨hf1,ht1⟩
  have hf2 : SFact.Holds W (Bracket.fact (3,5,6) true) := by
    apply Bracket.fact_intro (3,5,6) true
    have hl := p.domain.abs_clearance (a := 3) (b := 5) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpppm.Stage1.terminalBox 3 5 6 false
            [(-1,[4, 7]), (1,[2, 7]), (1,[6]), (-1,[2])] ((151622251101/2750000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb3 := (Bracket.fact (3,5,6) true) :: tb2
  have ht3 : AllHold (SFact.Holds W) tb3 :=
    List.forall_mem_cons.mpr ⟨hf2,ht2⟩
  have hf3 : SFact.Holds W (Bracket.fact (4,6,9) false) := by
    apply Bracket.fact_intro (4,6,9) false
    have hl := p.domain.abs_clearance (a := 4) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpppm.Stage1.terminalBox 4 6 9 true
            [(1,[6, 13]), (-1,[3, 6]), (-1,[13]), (-1,[7, 12]), (1,[7]), (1,[3, 12])] ((2098930779751/34512500000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb4 := (Bracket.fact (4,6,9) false) :: tb3
  have ht4 : AllHold (SFact.Holds W) tb4 :=
    List.forall_mem_cons.mpr ⟨hf3,ht3⟩
  have hf4 : SFact.Holds W (Bracket.fact (5,6,8) true) := by
    apply Bracket.fact_intro (5,6,8) true
    have hl := p.domain.abs_clearance (a := 5) (b := 6) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpppm.Stage1.terminalBox 5 6 8 false
            [(-1,[6, 11]), (1,[6]), (1,[4, 11]), (1,[7, 10]), (-1,[4, 7]), (-1,[10])] ((-11826668926231/690250000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb5 := (Bracket.fact (5,6,8) true) :: tb4
  have ht5 : AllHold (SFact.Holds W) tb5 :=
    List.forall_mem_cons.mpr ⟨hf4,ht4⟩
  let tb13 := (Bracket.fact (7,8,5) true) :: (Bracket.fact (6,8,1) true) :: (Bracket.fact (6,8,9) true) :: (Bracket.fact (7,2,9) false) :: (Bracket.fact (3,6,9) false) :: (Bracket.fact (7,0,3) true) :: (Bracket.fact (2,7,8) false) :: (Bracket.fact (2,6,4) false) :: tb5
  have ht13 : AllHold (SFact.Holds W) tb13 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨4, .hull 5, .central false, .hull 4, false, false⟩, ⟨3, .hull 6, .central true, .hull 5, false, false⟩, ⟨2, .hull 6, .central true, .hull 5, false, true⟩, ⟨6, .hull 4, .central false, .hull 3, false, false⟩, ⟨6, .central true, .hull 3, .hull 4, false, false⟩, ⟨6, .hull 5, .central false, .hull 3, false, true⟩, ⟨7, .hull 4, .central false, .hull 3, false, true⟩, ⟨5, .hull 6, .central true, .hull 5, false, true⟩]) ht5 (by rfl)
  let tb15 := (Bracket.fact (7,9,4) false) :: (Bracket.fact (6,9,0) true) :: tb13
  have ht15 : AllHold (SFact.Holds W) tb15 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨0, .hull 6, .central false, .hull 5, false, true⟩, ⟨4, .central true, .hull 2, .hull 3, false, false⟩]) ht13 (by rfl)
  have hf15 : SFact.Holds W (Bracket.fact (5,0,7) true) := by
    apply Bracket.fact_intro (5,0,7) true
    exact p.entry_cap_outside (k := 5) hc hP hQ
      (p.interior 2).2.1 (p.interior 3).2.2.2 (by decide) (by decide)
  let tb16 := (Bracket.fact (5,0,7) true) :: tb15
  have ht16 : AllHold (SFact.Holds W) tb16 :=
    List.forall_mem_cons.mpr ⟨hf15,ht15⟩
  have hf16 : SFact.Holds W (Bracket.fact (2,5,7) false) := by
    have hp : InTriangle (W 6) (W 2) (W 5) (W 0) := ⟨Bracket.read_sound (b := (2,5,6)) (sg := true) ht16 (by decide), Bracket.read_sound (b := (5,0,6)) (sg := true) ht16 (by decide), Bracket.read_sound (b := (0,2,6)) (sg := true) ht16 (by decide)⟩
    have hout : ¬ InTriangle (W 7) (W 2) (W 5) (W 0) := by
      intro hq
      have hc := p.two_triangle_cost (i := 1) (j := 5) (k := 0) (by decide) (by decide) (by decide) hp hq
      have hcap := p.long_triangle_caps.2.2.2.1
      rw [sarea_cycle (V 0) (V 1) (V 5)] at hc
      exact (hcap.trans (by norm_num : (69/100:ℝ) < 347/500)).not_ge hc
    have h := negative_of_triangle_outside hout
      (p.actual_noncollinear 2 5 7 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (5,0,7)) (sg := true) ht16 (by decide)) (Bracket.read_sound (b := (0,2,7)) (sg := true) ht16 (by decide))
    apply Bracket.fact_intro (2,5,7) false
    exact h
  let tb17 := (Bracket.fact (2,5,7) false) :: tb16
  have ht17 : AllHold (SFact.Holds W) tb17 :=
    List.forall_mem_cons.mpr ⟨hf16,ht16⟩
  have hf17 : SFact.Holds W (Bracket.fact (0,4,7) false) := by
    have hp : InTriangle (W 6) (W 0) (W 4) (W 5) := ⟨Bracket.read_sound (b := (0,4,6)) (sg := true) ht17 (by decide), Bracket.read_sound (b := (4,5,6)) (sg := true) ht17 (by decide), Bracket.read_sound (b := (5,0,6)) (sg := true) ht17 (by decide)⟩
    have hout : ¬ InTriangle (W 7) (W 0) (W 4) (W 5) := by
      intro hq
      have hc := p.two_triangle_cost (i := 0) (j := 4) (k := 5) (by decide) (by decide) (by decide) hp hq
      have hcap := p.long_triangle_caps.1
      exact (hcap.trans (by norm_num : (69/100:ℝ) < 347/500)).not_ge hc
    have h := negative_of_triangle_outside hout
      (p.actual_noncollinear 0 4 7 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (4,5,7)) (sg := true) ht17 (by decide)) (Bracket.read_sound (b := (5,0,7)) (sg := true) ht17 (by decide))
    apply Bracket.fact_intro (0,4,7) false
    exact h
  let tb18 := (Bracket.fact (0,4,7) false) :: tb17
  have ht18 : AllHold (SFact.Holds W) tb18 :=
    List.forall_mem_cons.mpr ⟨hf17,ht17⟩
  have hf18 : SFact.Holds W (Bracket.fact (0,7,9) true) :=
    Plucker.infer_sound (p := ⟨0,2,4,7,9⟩) ht18
      (by decide : Plucker.infer ⟨0,2,4,7,9⟩ tb18 = some (Bracket.fact (0,7,9) true))
  let tb19 := (Bracket.fact (0,7,9) true) :: tb18
  have ht19 : AllHold (SFact.Holds W) tb19 :=
    List.forall_mem_cons.mpr ⟨hf18,ht18⟩
  exact ht19

def seeds : List Endpoint := [⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨349, false, (52059629949/63001000000)⟩, ⟨134, false, (220/251)⟩, ⟨345, false, (141208199/251000000)⟩, ⟨129, false, (142668919/251000000)⟩, ⟨128, false, (52743206361/63001000000)⟩, ⟨125, false, (52426270669/63001000000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (2908323117/3465055000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (26266112273/31500500000)⟩, ⟨29, false, (3015767497713/5500000000000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨468, true, (279/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨359, true, (279/1000)⟩, ⟨358, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (109791801/251000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (109791801/251000000)⟩, ⟨345, true, (31/251)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨129, true, (279/1000)⟩, ⟨127, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨248, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨246, true, (279/1000)⟩, ⟨124, true, (347/500)⟩, ⟨245, true, (279/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨235, true, (279/1000)⟩, ⟨79, true, (279/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (279/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨59, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (279/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨49, true, (279/1000)⟩, ⟨48, true, (279/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨45, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨35, true, (347/500)⟩, ⟨34, true, (3905302593403/13805000000000)⟩, ⟨29, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (279/1000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : MixedPlacement a h b c e f X) (hbox : BoundsRmpppm.Stage1.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (3,5,9) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpppm.Stage1.terminalBox 3 5 9 true
              [(1,[4, 13]), (-1,[2, 13]), (-1,[12]), (1,[2])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,1) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpppm.Stage1.terminalBox 3 5 1 true
              [(1,[4, 5]), (-1,[2, 5]), (1,[2])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,9) true (52059629949/63001000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpppm.Stage1.terminalBox 3 4 9 true
              [(1,[13]), (-1,[2, 13]), (-1,[3, 12]), (1,[2, 3])] ((52059629949/63001000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,1) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpppm.Stage1.terminalBox 3 4 1 true
              [(1,[5]), (-1,[2, 5]), (1,[2, 3])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,5) true (141208199/251000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpppm.Stage1.terminalBox 3 4 5 true
              [(1,[]), (-1,[2]), (-1,[3, 4]), (1,[2, 3])] ((141208199/251000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,1,9) false (142668919/251000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpppm.Stage1.terminalBox 2 1 9 false
              [(1,[1, 13]), (1,[5, 12]), (-1,[1, 5])] ((142668919/251000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,1,8) false (52743206361/63001000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpppm.Stage1.terminalBox 2 1 8 false
              [(1,[1, 11]), (1,[5, 10]), (-1,[1, 5])] ((52743206361/63001000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,1) true (52426270669/63001000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpppm.Stage1.terminalBox 2 5 1 true
              [(1,[4, 5]), (-1,[1, 5]), (1,[1])] ((52426270669/63001000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,9) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpppm.Stage1.terminalBox 2 4 9 true
              [(1,[13]), (-1,[1, 13]), (-1,[3, 12]), (1,[1, 3])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,1) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpppm.Stage1.terminalBox 2 4 1 true
              [(1,[5]), (-1,[1, 5]), (1,[1, 3])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,5) true (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cap_seed hs (2,3,1) true (41580/63001) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpppm.Stage1.terminalBox 2 3 1 true
              [(1,[2, 5]), (-1,[1, 5])] ((41580/63001))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,5) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpppm.Stage1.terminalBox 2 3 5 true
              [(1,[2]), (-1,[1])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,4) true (41580/63001) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpppm.Stage1.terminalBox 2 3 4 true
              [(1,[2, 3]), (-1,[1, 3])] ((41580/63001))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,1,8) false (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpppm.Stage1.terminalBox 0 1 8 false
              [(1,[5, 10]), (-1,[0, 10])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,8) false (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpppm.Stage1.terminalBox 0 5 8 false
              [(-1,[4, 11]), (1,[0, 4]), (1,[10]), (-1,[0, 10])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,8) false (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpppm.Stage1.terminalBox 0 4 8 false
              [(-1,[11]), (1,[0]), (1,[3, 10]), (-1,[0, 10])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,1) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpppm.Stage1.terminalBox 0 4 1 true
              [(1,[5]), (-1,[0])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,5) true (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cap_seed hs (0,3,9) true (2908323117/3465055000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpppm.Stage1.terminalBox 0 3 9 true
              [(1,[2, 13]), (-1,[0, 2]), (1,[0, 12])] ((2908323117/3465055000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,1) true (41580/63001) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpppm.Stage1.terminalBox 0 3 1 true
              [(1,[2, 5]), (-1,[0, 2])] ((41580/63001))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,5) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpppm.Stage1.terminalBox 0 3 5 true
              [(1,[2]), (-1,[0, 2]), (1,[0, 4])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,4) true (26266112273/31500500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpppm.Stage1.terminalBox 0 3 4 true
              [(1,[2, 3]), (-1,[0, 2]), (1,[0])] ((26266112273/31500500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,9) true (3015767497713/5500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpppm.Stage1.terminalBox 0 2 9 true
              [(1,[1, 13]), (-1,[0, 1]), (1,[0, 12])] ((3015767497713/5500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,5) true (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.2.2.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cap_seed hs (0,2,4) true (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.2.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cost_seed p.domain hs (6,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (4,5,1) true (31/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpppm.Stage1.terminalBox 4 5 1 false
              [(-1,[4, 5]), (1,[3, 4]), (1,[5]), (-1,[])] ((-31/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,5,1) true (109791801/251000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpppm.Stage1.terminalBox 3 5 1 false
              [(-1,[4, 5]), (1,[2, 5]), (-1,[2])] ((-109791801/251000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,4,1) true (109791801/251000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpppm.Stage1.terminalBox 3 4 1 false
              [(-1,[5]), (1,[2, 5]), (-1,[2, 3])] ((-109791801/251000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,4,5) true (31/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpppm.Stage1.terminalBox 3 4 5 false
              [(-1,[]), (1,[2]), (1,[3, 4]), (-1,[2, 3])] ((-31/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,6,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,9) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,7) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,6) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,1) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,1) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,7,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,7) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,8) false [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,7) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,5) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,1) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,5) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,3,4) true (3905302593403/13805000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpppm.Stage1.terminalBox 0 3 4 false
              [(-1,[2, 3]), (1,[0, 2]), (-1,[0])] ((-3905302593403/13805000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,5) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def rel : Relation := Relation.fan (0,3,5) 6
def clause : Clause := [[(1,[35]), (-1,[36]), (-1,[356]), (-1,[56])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C0

namespace C1
def rel : Relation := Relation.fan (0,3,5) 7
def clause : Clause := [[(1,[35]), (-1,[37]), (-1,[357]), (-1,[57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.fan (0,5,8) 6
def clause : Clause := [[(1,[58]), (-1,[56]), (-1,[568]), (-1,[68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.fan (2,4,1) 7
def clause : Clause := [[(1,[124]), (-1,[247]), (-1,[147]), (-1,[127])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨0,3,4,5,6⟩
def clause : Clause := [[(-1,[34, 56]), (-1,[35, 46]), (1,[36, 45])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨0,3,5,1,9⟩
def clause : Clause := [[(-1,[35, 19]), (-1,[13, 59]), (1,[39, 15])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨0,4,5,6,8⟩
def clause : Clause := [[(1,[45, 68]), (-1,[46, 58]), (-1,[48, 56])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨2,3,4,1,8⟩
def clause : Clause := [[(1,[234, 128]), (-1,[123, 248]), (-1,[238, 124])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨3,0,2,5,8⟩
def clause : Clause := [[(-1,[23, 358]), (-1,[35, 238]), (1,[38, 235])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨3,2,4,1,8⟩
def clause : Clause := [[(1,[234, 138]), (-1,[123, 348]), (-1,[238, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨5,0,3,1,9⟩
def clause : Clause := [[(-1,[35, 159]), (-1,[15, 359]), (1,[59, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.plucker ⟨1,2,3,4,6⟩
def clause : Clause := [[(1,[123, 146]), (-1,[124, 136]), (-1,[126, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.plucker ⟨1,2,3,5,9⟩
def clause : Clause := [[(-1,[123, 159]), (1,[125, 139]), (-1,[129, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.plucker ⟨1,2,4,5,9⟩
def clause : Clause := [[(-1,[124, 159]), (1,[125, 149]), (-1,[129, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.plucker ⟨7,0,2,4,1⟩
def clause : Clause := [[(1,[27, 147]), (-1,[47, 127]), (-1,[17, 247])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.plucker ⟨7,0,3,5,9⟩
def clause : Clause := [[(1,[37, 579]), (-1,[57, 379]), (-1,[79, 357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.plucker ⟨8,0,3,4,5⟩
def clause : Clause := [[(-1,[38, 458]), (1,[48, 358]), (-1,[58, 348])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.six 0 4 2 3 1 6
def clause : Clause := [[(-1,[123, 46]), (-1,[136, 24]), (-1,[126, 34]), (1,[236, 14])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.six 0 5 3 1 6 8
def clause : Clause := [[(-1,[136, 58]), (1,[168, 35]), (-1,[368, 15]), (-1,[138, 56])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.six 2 4 3 1 7 9
def clause : Clause := [[(1,[137, 249]), (-1,[179, 234]), (-1,[379, 124]), (-1,[139, 247])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.six 2 6 0 3 5 9
def clause : Clause := [[(-1,[35, 269]), (-1,[359, 26]), (-1,[59, 236]), (1,[39, 256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.six 3 5 0 4 7 9
def clause : Clause := [[(-1,[47, 359]), (1,[479, 35]), (-1,[79, 345]), (-1,[49, 357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.six 3 5 0 6 7 8
def clause : Clause := [[(-1,[67, 358]), (-1,[678, 35]), (1,[78, 356]), (-1,[68, 357])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.six 3 1 0 4 5 6
def clause : Clause := [[(-1,[45, 136]), (1,[456, 13]), (-1,[56, 134]), (-1,[46, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.six 3 1 0 5 6 7
def clause : Clause := [[(-1,[56, 137]), (1,[567, 13]), (-1,[67, 135]), (-1,[57, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.six 3 7 2 4 1 9
def clause : Clause := [[(-1,[124, 379]), (-1,[149, 237]), (-1,[129, 347]), (1,[249, 137])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.six 6 8 0 3 5 7
def clause : Clause := [[(-1,[35, 678]), (-1,[357, 68]), (-1,[57, 368]), (1,[37, 568])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.six 7 9 0 2 3 5
def clause : Clause := [[(-1,[23, 579]), (-1,[235, 79]), (1,[35, 279]), (-1,[25, 379])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.affine (0,2,5,6)
def clause : Clause := [[(1,[25]), (-1,[56]), (-1,[26]), (-1,[256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.affine (0,3,4,7)
def clause : Clause := [[(1,[34]), (-1,[47]), (-1,[37]), (-1,[347])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.affine (0,4,5,6)
def clause : Clause := [[(1,[45]), (-1,[56]), (-1,[46]), (-1,[456])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.affine (0,4,1,6)
def clause : Clause := [[(1,[14]), (-1,[16]), (-1,[46]), (-1,[146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.affine (0,4,7,8)
def clause : Clause := [[(-1,[47]), (-1,[78]), (1,[48]), (-1,[478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.affine (0,5,6,7)
def clause : Clause := [[(-1,[56]), (-1,[67]), (1,[57]), (-1,[567])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.affine (2,3,1,6)
def clause : Clause := [[(1,[123]), (-1,[126]), (-1,[236]), (-1,[136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.affine (2,4,7,9)
def clause : Clause := [[(-1,[247]), (-1,[279]), (1,[249]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.affine (3,4,7,9)
def clause : Clause := [[(-1,[347]), (-1,[379]), (1,[349]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.affine (3,5,7,9)
def clause : Clause := [[(-1,[357]), (-1,[379]), (1,[359]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C37

namespace C38
def terms : SignedPoly := earSupportTerms (2,4,5,9,1) true (20164/15625)
def clause : Clause := [(terms.index facts).getD []]
end C38

namespace C39
def terms : SignedPoly := [((-10137/20000),[]), (1,[(5,0,3)]), (1,[(0,6,7)]), (1,[(3,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C39

namespace C40
def terms : SignedPoly := [((-10137/20000),[]), (1,[(2,4,1)]), (-1,[(4,6,7)]), (-1,[(1,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C40

namespace C41
def rel : Relation := Relation.fan (0,3,4) 7
def clause : Clause := [[(1,[34]), (-1,[37]), (-1,[347]), (-1,[47])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C41

namespace C42
def rel : Relation := Relation.fan (0,3,1) 6
def clause : Clause := [[(1,[13]), (-1,[36]), (-1,[136]), (-1,[16])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C42

namespace C43
def rel : Relation := Relation.fan (0,4,5) 6
def clause : Clause := [[(1,[45]), (-1,[46]), (-1,[456]), (-1,[56])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C43

namespace C44
def rel : Relation := Relation.fan (0,4,8) 7
def clause : Clause := [[(1,[48]), (-1,[47]), (-1,[478]), (-1,[78])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C44

namespace C45
def rel : Relation := Relation.fan (0,4,9) 6
def clause : Clause := [[(1,[49]), (-1,[46]), (-1,[469]), (-1,[69])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C45

namespace C46
def rel : Relation := Relation.fan (0,5,7) 6
def clause : Clause := [[(1,[57]), (-1,[56]), (-1,[567]), (-1,[67])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C46

namespace C47
def rel : Relation := Relation.fan (0,7,9) 6
def clause : Clause := [[(1,[79]), (-1,[67]), (-1,[679]), (-1,[69])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C47

namespace C48
def rel : Relation := Relation.fan (2,3,5) 7
def clause : Clause := [[(1,[235]), (-1,[237]), (-1,[357]), (-1,[257])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C48

namespace C49
def rel : Relation := Relation.fan (2,3,1) 6
def clause : Clause := [[(1,[123]), (-1,[236]), (-1,[136]), (-1,[126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C49

namespace C50
def rel : Relation := Relation.fan (2,4,6) 7
def clause : Clause := [[(1,[246]), (-1,[247]), (-1,[467]), (-1,[267])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C50

namespace C51
def rel : Relation := Relation.fan (2,1,9) 6
def clause : Clause := [[(1,[129]), (-1,[126]), (-1,[169]), (-1,[269])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C51

namespace C52
def rel : Relation := Relation.fan (3,5,9) 7
def clause : Clause := [[(1,[359]), (-1,[357]), (-1,[579]), (-1,[379])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C52

namespace C53
def rel : Relation := Relation.fan (4,6,8) 7
def clause : Clause := [[(1,[468]), (-1,[467]), (-1,[678]), (-1,[478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C53

namespace C54
def rel : Relation := Relation.six 3 7 0 4 5 8
def clause : Clause := [[(-1,[45, 378]), (-1,[458, 37]), (1,[58, 347]), (-1,[48, 357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C54

namespace C55
def rel : Relation := Relation.six 1 6 0 3 5 9
def clause : Clause := [[(-1,[35, 169]), (-1,[359, 16]), (-1,[59, 136]), (1,[39, 156])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C55

namespace C56
def rel : Relation := Relation.affine (0,3,1,6)
def clause : Clause := [[(1,[13]), (-1,[16]), (-1,[36]), (-1,[136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C56

namespace C57
def rel : Relation := Relation.affine (2,5,1,6)
def clause : Clause := [[(1,[125]), (-1,[126]), (-1,[256]), (-1,[156])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C57

namespace C58
def rel : Relation := Relation.plucker ⟨5,0,3,7,9⟩
def clause : Clause := [[(1,[35, 579]), (-1,[57, 359]), (-1,[59, 357])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C58

namespace C59
def rel : Relation := Relation.six 3 7 2 5 1 9
def clause : Clause := [[(-1,[125, 379]), (-1,[159, 237]), (-1,[129, 357]), (1,[259, 137])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C59

namespace C60
def rel : Relation := Relation.six 1 6 0 3 5 8
def clause : Clause := [[(1,[35, 168]), (-1,[358, 16]), (-1,[58, 136]), (-1,[38, 156])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C60

namespace C61
def rel : Relation := Relation.affine (0,3,5,7)
def clause : Clause := [[(1,[35]), (-1,[57]), (-1,[37]), (-1,[357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C61

namespace C62
def rel : Relation := Relation.plucker ⟨4,0,2,1,7⟩
def clause : Clause := [[(1,[24, 147]), (-1,[14, 247]), (-1,[47, 124])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C62

namespace C63
def rel : Relation := Relation.six 3 6 2 5 1 9
def clause : Clause := [[(1,[125, 369]), (-1,[159, 236]), (-1,[129, 356]), (-1,[259, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C63

namespace C64
def rel : Relation := Relation.fan (0,3,9) 6
def clause : Clause := [[(1,[39]), (-1,[36]), (-1,[369]), (-1,[69])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C64

namespace C65
def rel : Relation := Relation.plucker ⟨3,0,7,8,9⟩
def clause : Clause := [[(1,[37, 389]), (-1,[38, 379]), (-1,[39, 378])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C65

namespace C66
def rel : Relation := Relation.plucker ⟨5,0,3,7,8⟩
def clause : Clause := [[(1,[35, 578]), (-1,[57, 358]), (-1,[58, 357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C66

namespace C67
def rel : Relation := Relation.fan (0,1,7) 6
def clause : Clause := [[(1,[17]), (-1,[16]), (-1,[167]), (-1,[67])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C67

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause, C63.clause, C64.clause, C65.clause, C66.clause, C67.clause]
theorem clauses_hold (p : MixedPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel true (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel true (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel false (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel true (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel true (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel true (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel false (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel false (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel true (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel true (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel true (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel false (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel false (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel false (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel true (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel true (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel false (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel false (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel true (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel false (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel true (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel true (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel false (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel false (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel false (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel false (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel false (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel true (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel true (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel true (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel true (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel true (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel true (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel true (by decide) (by decide +kernel)),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel true (by decide) (by decide +kernel)),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel false (by decide) (by decide +kernel)),
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel false (by decide) (by decide +kernel)),
    (by rw [← C37.index_eq]; exact equation_clause hs C37.rel false (by decide) (by decide +kernel)),
    ear_support_clause hs 2 4 5 9 1 true (66/125) (38/125) (38/125) (20164/15625) (by decide +kernel) (by norm_num)
      (square_floor hs (2,4,5) true (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (2,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (4,5,9) true (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (5,9,1) true (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (5,9,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]))) (by decide +kernel),
    signed_clause hs C39.terms (by
      have hS := p.triangle_spread (i := 5) (j := 0) (k := 2) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 5) (b := 0) (c := 3) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 5) (b := 0) (c := 3) (x := 7) hs (by decide +kernel)) (Or.inl ⟨Bracket.read_sound (b := (6,7,5)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,0)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,3)) (sg := false) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 0)|+|sarea (W 6) (W 7) (W 3)| ≤ sarea (W 5) (W 0) (W 3) at hS
      have hb : sarea (W 6) (W 7) (W 0) < 0 := Bracket.read_sound (b := (6,7,0)) (sg := false) hs (by decide +kernel)
      have hc : sarea (W 6) (W 7) (W 3) < 0 := Bracket.read_sound (b := (6,7,3)) (sg := false) hs (by decide +kernel)
      rw [abs_of_neg hb,abs_of_neg hc] at hS
      norm_num [C39.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 0) (W 6) (W 7),sarea_cycle (W 3) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    signed_clause hs C40.terms (by
      have hS := p.triangle_spread (i := 1) (j := 4) (k := 7) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 2) (b := 4) (c := 1) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 2) (b := 4) (c := 1) (x := 7) hs (by decide +kernel)) (Or.inr ⟨Bracket.read_sound (b := (6,7,2)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,4)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,1)) (sg := true) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 4)|+|sarea (W 6) (W 7) (W 1)| ≤ sarea (W 2) (W 4) (W 1) at hS
      have hb : 0 < sarea (W 6) (W 7) (W 4) := Bracket.read_sound (b := (6,7,4)) (sg := true) hs (by decide +kernel)
      have hc : 0 < sarea (W 6) (W 7) (W 1) := Bracket.read_sound (b := (6,7,1)) (sg := true) hs (by decide +kernel)
      rw [abs_of_pos hb,abs_of_pos hc] at hS
      norm_num [C40.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 4) (W 6) (W 7),sarea_cycle (W 1) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    (by rw [← C41.index_eq]; exact equation_clause hs C41.rel true (by decide) (by decide +kernel)),
    (by rw [← C42.index_eq]; exact equation_clause hs C42.rel true (by decide) (by decide +kernel)),
    (by rw [← C43.index_eq]; exact equation_clause hs C43.rel true (by decide) (by decide +kernel)),
    (by rw [← C44.index_eq]; exact equation_clause hs C44.rel false (by decide) (by decide +kernel)),
    (by rw [← C45.index_eq]; exact equation_clause hs C45.rel true (by decide) (by decide +kernel)),
    (by rw [← C46.index_eq]; exact equation_clause hs C46.rel false (by decide) (by decide +kernel)),
    (by rw [← C47.index_eq]; exact equation_clause hs C47.rel true (by decide) (by decide +kernel)),
    (by rw [← C48.index_eq]; exact equation_clause hs C48.rel true (by decide) (by decide +kernel)),
    (by rw [← C49.index_eq]; exact equation_clause hs C49.rel true (by decide) (by decide +kernel)),
    (by rw [← C50.index_eq]; exact equation_clause hs C50.rel true (by decide) (by decide +kernel)),
    (by rw [← C51.index_eq]; exact equation_clause hs C51.rel false (by decide) (by decide +kernel)),
    (by rw [← C52.index_eq]; exact equation_clause hs C52.rel true (by decide) (by decide +kernel)),
    (by rw [← C53.index_eq]; exact equation_clause hs C53.rel true (by decide) (by decide +kernel)),
    (by rw [← C54.index_eq]; exact equation_clause hs C54.rel true (by decide) (by decide +kernel)),
    (by rw [← C55.index_eq]; exact equation_clause hs C55.rel false (by decide) (by decide +kernel)),
    (by rw [← C56.index_eq]; exact equation_clause hs C56.rel true (by decide) (by decide +kernel)),
    (by rw [← C57.index_eq]; exact equation_clause hs C57.rel true (by decide) (by decide +kernel)),
    (by rw [← C58.index_eq]; exact equation_clause hs C58.rel false (by decide) (by decide +kernel)),
    (by rw [← C59.index_eq]; exact equation_clause hs C59.rel false (by decide) (by decide +kernel)),
    (by rw [← C60.index_eq]; exact equation_clause hs C60.rel true (by decide) (by decide +kernel)),
    (by rw [← C61.index_eq]; exact equation_clause hs C61.rel true (by decide) (by decide +kernel)),
    (by rw [← C62.index_eq]; exact equation_clause hs C62.rel true (by decide) (by decide +kernel)),
    (by rw [← C63.index_eq]; exact equation_clause hs C63.rel false (by decide) (by decide +kernel)),
    (by rw [← C64.index_eq]; exact equation_clause hs C64.rel true (by decide) (by decide +kernel)),
    (by rw [← C65.index_eq]; exact equation_clause hs C65.rel false (by decide) (by decide +kernel)),
    (by rw [← C66.index_eq]; exact equation_clause hs C66.rel true (by decide) (by decide +kernel)),
    (by rw [← C67.index_eq]; exact equation_clause hs C67.rel false (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [21, 77, 71], ⟨356, false, (138099/200000)⟩⟩, ⟨.polynomial 1, [22, 71, 41], ⟨37, false, (100899/200000)⟩⟩, ⟨.polynomial 2, [17, 73, 65], ⟨568, false, (138099/200000)⟩⟩, ⟨.polynomial 3, [12, 56, 52], ⟨147, false, (100899/200000)⟩⟩, ⟨.polynomial 4, [84, 75, 83, 79, 22], ⟨36, true, (131667/1000000)⟩⟩, ⟨.polynomial 5, [84, 70, 83, 73, 24], ⟨15, true, (107811/1000000)⟩⟩, ⟨.polynomial 6, [81, 75, 79, 77, 24], ⟨68, true, (131143/1000000)⟩⟩, ⟨.polynomial 7, [66, 59, 64, 62, 13], ⟨234, true, (108087/1000000)⟩⟩]
def state0 : List Endpoint := [⟨234, true, (108087/1000000)⟩, ⟨68, true, (131143/1000000)⟩, ⟨15, true, (107811/1000000)⟩, ⟨36, true, (131667/1000000)⟩, ⟨147, false, (100899/200000)⟩, ⟨568, false, (138099/200000)⟩, ⟨37, false, (100899/200000)⟩, ⟨356, false, (138099/200000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [94, 47, 87, 65, 20], ⟨38, true, (243/2500)⟩⟩, ⟨.polynomial 9, [68, 51, 66, 53, 22], ⟨138, true, (100951/1000000)⟩⟩, ⟨.polynomial 10, [89, 38, 4, 48, 11], ⟨59, true, (53977/500000)⟩⟩, ⟨.polynomial 11, [66, 48, 61, 55, 22], ⟨146, true, (159429/1000000)⟩⟩, ⟨.polynomial 12, [71, 40, 60, 53, 19], ⟨139, true, (44459/250000)⟩⟩, ⟨.polynomial 13, [68, 41, 61, 47, 20], ⟨149, true, (118969/1000000)⟩⟩, ⟨.polynomial 14, [88, 63, 80, 67, 10], ⟨27, true, (102863/1000000)⟩⟩, ⟨.polynomial 15, [85, 50, 76, 55, 13], ⟨579, true, (102863/1000000)⟩⟩]
def state1 : List Endpoint := [⟨579, true, (102863/1000000)⟩, ⟨27, true, (102863/1000000)⟩, ⟨149, true, (118969/1000000)⟩, ⟨139, true, (44459/250000)⟩, ⟨146, true, (159429/1000000)⟩, ⟨59, true, (53977/500000)⟩, ⟨138, true, (100951/1000000)⟩, ⟨38, true, (243/2500)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 16, [7, 49, 85, 58, 32], ⟨358, true, (97719/1000000)⟩⟩, ⟨.polynomial 17, [76, 92, 54, 102, 67, 97, 34], ⟨236, true, (6491/62500)⟩⟩, ⟨.polynomial 18, [55, 87, 54, 12, 8, 89, 39], ⟨168, true, (95787/1000000)⟩⟩, ⟨.polynomial 19, [46, 11, 54, 74, 6, 72, 27], ⟨137, true, (51987/500000)⟩⟩, ⟨.polynomial 20, [99, 66, 58, 102, 9, 2, 39], ⟨256, true, (7573/62500)⟩⟩, ⟨.polynomial 21, [95, 59, 82, 66, 93, 61, 42], ⟨479, true, (98519/1000000)⟩⟩, ⟨.polynomial 22, [86, 5, 48, 101, 15, 62, 21], ⟨78, true, (15537/125000)⟩⟩, ⟨.polynomial 23, [99, 60, 94, 67, 98, 64, 43], ⟨456, true, (40647/250000)⟩⟩]
def state2 : List Endpoint := [⟨456, true, (40647/250000)⟩, ⟨78, true, (15537/125000)⟩, ⟨479, true, (98519/1000000)⟩, ⟨256, true, (7573/62500)⟩, ⟨137, true, (51987/500000)⟩, ⟨168, true, (95787/1000000)⟩, ⟨236, true, (6491/62500)⟩, ⟨358, true, (97719/1000000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 24, [95, 4, 88, 65, 94, 61, 44], ⟨567, true, (57801/500000)⟩⟩, ⟨.polynomial 25, [80, 60, 11, 83, 73, 68, 33], ⟨137, true, (57931/500000)⟩⟩, ⟨.polynomial 26, [105, 52, 66, 19, 96, 62, 23], ⟨37, true, (18589/125000)⟩⟩, ⟨.polynomial 27, [113, 11, 87, 88, 111, 62, 48], ⟨279, true, (64663/500000)⟩⟩, ⟨.polynomial 28, [110, 99, 7], ⟨25, true, (9599/31250)⟩⟩, ⟨.polynomial 29, [2, 103, 72], ⟨34, true, (41839/125000)⟩⟩, ⟨.polynomial 30, [105, 101, 6], ⟨45, true, (87147/250000)⟩⟩, ⟨.polynomial 31, [106, 98, 19], ⟨14, true, (345429/1000000)⟩⟩]
def state3 : List Endpoint := [⟨14, true, (345429/1000000)⟩, ⟨45, true, (87147/250000)⟩, ⟨34, true, (41839/125000)⟩, ⟨25, true, (9599/31250)⟩, ⟨279, true, (64663/500000)⟩, ⟨37, true, (18589/125000)⟩, ⟨137, true, (57931/500000)⟩, ⟨567, true, (57801/500000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.polynomial 32, [106, 9, 61], ⟨48, true, (38787/125000)⟩⟩, ⟨.polynomial 33, [104, 97, 8], ⟨57, true, (150801/500000)⟩⟩, ⟨.polynomial 34, [16, 84, 71], ⟨123, true, (4529/15625)⟩⟩, ⟨.polynomial 35, [88, 7, 13], ⟨249, true, (64169/200000)⟩⟩, ⟨.polynomial 36, [79, 71, 14], ⟨349, true, (284519/1000000)⟩⟩, ⟨.polynomial 37, [77, 72, 21], ⟨359, true, (288863/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 7, 4,1, false⟩, [63, 91, 112, 23, 6, 93], ⟨147, true, (2189/15625)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 2,4, true⟩, [63, 18, 110, 121, 64, 49], ⟨246, false, (597/1000)⟩⟩]
def state4 : List Endpoint := [⟨246, false, (597/1000)⟩, ⟨147, true, (2189/15625)⟩, ⟨359, true, (288863/1000000)⟩, ⟨349, true, (284519/1000000)⟩, ⟨249, true, (64169/200000)⟩, ⟨123, true, (4529/15625)⟩, ⟨57, true, (150801/500000)⟩, ⟨48, true, (38787/125000)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def kept5 : List Endpoint := [⟨246, false, (597/1000)⟩, ⟨147, true, (2189/15625)⟩, ⟨359, true, (288863/1000000)⟩, ⟨349, true, (284519/1000000)⟩, ⟨249, true, (64169/200000)⟩, ⟨123, true, (4529/15625)⟩, ⟨57, true, (150801/500000)⟩, ⟨48, true, (38787/125000)⟩, ⟨45, true, (87147/250000)⟩, ⟨34, true, (41839/125000)⟩, ⟨25, true, (9599/31250)⟩, ⟨37, true, (18589/125000)⟩, ⟨137, true, (57931/500000)⟩, ⟨479, true, (98519/1000000)⟩, ⟨256, true, (7573/62500)⟩, ⟨168, true, (95787/1000000)⟩, ⟨358, true, (97719/1000000)⟩, ⟨579, true, (102863/1000000)⟩, ⟨149, true, (118969/1000000)⟩, ⟨139, true, (44459/250000)⟩, ⟨146, true, (159429/1000000)⟩, ⟨59, true, (53977/500000)⟩, ⟨138, true, (100951/1000000)⟩, ⟨38, true, (243/2500)⟩, ⟨36, true, (131667/1000000)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨349, false, (52059629949/63001000000)⟩, ⟨134, false, (220/251)⟩, ⟨345, false, (141208199/251000000)⟩, ⟨129, false, (142668919/251000000)⟩, ⟨125, false, (52426270669/63001000000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨48, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (2908323117/3465055000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (26266112273/31500500000)⟩, ⟨29, false, (3015767497713/5500000000000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨678, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (279/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (109791801/251000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (109791801/251000000)⟩, ⟨345, true, (31/251)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨129, true, (279/1000)⟩, ⟨127, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨246, true, (279/1000)⟩, ⟨124, true, (347/500)⟩, ⟨245, true, (279/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (93/1000)⟩, ⟨235, true, (279/1000)⟩, ⟨79, true, (279/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨29, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked5 : references state4 [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 13, 14, 18, 19, 21, 23, 24, 26, 27, 28, 29, 30, 31, 35, 40, 41, 42, 43, 44, 45, 47, 48, 49, 51, 52, 53, 54, 55, 56, 58, 59, 60, 61, 62, 63, 64, 65, 66, 68, 70, 71, 72, 73, 74, 75, 77, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 93, 94, 95, 96, 97, 98, 100, 101, 102, 104, 105, 107, 109, 111, 114, 115, 119, 121, 122, 123, 126] = some kept5 := by decide +kernel

def steps5 : List Step := [⟨.barycentric ⟨(0,2,5), 6, 1,9, true⟩, [46, 14, 82, 87, 79, 65, 49], ⟨169, true, (118069/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,7, false⟩, [46, 64, 78, 88, 12, 75, 56], ⟨367, true, (102449/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 4,5, false⟩, [47, 65, 79, 89, 10, 74, 54], ⟨456, true, (167897/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 5,7, true⟩, [48, 66, 80, 90, 9, 71, 20], ⟨567, true, (130053/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 5,8, true⟩, [47, 61, 10, 15, 85, 20], ⟨578, true, (107261/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [48, 62, 11, 16, 84, 24, 54], ⟨179, true, (7637/62500)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,9, false⟩, [48, 62, 86, 30, 82, 61, 0], ⟨679, true, (125033/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 0,3, false⟩, [47, 4, 89, 91, 16, 92], ⟨36, true, (34663/250000)⟩⟩]
def state5 : List Endpoint := [⟨36, true, (34663/250000)⟩, ⟨679, true, (125033/1000000)⟩, ⟨179, true, (7637/62500)⟩, ⟨578, true, (107261/1000000)⟩, ⟨567, true, (130053/1000000)⟩, ⟨456, true, (167897/1000000)⟩, ⟨367, true, (102449/1000000)⟩, ⟨169, true, (118069/1000000)⟩] ++ kept5
theorem checked5 : replayWithCorners facts clauses kept5 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.barycentric ⟨(0,4,5), 6, 0,8, false⟩, [48, 5, 90, 92, 15, 89], ⟨68, true, (135361/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 3,4, true⟩, [49, 6, 91, 93, 53, 38], ⟨346, false, (342443/500000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 3,5, true⟩, [50, 7, 92, 94, 53, 72], ⟨356, false, (77947/125000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 5,8, false⟩, [51, 8, 93, 95, 49, 64], ⟨568, false, (627687/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 2,3, false⟩, [49, 27, 3, 92, 101, 17, 85], ⟨236, true, (128387/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,9, false⟩, [47, 69, 80, 0, 17, 16, 31], ⟨469, true, (170743/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [47, 34, 81, 84, 87, 73, 36], ⟨368, true, (9553/100000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,8, false⟩, [48, 16, 81, 84, 88, 74, 37], ⟨378, true, (93843/1000000)⟩⟩]
def state6 : List Endpoint := [⟨378, true, (93843/1000000)⟩, ⟨368, true, (9553/100000)⟩, ⟨469, true, (170743/1000000)⟩, ⟨236, true, (128387/1000000)⟩, ⟨568, false, (627687/1000000)⟩, ⟨356, false, (77947/125000)⟩, ⟨346, false, (342443/500000)⟩, ⟨68, true, (135361/1000000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.barycentric ⟨(2,4,6), 7, 1,9, true⟩, [16, 67, 80, 85, 81, 34, 15], ⟨179, true, (71639/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,9, false⟩, [45, 18, 29, 77, 19, 69, 66], ⟨579, true, (62153/500000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 2,1, true⟩, [45, 31, 73, 78, 23, 89, 83], ⟨127, true, (327/1000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 2,6, true⟩, [46, 32, 74, 79, 6, 89, 82], ⟨267, true, (14769/125000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 1,6, false⟩, [47, 33, 75, 80, 76, 40, 19], ⟨167, true, (103297/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 4,8, true⟩, [10, 17, 19, 78, 80, 74, 71], ⟨478, true, (6037/50000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 0,2, false⟩, [47, 4, 77, 79, 111, 32, 108], ⟨27, true, (142423/1000000)⟩⟩, ⟨.barycentric ⟨(5,6,8), 7, 0,3, false⟩, [11, 71, 18, 19, 108, 15, 46], ⟨37, true, (192707/1000000)⟩⟩]
def state7 : List Endpoint := [⟨37, true, (192707/1000000)⟩, ⟨27, true, (142423/1000000)⟩, ⟨478, true, (6037/50000)⟩, ⟨167, true, (103297/1000000)⟩, ⟨267, true, (14769/125000)⟩, ⟨127, true, (327/1000)⟩, ⟨579, true, (62153/500000)⟩, ⟨179, true, (71639/500000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def kept8 : List Endpoint := [⟨37, true, (192707/1000000)⟩, ⟨27, true, (142423/1000000)⟩, ⟨478, true, (6037/50000)⟩, ⟨167, true, (103297/1000000)⟩, ⟨267, true, (14769/125000)⟩, ⟨127, true, (327/1000)⟩, ⟨579, true, (62153/500000)⟩, ⟨179, true, (71639/500000)⟩, ⟨378, true, (93843/1000000)⟩, ⟨368, true, (9553/100000)⟩, ⟨469, true, (170743/1000000)⟩, ⟨236, true, (128387/1000000)⟩, ⟨568, false, (627687/1000000)⟩, ⟨356, false, (77947/125000)⟩, ⟨346, false, (342443/500000)⟩, ⟨68, true, (135361/1000000)⟩, ⟨36, true, (34663/250000)⟩, ⟨679, true, (125033/1000000)⟩, ⟨578, true, (107261/1000000)⟩, ⟨567, true, (130053/1000000)⟩, ⟨456, true, (167897/1000000)⟩, ⟨367, true, (102449/1000000)⟩, ⟨169, true, (118069/1000000)⟩, ⟨246, false, (597/1000)⟩, ⟨358, true, (97719/1000000)⟩, ⟨59, true, (53977/500000)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨349, false, (52059629949/63001000000)⟩, ⟨134, false, (220/251)⟩, ⟨129, false, (142668919/251000000)⟩, ⟨125, false, (52426270669/63001000000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨48, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (2908323117/3465055000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨29, false, (3015767497713/5500000000000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨678, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (109791801/251000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (109791801/251000000)⟩, ⟨345, true, (31/251)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨235, true, (279/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨29, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked8 : references state7 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 19, 20, 21, 22, 23, 24, 40, 45, 49, 50, 51, 52, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 69, 70, 71, 72, 73, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 91, 92, 93, 95, 97, 99, 101, 102, 103, 104, 105, 106, 107, 108, 110, 111, 112, 113] = some kept8 := by decide +kernel

def steps8 : List Step := [⟨.barycentric ⟨(5,6,8), 7, 0,8, false⟩, [12, 47, 18, 19, 72, 15], ⟨78, true, (31489/250000)⟩⟩, ⟨.barycentric ⟨(5,6,8), 7, 2,3, false⟩, [13, 48, 19, 20, 68, 12, 67], ⟨237, true, (25321/200000)⟩⟩, ⟨.polynomial 38, [67, 32], ⟨249, true, (194163/500000)⟩⟩, ⟨.polynomial 39, [72, 24], ⟨35, true, (702299/1000000)⟩⟩, ⟨.polynomial 40, [53, 7], ⟨124, true, (703147/1000000)⟩⟩, ⟨.polynomial 41, [5, 79, 63], ⟨34, true, (378707/1000000)⟩⟩, ⟨.polynomial 42, [22, 77, 60], ⟨13, true, (81163/250000)⟩⟩, ⟨.polynomial 43, [82, 80, 27], ⟨45, true, (353897/1000000)⟩⟩]
def state8 : List Endpoint := [⟨45, true, (353897/1000000)⟩, ⟨13, true, (81163/250000)⟩, ⟨34, true, (378707/1000000)⟩, ⟨124, true, (703147/1000000)⟩, ⟨35, true, (702299/1000000)⟩, ⟨249, true, (194163/500000)⟩, ⟨237, true, (25321/200000)⟩, ⟨78, true, (31489/250000)⟩] ++ kept8
theorem checked8 : replayWithCorners facts clauses kept8 steps8 = some state8 := by
  decide +kernel

def steps9 : List Step := [⟨.polynomial 44, [82, 7, 10], ⟨48, true, (21231/62500)⟩⟩, ⟨.polynomial 45, [84, 77, 19], ⟨49, true, (356743/1000000)⟩⟩, ⟨.polynomial 46, [83, 79, 29], ⟨57, true, (316053/1000000)⟩⟩, ⟨.polynomial 47, [80, 79, 28], ⟨79, true, (311033/1000000)⟩⟩, ⟨.polynomial 48, [10, 75, 67], ⟨235, true, (62521/200000)⟩⟩, ⟨.polynomial 49, [24, 75, 67], ⟨123, true, (314387/1000000)⟩⟩, ⟨.polynomial 50, [78, 18, 63], ⟨246, true, (38019/125000)⟩⟩, ⟨.polynomial 51, [77, 76, 37], ⟨129, true, (304069/1000000)⟩⟩]
def state9 : List Endpoint := [⟨129, true, (304069/1000000)⟩, ⟨246, true, (38019/125000)⟩, ⟨123, true, (314387/1000000)⟩, ⟨235, true, (62521/200000)⟩, ⟨79, true, (311033/1000000)⟩, ⟨57, true, (316053/1000000)⟩, ⟨49, true, (356743/1000000)⟩, ⟨48, true, (21231/62500)⟩] ++ state8
theorem checked9 : replayWithCorners facts clauses state8 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.polynomial 52, [71, 69, 22], ⟨359, true, (155153/500000)⟩⟩, ⟨.polynomial 53, [66, 19, 64], ⟨468, true, (15337/50000)⟩⟩, ⟨.polynomial 4, [12, 91, 14, 93, 58], ⟨36, true, (1457/10000)⟩⟩, ⟨.polynomial 5, [15, 89, 12, 44, 60], ⟨15, true, (119573/1000000)⟩⟩, ⟨.polynomial 6, [95, 92, 11, 93, 60], ⟨68, true, (34831/250000)⟩⟩, ⟨.polynomial 8, [100, 45, 17, 87, 56], ⟨38, true, (12351/125000)⟩⟩, ⟨.polynomial 9, [8, 79, 88, 81, 58], ⟨138, true, (105937/1000000)⟩⟩, ⟨.polynomial 10, [19, 71, 3, 6, 50], ⟨59, true, (116849/1000000)⟩⟩]
def state10 : List Endpoint := [⟨59, true, (116849/1000000)⟩, ⟨138, true, (105937/1000000)⟩, ⟨38, true, (12351/125000)⟩, ⟨68, true, (34831/250000)⟩, ⟨15, true, (119573/1000000)⟩, ⟨36, true, (1457/10000)⟩, ⟨468, true, (15337/50000)⟩, ⟨359, true, (155153/500000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.polynomial 11, [19, 78, 86, 83, 58], ⟨146, true, (80359/500000)⟩⟩, ⟨.polynomial 13, [20, 73, 9, 77, 56], ⟨149, true, (1933/15625)⟩⟩, ⟨.polynomial 16, [4, 77, 98, 83, 65], ⟨358, true, (48959/500000)⟩⟩, ⟨.polynomial 18, [81, 99, 36, 7, 4, 100, 70], ⟨168, true, (97909/1000000)⟩⟩, ⟨.polynomial 20, [24, 89, 11, 105, 4, 39, 69], ⟨256, true, (130073/1000000)⟩⟩, ⟨.polynomial 21, [103, 12, 17, 89, 19, 84, 72], ⟨479, true, (28651/250000)⟩⟩, ⟨.polynomial 22, [99, 3, 77, 26, 9, 85, 43], ⟨78, true, (70061/500000)⟩⟩, ⟨.polynomial 23, [23, 85, 104, 90, 106, 87, 73], ⟨456, true, (86571/500000)⟩⟩]
def state11 : List Endpoint := [⟨456, true, (86571/500000)⟩, ⟨78, true, (70061/500000)⟩, ⟨479, true, (28651/250000)⟩, ⟨256, true, (130073/1000000)⟩, ⟨168, true, (97909/1000000)⟩, ⟨358, true, (48959/500000)⟩, ⟨149, true, (1933/15625)⟩, ⟨146, true, (80359/500000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.polynomial 54, [24, 40, 83, 32, 23, 87, 70], ⟨347, true, (4719/50000)⟩⟩, ⟨.polynomial 25, [28, 86, 7, 31, 17, 0, 65], ⟨137, true, (62609/500000)⟩⟩, ⟨.polynomial 55, [30, 56, 17, 105, 10, 88, 75], ⟨156, true, (73061/500000)⟩⟩, ⟨.polynomial 28, [112, 108, 6], ⟨25, true, (316073/1000000)⟩⟩, ⟨.polynomial 29, [36, 110, 3], ⟨34, true, (380087/1000000)⟩⟩, ⟨.polynomial 56, [18, 108, 91], ⟨13, true, (3317/10000)⟩⟩, ⟨.polynomial 30, [113, 111, 6], ⟨45, true, (179571/500000)⟩⟩, ⟨.polynomial 31, [114, 110, 14], ⟨14, true, (173359/500000)⟩⟩]
def state12 : List Endpoint := [⟨14, true, (173359/500000)⟩, ⟨45, true, (179571/500000)⟩, ⟨13, true, (3317/10000)⟩, ⟨34, true, (380087/1000000)⟩, ⟨25, true, (316073/1000000)⟩, ⟨156, true, (73061/500000)⟩, ⟨137, true, (62609/500000)⟩, ⟨347, true, (4719/50000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.polynomial 32, [114, 9, 42], ⟨48, true, (176931/500000)⟩⟩, ⟨.polynomial 57, [12, 103, 6], ⟨125, true, (73839/200000)⟩⟩, ⟨.polynomial 36, [9, 95, 12], ⟨349, true, (9437/31250)⟩⟩, ⟨.barycentric ⟨(0,2,4), 7, 4,1, false⟩, [89, 107, 117, 44, 3, 38], ⟨147, true, (141503/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 1,9, true⟩, [89, 15, 117, 121, 114, 28, 92], ⟨169, true, (15181/125000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,7, false⟩, [89, 106, 113, 122, 45, 43, 98], ⟨367, true, (11561/100000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 5,7, true⟩, [90, 107, 114, 123, 35, 109, 52], ⟨567, true, (136141/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 3,1, false⟩, [90, 102, 36, 47, 9, 74], ⟨137, false, (432247/1000000)⟩⟩]
def state13 : List Endpoint := [⟨137, false, (432247/1000000)⟩, ⟨567, true, (136141/1000000)⟩, ⟨367, true, (11561/100000)⟩, ⟨169, true, (15181/125000)⟩, ⟨147, true, (141503/1000000)⟩, ⟨349, true, (9437/31250)⟩, ⟨125, true, (73839/200000)⟩, ⟨48, true, (176931/500000)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def kept14 : List Endpoint := [⟨137, false, (432247/1000000)⟩, ⟨567, true, (136141/1000000)⟩, ⟨367, true, (11561/100000)⟩, ⟨169, true, (15181/125000)⟩, ⟨147, true, (141503/1000000)⟩, ⟨349, true, (9437/31250)⟩, ⟨125, true, (73839/200000)⟩, ⟨48, true, (176931/500000)⟩, ⟨45, true, (179571/500000)⟩, ⟨34, true, (380087/1000000)⟩, ⟨25, true, (316073/1000000)⟩, ⟨156, true, (73061/500000)⟩, ⟨137, true, (62609/500000)⟩, ⟨347, true, (4719/50000)⟩, ⟨456, true, (86571/500000)⟩, ⟨78, true, (70061/500000)⟩, ⟨479, true, (28651/250000)⟩, ⟨168, true, (97909/1000000)⟩, ⟨358, true, (48959/500000)⟩, ⟨149, true, (1933/15625)⟩, ⟨146, true, (80359/500000)⟩, ⟨59, true, (116849/1000000)⟩, ⟨138, true, (105937/1000000)⟩, ⟨38, true, (12351/125000)⟩, ⟨36, true, (1457/10000)⟩, ⟨468, true, (15337/50000)⟩, ⟨359, true, (155153/500000)⟩, ⟨129, true, (304069/1000000)⟩, ⟨246, true, (38019/125000)⟩, ⟨123, true, (314387/1000000)⟩, ⟨235, true, (62521/200000)⟩, ⟨79, true, (311033/1000000)⟩, ⟨57, true, (316053/1000000)⟩, ⟨124, true, (703147/1000000)⟩, ⟨35, true, (702299/1000000)⟩, ⟨249, true, (194163/500000)⟩, ⟨37, true, (192707/1000000)⟩, ⟨267, true, (14769/125000)⟩, ⟨127, true, (327/1000)⟩, ⟨179, true, (71639/500000)⟩, ⟨568, false, (627687/1000000)⟩, ⟨356, false, (77947/125000)⟩, ⟨346, false, (342443/500000)⟩, ⟨246, false, (597/1000)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨349, false, (52059629949/63001000000)⟩, ⟨134, false, (220/251)⟩, ⟨129, false, (142668919/251000000)⟩, ⟨125, false, (52426270669/63001000000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨48, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (2908323117/3465055000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨29, false, (3015767497713/5500000000000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨678, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (109791801/251000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (109791801/251000000)⟩, ⟨345, true, (31/251)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨29, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked14 : references state13 [0, 1, 2, 3, 4, 5, 6, 7, 9, 11, 12, 13, 14, 15, 16, 17, 18, 20, 21, 22, 23, 24, 25, 26, 29, 30, 31, 32, 33, 34, 35, 36, 37, 43, 44, 45, 48, 52, 53, 55, 60, 61, 62, 71, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 107, 108, 109, 110, 111, 112, 114, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127] = some kept14 := by decide +kernel

def steps14 : List Step := [⟨.barycentric ⟨(0,3,5), 7, 5,8, true⟩, [61, 73, 32, 36, 87, 18], ⟨578, true, (6809/62500)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,9, false⟩, [61, 73, 87, 25, 32, 72, 40], ⟨679, true, (67411/500000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 0,3, false⟩, [60, 16, 90, 92, 11, 36], ⟨36, true, (72943/500000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 0,8, false⟩, [61, 17, 91, 93, 10, 90], ⟨68, true, (141233/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 2,3, false⟩, [59, 21, 0, 90, 98, 33, 86], ⟨236, true, (33631/250000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,9, false⟩, [57, 77, 84, 0, 40, 10, 24], ⟨469, true, (186119/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,8, false⟩, [57, 10, 44, 87, 88, 81, 28], ⟨378, true, (23593/250000)⟩⟩, ⟨.barycentric ⟨(2,4,6), 7, 1,9, true⟩, [50, 74, 44, 88, 34, 26, 10], ⟨179, true, (18793/125000)⟩⟩]
def state14 : List Endpoint := [⟨179, true, (18793/125000)⟩, ⟨378, true, (23593/250000)⟩, ⟨469, true, (186119/1000000)⟩, ⟨236, true, (33631/250000)⟩, ⟨68, true, (141233/1000000)⟩, ⟨36, true, (72943/500000)⟩, ⟨679, true, (67411/500000)⟩, ⟨578, true, (6809/62500)⟩] ++ kept14
theorem checked14 : replayWithCorners facts clauses kept14 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.barycentric ⟨(3,4,1), 7, 5,9, false⟩, [55, 12, 20, 21, 34, 76, 74], ⟨579, true, (64041/500000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 2,1, true⟩, [55, 25, 80, 22, 38, 42, 36], ⟨127, true, (175207/500000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 2,6, true⟩, [56, 26, 81, 23, 5, 38, 88], ⟨267, true, (122523/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 1,6, false⟩, [57, 27, 82, 24, 83, 31, 14], ⟨167, true, (10387/100000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 4,8, true⟩, [53, 13, 14, 85, 87, 81, 37], ⟨478, true, (124877/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 0,2, false⟩, [57, 4, 84, 86, 107, 23, 104], ⟨27, true, (143523/1000000)⟩⟩, ⟨.barycentric ⟨(5,6,8), 7, 0,3, false⟩, [54, 79, 13, 15, 48, 11, 37], ⟨37, true, (98197/500000)⟩⟩, ⟨.barycentric ⟨(5,6,8), 7, 2,3, false⟩, [55, 80, 14, 16, 45, 10, 97], ⟨237, true, (16593/125000)⟩⟩]
def state15 : List Endpoint := [⟨237, true, (16593/125000)⟩, ⟨37, true, (98197/500000)⟩, ⟨27, true, (143523/1000000)⟩, ⟨478, true, (124877/1000000)⟩, ⟨167, true, (10387/100000)⟩, ⟨267, true, (122523/1000000)⟩, ⟨127, true, (175207/500000)⟩, ⟨579, true, (64041/500000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.polynomial 38, [49, 64], ⟨249, true, (98361/250000)⟩⟩, ⟨.polynomial 39, [101, 19], ⟨35, true, (35773/50000)⟩⟩, ⟨.polynomial 40, [85, 6], ⟨124, true, (17593/25000)⟩⟩, ⟨.polynomial 41, [4, 108, 32], ⟨34, true, (191887/500000)⟩⟩, ⟨.polynomial 42, [17, 106, 92], ⟨13, true, (165943/500000)⟩⟩, ⟨.polynomial 44, [110, 36, 8], ⟨48, true, (357999/1000000)⟩⟩, ⟨.polynomial 45, [112, 105, 16], ⟨49, true, (372119/1000000)⟩⟩, ⟨.polynomial 46, [111, 107, 24], ⟨57, true, (322141/1000000)⟩⟩]
def state16 : List Endpoint := [⟨57, true, (322141/1000000)⟩, ⟨49, true, (372119/1000000)⟩, ⟨48, true, (357999/1000000)⟩, ⟨13, true, (165943/500000)⟩, ⟨34, true, (191887/500000)⟩, ⟨124, true, (17593/25000)⟩, ⟨35, true, (35773/50000)⟩, ⟨249, true, (98361/250000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def kept17 : List Endpoint := [⟨57, true, (322141/1000000)⟩, ⟨49, true, (372119/1000000)⟩, ⟨48, true, (357999/1000000)⟩, ⟨13, true, (165943/500000)⟩, ⟨34, true, (191887/500000)⟩, ⟨124, true, (17593/25000)⟩, ⟨35, true, (35773/50000)⟩, ⟨249, true, (98361/250000)⟩, ⟨237, true, (16593/125000)⟩, ⟨37, true, (98197/500000)⟩, ⟨27, true, (143523/1000000)⟩, ⟨478, true, (124877/1000000)⟩, ⟨267, true, (122523/1000000)⟩, ⟨127, true, (175207/500000)⟩, ⟨579, true, (64041/500000)⟩, ⟨179, true, (18793/125000)⟩, ⟨378, true, (23593/250000)⟩, ⟨236, true, (33631/250000)⟩, ⟨679, true, (67411/500000)⟩, ⟨137, false, (432247/1000000)⟩, ⟨169, true, (15181/125000)⟩, ⟨125, true, (73839/200000)⟩, ⟨45, true, (179571/500000)⟩, ⟨156, true, (73061/500000)⟩, ⟨358, true, (48959/500000)⟩, ⟨59, true, (116849/1000000)⟩, ⟨568, false, (627687/1000000)⟩, ⟨356, false, (77947/125000)⟩, ⟨346, false, (342443/500000)⟩, ⟨246, false, (597/1000)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨349, false, (52059629949/63001000000)⟩, ⟨129, false, (142668919/251000000)⟩, ⟨125, false, (52426270669/63001000000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨48, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (2908323117/3465055000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨29, false, (3015767497713/5500000000000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨678, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (109791801/251000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (109791801/251000000)⟩, ⟨345, true, (31/251)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨29, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked17 : references state16 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 14, 15, 16, 17, 19, 22, 24, 27, 30, 32, 35, 42, 45, 64, 65, 66, 67, 68, 69, 70, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118] = some kept17 := by decide +kernel

def steps17 : List Step := [⟨.polynomial 47, [69, 68, 18], ⟨79, true, (160411/500000)⟩⟩, ⟨.polynomial 48, [9, 66, 59], ⟨235, true, (39843/125000)⟩⟩, ⟨.polynomial 49, [19, 66, 59], ⟨123, true, (80131/250000)⟩⟩, ⟨.polynomial 50, [69, 15, 55], ⟨246, true, (308523/1000000)⟩⟩, ⟨.polynomial 51, [68, 67, 24], ⟨129, true, (38431/125000)⟩⟩, ⟨.polynomial 52, [63, 61, 19], ⟨359, true, (157041/500000)⟩⟩, ⟨.polynomial 53, [58, 17, 56], ⟨468, true, (310877/1000000)⟩⟩, ⟨.polynomial 4, [11, 80, 13, 82, 50], ⟨36, true, (148157/1000000)⟩⟩]
def state17 : List Endpoint := [⟨36, true, (148157/1000000)⟩, ⟨468, true, (310877/1000000)⟩, ⟨359, true, (157041/500000)⟩, ⟨129, true, (38431/125000)⟩, ⟨246, true, (308523/1000000)⟩, ⟨123, true, (80131/250000)⟩, ⟨235, true, (39843/125000)⟩, ⟨79, true, (160411/500000)⟩] ++ kept17
theorem checked17 : replayWithCorners facts clauses kept17 steps17 = some state17 := by
  decide +kernel

def steps18 : List Step := [⟨.polynomial 5, [14, 78, 11, 33, 52], ⟨15, true, (125479/1000000)⟩⟩, ⟨.polynomial 6, [84, 81, 11, 82, 52], ⟨68, true, (141791/1000000)⟩⟩, ⟨.polynomial 8, [89, 34, 16, 77, 48], ⟨38, true, (50229/500000)⟩⟩, ⟨.polynomial 9, [8, 71, 78, 72, 50], ⟨138, true, (53401/500000)⟩⟩, ⟨.polynomial 10, [18, 63, 3, 6, 43], ⟨59, true, (120877/1000000)⟩⟩, ⟨.polynomial 58, [13, 7, 0, 71, 59], ⟨579, true, (128261/1000000)⟩⟩, ⟨.polynomial 11, [19, 71, 78, 75, 51], ⟨146, true, (160799/1000000)⟩⟩, ⟨.polynomial 13, [20, 66, 10, 70, 49], ⟨149, true, (124277/1000000)⟩⟩]
def state18 : List Endpoint := [⟨149, true, (124277/1000000)⟩, ⟨146, true, (160799/1000000)⟩, ⟨579, true, (128261/1000000)⟩, ⟨59, true, (120877/1000000)⟩, ⟨138, true, (53401/500000)⟩, ⟨38, true, (50229/500000)⟩, ⟨68, true, (141791/1000000)⟩, ⟨15, true, (125479/1000000)⟩] ++ state17
theorem checked18 : replayWithCorners facts clauses state17 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.polynomial 16, [5, 70, 88, 76, 58], ⟨358, true, (98121/1000000)⟩⟩, ⟨.polynomial 20, [23, 80, 11, 94, 4, 34, 61], ⟨256, true, (133449/1000000)⟩⟩, ⟨.polynomial 21, [92, 12, 17, 80, 19, 76, 64], ⟨479, true, (23603/200000)⟩⟩, ⟨.polynomial 22, [88, 2, 69, 25, 9, 77, 46], ⟨78, true, (142483/1000000)⟩⟩, ⟨.polynomial 23, [42, 77, 93, 81, 95, 79, 65], ⟨456, true, (173881/1000000)⟩⟩, ⟨.polynomial 54, [43, 37, 75, 30, 23, 79, 62], ⟨347, true, (24373/250000)⟩⟩, ⟨.polynomial 59, [43, 78, 73, 30, 17, 80, 41], ⟨259, true, (174143/1000000)⟩⟩, ⟨.polynomial 60, [6, 94, 95, 80, 12, 46, 69], ⟨168, true, (20159/200000)⟩⟩]
def state19 : List Endpoint := [⟨168, true, (20159/200000)⟩, ⟨259, true, (174143/1000000)⟩, ⟨347, true, (24373/250000)⟩, ⟨456, true, (173881/1000000)⟩, ⟨78, true, (142483/1000000)⟩, ⟨479, true, (23603/200000)⟩, ⟨256, true, (133449/1000000)⟩, ⟨358, true, (98121/1000000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.polynomial 55, [30, 44, 18, 95, 11, 81, 68], ⟨156, true, (151719/1000000)⟩⟩, ⟨.polynomial 28, [102, 98, 7], ⟨25, true, (319449/1000000)⟩⟩, ⟨.polynomial 29, [35, 100, 4], ⟨34, true, (193443/500000)⟩⟩, ⟨.polynomial 61, [73, 27, 85], ⟨37, false, (230677/500000)⟩⟩, ⟨.polynomial 30, [103, 101, 7], ⟨45, true, (359881/1000000)⟩⟩, ⟨.polynomial 31, [104, 100, 14], ⟨14, true, (346799/1000000)⟩⟩, ⟨.polynomial 32, [104, 10, 41], ⟨48, true, (9009/25000)⟩⟩, ⟨.polynomial 36, [9, 87, 12], ⟨349, true, (308507/1000000)⟩⟩]
def state20 : List Endpoint := [⟨349, true, (308507/1000000)⟩, ⟨48, true, (9009/25000)⟩, ⟨14, true, (346799/1000000)⟩, ⟨45, true, (359881/1000000)⟩, ⟨37, false, (230677/500000)⟩, ⟨34, true, (193443/500000)⟩, ⟨25, true, (319449/1000000)⟩, ⟨156, true, (151719/1000000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.polynomial 37, [90, 88, 18], ⟨359, true, (314261/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 7, 4,1, false⟩, [82, 99, 107, 43, 3, 38], ⟨147, true, (141591/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 1,9, true⟩, [82, 16, 107, 111, 104, 29, 85], ⟨169, true, (121903/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,7, false⟩, [82, 98, 103, 112, 44, 43, 91], ⟨367, true, (117277/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 5,7, true⟩, [83, 99, 104, 113, 36, 101, 22], ⟨567, true, (34461/250000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 5,8, true⟩, [83, 95, 37, 46, 109, 20], ⟨578, true, (109699/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,9, false⟩, [83, 95, 109, 30, 37, 94, 53], ⟨679, true, (5519/40000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 0,3, false⟩, [82, 18, 112, 114, 12, 45], ⟨36, true, (148577/1000000)⟩⟩]
def state21 : List Endpoint := [⟨36, true, (148577/1000000)⟩, ⟨679, true, (5519/40000)⟩, ⟨578, true, (109699/1000000)⟩, ⟨567, true, (34461/250000)⟩, ⟨367, true, (117277/1000000)⟩, ⟨169, true, (121903/1000000)⟩, ⟨147, true, (141591/1000000)⟩, ⟨359, true, (314261/1000000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def steps22 : List Step := [⟨.barycentric ⟨(0,4,5), 6, 0,8, false⟩, [83, 19, 113, 115, 9, 112], ⟨68, true, (142109/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 2,3, false⟩, [81, 17, 0, 112, 120, 38, 108], ⟨236, true, (135939/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,9, false⟩, [79, 99, 106, 0, 49, 10, 26], ⟨469, true, (37633/200000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 5,9, false⟩, [80, 100, 107, 1, 20, 10, 94], ⟨569, true, (33903/250000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,8, false⟩, [80, 10, 57, 110, 111, 104, 32], ⟨378, true, (1476/15625)⟩⟩, ⟨.barycentric ⟨(2,4,6), 7, 1,9, true⟩, [74, 97, 57, 111, 40, 29, 10], ⟨179, true, (75647/500000)⟩⟩, ⟨.barycentric ⟨(3,4,6), 7, 5,9, false⟩, [74, 98, 10, 24, 13, 99, 2], ⟨579, true, (12911/100000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 2,1, true⟩, [79, 28, 103, 25, 44, 52, 42], ⟨127, true, (176957/500000)⟩⟩]
def state22 : List Endpoint := [⟨127, true, (176957/500000)⟩, ⟨579, true, (12911/100000)⟩, ⟨179, true, (75647/500000)⟩, ⟨378, true, (1476/15625)⟩, ⟨569, true, (33903/250000)⟩, ⟨469, true, (37633/200000)⟩, ⟨236, true, (135939/1000000)⟩, ⟨68, true, (142109/1000000)⟩] ++ state21
theorem checked22 : replayWithCorners facts clauses state21 steps22 = some state22 := by
  decide +kernel

def kept23 : List Endpoint := [⟨127, true, (176957/500000)⟩, ⟨579, true, (12911/100000)⟩, ⟨179, true, (75647/500000)⟩, ⟨378, true, (1476/15625)⟩, ⟨469, true, (37633/200000)⟩, ⟨236, true, (135939/1000000)⟩, ⟨36, true, (148577/1000000)⟩, ⟨679, true, (5519/40000)⟩, ⟨578, true, (109699/1000000)⟩, ⟨567, true, (34461/250000)⟩, ⟨367, true, (117277/1000000)⟩, ⟨169, true, (121903/1000000)⟩, ⟨45, true, (359881/1000000)⟩, ⟨37, false, (230677/500000)⟩, ⟨25, true, (319449/1000000)⟩, ⟨156, true, (151719/1000000)⟩, ⟨347, true, (24373/250000)⟩, ⟨78, true, (142483/1000000)⟩, ⟨479, true, (23603/200000)⟩, ⟨358, true, (98121/1000000)⟩, ⟨146, true, (160799/1000000)⟩, ⟨59, true, (120877/1000000)⟩, ⟨38, true, (50229/500000)⟩, ⟨468, true, (310877/1000000)⟩, ⟨246, true, (308523/1000000)⟩, ⟨235, true, (39843/125000)⟩, ⟨124, true, (17593/25000)⟩, ⟨35, true, (35773/50000)⟩, ⟨568, false, (627687/1000000)⟩, ⟨356, false, (77947/125000)⟩, ⟨246, false, (597/1000)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨349, false, (52059629949/63001000000)⟩, ⟨129, false, (142668919/251000000)⟩, ⟨125, false, (52426270669/63001000000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨48, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (2908323117/3465055000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨29, false, (3015767497713/5500000000000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨678, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (109791801/251000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (109791801/251000000)⟩, ⟨345, true, (31/251)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨29, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked23 : references state22 [0, 1, 2, 3, 5, 6, 8, 9, 10, 11, 12, 13, 19, 20, 22, 23, 26, 28, 29, 31, 33, 35, 37, 41, 44, 46, 53, 54, 74, 75, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127] = some kept23 := by decide +kernel

def steps23 : List Step := [⟨.barycentric ⟨(3,4,9), 7, 2,6, true⟩, [33, 18, 56, 16, 5, 24, 63], ⟨267, true, (30847/250000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 1,6, false⟩, [34, 19, 57, 17, 58, 21, 12], ⟨167, true, (2601/25000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 4,8, true⟩, [31, 11, 12, 60, 62, 56, 25], ⟨478, true, (62747/500000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 0,2, false⟩, [34, 4, 59, 61, 82, 17, 79], ⟨27, true, (7197/50000)⟩⟩, ⟨.barycentric ⟨(5,6,8), 7, 0,3, false⟩, [32, 55, 12, 13, 31, 10, 26], ⟨37, true, (49997/250000)⟩⟩, ⟨.barycentric ⟨(5,6,8), 7, 2,3, false⟩, [33, 56, 13, 14, 30, 10, 72], ⟨237, true, (133951/1000000)⟩⟩, ⟨.polynomial 38, [32, 40], ⟨249, true, (98441/250000)⟩⟩, ⟨.polynomial 39, [76, 17], ⟨35, true, (717127/1000000)⟩⟩]
def state23 : List Endpoint := [⟨35, true, (717127/1000000)⟩, ⟨249, true, (98441/250000)⟩, ⟨237, true, (133951/1000000)⟩, ⟨37, true, (49997/250000)⟩, ⟨27, true, (7197/50000)⟩, ⟨478, true, (62747/500000)⟩, ⟨167, true, (2601/25000)⟩, ⟨267, true, (30847/250000)⟩] ++ kept23
theorem checked23 : replayWithCorners facts clauses kept23 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.polynomial 40, [61, 6], ⟨124, true, (70389/100000)⟩⟩, ⟨.polynomial 41, [4, 83, 25], ⟨34, true, (4881/12500)⟩⟩, ⟨.polynomial 42, [16, 81, 67], ⟨13, true, (334577/1000000)⟩⟩, ⟨.polynomial 44, [85, 28, 8], ⟨48, true, (360977/1000000)⟩⟩, ⟨.polynomial 45, [87, 80, 16], ⟨49, true, (74833/200000)⟩⟩, ⟨.polynomial 46, [86, 82, 22], ⟨57, true, (80961/250000)⟩⟩, ⟨.polynomial 47, [83, 82, 21], ⟨79, true, (12959/40000)⟩⟩, ⟨.polynomial 48, [9, 80, 73], ⟨235, true, (319951/1000000)⟩⟩]
def state24 : List Endpoint := [⟨235, true, (319951/1000000)⟩, ⟨79, true, (12959/40000)⟩, ⟨57, true, (80961/250000)⟩, ⟨49, true, (74833/200000)⟩, ⟨48, true, (360977/1000000)⟩, ⟨13, true, (334577/1000000)⟩, ⟨34, true, (4881/12500)⟩, ⟨124, true, (70389/100000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.polynomial 49, [21, 80, 73], ⟨123, true, (321939/1000000)⟩⟩, ⟨.polynomial 50, [83, 16, 70], ⟨246, true, (77347/250000)⟩⟩, ⟨.polynomial 51, [82, 81, 29], ⟨129, true, (307903/1000000)⟩⟩, ⟨.polynomial 52, [77, 75, 20], ⟨359, true, (31511/100000)⟩⟩, ⟨.polynomial 53, [73, 17, 71], ⟨468, true, (155747/500000)⟩⟩, ⟨.polynomial 4, [11, 94, 13, 96, 65], ⟨36, true, (74643/500000)⟩⟩, ⟨.polynomial 5, [14, 92, 11, 43, 67], ⟨15, true, (31911/250000)⟩⟩, ⟨.polynomial 6, [98, 95, 11, 96, 67], ⟨68, true, (8887/62500)⟩⟩]
def state25 : List Endpoint := [⟨68, true, (8887/62500)⟩, ⟨15, true, (31911/250000)⟩, ⟨36, true, (74643/500000)⟩, ⟨468, true, (155747/500000)⟩, ⟨359, true, (31511/100000)⟩, ⟨129, true, (307903/1000000)⟩, ⟨246, true, (77347/250000)⟩, ⟨123, true, (321939/1000000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def steps26 : List Step := [⟨.polynomial 8, [103, 43, 16, 91, 63], ⟨38, true, (100689/1000000)⟩⟩, ⟨.polynomial 9, [8, 85, 92, 86, 65], ⟨138, true, (107001/1000000)⟩⟩, ⟨.polynomial 10, [18, 78, 3, 6, 58], ⟨59, true, (121979/1000000)⟩⟩, ⟨.polynomial 11, [18, 84, 91, 88, 65], ⟨146, true, (160823/1000000)⟩⟩, ⟨.polynomial 13, [19, 80, 9, 83, 63], ⟨149, true, (31091/250000)⟩⟩, ⟨.polynomial 15, [15, 85, 14, 87, 42], ⟨579, true, (130587/1000000)⟩⟩, ⟨.polynomial 16, [5, 84, 102, 90, 73], ⟨358, true, (1963/20000)⟩⟩, ⟨.polynomial 20, [23, 94, 11, 108, 4, 36, 76], ⟨256, true, (13413/100000)⟩⟩]
def state26 : List Endpoint := [⟨256, true, (13413/100000)⟩, ⟨358, true, (1963/20000)⟩, ⟨579, true, (130587/1000000)⟩, ⟨149, true, (31091/250000)⟩, ⟨146, true, (160823/1000000)⟩, ⟨59, true, (121979/1000000)⟩, ⟨138, true, (107001/1000000)⟩, ⟨38, true, (100689/1000000)⟩] ++ state25
theorem checked26 : replayWithCorners facts clauses state25 steps26 = some state26 := by
  decide +kernel

def steps27 : List Step := [⟨.polynomial 21, [106, 12, 17, 94, 19, 90, 79], ⟨479, true, (59393/500000)⟩⟩, ⟨.polynomial 22, [102, 2, 84, 25, 9, 91, 62], ⟨78, true, (35699/250000)⟩⟩, ⟨.polynomial 23, [46, 91, 107, 95, 109, 93, 80], ⟨456, true, (34797/200000)⟩⟩, ⟨.polynomial 54, [47, 38, 89, 30, 23, 93, 77], ⟨347, true, (98307/1000000)⟩⟩, ⟨.polynomial 60, [5, 107, 108, 93, 11, 51, 83], ⟨168, true, (101479/1000000)⟩⟩, ⟨.polynomial 55, [29, 48, 17, 108, 10, 94, 82], ⟨156, true, (30517/200000)⟩⟩, ⟨.polynomial 29, [33, 112, 2], ⟨34, true, (78259/200000)⟩⟩, ⟨.polynomial 61, [86, 25, 97], ⟨37, false, (459651/1000000)⟩⟩]
def state27 : List Endpoint := [⟨37, false, (459651/1000000)⟩, ⟨34, true, (78259/200000)⟩, ⟨156, true, (30517/200000)⟩, ⟨168, true, (101479/1000000)⟩, ⟨347, true, (98307/1000000)⟩, ⟨456, true, (34797/200000)⟩, ⟨78, true, (35699/250000)⟩, ⟨479, true, (59393/500000)⟩] ++ state26
theorem checked27 : replayWithCorners facts clauses state26 steps27 = some state27 := by
  decide +kernel

def kept28 : List Endpoint := [⟨37, false, (459651/1000000)⟩, ⟨34, true, (78259/200000)⟩, ⟨156, true, (30517/200000)⟩, ⟨168, true, (101479/1000000)⟩, ⟨347, true, (98307/1000000)⟩, ⟨456, true, (34797/200000)⟩, ⟨78, true, (35699/250000)⟩, ⟨479, true, (59393/500000)⟩, ⟨256, true, (13413/100000)⟩, ⟨358, true, (1963/20000)⟩, ⟨579, true, (130587/1000000)⟩, ⟨149, true, (31091/250000)⟩, ⟨146, true, (160823/1000000)⟩, ⟨59, true, (121979/1000000)⟩, ⟨138, true, (107001/1000000)⟩, ⟨38, true, (100689/1000000)⟩, ⟨36, true, (74643/500000)⟩, ⟨468, true, (155747/500000)⟩, ⟨129, true, (307903/1000000)⟩, ⟨246, true, (77347/250000)⟩, ⟨123, true, (321939/1000000)⟩, ⟨235, true, (319951/1000000)⟩, ⟨79, true, (12959/40000)⟩, ⟨57, true, (80961/250000)⟩, ⟨124, true, (70389/100000)⟩, ⟨35, true, (717127/1000000)⟩, ⟨249, true, (98441/250000)⟩, ⟨237, true, (133951/1000000)⟩, ⟨37, true, (49997/250000)⟩, ⟨27, true, (7197/50000)⟩, ⟨478, true, (62747/500000)⟩, ⟨267, true, (30847/250000)⟩, ⟨127, true, (176957/500000)⟩, ⟨179, true, (75647/500000)⟩, ⟨568, false, (627687/1000000)⟩, ⟨356, false, (77947/125000)⟩, ⟨246, false, (597/1000)⟩, ⟨135, false, (220/251)⟩, ⟨349, false, (52059629949/63001000000)⟩, ⟨129, false, (142668919/251000000)⟩, ⟨125, false, (52426270669/63001000000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨48, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (2908323117/3465055000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨29, false, (3015767497713/5500000000000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨678, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (109791801/251000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (109791801/251000000)⟩, ⟨345, true, (31/251)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked28 : references state27 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 18, 19, 21, 22, 23, 24, 25, 26, 31, 32, 33, 34, 35, 36, 37, 39, 40, 42, 68, 69, 70, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 117, 118, 119] = some kept28 := by decide +kernel

def steps28 : List Step := [⟨.polynomial 56, [16, 76, 62], ⟨13, true, (167643/500000)⟩⟩, ⟨.polynomial 30, [81, 79, 6], ⟨45, true, (71997/200000)⟩⟩, ⟨.polynomial 31, [82, 78, 14], ⟨14, true, (346823/1000000)⟩⟩, ⟨.polynomial 32, [82, 9, 33], ⟨48, true, (36129/100000)⟩⟩, ⟨.polynomial 57, [12, 73, 6], ⟨125, true, (75943/200000)⟩⟩, ⟨.polynomial 36, [9, 66, 12], ⟨349, true, (310093/1000000)⟩⟩, ⟨.polynomial 37, [69, 67, 16], ⟨359, true, (316587/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 7, 4,1, false⟩, [62, 78, 86, 36, 4, 31], ⟨147, true, (141617/1000000)⟩⟩]
def state28 : List Endpoint := [⟨147, true, (141617/1000000)⟩, ⟨359, true, (316587/1000000)⟩, ⟨349, true, (310093/1000000)⟩, ⟨125, true, (75943/200000)⟩, ⟨48, true, (36129/100000)⟩, ⟨14, true, (346823/1000000)⟩, ⟨45, true, (71997/200000)⟩, ⟨13, true, (167643/500000)⟩] ++ kept28
theorem checked28 : replayWithCorners facts clauses kept28 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.barycentric ⟨(0,2,5), 6, 1,9, true⟩, [62, 16, 86, 89, 83, 26, 65], ⟨169, true, (24393/200000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,7, false⟩, [62, 77, 82, 90, 37, 36, 70], ⟨367, true, (118091/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 5,7, true⟩, [63, 78, 83, 91, 33, 80, 20], ⟨567, true, (4329/31250)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 3,1, false⟩, [63, 74, 34, 39, 10, 48], ⟨137, false, (16963/40000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 5,8, true⟩, [64, 75, 35, 40, 89, 21], ⟨578, true, (1099/10000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,9, false⟩, [64, 75, 89, 29, 35, 74, 46], ⟨679, true, (34683/250000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 0,3, false⟩, [63, 19, 92, 94, 15, 39], ⟨36, true, (37349/250000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 0,8, false⟩, [64, 20, 93, 95, 11, 92], ⟨68, true, (71117/500000)⟩⟩]
def state29 : List Endpoint := [⟨68, true, (71117/500000)⟩, ⟨36, true, (37349/250000)⟩, ⟨679, true, (34683/250000)⟩, ⟨578, true, (1099/10000)⟩, ⟨137, false, (16963/40000)⟩, ⟨567, true, (4329/31250)⟩, ⟨367, true, (118091/1000000)⟩, ⟨169, true, (24393/200000)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.barycentric ⟨(0,8,1), 6, 2,3, false⟩, [62, 19, 0, 92, 99, 36, 88], ⟨236, true, (34061/250000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,9, false⟩, [60, 79, 86, 0, 43, 11, 28], ⟨469, true, (11781/62500)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,8, false⟩, [60, 10, 50, 89, 90, 83, 32], ⟨378, true, (18897/200000)⟩⟩, ⟨.barycentric ⟨(2,4,6), 7, 1,9, true⟩, [55, 77, 50, 90, 37, 30, 10], ⟨179, true, (75713/500000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 2,1, true⟩, [58, 27, 81, 24, 40, 44, 38], ⟨127, true, (354487/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 2,6, true⟩, [59, 28, 82, 25, 4, 40, 89], ⟨267, true, (123569/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 1,6, false⟩, [60, 29, 83, 26, 84, 34, 13], ⟨167, true, (104079/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 4,8, true⟩, [58, 12, 13, 86, 88, 82, 40], ⟨478, true, (62793/500000)⟩⟩]
def state30 : List Endpoint := [⟨478, true, (62793/500000)⟩, ⟨167, true, (104079/1000000)⟩, ⟨267, true, (123569/1000000)⟩, ⟨127, true, (354487/1000000)⟩, ⟨179, true, (75713/500000)⟩, ⟨378, true, (18897/200000)⟩, ⟨469, true, (11781/62500)⟩, ⟨236, true, (34061/250000)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

def steps31 : List Step := [⟨.barycentric ⟨(5,6,8), 7, 0,3, false⟩, [58, 80, 11, 13, 49, 9, 39], ⟨37, true, (4011/20000)⟩⟩, ⟨.barycentric ⟨(5,6,8), 7, 2,3, false⟩, [59, 81, 12, 14, 46, 8, 97], ⟨237, true, (134197/1000000)⟩⟩, ⟨.polynomial 38, [50, 65], ⟨249, true, (393859/1000000)⟩⟩, ⟨.polynomial 39, [101, 17], ⟨35, true, (717941/1000000)⟩⟩, ⟨.polynomial 40, [86, 5], ⟨124, true, (703929/1000000)⟩⟩, ⟨.polynomial 41, [4, 108, 33], ⟨34, true, (391857/1000000)⟩⟩, ⟨.polynomial 42, [15, 106, 92], ⟨13, true, (83849/250000)⟩⟩, ⟨.polynomial 44, [110, 37, 7], ⟨48, true, (180691/500000)⟩⟩]
def state31 : List Endpoint := [⟨48, true, (180691/500000)⟩, ⟨13, true, (83849/250000)⟩, ⟨34, true, (391857/1000000)⟩, ⟨124, true, (703929/1000000)⟩, ⟨35, true, (717941/1000000)⟩, ⟨249, true, (393859/1000000)⟩, ⟨237, true, (134197/1000000)⟩, ⟨37, true, (4011/20000)⟩] ++ state30
theorem checked31 : replayWithCorners facts clauses state30 steps31 = some state31 := by
  decide +kernel

def kept32 : List Endpoint := [⟨48, true, (180691/500000)⟩, ⟨13, true, (83849/250000)⟩, ⟨34, true, (391857/1000000)⟩, ⟨124, true, (703929/1000000)⟩, ⟨35, true, (717941/1000000)⟩, ⟨249, true, (393859/1000000)⟩, ⟨237, true, (134197/1000000)⟩, ⟨37, true, (4011/20000)⟩, ⟨478, true, (62793/500000)⟩, ⟨267, true, (123569/1000000)⟩, ⟨127, true, (354487/1000000)⟩, ⟨179, true, (75713/500000)⟩, ⟨378, true, (18897/200000)⟩, ⟨469, true, (11781/62500)⟩, ⟨236, true, (34061/250000)⟩, ⟨679, true, (34683/250000)⟩, ⟨137, false, (16963/40000)⟩, ⟨567, true, (4329/31250)⟩, ⟨169, true, (24393/200000)⟩, ⟨359, true, (316587/1000000)⟩, ⟨125, true, (75943/200000)⟩, ⟨14, true, (346823/1000000)⟩, ⟨45, true, (71997/200000)⟩, ⟨37, false, (459651/1000000)⟩, ⟨156, true, (30517/200000)⟩, ⟨358, true, (1963/20000)⟩, ⟨59, true, (121979/1000000)⟩, ⟨568, false, (627687/1000000)⟩, ⟨356, false, (77947/125000)⟩, ⟨246, false, (597/1000)⟩, ⟨135, false, (220/251)⟩, ⟨349, false, (52059629949/63001000000)⟩, ⟨129, false, (142668919/251000000)⟩, ⟨125, false, (52426270669/63001000000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨48, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (2908323117/3465055000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨29, false, (3015767497713/5500000000000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨678, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (109791801/251000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (109791801/251000000)⟩, ⟨345, true, (31/251)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked32 : references state31 [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 12, 13, 14, 15, 18, 20, 21, 23, 25, 27, 29, 30, 32, 34, 41, 45, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115] = some kept32 := by decide +kernel

def steps32 : List Step := [⟨.polynomial 45, [73, 66, 13], ⟨49, true, (11703/31250)⟩⟩, ⟨.polynomial 46, [72, 68, 18], ⟨57, true, (20283/62500)⟩⟩, ⟨.polynomial 47, [69, 68, 17], ⟨79, true, (81183/250000)⟩⟩, ⟨.polynomial 48, [9, 66, 59], ⟨235, true, (320197/1000000)⟩⟩, ⟨.polynomial 49, [18, 66, 59], ⟨123, true, (80561/250000)⟩⟩, ⟨.polynomial 50, [69, 14, 56], ⟨246, true, (309569/1000000)⟩⟩, ⟨.polynomial 51, [68, 67, 24], ⟨129, true, (61593/200000)⟩⟩, ⟨.polynomial 53, [58, 15, 56], ⟨468, true, (155793/500000)⟩⟩]
def state32 : List Endpoint := [⟨468, true, (155793/500000)⟩, ⟨129, true, (61593/200000)⟩, ⟨246, true, (309569/1000000)⟩, ⟨123, true, (80561/250000)⟩, ⟨235, true, (320197/1000000)⟩, ⟨79, true, (81183/250000)⟩, ⟨57, true, (20283/62500)⟩, ⟨49, true, (11703/31250)⟩] ++ kept32
theorem checked32 : replayWithCorners facts clauses kept32 steps32 = some state32 := by
  decide +kernel

def steps33 : List Step := [⟨.polynomial 4, [10, 79, 12, 81, 50], ⟨36, true, (149581/1000000)⟩⟩, ⟨.polynomial 5, [13, 77, 10, 35, 52], ⟨15, true, (32073/250000)⟩⟩, ⟨.polynomial 6, [83, 80, 10, 81, 52], ⟨68, true, (142247/1000000)⟩⟩, ⟨.polynomial 8, [87, 36, 15, 76, 48], ⟨38, true, (100793/1000000)⟩⟩, ⟨.polynomial 9, [7, 70, 77, 71, 50], ⟨138, true, (26761/250000)⟩⟩, ⟨.polynomial 62, [34, 77, 85, 16, 61], ⟨147, true, (141623/1000000)⟩⟩, ⟨.polynomial 10, [18, 64, 4, 33, 44], ⟨59, true, (24503/200000)⟩⟩, ⟨.polynomial 11, [18, 70, 77, 74, 51], ⟨146, true, (40207/250000)⟩⟩]
def state33 : List Endpoint := [⟨146, true, (40207/250000)⟩, ⟨59, true, (24503/200000)⟩, ⟨147, true, (141623/1000000)⟩, ⟨138, true, (26761/250000)⟩, ⟨38, true, (100793/1000000)⟩, ⟨68, true, (142247/1000000)⟩, ⟨15, true, (32073/250000)⟩, ⟨36, true, (149581/1000000)⟩] ++ state32
theorem checked33 : replayWithCorners facts clauses state32 steps33 = some state33 := by
  decide +kernel

def steps34 : List Step := [⟨.polynomial 13, [19, 66, 9, 69, 49], ⟨149, true, (124377/1000000)⟩⟩, ⟨.polynomial 15, [15, 71, 14, 73, 40], ⟨579, true, (131363/1000000)⟩⟩, ⟨.polynomial 16, [6, 70, 88, 76, 59], ⟨358, true, (98163/1000000)⟩⟩, ⟨.polynomial 20, [23, 80, 38, 93, 4, 33, 62], ⟨256, true, (26903/200000)⟩⟩, ⟨.polynomial 21, [92, 39, 17, 80, 19, 76, 65], ⟨479, true, (29771/250000)⟩⟩, ⟨.polynomial 22, [88, 2, 70, 25, 10, 77, 49], ⟨78, true, (8933/62500)⟩⟩, ⟨.polynomial 23, [44, 77, 93, 81, 95, 79, 66], ⟨456, true, (87/500)⟩⟩, ⟨.polynomial 54, [45, 35, 75, 30, 23, 79, 63], ⟨347, true, (98429/1000000)⟩⟩]
def state34 : List Endpoint := [⟨347, true, (98429/1000000)⟩, ⟨456, true, (87/500)⟩, ⟨78, true, (8933/62500)⟩, ⟨479, true, (29771/250000)⟩, ⟨256, true, (26903/200000)⟩, ⟨358, true, (98163/1000000)⟩, ⟨579, true, (131363/1000000)⟩, ⟨149, true, (124377/1000000)⟩] ++ state33
theorem checked34 : replayWithCorners facts clauses state33 steps34 = some state34 := by
  decide +kernel

def steps35 : List Step := [⟨.polynomial 59, [44, 78, 74, 30, 17, 80, 40], ⟨259, true, (90119/500000)⟩⟩, ⟨.polynomial 60, [6, 94, 95, 80, 13, 49, 70], ⟨168, true, (50799/500000)⟩⟩, ⟨.polynomial 55, [30, 44, 45, 95, 11, 81, 69], ⟨156, true, (152979/1000000)⟩⟩, ⟨.polynomial 29, [34, 99, 3], ⟨34, true, (391979/1000000)⟩⟩, ⟨.polynomial 61, [73, 26, 84], ⟨37, false, (458967/1000000)⟩⟩, ⟨.polynomial 30, [102, 100, 6], ⟨45, true, (9/25)⟩⟩, ⟨.polynomial 31, [103, 99, 14], ⟨14, true, (86707/250000)⟩⟩, ⟨.polynomial 32, [103, 9, 39], ⟨48, true, (180757/500000)⟩⟩]
def state35 : List Endpoint := [⟨48, true, (180757/500000)⟩, ⟨14, true, (86707/250000)⟩, ⟨45, true, (9/25)⟩, ⟨37, false, (458967/1000000)⟩, ⟨34, true, (391979/1000000)⟩, ⟨156, true, (152979/1000000)⟩, ⟨168, true, (50799/500000)⟩, ⟨259, true, (90119/500000)⟩] ++ state34
theorem checked35 : replayWithCorners facts clauses state34 steps35 = some state35 := by
  decide +kernel

def steps36 : List Step := [⟨.polynomial 36, [8, 86, 11], ⟨349, true, (310513/1000000)⟩⟩, ⟨.polynomial 37, [89, 87, 15], ⟨359, true, (317363/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 1,9, true⟩, [81, 14, 105, 108, 102, 27, 84], ⟨169, true, (121973/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,5, false⟩, [81, 96, 101, 109, 39, 31, 1], ⟨356, true, (77157/200000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,7, false⟩, [82, 97, 102, 110, 43, 42, 90], ⟨367, true, (29557/250000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 5,7, true⟩, [83, 98, 103, 111, 35, 100, 19], ⟨567, true, (5551/40000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 5,8, true⟩, [83, 94, 36, 45, 108, 19], ⟨578, true, (54991/500000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,9, false⟩, [83, 94, 108, 30, 36, 93, 50], ⟨679, true, (27779/200000)⟩⟩]
def state36 : List Endpoint := [⟨679, true, (27779/200000)⟩, ⟨578, true, (54991/500000)⟩, ⟨567, true, (5551/40000)⟩, ⟨367, true, (29557/250000)⟩, ⟨356, true, (77157/200000)⟩, ⟨169, true, (121973/1000000)⟩, ⟨359, true, (317363/1000000)⟩, ⟨349, true, (310513/1000000)⟩] ++ state35
theorem checked36 : replayWithCorners facts clauses state35 steps36 = some state36 := by
  decide +kernel

def steps37 : List Step := [⟨.barycentric ⟨(0,4,5), 6, 0,3, false⟩, [82, 17, 111, 113, 12, 44], ⟨36, true, (149597/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 0,8, false⟩, [83, 18, 112, 114, 9, 111], ⟨68, true, (17783/125000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 2,3, false⟩, [81, 16, 0, 111, 118, 37, 107], ⟨236, true, (136311/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,9, false⟩, [79, 98, 105, 0, 48, 10, 26], ⟨469, true, (94289/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,8, false⟩, [79, 30, 54, 108, 109, 102, 31], ⟨378, true, (9449/100000)⟩⟩, ⟨.barycentric ⟨(2,4,6), 7, 1,9, true⟩, [74, 96, 54, 109, 38, 28, 10], ⟨179, true, (37861/250000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 2,1, true⟩, [77, 25, 100, 22, 41, 49, 39], ⟨127, true, (177293/500000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 2,6, true⟩, [78, 26, 101, 23, 4, 41, 108], ⟨267, true, (24723/200000)⟩⟩]
def state37 : List Endpoint := [⟨267, true, (24723/200000)⟩, ⟨127, true, (177293/500000)⟩, ⟨179, true, (37861/250000)⟩, ⟨378, true, (9449/100000)⟩, ⟨469, true, (94289/500000)⟩, ⟨236, true, (136311/1000000)⟩, ⟨68, true, (17783/125000)⟩, ⟨36, true, (149597/1000000)⟩] ++ state36
theorem checked37 : replayWithCorners facts clauses state36 steps37 = some state37 := by
  decide +kernel

def kept38 : List Endpoint := [⟨267, true, (24723/200000)⟩, ⟨127, true, (177293/500000)⟩, ⟨179, true, (37861/250000)⟩, ⟨378, true, (9449/100000)⟩, ⟨469, true, (94289/500000)⟩, ⟨236, true, (136311/1000000)⟩, ⟨36, true, (149597/1000000)⟩, ⟨679, true, (27779/200000)⟩, ⟨578, true, (54991/500000)⟩, ⟨567, true, (5551/40000)⟩, ⟨367, true, (29557/250000)⟩, ⟨356, true, (77157/200000)⟩, ⟨169, true, (121973/1000000)⟩, ⟨359, true, (317363/1000000)⟩, ⟨14, true, (86707/250000)⟩, ⟨45, true, (9/25)⟩, ⟨37, false, (458967/1000000)⟩, ⟨156, true, (152979/1000000)⟩, ⟨259, true, (90119/500000)⟩, ⟨347, true, (98429/1000000)⟩, ⟨78, true, (8933/62500)⟩, ⟨479, true, (29771/250000)⟩, ⟨358, true, (98163/1000000)⟩, ⟨146, true, (40207/250000)⟩, ⟨59, true, (24503/200000)⟩, ⟨38, true, (100793/1000000)⟩, ⟨468, true, (155793/500000)⟩, ⟨235, true, (320197/1000000)⟩, ⟨124, true, (703929/1000000)⟩, ⟨35, true, (717941/1000000)⟩, ⟨568, false, (627687/1000000)⟩, ⟨356, false, (77947/125000)⟩, ⟨246, false, (597/1000)⟩, ⟨135, false, (220/251)⟩, ⟨349, false, (52059629949/63001000000)⟩, ⟨129, false, (142668919/251000000)⟩, ⟨125, false, (52426270669/63001000000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨48, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (2908323117/3465055000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨29, false, (3015767497713/5500000000000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨678, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (109791801/251000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (109791801/251000000)⟩, ⟨345, true, (31/251)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked38 : references state37 [0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 11, 12, 13, 14, 17, 18, 19, 21, 23, 24, 26, 27, 29, 32, 33, 36, 40, 44, 51, 52, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124] = some kept38 := by decide +kernel

def steps38 : List Step := [⟨.barycentric ⟨(3,4,9), 7, 1,6, false⟩, [34, 21, 57, 19, 58, 23, 12], ⟨167, true, (26021/250000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 4,8, true⟩, [32, 10, 11, 60, 62, 56, 27], ⟨478, true, (125599/1000000)⟩⟩, ⟨.barycentric ⟨(5,6,8), 7, 0,3, false⟩, [32, 54, 10, 11, 31, 8, 27], ⟨37, true, (100391/500000)⟩⟩, ⟨.barycentric ⟨(5,6,8), 7, 2,3, false⟩, [33, 55, 11, 12, 30, 8, 71], ⟨237, true, (134251/1000000)⟩⟩, ⟨.polynomial 38, [32, 39], ⟨249, true, (393881/1000000)⟩⟩, ⟨.polynomial 39, [75, 15], ⟨35, true, (359039/500000)⟩⟩, ⟨.polynomial 40, [60, 5], ⟨124, true, (351967/500000)⟩⟩, ⟨.polynomial 41, [4, 82, 26], ⟨34, true, (392211/1000000)⟩⟩]
def state38 : List Endpoint := [⟨34, true, (392211/1000000)⟩, ⟨124, true, (351967/500000)⟩, ⟨35, true, (359039/500000)⟩, ⟨249, true, (393881/1000000)⟩, ⟨237, true, (134251/1000000)⟩, ⟨37, true, (100391/500000)⟩, ⟨478, true, (125599/1000000)⟩, ⟨167, true, (26021/250000)⟩] ++ kept38
theorem checked38 : replayWithCorners facts clauses kept38 steps38 = some state38 := by
  decide +kernel

def steps39 : List Step := [⟨.polynomial 42, [14, 80, 66], ⟨13, true, (335597/1000000)⟩⟩, ⟨.polynomial 44, [84, 29, 7], ⟨48, true, (361527/1000000)⟩⟩, ⟨.polynomial 45, [86, 79, 14], ⟨49, true, (187289/500000)⟩⟩, ⟨.polynomial 46, [85, 81, 20], ⟨57, true, (12991/40000)⟩⟩, ⟨.polynomial 47, [82, 81, 19], ⟨79, true, (64979/200000)⟩⟩, ⟨.polynomial 48, [9, 79, 72], ⟨235, true, (320251/1000000)⟩⟩, ⟨.polynomial 49, [19, 79, 72], ⟨123, true, (322311/1000000)⟩⟩, ⟨.polynomial 51, [80, 79, 27], ⟨129, true, (307973/1000000)⟩⟩]
def state39 : List Endpoint := [⟨129, true, (307973/1000000)⟩, ⟨123, true, (322311/1000000)⟩, ⟨235, true, (320251/1000000)⟩, ⟨79, true, (64979/200000)⟩, ⟨57, true, (12991/40000)⟩, ⟨49, true, (187289/500000)⟩, ⟨48, true, (361527/1000000)⟩, ⟨13, true, (335597/1000000)⟩] ++ state38
theorem checked39 : replayWithCorners facts clauses state38 steps39 = some state39 := by
  decide +kernel

def steps40 : List Step := [⟨.polynomial 53, [70, 14, 68], ⟨468, true, (311599/1000000)⟩⟩, ⟨.polynomial 4, [9, 91, 11, 93, 62], ⟨36, true, (149647/1000000)⟩⟩, ⟨.polynomial 5, [12, 89, 9, 42, 64], ⟨15, true, (128551/1000000)⟩⟩, ⟨.polynomial 6, [95, 92, 9, 93, 64], ⟨68, true, (71133/500000)⟩⟩, ⟨.polynomial 8, [99, 42, 14, 88, 60], ⟨38, true, (25203/250000)⟩⟩, ⟨.polynomial 9, [6, 82, 89, 83, 62], ⟨138, true, (53527/500000)⟩⟩, ⟨.polynomial 62, [36, 89, 97, 15, 73], ⟨147, true, (17703/125000)⟩⟩, ⟨.polynomial 10, [17, 76, 4, 36, 56], ⟨59, true, (122737/1000000)⟩⟩]
def state40 : List Endpoint := [⟨59, true, (122737/1000000)⟩, ⟨147, true, (17703/125000)⟩, ⟨138, true, (53527/500000)⟩, ⟨38, true, (25203/250000)⟩, ⟨68, true, (71133/500000)⟩, ⟨15, true, (128551/1000000)⟩, ⟨36, true, (149647/1000000)⟩, ⟨468, true, (311599/1000000)⟩] ++ state39
theorem checked40 : replayWithCorners facts clauses state39 steps40 = some state40 := by
  decide +kernel

def steps41 : List Step := [⟨.polynomial 11, [17, 82, 89, 86, 63], ⟨146, true, (160829/1000000)⟩⟩, ⟨.polynomial 13, [18, 78, 9, 81, 61], ⟨149, true, (124379/1000000)⟩⟩, ⟨.polynomial 15, [14, 83, 13, 85, 42], ⟨579, true, (131641/1000000)⟩⟩, ⟨.polynomial 16, [6, 82, 100, 88, 71], ⟨358, true, (19633/200000)⟩⟩, ⟨.polynomial 20, [22, 92, 41, 105, 4, 33, 74], ⟨256, true, (67331/500000)⟩⟩, ⟨.polynomial 21, [104, 42, 16, 92, 18, 88, 77], ⟨479, true, (59599/500000)⟩⟩, ⟨.polynomial 22, [100, 2, 82, 24, 10, 89, 61], ⟨78, true, (142951/1000000)⟩⟩, ⟨.polynomial 23, [46, 89, 105, 93, 107, 91, 78], ⟨456, true, (87001/500000)⟩⟩]
def state41 : List Endpoint := [⟨456, true, (87001/500000)⟩, ⟨78, true, (142951/1000000)⟩, ⟨479, true, (59599/500000)⟩, ⟨256, true, (67331/500000)⟩, ⟨358, true, (19633/200000)⟩, ⟨579, true, (131641/1000000)⟩, ⟨149, true, (124379/1000000)⟩, ⟨146, true, (160829/1000000)⟩] ++ state40
theorem checked41 : replayWithCorners facts clauses state40 steps41 = some state41 := by
  decide +kernel

def steps42 : List Step := [⟨.polynomial 63, [85, 37, 16, 43, 50, 90, 68], ⟨369, true, (178153/1000000)⟩⟩, ⟨.polynomial 54, [48, 36, 88, 30, 23, 92, 76], ⟨347, true, (98473/1000000)⟩⟩, ⟨.polynomial 60, [6, 106, 107, 92, 13, 51, 82], ⟨168, true, (101647/1000000)⟩⟩, ⟨.polynomial 55, [29, 47, 48, 107, 11, 93, 81], ⟨156, true, (38279/250000)⟩⟩, ⟨.polynomial 28, [113, 110, 7], ⟨25, true, (160331/500000)⟩⟩, ⟨.polynomial 29, [34, 112, 3], ⟨34, true, (78451/200000)⟩⟩, ⟨.polynomial 61, [86, 26, 97], ⟨37, false, (2867/6250)⟩⟩, ⟨.polynomial 30, [115, 113, 7], ⟨45, true, (180001/500000)⟩⟩]
def state42 : List Endpoint := [⟨45, true, (180001/500000)⟩, ⟨37, false, (2867/6250)⟩, ⟨34, true, (78451/200000)⟩, ⟨25, true, (160331/500000)⟩, ⟨156, true, (38279/250000)⟩, ⟨168, true, (101647/1000000)⟩, ⟨347, true, (98473/1000000)⟩, ⟨369, true, (178153/1000000)⟩] ++ state41
theorem checked42 : replayWithCorners facts clauses state41 steps42 = some state42 := by
  decide +kernel

def kept43 : List Endpoint := [⟨45, true, (180001/500000)⟩, ⟨37, false, (2867/6250)⟩, ⟨34, true, (78451/200000)⟩, ⟨25, true, (160331/500000)⟩, ⟨156, true, (38279/250000)⟩, ⟨168, true, (101647/1000000)⟩, ⟨347, true, (98473/1000000)⟩, ⟨369, true, (178153/1000000)⟩, ⟨456, true, (87001/500000)⟩, ⟨78, true, (142951/1000000)⟩, ⟨479, true, (59599/500000)⟩, ⟨256, true, (67331/500000)⟩, ⟨358, true, (19633/200000)⟩, ⟨579, true, (131641/1000000)⟩, ⟨149, true, (124379/1000000)⟩, ⟨146, true, (160829/1000000)⟩, ⟨147, true, (17703/125000)⟩, ⟨138, true, (53527/500000)⟩, ⟨38, true, (25203/250000)⟩, ⟨36, true, (149647/1000000)⟩, ⟨468, true, (311599/1000000)⟩, ⟨129, true, (307973/1000000)⟩, ⟨123, true, (322311/1000000)⟩, ⟨235, true, (320251/1000000)⟩, ⟨79, true, (64979/200000)⟩, ⟨57, true, (12991/40000)⟩, ⟨124, true, (351967/500000)⟩, ⟨35, true, (359039/500000)⟩, ⟨249, true, (393881/1000000)⟩, ⟨237, true, (134251/1000000)⟩, ⟨37, true, (100391/500000)⟩, ⟨478, true, (125599/1000000)⟩, ⟨267, true, (24723/200000)⟩, ⟨127, true, (177293/500000)⟩, ⟨179, true, (37861/250000)⟩, ⟨568, false, (627687/1000000)⟩, ⟨356, false, (77947/125000)⟩, ⟨246, false, (597/1000)⟩, ⟨349, false, (52059629949/63001000000)⟩, ⟨129, false, (142668919/251000000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨48, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨29, false, (3015767497713/5500000000000)⟩, ⟨25, false, (69/100)⟩, ⟨678, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (31/251)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked43 : references state42 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17, 18, 19, 22, 23, 24, 25, 26, 27, 28, 33, 34, 35, 36, 37, 38, 40, 41, 42, 70, 71, 72, 74, 75, 77, 78, 79, 80, 82, 83, 84, 85, 87, 88, 89, 90, 92, 93, 94, 95, 97, 98, 99, 101, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119] = some kept43 := by decide +kernel

def steps43 : List Step := [⟨.polynomial 32, [72, 9, 31], ⟨48, true, (7231/20000)⟩⟩, ⟨.polynomial 36, [7, 57, 11], ⟨349, true, (310671/1000000)⟩⟩, ⟨.polynomial 37, [60, 58, 15], ⟨359, true, (317641/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 1,9, true⟩, [54, 14, 74, 77, 71, 24, 56], ⟨169, true, (60987/500000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,7, false⟩, [54, 65, 70, 78, 34, 33, 60], ⟨367, true, (118277/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 5,7, true⟩, [55, 66, 71, 79, 30, 68, 18], ⟨567, true, (8679/62500)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 5,8, true⟩, [55, 64, 31, 36, 76, 18], ⟨578, true, (11001/100000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,9, false⟩, [55, 64, 76, 26, 31, 63, 41], ⟨679, true, (8683/62500)⟩⟩]
def state43 : List Endpoint := [⟨679, true, (8683/62500)⟩, ⟨578, true, (11001/100000)⟩, ⟨567, true, (8679/62500)⟩, ⟨367, true, (118277/1000000)⟩, ⟨169, true, (60987/500000)⟩, ⟨359, true, (317641/1000000)⟩, ⟨349, true, (310671/1000000)⟩, ⟨48, true, (7231/20000)⟩] ++ kept43
theorem checked43 : replayWithCorners facts clauses kept43 steps43 = some state43 := by
  decide +kernel

def steps44 : List Step := [⟨.barycentric ⟨(0,4,5), 6, 0,3, false⟩, [55, 16, 79, 81, 10, 35], ⟨36, true, (149653/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 0,8, false⟩, [56, 17, 80, 82, 8, 79], ⟨68, true, (142269/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 2,3, false⟩, [54, 15, 0, 79, 86, 32, 75], ⟨236, true, (5453/40000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,9, false⟩, [53, 68, 73, 0, 39, 9, 25], ⟨469, true, (37721/200000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,8, false⟩, [53, 28, 45, 76, 77, 71, 29], ⟨378, true, (94491/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,6), 7, 1,9, true⟩, [50, 67, 45, 77, 34, 27, 9], ⟨179, true, (75723/500000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 1,6, false⟩, [52, 24, 70, 20, 71, 29, 10], ⟨167, true, (52043/500000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 4,8, true⟩, [51, 9, 10, 73, 74, 70, 35], ⟨478, true, (125601/1000000)⟩⟩]
def state44 : List Endpoint := [⟨478, true, (125601/1000000)⟩, ⟨167, true, (52043/500000)⟩, ⟨179, true, (75723/500000)⟩, ⟨378, true, (94491/1000000)⟩, ⟨469, true, (37721/200000)⟩, ⟨236, true, (5453/40000)⟩, ⟨68, true, (142269/1000000)⟩, ⟨36, true, (149653/1000000)⟩] ++ state43
theorem checked44 : replayWithCorners facts clauses state43 steps44 = some state44 := by
  decide +kernel

def steps45 : List Step := [⟨.barycentric ⟨(5,6,8), 7, 0,3, false⟩, [51, 68, 9, 10, 43, 7, 34], ⟨37, true, (200827/1000000)⟩⟩, ⟨.barycentric ⟨(5,6,8), 7, 2,3, false⟩, [52, 69, 10, 11, 40, 6, 82], ⟨237, true, (134263/1000000)⟩⟩, ⟨.polynomial 38, [44, 57], ⟨249, true, (98471/250000)⟩⟩, ⟨.polynomial 39, [86, 14], ⟨35, true, (718127/1000000)⟩⟩, ⟨.polynomial 40, [74, 5], ⟨124, true, (10999/15625)⟩⟩, ⟨.polynomial 41, [4, 93, 27], ⟨34, true, (3923/10000)⟩⟩, ⟨.polynomial 64, [13, 88, 29], ⟨39, true, (210403/500000)⟩⟩, ⟨.polynomial 44, [95, 32, 7], ⟨48, true, (22597/62500)⟩⟩]
def state45 : List Endpoint := [⟨48, true, (22597/62500)⟩, ⟨39, true, (210403/500000)⟩, ⟨34, true, (3923/10000)⟩, ⟨124, true, (10999/15625)⟩, ⟨35, true, (718127/1000000)⟩, ⟨249, true, (98471/250000)⟩, ⟨237, true, (134263/1000000)⟩, ⟨37, true, (200827/1000000)⟩] ++ state44
theorem checked45 : replayWithCorners facts clauses state44 steps45 = some state45 := by
  decide +kernel

def kept46 : List Endpoint := [⟨48, true, (22597/62500)⟩, ⟨39, true, (210403/500000)⟩, ⟨34, true, (3923/10000)⟩, ⟨124, true, (10999/15625)⟩, ⟨35, true, (718127/1000000)⟩, ⟨249, true, (98471/250000)⟩, ⟨237, true, (134263/1000000)⟩, ⟨37, true, (200827/1000000)⟩, ⟨478, true, (125601/1000000)⟩, ⟨179, true, (75723/500000)⟩, ⟨378, true, (94491/1000000)⟩, ⟨469, true, (37721/200000)⟩, ⟨236, true, (5453/40000)⟩, ⟨679, true, (8683/62500)⟩, ⟨567, true, (8679/62500)⟩, ⟨169, true, (60987/500000)⟩, ⟨359, true, (317641/1000000)⟩, ⟨45, true, (180001/500000)⟩, ⟨37, false, (2867/6250)⟩, ⟨25, true, (160331/500000)⟩, ⟨156, true, (38279/250000)⟩, ⟨456, true, (87001/500000)⟩, ⟨358, true, (19633/200000)⟩, ⟨149, true, (124379/1000000)⟩, ⟨146, true, (160829/1000000)⟩, ⟨147, true, (17703/125000)⟩, ⟨568, false, (627687/1000000)⟩, ⟨356, false, (77947/125000)⟩, ⟨349, false, (52059629949/63001000000)⟩, ⟨249, false, (220/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨48, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨29, false, (3015767497713/5500000000000)⟩, ⟨678, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (31/251)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked46 : references state45 [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 12, 13, 16, 18, 20, 21, 24, 25, 27, 28, 32, 36, 38, 39, 40, 59, 60, 62, 64, 66, 67, 68, 69, 70, 71, 72, 73, 74, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 93, 94, 95, 96, 97, 98, 99, 100] = some kept46 := by decide +kernel

def steps46 : List Step := [⟨.polynomial 45, [59, 53, 11], ⟨49, true, (74921/200000)⟩⟩, ⟨.polynomial 46, [58, 55, 15], ⟨57, true, (5076/15625)⟩⟩, ⟨.polynomial 47, [56, 55, 15], ⟨79, true, (5077/15625)⟩⟩, ⟨.polynomial 48, [9, 53, 48], ⟨235, true, (320263/1000000)⟩⟩, ⟨.polynomial 49, [16, 53, 48], ⟨123, true, (12893/40000)⟩⟩, ⟨.polynomial 51, [54, 53, 20], ⟨129, true, (153987/500000)⟩⟩, ⟨.polynomial 53, [47, 14, 45], ⟨468, true, (311601/1000000)⟩⟩, ⟨.polynomial 4, [9, 64, 11, 66, 42], ⟨36, true, (74833/500000)⟩⟩]
def state46 : List Endpoint := [⟨36, true, (74833/500000)⟩, ⟨468, true, (311601/1000000)⟩, ⟨129, true, (153987/500000)⟩, ⟨123, true, (12893/40000)⟩, ⟨235, true, (320263/1000000)⟩, ⟨79, true, (5077/15625)⟩, ⟨57, true, (5076/15625)⟩, ⟨49, true, (74921/200000)⟩] ++ kept46
theorem checked46 : replayWithCorners facts clauses kept46 steps46 = some state46 := by
  decide +kernel

def steps47 : List Step := [⟨.polynomial 6, [67, 64, 8, 65, 43], ⟨68, true, (14227/100000)⟩⟩, ⟨.polynomial 8, [71, 31, 13, 61, 40], ⟨38, true, (50409/500000)⟩⟩, ⟨.polynomial 65, [0, 53, 11, 20, 28], ⟨389, true, (1339/12500)⟩⟩, ⟨.polynomial 66, [9, 33, 67, 56, 48], ⟨578, true, (5501/50000)⟩⟩, ⟨.polynomial 15, [10, 55, 9, 57, 30], ⟨579, true, (131737/1000000)⟩⟩, ⟨.polynomial 16, [3, 55, 69, 59, 47], ⟨358, true, (49083/500000)⟩⟩, ⟨.polynomial 21, [72, 30, 11, 61, 13, 59, 51], ⟨479, true, (23847/200000)⟩⟩, ⟨.polynomial 22, [69, 1, 54, 19, 6, 60, 42], ⟨78, true, (142959/1000000)⟩⟩]
def state47 : List Endpoint := [⟨78, true, (142959/1000000)⟩, ⟨479, true, (23847/200000)⟩, ⟨358, true, (49083/500000)⟩, ⟨579, true, (131737/1000000)⟩, ⟨578, true, (5501/50000)⟩, ⟨389, true, (1339/12500)⟩, ⟨38, true, (50409/500000)⟩, ⟨68, true, (14227/100000)⟩] ++ state46
theorem checked47 : replayWithCorners facts clauses state46 steps47 = some state47 := by
  decide +kernel

def steps48 : List Step := [⟨.polynomial 54, [33, 26, 58, 23, 16, 61, 49], ⟨347, true, (98481/1000000)⟩⟩, ⟨.polynomial 60, [3, 72, 73, 61, 7, 37, 54], ⟨168, true, (3177/31250)⟩⟩, ⟨.polynomial 27, [80, 5, 14, 15, 37, 61, 55], ⟨279, true, (166727/1000000)⟩⟩, ⟨.polynomial 29, [26, 77, 2], ⟨34, true, (98077/250000)⟩⟩, ⟨.polynomial 61, [57, 18, 65], ⟨37, false, (458631/1000000)⟩⟩, ⟨.polynomial 32, [79, 5, 29], ⟨48, true, (9039/25000)⟩⟩, ⟨.polynomial 36, [5, 65, 7], ⟨349, true, (77679/250000)⟩⟩, ⟨.polynomial 37, [68, 66, 10], ⟨359, true, (317737/1000000)⟩⟩]
def state48 : List Endpoint := [⟨359, true, (317737/1000000)⟩, ⟨349, true, (77679/250000)⟩, ⟨48, true, (9039/25000)⟩, ⟨37, false, (458631/1000000)⟩, ⟨34, true, (98077/250000)⟩, ⟨279, true, (166727/1000000)⟩, ⟨168, true, (3177/31250)⟩, ⟨347, true, (98481/1000000)⟩] ++ state47
theorem checked48 : replayWithCorners facts clauses state47 steps48 = some state48 := by
  decide +kernel

def steps49 : List Step := [⟨.barycentric ⟨(0,2,9), 6, 3,7, false⟩, [62, 72, 77, 84, 31, 30, 67], ⟨367, true, (59143/500000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 5,7, true⟩, [63, 73, 78, 85, 23, 75, 12], ⟨567, true, (8681/62500)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,9, false⟩, [62, 70, 81, 18, 23, 69, 35], ⟨679, true, (27787/200000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 0,3, false⟩, [62, 48, 84, 86, 7, 31], ⟨36, true, (149667/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 0,8, false⟩, [63, 49, 85, 87, 6, 84], ⟨68, true, (142271/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 2,3, false⟩, [61, 11, 0, 84, 91, 24, 81], ⟨236, true, (136329/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,9, false⟩, [60, 74, 79, 0, 35, 7, 53], ⟨469, true, (47153/250000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 3,8, false⟩, [60, 16, 12, 82, 83, 77, 20], ⟨378, true, (47249/500000)⟩⟩]
def state49 : List Endpoint := [⟨378, true, (47249/500000)⟩, ⟨469, true, (47153/250000)⟩, ⟨236, true, (136329/1000000)⟩, ⟨68, true, (142271/1000000)⟩, ⟨36, true, (149667/1000000)⟩, ⟨679, true, (27787/200000)⟩, ⟨567, true, (8681/62500)⟩, ⟨367, true, (59143/500000)⟩] ++ state48
theorem checked49 : replayWithCorners facts clauses state48 steps49 = some state49 := by
  decide +kernel

def kept50 : List Endpoint := [⟨378, true, (47249/500000)⟩, ⟨469, true, (47153/250000)⟩, ⟨236, true, (136329/1000000)⟩, ⟨68, true, (142271/1000000)⟩, ⟨36, true, (149667/1000000)⟩, ⟨679, true, (27787/200000)⟩, ⟨567, true, (8681/62500)⟩, ⟨367, true, (59143/500000)⟩, ⟨359, true, (317737/1000000)⟩, ⟨37, false, (458631/1000000)⟩, ⟨347, true, (98481/1000000)⟩, ⟨78, true, (142959/1000000)⟩, ⟨358, true, (49083/500000)⟩, ⟨578, true, (5501/50000)⟩, ⟨38, true, (50409/500000)⟩, ⟨468, true, (311601/1000000)⟩, ⟨129, true, (153987/500000)⟩, ⟨235, true, (320263/1000000)⟩, ⟨124, true, (10999/15625)⟩, ⟨35, true, (718127/1000000)⟩, ⟨179, true, (75723/500000)⟩, ⟨169, true, (60987/500000)⟩, ⟨45, true, (180001/500000)⟩, ⟨456, true, (87001/500000)⟩, ⟨146, true, (160829/1000000)⟩, ⟨147, true, (17703/125000)⟩, ⟨568, false, (627687/1000000)⟩, ⟨356, false, (77947/125000)⟩, ⟨349, false, (52059629949/63001000000)⟩, ⟨235, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨45, false, (69/100)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨29, false, (3015767497713/5500000000000)⟩, ⟨678, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (31/251)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked50 : references state49 [0, 1, 2, 3, 4, 5, 6, 7, 8, 11, 15, 16, 18, 20, 22, 25, 26, 28, 35, 36, 41, 47, 49, 53, 56, 57, 58, 59, 60, 63, 65, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94] = some kept50 := by decide +kernel

def steps50 : List Step := [⟨.barycentric ⟨(3,5,6), 7, 4,8, true⟩, [27, 6, 7, 41, 42, 38, 15], ⟨478, true, (62801/500000)⟩⟩, ⟨.barycentric ⟨(5,6,8), 7, 0,3, false⟩, [27, 36, 14, 7, 20, 5, 15], ⟨37, true, (100421/500000)⟩⟩, ⟨.barycentric ⟨(5,6,8), 7, 2,3, false⟩, [28, 37, 15, 8, 19, 4, 49], ⟨237, true, (67133/500000)⟩⟩, ⟨.polynomial 39, [52, 10], ⟨35, true, (89767/125000)⟩⟩, ⟨.polynomial 41, [2, 57, 14], ⟨34, true, (392323/1000000)⟩⟩, ⟨.polynomial 44, [58, 16, 4], ⟨48, true, (361561/1000000)⟩⟩, ⟨.polynomial 45, [60, 54, 7], ⟨49, true, (93653/250000)⟩⟩, ⟨.polynomial 46, [59, 56, 13], ⟨57, true, (10153/31250)⟩⟩]
def state50 : List Endpoint := [⟨57, true, (10153/31250)⟩, ⟨49, true, (93653/250000)⟩, ⟨48, true, (361561/1000000)⟩, ⟨34, true, (392323/1000000)⟩, ⟨35, true, (89767/125000)⟩, ⟨237, true, (67133/500000)⟩, ⟨37, true, (100421/500000)⟩, ⟨478, true, (62801/500000)⟩] ++ kept50
theorem checked50 : replayWithCorners facts clauses kept50 steps50 = some state50 := by
  decide +kernel

def steps51 : List Step := [⟨.polynomial 47, [57, 56, 13], ⟨79, true, (64987/200000)⟩⟩, ⟨.polynomial 48, [6, 55, 50], ⟨235, true, (160133/500000)⟩⟩, ⟨.polynomial 49, [12, 55, 50], ⟨123, true, (322329/1000000)⟩⟩, ⟨.polynomial 4, [6, 63, 7, 65, 42], ⟨36, true, (14967/100000)⟩⟩, ⟨.polynomial 8, [69, 24, 8, 59, 41], ⟨38, true, (100819/1000000)⟩⟩, ⟨.polynomial 66, [5, 25, 64, 54, 46], ⟨578, true, (13753/125000)⟩⟩, ⟨.polynomial 15, [6, 53, 5, 55, 23], ⟨579, true, (131771/1000000)⟩⟩, ⟨.polynomial 21, [68, 23, 6, 58, 8, 56, 48], ⟨479, true, (119247/1000000)⟩⟩]
def state51 : List Endpoint := [⟨479, true, (119247/1000000)⟩, ⟨579, true, (131771/1000000)⟩, ⟨578, true, (13753/125000)⟩, ⟨38, true, (100819/1000000)⟩, ⟨36, true, (14967/100000)⟩, ⟨123, true, (322329/1000000)⟩, ⟨235, true, (160133/500000)⟩, ⟨79, true, (64987/200000)⟩] ++ state50
theorem checked51 : replayWithCorners facts clauses state50 steps51 = some state51 := by
  decide +kernel

def steps52 : List Step := [⟨.polynomial 22, [65, 28, 51, 12, 19, 57, 43], ⟨78, true, (142961/1000000)⟩⟩, ⟨.polynomial 54, [39, 17, 55, 15, 11, 58, 47], ⟨347, true, (49243/500000)⟩⟩, ⟨.polynomial 29, [16, 71, 0], ⟨34, true, (49041/125000)⟩⟩, ⟨.polynomial 61, [52, 11, 60], ⟨37, false, (458599/1000000)⟩⟩, ⟨.polynomial 32, [73, 3, 19], ⟨48, true, (361563/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,7, false⟩, [55, 65, 69, 76, 19, 18, 60], ⟨367, true, (118289/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 5,7, true⟩, [56, 66, 70, 77, 14, 68, 7], ⟨567, true, (138907/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,9, false⟩, [55, 63, 73, 11, 14, 62, 43], ⟨679, true, (17367/125000)⟩⟩]
def state52 : List Endpoint := [⟨679, true, (17367/125000)⟩, ⟨567, true, (138907/1000000)⟩, ⟨367, true, (118289/1000000)⟩, ⟨48, true, (361563/1000000)⟩, ⟨37, false, (458599/1000000)⟩, ⟨34, true, (49041/125000)⟩, ⟨347, true, (49243/500000)⟩, ⟨78, true, (142961/1000000)⟩] ++ state51
theorem checked52 : replayWithCorners facts clauses state51 steps52 = some state52 := by
  decide +kernel

def kept53 : List Endpoint := [⟨679, true, (17367/125000)⟩, ⟨567, true, (138907/1000000)⟩, ⟨367, true, (118289/1000000)⟩, ⟨48, true, (361563/1000000)⟩, ⟨37, false, (458599/1000000)⟩, ⟨34, true, (49041/125000)⟩, ⟨347, true, (49243/500000)⟩, ⟨78, true, (142961/1000000)⟩, ⟨479, true, (119247/1000000)⟩, ⟨578, true, (13753/125000)⟩, ⟨38, true, (100819/1000000)⟩, ⟨123, true, (322329/1000000)⟩, ⟨235, true, (160133/500000)⟩, ⟨35, true, (89767/125000)⟩, ⟨478, true, (62801/500000)⟩, ⟨236, true, (136329/1000000)⟩, ⟨68, true, (142271/1000000)⟩, ⟨129, true, (153987/500000)⟩, ⟨124, true, (10999/15625)⟩, ⟨169, true, (60987/500000)⟩, ⟨456, true, (87001/500000)⟩, ⟨146, true, (160829/1000000)⟩, ⟨147, true, (17703/125000)⟩, ⟨568, false, (627687/1000000)⟩, ⟨349, false, (52059629949/63001000000)⟩, ⟨45, false, (69/100)⟩, ⟨35, false, (220/251)⟩, ⟨29, false, (3015767497713/5500000000000)⟩, ⟨678, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked53 : references state52 [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 13, 14, 20, 23, 26, 27, 40, 42, 45, 47, 48, 49, 50, 52, 55, 57, 58, 59, 60, 61, 63, 64, 65, 66, 68, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81] = some kept53 := by decide +kernel

def steps53 : List Step := [⟨.barycentric ⟨(0,4,5), 6, 0,3, false⟩, [25, 20, 42, 44, 5, 13], ⟨36, true, (149671/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 2,1, true⟩, [25, 9, 32, 7, 12, 19, 18], ⟨127, true, (354609/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 1,6, false⟩, [26, 10, 33, 8, 34, 23, 21], ⟨167, true, (104087/1000000)⟩⟩, ⟨.barycentric ⟨(5,6,8), 7, 0,3, false⟩, [26, 31, 12, 4, 16, 2, 13], ⟨37, true, (40169/200000)⟩⟩, ⟨.barycentric ⟨(5,6,8), 7, 2,3, false⟩, [27, 32, 13, 5, 16, 19, 41], ⟨237, true, (134267/1000000)⟩⟩, ⟨.polynomial 39, [44, 7], ⟨35, true, (718139/1000000)⟩⟩, ⟨.polynomial 41, [2, 49, 12], ⟨34, true, (392331/1000000)⟩⟩, ⟨.polynomial 46, [49, 46, 8], ⟨57, true, (324907/1000000)⟩⟩]
def state53 : List Endpoint := [⟨57, true, (324907/1000000)⟩, ⟨34, true, (392331/1000000)⟩, ⟨35, true, (718139/1000000)⟩, ⟨237, true, (134267/1000000)⟩, ⟨37, true, (40169/200000)⟩, ⟨167, true, (104087/1000000)⟩, ⟨127, true, (354609/1000000)⟩, ⟨36, true, (149671/1000000)⟩] ++ kept53
theorem checked53 : replayWithCorners facts clauses kept53 steps53 = some state53 := by
  decide +kernel

def steps54 : List Step := [⟨.polynomial 67, [48, 47, 5], ⟨17, true, (290087/1000000)⟩⟩, ⟨.polynomial 47, [48, 47, 9], ⟨79, true, (40617/125000)⟩⟩, ⟨.polynomial 4, [3, 52, 4, 54, 35], ⟨36, true, (18709/125000)⟩⟩, ⟨.polynomial 15, [3, 42, 1, 44, 15], ⟨579, true, (65891/500000)⟩⟩, ⟨.polynomial 61, [38, 4, 45], ⟨37, false, (114647/250000)⟩⟩, ⟨.polynomial 56, [2, 53, 45], ⟨13, true, (41959/125000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,7, false⟩, [41, 49, 52, 59, 10, 9, 45], ⟨367, true, (11829/100000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 5,7, true⟩, [42, 50, 53, 60, 7, 51, 3], ⟨567, true, (138911/1000000)⟩⟩]
def state54 : List Endpoint := [⟨567, true, (138911/1000000)⟩, ⟨367, true, (11829/100000)⟩, ⟨13, true, (41959/125000)⟩, ⟨37, false, (114647/250000)⟩, ⟨579, true, (65891/500000)⟩, ⟨36, true, (18709/125000)⟩, ⟨79, true, (40617/125000)⟩, ⟨17, true, (290087/1000000)⟩] ++ state53
theorem checked54 : replayWithCorners facts clauses state53 steps54 = some state54 := by
  decide +kernel

def kept55 : List Endpoint := [⟨567, true, (138911/1000000)⟩, ⟨367, true, (11829/100000)⟩, ⟨13, true, (41959/125000)⟩, ⟨37, false, (114647/250000)⟩, ⟨79, true, (40617/125000)⟩, ⟨17, true, (290087/1000000)⟩, ⟨237, true, (134267/1000000)⟩, ⟨127, true, (354609/1000000)⟩, ⟨48, true, (361563/1000000)⟩, ⟨78, true, (142961/1000000)⟩, ⟨123, true, (322329/1000000)⟩, ⟨478, true, (62801/500000)⟩, ⟨68, true, (142271/1000000)⟩, ⟨129, true, (153987/500000)⟩, ⟨147, true, (17703/125000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked55 : references state54 [0, 1, 2, 3, 6, 7, 11, 14, 19, 23, 27, 30, 32, 33, 38, 45, 46, 47, 48, 49, 50, 51, 53, 55, 56, 57, 58, 59, 62, 63] = some kept55 := by decide +kernel

def steps55 : List Step := [⟨.polynomial 39, [23, 1], ⟨35, true, (35907/50000)⟩⟩, ⟨.polynomial 46, [27, 24, 1], ⟨57, true, (324911/1000000)⟩⟩, ⟨.polynomial 15, [0, 19, 6, 21, 5], ⟨579, true, (65893/500000)⟩⟩, ⟨.polynomial 37, [22, 20, 0], ⟨359, true, (158893/500000)⟩⟩]
def state55 : List Endpoint := [⟨359, true, (158893/500000)⟩, ⟨579, true, (65893/500000)⟩, ⟨57, true, (324911/1000000)⟩, ⟨35, true, (35907/50000)⟩] ++ kept55
theorem checked55 : replayWithCorners facts clauses kept55 steps55 = some state55 := by
  decide +kernel

def factor0 : Polynomial := [(1,[2]), (-1,[0, 2]), (1,[0, 4]), ((-35907/50000),[])]
def factor1 : Polynomial := [(1,[2, 5]), (-1,[0, 2]), ((-41959/125000),[])]
def factor2 : Polynomial := [(-1,[11]), (1,[0]), (1,[3, 10]), (-1,[0, 10]), ((-361563/1000000),[])]
def factor3 : Polynomial := [(-1,[4, 11]), (1,[0, 4]), (1,[10]), (-1,[0, 10]), ((-347/500),[])]
def factor4 : Polynomial := [(1,[2, 5]), (-1,[1, 5]), ((-322329/1000000),[])]
def factor5 : Polynomial := [(1,[1, 13]), (1,[5, 12]), (-1,[1, 5]), ((-153987/500000),[])]
def factor6 : Polynomial := [(1,[4, 13]), (-1,[2, 13]), (-1,[12]), (1,[2]), ((-158893/500000),[])]
def factor7 : Polynomial := [(1,[4, 13]), (1,[5, 12]), (-1,[4, 5]), (-1,[12]), ((-93/1000),[])]
def factor8 : Polynomial := [(1,[5, 6]), (-1,[0, 6]), ((-93/1000),[])]
def factor9 : Polynomial := [(-1,[2, 7]), (-1,[5, 6]), (1,[2, 5]), ((-93/1000),[])]
def factor10 : Polynomial := [(-1,[6, 11]), (1,[0, 6]), (1,[7, 10]), (-1,[0, 10]), ((-142271/1000000),[])]
def factor11 : Polynomial := [(1,[2, 9]), (-1,[1, 9]), ((-134267/1000000),[])]
def factor12 : Polynomial := [(1,[8, 11]), (-1,[3, 8]), (-1,[11]), (-1,[9, 10]), (1,[9]), (1,[3, 10]), ((-62801/500000),[])]
def factor13 : Polynomial := [(1,[5, 8]), (-1,[0, 8]), ((-290087/1000000),[])]
def factor14 : Polynomial := [(-1,[9]), (-1,[5, 8]), (1,[5]), (1,[3, 8]), ((-17703/125000),[])]
def factor15 : Polynomial := [(-1,[8, 11]), (1,[0, 8]), (1,[9, 10]), (-1,[0, 10]), ((-142961/1000000),[])]
def factor16 : Polynomial := [(1,[6, 9]), (-1,[3, 6]), (-1,[9]), (-1,[7, 8]), (1,[7]), (1,[3, 8]), ((-93/1000),[])]
def factor17 : Polynomial := [(-1,[6, 13]), (1,[1, 13]), (1,[7, 12]), (-1,[1, 7]), ((-93/1000),[])]
def factor18 : Polynomial := [(1,[4, 9]), (-1,[2, 9]), (-1,[8]), (1,[2]), ((-93/1000),[])]
def factor19 : Polynomial := [(1,[1, 9]), (1,[5, 8]), (-1,[1, 5]), ((-354609/1000000),[])]
def factor20 : Polynomial := [(-1,[9]), (1,[0]), (1,[3, 8]), (-1,[0, 8]), ((-93/1000),[])]
def factor21 : Polynomial := [(1,[5]),(-1,[3])]
def factor22 : Polynomial := [(1,[3]), (-1,[11]), (-1,[2, 3]), (1,[2, 11]), ((-93/1000),[])]
def factor23 : Polynomial := [(1,[3]), (-1,[11]), (-1,[3, 4]), (1,[4, 11]), ((-93/1000),[])]
def factor24 : Polynomial := [(1,[4]), (-1,[12]), (-1,[3, 4]), (1,[3, 12]), ((-93/1000),[])]
def factor25 : Polynomial := [(1,[4]), (-1,[12]), (-1,[4, 5]), (1,[5, 12]), ((-93/1000),[])]
def factor26 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor27 : Polynomial := [(1,[4]),(-1,[3])]
namespace CoordinateRelation28
def rel : Relation := Relation.quad (0,2,3,1) [6] false
end CoordinateRelation28
def factor28 : Polynomial := [(-1,[0, 1]), (1,[2, 5]), ((-449/1000),[])]
def factor29 : Polynomial := [(-1,[0, 1]), (1,[0, 2]), ((-93/1000),[])]
def factor30 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor31 : Polynomial := [(1,[2, 11]), (-1,[1, 11]), ((-93/1000),[])]
def factor32 : Polynomial := [(-1,[11]), (1,[2, 11]), (1,[3, 10]), (-1,[2, 3]), ((-93/1000),[])]
def factor33 : Polynomial := [(1,[2]),(-1,[4])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13, factor14, factor15, factor16, factor17, factor18, factor19, factor20, factor21, factor22, factor23, factor24, factor25, factor26, factor27, factor28, factor29, factor30, factor31, factor32, factor33]
theorem coordinateFactors_hold (p : MixedPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state55, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
  · have he := hb (⟨35, true, (35907/50000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,5) true hs (by decide) (by decide +kernel)
    change (((35907/50000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,5)) at he
    rw [← hsg] at he
    unfold factor0
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨13, true, (41959/125000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,1) true hs (by decide) (by decide +kernel)
    change (((41959/125000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,1)) at he
    rw [← hsg] at he
    unfold factor1
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨48, true, (361563/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,8) false hs (by decide) (by decide +kernel)
    change (((361563/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,8)) at he
    rw [← hsg] at he
    unfold factor2
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨58, true, (347/500)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,5,8) false hs (by decide) (by decide +kernel)
    change (((347/500):ℚ):ℝ) ≤ areaVars W (areaIndex (0,5,8)) at he
    rw [← hsg] at he
    unfold factor3
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨123, true, (322329/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,1) true hs (by decide) (by decide +kernel)
    change (((322329/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,1)) at he
    rw [← hsg] at he
    unfold factor4
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨129, true, (153987/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,1,9) false hs (by decide) (by decide +kernel)
    change (((153987/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,1,9)) at he
    rw [← hsg] at he
    unfold factor5
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨359, true, (158893/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,5,9) true hs (by decide) (by decide +kernel)
    change (((158893/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,5,9)) at he
    rw [← hsg] at he
    unfold factor6
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨159, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,1,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,1,9)) at he
    rw [← hsg] at he
    unfold factor7
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨16, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,6) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,6)) at he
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
  · have he := hb (⟨68, true, (142271/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,6,8) false hs (by decide) (by decide +kernel)
    change (((142271/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,6,8)) at he
    rw [← hsg] at he
    unfold factor10
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨237, true, (134267/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,7) true hs (by decide) (by decide +kernel)
    change (((134267/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,7)) at he
    rw [← hsg] at he
    unfold factor11
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨478, true, (62801/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,7,8) true hs (by decide) (by decide +kernel)
    change (((62801/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,7,8)) at he
    rw [← hsg] at he
    unfold factor12
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨17, true, (290087/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,7) false hs (by decide) (by decide +kernel)
    change (((290087/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,7)) at he
    rw [← hsg] at he
    unfold factor13
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨147, true, (17703/125000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,7) true hs (by decide) (by decide +kernel)
    change (((17703/125000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,7)) at he
    rw [← hsg] at he
    unfold factor14
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨78, true, (142961/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,7,8) false hs (by decide) (by decide +kernel)
    change (((142961/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,7,8)) at he
    rw [← hsg] at he
    unfold factor15
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨467, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,6,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,6,7)) at he
    rw [← hsg] at he
    unfold factor16
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨269, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,6,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,6,9)) at he
    rw [← hsg] at he
    unfold factor17
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨357, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,5,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,5,7)) at he
    rw [← hsg] at he
    unfold factor18
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨127, true, (354609/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,1,7) false hs (by decide) (by decide +kernel)
    change (((354609/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,1,7)) at he
    rw [← hsg] at he
    unfold factor19
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨47, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,7) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,7)) at he
    rw [← hsg] at he
    unfold factor20
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.1
    unfold factor21
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.projected_budgets.2.t4
    unfold factor22
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t5
    unfold factor23
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t6
    unfold factor24
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t7
    unfold factor25
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t1
    unfold factor26
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.contact_order
    unfold factor27
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have hr := quad_cost_clause p.domain hs (0,2,3,1) [6] false (by decide +kernel)
    change Clause.Holds (areaVars W) [(CoordinateRelation28.rel.index facts true).getD []] at hr
    have hel : (CoordinateRelation28.rel.index facts true).getD [] = (CoordinateRelation28.rel.terms.index facts).getD [] := by decide +kernel
    rw [hel] at hr
    have hrel := nonneg_of_index_clause (p := CoordinateRelation28.rel.terms) hs (by decide +kernel) hr
    unfold factor28
    norm_num [CoordinateRelation28.rel,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]
  · have he := hb (⟨23, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,3) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,3)) at he
    rw [← hsg] at he
    unfold factor29
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨12, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,1) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,1)) at he
    rw [← hsg] at he
    unfold factor30
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨238, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,8) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,8)) at he
    rw [← hsg] at he
    unfold factor31
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨348, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,8) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,8)) at he
    rw [← hsg] at he
    unfold factor32
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.2.2
    unfold factor33
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]

def terminalBox : Box := [((61787/500000),(123069/250000)), ((123707/1000000),(508057/1000000)), ((282363/500000),(219073/250000)), ((482509/1000000),(437657/500000)), ((482509/1000000),(219073/250000)), ((529829/1000000),(437657/500000)), ((123707/1000000),(111907/250000)), ((53167/200000),(645617/1000000)), ((429977/1000000),(195823/250000)), ((10661/40000),(174831/250000)), ((11444/15625),1), ((61783/500000),(125443/250000)), ((6521/50000),(279253/500000)), ((352967/500000),1)]

def box0 : Box := [((31/251),(493523/1000000)), ((31/251),(254373/500000)), ((134701/250000),(220/251)), ((481481/1000000),(220/251)), ((23343/55000),(220/251)), ((529671/1000000),(220/251)), ((31/251),(6459/12500)), ((25367/100000),(161721/250000)), ((370523/1000000),(220/251)), ((9669/62500),(736399/1000000)), ((729909/1000000),1), ((31/251),(128733/250000)), ((25939/200000),(558709/1000000)), ((702049/1000000),1)]
def cutGroup0 : List Cut := [⟨0,2,true,(134701/250000)⟩, ⟨1,0,false,(493523/1000000)⟩, ⟨2,3,true,(481481/1000000)⟩, ⟨2,11,false,(128733/250000)⟩, ⟨3,10,true,(729909/1000000)⟩, ⟨4,1,false,(254373/500000)⟩, ⟨5,12,true,(25939/200000)⟩, ⟨6,12,false,(558709/1000000)⟩]
theorem cutCheck0 : refineBox coordinateFactors BoundsRmpppm.Stage1.terminalBox cutGroup0 = some box0 := by
  decide +kernel

def box1 : Box := [((31/251),(493523/1000000)), ((31/251),(254373/500000)), ((134701/250000),(220/251)), ((481481/1000000),(220/251)), ((23343/55000),(220/251)), ((529671/1000000),(875469/1000000)), ((30919/250000),(516299/1000000)), ((16611/62500),(322917/500000)), ((370523/1000000),(841467/1000000)), ((22289/125000),(736399/1000000)), ((729909/1000000),1), ((31/251),(128733/250000)), ((25939/200000),(558709/1000000)), ((70537/100000),1)]
def cutGroup1 : List Cut := [⟨7,5,false,(875469/1000000)⟩, ⟨7,13,true,(70537/100000)⟩, ⟨8,6,true,(30919/250000)⟩, ⟨9,6,false,(516299/1000000)⟩, ⟨9,7,false,(322917/500000)⟩, ⟨10,7,true,(16611/62500)⟩, ⟨11,9,true,(22289/125000)⟩, ⟨12,8,false,(841467/1000000)⟩]
theorem cutCheck1 : refineBox coordinateFactors box0 cutGroup1 = some box1 := by
  decide +kernel

def box2 : Box := [((31/251),(493523/1000000)), ((31/251),(254373/500000)), ((134701/250000),(220/251)), ((481481/1000000),(220/251)), ((23343/55000),(220/251)), ((529671/1000000),(875469/1000000)), ((30919/250000),(224007/500000)), ((16611/62500),(322917/500000)), ((425763/1000000),(156699/200000)), ((131407/500000),(700579/1000000)), ((729909/1000000),1), ((31/251),(128733/250000)), ((25939/200000),(558709/1000000)), ((70537/100000),1)]
def cutGroup2 : List Cut := [⟨13,8,true,(96443/250000)⟩, ⟨14,9,false,(183677/250000)⟩, ⟨15,9,true,(131407/500000)⟩, ⟨16,9,false,(728641/1000000)⟩, ⟨17,6,false,(224007/500000)⟩, ⟨18,8,false,(156699/200000)⟩, ⟨19,8,true,(425763/1000000)⟩, ⟨20,9,false,(700579/1000000)⟩]
theorem cutCheck2 : refineBox coordinateFactors box1 cutGroup2 = some box2 := by
  decide +kernel

def box3 : Box := [((31/251),(493523/1000000)), ((773/6250),(254373/500000)), ((134701/250000),(219081/250000)), ((481481/1000000),(875441/1000000)), ((481481/1000000),(219081/250000)), ((264899/500000),(875441/1000000)), ((30919/250000),(224007/500000)), ((16611/62500),(322917/500000)), ((425763/1000000),(156699/200000)), ((131407/500000),(700579/1000000)), ((729909/1000000),1), ((31/251),(128733/250000)), ((25939/200000),(558709/1000000)), ((70537/100000),1)]
def cutGroup3 : List Cut := [⟨21,3,false,(875469/1000000)⟩, ⟨22,2,false,(219081/250000)⟩, ⟨23,4,false,(219081/250000)⟩, ⟨24,3,false,(875441/1000000)⟩, ⟨25,5,false,(875441/1000000)⟩, ⟨26,1,true,(773/6250)⟩, ⟨27,4,true,(481481/1000000)⟩, ⟨28,5,true,(264899/500000)⟩]
theorem cutCheck3 : refineBox coordinateFactors box2 cutGroup3 = some box3 := by
  decide +kernel

def box4 : Box := [((30891/250000),(123099/250000)), ((12369/100000),(254373/500000)), ((564001/1000000),(219081/250000)), ((482357/1000000),(875441/1000000)), ((481481/1000000),(219081/250000)), ((264899/500000),(875441/1000000)), ((30919/250000),(224007/500000)), ((16611/62500),(322917/500000)), ((425763/1000000),(156699/200000)), ((131407/500000),(700579/1000000)), ((365179/500000),1), ((31/251),(50247/100000)), ((25939/200000),(558709/1000000)), ((70537/100000),1)]
def cutGroup4 : List Cut := [⟨29,0,true,(30891/250000)⟩, ⟨30,1,true,(12369/100000)⟩, ⟨0,2,true,(564001/1000000)⟩, ⟨1,0,false,(123099/250000)⟩, ⟨2,3,true,(482357/1000000)⟩, ⟨2,11,false,(256939/500000)⟩, ⟨3,10,true,(365179/500000)⟩, ⟨3,11,false,(50247/100000)⟩]
theorem cutCheck4 : refineBox coordinateFactors box3 cutGroup4 = some box4 := by
  decide +kernel

def box5 : Box := [((30891/250000),(123099/250000)), ((12369/100000),(254067/500000)), ((564001/1000000),(87631/100000)), ((482357/1000000),(875441/1000000)), ((481481/1000000),(219081/250000)), ((264899/500000),(175067/200000)), ((30919/250000),(224007/500000)), ((16611/62500),(322917/500000)), ((425763/1000000),(156699/200000)), ((131407/500000),(700579/1000000)), ((731773/1000000),1), ((61783/500000),(50247/100000)), ((130329/1000000),(279269/500000)), ((176463/250000),1)]
def cutGroup5 : List Cut := [⟨31,11,true,(61783/500000)⟩, ⟨4,1,false,(254067/500000)⟩, ⟨5,12,true,(130329/1000000)⟩, ⟨32,2,false,(87631/100000)⟩, ⟨32,10,true,(731773/1000000)⟩, ⟨6,12,false,(279269/500000)⟩, ⟨7,5,false,(175067/200000)⟩, ⟨7,13,true,(176463/250000)⟩]
theorem cutCheck5 : refineBox coordinateFactors box4 cutGroup5 = some box5 := by
  decide +kernel

def box6 : Box := [((30891/250000),(123099/250000)), ((12369/100000),(254067/500000)), ((564001/1000000),(87631/100000)), ((482357/1000000),(875441/1000000)), ((481481/1000000),(219081/250000)), ((264899/500000),(175067/200000)), ((123707/1000000),(447677/1000000)), ((53167/200000),(645639/1000000)), ((214903/500000),(19583/25000)), ((10661/40000),(699443/1000000)), ((731773/1000000),1), ((61783/500000),(50247/100000)), ((130329/1000000),(279269/500000)), ((176463/250000),1)]
def cutGroup6 : List Cut := [⟨8,6,true,(123707/1000000)⟩, ⟨9,7,false,(645639/1000000)⟩, ⟨10,7,true,(53167/200000)⟩, ⟨15,9,true,(10661/40000)⟩, ⟨17,6,false,(447677/1000000)⟩, ⟨18,8,false,(19583/25000)⟩, ⟨19,8,true,(214903/500000)⟩, ⟨20,9,false,(699443/1000000)⟩]
theorem cutCheck6 : refineBox coordinateFactors box5 cutGroup6 = some box6 := by
  decide +kernel

def box7 : Box := [((61787/500000),(123099/250000)), ((123707/1000000),(254067/500000)), ((564001/1000000),(219073/250000)), ((482357/1000000),(175067/200000)), ((482357/1000000),(219073/250000)), ((529829/1000000),(175067/200000)), ((123707/1000000),(447677/1000000)), ((53167/200000),(645639/1000000)), ((214903/500000),(19583/25000)), ((10661/40000),(699443/1000000)), ((731773/1000000),1), ((61783/500000),(50247/100000)), ((130329/1000000),(279269/500000)), ((176463/250000),1)]
def cutGroup7 : List Cut := [⟨21,3,false,(175067/200000)⟩, ⟨33,4,false,(87631/100000)⟩, ⟨22,2,false,(219073/250000)⟩, ⟨23,4,false,(219073/250000)⟩, ⟨26,1,true,(123707/1000000)⟩, ⟨27,4,true,(482357/1000000)⟩, ⟨28,5,true,(529829/1000000)⟩, ⟨29,0,true,(61787/500000)⟩]
theorem cutCheck7 : refineBox coordinateFactors box6 cutGroup7 = some box7 := by
  decide +kernel

def box8 : Box := [((61787/500000),(123069/250000)), ((123707/1000000),(508057/1000000)), ((282363/500000),(219073/250000)), ((482509/1000000),(175067/200000)), ((482357/1000000),(219073/250000)), ((529829/1000000),(175067/200000)), ((123707/1000000),(447677/1000000)), ((53167/200000),(645639/1000000)), ((214903/500000),(19583/25000)), ((10661/40000),(699443/1000000)), ((11444/15625),1), ((61783/500000),(125443/250000)), ((6521/50000),(279253/500000)), ((176463/250000),1)]
def cutGroup8 : List Cut := [⟨0,2,true,(282363/500000)⟩, ⟨1,0,false,(123069/250000)⟩, ⟨2,3,true,(482509/1000000)⟩, ⟨3,11,false,(125443/250000)⟩, ⟨4,1,false,(508057/1000000)⟩, ⟨5,12,true,(6521/50000)⟩, ⟨32,10,true,(11444/15625)⟩, ⟨6,12,false,(279253/500000)⟩]
theorem cutCheck8 : refineBox coordinateFactors box7 cutGroup8 = some box8 := by
  decide +kernel

def box9 : Box := [((61787/500000),(123069/250000)), ((123707/1000000),(508057/1000000)), ((282363/500000),(219073/250000)), ((482509/1000000),(437657/500000)), ((482357/1000000),(219073/250000)), ((529829/1000000),(437657/500000)), ((123707/1000000),(111907/250000)), ((53167/200000),(645617/1000000)), ((429977/1000000),(195823/250000)), ((10661/40000),(174831/250000)), ((11444/15625),1), ((61783/500000),(125443/250000)), ((6521/50000),(279253/500000)), ((352967/500000),1)]
def cutGroup9 : List Cut := [⟨7,5,false,(437657/500000)⟩, ⟨7,13,true,(352967/500000)⟩, ⟨9,7,false,(645617/1000000)⟩, ⟨17,6,false,(111907/250000)⟩, ⟨18,8,false,(195823/250000)⟩, ⟨19,8,true,(429977/1000000)⟩, ⟨20,9,false,(174831/250000)⟩, ⟨21,3,false,(437657/500000)⟩]
theorem cutCheck9 : refineBox coordinateFactors box8 cutGroup9 = some box9 := by
  decide +kernel

def cutGroup10 : List Cut := [⟨27,4,true,(482509/1000000)⟩]
theorem cutCheck10 : refineBox coordinateFactors box9 cutGroup10 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : MixedPlacement a h b c e f X) (hbox : BoundsRmpppm.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state55, e.Holds (areaVars W)) :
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
    (hc : Crossings V (X 0) (X 1) 7 3)
    (hbox : BoundsRmpppm.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAEP : OrientHolds true (Bracket.eval W (0,4,6)))
    (hBEQ : OrientHolds true (Bracket.eval W (2,4,7)))
    (hBFP : OrientHolds true (Bracket.eval W (2,5,6)))
    (hBHP : OrientHolds false (Bracket.eval W (2,1,6)))
    (hBPS : OrientHolds false (Bracket.eval W (2,6,9)))
    (hCFQ : OrientHolds true (Bracket.eval W (3,5,7)))
    (hCQS : OrientHolds true (Bracket.eval W (3,7,9))) : terminalBox.Holds (coords a h b c e f X) := by
  have hs := signs_hold p hc hbox hAFP hAEP hBEQ hBFP hBHP hBPS hCFQ hCQS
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
  have hstate12 := replayWithCorners_sound hs hx hr hstate11 checked12
  have hstate13 := replayWithCorners_sound hs hx hr hstate12 checked13
  have hkept14 := retain_endpoints hstate13 retainChecked14
  have hstate14 := replayWithCorners_sound hs hx hr hkept14 checked14
  have hstate15 := replayWithCorners_sound hs hx hr hstate14 checked15
  have hstate16 := replayWithCorners_sound hs hx hr hstate15 checked16
  have hkept17 := retain_endpoints hstate16 retainChecked17
  have hstate17 := replayWithCorners_sound hs hx hr hkept17 checked17
  have hstate18 := replayWithCorners_sound hs hx hr hstate17 checked18
  have hstate19 := replayWithCorners_sound hs hx hr hstate18 checked19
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
  have hkept32 := retain_endpoints hstate31 retainChecked32
  have hstate32 := replayWithCorners_sound hs hx hr hkept32 checked32
  have hstate33 := replayWithCorners_sound hs hx hr hstate32 checked33
  have hstate34 := replayWithCorners_sound hs hx hr hstate33 checked34
  have hstate35 := replayWithCorners_sound hs hx hr hstate34 checked35
  have hstate36 := replayWithCorners_sound hs hx hr hstate35 checked36
  have hstate37 := replayWithCorners_sound hs hx hr hstate36 checked37
  have hkept38 := retain_endpoints hstate37 retainChecked38
  have hstate38 := replayWithCorners_sound hs hx hr hkept38 checked38
  have hstate39 := replayWithCorners_sound hs hx hr hstate38 checked39
  have hstate40 := replayWithCorners_sound hs hx hr hstate39 checked40
  have hstate41 := replayWithCorners_sound hs hx hr hstate40 checked41
  have hstate42 := replayWithCorners_sound hs hx hr hstate41 checked42
  have hkept43 := retain_endpoints hstate42 retainChecked43
  have hstate43 := replayWithCorners_sound hs hx hr hkept43 checked43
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
  have hkept55 := retain_endpoints hstate54 retainChecked55
  have hstate55 := replayWithCorners_sound hs hx hr hkept55 checked55
  exact coordinate_bounds p hbox hs hstate55


end Stage0

namespace Stage1

def facts : List SFact := [Bracket.fact (0,4,7) false, Bracket.fact (2,5,7) false, Bracket.fact (5,0,7) true, Bracket.fact (7,9,4) false, Bracket.fact (6,9,0) true, Bracket.fact (7,8,5) true, Bracket.fact (6,8,1) true, Bracket.fact (6,8,9) true, Bracket.fact (7,2,9) false, Bracket.fact (3,6,9) false, Bracket.fact (2,7,8) false, Bracket.fact (5,6,8) true, Bracket.fact (4,6,9) false, Bracket.fact (3,5,6) true, Bracket.fact (2,6,8) false, Bracket.fact (2,1,7) false, Bracket.fact (2,4,6) true, Bracket.fact (0,7,9) true, Bracket.fact (0,3,7) true, Bracket.fact (0,5,6) false, Bracket.fact (0,4,6) true, Bracket.fact (2,4,7) true, Bracket.fact (2,5,6) true, Bracket.fact (2,1,6) false, Bracket.fact (2,6,9) false, Bracket.fact (3,5,7) true, Bracket.fact (3,7,9) true] ++ base

theorem signs_hold (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 7 3)
    (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAEP : OrientHolds true (Bracket.eval W (0,4,6)))
    (hBEQ : OrientHolds true (Bracket.eval W (2,4,7)))
    (hBFP : OrientHolds true (Bracket.eval W (2,5,6)))
    (hBHP : OrientHolds false (Bracket.eval W (2,1,6)))
    (hBPS : OrientHolds false (Bracket.eval W (2,6,9)))
    (hCFQ : OrientHolds true (Bracket.eval W (3,5,7)))
    (hCQS : OrientHolds true (Bracket.eval W (3,7,9))) : AllHold (SFact.Holds W) facts := by
  have hP := p.lower_in_radial_octagon
  have hQ := p.upper_in_radial_octagon
  let tb0 := Bracket.fact (0,5,6) false :: Bracket.fact (0,4,6) true :: Bracket.fact (2,4,7) true :: Bracket.fact (2,5,6) true :: Bracket.fact (2,1,6) false :: Bracket.fact (2,6,9) false :: Bracket.fact (3,5,7) true :: Bracket.fact (3,7,9) true :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) false hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,6) true hAEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,4,7) true hBEQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,5,6) true hBFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,1,6) false hBHP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,6,9) false hBPS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,5,7) true hCFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,7,9) true hCQS, base_holds p hc⟩⟩⟩⟩⟩⟩⟩⟩
  have hf0 : SFact.Holds W (Bracket.fact (0,3,7) true) := by
    apply Bracket.fact_intro (0,3,7) true
    have hl := p.domain.abs_clearance (a := 0) (b := 3) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 7 false
            [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((-346089059/25000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb1 := (Bracket.fact (0,3,7) true) :: tb0
  have ht1 : AllHold (SFact.Holds W) tb1 :=
    List.forall_mem_cons.mpr ⟨hf0,ht0⟩
  have hf1 : SFact.Holds W (Bracket.fact (0,7,9) true) := by
    apply Bracket.fact_intro (0,7,9) true
    have hl := p.domain.abs_clearance (a := 0) (b := 7) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 7 9 false
            [(-1,[8, 13]), (1,[0, 8]), (1,[9, 12]), (-1,[0, 12])] ((3557921189/50000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb2 := (Bracket.fact (0,7,9) true) :: tb1
  have ht2 : AllHold (SFact.Holds W) tb2 :=
    List.forall_mem_cons.mpr ⟨hf1,ht1⟩
  have hf2 : SFact.Holds W (Bracket.fact (2,4,6) true) := by
    apply Bracket.fact_intro (2,4,6) true
    have hl := p.domain.abs_clearance (a := 2) (b := 4) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 6 false
            [(-1,[7]), (1,[1, 7]), (1,[3, 6]), (-1,[1, 3])] ((50583236539/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb3 := (Bracket.fact (2,4,6) true) :: tb2
  have ht3 : AllHold (SFact.Holds W) tb3 :=
    List.forall_mem_cons.mpr ⟨hf2,ht2⟩
  have hf3 : SFact.Holds W (Bracket.fact (2,1,7) false) := by
    apply Bracket.fact_intro (2,1,7) false
    have hl := p.domain.abs_clearance (a := 2) (b := 1) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 1 7 true
            [(-1,[1, 9]), (-1,[5, 8]), (1,[1, 5])] ((-13413074961/200000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 6 8 true
            [(1,[6, 11]), (-1,[1, 11]), (-1,[7, 10]), (1,[1, 7])] ((718330997/1000000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 6 false
            [(-1,[4, 7]), (1,[2, 7]), (1,[6]), (-1,[2])] ((-64017307111/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb6 := (Bracket.fact (3,5,6) true) :: tb5
  have ht6 : AllHold (SFact.Holds W) tb6 :=
    List.forall_mem_cons.mpr ⟨hf5,ht5⟩
  have hf6 : SFact.Holds W (Bracket.fact (4,6,9) false) := by
    apply Bracket.fact_intro (4,6,9) false
    have hl := p.domain.abs_clearance (a := 4) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 6 9 true
            [(1,[6, 13]), (-1,[3, 6]), (-1,[13]), (-1,[7, 12]), (1,[7]), (1,[3, 12])] ((23508330511/500000000000))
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
            [(-1,[6, 11]), (1,[6]), (1,[4, 11]), (1,[7, 10]), (-1,[4, 7]), (-1,[10])] ((-105941483249/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb8 := (Bracket.fact (5,6,8) true) :: tb7
  have ht8 : AllHold (SFact.Holds W) tb8 :=
    List.forall_mem_cons.mpr ⟨hf7,ht7⟩
  let tb16 := (Bracket.fact (7,9,4) false) :: (Bracket.fact (6,9,0) true) :: (Bracket.fact (7,8,5) true) :: (Bracket.fact (6,8,1) true) :: (Bracket.fact (6,8,9) true) :: (Bracket.fact (7,2,9) false) :: (Bracket.fact (3,6,9) false) :: (Bracket.fact (2,7,8) false) :: tb8
  have ht16 : AllHold (SFact.Holds W) tb16 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨3, .hull 6, .central true, .hull 5, false, false⟩, ⟨6, .hull 4, .central false, .hull 3, false, false⟩, ⟨6, .central true, .hull 3, .hull 4, false, false⟩, ⟨6, .hull 5, .central false, .hull 3, false, true⟩, ⟨7, .hull 4, .central false, .hull 3, false, true⟩, ⟨5, .hull 6, .central true, .hull 5, false, true⟩, ⟨0, .hull 6, .central false, .hull 5, false, true⟩, ⟨4, .central true, .hull 2, .hull 3, false, false⟩]) ht8 (by rfl)
  have hf16 : SFact.Holds W (Bracket.fact (5,0,7) true) := by
    apply Bracket.fact_intro (5,0,7) true
    exact p.entry_cap_outside (k := 5) hc hP hQ
      (p.interior 2).2.1 (p.interior 3).2.2.2 (by decide) (by decide)
  let tb17 := (Bracket.fact (5,0,7) true) :: tb16
  have ht17 : AllHold (SFact.Holds W) tb17 :=
    List.forall_mem_cons.mpr ⟨hf16,ht16⟩
  have hf17 : SFact.Holds W (Bracket.fact (2,5,7) false) := by
    apply Bracket.fact_intro (2,5,7) false
    change sarea (W 2) (W 5) (W 7) < 0
    by_contra! hn
    have hne := p.actual_noncollinear 2 5 7 (by decide) (by decide) (by decide)
    have hp : OrientHolds true (Bracket.eval W (2,5,7)) :=
      lt_of_le_of_ne hn hne.symm
    let ts := (Bracket.fact (2,5,7) true) :: tb17
    have hts : AllHold (SFact.Holds W) ts :=
      List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,5,7) true hp,ht17⟩
    have hl := p.domain.triangle_checked (t := (0,2,5)) (sg := true) (ps := [6, 7]) hts (by decide +kernel)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 5 true
          [(1,[1]), (-1,[0, 1]), (1,[0, 4])] ((34466512643/50000000000))
          (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
          (by decide +kernel) (by decide +kernel) hbox
    norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,sgArea,quadArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hl hu
    nlinarith only [hl,hu]
  let tb18 := (Bracket.fact (2,5,7) false) :: tb17
  have ht18 : AllHold (SFact.Holds W) tb18 :=
    List.forall_mem_cons.mpr ⟨hf17,ht17⟩
  have hf18 : SFact.Holds W (Bracket.fact (0,4,7) false) := by
    have hp : InTriangle (W 6) (W 0) (W 4) (W 5) := ⟨Bracket.read_sound (b := (0,4,6)) (sg := true) ht18 (by decide), Bracket.read_sound (b := (4,5,6)) (sg := true) ht18 (by decide), Bracket.read_sound (b := (5,0,6)) (sg := true) ht18 (by decide)⟩
    have hout : ¬ InTriangle (W 7) (W 0) (W 4) (W 5) := by
      intro hq
      have hc := p.two_triangle_cost (i := 0) (j := 4) (k := 5) (by decide) (by decide) (by decide) hp hq
      have hcap := p.long_triangle_caps.1
      exact (hcap.trans (by norm_num : (69/100:ℝ) < 347/500)).not_ge hc
    have h := negative_of_triangle_outside hout
      (p.actual_noncollinear 0 4 7 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (4,5,7)) (sg := true) ht18 (by decide)) (Bracket.read_sound (b := (5,0,7)) (sg := true) ht18 (by decide))
    apply Bracket.fact_intro (0,4,7) false
    exact h
  let tb19 := (Bracket.fact (0,4,7) false) :: tb18
  have ht19 : AllHold (SFact.Holds W) tb19 :=
    List.forall_mem_cons.mpr ⟨hf18,ht18⟩
  exact ht19

def seeds : List Endpoint := [⟨359, false, (46617/62500)⟩, ⟨135, false, (219073/250000)⟩, ⟨349, false, (203857030521/250000000000)⟩, ⟨134, false, (437657/500000)⟩, ⟨345, false, (253619845569/500000000000)⟩, ⟨129, false, (276107857993/500000000000)⟩, ⟨128, false, (414552119903/500000000000)⟩, ⟨125, false, (83037825079/100000000000)⟩, ⟨249, false, (873053917083/1000000000000)⟩, ⟨124, false, (437657/500000)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (65874818669/100000000000)⟩, ⟨235, false, (150517/200000)⟩, ⟨234, false, (65874818669/100000000000)⟩, ⟨18, false, (37587/50000)⟩, ⟨58, false, (27388531573/31250000000)⟩, ⟨48, false, (187937/250000)⟩, ⟨14, false, (37587/50000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (209255478209/250000000000)⟩, ⟨13, false, (8234296851/12500000000)⟩, ⟨35, false, (219073/250000)⟩, ⟨34, false, (103491141887/125000000000)⟩, ⟨29, false, (133222957981/250000000000)⟩, ⟨25, false, (34466512643/50000000000)⟩, ⟨24, false, (343440568583/500000000000)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨468, true, (279/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨456, true, (24322102917/250000000000)⟩, ⟨145, true, (62343/500000)⟩, ⟨379, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨359, true, (279/1000)⟩, ⟨358, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (246380154431/500000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (3052267891/6250000000)⟩, ⟨345, true, (30927/250000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨129, true, (279/1000)⟩, ⟨127, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨125, true, (156905352429/500000000000)⟩, ⟨248, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨246, true, (279/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨235, true, (279/1000)⟩, ⟨79, true, (279/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (279/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨59, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (279/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨49, true, (279/1000)⟩, ⟨48, true, (279/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨35, true, (347/500)⟩, ⟨34, true, (32627392681/100000000000)⟩, ⟨29, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : MixedPlacement a h b c e f X) (hbox : Stage0.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (3,5,9) true (46617/62500) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 9 true
              [(1,[4, 13]), (-1,[2, 13]), (-1,[12]), (1,[2])] ((46617/62500))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,1) true (219073/250000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 1 true
              [(1,[4, 5]), (-1,[2, 5]), (1,[2])] ((219073/250000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,9) true (203857030521/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 9 true
              [(1,[13]), (-1,[2, 13]), (-1,[3, 12]), (1,[2, 3])] ((203857030521/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,1) true (437657/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 1 true
              [(1,[5]), (-1,[2, 5]), (1,[2, 3])] ((437657/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,5) true (253619845569/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 5 true
              [(1,[]), (-1,[2]), (-1,[3, 4]), (1,[2, 3])] ((253619845569/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,1,9) false (276107857993/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 1 9 false
              [(1,[1, 13]), (1,[5, 12]), (-1,[1, 5])] ((276107857993/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,1,8) false (414552119903/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 1 8 false
              [(1,[1, 11]), (1,[5, 10]), (-1,[1, 5])] ((414552119903/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,1) true (83037825079/100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 5 1 true
              [(1,[4, 5]), (-1,[1, 5]), (1,[1])] ((83037825079/100000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,9) true (873053917083/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 9 true
              [(1,[13]), (-1,[1, 13]), (-1,[3, 12]), (1,[1, 3])] ((873053917083/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,1) true (437657/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 1 true
              [(1,[5]), (-1,[1, 5]), (1,[1, 3])] ((437657/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,5) true (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cap_seed hs (2,3,1) true (65874818669/100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 3 1 true
              [(1,[2, 5]), (-1,[1, 5])] ((65874818669/100000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,5) true (150517/200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 3 5 true
              [(1,[2]), (-1,[1])] ((150517/200000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,4) true (65874818669/100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 3 4 true
              [(1,[2, 3]), (-1,[1, 3])] ((65874818669/100000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,1,8) false (37587/50000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 1 8 false
              [(1,[5, 10]), (-1,[0, 10])] ((37587/50000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,8) false (27388531573/31250000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 5 8 false
              [(-1,[4, 11]), (1,[0, 4]), (1,[10]), (-1,[0, 10])] ((27388531573/31250000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,8) false (187937/250000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 4 8 false
              [(-1,[11]), (1,[0]), (1,[3, 10]), (-1,[0, 10])] ((187937/250000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,1) true (37587/50000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 4 1 true
              [(1,[5]), (-1,[0])] ((37587/50000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,5) true (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cap_seed hs (0,3,9) true (209255478209/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 9 true
              [(1,[2, 13]), (-1,[0, 2]), (1,[0, 12])] ((209255478209/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,1) true (8234296851/12500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 1 true
              [(1,[2, 5]), (-1,[0, 2])] ((8234296851/12500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,5) true (219073/250000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 5 true
              [(1,[2]), (-1,[0, 2]), (1,[0, 4])] ((219073/250000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,4) true (103491141887/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 4 true
              [(1,[2, 3]), (-1,[0, 2]), (1,[0])] ((103491141887/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,9) true (133222957981/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 9 true
              [(1,[1, 13]), (-1,[0, 1]), (1,[0, 12])] ((133222957981/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,5) true (34466512643/50000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 5 true
              [(1,[1]), (-1,[0, 1]), (1,[0, 4])] ((34466512643/50000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,4) true (343440568583/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 4 true
              [(1,[1, 3]), (-1,[0, 1]), (1,[0])] ((343440568583/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cost_seed p.domain hs (6,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (4,5,6) true (24322102917/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 5 6 false
              [(-1,[4, 7]), (1,[3, 4]), (1,[7]), (1,[6]), (-1,[]), (-1,[3, 6])] ((-24322102917/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (4,5,1) true (62343/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 5 1 false
              [(-1,[4, 5]), (1,[3, 4]), (1,[5]), (-1,[])] ((-62343/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,5,1) true (246380154431/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 1 false
              [(-1,[4, 5]), (1,[2, 5]), (-1,[2])] ((-246380154431/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,4,1) true (3052267891/6250000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 1 false
              [(-1,[5]), (1,[2, 5]), (-1,[2, 3])] ((-3052267891/6250000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,4,5) true (30927/250000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 5 false
              [(-1,[]), (1,[2]), (1,[3, 4]), (-1,[2, 3])] ((-30927/250000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,6,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,9) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,7) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,5,1) true (156905352429/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 5 1 false
              [(-1,[4, 5]), (1,[1, 5]), (-1,[1])] ((-156905352429/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,6) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,1) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,1) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,7,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,7) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,8) false [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,7) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,1) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,5) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,3,4) true (32627392681/100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 4 false
              [(-1,[2, 3]), (1,[0, 2]), (-1,[0])] ((-32627392681/100000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def rel : Relation := Relation.fan (0,3,5) 6
def clause : Clause := [[(1,[35]), (-1,[36]), (-1,[356]), (-1,[56])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C0

namespace C1
def rel : Relation := Relation.fan (0,3,5) 7
def clause : Clause := [[(1,[35]), (-1,[37]), (-1,[357]), (-1,[57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.fan (0,4,5) 6
def clause : Clause := [[(1,[45]), (-1,[46]), (-1,[456]), (-1,[56])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.fan (0,5,8) 6
def clause : Clause := [[(1,[58]), (-1,[56]), (-1,[568]), (-1,[68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.fan (2,4,1) 7
def clause : Clause := [[(1,[124]), (-1,[247]), (-1,[147]), (-1,[127])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨0,3,4,5,6⟩
def clause : Clause := [[(-1,[34, 56]), (-1,[35, 46]), (1,[36, 45])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨0,3,5,1,9⟩
def clause : Clause := [[(-1,[35, 19]), (-1,[13, 59]), (1,[39, 15])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨0,4,5,6,8⟩
def clause : Clause := [[(1,[45, 68]), (-1,[46, 58]), (-1,[48, 56])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨2,3,4,1,8⟩
def clause : Clause := [[(1,[234, 128]), (-1,[123, 248]), (-1,[238, 124])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨3,0,2,5,8⟩
def clause : Clause := [[(-1,[23, 358]), (-1,[35, 238]), (1,[38, 235])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨3,2,4,1,8⟩
def clause : Clause := [[(1,[234, 138]), (-1,[123, 348]), (-1,[238, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.plucker ⟨5,0,3,1,9⟩
def clause : Clause := [[(-1,[35, 159]), (-1,[15, 359]), (1,[59, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.plucker ⟨1,2,3,4,6⟩
def clause : Clause := [[(1,[123, 146]), (-1,[124, 136]), (-1,[126, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.plucker ⟨1,2,3,5,6⟩
def clause : Clause := [[(1,[123, 156]), (-1,[125, 136]), (-1,[126, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.plucker ⟨1,2,3,5,9⟩
def clause : Clause := [[(-1,[123, 159]), (1,[125, 139]), (-1,[129, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.plucker ⟨1,2,4,5,9⟩
def clause : Clause := [[(-1,[124, 159]), (1,[125, 149]), (-1,[129, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.plucker ⟨7,0,2,4,1⟩
def clause : Clause := [[(1,[27, 147]), (-1,[47, 127]), (-1,[17, 247])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.plucker ⟨7,0,3,5,9⟩
def clause : Clause := [[(1,[37, 579]), (-1,[57, 379]), (-1,[79, 357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.plucker ⟨8,0,3,4,5⟩
def clause : Clause := [[(-1,[38, 458]), (1,[48, 358]), (-1,[58, 348])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.six 0 4 2 3 1 6
def clause : Clause := [[(-1,[123, 46]), (-1,[136, 24]), (-1,[126, 34]), (1,[236, 14])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.six 2 4 3 1 7 9
def clause : Clause := [[(1,[137, 249]), (-1,[179, 234]), (-1,[379, 124]), (-1,[139, 247])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.six 2 6 0 3 5 9
def clause : Clause := [[(-1,[35, 269]), (-1,[359, 26]), (-1,[59, 236]), (1,[39, 256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.six 3 5 0 4 7 9
def clause : Clause := [[(-1,[47, 359]), (1,[479, 35]), (-1,[79, 345]), (-1,[49, 357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.six 3 5 0 6 7 8
def clause : Clause := [[(-1,[67, 358]), (-1,[678, 35]), (1,[78, 356]), (-1,[68, 357])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.six 3 1 0 4 5 6
def clause : Clause := [[(-1,[45, 136]), (1,[456, 13]), (-1,[56, 134]), (-1,[46, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.six 3 1 0 4 6 9
def clause : Clause := [[(-1,[46, 139]), (1,[469, 13]), (-1,[69, 134]), (-1,[49, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.six 3 1 0 5 6 7
def clause : Clause := [[(-1,[56, 137]), (1,[567, 13]), (-1,[67, 135]), (-1,[57, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.six 3 7 2 4 1 9
def clause : Clause := [[(-1,[124, 379]), (-1,[149, 237]), (-1,[129, 347]), (1,[249, 137])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.six 1 6 0 3 5 8
def clause : Clause := [[(1,[35, 168]), (-1,[358, 16]), (-1,[58, 136]), (-1,[38, 156])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.six 1 6 0 3 5 9
def clause : Clause := [[(-1,[35, 169]), (-1,[359, 16]), (-1,[59, 136]), (1,[39, 156])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.six 6 8 0 3 5 7
def clause : Clause := [[(-1,[35, 678]), (-1,[357, 68]), (-1,[57, 368]), (1,[37, 568])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.affine (0,2,5,6)
def clause : Clause := [[(1,[25]), (-1,[56]), (-1,[26]), (-1,[256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.affine (0,3,4,7)
def clause : Clause := [[(1,[34]), (-1,[47]), (-1,[37]), (-1,[347])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.affine (0,3,1,6)
def clause : Clause := [[(1,[13]), (-1,[16]), (-1,[36]), (-1,[136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.affine (0,4,5,6)
def clause : Clause := [[(1,[45]), (-1,[56]), (-1,[46]), (-1,[456])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.affine (0,4,1,6)
def clause : Clause := [[(1,[14]), (-1,[16]), (-1,[46]), (-1,[146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.affine (0,4,6,9)
def clause : Clause := [[(-1,[46]), (-1,[69]), (1,[49]), (-1,[469])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.affine (0,4,7,8)
def clause : Clause := [[(-1,[47]), (-1,[78]), (1,[48]), (-1,[478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C37

namespace C38
def rel : Relation := Relation.affine (0,5,6,7)
def clause : Clause := [[(-1,[56]), (-1,[67]), (1,[57]), (-1,[567])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C38

namespace C39
def rel : Relation := Relation.affine (2,3,1,6)
def clause : Clause := [[(1,[123]), (-1,[126]), (-1,[236]), (-1,[136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C39

namespace C40
def rel : Relation := Relation.affine (2,5,1,6)
def clause : Clause := [[(1,[125]), (-1,[126]), (-1,[256]), (-1,[156])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C40

namespace C41
def rel : Relation := Relation.affine (3,4,7,9)
def clause : Clause := [[(-1,[347]), (-1,[379]), (1,[349]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C41

namespace C42
def rel : Relation := Relation.affine (3,5,7,9)
def clause : Clause := [[(-1,[357]), (-1,[379]), (1,[359]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C42

namespace C43
def terms : SignedPoly := earSupportTerms (2,4,5,9,1) true (20164/15625)
def clause : Clause := [(terms.index facts).getD []]
end C43

namespace C44
def terms : SignedPoly := [((-10137/20000),[]), (1,[(5,0,3)]), (1,[(0,6,7)]), (1,[(3,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C44

namespace C45
def terms : SignedPoly := [((-10137/20000),[]), (1,[(2,4,1)]), (-1,[(4,6,7)]), (-1,[(1,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C45

namespace C46
def rel : Relation := Relation.fan (0,3,4) 7
def clause : Clause := [[(1,[34]), (-1,[37]), (-1,[347]), (-1,[47])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C46

namespace C47
def rel : Relation := Relation.fan (0,3,1) 6
def clause : Clause := [[(1,[13]), (-1,[36]), (-1,[136]), (-1,[16])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C47

namespace C48
def rel : Relation := Relation.fan (0,4,8) 7
def clause : Clause := [[(1,[48]), (-1,[47]), (-1,[478]), (-1,[78])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C48

namespace C49
def rel : Relation := Relation.fan (0,4,9) 6
def clause : Clause := [[(1,[49]), (-1,[46]), (-1,[469]), (-1,[69])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C49

namespace C50
def rel : Relation := Relation.fan (0,5,7) 6
def clause : Clause := [[(1,[57]), (-1,[56]), (-1,[567]), (-1,[67])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C50

namespace C51
def rel : Relation := Relation.fan (0,7,9) 6
def clause : Clause := [[(1,[79]), (-1,[67]), (-1,[679]), (-1,[69])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C51

namespace C52
def rel : Relation := Relation.fan (2,3,5) 7
def clause : Clause := [[(1,[235]), (-1,[237]), (-1,[357]), (-1,[257])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C52

namespace C53
def rel : Relation := Relation.fan (2,3,1) 6
def clause : Clause := [[(1,[123]), (-1,[236]), (-1,[136]), (-1,[126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C53

namespace C54
def rel : Relation := Relation.fan (2,4,6) 7
def clause : Clause := [[(1,[246]), (-1,[247]), (-1,[467]), (-1,[267])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C54

namespace C55
def rel : Relation := Relation.fan (2,1,9) 6
def clause : Clause := [[(1,[129]), (-1,[126]), (-1,[169]), (-1,[269])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C55

namespace C56
def rel : Relation := Relation.fan (3,5,9) 7
def clause : Clause := [[(1,[359]), (-1,[357]), (-1,[579]), (-1,[379])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C56

namespace C57
def rel : Relation := Relation.fan (4,6,8) 7
def clause : Clause := [[(1,[468]), (-1,[467]), (-1,[678]), (-1,[478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C57

namespace C58
def rel : Relation := Relation.plucker ⟨5,0,3,7,9⟩
def clause : Clause := [[(1,[35, 579]), (-1,[57, 359]), (-1,[59, 357])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C58

namespace C59
def rel : Relation := Relation.six 0 5 3 1 6 8
def clause : Clause := [[(-1,[136, 58]), (1,[168, 35]), (-1,[368, 15]), (-1,[138, 56])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C59

namespace C60
def rel : Relation := Relation.six 3 7 0 4 5 8
def clause : Clause := [[(-1,[45, 378]), (-1,[458, 37]), (1,[58, 347]), (-1,[48, 357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C60

namespace C61
def rel : Relation := Relation.six 3 7 2 5 1 9
def clause : Clause := [[(-1,[125, 379]), (-1,[159, 237]), (-1,[129, 357]), (1,[259, 137])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C61

namespace C62
def rel : Relation := Relation.affine (0,3,5,7)
def clause : Clause := [[(1,[35]), (-1,[57]), (-1,[37]), (-1,[357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C62

namespace C63
def rel : Relation := Relation.plucker ⟨4,0,2,1,7⟩
def clause : Clause := [[(1,[24, 147]), (-1,[14, 247]), (-1,[47, 124])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C63

namespace C64
def rel : Relation := Relation.plucker ⟨5,0,3,7,8⟩
def clause : Clause := [[(1,[35, 578]), (-1,[57, 358]), (-1,[58, 357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C64

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause, C63.clause, C64.clause]
theorem clauses_hold (p : MixedPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel true (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel true (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel true (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel false (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel true (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel true (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel true (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel false (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel false (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel true (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel true (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel true (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel false (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel false (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel false (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel false (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel true (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel true (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel false (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel false (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel false (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel true (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel true (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel false (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel false (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel true (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel false (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel false (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel true (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel false (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel false (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel true (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel true (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel true (by decide) (by decide +kernel)),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel true (by decide) (by decide +kernel)),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel true (by decide) (by decide +kernel)),
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel false (by decide) (by decide +kernel)),
    (by rw [← C37.index_eq]; exact equation_clause hs C37.rel true (by decide) (by decide +kernel)),
    (by rw [← C38.index_eq]; exact equation_clause hs C38.rel true (by decide) (by decide +kernel)),
    (by rw [← C39.index_eq]; exact equation_clause hs C39.rel true (by decide) (by decide +kernel)),
    (by rw [← C40.index_eq]; exact equation_clause hs C40.rel true (by decide) (by decide +kernel)),
    (by rw [← C41.index_eq]; exact equation_clause hs C41.rel false (by decide) (by decide +kernel)),
    (by rw [← C42.index_eq]; exact equation_clause hs C42.rel false (by decide) (by decide +kernel)),
    ear_support_clause hs 2 4 5 9 1 true (66/125) (38/125) (38/125) (20164/15625) (by decide +kernel) (by norm_num)
      (square_floor hs (2,4,5) true (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (2,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (4,5,9) true (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (5,9,1) true (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (5,9,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]))) (by decide +kernel),
    signed_clause hs C44.terms (by
      have hS := p.triangle_spread (i := 5) (j := 0) (k := 2) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 5) (b := 0) (c := 3) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 5) (b := 0) (c := 3) (x := 7) hs (by decide +kernel)) (Or.inl ⟨Bracket.read_sound (b := (6,7,5)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,0)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,3)) (sg := false) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 0)|+|sarea (W 6) (W 7) (W 3)| ≤ sarea (W 5) (W 0) (W 3) at hS
      have hb : sarea (W 6) (W 7) (W 0) < 0 := Bracket.read_sound (b := (6,7,0)) (sg := false) hs (by decide +kernel)
      have hc : sarea (W 6) (W 7) (W 3) < 0 := Bracket.read_sound (b := (6,7,3)) (sg := false) hs (by decide +kernel)
      rw [abs_of_neg hb,abs_of_neg hc] at hS
      norm_num [C44.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 0) (W 6) (W 7),sarea_cycle (W 3) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    signed_clause hs C45.terms (by
      have hS := p.triangle_spread (i := 1) (j := 4) (k := 7) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 2) (b := 4) (c := 1) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 2) (b := 4) (c := 1) (x := 7) hs (by decide +kernel)) (Or.inr ⟨Bracket.read_sound (b := (6,7,2)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,4)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,1)) (sg := true) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 4)|+|sarea (W 6) (W 7) (W 1)| ≤ sarea (W 2) (W 4) (W 1) at hS
      have hb : 0 < sarea (W 6) (W 7) (W 4) := Bracket.read_sound (b := (6,7,4)) (sg := true) hs (by decide +kernel)
      have hc : 0 < sarea (W 6) (W 7) (W 1) := Bracket.read_sound (b := (6,7,1)) (sg := true) hs (by decide +kernel)
      rw [abs_of_pos hb,abs_of_pos hc] at hS
      norm_num [C45.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 4) (W 6) (W 7),sarea_cycle (W 1) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    (by rw [← C46.index_eq]; exact equation_clause hs C46.rel true (by decide) (by decide +kernel)),
    (by rw [← C47.index_eq]; exact equation_clause hs C47.rel true (by decide) (by decide +kernel)),
    (by rw [← C48.index_eq]; exact equation_clause hs C48.rel false (by decide) (by decide +kernel)),
    (by rw [← C49.index_eq]; exact equation_clause hs C49.rel true (by decide) (by decide +kernel)),
    (by rw [← C50.index_eq]; exact equation_clause hs C50.rel false (by decide) (by decide +kernel)),
    (by rw [← C51.index_eq]; exact equation_clause hs C51.rel true (by decide) (by decide +kernel)),
    (by rw [← C52.index_eq]; exact equation_clause hs C52.rel true (by decide) (by decide +kernel)),
    (by rw [← C53.index_eq]; exact equation_clause hs C53.rel true (by decide) (by decide +kernel)),
    (by rw [← C54.index_eq]; exact equation_clause hs C54.rel true (by decide) (by decide +kernel)),
    (by rw [← C55.index_eq]; exact equation_clause hs C55.rel false (by decide) (by decide +kernel)),
    (by rw [← C56.index_eq]; exact equation_clause hs C56.rel true (by decide) (by decide +kernel)),
    (by rw [← C57.index_eq]; exact equation_clause hs C57.rel true (by decide) (by decide +kernel)),
    (by rw [← C58.index_eq]; exact equation_clause hs C58.rel false (by decide) (by decide +kernel)),
    (by rw [← C59.index_eq]; exact equation_clause hs C59.rel true (by decide) (by decide +kernel)),
    (by rw [← C60.index_eq]; exact equation_clause hs C60.rel true (by decide) (by decide +kernel)),
    (by rw [← C61.index_eq]; exact equation_clause hs C61.rel false (by decide) (by decide +kernel)),
    (by rw [← C62.index_eq]; exact equation_clause hs C62.rel true (by decide) (by decide +kernel)),
    (by rw [← C63.index_eq]; exact equation_clause hs C63.rel true (by decide) (by decide +kernel)),
    (by rw [← C64.index_eq]; exact equation_clause hs C64.rel true (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [21, 78, 73], ⟨356, false, (172573/250000)⟩⟩, ⟨.polynomial 1, [22, 73, 43], ⟨37, false, (126073/250000)⟩⟩, ⟨.polynomial 2, [79, 75, 37], ⟨45, true, (35411/125000)⟩⟩, ⟨.polynomial 3, [18, 76, 68], ⟨568, false, (345217/500000)⟩⟩, ⟨.polynomial 4, [13, 60, 55], ⟨147, false, (251657/500000)⟩⟩, ⟨.polynomial 5, [86, 78, 85, 82, 23], ⟨36, true, (27503/200000)⟩⟩, ⟨.polynomial 6, [86, 73, 85, 76, 25], ⟨15, true, (27027/250000)⟩⟩, ⟨.polynomial 7, [84, 78, 82, 80, 25], ⟨68, true, (131143/1000000)⟩⟩]
def state0 : List Endpoint := [⟨68, true, (131143/1000000)⟩, ⟨15, true, (27027/250000)⟩, ⟨36, true, (27503/200000)⟩, ⟨147, false, (251657/500000)⟩, ⟨568, false, (345217/500000)⟩, ⟨45, true, (35411/125000)⟩, ⟨37, false, (126073/250000)⟩, ⟨356, false, (172573/250000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [69, 63, 67, 66, 14], ⟨234, true, (5457/50000)⟩⟩, ⟨.polynomial 9, [94, 50, 89, 68, 21], ⟨38, true, (24313/250000)⟩⟩, ⟨.polynomial 10, [71, 54, 69, 56, 23], ⟨138, true, (108333/1000000)⟩⟩, ⟨.polynomial 11, [91, 40, 4, 51, 12], ⟨59, true, (108073/1000000)⟩⟩, ⟨.polynomial 12, [70, 51, 64, 58, 23], ⟨146, true, (83461/500000)⟩⟩, ⟨.polynomial 13, [67, 52, 65, 56, 24], ⟨156, true, (113869/1000000)⟩⟩, ⟨.polynomial 14, [75, 43, 64, 57, 21], ⟨139, true, (19681/100000)⟩⟩, ⟨.polynomial 15, [73, 44, 65, 51, 22], ⟨149, true, (119619/1000000)⟩⟩]
def state1 : List Endpoint := [⟨149, true, (119619/1000000)⟩, ⟨139, true, (19681/100000)⟩, ⟨156, true, (113869/1000000)⟩, ⟨146, true, (83461/500000)⟩, ⟨59, true, (108073/1000000)⟩, ⟨138, true, (108333/1000000)⟩, ⟨38, true, (24313/250000)⟩, ⟨234, true, (5457/50000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 16, [92, 67, 84, 72, 11], ⟨27, true, (1611/15625)⟩⟩, ⟨.polynomial 17, [89, 54, 80, 59, 15], ⟨579, true, (12863/125000)⟩⟩, ⟨.polynomial 18, [8, 52, 89, 62, 34], ⟨358, true, (97887/1000000)⟩⟩, ⟨.polynomial 19, [80, 96, 58, 103, 71, 100, 36], ⟨236, true, (27349/250000)⟩⟩, ⟨.polynomial 20, [47, 11, 57, 78, 5, 76, 28], ⟨137, true, (106517/1000000)⟩⟩, ⟨.polynomial 21, [101, 69, 61, 104, 9, 1, 40], ⟨256, true, (122233/1000000)⟩⟩, ⟨.polynomial 22, [98, 62, 85, 69, 96, 64, 43], ⟨479, true, (98607/1000000)⟩⟩, ⟨.polynomial 23, [89, 4, 49, 103, 15, 65, 22], ⟨78, true, (24871/200000)⟩⟩]
def state2 : List Endpoint := [⟨78, true, (24871/200000)⟩, ⟨479, true, (98607/1000000)⟩, ⟨256, true, (122233/1000000)⟩, ⟨137, true, (106517/1000000)⟩, ⟨236, true, (27349/250000)⟩, ⟨358, true, (97887/1000000)⟩, ⟨579, true, (12863/125000)⟩, ⟨27, true, (1611/15625)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 24, [21, 63, 97, 70, 101, 67, 44], ⟨456, true, (89253/500000)⟩⟩, ⟨.polynomial 25, [102, 10, 89, 71, 99, 64, 45], ⟨469, true, (136119/1000000)⟩⟩, ⟨.polynomial 26, [99, 5, 92, 69, 98, 65, 46], ⟨567, true, (123993/1000000)⟩⟩, ⟨.polynomial 27, [85, 64, 11, 87, 77, 72, 35], ⟨137, true, (29097/250000)⟩⟩, ⟨.polynomial 28, [9, 97, 99, 67, 18, 14, 49], ⟨168, true, (96679/1000000)⟩⟩, ⟨.polynomial 29, [109, 57, 69, 98, 17, 68, 48], ⟨156, true, (30029/250000)⟩⟩, ⟨.polynomial 30, [110, 56, 72, 22, 102, 68, 26], ⟨37, true, (5949/40000)⟩⟩, ⟨.polynomial 31, [114, 104, 9], ⟨25, true, (308233/1000000)⟩⟩]
def state3 : List Endpoint := [⟨25, true, (308233/1000000)⟩, ⟨37, true, (5949/40000)⟩, ⟨156, true, (30029/250000)⟩, ⟨168, true, (96679/1000000)⟩, ⟨137, true, (29097/250000)⟩, ⟨567, true, (123993/1000000)⟩, ⟨469, true, (136119/1000000)⟩, ⟨456, true, (89253/500000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def kept4 : List Endpoint := [⟨25, true, (308233/1000000)⟩, ⟨37, true, (5949/40000)⟩, ⟨156, true, (30029/250000)⟩, ⟨168, true, (96679/1000000)⟩, ⟨137, true, (29097/250000)⟩, ⟨567, true, (123993/1000000)⟩, ⟨469, true, (136119/1000000)⟩, ⟨456, true, (89253/500000)⟩, ⟨78, true, (24871/200000)⟩, ⟨479, true, (98607/1000000)⟩, ⟨256, true, (122233/1000000)⟩, ⟨236, true, (27349/250000)⟩, ⟨358, true, (97887/1000000)⟩, ⟨579, true, (12863/125000)⟩, ⟨27, true, (1611/15625)⟩, ⟨149, true, (119619/1000000)⟩, ⟨139, true, (19681/100000)⟩, ⟨146, true, (83461/500000)⟩, ⟨59, true, (108073/1000000)⟩, ⟨138, true, (108333/1000000)⟩, ⟨38, true, (24313/250000)⟩, ⟨36, true, (27503/200000)⟩, ⟨359, false, (46617/62500)⟩, ⟨135, false, (219073/250000)⟩, ⟨349, false, (203857030521/250000000000)⟩, ⟨134, false, (437657/500000)⟩, ⟨345, false, (253619845569/500000000000)⟩, ⟨129, false, (276107857993/500000000000)⟩, ⟨125, false, (83037825079/100000000000)⟩, ⟨124, false, (437657/500000)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (65874818669/100000000000)⟩, ⟨235, false, (150517/200000)⟩, ⟨234, false, (65874818669/100000000000)⟩, ⟨18, false, (37587/50000)⟩, ⟨58, false, (27388531573/31250000000)⟩, ⟨48, false, (187937/250000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (209255478209/250000000000)⟩, ⟨13, false, (8234296851/12500000000)⟩, ⟨35, false, (219073/250000)⟩, ⟨34, false, (103491141887/125000000000)⟩, ⟨29, false, (133222957981/250000000000)⟩, ⟨25, false, (34466512643/50000000000)⟩, ⟨24, false, (343440568583/500000000000)⟩, ⟨678, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨468, true, (279/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (62343/500000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (246380154431/500000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (3052267891/6250000000)⟩, ⟨345, true, (30927/250000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨129, true, (279/1000)⟩, ⟨127, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨246, true, (279/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (93/1000)⟩, ⟨235, true, (279/1000)⟩, ⟨79, true, (279/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨29, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked4 : references state3 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 14, 15, 16, 17, 19, 20, 21, 22, 26, 32, 33, 34, 35, 36, 37, 39, 41, 42, 43, 44, 45, 46, 47, 48, 50, 51, 52, 53, 54, 55, 56, 57, 58, 61, 62, 63, 64, 65, 66, 68, 69, 71, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 88, 89, 90, 91, 92, 94, 95, 96, 98, 99, 101, 103, 105, 108, 109, 112, 114, 115, 117] = some kept4 := by decide +kernel

def steps4 : List Step := [⟨.polynomial 32, [1, 80, 58], ⟨34, true, (13389/40000)⟩⟩, ⟨.polynomial 33, [22, 78, 55], ⟨13, true, (64703/200000)⟩⟩, ⟨.polynomial 34, [83, 81, 9], ⟨45, true, (182253/500000)⟩⟩, ⟨.polynomial 35, [84, 80, 20], ⟨14, true, (176461/500000)⟩⟩, ⟨.polynomial 36, [85, 78, 10], ⟨49, true, (322119/1000000)⟩⟩, ⟨.polynomial 37, [85, 13, 52], ⟨48, true, (62071/200000)⟩⟩, ⟨.polynomial 38, [85, 81, 11], ⟨57, true, (309993/1000000)⟩⟩, ⟨.polynomial 39, [18, 72, 61], ⟨123, true, (73849/250000)⟩⟩]
def state4 : List Endpoint := [⟨123, true, (73849/250000)⟩, ⟨57, true, (309993/1000000)⟩, ⟨48, true, (62071/200000)⟩, ⟨49, true, (322119/1000000)⟩, ⟨14, true, (176461/500000)⟩, ⟨45, true, (182253/500000)⟩, ⟨13, true, (64703/200000)⟩, ⟨34, true, (13389/40000)⟩] ++ kept4
theorem checked4 : replayWithCorners facts clauses kept4 steps4 = some state4 := by
  decide +kernel

def steps5 : List Step := [⟨.polynomial 40, [18, 73, 10], ⟨125, true, (335349/1000000)⟩⟩, ⟨.polynomial 41, [67, 62, 18], ⟨349, true, (284607/1000000)⟩⟩, ⟨.polynomial 42, [65, 63, 23], ⟨359, true, (36113/125000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 7, 4,1, false⟩, [55, 78, 91, 25, 7, 80], ⟨147, true, (141747/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 1,9, true⟩, [55, 22, 91, 96, 88, 75, 58], ⟨169, true, (118093/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,7, false⟩, [55, 74, 87, 97, 14, 84, 66], ⟨367, true, (4109/40000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 5,7, true⟩, [56, 75, 88, 98, 7, 80, 27], ⟨567, true, (132597/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 3,1, false⟩, [55, 70, 8, 16, 13, 38], ⟨137, false, (87793/200000)⟩⟩]
def state5 : List Endpoint := [⟨137, false, (87793/200000)⟩, ⟨567, true, (132597/1000000)⟩, ⟨367, true, (4109/40000)⟩, ⟨169, true, (118093/1000000)⟩, ⟨147, true, (141747/1000000)⟩, ⟨359, true, (36113/125000)⟩, ⟨349, true, (284607/1000000)⟩, ⟨125, true, (335349/1000000)⟩] ++ state4
theorem checked5 : replayWithCorners facts clauses state4 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.barycentric ⟨(0,3,5), 7, 5,8, true⟩, [56, 71, 9, 17, 94, 28], ⟨578, true, (108281/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [57, 72, 10, 18, 93, 33, 63], ⟨179, true, (129723/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,9, false⟩, [57, 72, 95, 39, 13, 8, 33], ⟨469, true, (343/2000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,9, false⟩, [58, 73, 96, 40, 92, 72, 1], ⟨679, true, (5077/40000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 0,3, false⟩, [57, 27, 99, 101, 19, 102], ⟨36, true, (69327/500000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 0,8, false⟩, [58, 28, 100, 102, 15, 99], ⟨68, true, (135369/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 2,4, true⟩, [59, 29, 101, 103, 66, 52], ⟨246, false, (298097/500000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 3,4, true⟩, [60, 30, 102, 104, 64, 49], ⟨346, false, (168279/250000)⟩⟩]
def state6 : List Endpoint := [⟨346, false, (168279/250000)⟩, ⟨246, false, (298097/500000)⟩, ⟨68, true, (135369/1000000)⟩, ⟨36, true, (69327/500000)⟩, ⟨679, true, (5077/40000)⟩, ⟨469, true, (343/2000)⟩, ⟨179, true, (129723/1000000)⟩, ⟨578, true, (108281/1000000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.barycentric ⟨(0,4,5), 6, 3,5, true⟩, [61, 31, 103, 105, 64, 84], ⟨356, false, (623401/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 5,8, false⟩, [62, 32, 104, 106, 60, 76], ⟨568, false, (627643/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 2,3, false⟩, [60, 29, 4, 103, 111, 18, 96], ⟨236, true, (64723/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [56, 44, 92, 95, 97, 84, 46], ⟨368, true, (97887/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,8, false⟩, [57, 16, 92, 95, 98, 85, 47], ⟨378, true, (94629/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,6), 7, 1,9, true⟩, [6, 78, 91, 96, 92, 44, 16], ⟨179, true, (14343/100000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,9, false⟩, [55, 18, 34, 88, 19, 80, 76], ⟨579, true, (31181/250000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 2,1, true⟩, [55, 40, 84, 89, 23, 100, 94], ⟨127, true, (328313/1000000)⟩⟩]
def state7 : List Endpoint := [⟨127, true, (328313/1000000)⟩, ⟨579, true, (31181/250000)⟩, ⟨179, true, (14343/100000)⟩, ⟨378, true, (94629/1000000)⟩, ⟨368, true, (97887/1000000)⟩, ⟨236, true, (64723/500000)⟩, ⟨568, false, (627643/1000000)⟩, ⟨356, false, (623401/1000000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def kept8 : List Endpoint := [⟨127, true, (328313/1000000)⟩, ⟨579, true, (31181/250000)⟩, ⟨179, true, (14343/100000)⟩, ⟨378, true, (94629/1000000)⟩, ⟨368, true, (97887/1000000)⟩, ⟨236, true, (64723/500000)⟩, ⟨568, false, (627643/1000000)⟩, ⟨356, false, (623401/1000000)⟩, ⟨346, false, (168279/250000)⟩, ⟨68, true, (135369/1000000)⟩, ⟨36, true, (69327/500000)⟩, ⟨679, true, (5077/40000)⟩, ⟨469, true, (343/2000)⟩, ⟨578, true, (108281/1000000)⟩, ⟨137, false, (87793/200000)⟩, ⟨567, true, (132597/1000000)⟩, ⟨367, true, (4109/40000)⟩, ⟨169, true, (118093/1000000)⟩, ⟨125, true, (335349/1000000)⟩, ⟨45, true, (182253/500000)⟩, ⟨25, true, (308233/1000000)⟩, ⟨479, true, (98607/1000000)⟩, ⟨358, true, (97887/1000000)⟩, ⟨146, true, (83461/500000)⟩, ⟨59, true, (108073/1000000)⟩, ⟨38, true, (24313/250000)⟩, ⟨359, false, (46617/62500)⟩, ⟨135, false, (219073/250000)⟩, ⟨349, false, (203857030521/250000000000)⟩, ⟨129, false, (276107857993/500000000000)⟩, ⟨125, false, (83037825079/100000000000)⟩, ⟨124, false, (437657/500000)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (65874818669/100000000000)⟩, ⟨235, false, (150517/200000)⟩, ⟨234, false, (65874818669/100000000000)⟩, ⟨18, false, (37587/50000)⟩, ⟨58, false, (27388531573/31250000000)⟩, ⟨48, false, (187937/250000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (209255478209/250000000000)⟩, ⟨13, false, (8234296851/12500000000)⟩, ⟨35, false, (219073/250000)⟩, ⟨29, false, (133222957981/250000000000)⟩, ⟨25, false, (34466512643/50000000000)⟩, ⟨24, false, (343440568583/500000000000)⟩, ⟨678, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (279/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (62343/500000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (246380154431/500000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (3052267891/6250000000)⟩, ⟨345, true, (30927/250000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨246, true, (279/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨235, true, (279/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨29, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked8 : references state7 [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 12, 13, 15, 16, 17, 18, 19, 23, 29, 32, 41, 44, 49, 50, 52, 54, 55, 56, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 74, 75, 76, 77, 78, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 97, 98, 99, 100, 101, 102, 104, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117] = some kept8 := by decide +kernel

def steps8 : List Step := [⟨.barycentric ⟨(3,4,9), 7, 2,6, true⟩, [28, 21, 53, 58, 5, 65, 61], ⟨267, true, (5931/50000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 1,6, false⟩, [29, 22, 54, 59, 55, 24, 18], ⟨167, true, (26073/250000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 4,8, true⟩, [9, 17, 18, 57, 59, 53, 50], ⟨478, true, (120747/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 0,2, false⟩, [29, 4, 56, 58, 83, 23, 81], ⟨27, true, (35757/250000)⟩⟩, ⟨.barycentric ⟨(5,6,8), 7, 0,3, false⟩, [10, 50, 17, 19, 81, 14, 29], ⟨37, true, (12051/62500)⟩⟩, ⟨.barycentric ⟨(5,6,8), 7, 0,8, false⟩, [11, 51, 18, 20, 78, 14], ⟨78, true, (63093/500000)⟩⟩, ⟨.barycentric ⟨(5,6,8), 7, 2,3, false⟩, [12, 52, 19, 21, 74, 11, 73], ⟨237, true, (126847/1000000)⟩⟩, ⟨.polynomial 43, [73, 36], ⟨249, true, (39703/100000)⟩⟩]
def state8 : List Endpoint := [⟨249, true, (39703/100000)⟩, ⟨237, true, (126847/1000000)⟩, ⟨78, true, (63093/500000)⟩, ⟨37, true, (12051/62500)⟩, ⟨27, true, (35757/250000)⟩, ⟨478, true, (120747/1000000)⟩, ⟨167, true, (26073/250000)⟩, ⟨267, true, (5931/50000)⟩] ++ kept8
theorem checked8 : replayWithCorners facts clauses kept8 steps8 = some state8 := by
  decide +kernel

def steps9 : List Step := [⟨.polynomial 44, [78, 24], ⟨35, true, (28103/40000)⟩⟩, ⟨.polynomial 45, [58, 7], ⟨124, true, (352071/500000)⟩⟩, ⟨.polynomial 46, [5, 85, 68], ⟨34, true, (5919/15625)⟩⟩, ⟨.polynomial 47, [21, 83, 65], ⟨13, true, (162327/500000)⟩⟩, ⟨.polynomial 48, [87, 6, 9], ⟨48, true, (339933/1000000)⟩⟩, ⟨.polynomial 49, [89, 82, 25], ⟨49, true, (143/400)⟩⟩, ⟨.polynomial 50, [88, 84, 29], ⟨57, true, (318597/1000000)⟩⟩, ⟨.polynomial 51, [85, 84, 26], ⟨79, true, (12517/40000)⟩⟩]
def state9 : List Endpoint := [⟨79, true, (12517/40000)⟩, ⟨57, true, (318597/1000000)⟩, ⟨49, true, (143/400)⟩, ⟨48, true, (339933/1000000)⟩, ⟨13, true, (162327/500000)⟩, ⟨34, true, (5919/15625)⟩, ⟨124, true, (352071/500000)⟩, ⟨35, true, (28103/40000)⟩] ++ state8
theorem checked9 : replayWithCorners facts clauses state8 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.polynomial 52, [9, 79, 71], ⟨235, true, (312847/1000000)⟩⟩, ⟨.polynomial 53, [22, 79, 71], ⟨123, true, (157723/500000)⟩⟩, ⟨.polynomial 54, [82, 17, 67], ⟨246, true, (15231/50000)⟩⟩, ⟨.polynomial 55, [81, 80, 36], ⟨129, true, (304093/1000000)⟩⟩, ⟨.polynomial 56, [75, 73, 21], ⟨359, true, (77681/250000)⟩⟩, ⟨.polynomial 57, [70, 18, 67], ⟨468, true, (306747/1000000)⟩⟩, ⟨.polynomial 5, [11, 96, 13, 98, 61], ⟨36, true, (18219/125000)⟩⟩, ⟨.polynomial 6, [14, 94, 11, 47, 63], ⟨15, true, (119979/1000000)⟩⟩]
def state10 : List Endpoint := [⟨15, true, (119979/1000000)⟩, ⟨36, true, (18219/125000)⟩, ⟨468, true, (306747/1000000)⟩, ⟨359, true, (77681/250000)⟩, ⟨129, true, (304093/1000000)⟩, ⟨246, true, (15231/50000)⟩, ⟨123, true, (157723/500000)⟩, ⟨235, true, (312847/1000000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.polynomial 7, [100, 97, 11, 98, 63], ⟨68, true, (34839/250000)⟩⟩, ⟨.polynomial 9, [105, 47, 16, 92, 59], ⟨38, true, (24729/250000)⟩⟩, ⟨.polynomial 10, [8, 83, 93, 85, 61], ⟨138, true, (113479/1000000)⟩⟩, ⟨.polynomial 11, [18, 74, 3, 6, 54], ⟨59, true, (58553/500000)⟩⟩, ⟨.polynomial 58, [13, 7, 0, 83, 70], ⟨579, true, (125399/1000000)⟩⟩, ⟨.polynomial 12, [19, 83, 91, 88, 62], ⟨146, true, (84177/500000)⟩⟩, ⟨.polynomial 15, [20, 77, 10, 82, 60], ⟨149, true, (124523/1000000)⟩⟩, ⟨.polynomial 18, [5, 82, 104, 88, 69], ⟨358, true, (24523/250000)⟩⟩]
def state11 : List Endpoint := [⟨358, true, (24523/250000)⟩, ⟨149, true, (124523/1000000)⟩, ⟨146, true, (84177/500000)⟩, ⟨579, true, (125399/1000000)⟩, ⟨59, true, (58553/500000)⟩, ⟨138, true, (113479/1000000)⟩, ⟨38, true, (24729/250000)⟩, ⟨68, true, (34839/250000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.polynomial 59, [86, 105, 36, 8, 5, 106, 74], ⟨168, true, (99099/1000000)⟩⟩, ⟨.polynomial 21, [24, 94, 12, 112, 5, 38, 73], ⟨256, true, (16337/125000)⟩⟩, ⟨.polynomial 22, [109, 13, 18, 94, 20, 89, 76], ⟨479, true, (57547/500000)⟩⟩, ⟨.polynomial 23, [105, 3, 81, 26, 10, 90, 42], ⟨78, true, (70117/500000)⟩⟩, ⟨.polynomial 24, [55, 90, 110, 95, 112, 92, 77], ⟨456, true, (47493/250000)⟩⟩, ⟨.polynomial 60, [56, 40, 88, 32, 24, 92, 74], ⟨347, true, (47943/500000)⟩⟩, ⟨.polynomial 61, [56, 91, 85, 31, 18, 93, 52], ⟨259, true, (162347/1000000)⟩⟩, ⟨.polynomial 29, [30, 56, 18, 111, 11, 93, 79], ⟨156, true, (146659/1000000)⟩⟩]
def state12 : List Endpoint := [⟨156, true, (146659/1000000)⟩, ⟨259, true, (162347/1000000)⟩, ⟨347, true, (47943/500000)⟩, ⟨456, true, (47493/250000)⟩, ⟨78, true, (70117/500000)⟩, ⟨479, true, (57547/500000)⟩, ⟨256, true, (16337/125000)⟩, ⟨168, true, (99099/1000000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def kept13 : List Endpoint := [⟨156, true, (146659/1000000)⟩, ⟨259, true, (162347/1000000)⟩, ⟨347, true, (47943/500000)⟩, ⟨456, true, (47493/250000)⟩, ⟨78, true, (70117/500000)⟩, ⟨479, true, (57547/500000)⟩, ⟨256, true, (16337/125000)⟩, ⟨168, true, (99099/1000000)⟩, ⟨358, true, (24523/250000)⟩, ⟨149, true, (124523/1000000)⟩, ⟨146, true, (84177/500000)⟩, ⟨579, true, (125399/1000000)⟩, ⟨59, true, (58553/500000)⟩, ⟨138, true, (113479/1000000)⟩, ⟨38, true, (24729/250000)⟩, ⟨36, true, (18219/125000)⟩, ⟨468, true, (306747/1000000)⟩, ⟨129, true, (304093/1000000)⟩, ⟨246, true, (15231/50000)⟩, ⟨123, true, (157723/500000)⟩, ⟨235, true, (312847/1000000)⟩, ⟨79, true, (12517/40000)⟩, ⟨57, true, (318597/1000000)⟩, ⟨124, true, (352071/500000)⟩, ⟨35, true, (28103/40000)⟩, ⟨249, true, (39703/100000)⟩, ⟨237, true, (126847/1000000)⟩, ⟨37, true, (12051/62500)⟩, ⟨27, true, (35757/250000)⟩, ⟨478, true, (120747/1000000)⟩, ⟨267, true, (5931/50000)⟩, ⟨127, true, (328313/1000000)⟩, ⟨179, true, (14343/100000)⟩, ⟨568, false, (627643/1000000)⟩, ⟨356, false, (623401/1000000)⟩, ⟨346, false, (168279/250000)⟩, ⟨359, false, (46617/62500)⟩, ⟨135, false, (219073/250000)⟩, ⟨349, false, (203857030521/250000000000)⟩, ⟨129, false, (276107857993/500000000000)⟩, ⟨125, false, (83037825079/100000000000)⟩, ⟨124, false, (437657/500000)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (65874818669/100000000000)⟩, ⟨235, false, (150517/200000)⟩, ⟨234, false, (65874818669/100000000000)⟩, ⟨18, false, (37587/50000)⟩, ⟨58, false, (27388531573/31250000000)⟩, ⟨48, false, (187937/250000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (209255478209/250000000000)⟩, ⟨13, false, (8234296851/12500000000)⟩, ⟨35, false, (219073/250000)⟩, ⟨29, false, (133222957981/250000000000)⟩, ⟨25, false, (34466512643/50000000000)⟩, ⟨24, false, (343440568583/500000000000)⟩, ⟨678, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (62343/500000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (246380154431/500000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (3052267891/6250000000)⟩, ⟨345, true, (30927/250000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨29, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked13 : references state12 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 17, 18, 20, 21, 22, 23, 24, 25, 30, 31, 32, 33, 35, 36, 37, 39, 40, 42, 46, 47, 48, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 89, 90, 91, 92, 93, 94, 95, 96, 97, 99, 100, 101, 102, 103, 104, 107, 109, 110, 111, 112, 113, 114, 115, 116, 118, 119, 120] = some kept13 := by decide +kernel

def steps13 : List Step := [⟨.polynomial 31, [83, 79, 6], ⟨25, true, (39587/125000)⟩⟩, ⟨.polynomial 32, [28, 81, 3], ⟨34, true, (190851/500000)⟩⟩, ⟨.polynomial 33, [17, 79, 65], ⟨13, true, (41469/125000)⟩⟩, ⟨.polynomial 34, [84, 82, 6], ⟨45, true, (93993/250000)⟩⟩, ⟨.polynomial 35, [85, 81, 14], ⟨14, true, (177177/500000)⟩⟩, ⟨.polynomial 37, [85, 9, 34], ⟨48, true, (353981/1000000)⟩⟩, ⟨.polynomial 40, [12, 76, 6], ⟨125, true, (74071/200000)⟩⟩, ⟨.polynomial 41, [9, 69, 12], ⟨349, true, (15199/50000)⟩⟩]
def state13 : List Endpoint := [⟨349, true, (15199/50000)⟩, ⟨125, true, (74071/200000)⟩, ⟨48, true, (353981/1000000)⟩, ⟨14, true, (177177/500000)⟩, ⟨45, true, (93993/250000)⟩, ⟨13, true, (41469/125000)⟩, ⟨34, true, (190851/500000)⟩, ⟨25, true, (39587/125000)⟩] ++ kept13
theorem checked13 : replayWithCorners facts clauses kept13 steps13 = some state13 := by
  decide +kernel

def steps14 : List Step := [⟨.polynomial 42, [72, 70, 19], ⟨359, true, (311399/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 7, 4,1, false⟩, [64, 81, 89, 37, 4, 32], ⟨147, true, (71657/500000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 1,9, true⟩, [64, 16, 89, 93, 86, 27, 67], ⟨169, true, (121479/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,7, false⟩, [64, 80, 85, 94, 38, 37, 73], ⟨367, true, (58163/500000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 5,7, true⟩, [65, 81, 86, 95, 34, 83, 23], ⟨567, true, (5521/40000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 3,1, false⟩, [65, 77, 35, 40, 10, 50], ⟨137, false, (429487/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 5,8, true⟩, [66, 78, 36, 41, 92, 22], ⟨578, true, (109317/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,9, false⟩, [66, 78, 92, 30, 36, 77, 47], ⟨679, true, (67603/500000)⟩⟩]
def state14 : List Endpoint := [⟨679, true, (67603/500000)⟩, ⟨578, true, (109317/1000000)⟩, ⟨137, false, (429487/1000000)⟩, ⟨567, true, (5521/40000)⟩, ⟨367, true, (58163/500000)⟩, ⟨169, true, (121479/1000000)⟩, ⟨147, true, (71657/500000)⟩, ⟨359, true, (311399/1000000)⟩] ++ state13
theorem checked14 : replayWithCorners facts clauses state13 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.barycentric ⟨(0,4,5), 6, 0,3, false⟩, [65, 19, 95, 97, 14, 40], ⟨36, true, (146141/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 0,8, false⟩, [66, 20, 96, 98, 11, 95], ⟨68, true, (141249/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 2,4, true⟩, [67, 21, 97, 99, 73, 60], ⟨246, false, (298071/500000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 2,3, false⟩, [65, 26, 1, 96, 103, 38, 92], ⟨236, true, (33699/250000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,9, false⟩, [63, 83, 90, 0, 45, 12, 29], ⟨469, true, (188329/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 5,9, false⟩, [64, 84, 91, 1, 22, 12, 78], ⟨569, true, (133623/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,8, false⟩, [63, 12, 53, 94, 95, 88, 35], ⟨378, true, (3807/40000)⟩⟩, ⟨.barycentric ⟨(2,4,6), 7, 1,9, true⟩, [4, 81, 53, 95, 40, 32, 12], ⟨179, true, (150573/1000000)⟩⟩]
def state15 : List Endpoint := [⟨179, true, (150573/1000000)⟩, ⟨378, true, (3807/40000)⟩, ⟨569, true, (133623/1000000)⟩, ⟨469, true, (188329/1000000)⟩, ⟨236, true, (33699/250000)⟩, ⟨246, false, (298071/500000)⟩, ⟨68, true, (141249/1000000)⟩, ⟨36, true, (146141/1000000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.barycentric ⟨(3,4,6), 7, 5,9, false⟩, [59, 82, 12, 26, 15, 83, 2], ⟨579, true, (128961/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 2,1, true⟩, [63, 30, 87, 27, 44, 48, 42], ⟨127, true, (351321/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 2,6, true⟩, [64, 31, 88, 28, 6, 44, 95], ⟨267, true, (61517/500000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 1,6, false⟩, [65, 32, 89, 29, 90, 37, 16], ⟨167, true, (104943/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 4,8, true⟩, [62, 15, 16, 92, 94, 88, 44], ⟨478, true, (124887/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 0,2, false⟩, [65, 4, 91, 93, 113, 28, 111], ⟨27, true, (144083/1000000)⟩⟩, ⟨.barycentric ⟨(5,6,8), 7, 0,3, false⟩, [63, 86, 15, 17, 54, 13, 44], ⟨37, true, (196587/1000000)⟩⟩, ⟨.barycentric ⟨(5,6,8), 7, 2,3, false⟩, [64, 87, 16, 18, 51, 11, 104], ⟨237, true, (26571/200000)⟩⟩]
def state16 : List Endpoint := [⟨237, true, (26571/200000)⟩, ⟨37, true, (196587/1000000)⟩, ⟨27, true, (144083/1000000)⟩, ⟨478, true, (124887/1000000)⟩, ⟨167, true, (104943/1000000)⟩, ⟨267, true, (61517/500000)⟩, ⟨127, true, (351321/1000000)⟩, ⟨579, true, (128961/1000000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def kept17 : List Endpoint := [⟨237, true, (26571/200000)⟩, ⟨37, true, (196587/1000000)⟩, ⟨27, true, (144083/1000000)⟩, ⟨478, true, (124887/1000000)⟩, ⟨167, true, (104943/1000000)⟩, ⟨267, true, (61517/500000)⟩, ⟨127, true, (351321/1000000)⟩, ⟨579, true, (128961/1000000)⟩, ⟨179, true, (150573/1000000)⟩, ⟨378, true, (3807/40000)⟩, ⟨469, true, (188329/1000000)⟩, ⟨236, true, (33699/250000)⟩, ⟨36, true, (146141/1000000)⟩, ⟨679, true, (67603/500000)⟩, ⟨137, false, (429487/1000000)⟩, ⟨567, true, (5521/40000)⟩, ⟨367, true, (58163/500000)⟩, ⟨169, true, (121479/1000000)⟩, ⟨125, true, (74071/200000)⟩, ⟨45, true, (93993/250000)⟩, ⟨156, true, (146659/1000000)⟩, ⟨347, true, (47943/500000)⟩, ⟨78, true, (70117/500000)⟩, ⟨358, true, (24523/250000)⟩, ⟨59, true, (58553/500000)⟩, ⟨124, true, (352071/500000)⟩, ⟨568, false, (627643/1000000)⟩, ⟨356, false, (623401/1000000)⟩, ⟨346, false, (168279/250000)⟩, ⟨359, false, (46617/62500)⟩, ⟨135, false, (219073/250000)⟩, ⟨349, false, (203857030521/250000000000)⟩, ⟨129, false, (276107857993/500000000000)⟩, ⟨125, false, (83037825079/100000000000)⟩, ⟨124, false, (437657/500000)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (65874818669/100000000000)⟩, ⟨235, false, (150517/200000)⟩, ⟨234, false, (65874818669/100000000000)⟩, ⟨18, false, (37587/50000)⟩, ⟨58, false, (27388531573/31250000000)⟩, ⟨48, false, (187937/250000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (209255478209/250000000000)⟩, ⟨13, false, (8234296851/12500000000)⟩, ⟨35, false, (219073/250000)⟩, ⟨29, false, (133222957981/250000000000)⟩, ⟨25, false, (34466512643/50000000000)⟩, ⟨24, false, (343440568583/500000000000)⟩, ⟨678, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (62343/500000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (246380154431/500000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (3052267891/6250000000)⟩, ⟨345, true, (30927/250000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨29, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked17 : references state16 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 15, 16, 18, 19, 20, 21, 25, 28, 32, 34, 36, 40, 44, 55, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116] = some kept17 := by decide +kernel

def steps17 : List Step := [⟨.polynomial 43, [25, 32], ⟨249, true, (25177/62500)⟩⟩, ⟨.polynomial 44, [69, 17], ⟨35, true, (44761/62500)⟩⟩, ⟨.polynomial 45, [53, 6], ⟨124, true, (704793/1000000)⟩⟩, ⟨.polynomial 46, [4, 76, 24], ⟨34, true, (385473/1000000)⟩⟩, ⟨.polynomial 47, [16, 74, 60], ⟨13, true, (332141/1000000)⟩⟩, ⟨.polynomial 48, [78, 27, 8], ⟨48, true, (358121/1000000)⟩⟩, ⟨.polynomial 49, [80, 73, 16], ⟨49, true, (374329/1000000)⟩⟩, ⟨.polynomial 50, [79, 75, 22], ⟨57, true, (12961/40000)⟩⟩]
def state17 : List Endpoint := [⟨57, true, (12961/40000)⟩, ⟨49, true, (374329/1000000)⟩, ⟨48, true, (358121/1000000)⟩, ⟨13, true, (332141/1000000)⟩, ⟨34, true, (385473/1000000)⟩, ⟨124, true, (704793/1000000)⟩, ⟨35, true, (44761/62500)⟩, ⟨249, true, (25177/62500)⟩] ++ kept17
theorem checked17 : replayWithCorners facts clauses kept17 steps17 = some state17 := by
  decide +kernel

def steps18 : List Step := [⟨.polynomial 51, [76, 75, 21], ⟨79, true, (160603/500000)⟩⟩, ⟨.polynomial 52, [9, 73, 66], ⟨235, true, (63771/200000)⟩⟩, ⟨.polynomial 53, [21, 73, 66], ⟨123, true, (80199/250000)⟩⟩, ⟨.polynomial 54, [76, 16, 62], ⟨246, true, (154517/500000)⟩⟩, ⟨.polynomial 55, [75, 74, 29], ⟨129, true, (307479/1000000)⟩⟩, ⟨.polynomial 56, [70, 68, 20], ⟨359, true, (314961/1000000)⟩⟩, ⟨.polynomial 57, [65, 17, 63], ⟨468, true, (310887/1000000)⟩⟩, ⟨.polynomial 5, [11, 87, 13, 89, 57], ⟨36, true, (148483/1000000)⟩⟩]
def state18 : List Endpoint := [⟨36, true, (148483/1000000)⟩, ⟨468, true, (310887/1000000)⟩, ⟨359, true, (314961/1000000)⟩, ⟨129, true, (307479/1000000)⟩, ⟨246, true, (154517/500000)⟩, ⟨123, true, (80199/250000)⟩, ⟨235, true, (63771/200000)⟩, ⟨79, true, (160603/500000)⟩] ++ state17
theorem checked18 : replayWithCorners facts clauses state17 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.polynomial 6, [14, 85, 11, 40, 59], ⟨15, true, (63021/500000)⟩⟩, ⟨.polynomial 7, [91, 88, 11, 89, 59], ⟨68, true, (141807/1000000)⟩⟩, ⟨.polynomial 9, [95, 41, 16, 84, 55], ⟨38, true, (50311/500000)⟩⟩, ⟨.polynomial 10, [8, 78, 85, 79, 57], ⟨138, true, (57117/500000)⟩⟩, ⟨.polynomial 11, [18, 70, 3, 6, 50], ⟨59, true, (121309/1000000)⟩⟩, ⟨.polynomial 58, [13, 7, 0, 78, 66], ⟨579, true, (16167/125000)⟩⟩, ⟨.polynomial 12, [19, 78, 85, 82, 58], ⟨146, true, (33689/200000)⟩⟩, ⟨.polynomial 15, [20, 73, 10, 77, 56], ⟨149, true, (7819/62500)⟩⟩]
def state19 : List Endpoint := [⟨149, true, (7819/62500)⟩, ⟨146, true, (33689/200000)⟩, ⟨579, true, (16167/125000)⟩, ⟨59, true, (121309/1000000)⟩, ⟨138, true, (57117/500000)⟩, ⟨38, true, (50311/500000)⟩, ⟨68, true, (141807/1000000)⟩, ⟨15, true, (63021/500000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.polynomial 18, [5, 77, 95, 83, 65], ⟨358, true, (1536/15625)⟩⟩, ⟨.polynomial 21, [23, 87, 11, 101, 4, 36, 68], ⟨256, true, (134103/1000000)⟩⟩, ⟨.polynomial 22, [99, 12, 17, 87, 19, 83, 71], ⟨479, true, (59249/500000)⟩⟩, ⟨.polynomial 23, [95, 2, 76, 25, 9, 84, 54], ⟨78, true, (7133/50000)⟩⟩, ⟨.polynomial 24, [47, 84, 100, 88, 102, 86, 72], ⟨456, true, (191591/1000000)⟩⟩, ⟨.polynomial 60, [48, 38, 82, 30, 23, 86, 69], ⟨347, true, (99689/1000000)⟩⟩, ⟨.polynomial 61, [48, 85, 80, 30, 17, 87, 44], ⟨259, true, (21943/125000)⟩⟩, ⟨.polynomial 28, [6, 101, 102, 87, 12, 51, 76], ⟨168, true, (50463/500000)⟩⟩]
def state20 : List Endpoint := [⟨168, true, (50463/500000)⟩, ⟨259, true, (21943/125000)⟩, ⟨347, true, (99689/1000000)⟩, ⟨456, true, (191591/1000000)⟩, ⟨78, true, (7133/50000)⟩, ⟨479, true, (59249/500000)⟩, ⟨256, true, (134103/1000000)⟩, ⟨358, true, (1536/15625)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.polynomial 29, [30, 49, 18, 102, 11, 88, 75], ⟨156, true, (152413/1000000)⟩⟩, ⟨.polynomial 31, [109, 105, 7], ⟨25, true, (320103/1000000)⟩⟩, ⟨.polynomial 32, [35, 107, 4], ⟨34, true, (97319/250000)⟩⟩, ⟨.polynomial 62, [80, 27, 92], ⟨37, false, (459267/1000000)⟩⟩, ⟨.polynomial 34, [110, 108, 7], ⟨45, true, (377591/1000000)⟩⟩, ⟨.polynomial 35, [111, 107, 14], ⟨14, true, (70889/200000)⟩⟩, ⟨.polynomial 37, [111, 10, 41], ⟨48, true, (360547/1000000)⟩⟩, ⟨.polynomial 41, [9, 94, 12], ⟨349, true, (311187/1000000)⟩⟩]
def state21 : List Endpoint := [⟨349, true, (311187/1000000)⟩, ⟨48, true, (360547/1000000)⟩, ⟨14, true, (70889/200000)⟩, ⟨45, true, (377591/1000000)⟩, ⟨37, false, (459267/1000000)⟩, ⟨34, true, (97319/250000)⟩, ⟨25, true, (320103/1000000)⟩, ⟨156, true, (152413/1000000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def steps22 : List Step := [⟨.polynomial 42, [97, 95, 18], ⟨359, true, (39417/125000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 7, 4,1, false⟩, [89, 106, 114, 43, 3, 38], ⟨147, true, (28683/200000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 1,9, true⟩, [89, 16, 114, 118, 111, 29, 92], ⟨169, true, (7621/62500)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,7, false⟩, [89, 105, 110, 119, 44, 43, 98], ⟨367, true, (118033/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 5,7, true⟩, [90, 106, 111, 120, 36, 108, 22], ⟨567, true, (139659/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 5,8, true⟩, [90, 102, 37, 46, 116, 20], ⟨578, true, (110003/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,9, false⟩, [90, 102, 116, 30, 37, 101, 54], ⟨679, true, (69097/500000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 0,3, false⟩, [89, 18, 119, 121, 12, 45], ⟨36, true, (29799/200000)⟩⟩]
def state22 : List Endpoint := [⟨36, true, (29799/200000)⟩, ⟨679, true, (69097/500000)⟩, ⟨578, true, (110003/1000000)⟩, ⟨567, true, (139659/1000000)⟩, ⟨367, true, (118033/1000000)⟩, ⟨169, true, (7621/62500)⟩, ⟨147, true, (28683/200000)⟩, ⟨359, true, (39417/125000)⟩] ++ state21
theorem checked22 : replayWithCorners facts clauses state21 steps22 = some state22 := by
  decide +kernel

def kept23 : List Endpoint := [⟨36, true, (29799/200000)⟩, ⟨679, true, (69097/500000)⟩, ⟨578, true, (110003/1000000)⟩, ⟨567, true, (139659/1000000)⟩, ⟨367, true, (118033/1000000)⟩, ⟨169, true, (7621/62500)⟩, ⟨147, true, (28683/200000)⟩, ⟨359, true, (39417/125000)⟩, ⟨349, true, (311187/1000000)⟩, ⟨48, true, (360547/1000000)⟩, ⟨45, true, (377591/1000000)⟩, ⟨37, false, (459267/1000000)⟩, ⟨25, true, (320103/1000000)⟩, ⟨156, true, (152413/1000000)⟩, ⟨168, true, (50463/500000)⟩, ⟨259, true, (21943/125000)⟩, ⟨347, true, (99689/1000000)⟩, ⟨456, true, (191591/1000000)⟩, ⟨78, true, (7133/50000)⟩, ⟨479, true, (59249/500000)⟩, ⟨358, true, (1536/15625)⟩, ⟨149, true, (7819/62500)⟩, ⟨146, true, (33689/200000)⟩, ⟨59, true, (121309/1000000)⟩, ⟨138, true, (57117/500000)⟩, ⟨38, true, (50311/500000)⟩, ⟨468, true, (310887/1000000)⟩, ⟨129, true, (307479/1000000)⟩, ⟨246, true, (154517/500000)⟩, ⟨123, true, (80199/250000)⟩, ⟨235, true, (63771/200000)⟩, ⟨124, true, (704793/1000000)⟩, ⟨35, true, (44761/62500)⟩, ⟨249, true, (25177/62500)⟩, ⟨267, true, (61517/500000)⟩, ⟨127, true, (351321/1000000)⟩, ⟨568, false, (627643/1000000)⟩, ⟨356, false, (623401/1000000)⟩, ⟨346, false, (168279/250000)⟩, ⟨359, false, (46617/62500)⟩, ⟨135, false, (219073/250000)⟩, ⟨349, false, (203857030521/250000000000)⟩, ⟨129, false, (276107857993/500000000000)⟩, ⟨125, false, (83037825079/100000000000)⟩, ⟨124, false, (437657/500000)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (65874818669/100000000000)⟩, ⟨235, false, (150517/200000)⟩, ⟨234, false, (65874818669/100000000000)⟩, ⟨18, false, (37587/50000)⟩, ⟨58, false, (27388531573/31250000000)⟩, ⟨48, false, (187937/250000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (209255478209/250000000000)⟩, ⟨13, false, (8234296851/12500000000)⟩, ⟨35, false, (219073/250000)⟩, ⟨29, false, (133222957981/250000000000)⟩, ⟨25, false, (34466512643/50000000000)⟩, ⟨24, false, (343440568583/500000000000)⟩, ⟨678, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (62343/500000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (246380154431/500000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (3052267891/6250000000)⟩, ⟨345, true, (30927/250000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨29, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked23 : references state22 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 14, 15, 16, 17, 18, 19, 20, 21, 23, 24, 25, 27, 28, 29, 33, 35, 36, 37, 38, 45, 46, 47, 53, 54, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125] = some kept23 := by decide +kernel

def steps23 : List Step := [⟨.barycentric ⟨(0,4,5), 6, 0,8, false⟩, [52, 17, 82, 84, 9, 81], ⟨68, true, (71067/500000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 2,4, true⟩, [53, 18, 83, 85, 59, 46], ⟨246, false, (298067/500000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 2,3, false⟩, [51, 16, 1, 82, 89, 31, 78], ⟨236, true, (13607/100000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,9, false⟩, [49, 69, 76, 0, 36, 11, 24], ⟨469, true, (190583/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 5,9, false⟩, [50, 70, 77, 1, 19, 11, 64], ⟨569, true, (68021/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,8, false⟩, [49, 11, 40, 80, 81, 74, 29], ⟨378, true, (11907/125000)⟩⟩, ⟨.barycentric ⟨(2,4,6), 7, 1,9, true⟩, [4, 67, 40, 81, 33, 27, 11], ⟨179, true, (30307/200000)⟩⟩, ⟨.barycentric ⟨(3,4,6), 7, 5,9, false⟩, [45, 68, 11, 23, 14, 69, 2], ⟨579, true, (130093/1000000)⟩⟩]
def state23 : List Endpoint := [⟨579, true, (130093/1000000)⟩, ⟨179, true, (30307/200000)⟩, ⟨378, true, (11907/125000)⟩, ⟨569, true, (68021/500000)⟩, ⟨469, true, (190583/1000000)⟩, ⟨236, true, (13607/100000)⟩, ⟨246, false, (298067/500000)⟩, ⟨68, true, (71067/500000)⟩] ++ kept23
theorem checked23 : replayWithCorners facts clauses kept23 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.barycentric ⟨(3,4,9), 7, 2,1, true⟩, [49, 27, 73, 24, 37, 39, 35], ⟨127, true, (44341/125000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 2,6, true⟩, [50, 28, 74, 25, 6, 37, 81], ⟨267, true, (123897/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 1,6, false⟩, [51, 29, 75, 26, 76, 32, 15], ⟨167, true, (52571/500000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 4,8, true⟩, [48, 14, 15, 78, 80, 74, 37], ⟨478, true, (1961/15625)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 0,2, false⟩, [51, 4, 77, 79, 99, 24, 97], ⟨27, true, (36127/250000)⟩⟩, ⟨.barycentric ⟨(5,6,8), 7, 0,3, false⟩, [49, 72, 15, 16, 45, 13, 38], ⟨37, true, (50077/250000)⟩⟩, ⟨.barycentric ⟨(5,6,8), 7, 2,3, false⟩, [50, 73, 16, 17, 44, 11, 90], ⟨237, true, (67007/500000)⟩⟩, ⟨.polynomial 43, [46, 57], ⟨249, true, (80641/200000)⟩⟩]
def state24 : List Endpoint := [⟨249, true, (80641/200000)⟩, ⟨237, true, (67007/500000)⟩, ⟨37, true, (50077/250000)⟩, ⟨27, true, (36127/250000)⟩, ⟨478, true, (1961/15625)⟩, ⟨167, true, (52571/500000)⟩, ⟨267, true, (123897/1000000)⟩, ⟨127, true, (44341/125000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.polynomial 44, [94, 20], ⟨35, true, (717883/1000000)⟩⟩, ⟨.polynomial 45, [78, 6], ⟨124, true, (22031/31250)⟩⟩, ⟨.polynomial 46, [4, 101, 34], ⟨34, true, (392997/1000000)⟩⟩, ⟨.polynomial 47, [19, 99, 85], ⟨13, true, (66999/200000)⟩⟩, ⟨.polynomial 48, [103, 38, 8], ⟨48, true, (90291/250000)⟩⟩, ⟨.polynomial 49, [105, 98, 17], ⟨49, true, (376583/1000000)⟩⟩, ⟨.polynomial 50, [104, 100, 25], ⟨57, true, (325659/1000000)⟩⟩, ⟨.polynomial 51, [101, 100, 24], ⟨79, true, (162097/500000)⟩⟩]
def state25 : List Endpoint := [⟨79, true, (162097/500000)⟩, ⟨57, true, (325659/1000000)⟩, ⟨49, true, (376583/1000000)⟩, ⟨48, true, (90291/250000)⟩, ⟨13, true, (66999/200000)⟩, ⟨34, true, (392997/1000000)⟩, ⟨124, true, (22031/31250)⟩, ⟨35, true, (717883/1000000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def kept26 : List Endpoint := [⟨79, true, (162097/500000)⟩, ⟨57, true, (325659/1000000)⟩, ⟨49, true, (376583/1000000)⟩, ⟨48, true, (90291/250000)⟩, ⟨13, true, (66999/200000)⟩, ⟨34, true, (392997/1000000)⟩, ⟨124, true, (22031/31250)⟩, ⟨35, true, (717883/1000000)⟩, ⟨249, true, (80641/200000)⟩, ⟨237, true, (67007/500000)⟩, ⟨37, true, (50077/250000)⟩, ⟨27, true, (36127/250000)⟩, ⟨478, true, (1961/15625)⟩, ⟨267, true, (123897/1000000)⟩, ⟨127, true, (44341/125000)⟩, ⟨579, true, (130093/1000000)⟩, ⟨179, true, (30307/200000)⟩, ⟨378, true, (11907/125000)⟩, ⟨236, true, (13607/100000)⟩, ⟨169, true, (7621/62500)⟩, ⟨45, true, (377591/1000000)⟩, ⟨37, false, (459267/1000000)⟩, ⟨156, true, (152413/1000000)⟩, ⟨358, true, (1536/15625)⟩, ⟨59, true, (121309/1000000)⟩, ⟨568, false, (627643/1000000)⟩, ⟨356, false, (623401/1000000)⟩, ⟨359, false, (46617/62500)⟩, ⟨135, false, (219073/250000)⟩, ⟨349, false, (203857030521/250000000000)⟩, ⟨129, false, (276107857993/500000000000)⟩, ⟨125, false, (83037825079/100000000000)⟩, ⟨124, false, (437657/500000)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (65874818669/100000000000)⟩, ⟨235, false, (150517/200000)⟩, ⟨234, false, (65874818669/100000000000)⟩, ⟨18, false, (37587/50000)⟩, ⟨58, false, (27388531573/31250000000)⟩, ⟨48, false, (187937/250000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (209255478209/250000000000)⟩, ⟨13, false, (8234296851/12500000000)⟩, ⟨35, false, (219073/250000)⟩, ⟨29, false, (133222957981/250000000000)⟩, ⟨25, false, (34466512643/50000000000)⟩, ⟨24, false, (343440568583/500000000000)⟩, ⟨678, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (62343/500000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (246380154431/500000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (3052267891/6250000000)⟩, ⟨345, true, (30927/250000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨29, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked26 : references state25 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15, 16, 17, 18, 21, 29, 34, 35, 37, 44, 47, 60, 61, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111] = some kept26 := by decide +kernel

def steps26 : List Step := [⟨.polynomial 52, [9, 61, 54], ⟨235, true, (160007/500000)⟩⟩, ⟨.polynomial 53, [19, 61, 54], ⟨123, true, (32207/100000)⟩⟩, ⟨.polynomial 54, [64, 15, 51], ⟨246, true, (309897/1000000)⟩⟩, ⟨.polynomial 55, [63, 62, 22], ⟨129, true, (9623/31250)⟩⟩, ⟨.polynomial 56, [58, 56, 19], ⟨359, true, (316093/1000000)⟩⟩, ⟨.polynomial 57, [54, 17, 52], ⟨468, true, (19469/62500)⟩⟩, ⟨.polynomial 5, [11, 75, 13, 77, 46], ⟨36, true, (149727/1000000)⟩⟩, ⟨.polynomial 6, [14, 73, 11, 31, 48], ⟨15, true, (128313/1000000)⟩⟩]
def state26 : List Endpoint := [⟨15, true, (128313/1000000)⟩, ⟨36, true, (149727/1000000)⟩, ⟨468, true, (19469/62500)⟩, ⟨359, true, (316093/1000000)⟩, ⟨129, true, (9623/31250)⟩, ⟨246, true, (309897/1000000)⟩, ⟨123, true, (32207/100000)⟩, ⟨235, true, (160007/500000)⟩] ++ kept26
theorem checked26 : replayWithCorners facts clauses kept26 steps26 = some state26 := by
  decide +kernel

def steps27 : List Step := [⟨.polynomial 7, [79, 76, 11, 77, 48], ⟨68, true, (142217/1000000)⟩⟩, ⟨.polynomial 9, [83, 32, 16, 72, 44], ⟨38, true, (100859/1000000)⟩⟩, ⟨.polynomial 10, [8, 66, 73, 67, 46], ⟨138, true, (57207/500000)⟩⟩, ⟨.polynomial 11, [18, 59, 3, 6, 39], ⟨59, true, (15309/125000)⟩⟩, ⟨.polynomial 12, [18, 65, 72, 69, 46], ⟨146, true, (84237/500000)⟩⟩, ⟨.polynomial 15, [19, 61, 9, 64, 44], ⟨149, true, (25039/200000)⟩⟩, ⟨.polynomial 17, [15, 66, 14, 68, 35], ⟨579, true, (131593/1000000)⟩⟩, ⟨.polynomial 18, [5, 65, 83, 71, 54], ⟨358, true, (98333/1000000)⟩⟩]
def state27 : List Endpoint := [⟨358, true, (98333/1000000)⟩, ⟨579, true, (131593/1000000)⟩, ⟨149, true, (25039/200000)⟩, ⟨146, true, (84237/500000)⟩, ⟨59, true, (15309/125000)⟩, ⟨138, true, (57207/500000)⟩, ⟨38, true, (100859/1000000)⟩, ⟨68, true, (142217/1000000)⟩] ++ state26
theorem checked27 : replayWithCorners facts clauses state26 steps27 = some state27 := by
  decide +kernel

def steps28 : List Step := [⟨.polynomial 21, [23, 75, 11, 89, 4, 34, 57], ⟨256, true, (16849/125000)⟩⟩, ⟨.polynomial 22, [87, 12, 17, 75, 19, 71, 60], ⟨479, true, (1491/12500)⟩⟩, ⟨.polynomial 23, [83, 2, 65, 25, 9, 72, 44], ⟨78, true, (7149/50000)⟩⟩, ⟨.polynomial 24, [39, 72, 88, 76, 90, 74, 61], ⟨456, true, (9591/50000)⟩⟩, ⟨.polynomial 60, [40, 37, 70, 30, 23, 74, 58], ⟨347, true, (100617/1000000)⟩⟩, ⟨.polynomial 28, [5, 88, 89, 74, 11, 43, 64], ⟨168, true, (101631/1000000)⟩⟩, ⟨.polynomial 29, [29, 41, 17, 89, 10, 75, 63], ⟨156, true, (38327/250000)⟩⟩, ⟨.polynomial 31, [96, 92, 6], ⟨25, true, (40099/125000)⟩⟩]
def state28 : List Endpoint := [⟨25, true, (40099/125000)⟩, ⟨156, true, (38327/250000)⟩, ⟨168, true, (101631/1000000)⟩, ⟨347, true, (100617/1000000)⟩, ⟨456, true, (9591/50000)⟩, ⟨78, true, (7149/50000)⟩, ⟨479, true, (1491/12500)⟩, ⟨256, true, (16849/125000)⟩] ++ state27
theorem checked28 : replayWithCorners facts clauses state27 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.polynomial 32, [34, 94, 3], ⟨34, true, (15757/40000)⟩⟩, ⟨.polynomial 62, [68, 26, 79], ⟨37, false, (457633/1000000)⟩⟩, ⟨.polynomial 34, [97, 95, 6], ⟨45, true, (18891/50000)⟩⟩, ⟨.polynomial 35, [98, 94, 14], ⟨14, true, (177237/500000)⟩⟩, ⟨.polynomial 37, [98, 9, 40], ⟨48, true, (90371/250000)⟩⟩, ⟨.polynomial 41, [8, 81, 11], ⟨349, true, (312897/1000000)⟩⟩, ⟨.polynomial 42, [84, 82, 15], ⟨359, true, (317593/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 7, 4,1, false⟩, [77, 93, 101, 42, 3, 37], ⟨147, true, (28689/200000)⟩⟩]
def state29 : List Endpoint := [⟨147, true, (28689/200000)⟩, ⟨359, true, (317593/1000000)⟩, ⟨349, true, (312897/1000000)⟩, ⟨48, true, (90371/250000)⟩, ⟨14, true, (177237/500000)⟩, ⟨45, true, (18891/50000)⟩, ⟨37, false, (457633/1000000)⟩, ⟨34, true, (15757/40000)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.barycentric ⟨(0,2,5), 6, 1,9, true⟩, [77, 15, 101, 105, 98, 28, 80], ⟨169, true, (121997/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,7, false⟩, [77, 92, 97, 106, 43, 42, 85], ⟨367, true, (23777/200000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 5,7, true⟩, [78, 93, 98, 107, 35, 95, 19], ⟨567, true, (70169/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 5,8, true⟩, [78, 89, 36, 45, 103, 19], ⟨578, true, (110197/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,9, false⟩, [78, 89, 103, 29, 36, 88, 52], ⟨679, true, (138943/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 0,3, false⟩, [77, 17, 106, 108, 12, 44], ⟨36, true, (37463/250000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 0,8, false⟩, [78, 18, 107, 109, 9, 106], ⟨68, true, (7113/50000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 2,4, true⟩, [79, 19, 108, 110, 85, 72], ⟨246, false, (596133/1000000)⟩⟩]
def state30 : List Endpoint := [⟨246, false, (596133/1000000)⟩, ⟨68, true, (7113/50000)⟩, ⟨36, true, (37463/250000)⟩, ⟨679, true, (138943/1000000)⟩, ⟨578, true, (110197/1000000)⟩, ⟨567, true, (70169/500000)⟩, ⟨367, true, (23777/200000)⟩, ⟨169, true, (121997/1000000)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

def steps31 : List Step := [⟨.barycentric ⟨(0,8,1), 6, 2,3, false⟩, [77, 18, 1, 107, 114, 38, 103], ⟨236, true, (136349/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,9, false⟩, [75, 94, 101, 0, 49, 11, 27], ⟨469, true, (95471/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,8, false⟩, [74, 10, 56, 104, 105, 98, 31], ⟨378, true, (3811/40000)⟩⟩, ⟨.barycentric ⟨(2,4,6), 7, 1,9, true⟩, [3, 92, 56, 105, 39, 29, 10], ⟨179, true, (151669/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 2,1, true⟩, [73, 26, 96, 23, 42, 50, 40], ⟨127, true, (355287/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 2,6, true⟩, [74, 27, 97, 24, 4, 42, 104], ⟨267, true, (62039/500000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 1,6, false⟩, [75, 28, 98, 25, 99, 33, 13], ⟨167, true, (21037/200000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 4,8, true⟩, [73, 12, 13, 101, 103, 97, 41], ⟨478, true, (31399/250000)⟩⟩]
def state31 : List Endpoint := [⟨478, true, (31399/250000)⟩, ⟨167, true, (21037/200000)⟩, ⟨267, true, (62039/500000)⟩, ⟨127, true, (355287/1000000)⟩, ⟨179, true, (151669/1000000)⟩, ⟨378, true, (3811/40000)⟩, ⟨469, true, (95471/500000)⟩, ⟨236, true, (136349/1000000)⟩] ++ state30
theorem checked31 : replayWithCorners facts clauses state30 steps31 = some state31 := by
  decide +kernel

def kept32 : List Endpoint := [⟨478, true, (31399/250000)⟩, ⟨167, true, (21037/200000)⟩, ⟨267, true, (62039/500000)⟩, ⟨127, true, (355287/1000000)⟩, ⟨179, true, (151669/1000000)⟩, ⟨378, true, (3811/40000)⟩, ⟨469, true, (95471/500000)⟩, ⟨236, true, (136349/1000000)⟩, ⟨246, false, (596133/1000000)⟩, ⟨36, true, (37463/250000)⟩, ⟨679, true, (138943/1000000)⟩, ⟨578, true, (110197/1000000)⟩, ⟨567, true, (70169/500000)⟩, ⟨367, true, (23777/200000)⟩, ⟨169, true, (121997/1000000)⟩, ⟨359, true, (317593/1000000)⟩, ⟨45, true, (18891/50000)⟩, ⟨37, false, (457633/1000000)⟩, ⟨25, true, (40099/125000)⟩, ⟨156, true, (38327/250000)⟩, ⟨347, true, (100617/1000000)⟩, ⟨78, true, (7149/50000)⟩, ⟨358, true, (98333/1000000)⟩, ⟨579, true, (131593/1000000)⟩, ⟨59, true, (15309/125000)⟩, ⟨38, true, (100859/1000000)⟩, ⟨235, true, (160007/500000)⟩, ⟨124, true, (22031/31250)⟩, ⟨35, true, (717883/1000000)⟩, ⟨568, false, (627643/1000000)⟩, ⟨356, false, (623401/1000000)⟩, ⟨359, false, (46617/62500)⟩, ⟨135, false, (219073/250000)⟩, ⟨349, false, (203857030521/250000000000)⟩, ⟨129, false, (276107857993/500000000000)⟩, ⟨125, false, (83037825079/100000000000)⟩, ⟨124, false, (437657/500000)⟩, ⟨123, false, (65874818669/100000000000)⟩, ⟨235, false, (150517/200000)⟩, ⟨234, false, (65874818669/100000000000)⟩, ⟨18, false, (37587/50000)⟩, ⟨58, false, (27388531573/31250000000)⟩, ⟨48, false, (187937/250000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (209255478209/250000000000)⟩, ⟨13, false, (8234296851/12500000000)⟩, ⟨35, false, (219073/250000)⟩, ⟨29, false, (133222957981/250000000000)⟩, ⟨25, false, (34466512643/50000000000)⟩, ⟨24, false, (343440568583/500000000000)⟩, ⟨678, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (62343/500000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (246380154431/500000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (3052267891/6250000000)⟩, ⟨345, true, (30927/250000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨29, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked32 : references state31 [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 12, 13, 14, 15, 17, 21, 22, 24, 25, 27, 29, 32, 33, 36, 38, 47, 54, 55, 73, 74, 75, 76, 77, 78, 79, 80, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122] = some kept32 := by decide +kernel

def steps32 : List Step := [⟨.barycentric ⟨(3,5,9), 7, 0,2, false⟩, [31, 23, 55, 57, 77, 18, 75], ⟨27, true, (72297/500000)⟩⟩, ⟨.barycentric ⟨(5,6,8), 7, 0,3, false⟩, [30, 51, 12, 13, 29, 10, 26], ⟨37, true, (200887/1000000)⟩⟩, ⟨.barycentric ⟨(5,6,8), 7, 2,3, false⟩, [31, 52, 13, 14, 28, 9, 68], ⟨237, true, (16781/125000)⟩⟩, ⟨.polynomial 43, [30, 37], ⟨249, true, (403319/1000000)⟩⟩, ⟨.polynomial 44, [72, 17], ⟨35, true, (143747/200000)⟩⟩, ⟨.polynomial 45, [57, 6], ⟨124, true, (141007/200000)⟩⟩, ⟨.polynomial 46, [4, 79, 26], ⟨34, true, (49313/125000)⟩⟩, ⟨.polynomial 47, [16, 77, 63], ⟨13, true, (83963/250000)⟩⟩]
def state32 : List Endpoint := [⟨13, true, (83963/250000)⟩, ⟨34, true, (49313/125000)⟩, ⟨124, true, (141007/200000)⟩, ⟨35, true, (143747/200000)⟩, ⟨249, true, (403319/1000000)⟩, ⟨237, true, (16781/125000)⟩, ⟨37, true, (200887/1000000)⟩, ⟨27, true, (72297/500000)⟩] ++ kept32
theorem checked32 : replayWithCorners facts clauses kept32 steps32 = some state32 := by
  decide +kernel

def steps33 : List Step := [⟨.polynomial 48, [81, 29, 8], ⟨48, true, (45197/125000)⟩⟩, ⟨.polynomial 49, [83, 76, 15], ⟨49, true, (188471/500000)⟩⟩, ⟨.polynomial 50, [82, 78, 22], ⟨57, true, (163169/500000)⟩⟩, ⟨.polynomial 51, [79, 78, 21], ⟨79, true, (324943/1000000)⟩⟩, ⟨.polynomial 52, [9, 76, 69], ⟨235, true, (40031/125000)⟩⟩, ⟨.polynomial 53, [20, 76, 69], ⟨123, true, (322349/1000000)⟩⟩, ⟨.polynomial 54, [79, 16, 66], ⟨246, true, (155039/500000)⟩⟩, ⟨.polynomial 55, [78, 77, 29], ⟨129, true, (307997/1000000)⟩⟩]
def state33 : List Endpoint := [⟨129, true, (307997/1000000)⟩, ⟨246, true, (155039/500000)⟩, ⟨123, true, (322349/1000000)⟩, ⟨235, true, (40031/125000)⟩, ⟨79, true, (324943/1000000)⟩, ⟨57, true, (163169/500000)⟩, ⟨49, true, (188471/500000)⟩, ⟨48, true, (45197/125000)⟩] ++ state32
theorem checked33 : replayWithCorners facts clauses state32 steps33 = some state33 := by
  decide +kernel

def steps34 : List Step := [⟨.polynomial 57, [68, 16, 66], ⟨468, true, (77899/250000)⟩⟩, ⟨.polynomial 5, [10, 89, 12, 91, 60], ⟨36, true, (30009/200000)⟩⟩, ⟨.polynomial 6, [13, 87, 10, 42, 62], ⟨15, true, (64499/500000)⟩⟩, ⟨.polynomial 7, [93, 90, 10, 91, 62], ⟨68, true, (142273/1000000)⟩⟩, ⟨.polynomial 9, [97, 42, 15, 86, 58], ⟨38, true, (12621/125000)⟩⟩, ⟨.polynomial 10, [7, 80, 87, 81, 60], ⟨138, true, (114453/1000000)⟩⟩, ⟨.polynomial 11, [17, 73, 3, 37, 54], ⟨59, true, (123031/1000000)⟩⟩, ⟨.polynomial 12, [17, 79, 86, 83, 60], ⟨146, true, (1053/6250)⟩⟩]
def state34 : List Endpoint := [⟨146, true, (1053/6250)⟩, ⟨59, true, (123031/1000000)⟩, ⟨138, true, (114453/1000000)⟩, ⟨38, true, (12621/125000)⟩, ⟨68, true, (142273/1000000)⟩, ⟨15, true, (64499/500000)⟩, ⟨36, true, (30009/200000)⟩, ⟨468, true, (77899/250000)⟩] ++ state33
theorem checked34 : replayWithCorners facts clauses state33 steps34 = some state34 := by
  decide +kernel

def steps35 : List Step := [⟨.polynomial 15, [18, 75, 8, 78, 59], ⟨149, true, (125209/1000000)⟩⟩, ⟨.polynomial 17, [14, 80, 13, 82, 42], ⟨579, true, (132353/1000000)⟩⟩, ⟨.polynomial 18, [5, 79, 97, 85, 68], ⟨358, true, (49173/500000)⟩⟩, ⟨.polynomial 21, [22, 89, 42, 103, 4, 34, 71], ⟨256, true, (67593/500000)⟩⟩, ⟨.polynomial 22, [101, 43, 16, 89, 18, 85, 74], ⟨479, true, (119583/1000000)⟩⟩, ⟨.polynomial 23, [97, 2, 79, 24, 9, 86, 59], ⟨78, true, (71559/500000)⟩⟩, ⟨.polynomial 24, [46, 86, 102, 90, 104, 88, 75], ⟨456, true, (47963/250000)⟩⟩, ⟨.polynomial 60, [47, 36, 84, 29, 22, 88, 72], ⟨347, true, (20151/200000)⟩⟩]
def state35 : List Endpoint := [⟨347, true, (20151/200000)⟩, ⟨456, true, (47963/250000)⟩, ⟨78, true, (71559/500000)⟩, ⟨479, true, (119583/1000000)⟩, ⟨256, true, (67593/500000)⟩, ⟨358, true, (49173/500000)⟩, ⟨579, true, (132353/1000000)⟩, ⟨149, true, (125209/1000000)⟩] ++ state34
theorem checked35 : replayWithCorners facts clauses state34 steps35 = some state35 := by
  decide +kernel

def steps36 : List Step := [⟨.polynomial 28, [5, 102, 103, 88, 11, 51, 78], ⟨168, true, (20351/200000)⟩⟩, ⟨.polynomial 29, [28, 47, 48, 103, 10, 89, 77], ⟨156, true, (153713/1000000)⟩⟩, ⟨.polynomial 32, [32, 107, 2], ⟨34, true, (197321/500000)⟩⟩, ⟨.polynomial 62, [81, 24, 92], ⟨37, false, (228477/500000)⟩⟩, ⟨.polynomial 34, [110, 108, 5], ⟨45, true, (94463/250000)⟩⟩, ⟨.polynomial 35, [111, 107, 13], ⟨14, true, (4431/12500)⟩⟩, ⟨.polynomial 37, [111, 8, 38], ⟨48, true, (180857/500000)⟩⟩, ⟨.polynomial 41, [7, 94, 10], ⟨349, true, (156669/500000)⟩⟩]
def state36 : List Endpoint := [⟨349, true, (156669/500000)⟩, ⟨48, true, (180857/500000)⟩, ⟨14, true, (4431/12500)⟩, ⟨45, true, (94463/250000)⟩, ⟨37, false, (228477/500000)⟩, ⟨34, true, (197321/500000)⟩, ⟨156, true, (153713/1000000)⟩, ⟨168, true, (20351/200000)⟩] ++ state35
theorem checked36 : replayWithCorners facts clauses state35 steps36 = some state36 := by
  decide +kernel

def kept37 : List Endpoint := [⟨349, true, (156669/500000)⟩, ⟨48, true, (180857/500000)⟩, ⟨14, true, (4431/12500)⟩, ⟨45, true, (94463/250000)⟩, ⟨37, false, (228477/500000)⟩, ⟨34, true, (197321/500000)⟩, ⟨156, true, (153713/1000000)⟩, ⟨168, true, (20351/200000)⟩, ⟨347, true, (20151/200000)⟩, ⟨456, true, (47963/250000)⟩, ⟨78, true, (71559/500000)⟩, ⟨479, true, (119583/1000000)⟩, ⟨256, true, (67593/500000)⟩, ⟨358, true, (49173/500000)⟩, ⟨579, true, (132353/1000000)⟩, ⟨149, true, (125209/1000000)⟩, ⟨146, true, (1053/6250)⟩, ⟨59, true, (123031/1000000)⟩, ⟨138, true, (114453/1000000)⟩, ⟨38, true, (12621/125000)⟩, ⟨36, true, (30009/200000)⟩, ⟨468, true, (77899/250000)⟩, ⟨129, true, (307997/1000000)⟩, ⟨246, true, (155039/500000)⟩, ⟨123, true, (322349/1000000)⟩, ⟨235, true, (40031/125000)⟩, ⟨79, true, (324943/1000000)⟩, ⟨57, true, (163169/500000)⟩, ⟨124, true, (141007/200000)⟩, ⟨35, true, (143747/200000)⟩, ⟨249, true, (403319/1000000)⟩, ⟨237, true, (16781/125000)⟩, ⟨37, true, (200887/1000000)⟩, ⟨27, true, (72297/500000)⟩, ⟨267, true, (62039/500000)⟩, ⟨127, true, (355287/1000000)⟩, ⟨179, true, (151669/1000000)⟩, ⟨246, false, (596133/1000000)⟩, ⟨568, false, (627643/1000000)⟩, ⟨356, false, (623401/1000000)⟩, ⟨135, false, (219073/250000)⟩, ⟨349, false, (203857030521/250000000000)⟩, ⟨129, false, (276107857993/500000000000)⟩, ⟨125, false, (83037825079/100000000000)⟩, ⟨124, false, (437657/500000)⟩, ⟨123, false, (65874818669/100000000000)⟩, ⟨235, false, (150517/200000)⟩, ⟨234, false, (65874818669/100000000000)⟩, ⟨18, false, (37587/50000)⟩, ⟨58, false, (27388531573/31250000000)⟩, ⟨48, false, (187937/250000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (209255478209/250000000000)⟩, ⟨13, false, (8234296851/12500000000)⟩, ⟨35, false, (219073/250000)⟩, ⟨29, false, (133222957981/250000000000)⟩, ⟨25, false, (34466512643/50000000000)⟩, ⟨24, false, (343440568583/500000000000)⟩, ⟨678, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (62343/500000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (246380154431/500000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (3052267891/6250000000)⟩, ⟨345, true, (30927/250000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked37 : references state36 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 22, 23, 24, 25, 26, 27, 28, 29, 34, 35, 36, 37, 38, 39, 42, 43, 44, 48, 69, 70, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 116, 117] = some kept37 := by decide +kernel

def steps37 : List Step := [⟨.polynomial 42, [65, 63, 14], ⟨359, true, (318353/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 7, 4,1, false⟩, [58, 74, 82, 34, 3, 29], ⟨147, true, (35863/250000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 1,9, true⟩, [58, 14, 82, 85, 79, 24, 61], ⟨169, true, (61003/500000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,7, false⟩, [58, 73, 78, 86, 35, 34, 66], ⟨367, true, (59513/500000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 5,7, true⟩, [59, 74, 79, 87, 31, 76, 18], ⟨567, true, (140589/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 5,8, true⟩, [59, 70, 32, 37, 84, 18], ⟨578, true, (55139/500000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,9, false⟩, [59, 70, 84, 26, 32, 69, 42], ⟨679, true, (34777/250000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 0,3, false⟩, [58, 16, 87, 89, 12, 36], ⟨36, true, (150063/1000000)⟩⟩]
def state37 : List Endpoint := [⟨36, true, (150063/1000000)⟩, ⟨679, true, (34777/250000)⟩, ⟨578, true, (55139/500000)⟩, ⟨567, true, (140589/1000000)⟩, ⟨367, true, (59513/500000)⟩, ⟨169, true, (61003/500000)⟩, ⟨147, true, (35863/250000)⟩, ⟨359, true, (318353/1000000)⟩] ++ kept37
theorem checked37 : replayWithCorners facts clauses kept37 steps37 = some state37 := by
  decide +kernel

def steps38 : List Step := [⟨.barycentric ⟨(0,4,5), 6, 0,8, false⟩, [59, 17, 88, 90, 9, 87], ⟨68, true, (142291/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 2,3, false⟩, [57, 16, 0, 87, 93, 33, 83], ⟨236, true, (136411/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,9, false⟩, [55, 74, 81, 0, 40, 10, 25], ⟨469, true, (191031/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,8, false⟩, [55, 9, 46, 84, 85, 78, 29], ⟨378, true, (95279/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,6), 7, 1,9, true⟩, [49, 72, 46, 85, 34, 27, 9], ⟨179, true, (18961/125000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 2,1, true⟩, [54, 24, 76, 21, 37, 41, 35], ⟨127, true, (44423/125000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 2,6, true⟩, [55, 25, 77, 22, 4, 37, 84], ⟨267, true, (31031/250000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 1,6, false⟩, [56, 26, 78, 23, 79, 31, 12], ⟨167, true, (13149/125000)⟩⟩]
def state38 : List Endpoint := [⟨167, true, (13149/125000)⟩, ⟨267, true, (31031/250000)⟩, ⟨127, true, (44423/125000)⟩, ⟨179, true, (18961/125000)⟩, ⟨378, true, (95279/1000000)⟩, ⟨469, true, (191031/1000000)⟩, ⟨236, true, (136411/1000000)⟩, ⟨68, true, (142291/1000000)⟩] ++ state37
theorem checked38 : replayWithCorners facts clauses state37 steps38 = some state38 := by
  decide +kernel

def steps39 : List Step := [⟨.barycentric ⟨(3,5,6), 7, 4,8, true⟩, [55, 11, 12, 81, 83, 77, 37], ⟨478, true, (12561/100000)⟩⟩, ⟨.barycentric ⟨(5,6,8), 7, 0,3, false⟩, [55, 75, 11, 12, 46, 9, 36], ⟨37, true, (20113/100000)⟩⟩, ⟨.barycentric ⟨(5,6,8), 7, 2,3, false⟩, [56, 76, 12, 13, 43, 8, 92], ⟨237, true, (134299/1000000)⟩⟩, ⟨.polynomial 43, [47, 61], ⟨249, true, (403343/1000000)⟩⟩, ⟨.polynomial 44, [96, 16], ⟨35, true, (179719/250000)⟩⟩, ⟨.polynomial 45, [81, 5], ⟨124, true, (352521/500000)⟩⟩, ⟨.polynomial 46, [4, 103, 30], ⟨34, true, (78977/200000)⟩⟩, ⟨.polynomial 47, [15, 101, 87], ⟨13, true, (336063/1000000)⟩⟩]
def state39 : List Endpoint := [⟨13, true, (336063/1000000)⟩, ⟨34, true, (78977/200000)⟩, ⟨124, true, (352521/500000)⟩, ⟨35, true, (179719/250000)⟩, ⟨249, true, (403343/1000000)⟩, ⟨237, true, (134299/1000000)⟩, ⟨37, true, (20113/100000)⟩, ⟨478, true, (12561/100000)⟩] ++ state38
theorem checked39 : replayWithCorners facts clauses state38 steps39 = some state39 := by
  decide +kernel

def kept40 : List Endpoint := [⟨13, true, (336063/1000000)⟩, ⟨34, true, (78977/200000)⟩, ⟨124, true, (352521/500000)⟩, ⟨35, true, (179719/250000)⟩, ⟨249, true, (403343/1000000)⟩, ⟨237, true, (134299/1000000)⟩, ⟨37, true, (20113/100000)⟩, ⟨478, true, (12561/100000)⟩, ⟨267, true, (31031/250000)⟩, ⟨127, true, (44423/125000)⟩, ⟨179, true, (18961/125000)⟩, ⟨378, true, (95279/1000000)⟩, ⟨469, true, (191031/1000000)⟩, ⟨236, true, (136411/1000000)⟩, ⟨679, true, (34777/250000)⟩, ⟨567, true, (140589/1000000)⟩, ⟨169, true, (61003/500000)⟩, ⟨359, true, (318353/1000000)⟩, ⟨14, true, (4431/12500)⟩, ⟨45, true, (94463/250000)⟩, ⟨37, false, (228477/500000)⟩, ⟨156, true, (153713/1000000)⟩, ⟨78, true, (71559/500000)⟩, ⟨358, true, (49173/500000)⟩, ⟨59, true, (123031/1000000)⟩, ⟨246, false, (596133/1000000)⟩, ⟨568, false, (627643/1000000)⟩, ⟨356, false, (623401/1000000)⟩, ⟨135, false, (219073/250000)⟩, ⟨349, false, (203857030521/250000000000)⟩, ⟨129, false, (276107857993/500000000000)⟩, ⟨125, false, (83037825079/100000000000)⟩, ⟨124, false, (437657/500000)⟩, ⟨123, false, (65874818669/100000000000)⟩, ⟨235, false, (150517/200000)⟩, ⟨234, false, (65874818669/100000000000)⟩, ⟨18, false, (37587/50000)⟩, ⟨58, false, (27388531573/31250000000)⟩, ⟨48, false, (187937/250000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (209255478209/250000000000)⟩, ⟨13, false, (8234296851/12500000000)⟩, ⟨35, false, (219073/250000)⟩, ⟨29, false, (133222957981/250000000000)⟩, ⟨25, false, (34466512643/50000000000)⟩, ⟨24, false, (343440568583/500000000000)⟩, ⟨678, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (62343/500000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (246380154431/500000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (3052267891/6250000000)⟩, ⟨345, true, (30927/250000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked40 : references state39 [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 12, 13, 14, 17, 19, 21, 23, 26, 27, 28, 30, 34, 37, 41, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108] = some kept40 := by decide +kernel

def steps40 : List Step := [⟨.polynomial 48, [69, 22, 7], ⟨48, true, (5652/15625)⟩⟩, ⟨.polynomial 49, [71, 64, 13], ⟨49, true, (377031/1000000)⟩⟩, ⟨.polynomial 50, [70, 66, 17], ⟨57, true, (326589/1000000)⟩⟩, ⟨.polynomial 51, [67, 66, 17], ⟨79, true, (81277/250000)⟩⟩, ⟨.polynomial 52, [9, 64, 57], ⟨235, true, (320299/1000000)⟩⟩, ⟨.polynomial 53, [18, 64, 57], ⟨123, true, (322411/1000000)⟩⟩, ⟨.polynomial 54, [67, 14, 54], ⟨246, true, (77531/250000)⟩⟩, ⟨.polynomial 55, [66, 65, 23], ⟨129, true, (154003/500000)⟩⟩]
def state40 : List Endpoint := [⟨129, true, (154003/500000)⟩, ⟨246, true, (77531/250000)⟩, ⟨123, true, (322411/1000000)⟩, ⟨235, true, (320299/1000000)⟩, ⟨79, true, (81277/250000)⟩, ⟨57, true, (326589/1000000)⟩, ⟨49, true, (377031/1000000)⟩, ⟨48, true, (5652/15625)⟩] ++ kept40
theorem checked40 : replayWithCorners facts clauses kept40 steps40 = some state40 := by
  decide +kernel

def steps41 : List Step := [⟨.polynomial 57, [56, 15, 54], ⟨468, true, (31161/100000)⟩⟩, ⟨.polynomial 5, [10, 77, 12, 79, 48], ⟨36, true, (30023/200000)⟩⟩, ⟨.polynomial 6, [13, 75, 10, 34, 50], ⟨15, true, (129269/1000000)⟩⟩, ⟨.polynomial 7, [81, 78, 10, 79, 50], ⟨68, true, (142293/1000000)⟩⟩, ⟨.polynomial 9, [84, 35, 15, 74, 46], ⟨38, true, (100987/1000000)⟩⟩, ⟨.polynomial 10, [7, 68, 75, 69, 48], ⟨138, true, (57231/500000)⟩⟩, ⟨.polynomial 63, [32, 75, 83, 16, 59], ⟨147, true, (143453/1000000)⟩⟩, ⟨.polynomial 11, [18, 62, 4, 32, 43], ⟨59, true, (15407/125000)⟩⟩]
def state41 : List Endpoint := [⟨59, true, (15407/125000)⟩, ⟨147, true, (143453/1000000)⟩, ⟨138, true, (57231/500000)⟩, ⟨38, true, (100987/1000000)⟩, ⟨68, true, (142293/1000000)⟩, ⟨15, true, (129269/1000000)⟩, ⟨36, true, (30023/200000)⟩, ⟨468, true, (31161/100000)⟩] ++ state40
theorem checked41 : replayWithCorners facts clauses state40 steps41 = some state41 := by
  decide +kernel

def steps42 : List Step := [⟨.polynomial 12, [18, 68, 75, 72, 49], ⟨146, true, (168481/1000000)⟩⟩, ⟨.polynomial 15, [19, 64, 9, 67, 48], ⟨149, true, (125211/1000000)⟩⟩, ⟨.polynomial 17, [15, 69, 14, 71, 38], ⟨579, true, (66317/500000)⟩⟩, ⟨.polynomial 18, [6, 68, 86, 74, 57], ⟨358, true, (98349/1000000)⟩⟩, ⟨.polynomial 21, [23, 78, 37, 91, 4, 33, 60], ⟨256, true, (135331/1000000)⟩⟩, ⟨.polynomial 22, [90, 38, 17, 78, 19, 74, 63], ⟨479, true, (7481/62500)⟩⟩, ⟨.polynomial 23, [86, 2, 68, 25, 10, 75, 49], ⟨78, true, (71571/500000)⟩⟩, ⟨.polynomial 24, [42, 75, 91, 79, 93, 77, 64], ⟨456, true, (191857/1000000)⟩⟩]
def state42 : List Endpoint := [⟨456, true, (191857/1000000)⟩, ⟨78, true, (71571/500000)⟩, ⟨479, true, (7481/62500)⟩, ⟨256, true, (135331/1000000)⟩, ⟨358, true, (98349/1000000)⟩, ⟨579, true, (66317/500000)⟩, ⟨149, true, (125211/1000000)⟩, ⟨146, true, (168481/1000000)⟩] ++ state41
theorem checked42 : replayWithCorners facts clauses state41 steps42 = some state42 := by
  decide +kernel

def steps43 : List Step := [⟨.polynomial 60, [43, 35, 73, 30, 23, 77, 61], ⟨347, true, (100803/1000000)⟩⟩, ⟨.polynomial 28, [5, 91, 92, 77, 12, 46, 67], ⟨168, true, (20361/200000)⟩⟩, ⟨.polynomial 29, [29, 42, 43, 92, 10, 78, 66], ⟨156, true, (153851/1000000)⟩⟩, ⟨.polynomial 32, [33, 96, 2], ⟨34, true, (394933/1000000)⟩⟩, ⟨.polynomial 62, [70, 25, 81], ⟨37, false, (456703/1000000)⟩⟩, ⟨.polynomial 34, [99, 97, 5], ⟨45, true, (377857/1000000)⟩⟩, ⟨.polynomial 37, [99, 7, 37], ⟨48, true, (45219/125000)⟩⟩, ⟨.polynomial 41, [6, 82, 9], ⟨349, true, (313499/1000000)⟩⟩]
def state43 : List Endpoint := [⟨349, true, (313499/1000000)⟩, ⟨48, true, (45219/125000)⟩, ⟨45, true, (377857/1000000)⟩, ⟨37, false, (456703/1000000)⟩, ⟨34, true, (394933/1000000)⟩, ⟨156, true, (153851/1000000)⟩, ⟨168, true, (20361/200000)⟩, ⟨347, true, (100803/1000000)⟩] ++ state42
theorem checked43 : replayWithCorners facts clauses state42 steps43 = some state43 := by
  decide +kernel

def steps44 : List Step := [⟨.polynomial 42, [85, 83, 13], ⟨359, true, (159317/500000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 1,9, true⟩, [77, 12, 101, 104, 98, 25, 80], ⟨169, true, (122007/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,7, false⟩, [77, 92, 97, 105, 40, 39, 85], ⟨367, true, (59539/500000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 5,7, true⟩, [78, 93, 98, 106, 32, 95, 16], ⟨567, true, (70341/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 5,8, true⟩, [78, 89, 33, 42, 103, 16], ⟨578, true, (110307/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,9, false⟩, [78, 89, 103, 27, 33, 88, 47], ⟨679, true, (69571/500000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 0,3, false⟩, [77, 14, 106, 108, 10, 41], ⟨36, true, (75061/500000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 0,8, false⟩, [78, 15, 107, 109, 8, 106], ⟨68, true, (142297/1000000)⟩⟩]
def state44 : List Endpoint := [⟨68, true, (142297/1000000)⟩, ⟨36, true, (75061/500000)⟩, ⟨679, true, (69571/500000)⟩, ⟨578, true, (110307/1000000)⟩, ⟨567, true, (70341/500000)⟩, ⟨367, true, (59539/500000)⟩, ⟨169, true, (122007/1000000)⟩, ⟨359, true, (159317/500000)⟩] ++ state43
theorem checked44 : replayWithCorners facts clauses state43 steps44 = some state44 := by
  decide +kernel

def kept45 : List Endpoint := [⟨68, true, (142297/1000000)⟩, ⟨36, true, (75061/500000)⟩, ⟨679, true, (69571/500000)⟩, ⟨578, true, (110307/1000000)⟩, ⟨567, true, (70341/500000)⟩, ⟨367, true, (59539/500000)⟩, ⟨169, true, (122007/1000000)⟩, ⟨359, true, (159317/500000)⟩, ⟨349, true, (313499/1000000)⟩, ⟨45, true, (377857/1000000)⟩, ⟨37, false, (456703/1000000)⟩, ⟨156, true, (153851/1000000)⟩, ⟨168, true, (20361/200000)⟩, ⟨347, true, (100803/1000000)⟩, ⟨456, true, (191857/1000000)⟩, ⟨78, true, (71571/500000)⟩, ⟨479, true, (7481/62500)⟩, ⟨358, true, (98349/1000000)⟩, ⟨149, true, (125211/1000000)⟩, ⟨146, true, (168481/1000000)⟩, ⟨147, true, (143453/1000000)⟩, ⟨138, true, (57231/500000)⟩, ⟨38, true, (100987/1000000)⟩, ⟨468, true, (31161/100000)⟩, ⟨129, true, (154003/500000)⟩, ⟨246, true, (77531/250000)⟩, ⟨123, true, (322411/1000000)⟩, ⟨235, true, (320299/1000000)⟩, ⟨124, true, (352521/500000)⟩, ⟨35, true, (179719/250000)⟩, ⟨249, true, (403343/1000000)⟩, ⟨267, true, (31031/250000)⟩, ⟨127, true, (44423/125000)⟩, ⟨246, false, (596133/1000000)⟩, ⟨568, false, (627643/1000000)⟩, ⟨356, false, (623401/1000000)⟩, ⟨349, false, (203857030521/250000000000)⟩, ⟨129, false, (276107857993/500000000000)⟩, ⟨124, false, (437657/500000)⟩, ⟨123, false, (65874818669/100000000000)⟩, ⟨235, false, (150517/200000)⟩, ⟨18, false, (37587/50000)⟩, ⟨58, false, (27388531573/31250000000)⟩, ⟨48, false, (187937/250000)⟩, ⟨45, false, (69/100)⟩, ⟨13, false, (8234296851/12500000000)⟩, ⟨35, false, (219073/250000)⟩, ⟨29, false, (133222957981/250000000000)⟩, ⟨678, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (30927/250000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked45 : references state44 [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 13, 14, 15, 16, 17, 18, 20, 22, 23, 25, 26, 27, 31, 32, 33, 34, 35, 42, 43, 44, 48, 49, 65, 66, 67, 69, 70, 72, 73, 74, 76, 77, 78, 79, 81, 82, 83, 86, 87, 88, 89, 91, 92, 93, 95, 97, 98, 99, 100, 101, 102, 103, 104, 106, 107, 108, 109, 110, 111, 112] = some kept45 := by decide +kernel

def steps45 : List Step := [⟨.barycentric ⟨(0,8,1), 6, 2,3, false⟩, [41, 12, 0, 64, 70, 26, 61], ⟨236, true, (5457/40000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,9, false⟩, [40, 54, 59, 0, 31, 9, 19], ⟨469, true, (95529/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,8, false⟩, [40, 22, 34, 62, 63, 57, 23], ⟨378, true, (1191/12500)⟩⟩, ⟨.barycentric ⟨(2,4,6), 7, 1,9, true⟩, [36, 53, 34, 63, 27, 21, 9], ⟨179, true, (15169/100000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 2,6, true⟩, [40, 20, 56, 17, 3, 29, 61], ⟨267, true, (124137/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 1,6, false⟩, [41, 21, 57, 18, 58, 24, 11], ⟨167, true, (52597/500000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 4,8, true⟩, [41, 10, 11, 60, 61, 57, 29], ⟨478, true, (31403/250000)⟩⟩, ⟨.barycentric ⟨(5,6,8), 7, 0,3, false⟩, [41, 55, 10, 11, 36, 8, 29], ⟨37, true, (201177/1000000)⟩⟩]
def state45 : List Endpoint := [⟨37, true, (201177/1000000)⟩, ⟨478, true, (31403/250000)⟩, ⟨167, true, (52597/500000)⟩, ⟨267, true, (124137/1000000)⟩, ⟨179, true, (15169/100000)⟩, ⟨378, true, (1191/12500)⟩, ⟨469, true, (95529/500000)⟩, ⟨236, true, (5457/40000)⟩] ++ kept45
theorem checked45 : replayWithCorners facts clauses kept45 steps45 = some state45 := by
  decide +kernel

def steps46 : List Step := [⟨.barycentric ⟨(5,6,8), 7, 2,3, false⟩, [42, 56, 11, 12, 35, 7, 69], ⟨237, true, (134311/1000000)⟩⟩, ⟨.polynomial 43, [37, 46], ⟨249, true, (403347/1000000)⟩⟩, ⟨.polynomial 44, [73, 15], ⟨35, true, (44933/62500)⟩⟩, ⟨.polynomial 45, [61, 5], ⟨124, true, (176261/250000)⟩⟩, ⟨.polynomial 46, [4, 79, 25], ⟨34, true, (19749/50000)⟩⟩, ⟨.polynomial 48, [80, 28, 6], ⟨48, true, (180877/500000)⟩⟩, ⟨.polynomial 49, [82, 76, 12], ⟨49, true, (188529/500000)⟩⟩, ⟨.polynomial 50, [81, 78, 19], ⟨57, true, (163341/500000)⟩⟩]
def state46 : List Endpoint := [⟨57, true, (163341/500000)⟩, ⟨49, true, (188529/500000)⟩, ⟨48, true, (180877/500000)⟩, ⟨34, true, (19749/50000)⟩, ⟨124, true, (176261/250000)⟩, ⟨35, true, (44933/62500)⟩, ⟨249, true, (403347/1000000)⟩, ⟨237, true, (134311/1000000)⟩] ++ state45
theorem checked46 : replayWithCorners facts clauses state45 steps46 = some state46 := by
  decide +kernel

def steps47 : List Step := [⟨.polynomial 51, [79, 78, 18], ⟨79, true, (162571/500000)⟩⟩, ⟨.polynomial 52, [8, 76, 71], ⟨235, true, (320311/1000000)⟩⟩, ⟨.polynomial 53, [17, 76, 71], ⟨123, true, (12897/40000)⟩⟩, ⟨.polynomial 55, [77, 76, 25], ⟨129, true, (308007/1000000)⟩⟩, ⟨.polynomial 5, [7, 86, 9, 88, 64], ⟨36, true, (30027/200000)⟩⟩, ⟨.polynomial 9, [91, 38, 10, 82, 61], ⟨38, true, (50497/500000)⟩⟩, ⟨.polynomial 64, [6, 39, 87, 76, 68], ⟨578, true, (55159/500000)⟩⟩, ⟨.polynomial 17, [7, 75, 6, 77, 33], ⟨579, true, (132733/1000000)⟩⟩]
def state47 : List Endpoint := [⟨579, true, (132733/1000000)⟩, ⟨578, true, (55159/500000)⟩, ⟨38, true, (50497/500000)⟩, ⟨36, true, (30027/200000)⟩, ⟨129, true, (308007/1000000)⟩, ⟨123, true, (12897/40000)⟩, ⟨235, true, (320311/1000000)⟩, ⟨79, true, (162571/500000)⟩] ++ state46
theorem checked47 : replayWithCorners facts clauses state46 steps47 = some state47 := by
  decide +kernel

def kept48 : List Endpoint := [⟨579, true, (132733/1000000)⟩, ⟨578, true, (55159/500000)⟩, ⟨38, true, (50497/500000)⟩, ⟨36, true, (30027/200000)⟩, ⟨129, true, (308007/1000000)⟩, ⟨123, true, (12897/40000)⟩, ⟨235, true, (320311/1000000)⟩, ⟨79, true, (162571/500000)⟩, ⟨57, true, (163341/500000)⟩, ⟨49, true, (188529/500000)⟩, ⟨48, true, (180877/500000)⟩, ⟨124, true, (176261/250000)⟩, ⟨35, true, (44933/62500)⟩, ⟨249, true, (403347/1000000)⟩, ⟨237, true, (134311/1000000)⟩, ⟨37, true, (201177/1000000)⟩, ⟨478, true, (31403/250000)⟩, ⟨267, true, (124137/1000000)⟩, ⟨179, true, (15169/100000)⟩, ⟨378, true, (1191/12500)⟩, ⟨68, true, (142297/1000000)⟩, ⟨169, true, (122007/1000000)⟩, ⟨359, true, (159317/500000)⟩, ⟨45, true, (377857/1000000)⟩, ⟨156, true, (153851/1000000)⟩, ⟨456, true, (191857/1000000)⟩, ⟨149, true, (125211/1000000)⟩, ⟨246, false, (596133/1000000)⟩, ⟨568, false, (627643/1000000)⟩, ⟨356, false, (623401/1000000)⟩, ⟨349, false, (203857030521/250000000000)⟩, ⟨123, false, (65874818669/100000000000)⟩, ⟨235, false, (150517/200000)⟩, ⟨18, false, (37587/50000)⟩, ⟨58, false, (27388531573/31250000000)⟩, ⟨48, false, (187937/250000)⟩, ⟨45, false, (69/100)⟩, ⟨13, false, (8234296851/12500000000)⟩, ⟨35, false, (219073/250000)⟩, ⟨29, false, (133222957981/250000000000)⟩, ⟨678, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (30927/250000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked48 : references state47 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 14, 15, 16, 17, 19, 20, 21, 24, 30, 31, 33, 35, 38, 42, 57, 58, 59, 60, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94] = some kept48 := by decide +kernel

def steps48 : List Step := [⟨.polynomial 18, [2, 43, 57, 47, 35], ⟨358, true, (1967/20000)⟩⟩, ⟨.polynomial 22, [60, 23, 8, 49, 10, 47, 39], ⟨479, true, (59867/500000)⟩⟩, ⟨.polynomial 23, [57, 1, 42, 14, 22, 48, 31], ⟨78, true, (2863/20000)⟩⟩, ⟨.polynomial 60, [26, 22, 46, 18, 13, 49, 37], ⟨347, true, (100811/1000000)⟩⟩, ⟨.polynomial 28, [3, 60, 61, 49, 6, 28, 42], ⟨168, true, (50911/500000)⟩⟩, ⟨.polynomial 32, [20, 64, 1], ⟨34, true, (98747/250000)⟩⟩, ⟨.polynomial 62, [44, 14, 52], ⟨37, false, (45661/100000)⟩⟩, ⟨.polynomial 37, [66, 4, 23], ⟨48, true, (180881/500000)⟩⟩]
def state48 : List Endpoint := [⟨48, true, (180881/500000)⟩, ⟨37, false, (45661/100000)⟩, ⟨34, true, (98747/250000)⟩, ⟨168, true, (50911/500000)⟩, ⟨347, true, (100811/1000000)⟩, ⟨78, true, (2863/20000)⟩, ⟨479, true, (59867/500000)⟩, ⟨358, true, (1967/20000)⟩] ++ kept48
theorem checked48 : replayWithCorners facts clauses kept48 steps48 = some state48 := by
  decide +kernel

def steps49 : List Step := [⟨.polynomial 41, [4, 52, 6], ⟨349, true, (62709/200000)⟩⟩, ⟨.polynomial 42, [55, 53, 9], ⟨359, true, (318733/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,7, false⟩, [49, 59, 64, 71, 25, 24, 54], ⟨367, true, (7443/62500)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 5,7, true⟩, [50, 60, 65, 72, 19, 62, 11], ⟨567, true, (35179/250000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,9, false⟩, [49, 57, 68, 15, 19, 56, 30], ⟨679, true, (139149/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 0,3, false⟩, [49, 38, 71, 73, 7, 25], ⟨36, true, (18767/125000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 0,8, false⟩, [50, 39, 72, 74, 6, 71], ⟨68, true, (71149/500000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 2,3, false⟩, [48, 10, 0, 71, 77, 20, 68], ⟨236, true, (34107/250000)⟩⟩]
def state49 : List Endpoint := [⟨236, true, (34107/250000)⟩, ⟨68, true, (71149/500000)⟩, ⟨36, true, (18767/125000)⟩, ⟨679, true, (139149/1000000)⟩, ⟨567, true, (35179/250000)⟩, ⟨367, true, (7443/62500)⟩, ⟨359, true, (318733/1000000)⟩, ⟨349, true, (62709/200000)⟩] ++ state48
theorem checked49 : replayWithCorners facts clauses state48 steps49 = some state49 := by
  decide +kernel

def steps50 : List Step := [⟨.barycentric ⟨(2,3,1), 6, 4,9, false⟩, [47, 61, 66, 0, 29, 7, 42], ⟨469, true, (38213/200000)⟩⟩, ⟨.barycentric ⟨(2,4,6), 7, 1,9, true⟩, [44, 59, 34, 69, 21, 43, 38], ⟨179, true, (151691/1000000)⟩⟩, ⟨.barycentric ⟨(5,6,8), 7, 0,3, false⟩, [46, 58, 19, 6, 30, 4, 20], ⟨37, true, (25149/125000)⟩⟩, ⟨.barycentric ⟨(5,6,8), 7, 2,3, false⟩, [47, 59, 20, 7, 25, 3, 72], ⟨237, true, (67157/500000)⟩⟩, ⟨.polynomial 44, [75, 9], ⟨35, true, (359469/500000)⟩⟩, ⟨.polynomial 46, [2, 80, 17], ⟨34, true, (395003/1000000)⟩⟩, ⟨.polynomial 49, [82, 76, 5], ⟨49, true, (75413/200000)⟩⟩, ⟨.polynomial 50, [81, 78, 11], ⟨57, true, (81679/250000)⟩⟩]
def state50 : List Endpoint := [⟨57, true, (81679/250000)⟩, ⟨49, true, (75413/200000)⟩, ⟨34, true, (395003/1000000)⟩, ⟨35, true, (359469/500000)⟩, ⟨237, true, (67157/500000)⟩, ⟨37, true, (25149/125000)⟩, ⟨179, true, (151691/1000000)⟩, ⟨469, true, (38213/200000)⟩] ++ state49
theorem checked50 : replayWithCorners facts clauses state49 steps50 = some state50 := by
  decide +kernel

def kept51 : List Endpoint := [⟨57, true, (81679/250000)⟩, ⟨49, true, (75413/200000)⟩, ⟨34, true, (395003/1000000)⟩, ⟨35, true, (359469/500000)⟩, ⟨237, true, (67157/500000)⟩, ⟨37, true, (25149/125000)⟩, ⟨179, true, (151691/1000000)⟩, ⟨236, true, (34107/250000)⟩, ⟨68, true, (71149/500000)⟩, ⟨679, true, (139149/1000000)⟩, ⟨359, true, (318733/1000000)⟩, ⟨48, true, (180881/500000)⟩, ⟨37, false, (45661/100000)⟩, ⟨358, true, (1967/20000)⟩, ⟨129, true, (308007/1000000)⟩, ⟨124, true, (176261/250000)⟩, ⟨478, true, (31403/250000)⟩, ⟨378, true, (1191/12500)⟩, ⟨45, true, (377857/1000000)⟩, ⟨456, true, (191857/1000000)⟩, ⟨568, false, (627643/1000000)⟩, ⟨356, false, (623401/1000000)⟩, ⟨349, false, (203857030521/250000000000)⟩, ⟨235, false, (150517/200000)⟩, ⟨58, false, (27388531573/31250000000)⟩, ⟨45, false, (69/100)⟩, ⟨13, false, (8234296851/12500000000)⟩, ⟨35, false, (219073/250000)⟩, ⟨29, false, (133222957981/250000000000)⟩, ⟨678, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (30927/250000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked51 : references state50 [0, 1, 2, 3, 4, 5, 6, 8, 9, 11, 14, 16, 17, 23, 28, 35, 40, 43, 47, 49, 52, 53, 54, 56, 58, 60, 61, 62, 63, 64, 65, 67, 68, 69, 70, 71, 72, 73, 74, 75, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86] = some kept51 := by decide +kernel

def steps51 : List Step := [⟨.polynomial 51, [42, 41, 9], ⟨79, true, (325149/1000000)⟩⟩, ⟨.polynomial 52, [5, 40, 35], ⟨235, true, (160157/500000)⟩⟩, ⟨.polynomial 53, [9, 40, 35], ⟨123, true, (80607/250000)⟩⟩, ⟨.polynomial 5, [5, 48, 6, 50, 28], ⟨36, true, (150139/1000000)⟩⟩, ⟨.polynomial 9, [53, 17, 7, 44, 27], ⟨38, true, (20199/200000)⟩⟩, ⟨.polynomial 64, [5, 18, 49, 39, 32], ⟨578, true, (55161/500000)⟩⟩, ⟨.polynomial 17, [6, 38, 5, 40, 18], ⟨579, true, (4149/31250)⟩⟩, ⟨.polynomial 22, [53, 17, 6, 43, 8, 41, 34], ⟨479, true, (59873/500000)⟩⟩]
def state51 : List Endpoint := [⟨479, true, (59873/500000)⟩, ⟨579, true, (4149/31250)⟩, ⟨578, true, (55161/500000)⟩, ⟨38, true, (20199/200000)⟩, ⟨36, true, (150139/1000000)⟩, ⟨123, true, (80607/250000)⟩, ⟨235, true, (160157/500000)⟩, ⟨79, true, (325149/1000000)⟩] ++ kept51
theorem checked51 : replayWithCorners facts clauses kept51 steps51 = some state51 := by
  decide +kernel

def steps52 : List Step := [⟨.polynomial 60, [26, 25, 39, 13, 19, 42, 32], ⟨347, true, (50407/500000)⟩⟩, ⟨.polynomial 32, [14, 55, 0], ⟨34, true, (197503/500000)⟩⟩, ⟨.polynomial 62, [37, 10, 44], ⟨37, false, (7134/15625)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,7, false⟩, [39, 48, 52, 59, 16, 15, 43], ⟨367, true, (119091/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 5,7, true⟩, [40, 49, 53, 60, 12, 51, 5], ⟨567, true, (17591/125000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,9, false⟩, [39, 46, 56, 9, 12, 45, 19], ⟨679, true, (2783/20000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 0,3, false⟩, [39, 33, 59, 61, 4, 17], ⟨36, true, (7507/50000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 2,1, true⟩, [37, 7, 47, 6, 12, 30, 29], ⟨127, true, (355407/1000000)⟩⟩]
def state52 : List Endpoint := [⟨127, true, (355407/1000000)⟩, ⟨36, true, (7507/50000)⟩, ⟨679, true, (2783/20000)⟩, ⟨567, true, (17591/125000)⟩, ⟨367, true, (119091/1000000)⟩, ⟨37, false, (7134/15625)⟩, ⟨34, true, (197503/500000)⟩, ⟨347, true, (50407/500000)⟩] ++ state51
theorem checked52 : replayWithCorners facts clauses state51 steps52 = some state52 := by
  decide +kernel

def steps53 : List Step := [⟨.barycentric ⟨(5,6,8), 7, 0,3, false⟩, [36, 45, 10, 3, 19, 1, 11], ⟨37, true, (50299/250000)⟩⟩, ⟨.barycentric ⟨(5,6,8), 7, 2,3, false⟩, [37, 46, 11, 4, 15, 24, 57], ⟨237, true, (26863/200000)⟩⟩, ⟨.polynomial 44, [60, 6], ⟨35, true, (718941/1000000)⟩⟩, ⟨.polynomial 46, [2, 65, 10], ⟨34, true, (39501/100000)⟩⟩, ⟨.polynomial 50, [65, 62, 7], ⟨57, true, (40841/125000)⟩⟩, ⟨.polynomial 51, [63, 62, 7], ⟨79, true, (6503/20000)⟩⟩, ⟨.polynomial 5, [2, 67, 3, 69, 47], ⟨36, true, (150141/1000000)⟩⟩, ⟨.polynomial 17, [2, 55, 1, 57, 12], ⟨579, true, (132781/1000000)⟩⟩]
def state53 : List Endpoint := [⟨579, true, (132781/1000000)⟩, ⟨36, true, (150141/1000000)⟩, ⟨79, true, (6503/20000)⟩, ⟨57, true, (40841/125000)⟩, ⟨34, true, (39501/100000)⟩, ⟨35, true, (718941/1000000)⟩, ⟨237, true, (26863/200000)⟩, ⟨37, true, (50299/250000)⟩] ++ state52
theorem checked53 : replayWithCorners facts clauses state52 steps53 = some state53 := by
  decide +kernel

def kept54 : List Endpoint := [⟨579, true, (132781/1000000)⟩, ⟨36, true, (150141/1000000)⟩, ⟨79, true, (6503/20000)⟩, ⟨57, true, (40841/125000)⟩, ⟨35, true, (718941/1000000)⟩, ⟨237, true, (26863/200000)⟩, ⟨37, true, (50299/250000)⟩, ⟨127, true, (355407/1000000)⟩, ⟨123, true, (80607/250000)⟩, ⟨179, true, (151691/1000000)⟩, ⟨68, true, (71149/500000)⟩, ⟨358, true, (1967/20000)⟩, ⟨129, true, (308007/1000000)⟩, ⟨478, true, (31403/250000)⟩, ⟨356, false, (623401/1000000)⟩, ⟨13, false, (8234296851/12500000000)⟩, ⟨35, false, (219073/250000)⟩, ⟨29, false, (133222957981/250000000000)⟩, ⟨678, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩]
theorem retainChecked54 : references state53 [0, 1, 2, 3, 5, 6, 7, 8, 21, 30, 32, 37, 38, 40, 45, 50, 51, 52, 53, 54, 56, 57, 58, 59, 61, 63, 65, 66, 67, 68, 69, 70, 72] = some kept54 := by decide +kernel

def steps54 : List Step := [⟨.polynomial 23, [27, 11, 18, 4, 10, 22, 14], ⟨78, true, (143153/1000000)⟩⟩, ⟨.polynomial 62, [17, 4, 23], ⟨37, false, (114141/250000)⟩⟩, ⟨.polynomial 33, [3, 30, 23], ⟨13, true, (336141/1000000)⟩⟩, ⟨.polynomial 37, [34, 2, 16], ⟨48, true, (72353/200000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,7, false⟩, [21, 28, 30, 36, 10, 9, 24], ⟨367, true, (29773/250000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 5,7, true⟩, [22, 29, 31, 37, 8, 30, 5], ⟨567, true, (35183/250000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,9, false⟩, [21, 27, 34, 7, 8, 26, 15], ⟨679, true, (139151/1000000)⟩⟩, ⟨.polynomial 44, [34, 2], ⟨35, true, (359471/500000)⟩⟩]
def state54 : List Endpoint := [⟨35, true, (359471/500000)⟩, ⟨679, true, (139151/1000000)⟩, ⟨567, true, (35183/250000)⟩, ⟨367, true, (29773/250000)⟩, ⟨48, true, (72353/200000)⟩, ⟨13, true, (336141/1000000)⟩, ⟨37, false, (114141/250000)⟩, ⟨78, true, (143153/1000000)⟩] ++ kept54
theorem checked54 : replayWithCorners facts clauses kept54 steps54 = some state54 := by
  decide +kernel

def steps55 : List Step := [⟨.polynomial 50, [38, 35, 2], ⟨57, true, (81683/250000)⟩⟩, ⟨.polynomial 51, [36, 35, 2], ⟨79, true, (325151/1000000)⟩⟩, ⟨.polynomial 17, [1, 30, 0, 32, 8], ⟨579, true, (26557/200000)⟩⟩, ⟨.polynomial 42, [33, 31, 0], ⟨359, true, (63757/200000)⟩⟩]
def state55 : List Endpoint := [⟨359, true, (63757/200000)⟩, ⟨579, true, (26557/200000)⟩, ⟨79, true, (325151/1000000)⟩, ⟨57, true, (81683/250000)⟩] ++ state54
theorem checked55 : replayWithCorners facts clauses state54 steps55 = some state55 := by
  decide +kernel

def factor0 : Polynomial := [(1,[2]), (-1,[0, 2]), (1,[0, 4]), ((-359471/500000),[])]
def factor1 : Polynomial := [(1,[2, 5]), (-1,[0, 2]), ((-336141/1000000),[])]
def factor2 : Polynomial := [(-1,[11]), (1,[0]), (1,[3, 10]), (-1,[0, 10]), ((-72353/200000),[])]
def factor3 : Polynomial := [(-1,[4, 11]), (1,[0, 4]), (1,[10]), (-1,[0, 10]), ((-347/500),[])]
def factor4 : Polynomial := [(1,[2, 5]), (-1,[1, 5]), ((-80607/250000),[])]
def factor5 : Polynomial := [(1,[1, 13]), (1,[5, 12]), (-1,[1, 5]), ((-308007/1000000),[])]
def factor6 : Polynomial := [(-1,[11]), (1,[2, 11]), (1,[3, 10]), (-1,[2, 3]), ((-93/1000),[])]
def factor7 : Polynomial := [(1,[4, 13]), (-1,[2, 13]), (-1,[12]), (1,[2]), ((-63757/200000),[])]
def factor8 : Polynomial := [(1,[4, 13]), (1,[5, 12]), (-1,[4, 5]), (-1,[12]), ((-93/1000),[])]
def factor9 : Polynomial := [(1,[5, 6]), (-1,[0, 6]), ((-93/1000),[])]
def factor10 : Polynomial := [(-1,[2, 7]), (-1,[5, 6]), (1,[2, 5]), ((-93/1000),[])]
def factor11 : Polynomial := [(-1,[6, 11]), (1,[0, 6]), (1,[7, 10]), (-1,[0, 10]), ((-71149/500000),[])]
def factor12 : Polynomial := [(-1,[8, 11]), (1,[0, 8]), (1,[9, 10]), (-1,[0, 10]), ((-143153/1000000),[])]
def factor13 : Polynomial := [(-1,[6, 13]), (1,[1, 13]), (1,[7, 12]), (-1,[1, 7]), ((-93/1000),[])]
def factor14 : Polynomial := [(1,[1, 9]), (1,[5, 8]), (-1,[1, 5]), ((-355407/1000000),[])]
def factor15 : Polynomial := [(-1,[9]), (1,[0]), (1,[3, 8]), (-1,[0, 8]), ((-93/1000),[])]
def factor16 : Polynomial := [(1,[5]),(-1,[3])]
def factor17 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor18 : Polynomial := [(1,[4]),(-1,[3])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13, factor14, factor15, factor16, factor17, factor18]
theorem coordinateFactors_hold (p : MixedPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state55, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
  · have he := hb (⟨35, true, (359471/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,5) true hs (by decide) (by decide +kernel)
    change (((359471/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,5)) at he
    rw [← hsg] at he
    unfold factor0
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨13, true, (336141/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,1) true hs (by decide) (by decide +kernel)
    change (((336141/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,1)) at he
    rw [← hsg] at he
    unfold factor1
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨48, true, (72353/200000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,8) false hs (by decide) (by decide +kernel)
    change (((72353/200000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,8)) at he
    rw [← hsg] at he
    unfold factor2
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨58, true, (347/500)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,5,8) false hs (by decide) (by decide +kernel)
    change (((347/500):ℚ):ℝ) ≤ areaVars W (areaIndex (0,5,8)) at he
    rw [← hsg] at he
    unfold factor3
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨123, true, (80607/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,1) true hs (by decide) (by decide +kernel)
    change (((80607/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,1)) at he
    rw [← hsg] at he
    unfold factor4
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨129, true, (308007/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,1,9) false hs (by decide) (by decide +kernel)
    change (((308007/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,1,9)) at he
    rw [← hsg] at he
    unfold factor5
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨348, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,8) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,8)) at he
    rw [← hsg] at he
    unfold factor6
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨359, true, (63757/200000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,5,9) true hs (by decide) (by decide +kernel)
    change (((63757/200000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,5,9)) at he
    rw [← hsg] at he
    unfold factor7
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨159, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,1,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,1,9)) at he
    rw [← hsg] at he
    unfold factor8
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨16, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,6) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,6)) at he
    rw [← hsg] at he
    unfold factor9
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨136, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,1,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,1,6)) at he
    rw [← hsg] at he
    unfold factor10
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨68, true, (71149/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,6,8) false hs (by decide) (by decide +kernel)
    change (((71149/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,6,8)) at he
    rw [← hsg] at he
    unfold factor11
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨78, true, (143153/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,7,8) false hs (by decide) (by decide +kernel)
    change (((143153/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,7,8)) at he
    rw [← hsg] at he
    unfold factor12
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨269, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,6,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,6,9)) at he
    rw [← hsg] at he
    unfold factor13
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨127, true, (355407/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,1,7) false hs (by decide) (by decide +kernel)
    change (((355407/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,1,7)) at he
    rw [← hsg] at he
    unfold factor14
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨47, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,7) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,7)) at he
    rw [← hsg] at he
    unfold factor15
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.1
    unfold factor16
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.projected_budgets.2.t1
    unfold factor17
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.contact_order
    unfold factor18
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]

def terminalBox : Box := [((61787/500000),(122923/250000)), ((123717/1000000),(126981/250000)), ((113347/200000),(219073/250000)), ((483023/1000000),(437643/500000)), ((483023/1000000),(219073/250000)), ((529829/1000000),(437643/500000)), ((123717/1000000),(446939/1000000)), ((66467/250000),(645583/1000000)), ((430937/1000000),(195823/250000)), ((1667/6250),(699159/1000000)), ((14683/20000),1), ((61783/500000),(401/800)), ((653/5000),(557507/1000000)), ((28241/40000),1)]

def box0 : Box := [((61787/500000),(12293/25000)), ((123707/1000000),(15873/31250)), ((566379/1000000),(219073/250000)), ((120749/250000),(437657/500000)), ((482509/1000000),(219073/250000)), ((529829/1000000),(437657/500000)), ((123707/1000000),(111907/250000)), ((53167/200000),(645617/1000000)), ((429977/1000000),(195823/250000)), ((10661/40000),(174831/250000)), ((733839/1000000),1), ((61783/500000),(125413/250000)), ((130589/1000000),(557507/1000000)), ((352967/500000),1)]
def cutGroup0 : List Cut := [⟨0,2,true,(566379/1000000)⟩, ⟨1,0,false,(12293/25000)⟩, ⟨2,3,true,(120749/250000)⟩, ⟨3,11,false,(125413/250000)⟩, ⟨4,1,false,(15873/31250)⟩, ⟨5,12,true,(130589/1000000)⟩, ⟨6,10,true,(733839/1000000)⟩, ⟨7,12,false,(557507/1000000)⟩]
theorem cutCheck0 : refineBox coordinateFactors Stage0.terminalBox cutGroup0 = some box0 := by
  decide +kernel

def box1 : Box := [((61787/500000),(12293/25000)), ((123707/1000000),(15873/31250)), ((566379/1000000),(219073/250000)), ((120749/250000),(437657/500000)), ((482509/1000000),(219073/250000)), ((529829/1000000),(437643/500000)), ((123717/1000000),(446939/1000000)), ((66467/250000),(645583/1000000)), ((86183/200000),(195823/250000)), ((1667/6250),(174831/250000)), ((733839/1000000),1), ((61783/500000),(125413/250000)), ((130589/1000000),(557507/1000000)), ((28241/40000),1)]
def cutGroup1 : List Cut := [⟨8,5,false,(437643/500000)⟩, ⟨8,13,true,(28241/40000)⟩, ⟨9,6,true,(123717/1000000)⟩, ⟨10,7,false,(645583/1000000)⟩, ⟨11,7,true,(66467/250000)⟩, ⟨12,9,true,(1667/6250)⟩, ⟨13,6,false,(446939/1000000)⟩, ⟨14,8,true,(86183/200000)⟩]
theorem cutCheck1 : refineBox coordinateFactors box0 cutGroup1 = some box1 := by
  decide +kernel

def box2 : Box := [((61787/500000),(122923/250000)), ((123717/1000000),(15873/31250)), ((283359/500000),(219073/250000)), ((483023/1000000),(437643/500000)), ((120749/250000),(219073/250000)), ((529829/1000000),(437643/500000)), ((123717/1000000),(446939/1000000)), ((66467/250000),(645583/1000000)), ((86183/200000),(195823/250000)), ((1667/6250),(699187/1000000)), ((733839/1000000),1), ((61783/500000),(501271/1000000)), ((130589/1000000),(557507/1000000)), ((28241/40000),1)]
def cutGroup2 : List Cut := [⟨15,9,false,(699187/1000000)⟩, ⟨16,3,false,(437643/500000)⟩, ⟨17,1,true,(123717/1000000)⟩, ⟨18,4,true,(120749/250000)⟩, ⟨0,2,true,(283359/500000)⟩, ⟨1,0,false,(122923/250000)⟩, ⟨2,3,true,(483023/1000000)⟩, ⟨3,11,false,(501271/1000000)⟩]
theorem cutCheck2 : refineBox coordinateFactors box1 cutGroup2 = some box2 := by
  decide +kernel

def box3 : Box := [((61787/500000),(122923/250000)), ((123717/1000000),(126981/250000)), ((113347/200000),(219073/250000)), ((483023/1000000),(437643/500000)), ((483023/1000000),(219073/250000)), ((529829/1000000),(437643/500000)), ((123717/1000000),(446939/1000000)), ((66467/250000),(645583/1000000)), ((430937/1000000),(195823/250000)), ((1667/6250),(699159/1000000)), ((91767/125000),1), ((61783/500000),(401/800)), ((653/5000),(557507/1000000)), ((28241/40000),1)]
def cutGroup3 : List Cut := [⟨4,1,false,(126981/250000)⟩, ⟨5,12,true,(653/5000)⟩, ⟨6,10,true,(91767/125000)⟩, ⟨14,8,true,(430937/1000000)⟩, ⟨15,9,false,(699159/1000000)⟩, ⟨18,4,true,(483023/1000000)⟩, ⟨0,2,true,(113347/200000)⟩, ⟨3,11,false,(401/800)⟩]
theorem cutCheck3 : refineBox coordinateFactors box2 cutGroup3 = some box3 := by
  decide +kernel

def cutGroup4 : List Cut := [⟨6,10,true,(14683/20000)⟩]
theorem cutCheck4 : refineBox coordinateFactors box3 cutGroup4 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : MixedPlacement a h b c e f X) (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state55, e.Holds (areaVars W)) :
    terminalBox.Holds (coords a h b c e f X) := by
  have hf := coordinateFactors_hold p hs hb
  have hbox := refineBox_sound hbox hf cutCheck0
  have hbox := refineBox_sound hbox hf cutCheck1
  have hbox := refineBox_sound hbox hf cutCheck2
  have hbox := refineBox_sound hbox hf cutCheck3
  have hbox := refineBox_sound hbox hf cutCheck4
  exact hbox

theorem phaseOne_box (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 7 3)
    (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAEP : OrientHolds true (Bracket.eval W (0,4,6)))
    (hBEQ : OrientHolds true (Bracket.eval W (2,4,7)))
    (hBFP : OrientHolds true (Bracket.eval W (2,5,6)))
    (hBHP : OrientHolds false (Bracket.eval W (2,1,6)))
    (hBPS : OrientHolds false (Bracket.eval W (2,6,9)))
    (hCFQ : OrientHolds true (Bracket.eval W (3,5,7)))
    (hCQS : OrientHolds true (Bracket.eval W (3,7,9))) : terminalBox.Holds (coords a h b c e f X) := by
  have hs := signs_hold p hc hbox hAFP hAEP hBEQ hBFP hBHP hBPS hCFQ hCQS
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
  have hstate21 := replayWithCorners_sound hs hx hr hstate20 checked21
  have hstate22 := replayWithCorners_sound hs hx hr hstate21 checked22
  have hkept23 := retain_endpoints hstate22 retainChecked23
  have hstate23 := replayWithCorners_sound hs hx hr hkept23 checked23
  have hstate24 := replayWithCorners_sound hs hx hr hstate23 checked24
  have hstate25 := replayWithCorners_sound hs hx hr hstate24 checked25
  have hkept26 := retain_endpoints hstate25 retainChecked26
  have hstate26 := replayWithCorners_sound hs hx hr hkept26 checked26
  have hstate27 := replayWithCorners_sound hs hx hr hstate26 checked27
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
  have hkept48 := retain_endpoints hstate47 retainChecked48
  have hstate48 := replayWithCorners_sound hs hx hr hkept48 checked48
  have hstate49 := replayWithCorners_sound hs hx hr hstate48 checked49
  have hstate50 := replayWithCorners_sound hs hx hr hstate49 checked50
  have hkept51 := retain_endpoints hstate50 retainChecked51
  have hstate51 := replayWithCorners_sound hs hx hr hkept51 checked51
  have hstate52 := replayWithCorners_sound hs hx hr hstate51 checked52
  have hstate53 := replayWithCorners_sound hs hx hr hstate52 checked53
  have hkept54 := retain_endpoints hstate53 retainChecked54
  have hstate54 := replayWithCorners_sound hs hx hr hkept54 checked54
  have hstate55 := replayWithCorners_sound hs hx hr hstate54 checked55
  exact coordinate_bounds p hbox hs hstate55


end Stage1

theorem bounds_hold (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 7 3)
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAEP : OrientHolds true (Bracket.eval W (0,4,6)))
    (hBEQ : OrientHolds true (Bracket.eval W (2,4,7)))
    (hBFP : OrientHolds true (Bracket.eval W (2,5,6)))
    (hBHP : OrientHolds false (Bracket.eval W (2,1,6)))
    (hBPS : OrientHolds false (Bracket.eval W (2,6,9)))
    (hCFQ : OrientHolds true (Bracket.eval W (3,5,7)))
    (hCQS : OrientHolds true (Bracket.eval W (3,7,9))) : Stage1.terminalBox.Holds (coords a h b c e f X) := by
  have hbox := BoundsRmpppm.bounds_hold p hc  hAFP hAEP hBEQ hBFP hBHP
  have hbox := Stage0.phaseOne_box p hc hbox hAFP hAEP hBEQ hBFP hBHP hBPS hCFQ hCQS
  exact Stage1.phaseOne_box p hc hbox hAFP hAEP hBEQ hBFP hBHP hBPS hCFQ hCQS

end Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.RE_HA.BoundsRmpppmmpp
