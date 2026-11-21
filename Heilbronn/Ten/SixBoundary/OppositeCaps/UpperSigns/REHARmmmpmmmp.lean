module

public import Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.REHA
public import Heilbronn.Ten.SixBoundary.OppositeCaps.SignGeometry
public import Heilbronn.Ten.SixBoundary.OppositeCaps.ExtremeSigns
public import Heilbronn.Ten.SixBoundary.OppositeCaps.LineOrder
public import Heilbronn.Ten.SixBoundary.OppositeCaps.ScalarModel
public import Heilbronn.Ten.SixBoundary.OppositeCaps.SpreadFactors
public import Heilbronn.Ten.SixBoundary.OppositeCaps.Separation
public import Heilbronn.Ten.SixBoundary.OppositeCaps.CaseTree
public import Heilbronn.Ten.OneCorner.CentralPairThreeCaps.PhysicalTerminal
public import Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.REHABoundsRmmmpm

/-! The scalar contradiction of the RE/HA route Rmmmpmmmp. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.RE_HA.Rmmmpmmmp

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

open UpperSigns.RE_HA (base)

namespace Stage0

def facts : List SFact := [Bracket.fact (6,1,8) true, Bracket.fact (8,9,6) false, Bracket.fact (8,9,7) true, Bracket.fact (3,5,7) true, Bracket.fact (7,9,0) true, Bracket.fact (6,9,3) true, Bracket.fact (6,9,2) true, Bracket.fact (7,4,9) true, Bracket.fact (7,2,1) false, Bracket.fact (7,2,9) false, Bracket.fact (6,2,5) false, Bracket.fact (7,0,3) true, Bracket.fact (6,0,3) true, Bracket.fact (2,7,4) false, Bracket.fact (2,7,8) false, Bracket.fact (2,6,8) false, Bracket.fact (5,7,8) true, Bracket.fact (4,6,9) false, Bracket.fact (2,1,6) false, Bracket.fact (0,6,9) true, Bracket.fact (0,5,6) false, Bracket.fact (0,5,7) false, Bracket.fact (0,4,6) false, Bracket.fact (0,4,7) true, Bracket.fact (2,4,6) false, Bracket.fact (2,5,7) false, Bracket.fact (3,5,6) false, Bracket.fact (3,7,9) true] ++ base

theorem signs_hold (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 3 7)
    (hbox : BoundsRmmmpm.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds false (Bracket.eval W (0,5,7)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAEQ : OrientHolds true (Bracket.eval W (0,4,7)))
    (hBEP : OrientHolds false (Bracket.eval W (2,4,6)))
    (hBFQ : OrientHolds false (Bracket.eval W (2,5,7)))
    (hCFP : OrientHolds false (Bracket.eval W (3,5,6)))
    (hCQS : OrientHolds true (Bracket.eval W (3,7,9))) : AllHold (SFact.Holds W) facts := by
  have hP := p.upper_in_radial_octagon 0 p.upperP
  have hQ := p.upper_in_radial_octagon 1 p.upperQ
  let tb0 := Bracket.fact (0,5,6) false :: Bracket.fact (0,5,7) false :: Bracket.fact (0,4,6) false :: Bracket.fact (0,4,7) true :: Bracket.fact (2,4,6) false :: Bracket.fact (2,5,7) false :: Bracket.fact (3,5,6) false :: Bracket.fact (3,7,9) true :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) false hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,7) false hAFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,6) false hAEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,7) true hAEQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,4,6) false hBEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,5,7) false hBFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,5,6) false hCFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,7,9) true hCQS, base_holds p hc⟩⟩⟩⟩⟩⟩⟩⟩
  have hf0 : SFact.Holds W (Bracket.fact (0,6,9) true) := by
    apply Bracket.fact_intro (0,6,9) true
    have hl := p.domain.abs_clearance (a := 0) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmpm.Stage1.terminalBox 0 6 9 false
            [(-1,[6, 13]), (1,[0, 6]), (1,[7, 12]), (-1,[0, 12])] ((2096417367547/34512500000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb1 := (Bracket.fact (0,6,9) true) :: tb0
  have ht1 : AllHold (SFact.Holds W) tb1 :=
    List.forall_mem_cons.mpr ⟨hf0,ht0⟩
  have hf1 : SFact.Holds W (Bracket.fact (2,1,6) false) := by
    apply Bracket.fact_intro (2,1,6) false
    have hl := p.domain.abs_clearance (a := 2) (b := 1) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmpm.Stage1.terminalBox 2 1 6 true
            [(-1,[1, 7]), (-1,[5, 6]), (1,[1, 5])] ((-897643299859/25100000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb2 := (Bracket.fact (2,1,6) false) :: tb1
  have ht2 : AllHold (SFact.Holds W) tb2 :=
    List.forall_mem_cons.mpr ⟨hf1,ht1⟩
  have hf2 : SFact.Holds W (Bracket.fact (4,6,9) false) := by
    apply Bracket.fact_intro (4,6,9) false
    have hl := p.domain.abs_clearance (a := 4) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmpm.Stage1.terminalBox 4 6 9 true
            [(1,[6, 13]), (-1,[3, 6]), (-1,[13]), (-1,[7, 12]), (1,[7]), (1,[3, 12])] ((9656637/125500000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb3 := (Bracket.fact (4,6,9) false) :: tb2
  have ht3 : AllHold (SFact.Holds W) tb3 :=
    List.forall_mem_cons.mpr ⟨hf2,ht2⟩
  have hf3 : SFact.Holds W (Bracket.fact (5,7,8) true) := by
    apply Bracket.fact_intro (5,7,8) true
    have hl := p.domain.abs_clearance (a := 5) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmpm.Stage1.terminalBox 5 7 8 false
            [(-1,[8, 11]), (1,[8]), (1,[4, 11]), (1,[9, 10]), (-1,[4, 9]), (-1,[10])] ((239773694011/6275000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb4 := (Bracket.fact (5,7,8) true) :: tb3
  have ht4 : AllHold (SFact.Holds W) tb4 :=
    List.forall_mem_cons.mpr ⟨hf3,ht3⟩
  let tb12 := (Bracket.fact (7,2,1) false) :: (Bracket.fact (7,2,9) false) :: (Bracket.fact (6,2,5) false) :: (Bracket.fact (7,0,3) true) :: (Bracket.fact (6,0,3) true) :: (Bracket.fact (2,7,4) false) :: (Bracket.fact (2,7,8) false) :: (Bracket.fact (2,6,8) false) :: tb4
  have ht12 : AllHold (SFact.Holds W) tb12 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨3, .hull 6, .central false, .hull 5, false, false⟩, ⟨3, .hull 6, .central true, .hull 5, false, false⟩, ⟨4, .hull 5, .central true, .hull 4, false, false⟩, ⟨2, .hull 6, .central false, .hull 3, false, true⟩, ⟨2, .hull 6, .central true, .hull 5, false, true⟩, ⟨5, .central false, .hull 4, .hull 5, false, false⟩, ⟨6, .central true, .hull 3, .hull 4, false, false⟩, ⟨7, .central true, .hull 2, .hull 3, false, false⟩]) ht4 (by rfl)
  let tb16 := (Bracket.fact (7,9,0) true) :: (Bracket.fact (6,9,3) true) :: (Bracket.fact (6,9,2) true) :: (Bracket.fact (7,4,9) true) :: tb12
  have ht16 : AllHold (SFact.Holds W) tb16 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨6, .hull 6, .central true, .central false, false, true⟩, ⟨1, .hull 5, .central false, .hull 3, false, true⟩, ⟨2, .hull 4, .central false, .hull 3, false, true⟩, ⟨0, .hull 6, .central true, .hull 5, false, true⟩]) ht12 (by rfl)
  have hf16 : SFact.Holds W (Bracket.fact (3,5,7) true) := by
    apply Bracket.fact_intro (3,5,7) true
    exact p.entry_cap_outside (k := 2) hc hP hQ
      (p.interior 2).2.1 (p.interior 3).2.2.2 (by decide) (by decide)
  let tb17 := (Bracket.fact (3,5,7) true) :: tb16
  have ht17 : AllHold (SFact.Holds W) tb17 :=
    List.forall_mem_cons.mpr ⟨hf16,ht16⟩
  have hf17 : SFact.Holds W (Bracket.fact (8,9,7) true) := by
    apply Bracket.fact_intro (8,9,7) true
    exact p.entry_cap_outside (k := 3) hc hP hQ
      (p.interior 2).2.1 (p.interior 3).2.2.2 (by decide) (by decide)
  let tb18 := (Bracket.fact (8,9,7) true) :: tb17
  have ht18 : AllHold (SFact.Holds W) tb18 :=
    List.forall_mem_cons.mpr ⟨hf17,ht17⟩
  have hf18 : SFact.Holds W (Bracket.fact (8,9,6) false) := by
    have hp : InTriangle (W 7) (W 8) (W 9) (W 3) := ⟨Bracket.read_sound (b := (8,9,7)) (sg := true) ht18 (by decide), Bracket.read_sound (b := (9,3,7)) (sg := true) ht18 (by decide), Bracket.read_sound (b := (3,8,7)) (sg := true) ht18 (by decide)⟩
    have hout : ¬ InTriangle (W 6) (W 8) (W 9) (W 3) := by
      intro hq
      have hc := p.two_triangle_cost (i := 3) (j := 6) (k := 2) (by decide) (by decide) (by decide) hq hp
      have hcap := p.long_triangle_caps.2.2.2.2.1
      rw [sarea_cycle (V 2) (V 3) (V 6)] at hc
      exact (hcap.trans (by norm_num : (69/100:ℝ) < 347/500)).not_ge hc
    have h := negative_of_triangle_outside hout
      (p.actual_noncollinear 8 9 6 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (9,3,6)) (sg := true) ht18 (by decide)) (Bracket.read_sound (b := (3,8,6)) (sg := true) ht18 (by decide))
    apply Bracket.fact_intro (8,9,6) false
    exact h
  let tb19 := (Bracket.fact (8,9,6) false) :: tb18
  have ht19 : AllHold (SFact.Holds W) tb19 :=
    List.forall_mem_cons.mpr ⟨hf18,ht18⟩
  have hf19 : SFact.Holds W (Bracket.fact (6,1,8) true) :=
    Plucker.infer_sound (p := ⟨6,0,1,8,9⟩) ht19
      (by decide : Plucker.infer ⟨6,0,1,8,9⟩ tb19 = some (Bracket.fact (6,1,8) true))
  let tb20 := (Bracket.fact (6,1,8) true) :: tb19
  have ht20 : AllHold (SFact.Holds W) tb20 :=
    List.forall_mem_cons.mpr ⟨hf19,ht19⟩
  exact ht20

def seeds : List Endpoint := [⟨148, false, (189/251)⟩, ⟨458, false, (9702409/25100000)⟩, ⟨389, false, (69/100)⟩, ⟨369, false, (19072942889519/31375000000000)⟩, ⟨136, false, (5083733618019269/7875125000000000)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨349, false, (26011502391/31500500000)⟩, ⟨134, false, (220/251)⟩, ⟨345, false, (7270261383/15625000000)⟩, ⟨249, false, (220/251)⟩, ⟨248, false, (41580/63001)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (41186462732701/62750000000000)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (41186462732701/62750000000000)⟩, ⟨13, false, (41580/63001)⟩, ⟨34, false, (6582772851/7875125000)⟩, ⟨24, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨689, true, (93/1000)⟩, ⟨189, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨489, true, (279/1000)⟩, ⟨478, true, (279/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨139, true, (93/1000)⟩, ⟨359, true, (279/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (8354738617/15625000000)⟩, ⟨349, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (279/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (279/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨258, true, (279/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (279/1000)⟩, ⟨125, true, (21563537267299/62750000000000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (267493/500000)⟩, ⟨238, true, (93/1000)⟩, ⟨235, true, (279/1000)⟩, ⟨234, true, (279/1000)⟩, ⟨89, true, (279/1000)⟩, ⟨69, true, (279/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨59, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨49, true, (279/1000)⟩, ⟨48, true, (279/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨14, true, (279/1000)⟩, ⟨45, true, (279/1000)⟩, ⟨35, true, (67073863/125500000)⟩, ⟨34, true, (21547838481427/62750000000000)⟩, ⟨29, true, (93/1000)⟩, ⟨28, true, (93/1000)⟩, ⟨27, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (5491363033/31500500000)⟩, ⟨24, true, (5491363033/31500500000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : UpperPlacement a h b c e f X) (hbox : BoundsRmmmpm.Stage1.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (4,1,8) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmpm.Stage1.terminalBox 4 1 8 true
              [(-1,[11]), (-1,[5, 10]), (1,[5]), (1,[3, 10])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,5,8) true (9702409/25100000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmpm.Stage1.terminalBox 4 5 8 true
              [(1,[4, 11]), (-1,[3, 4]), (-1,[11]), (-1,[10]), (1,[]), (1,[3, 10])] ((9702409/25100000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,8,9) true (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.2.2.2.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cap_seed hs (3,6,9) true (19072942889519/31375000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmpm.Stage1.terminalBox 3 6 9 true
              [(1,[6, 13]), (-1,[2, 13]), (-1,[7, 12]), (1,[2, 7])] ((19072942889519/31375000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,1,6) false (5083733618019269/7875125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmpm.Stage1.terminalBox 3 1 6 false
              [(1,[2, 7]), (1,[5, 6]), (-1,[2, 5])] ((5083733618019269/7875125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,9) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmpm.Stage1.terminalBox 3 5 9 true
              [(1,[4, 13]), (-1,[2, 13]), (-1,[12]), (1,[2])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,1) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmpm.Stage1.terminalBox 3 5 1 true
              [(1,[4, 5]), (-1,[2, 5]), (1,[2])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,9) true (26011502391/31500500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmpm.Stage1.terminalBox 3 4 9 true
              [(1,[13]), (-1,[2, 13]), (-1,[3, 12]), (1,[2, 3])] ((26011502391/31500500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,1) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmpm.Stage1.terminalBox 3 4 1 true
              [(1,[5]), (-1,[2, 5]), (1,[2, 3])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,5) true (7270261383/15625000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmpm.Stage1.terminalBox 3 4 5 true
              [(1,[]), (-1,[2]), (-1,[3, 4]), (1,[2, 3])] ((7270261383/15625000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,9) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmpm.Stage1.terminalBox 2 4 9 true
              [(1,[13]), (-1,[1, 13]), (-1,[3, 12]), (1,[1, 3])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,8) false (41580/63001) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmpm.Stage1.terminalBox 2 4 8 false
              [(-1,[11]), (1,[1, 11]), (1,[3, 10]), (-1,[1, 3])] ((41580/63001))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,1) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmpm.Stage1.terminalBox 2 4 1 true
              [(1,[5]), (-1,[1, 5]), (1,[1, 3])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,5) true (41186462732701/62750000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmpm.Stage1.terminalBox 2 4 5 true
              [(1,[]), (-1,[1]), (-1,[3, 4]), (1,[1, 3])] ((41186462732701/62750000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,9) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmpm.Stage1.terminalBox 2 3 9 true
              [(1,[2, 13]), (-1,[1, 13])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,1) true (41580/63001) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmpm.Stage1.terminalBox 2 3 1 true
              [(1,[2, 5]), (-1,[1, 5])] ((41580/63001))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,5) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmpm.Stage1.terminalBox 2 3 5 true
              [(1,[2]), (-1,[1])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,4) true (41580/63001) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmpm.Stage1.terminalBox 2 3 4 true
              [(1,[2, 3]), (-1,[1, 3])] ((41580/63001))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,8) false (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmpm.Stage1.terminalBox 0 5 8 false
              [(-1,[4, 11]), (1,[0, 4]), (1,[10]), (-1,[0, 10])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,1) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmpm.Stage1.terminalBox 0 4 1 true
              [(1,[5]), (-1,[0])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,5) true (41186462732701/62750000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmpm.Stage1.terminalBox 0 4 5 true
              [(1,[]), (-1,[0]), (-1,[3, 4]), (1,[0, 4])] ((41186462732701/62750000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,1) true (41580/63001) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmpm.Stage1.terminalBox 0 3 1 true
              [(1,[2, 5]), (-1,[0, 2])] ((41580/63001))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,4) true (6582772851/7875125000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmpm.Stage1.terminalBox 0 3 4 true
              [(1,[2, 3]), (-1,[0, 2]), (1,[0])] ((6582772851/7875125000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,4) true (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.2.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cost_seed p.domain hs (7,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (6,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,8,9) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,7,8) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (4,5,1) true (31/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmpm.Stage1.terminalBox 4 5 1 false
              [(-1,[4, 5]), (1,[3, 4]), (1,[5]), (-1,[])] ((-31/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,5,1) true (8354738617/15625000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmpm.Stage1.terminalBox 3 5 1 false
              [(-1,[4, 5]), (1,[2, 5]), (-1,[2])] ((-8354738617/15625000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,4,9) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,1) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,5) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,6) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,5,1) true (21563537267299/62750000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmpm.Stage1.terminalBox 2 5 1 false
              [(-1,[4, 5]), (1,[1, 5]), (-1,[1])] ((-21563537267299/62750000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,4,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,4,1) true (267493/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmpm.Stage1.terminalBox 2 4 1 false
              [(-1,[5]), (1,[1, 5]), (-1,[1, 3])] ((-267493/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,4) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,8,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,3,5) true (67073863/125500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmpm.Stage1.terminalBox 0 3 5 false
              [(-1,[2]), (1,[0, 2]), (-1,[0, 4])] ((-67073863/125500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,3,4) true (21547838481427/62750000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmpm.Stage1.terminalBox 0 3 4 false
              [(-1,[2, 3]), (1,[0, 2]), (-1,[0])] ((-21547838481427/62750000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,2,5) true (5491363033/31500500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmpm.Stage1.terminalBox 0 2 5 false
              [(-1,[1]), (1,[0, 1]), (-1,[0, 4])] ((-5491363033/31500500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,2,4) true (5491363033/31500500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmpm.Stage1.terminalBox 0 2 4 false
              [(-1,[1, 3]), (1,[0, 1]), (-1,[0])] ((-5491363033/31500500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def rel : Relation := Relation.fan (3,4,5) 6
def clause : Clause := [[(1,[345]), (-1,[346]), (-1,[456]), (-1,[356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C0

namespace C1
def rel : Relation := Relation.fan (3,4,9) 7
def clause : Clause := [[(1,[349]), (-1,[347]), (-1,[479]), (-1,[379])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.plucker ⟨2,0,3,4,1⟩
def clause : Clause := [[(-1,[23, 124]), (1,[24, 123]), (-1,[12, 234])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.plucker ⟨3,0,4,5,6⟩
def clause : Clause := [[(-1,[34, 356]), (-1,[35, 346]), (1,[36, 345])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨3,4,1,7,9⟩
def clause : Clause := [[(-1,[134, 379]), (-1,[347, 139]), (1,[349, 137])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨4,2,3,1,6⟩
def clause : Clause := [[(1,[234, 146]), (-1,[124, 346]), (-1,[246, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨4,2,3,1,9⟩
def clause : Clause := [[(-1,[234, 149]), (-1,[124, 349]), (1,[249, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨4,2,3,6,9⟩
def clause : Clause := [[(1,[234, 469]), (-1,[246, 349]), (-1,[249, 346])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨5,2,3,1,7⟩
def clause : Clause := [[(1,[235, 157]), (-1,[125, 357]), (-1,[257, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨5,2,3,1,9⟩
def clause : Clause := [[(-1,[235, 159]), (-1,[125, 359]), (1,[259, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨1,0,2,3,4⟩
def clause : Clause := [[(-1,[12, 134]), (1,[13, 124]), (-1,[14, 123])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.plucker ⟨1,0,3,4,9⟩
def clause : Clause := [[(-1,[13, 149]), (1,[14, 139]), (-1,[19, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.plucker ⟨1,3,4,6,7⟩
def clause : Clause := [[(-1,[134, 167]), (1,[136, 147]), (-1,[137, 146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.plucker ⟨6,2,3,4,5⟩
def clause : Clause := [[(1,[236, 456]), (-1,[246, 356]), (-1,[256, 346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.plucker ⟨7,3,4,8,9⟩
def clause : Clause := [[(-1,[347, 789]), (1,[378, 479]), (-1,[379, 478])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.plucker ⟨9,3,4,5,1⟩
def clause : Clause := [[(-1,[349, 159]), (1,[359, 149]), (-1,[139, 459])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.plucker ⟨9,3,4,7,8⟩
def clause : Clause := [[(-1,[349, 789]), (-1,[379, 489]), (1,[389, 479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.six 2 5 0 3 4 7
def clause : Clause := [[(-1,[34, 257]), (-1,[347, 25]), (-1,[47, 235]), (1,[37, 245])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.six 2 5 0 4 1 7
def clause : Clause := [[(-1,[14, 257]), (-1,[147, 25]), (1,[17, 245]), (-1,[47, 125])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.six 2 5 0 4 7 8
def clause : Clause := [[(-1,[47, 258]), (-1,[478, 25]), (1,[78, 245]), (-1,[48, 257])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.six 2 5 0 4 7 9
def clause : Clause := [[(-1,[47, 259]), (-1,[479, 25]), (1,[79, 245]), (-1,[49, 257])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.six 3 4 0 6 8 9
def clause : Clause := [[(1,[68, 349]), (-1,[689, 34]), (-1,[89, 346]), (-1,[69, 348])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.six 3 4 1 6 8 9
def clause : Clause := [[(1,[168, 349]), (-1,[689, 134]), (-1,[189, 346]), (-1,[169, 348])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.six 3 9 4 1 6 7
def clause : Clause := [[(-1,[146, 379]), (-1,[167, 349]), (-1,[467, 139]), (1,[147, 369])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.six 4 6 0 2 3 5
def clause : Clause := [[(-1,[23, 456]), (1,[235, 46]), (-1,[35, 246]), (-1,[25, 346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.six 1 6 3 4 7 9
def clause : Clause := [[(-1,[347, 169]), (1,[479, 136]), (-1,[379, 146]), (-1,[349, 167])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.six 6 7 3 4 5 1
def clause : Clause := [[(-1,[345, 167]), (-1,[145, 367]), (-1,[135, 467]), (1,[134, 567])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.six 6 7 3 4 1 9
def clause : Clause := [[(1,[134, 679]), (-1,[149, 367]), (-1,[139, 467]), (-1,[349, 167])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.six 6 8 2 3 4 1
def clause : Clause := [[(-1,[234, 168]), (1,[134, 268]), (-1,[124, 368]), (-1,[123, 468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.six 6 8 3 4 1 9
def clause : Clause := [[(-1,[134, 689]), (-1,[149, 368]), (-1,[139, 468]), (1,[349, 168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.six 7 9 2 3 4 1
def clause : Clause := [[(-1,[234, 179]), (1,[134, 279]), (-1,[124, 379]), (-1,[123, 479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.affine (0,3,4,6)
def clause : Clause := [[(1,[34]), (-1,[46]), (-1,[36]), (-1,[346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.affine (0,4,1,7)
def clause : Clause := [[(1,[14]), (-1,[17]), (-1,[47]), (-1,[147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.affine (0,4,6,8)
def clause : Clause := [[(-1,[46]), (-1,[68]), (1,[48]), (-1,[468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.affine (0,4,7,9)
def clause : Clause := [[(-1,[47]), (-1,[79]), (1,[49]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.affine (2,3,4,6)
def clause : Clause := [[(1,[234]), (-1,[246]), (-1,[236]), (-1,[346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.affine (2,4,6,8)
def clause : Clause := [[(-1,[246]), (-1,[268]), (1,[248]), (-1,[468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.affine (2,5,6,7)
def clause : Clause := [[(1,[256]), (-1,[267]), (-1,[257]), (-1,[567])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C37

namespace C38
def rel : Relation := Relation.affine (3,1,6,7)
def clause : Clause := [[(1,[136]), (-1,[367]), (-1,[137]), (-1,[167])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C38

namespace C39
def rel : Relation := Relation.affine (3,7,8,9)
def clause : Clause := [[(-1,[378]), (1,[389]), (-1,[379]), (-1,[789])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C39

namespace C40
def rel : Relation := Relation.quad (2,8,4,5) [6, 7] true
def clause : Clause := [(rel.index facts true).getD []]
end C40

namespace C41
def rel : Relation := Relation.supportPent (0,1,9,5,4) false
def clause : Clause := [(rel.index facts true).getD []]
end C41

namespace C42
def rel : Relation := Relation.supportPent (8,7,9,5,4) false
def clause : Clause := [(rel.index facts true).getD []]
end C42

namespace C43
def terms : SignedPoly := [(1,[(2,3,1)]),(-1,[(2,3,4)])]
def clause : Clause := [(terms.index facts).getD []]
end C43

namespace C44
def terms : SignedPoly := [(1,[]),(-1,[(1,3,4)]),(-1,[(1,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C44

namespace C45
def terms : SignedPoly := [(1,[]),(-1,[(1,3,5)]),(-1,[(3,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C45

namespace C46
def rel : Relation := Relation.fan (0,3,4) 6
def clause : Clause := [[(1,[34]), (-1,[36]), (-1,[346]), (-1,[46])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C46

namespace C47
def rel : Relation := Relation.fan (0,4,5) 7
def clause : Clause := [[(1,[45]), (-1,[47]), (-1,[457]), (-1,[57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C47

namespace C48
def rel : Relation := Relation.fan (0,4,1) 7
def clause : Clause := [[(1,[14]), (-1,[47]), (-1,[147]), (-1,[17])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C48

namespace C49
def rel : Relation := Relation.fan (0,4,9) 7
def clause : Clause := [[(1,[49]), (-1,[47]), (-1,[479]), (-1,[79])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C49

namespace C50
def rel : Relation := Relation.fan (0,6,9) 7
def clause : Clause := [[(1,[69]), (-1,[67]), (-1,[679]), (-1,[79])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C50

namespace C51
def rel : Relation := Relation.fan (0,8,9) 7
def clause : Clause := [[(1,[89]), (-1,[78]), (-1,[789]), (-1,[79])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C51

namespace C52
def rel : Relation := Relation.fan (2,3,4) 6
def clause : Clause := [[(1,[234]), (-1,[236]), (-1,[346]), (-1,[246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C52

namespace C53
def rel : Relation := Relation.fan (2,4,5) 7
def clause : Clause := [[(1,[245]), (-1,[247]), (-1,[457]), (-1,[257])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C53

namespace C54
def rel : Relation := Relation.fan (2,5,8) 7
def clause : Clause := [[(1,[258]), (-1,[257]), (-1,[578]), (-1,[278])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C54

namespace C55
def rel : Relation := Relation.fan (2,1,6) 7
def clause : Clause := [[(1,[126]), (-1,[127]), (-1,[167]), (-1,[267])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C55

namespace C56
def rel : Relation := Relation.fan (3,1,6) 7
def clause : Clause := [[(1,[136]), (-1,[137]), (-1,[167]), (-1,[367])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C56

namespace C57
def rel : Relation := Relation.fan (3,8,9) 7
def clause : Clause := [[(1,[389]), (-1,[378]), (-1,[789]), (-1,[379])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C57

namespace C58
def rel : Relation := Relation.plucker ⟨3,2,4,1,9⟩
def clause : Clause := [[(-1,[234, 139]), (-1,[123, 349]), (1,[239, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C58

namespace C59
def rel : Relation := Relation.plucker ⟨5,0,4,1,9⟩
def clause : Clause := [[(-1,[45, 159]), (-1,[15, 459]), (1,[59, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C59

namespace C60
def rel : Relation := Relation.plucker ⟨5,2,4,1,9⟩
def clause : Clause := [[(-1,[245, 159]), (-1,[125, 459]), (1,[259, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C60

namespace C61
def rel : Relation := Relation.plucker ⟨1,3,4,5,9⟩
def clause : Clause := [[(-1,[134, 159]), (1,[135, 149]), (-1,[139, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C61

namespace C62
def rel : Relation := Relation.six 0 4 3 1 6 7
def clause : Clause := [[(-1,[136, 47]), (-1,[167, 34]), (1,[367, 14]), (-1,[137, 46])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C62

namespace C63
def rel : Relation := Relation.six 3 9 2 4 7 8
def clause : Clause := [[(-1,[247, 389]), (-1,[478, 239]), (1,[278, 349]), (-1,[248, 379])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C63

namespace C64
def rel : Relation := Relation.six 4 7 0 2 5 8
def clause : Clause := [[(-1,[25, 478]), (-1,[258, 47]), (1,[58, 247]), (-1,[28, 457])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C64

namespace C65
def rel : Relation := Relation.six 4 9 0 2 5 7
def clause : Clause := [[(-1,[25, 479]), (-1,[257, 49]), (1,[57, 249]), (-1,[27, 459])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C65

namespace C66
def rel : Relation := Relation.affine (0,4,5,7)
def clause : Clause := [[(1,[45]), (-1,[57]), (-1,[47]), (-1,[457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C66

namespace C67
def rel : Relation := Relation.affine (2,4,5,7)
def clause : Clause := [[(1,[245]), (-1,[257]), (-1,[247]), (-1,[457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C67

namespace C68
def rel : Relation := Relation.affine (2,4,7,9)
def clause : Clause := [[(-1,[247]), (-1,[279]), (1,[249]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C68

namespace C69
def rel : Relation := Relation.affine (2,5,7,8)
def clause : Clause := [[(-1,[257]), (-1,[278]), (1,[258]), (-1,[578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C69

namespace C70
def rel : Relation := Relation.affine (3,4,6,7)
def clause : Clause := [[(-1,[346]), (-1,[367]), (1,[347]), (-1,[467])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C70

namespace C71
def rel : Relation := Relation.affine (2,7,8,9)
def clause : Clause := [[(-1,[278]), (1,[289]), (-1,[279]), (-1,[789])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C71

namespace C72
def rel : Relation := Relation.fan (2,6,9) 7
def clause : Clause := [[(1,[269]), (-1,[267]), (-1,[679]), (-1,[279])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C72

namespace C73
def rel : Relation := Relation.plucker ⟨3,2,4,1,6⟩
def clause : Clause := [[(-1,[234, 136]), (-1,[123, 346]), (1,[236, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C73

namespace C74
def rel : Relation := Relation.six 0 7 2 3 4 1
def clause : Clause := [[(-1,[234, 17]), (-1,[134, 27]), (1,[124, 37]), (-1,[123, 47])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C74

namespace C75
def rel : Relation := Relation.six 3 4 2 6 8 9
def clause : Clause := [[(1,[268, 349]), (-1,[689, 234]), (-1,[289, 346]), (-1,[269, 348])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C75

namespace C76
def rel : Relation := Relation.fan (0,1,6) 7
def clause : Clause := [[(1,[16]), (-1,[17]), (-1,[167]), (-1,[67])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C76

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause, C63.clause, C64.clause, C65.clause, C66.clause, C67.clause, C68.clause, C69.clause, C70.clause, C71.clause, C72.clause, C73.clause, C74.clause, C75.clause, C76.clause]
theorem clauses_hold (p : UpperPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel true (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel true (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel true (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel false (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel false (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel true (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel true (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel false (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel true (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel true (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel false (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel false (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel true (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel true (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel false (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel true (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel false (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel true (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel true (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel true (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel false (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel false (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel false (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel true (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel true (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel false (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel true (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel false (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel true (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel true (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel false (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel true (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel true (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel true (by decide) (by decide +kernel)),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel false (by decide) (by decide +kernel)),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel true (by decide) (by decide +kernel)),
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel true (by decide) (by decide +kernel)),
    (by rw [← C37.index_eq]; exact equation_clause hs C37.rel false (by decide) (by decide +kernel)),
    (by rw [← C38.index_eq]; exact equation_clause hs C38.rel false (by decide) (by decide +kernel)),
    (by rw [← C39.index_eq]; exact equation_clause hs C39.rel true (by decide) (by decide +kernel)),
    quad_cost_clause p.domain hs (2,8,4,5) [6, 7] true (by decide +kernel),
    support_pent_clause p.domain hs (0,1,9,5,4) false (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (8,7,9,5,4) false (by decide +kernel) (by decide +kernel),
    signed_clause hs C43.terms (by simpa [C43.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.1) (by decide +kernel),
    signed_clause hs C44.terms (by
      have h := p.upper_area.1
      norm_num [C44.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    signed_clause hs C45.terms (by
      have h := p.upper_area.2
      norm_num [C45.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    (by rw [← C46.index_eq]; exact equation_clause hs C46.rel true (by decide) (by decide +kernel)),
    (by rw [← C47.index_eq]; exact equation_clause hs C47.rel true (by decide) (by decide +kernel)),
    (by rw [← C48.index_eq]; exact equation_clause hs C48.rel true (by decide) (by decide +kernel)),
    (by rw [← C49.index_eq]; exact equation_clause hs C49.rel true (by decide) (by decide +kernel)),
    (by rw [← C50.index_eq]; exact equation_clause hs C50.rel true (by decide) (by decide +kernel)),
    (by rw [← C51.index_eq]; exact equation_clause hs C51.rel true (by decide) (by decide +kernel)),
    (by rw [← C52.index_eq]; exact equation_clause hs C52.rel true (by decide) (by decide +kernel)),
    (by rw [← C53.index_eq]; exact equation_clause hs C53.rel true (by decide) (by decide +kernel)),
    (by rw [← C54.index_eq]; exact equation_clause hs C54.rel false (by decide) (by decide +kernel)),
    (by rw [← C55.index_eq]; exact equation_clause hs C55.rel false (by decide) (by decide +kernel)),
    (by rw [← C56.index_eq]; exact equation_clause hs C56.rel false (by decide) (by decide +kernel)),
    (by rw [← C57.index_eq]; exact equation_clause hs C57.rel true (by decide) (by decide +kernel)),
    (by rw [← C58.index_eq]; exact equation_clause hs C58.rel false (by decide) (by decide +kernel)),
    (by rw [← C59.index_eq]; exact equation_clause hs C59.rel true (by decide) (by decide +kernel)),
    (by rw [← C60.index_eq]; exact equation_clause hs C60.rel true (by decide) (by decide +kernel)),
    (by rw [← C61.index_eq]; exact equation_clause hs C61.rel false (by decide) (by decide +kernel)),
    (by rw [← C62.index_eq]; exact equation_clause hs C62.rel true (by decide) (by decide +kernel)),
    (by rw [← C63.index_eq]; exact equation_clause hs C63.rel true (by decide) (by decide +kernel)),
    (by rw [← C64.index_eq]; exact equation_clause hs C64.rel false (by decide) (by decide +kernel)),
    (by rw [← C65.index_eq]; exact equation_clause hs C65.rel false (by decide) (by decide +kernel)),
    (by rw [← C66.index_eq]; exact equation_clause hs C66.rel true (by decide) (by decide +kernel)),
    (by rw [← C67.index_eq]; exact equation_clause hs C67.rel true (by decide) (by decide +kernel)),
    (by rw [← C68.index_eq]; exact equation_clause hs C68.rel false (by decide) (by decide +kernel)),
    (by rw [← C69.index_eq]; exact equation_clause hs C69.rel true (by decide) (by decide +kernel)),
    (by rw [← C70.index_eq]; exact equation_clause hs C70.rel false (by decide) (by decide +kernel)),
    (by rw [← C71.index_eq]; exact equation_clause hs C71.rel true (by decide) (by decide +kernel)),
    (by rw [← C72.index_eq]; exact equation_clause hs C72.rel true (by decide) (by decide +kernel)),
    (by rw [← C73.index_eq]; exact equation_clause hs C73.rel false (by decide) (by decide +kernel)),
    (by rw [← C74.index_eq]; exact equation_clause hs C74.rel false (by decide) (by decide +kernel)),
    (by rw [← C75.index_eq]; exact equation_clause hs C75.rel false (by decide) (by decide +kernel)),
    (by rw [← C76.index_eq]; exact equation_clause hs C76.rel false (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [9, 51, 46], ⟨456, false, (279297/1000000)⟩⟩, ⟨.polynomial 1, [8, 51, 41], ⟨479, false, (453749/1000000)⟩⟩, ⟨.polynomial 2, [87, 63, 84, 66, 25], ⟨123, true, (109711/1000000)⟩⟩, ⟨.polynomial 3, [80, 49, 79, 54, 12], ⟨36, true, (175457/1000000)⟩⟩, ⟨.polynomial 4, [56, 44, 54, 47, 11], ⟨137, true, (6849/62500)⟩⟩, ⟨.polynomial 5, [66, 56, 65, 57, 22], ⟨146, true, (86589/500000)⟩⟩, ⟨.polynomial 6, [70, 41, 67, 54, 14], ⟨249, true, (1133/2500)⟩⟩, ⟨.polynomial 7, [67, 55, 0, 58, 24], ⟨469, true, (161653/1000000)⟩⟩]
def state0 : List Endpoint := [⟨469, true, (161653/1000000)⟩, ⟨249, true, (1133/2500)⟩, ⟨146, true, (86589/500000)⟩, ⟨137, true, (6849/62500)⟩, ⟨36, true, (175457/1000000)⟩, ⟨123, true, (109711/1000000)⟩, ⟨479, false, (453749/1000000)⟩, ⟨456, false, (279297/1000000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [67, 53, 65, 55, 24], ⟨157, true, (54241/500000)⟩⟩, ⟨.polynomial 9, [72, 39, 68, 53, 15], ⟨259, true, (138989/1000000)⟩⟩, ⟨.polynomial 10, [92, 62, 84, 7, 22], ⟨13, true, (108559/1000000)⟩⟩, ⟨.polynomial 11, [0, 46, 79, 63, 30], ⟨139, true, (49561/500000)⟩⟩, ⟨.polynomial 12, [64, 41, 7, 6, 16], ⟨147, true, (64689/500000)⟩⟩, ⟨.polynomial 13, [73, 59, 71, 64, 12], ⟨236, true, (30967/250000)⟩⟩, ⟨.polynomial 14, [64, 38, 54, 46, 12], ⟨378, true, (114367/1000000)⟩⟩, ⟨.polynomial 15, [63, 45, 3, 51, 20], ⟨149, true, (24489/250000)⟩⟩]
def state1 : List Endpoint := [⟨149, true, (24489/250000)⟩, ⟨378, true, (114367/1000000)⟩, ⟨236, true, (30967/250000)⟩, ⟨147, true, (64689/500000)⟩, ⟨139, true, (49561/500000)⟩, ⟨13, true, (108559/1000000)⟩, ⟨259, true, (138989/1000000)⟩, ⟨157, true, (54241/500000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 16, [64, 40, 56, 47, 18], ⟨479, true, (131143/1000000)⟩⟩, ⟨.polynomial 17, [94, 74, 67, 100, 90, 80, 30], ⟨37, true, (10143/62500)⟩⟩, ⟨.polynomial 18, [92, 75, 5, 101, 91, 77, 31], ⟨17, true, (24517/200000)⟩⟩, ⟨.polynomial 19, [92, 75, 51, 102, 91, 76, 32], ⟨78, true, (38291/250000)⟩⟩, ⟨.polynomial 20, [93, 10, 3, 103, 91, 77, 33], ⟨79, true, (11757/125000)⟩⟩, ⟨.polynomial 21, [46, 98, 86, 72, 87, 70, 28], ⟨68, true, (101519/1000000)⟩⟩, ⟨.polynomial 22, [47, 74, 48, 73, 50, 71, 29], ⟨168, true, (9911/100000)⟩⟩, ⟨.polynomial 23, [17, 63, 52, 71, 57, 11, 26], ⟨147, true, (147829/1000000)⟩⟩]
def state2 : List Endpoint := [⟨147, true, (147829/1000000)⟩, ⟨168, true, (9911/100000)⟩, ⟨68, true, (101519/1000000)⟩, ⟨79, true, (11757/125000)⟩, ⟨78, true, (38291/250000)⟩, ⟨17, true, (24517/200000)⟩, ⟨37, true, (10143/62500)⟩, ⟨479, true, (131143/1000000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 24, [109, 62, 100, 84, 107, 75, 40], ⟨46, true, (49513/500000)⟩⟩, ⟨.polynomial 25, [75, 53, 65, 19, 73, 54, 29], ⟨479, true, (165123/1000000)⟩⟩, ⟨.polynomial 26, [79, 55, 65, 68, 73, 60, 34], ⟨567, true, (49721/500000)⟩⟩, ⟨.polynomial 27, [11, 69, 15, 61, 75, 56, 35], ⟨679, true, (94547/1000000)⟩⟩, ⟨.polynomial 28, [92, 5, 89, 69, 25, 61, 36], ⟨268, true, (99953/1000000)⟩⟩, ⟨.polynomial 29, [81, 54, 13, 70, 17, 62, 36], ⟨168, true, (100357/1000000)⟩⟩, ⟨.polynomial 30, [94, 57, 91, 70, 27, 4, 38], ⟨279, true, (26759/250000)⟩⟩, ⟨.polynomial 31, [27, 6, 82], ⟨34, true, (367483/1000000)⟩⟩]
def state3 : List Endpoint := [⟨34, true, (367483/1000000)⟩, ⟨279, true, (26759/250000)⟩, ⟨168, true, (100357/1000000)⟩, ⟨268, true, (99953/1000000)⟩, ⟨679, true, (94547/1000000)⟩, ⟨567, true, (49721/500000)⟩, ⟨479, true, (165123/1000000)⟩, ⟨46, true, (49513/500000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def kept4 : List Endpoint := [⟨34, true, (367483/1000000)⟩, ⟨279, true, (26759/250000)⟩, ⟨168, true, (100357/1000000)⟩, ⟨268, true, (99953/1000000)⟩, ⟨679, true, (94547/1000000)⟩, ⟨567, true, (49721/500000)⟩, ⟨479, true, (165123/1000000)⟩, ⟨46, true, (49513/500000)⟩, ⟨147, true, (147829/1000000)⟩, ⟨68, true, (101519/1000000)⟩, ⟨79, true, (11757/125000)⟩, ⟨78, true, (38291/250000)⟩, ⟨17, true, (24517/200000)⟩, ⟨37, true, (10143/62500)⟩, ⟨149, true, (24489/250000)⟩, ⟨378, true, (114367/1000000)⟩, ⟨236, true, (30967/250000)⟩, ⟨139, true, (49561/500000)⟩, ⟨157, true, (54241/500000)⟩, ⟨469, true, (161653/1000000)⟩, ⟨146, true, (86589/500000)⟩, ⟨137, true, (6849/62500)⟩, ⟨36, true, (175457/1000000)⟩, ⟨148, false, (189/251)⟩, ⟨458, false, (9702409/25100000)⟩, ⟨349, false, (26011502391/31500500000)⟩, ⟨134, false, (220/251)⟩, ⟨345, false, (7270261383/15625000000)⟩, ⟨249, false, (220/251)⟩, ⟨248, false, (41580/63001)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (41186462732701/62750000000000)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (41186462732701/62750000000000)⟩, ⟨13, false, (41580/63001)⟩, ⟨34, false, (6582772851/7875125000)⟩, ⟨789, true, (93/1000)⟩, ⟨689, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (279/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (8354738617/15625000000)⟩, ⟨349, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (279/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (279/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨125, true, (21563537267299/62750000000000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (267493/500000)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨59, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨45, true, (279/1000)⟩, ⟨35, true, (67073863/125500000)⟩, ⟨29, true, (93/1000)⟩, ⟨28, true, (93/1000)⟩, ⟨27, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (5491363033/31500500000)⟩, ⟨24, true, (5491363033/31500500000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked4 : references state3 [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 12, 13, 14, 16, 17, 18, 20, 23, 24, 26, 27, 28, 32, 33, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 56, 57, 61, 62, 64, 65, 66, 68, 69, 70, 71, 72, 73, 74, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 89, 91, 92, 93, 94, 99, 100, 101, 102, 105, 107, 108, 110, 111, 112, 113, 114, 115, 116, 117] = some kept4 := by decide +kernel

def steps4 : List Step := [⟨.polynomial 32, [75, 12, 8], ⟨14, true, (181707/500000)⟩⟩, ⟨.polynomial 33, [8, 10, 47], ⟨48, true, (58709/200000)⟩⟩, ⟨.polynomial 34, [77, 12, 8], ⟨49, true, (352179/1000000)⟩⟩, ⟨.polynomial 35, [19, 71, 64], ⟨234, true, (77467/250000)⟩⟩, ⟨.polynomial 36, [72, 7, 50], ⟨248, true, (285953/1000000)⟩⟩, ⟨.polynomial 37, [71, 69, 10], ⟨256, true, (142721/500000)⟩⟩, ⟨.polynomial 38, [27, 60, 49], ⟨136, true, (9237/31250)⟩⟩, ⟨.polynomial 39, [22, 59, 48], ⟨389, true, (300367/1000000)⟩⟩]
def state4 : List Endpoint := [⟨389, true, (300367/1000000)⟩, ⟨136, true, (9237/31250)⟩, ⟨256, true, (142721/500000)⟩, ⟨248, true, (285953/1000000)⟩, ⟨234, true, (77467/250000)⟩, ⟨49, true, (352179/1000000)⟩, ⟨48, true, (58709/200000)⟩, ⟨14, true, (181707/500000)⟩] ++ kept4
theorem checked4 : replayWithCorners facts clauses kept4 steps4 = some state4 := by
  decide +kernel

def steps5 : List Step := [⟨.polynomial 40, [32], ⟨258, true, (357449/1000000)⟩⟩, ⟨.polynomial 41, [8, 47], ⟨15, true, (130247/1000000)⟩⟩, ⟨.polynomial 42, [55, 34], ⟨578, true, (173577/1000000)⟩⟩, ⟨.polynomial 43, [7], ⟨123, true, (77467/250000)⟩⟩, ⟨.polynomial 44, [74], ⟨145, false, (153/500)⟩⟩, ⟨.polynomial 45, [76], ⟨135, false, (721/1000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 0,1, false⟩, [54, 75, 21, 36, 53, 51], ⟨16, false, (131639/200000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 2,6, false⟩, [53, 64, 89, 90, 96, 83, 9], ⟨267, true, (120267/1000000)⟩⟩]
def state5 : List Endpoint := [⟨267, true, (120267/1000000)⟩, ⟨16, false, (131639/200000)⟩, ⟨135, false, (721/1000)⟩, ⟨145, false, (153/500)⟩, ⟨123, true, (77467/250000)⟩, ⟨578, true, (173577/1000000)⟩, ⟨15, true, (130247/1000000)⟩, ⟨258, true, (357449/1000000)⟩] ++ state4
theorem checked5 : replayWithCorners facts clauses state4 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.barycentric ⟨(0,4,5), 7, 2,8, false⟩, [54, 65, 90, 91, 95, 11, 7], ⟨278, true, (157809/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 2,3, false⟩, [54, 25, 29, 92, 102, 13, 5], ⟨237, true, (15509/100000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 2,4, false⟩, [55, 26, 30, 93, 102, 87], ⟨247, true, (100299/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,1), 7, 4,5, false⟩, [4, 62, 90, 31, 95, 70, 69], ⟨457, true, (123591/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,7, true⟩, [55, 81, 88, 36, 100, 33, 95], ⟨67, true, (102763/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 2,1, false⟩, [56, 82, 89, 37, 54, 51], ⟨126, false, (722479/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 2,9, false⟩, [57, 83, 90, 38, 54, 50], ⟨269, false, (735583/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 3,1, false⟩, [58, 84, 91, 39, 11, 49], ⟨136, false, (117163/200000)⟩⟩]
def state6 : List Endpoint := [⟨136, false, (117163/200000)⟩, ⟨269, false, (735583/1000000)⟩, ⟨126, false, (722479/1000000)⟩, ⟨67, true, (102763/1000000)⟩, ⟨457, true, (123591/1000000)⟩, ⟨247, true, (100299/1000000)⟩, ⟨237, true, (15509/100000)⟩, ⟨278, true, (157809/1000000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.barycentric ⟨(2,3,4), 6, 5,1, false⟩, [59, 85, 92, 40, 91, 81, 75], ⟨156, true, (212467/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 1,9, true⟩, [59, 80, 91, 7, 90, 42, 69], ⟨179, true, (23439/250000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 0,1, true⟩, [57, 6, 92, 7, 108, 25, 16], ⟨17, true, (68503/500000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 0,9, true⟩, [58, 7, 93, 8, 105, 24, 100], ⟨79, true, (129723/1000000)⟩⟩, ⟨.barycentric ⟨(2,6,9), 7, 3,8, false⟩, [5, 32, 29, 12, 98, 81, 20], ⟨378, true, (15863/125000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 0,2, false⟩, [56, 79, 85, 90, 114, 113, 112], ⟨26, true, (125509/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 0,3, false⟩, [57, 80, 86, 91, 30, 107], ⟨36, true, (11267/62500)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 0,1, false⟩, [57, 51, 24, 92, 70, 68], ⟨16, false, (327359/500000)⟩⟩]
def state7 : List Endpoint := [⟨16, false, (327359/500000)⟩, ⟨36, true, (11267/62500)⟩, ⟨26, true, (125509/1000000)⟩, ⟨378, true, (15863/125000)⟩, ⟨79, true, (129723/1000000)⟩, ⟨17, true, (68503/500000)⟩, ⟨179, true, (23439/250000)⟩, ⟨156, true, (212467/1000000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def kept8 : List Endpoint := [⟨16, false, (327359/500000)⟩, ⟨36, true, (11267/62500)⟩, ⟨26, true, (125509/1000000)⟩, ⟨378, true, (15863/125000)⟩, ⟨79, true, (129723/1000000)⟩, ⟨17, true, (68503/500000)⟩, ⟨179, true, (23439/250000)⟩, ⟨156, true, (212467/1000000)⟩, ⟨136, false, (117163/200000)⟩, ⟨269, false, (735583/1000000)⟩, ⟨126, false, (722479/1000000)⟩, ⟨67, true, (102763/1000000)⟩, ⟨247, true, (100299/1000000)⟩, ⟨278, true, (157809/1000000)⟩, ⟨267, true, (120267/1000000)⟩, ⟨135, false, (721/1000)⟩, ⟨145, false, (153/500)⟩, ⟨123, true, (77467/250000)⟩, ⟨578, true, (173577/1000000)⟩, ⟨15, true, (130247/1000000)⟩, ⟨136, true, (9237/31250)⟩, ⟨248, true, (285953/1000000)⟩, ⟨234, true, (77467/250000)⟩, ⟨48, true, (58709/200000)⟩, ⟨168, true, (100357/1000000)⟩, ⟨679, true, (94547/1000000)⟩, ⟨479, true, (165123/1000000)⟩, ⟨46, true, (49513/500000)⟩, ⟨147, true, (147829/1000000)⟩, ⟨78, true, (38291/250000)⟩, ⟨149, true, (24489/250000)⟩, ⟨139, true, (49561/500000)⟩, ⟨157, true, (54241/500000)⟩, ⟨469, true, (161653/1000000)⟩, ⟨146, true, (86589/500000)⟩, ⟨148, false, (189/251)⟩, ⟨349, false, (26011502391/31500500000)⟩, ⟨134, false, (220/251)⟩, ⟨345, false, (7270261383/15625000000)⟩, ⟨249, false, (220/251)⟩, ⟨248, false, (41580/63001)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (41186462732701/62750000000000)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (41186462732701/62750000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨689, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (279/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (8354738617/15625000000)⟩, ⟨349, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (279/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (279/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨125, true, (21563537267299/62750000000000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (267493/500000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨35, true, (67073863/125500000)⟩, ⟨29, true, (93/1000)⟩, ⟨28, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (5491363033/31500500000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked8 : references state7 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 15, 16, 18, 19, 20, 21, 22, 25, 27, 28, 30, 34, 36, 38, 39, 40, 43, 46, 49, 50, 51, 52, 55, 57, 58, 59, 60, 61, 62, 63, 66, 67, 68, 69, 70, 73, 74, 75, 76, 77, 78, 79, 80, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 97, 98, 99, 100, 101, 102, 104, 106, 107, 109, 110, 111, 114, 115, 117] = some kept8 := by decide +kernel

def steps8 : List Step := [⟨.barycentric ⟨(3,4,1), 6, 3,9, false⟩, [37, 34, 20, 67, 36, 31], ⟨369, false, (112893/200000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 2,1, true⟩, [37, 27, 59, 67, 18, 75, 71], ⟨127, true, (37229/200000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 3,1, true⟩, [38, 28, 60, 68, 70, 33], ⟨137, true, (27913/250000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,2, false⟩, [18, 35, 0, 64, 87, 86, 85], ⟨27, true, (105593/1000000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 4,5, false⟩, [12, 54, 64, 1, 73, 61, 60], ⟨457, true, (127371/1000000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 4,9, false⟩, [13, 55, 65, 2, 69, 35, 38], ⟨479, true, (2559/12500)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 5,1, false⟩, [14, 56, 66, 3, 69, 13], ⟨157, true, (6269/50000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 6, 2,3, false⟩, [42, 31, 60, 41, 29, 24, 82], ⟨236, true, (9293/62500)⟩⟩]
def state8 : List Endpoint := [⟨236, true, (9293/62500)⟩, ⟨157, true, (6269/50000)⟩, ⟨479, true, (2559/12500)⟩, ⟨457, true, (127371/1000000)⟩, ⟨27, true, (105593/1000000)⟩, ⟨137, true, (27913/250000)⟩, ⟨127, true, (37229/200000)⟩, ⟨369, false, (112893/200000)⟩] ++ kept8
theorem checked8 : replayWithCorners facts clauses kept8 steps8 = some state8 := by
  decide +kernel

def steps9 : List Step := [⟨.polynomial 46, [9, 35, 75], ⟨34, true, (186149/500000)⟩⟩, ⟨.polynomial 47, [87, 86, 4], ⟨45, true, (313371/1000000)⟩⟩, ⟨.polynomial 48, [88, 15, 38], ⟨14, true, (75567/200000)⟩⟩, ⟨.polynomial 49, [89, 15, 5], ⟨49, true, (427443/1000000)⟩⟩, ⟨.polynomial 50, [23, 16, 37], ⟨69, true, (327033/1000000)⟩⟩, ⟨.polynomial 51, [42, 17, 61], ⟨89, true, (375887/1000000)⟩⟩, ⟨.polynomial 52, [6, 87, 81], ⟨234, true, (10459/31250)⟩⟩, ⟨.polynomial 53, [27, 86, 10], ⟨245, true, (32067/100000)⟩⟩]
def state9 : List Endpoint := [⟨245, true, (32067/100000)⟩, ⟨234, true, (10459/31250)⟩, ⟨89, true, (375887/1000000)⟩, ⟨69, true, (327033/1000000)⟩, ⟨49, true, (427443/1000000)⟩, ⟨14, true, (75567/200000)⟩, ⟨45, true, (313371/1000000)⟩, ⟨34, true, (186149/500000)⟩] ++ state8
theorem checked9 : replayWithCorners facts clauses state8 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.polynomial 54, [87, 29, 34], ⟨258, true, (212193/500000)⟩⟩, ⟨.polynomial 55, [15, 31, 67], ⟨126, true, (99853/250000)⟩⟩, ⟨.polynomial 56, [15, 78, 68], ⟨136, true, (74413/250000)⟩⟩, ⟨.polynomial 57, [22, 77, 67], ⟨389, true, (39113/125000)⟩⟩, ⟨.polynomial 3, [11, 82, 99, 87, 58], ⟨36, true, (90617/500000)⟩⟩, ⟨.polynomial 58, [6, 52, 38, 85, 58], ⟨239, true, (177/625)⟩⟩, ⟨.polynomial 59, [12, 73, 41, 77, 38], ⟨59, true, (5393/40000)⟩⟩, ⟨.polynomial 60, [7, 74, 95, 78, 39], ⟨259, true, (100949/500000)⟩⟩]
def state10 : List Endpoint := [⟨259, true, (100949/500000)⟩, ⟨59, true, (5393/40000)⟩, ⟨239, true, (177/625)⟩, ⟨36, true, (90617/500000)⟩, ⟨389, true, (39113/125000)⟩, ⟨136, true, (74413/250000)⟩, ⟨126, true, (99853/250000)⟩, ⟨258, true, (212193/500000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.polynomial 10, [106, 92, 13, 41, 65], ⟨13, true, (207213/1000000)⟩⟩, ⟨.polynomial 11, [0, 55, 101, 93, 71], ⟨139, true, (11267/100000)⟩⟩, ⟨.polynomial 61, [94, 77, 0, 83, 41], ⟨149, true, (108817/1000000)⟩⟩, ⟨.polynomial 62, [8, 105, 77, 18, 24, 54, 73], ⟨367, true, (97427/1000000)⟩⟩, ⟨.polynomial 18, [17, 99, 56, 111, 106, 100, 70], ⟨17, true, (141489/1000000)⟩⟩, ⟨.polynomial 19, [107, 12, 81, 112, 52, 100, 71], ⟨78, true, (7033/40000)⟩⟩, ⟨.polynomial 20, [108, 6, 24, 113, 18, 101, 72], ⟨79, true, (17943/125000)⟩⟩, ⟨.polynomial 21, [80, 22, 17, 98, 18, 96, 67], ⟨68, true, (15137/125000)⟩⟩]
def state11 : List Endpoint := [⟨68, true, (15137/125000)⟩, ⟨79, true, (17943/125000)⟩, ⟨78, true, (7033/40000)⟩, ⟨17, true, (141489/1000000)⟩, ⟨367, true, (97427/1000000)⟩, ⟨149, true, (108817/1000000)⟩, ⟨139, true, (11267/100000)⟩, ⟨13, true, (207213/1000000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.polynomial 63, [44, 12, 84, 10, 53, 90, 68], ⟨278, true, (82949/500000)⟩⟩, ⟨.polynomial 23, [67, 91, 83, 97, 87, 7, 32], ⟨147, true, (161437/1000000)⟩⟩, ⟨.polynomial 64, [117, 86, 17, 112, 115, 29, 79], ⟨247, true, (57017/500000)⟩⟩, ⟨.polynomial 65, [118, 29, 106, 23, 31, 90, 74], ⟨57, true, (48637/500000)⟩⟩, ⟨.polynomial 27, [9, 8, 10, 90, 100, 86, 73], ⟨679, true, (48843/500000)⟩⟩, ⟨.polynomial 28, [22, 61, 111, 96, 54, 90, 74], ⟨268, true, (31991/250000)⟩⟩, ⟨.polynomial 29, [106, 87, 11, 97, 12, 91, 74], ⟨168, true, (51553/500000)⟩⟩, ⟨.polynomial 30, [24, 45, 113, 97, 56, 33, 76], ⟨279, true, (164939/1000000)⟩⟩]
def state12 : List Endpoint := [⟨279, true, (164939/1000000)⟩, ⟨168, true, (51553/500000)⟩, ⟨268, true, (31991/250000)⟩, ⟨679, true, (48843/500000)⟩, ⟨57, true, (48637/500000)⟩, ⟨247, true, (57017/500000)⟩, ⟨147, true, (161437/1000000)⟩, ⟨278, true, (82949/500000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def kept13 : List Endpoint := [⟨279, true, (164939/1000000)⟩, ⟨168, true, (51553/500000)⟩, ⟨268, true, (31991/250000)⟩, ⟨679, true, (48843/500000)⟩, ⟨57, true, (48637/500000)⟩, ⟨247, true, (57017/500000)⟩, ⟨147, true, (161437/1000000)⟩, ⟨278, true, (82949/500000)⟩, ⟨68, true, (15137/125000)⟩, ⟨79, true, (17943/125000)⟩, ⟨78, true, (7033/40000)⟩, ⟨17, true, (141489/1000000)⟩, ⟨367, true, (97427/1000000)⟩, ⟨149, true, (108817/1000000)⟩, ⟨139, true, (11267/100000)⟩, ⟨13, true, (207213/1000000)⟩, ⟨59, true, (5393/40000)⟩, ⟨239, true, (177/625)⟩, ⟨36, true, (90617/500000)⟩, ⟨389, true, (39113/125000)⟩, ⟨126, true, (99853/250000)⟩, ⟨234, true, (10459/31250)⟩, ⟨236, true, (9293/62500)⟩, ⟨157, true, (6269/50000)⟩, ⟨479, true, (2559/12500)⟩, ⟨457, true, (127371/1000000)⟩, ⟨27, true, (105593/1000000)⟩, ⟨127, true, (37229/200000)⟩, ⟨16, false, (327359/500000)⟩, ⟨26, true, (125509/1000000)⟩, ⟨156, true, (212467/1000000)⟩, ⟨269, false, (735583/1000000)⟩, ⟨126, false, (722479/1000000)⟩, ⟨67, true, (102763/1000000)⟩, ⟨135, false, (721/1000)⟩, ⟨145, false, (153/500)⟩, ⟨578, true, (173577/1000000)⟩, ⟨46, true, (49513/500000)⟩, ⟨146, true, (86589/500000)⟩, ⟨148, false, (189/251)⟩, ⟨349, false, (26011502391/31500500000)⟩, ⟨134, false, (220/251)⟩, ⟨345, false, (7270261383/15625000000)⟩, ⟨249, false, (220/251)⟩, ⟨248, false, (41580/63001)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (41186462732701/62750000000000)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (41186462732701/62750000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨689, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (279/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (8354738617/15625000000)⟩, ⟨349, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (279/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨125, true, (21563537267299/62750000000000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (267493/500000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨35, true, (67073863/125500000)⟩, ⟨29, true, (93/1000)⟩, ⟨28, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (5491363033/31500500000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked13 : references state12 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17, 18, 19, 20, 22, 25, 32, 33, 34, 35, 36, 38, 40, 42, 47, 49, 50, 51, 55, 56, 58, 67, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 101, 102, 103, 104, 105, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 118, 119, 120, 121, 122, 123, 124] = some kept13 := by decide +kernel

def steps13 : List Step := [⟨.polynomial 31, [18, 37, 69], ⟨34, true, (18663/50000)⟩⟩, ⟨.polynomial 66, [80, 5, 26], ⟨45, true, (63529/200000)⟩⟩, ⟨.polynomial 32, [81, 13, 8], ⟨14, true, (197963/500000)⟩⟩, ⟨.polynomial 33, [40, 11, 60], ⟨48, true, (156561/500000)⟩⟩, ⟨.polynomial 34, [83, 13, 28], ⟨49, true, (27579/62500)⟩⟩, ⟨.polynomial 67, [10, 78, 30], ⟨245, true, (66881/200000)⟩⟩, ⟨.polynomial 36, [81, 8, 63], ⟨248, true, (78491/250000)⟩⟩, ⟨.polynomial 68, [12, 7, 31], ⟨249, true, (483693/1000000)⟩⟩]
def state13 : List Endpoint := [⟨249, true, (483693/1000000)⟩, ⟨248, true, (78491/250000)⟩, ⟨245, true, (66881/200000)⟩, ⟨49, true, (27579/62500)⟩, ⟨48, true, (156561/500000)⟩, ⟨14, true, (197963/500000)⟩, ⟨45, true, (63529/200000)⟩, ⟨34, true, (18663/50000)⟩] ++ kept13
theorem checked13 : replayWithCorners facts clauses kept13 steps13 = some state13 := by
  decide +kernel

def steps14 : List Step := [⟨.polynomial 69, [81, 15, 44], ⟨258, true, (17299/40000)⟩⟩, ⟨.polynomial 70, [78, 21, 67], ⟨347, true, (283427/1000000)⟩⟩, ⟨.polynomial 41, [7, 61], ⟨15, true, (141899/1000000)⟩⟩, ⟨.polynomial 43, [32], ⟨123, true, (10459/31250)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 2,8, false⟩, [63, 37, 16, 91, 94, 5, 3], ⟨278, true, (173847/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 2,3, false⟩, [63, 19, 24, 92, 98, 34, 1], ⟨237, true, (21033/125000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 2,6, false⟩, [64, 20, 25, 93, 43, 89, 34], ⟨267, true, (68907/500000)⟩⟩, ⟨.barycentric ⟨(0,6,1), 7, 4,5, false⟩, [43, 69, 48, 26, 13, 76, 75], ⟨457, true, (64849/500000)⟩⟩]
def state14 : List Endpoint := [⟨457, true, (64849/500000)⟩, ⟨267, true, (68907/500000)⟩, ⟨237, true, (21033/125000)⟩, ⟨278, true, (173847/1000000)⟩, ⟨123, true, (10459/31250)⟩, ⟨15, true, (141899/1000000)⟩, ⟨347, true, (283427/1000000)⟩, ⟨258, true, (17299/40000)⟩] ++ state13
theorem checked14 : replayWithCorners facts clauses state13 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.barycentric ⟨(2,3,4), 6, 3,1, false⟩, [64, 85, 91, 38, 4, 57], ⟨136, false, (582317/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 3,9, false⟩, [65, 86, 92, 39, 34, 57], ⟨369, false, (553129/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 4,9, false⟩, [66, 87, 93, 40, 10, 85], ⟨469, true, (3319/20000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 1,9, true⟩, [66, 83, 92, 5, 91, 33, 74], ⟨179, true, (95429/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 0,9, true⟩, [66, 4, 93, 25, 101, 15, 36], ⟨79, true, (37403/250000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 0,7, true⟩, [65, 78, 23, 96, 47, 100, 31], ⟨67, true, (21289/200000)⟩⟩, ⟨.barycentric ⟨(2,6,1), 7, 4,5, false⟩, [54, 76, 7, 49, 16, 83, 82], ⟨457, true, (129893/1000000)⟩⟩, ⟨.barycentric ⟨(2,6,9), 7, 3,8, false⟩, [54, 26, 23, 8, 100, 86, 42], ⟨378, true, (134199/1000000)⟩⟩]
def state15 : List Endpoint := [⟨378, true, (134199/1000000)⟩, ⟨457, true, (129893/1000000)⟩, ⟨67, true, (21289/200000)⟩, ⟨79, true, (37403/250000)⟩, ⟨179, true, (95429/1000000)⟩, ⟨469, true, (3319/20000)⟩, ⟨369, false, (553129/1000000)⟩, ⟨136, false, (582317/1000000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.barycentric ⟨(3,4,5), 6, 0,3, false⟩, [66, 84, 89, 93, 23, 104], ⟨36, true, (90713/500000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 0,1, true⟩, [65, 49, 87, 15, 40, 22, 103], ⟨17, true, (19429/125000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 2,1, true⟩, [66, 50, 88, 16, 14, 102, 98], ⟨127, true, (101349/500000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 3,1, true⟩, [67, 51, 89, 17, 97, 41], ⟨137, true, (58417/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,2, false⟩, [62, 51, 0, 92, 113, 112, 111], ⟨27, true, (53089/500000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 4,9, false⟩, [12, 83, 41, 1, 96, 42, 10], ⟨479, true, (213737/1000000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 5,1, false⟩, [13, 84, 42, 2, 96, 60], ⟨157, true, (16003/125000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 6, 2,3, false⟩, [70, 32, 88, 69, 52, 19, 108], ⟨236, true, (19493/125000)⟩⟩]
def state16 : List Endpoint := [⟨236, true, (19493/125000)⟩, ⟨157, true, (16003/125000)⟩, ⟨479, true, (213737/1000000)⟩, ⟨27, true, (53089/500000)⟩, ⟨137, true, (58417/500000)⟩, ⟨127, true, (101349/500000)⟩, ⟨17, true, (19429/125000)⟩, ⟨36, true, (90713/500000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def kept17 : List Endpoint := [⟨236, true, (19493/125000)⟩, ⟨157, true, (16003/125000)⟩, ⟨479, true, (213737/1000000)⟩, ⟨27, true, (53089/500000)⟩, ⟨137, true, (58417/500000)⟩, ⟨127, true, (101349/500000)⟩, ⟨17, true, (19429/125000)⟩, ⟨36, true, (90713/500000)⟩, ⟨378, true, (134199/1000000)⟩, ⟨457, true, (129893/1000000)⟩, ⟨67, true, (21289/200000)⟩, ⟨79, true, (37403/250000)⟩, ⟨179, true, (95429/1000000)⟩, ⟨369, false, (553129/1000000)⟩, ⟨267, true, (68907/500000)⟩, ⟨278, true, (173847/1000000)⟩, ⟨123, true, (10459/31250)⟩, ⟨15, true, (141899/1000000)⟩, ⟨248, true, (78491/250000)⟩, ⟨48, true, (156561/500000)⟩, ⟨168, true, (51553/500000)⟩, ⟨679, true, (48843/500000)⟩, ⟨57, true, (48637/500000)⟩, ⟨247, true, (57017/500000)⟩, ⟨147, true, (161437/1000000)⟩, ⟨78, true, (7033/40000)⟩, ⟨367, true, (97427/1000000)⟩, ⟨149, true, (108817/1000000)⟩, ⟨139, true, (11267/100000)⟩, ⟨16, false, (327359/500000)⟩, ⟨26, true, (125509/1000000)⟩, ⟨156, true, (212467/1000000)⟩, ⟨269, false, (735583/1000000)⟩, ⟨135, false, (721/1000)⟩, ⟨145, false, (153/500)⟩, ⟨578, true, (173577/1000000)⟩, ⟨46, true, (49513/500000)⟩, ⟨146, true, (86589/500000)⟩, ⟨148, false, (189/251)⟩, ⟨349, false, (26011502391/31500500000)⟩, ⟨134, false, (220/251)⟩, ⟨345, false, (7270261383/15625000000)⟩, ⟨249, false, (220/251)⟩, ⟨248, false, (41580/63001)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (41186462732701/62750000000000)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (41186462732701/62750000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨689, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (279/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (8354738617/15625000000)⟩, ⟨349, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (279/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨125, true, (21563537267299/62750000000000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (267493/500000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨35, true, (67073863/125500000)⟩, ⟨29, true, (93/1000)⟩, ⟨28, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (5491363033/31500500000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked17 : references state16 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 17, 19, 20, 21, 25, 28, 33, 35, 36, 37, 38, 42, 44, 45, 46, 60, 61, 62, 63, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117] = some kept17 := by decide +kernel

def steps17 : List Step := [⟨.polynomial 46, [7, 36, 68], ⟨34, true, (93363/250000)⟩⟩, ⟨.polynomial 47, [79, 23, 10], ⟨45, true, (320167/1000000)⟩⟩, ⟨.polynomial 48, [80, 8, 26], ⟨14, true, (409869/1000000)⟩⟩, ⟨.polynomial 49, [81, 14, 5], ⟨49, true, (456349/1000000)⟩⟩, ⟨.polynomial 50, [14, 15, 25], ⟨69, true, (353743/1000000)⟩⟩, ⟨.polynomial 51, [30, 16, 56], ⟨89, true, (418437/1000000)⟩⟩, ⟨.polynomial 52, [6, 80, 74], ⟨234, true, (42743/125000)⟩⟩, ⟨.polynomial 53, [30, 79, 16], ⟨245, true, (336927/1000000)⟩⟩]
def state17 : List Endpoint := [⟨245, true, (336927/1000000)⟩, ⟨234, true, (42743/125000)⟩, ⟨89, true, (418437/1000000)⟩, ⟨69, true, (353743/1000000)⟩, ⟨49, true, (456349/1000000)⟩, ⟨14, true, (409869/1000000)⟩, ⟨45, true, (320167/1000000)⟩, ⟨34, true, (93363/250000)⟩] ++ kept17
theorem checked17 : replayWithCorners facts clauses kept17 steps17 = some state17 := by
  decide +kernel

def steps18 : List Step := [⟨.polynomial 54, [80, 23, 43], ⟨258, true, (55053/125000)⟩⟩, ⟨.polynomial 55, [14, 23, 62], ⟨126, true, (54189/125000)⟩⟩, ⟨.polynomial 56, [14, 36, 63], ⟨136, true, (307261/1000000)⟩⟩, ⟨.polynomial 57, [19, 72, 62], ⟨389, true, (320199/1000000)⟩⟩, ⟨.polynomial 3, [11, 76, 91, 80, 53], ⟨36, true, (36293/200000)⟩⟩, ⟨.polynomial 58, [6, 41, 29, 79, 53], ⟨239, true, (154479/500000)⟩⟩, ⟨.polynomial 59, [12, 68, 31, 72, 48], ⟨59, true, (140431/1000000)⟩⟩, ⟨.polynomial 60, [7, 69, 88, 73, 49], ⟨259, true, (206839/1000000)⟩⟩]
def state18 : List Endpoint := [⟨259, true, (206839/1000000)⟩, ⟨59, true, (140431/1000000)⟩, ⟨239, true, (154479/500000)⟩, ⟨36, true, (36293/200000)⟩, ⟨389, true, (320199/1000000)⟩, ⟨136, true, (307261/1000000)⟩, ⟨126, true, (54189/125000)⟩, ⟨258, true, (55053/125000)⟩] ++ state17
theorem checked18 : replayWithCorners facts clauses state17 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.polynomial 10, [98, 85, 13, 32, 60], ⟨13, true, (3596/15625)⟩⟩, ⟨.polynomial 11, [0, 44, 94, 86, 66], ⟨139, true, (118973/1000000)⟩⟩, ⟨.polynomial 61, [87, 72, 0, 78, 51], ⟨149, true, (109897/1000000)⟩⟩, ⟨.polynomial 62, [8, 97, 72, 18, 23, 55, 68], ⟨367, true, (49719/500000)⟩⟩, ⟨.polynomial 19, [98, 11, 75, 103, 39, 92, 65], ⟨78, true, (22609/125000)⟩⟩, ⟨.polynomial 20, [99, 5, 23, 104, 17, 93, 66], ⟨79, true, (30147/200000)⟩⟩, ⟨.polynomial 21, [74, 21, 16, 90, 17, 89, 61], ⟨68, true, (64513/500000)⟩⟩, ⟨.polynomial 63, [46, 11, 78, 9, 41, 84, 62], ⟨278, true, (5749/31250)⟩⟩]
def state19 : List Endpoint := [⟨278, true, (5749/31250)⟩, ⟨68, true, (64513/500000)⟩, ⟨79, true, (30147/200000)⟩, ⟨78, true, (22609/125000)⟩, ⟨367, true, (49719/500000)⟩, ⟨149, true, (109897/1000000)⟩, ⟨139, true, (118973/1000000)⟩, ⟨13, true, (3596/15625)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.polynomial 23, [61, 85, 77, 90, 81, 6, 37], ⟨147, true, (33161/200000)⟩⟩, ⟨.polynomial 64, [108, 80, 16, 103, 106, 34, 73], ⟨247, true, (116003/1000000)⟩⟩, ⟨.polynomial 65, [109, 28, 98, 22, 29, 84, 68], ⟨57, true, (25549/250000)⟩⟩, ⟨.polynomial 27, [8, 7, 9, 84, 93, 80, 67], ⟨679, true, (98727/1000000)⟩⟩, ⟨.polynomial 28, [21, 48, 103, 90, 44, 84, 68], ⟨268, true, (53/400)⟩⟩, ⟨.polynomial 29, [98, 81, 10, 91, 11, 85, 68], ⟨168, true, (51969/500000)⟩⟩, ⟨.polynomial 30, [23, 42, 105, 91, 46, 32, 70], ⟨279, true, (175609/1000000)⟩⟩, ⟨.polynomial 31, [18, 67, 99], ⟨34, true, (373491/1000000)⟩⟩]
def state20 : List Endpoint := [⟨34, true, (373491/1000000)⟩, ⟨279, true, (175609/1000000)⟩, ⟨168, true, (51969/500000)⟩, ⟨268, true, (53/400)⟩, ⟨679, true, (98727/1000000)⟩, ⟨57, true, (25549/250000)⟩, ⟨247, true, (116003/1000000)⟩, ⟨147, true, (33161/200000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def kept21 : List Endpoint := [⟨34, true, (373491/1000000)⟩, ⟨279, true, (175609/1000000)⟩, ⟨168, true, (51969/500000)⟩, ⟨268, true, (53/400)⟩, ⟨679, true, (98727/1000000)⟩, ⟨57, true, (25549/250000)⟩, ⟨247, true, (116003/1000000)⟩, ⟨147, true, (33161/200000)⟩, ⟨278, true, (5749/31250)⟩, ⟨68, true, (64513/500000)⟩, ⟨79, true, (30147/200000)⟩, ⟨78, true, (22609/125000)⟩, ⟨367, true, (49719/500000)⟩, ⟨149, true, (109897/1000000)⟩, ⟨139, true, (118973/1000000)⟩, ⟨13, true, (3596/15625)⟩, ⟨59, true, (140431/1000000)⟩, ⟨239, true, (154479/500000)⟩, ⟨389, true, (320199/1000000)⟩, ⟨126, true, (54189/125000)⟩, ⟨234, true, (42743/125000)⟩, ⟨236, true, (19493/125000)⟩, ⟨157, true, (16003/125000)⟩, ⟨479, true, (213737/1000000)⟩, ⟨27, true, (53089/500000)⟩, ⟨17, true, (19429/125000)⟩, ⟨457, true, (129893/1000000)⟩, ⟨67, true, (21289/200000)⟩, ⟨16, false, (327359/500000)⟩, ⟨26, true, (125509/1000000)⟩, ⟨156, true, (212467/1000000)⟩, ⟨269, false, (735583/1000000)⟩, ⟨135, false, (721/1000)⟩, ⟨145, false, (153/500)⟩, ⟨578, true, (173577/1000000)⟩, ⟨46, true, (49513/500000)⟩, ⟨146, true, (86589/500000)⟩, ⟨148, false, (189/251)⟩, ⟨349, false, (26011502391/31500500000)⟩, ⟨134, false, (220/251)⟩, ⟨345, false, (7270261383/15625000000)⟩, ⟨249, false, (220/251)⟩, ⟨248, false, (41580/63001)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (41186462732701/62750000000000)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (41186462732701/62750000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨689, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (279/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (8354738617/15625000000)⟩, ⟨349, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (279/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (267493/500000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨35, true, (67073863/125500000)⟩, ⟨29, true, (93/1000)⟩, ⟨28, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (5491363033/31500500000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked21 : references state20 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17, 18, 20, 22, 25, 32, 33, 34, 35, 38, 41, 42, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116] = some kept21 := by decide +kernel

def steps21 : List Step := [⟨.polynomial 66, [76, 5, 26], ⟨45, true, (325089/1000000)⟩⟩, ⟨.polynomial 32, [77, 26, 8], ⟨14, true, (414237/1000000)⟩⟩, ⟨.polynomial 33, [37, 11, 57], ⟨48, true, (80263/250000)⟩⟩, ⟨.polynomial 34, [79, 13, 26], ⟨49, true, (7148/15625)⟩⟩, ⟨.polynomial 36, [76, 7, 59], ⟨248, true, (637/2000)⟩⟩, ⟨.polynomial 68, [11, 6, 28], ⟨249, true, (505349/1000000)⟩⟩, ⟨.polynomial 69, [77, 14, 40], ⟨258, true, (90109/200000)⟩⟩, ⟨.polynomial 71, [15, 8, 57], ⟨289, true, (452577/1000000)⟩⟩]
def state21 : List Endpoint := [⟨289, true, (452577/1000000)⟩, ⟨258, true, (90109/200000)⟩, ⟨249, true, (505349/1000000)⟩, ⟨248, true, (637/2000)⟩, ⟨49, true, (7148/15625)⟩, ⟨48, true, (80263/250000)⟩, ⟨14, true, (414237/1000000)⟩, ⟨45, true, (325089/1000000)⟩] ++ kept21
theorem checked21 : replayWithCorners facts clauses kept21 steps21 = some state21 := by
  decide +kernel

def steps22 : List Step := [⟨.polynomial 70, [75, 20, 64], ⟨347, true, (142719/500000)⟩⟩, ⟨.polynomial 41, [7, 58], ⟨15, true, (74231/500000)⟩⟩, ⟨.polynomial 43, [30], ⟨123, true, (42743/125000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 2,3, false⟩, [59, 18, 36, 87, 93, 31, 0], ⟨237, true, (175133/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 2,6, false⟩, [60, 19, 37, 88, 41, 84, 31], ⟨267, true, (71107/500000)⟩⟩, ⟨.barycentric ⟨(0,6,1), 7, 4,5, false⟩, [41, 65, 40, 38, 12, 72, 71], ⟨457, true, (65463/500000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 3,1, false⟩, [60, 81, 86, 35, 3, 53], ⟨136, false, (116259/200000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 3,9, false⟩, [61, 82, 87, 36, 32, 53], ⟨369, false, (549499/1000000)⟩⟩]
def state22 : List Endpoint := [⟨369, false, (549499/1000000)⟩, ⟨136, false, (116259/200000)⟩, ⟨457, true, (65463/500000)⟩, ⟨267, true, (71107/500000)⟩, ⟨237, true, (175133/1000000)⟩, ⟨123, true, (42743/125000)⟩, ⟨15, true, (74231/500000)⟩, ⟨347, true, (142719/500000)⟩] ++ state21
theorem checked22 : replayWithCorners facts clauses state21 steps22 = some state22 := by
  decide +kernel

def steps23 : List Step := [⟨.barycentric ⟨(2,3,4), 6, 4,9, false⟩, [62, 83, 88, 37, 10, 81], ⟨469, true, (169001/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 1,9, true⟩, [62, 79, 88, 5, 87, 31, 70], ⟨179, true, (96207/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 0,9, true⟩, [62, 4, 89, 24, 96, 14, 34], ⟨79, true, (6121/40000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 0,7, true⟩, [61, 74, 22, 91, 43, 95, 30], ⟨67, true, (107239/1000000)⟩⟩, ⟨.barycentric ⟨(2,6,9), 7, 3,8, false⟩, [51, 24, 21, 7, 94, 81, 38], ⟨378, true, (5477/40000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 0,3, false⟩, [61, 79, 84, 88, 21, 98], ⟨36, true, (181473/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 0,1, true⟩, [60, 45, 82, 13, 37, 20, 97], ⟨17, true, (164677/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 2,1, true⟩, [61, 46, 83, 14, 12, 96, 93], ⟨127, true, (41443/200000)⟩⟩]
def state23 : List Endpoint := [⟨127, true, (41443/200000)⟩, ⟨17, true, (164677/1000000)⟩, ⟨36, true, (181473/1000000)⟩, ⟨378, true, (5477/40000)⟩, ⟨67, true, (107239/1000000)⟩, ⟨79, true, (6121/40000)⟩, ⟨179, true, (96207/1000000)⟩, ⟨469, true, (169001/1000000)⟩] ++ state22
theorem checked23 : replayWithCorners facts clauses state22 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.barycentric ⟨(3,4,9), 7, 3,1, true⟩, [62, 47, 84, 15, 92, 38], ⟨137, true, (119287/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,2, false⟩, [57, 47, 0, 87, 107, 106, 105], ⟨27, true, (21291/200000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 4,9, false⟩, [11, 78, 38, 1, 91, 39, 9], ⟨479, true, (107737/500000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 5,1, false⟩, [12, 79, 39, 2, 91, 57], ⟨157, true, (64573/500000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 6, 2,3, false⟩, [65, 30, 83, 64, 48, 17, 102], ⟨236, true, (158109/1000000)⟩⟩, ⟨.polynomial 46, [7, 64, 96], ⟨34, true, (373499/1000000)⟩⟩, ⟨.polynomial 47, [106, 35, 16], ⟨45, true, (163061/500000)⟩⟩, ⟨.polynomial 48, [107, 8, 38], ⟨14, true, (211741/500000)⟩⟩]
def state24 : List Endpoint := [⟨14, true, (211741/500000)⟩, ⟨45, true, (163061/500000)⟩, ⟨34, true, (373499/1000000)⟩, ⟨236, true, (158109/1000000)⟩, ⟨157, true, (64573/500000)⟩, ⟨479, true, (107737/500000)⟩, ⟨27, true, (21291/200000)⟩, ⟨137, true, (119287/1000000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def kept25 : List Endpoint := [⟨14, true, (211741/500000)⟩, ⟨45, true, (163061/500000)⟩, ⟨34, true, (373499/1000000)⟩, ⟨236, true, (158109/1000000)⟩, ⟨157, true, (64573/500000)⟩, ⟨479, true, (107737/500000)⟩, ⟨27, true, (21291/200000)⟩, ⟨137, true, (119287/1000000)⟩, ⟨127, true, (41443/200000)⟩, ⟨17, true, (164677/1000000)⟩, ⟨378, true, (5477/40000)⟩, ⟨67, true, (107239/1000000)⟩, ⟨79, true, (6121/40000)⟩, ⟨179, true, (96207/1000000)⟩, ⟨369, false, (549499/1000000)⟩, ⟨457, true, (65463/500000)⟩, ⟨267, true, (71107/500000)⟩, ⟨123, true, (42743/125000)⟩, ⟨15, true, (74231/500000)⟩, ⟨289, true, (452577/1000000)⟩, ⟨258, true, (90109/200000)⟩, ⟨248, true, (637/2000)⟩, ⟨48, true, (80263/250000)⟩, ⟨279, true, (175609/1000000)⟩, ⟨679, true, (98727/1000000)⟩, ⟨247, true, (116003/1000000)⟩, ⟨78, true, (22609/125000)⟩, ⟨367, true, (49719/500000)⟩, ⟨149, true, (109897/1000000)⟩, ⟨139, true, (118973/1000000)⟩, ⟨16, false, (327359/500000)⟩, ⟨26, true, (125509/1000000)⟩, ⟨156, true, (212467/1000000)⟩, ⟨269, false, (735583/1000000)⟩, ⟨135, false, (721/1000)⟩, ⟨145, false, (153/500)⟩, ⟨578, true, (173577/1000000)⟩, ⟨46, true, (49513/500000)⟩, ⟨146, true, (86589/500000)⟩, ⟨349, false, (26011502391/31500500000)⟩, ⟨134, false, (220/251)⟩, ⟨345, false, (7270261383/15625000000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (41186462732701/62750000000000)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (41186462732701/62750000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨689, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (279/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (8354738617/15625000000)⟩, ⟨349, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (279/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (267493/500000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨35, true, (67073863/125500000)⟩, ⟨29, true, (93/1000)⟩, ⟨28, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (5491363033/31500500000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked25 : references state24 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 14, 16, 18, 19, 21, 22, 24, 25, 27, 29, 33, 36, 38, 43, 44, 45, 46, 60, 61, 62, 63, 64, 65, 66, 67, 68, 70, 71, 72, 73, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114] = some kept25 := by decide +kernel

def steps25 : List Step := [⟨.polynomial 49, [76, 12, 5], ⟨49, true, (461499/1000000)⟩⟩, ⟨.polynomial 50, [12, 13, 25], ⟨69, true, (358991/1000000)⟩⟩, ⟨.polynomial 51, [28, 14, 52], ⟨89, true, (426897/1000000)⟩⟩, ⟨.polynomial 52, [6, 75, 70], ⟨234, true, (344109/1000000)⟩⟩, ⟨.polynomial 55, [12, 20, 56], ⟨126, true, (442429/1000000)⟩⟩, ⟨.polynomial 72, [21, 28, 29], ⟨269, true, (8331/20000)⟩⟩, ⟨.polynomial 56, [13, 33, 58], ⟨136, true, (12469/40000)⟩⟩, ⟨.polynomial 57, [17, 67, 57], ⟨389, true, (12917/40000)⟩⟩]
def state25 : List Endpoint := [⟨389, true, (12917/40000)⟩, ⟨136, true, (12469/40000)⟩, ⟨269, true, (8331/20000)⟩, ⟨126, true, (442429/1000000)⟩, ⟨234, true, (344109/1000000)⟩, ⟨89, true, (426897/1000000)⟩, ⟨69, true, (358991/1000000)⟩, ⟨49, true, (461499/1000000)⟩] ++ kept25
theorem checked25 : replayWithCorners facts clauses kept25 steps25 = some state25 := by
  decide +kernel

def steps26 : List Step := [⟨.polynomial 3, [10, 71, 85, 75, 49], ⟨36, true, (90737/500000)⟩⟩, ⟨.polynomial 73, [5, 2, 26, 76, 49], ⟨236, true, (19833/125000)⟩⟩, ⟨.polynomial 58, [6, 39, 27, 75, 50], ⟨239, true, (19841/62500)⟩⟩, ⟨.polynomial 59, [12, 64, 29, 68, 46], ⟨59, true, (36059/250000)⟩⟩, ⟨.polynomial 10, [92, 80, 12, 29, 55], ⟨13, true, (3732/15625)⟩⟩, ⟨.polynomial 11, [0, 41, 88, 81, 61], ⟨139, true, (120573/1000000)⟩⟩, ⟨.polynomial 61, [82, 67, 0, 73, 48], ⟨149, true, (110171/1000000)⟩⟩, ⟨.polynomial 62, [8, 91, 67, 17, 22, 52, 63], ⟨367, true, (50159/500000)⟩⟩]
def state26 : List Endpoint := [⟨367, true, (50159/500000)⟩, ⟨149, true, (110171/1000000)⟩, ⟨139, true, (120573/1000000)⟩, ⟨13, true, (3732/15625)⟩, ⟨59, true, (36059/250000)⟩, ⟨239, true, (19841/62500)⟩, ⟨236, true, (19833/125000)⟩, ⟨36, true, (90737/500000)⟩] ++ state25
theorem checked26 : replayWithCorners facts clauses state25 steps26 = some state26 := by
  decide +kernel

def steps27 : List Step := [⟨.polynomial 74, [12, 25, 84, 22, 33, 92, 59], ⟨37, true, (185223/1000000)⟩⟩, ⟨.polynomial 19, [93, 37, 71, 98, 39, 88, 61], ⟨78, true, (183429/1000000)⟩⟩, ⟨.polynomial 21, [69, 20, 15, 85, 16, 84, 57], ⟨68, true, (8161/62500)⟩⟩, ⟨.polynomial 75, [70, 15, 38, 86, 13, 85, 58], ⟨268, true, (427/3125)⟩⟩, ⟨.polynomial 63, [45, 12, 74, 9, 41, 80, 59], ⟨278, true, (11781/62500)⟩⟩, ⟨.polynomial 23, [59, 81, 73, 86, 77, 7, 35], ⟨147, true, (167171/1000000)⟩⟩, ⟨.polynomial 64, [103, 76, 42, 98, 101, 37, 69], ⟨247, true, (117187/1000000)⟩⟩, ⟨.polynomial 65, [104, 28, 94, 22, 29, 80, 65], ⟨57, true, (51559/500000)⟩⟩]
def state27 : List Endpoint := [⟨57, true, (51559/500000)⟩, ⟨247, true, (117187/1000000)⟩, ⟨147, true, (167171/1000000)⟩, ⟨278, true, (11781/62500)⟩, ⟨268, true, (427/3125)⟩, ⟨68, true, (8161/62500)⟩, ⟨78, true, (183429/1000000)⟩, ⟨37, true, (185223/1000000)⟩] ++ state26
theorem checked27 : replayWithCorners facts clauses state26 steps27 = some state27 := by
  decide +kernel

def steps28 : List Step := [⟨.polynomial 27, [9, 8, 10, 80, 89, 76, 64], ⟨679, true, (99039/1000000)⟩⟩, ⟨.polynomial 30, [21, 38, 98, 85, 42, 30, 65], ⟨279, true, (178597/1000000)⟩⟩, ⟨.polynomial 31, [17, 63, 93], ⟨34, true, (747/2000)⟩⟩, ⟨.polynomial 66, [103, 3, 42], ⟨45, true, (81761/250000)⟩⟩, ⟨.polynomial 32, [104, 37, 6], ⟨14, true, (26553/62500)⟩⟩, ⟨.polynomial 33, [66, 10, 84], ⟨48, true, (161301/500000)⟩⟩, ⟨.polynomial 35, [20, 102, 97], ⟨234, true, (43083/125000)⟩⟩, ⟨.polynomial 36, [103, 11, 86], ⟨248, true, (4033/12500)⟩⟩]
def state28 : List Endpoint := [⟨248, true, (4033/12500)⟩, ⟨234, true, (43083/125000)⟩, ⟨48, true, (161301/500000)⟩, ⟨14, true, (26553/62500)⟩, ⟨45, true, (81761/250000)⟩, ⟨34, true, (747/2000)⟩, ⟨279, true, (178597/1000000)⟩, ⟨679, true, (99039/1000000)⟩] ++ state27
theorem checked28 : replayWithCorners facts clauses state27 steps28 = some state28 := by
  decide +kernel

def kept29 : List Endpoint := [⟨248, true, (4033/12500)⟩, ⟨234, true, (43083/125000)⟩, ⟨48, true, (161301/500000)⟩, ⟨14, true, (26553/62500)⟩, ⟨45, true, (81761/250000)⟩, ⟨34, true, (747/2000)⟩, ⟨279, true, (178597/1000000)⟩, ⟨679, true, (99039/1000000)⟩, ⟨57, true, (51559/500000)⟩, ⟨247, true, (117187/1000000)⟩, ⟨147, true, (167171/1000000)⟩, ⟨278, true, (11781/62500)⟩, ⟨78, true, (183429/1000000)⟩, ⟨37, true, (185223/1000000)⟩, ⟨367, true, (50159/500000)⟩, ⟨149, true, (110171/1000000)⟩, ⟨139, true, (120573/1000000)⟩, ⟨13, true, (3732/15625)⟩, ⟨59, true, (36059/250000)⟩, ⟨239, true, (19841/62500)⟩, ⟨236, true, (19833/125000)⟩, ⟨389, true, (12917/40000)⟩, ⟨126, true, (442429/1000000)⟩, ⟨49, true, (461499/1000000)⟩, ⟨157, true, (64573/500000)⟩, ⟨479, true, (107737/500000)⟩, ⟨27, true, (21291/200000)⟩, ⟨137, true, (119287/1000000)⟩, ⟨17, true, (164677/1000000)⟩, ⟨67, true, (107239/1000000)⟩, ⟨16, false, (327359/500000)⟩, ⟨26, true, (125509/1000000)⟩, ⟨156, true, (212467/1000000)⟩, ⟨269, false, (735583/1000000)⟩, ⟨135, false, (721/1000)⟩, ⟨145, false, (153/500)⟩, ⟨578, true, (173577/1000000)⟩, ⟨46, true, (49513/500000)⟩, ⟨146, true, (86589/500000)⟩, ⟨349, false, (26011502391/31500500000)⟩, ⟨134, false, (220/251)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (41186462732701/62750000000000)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (41186462732701/62750000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨689, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (279/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (8354738617/15625000000)⟩, ⟨349, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (279/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (267493/500000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨29, true, (93/1000)⟩, ⟨28, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (5491363033/31500500000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked29 : references state28 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 14, 15, 16, 17, 18, 19, 20, 21, 22, 24, 27, 31, 36, 37, 38, 39, 41, 43, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 110, 111, 112, 113, 114] = some kept29 := by decide +kernel

def steps29 : List Step := [⟨.polynomial 68, [9, 6, 25], ⟨249, true, (255629/500000)⟩⟩, ⟨.polynomial 69, [71, 12, 37], ⟨258, true, (455073/1000000)⟩⟩, ⟨.polynomial 71, [13, 8, 51], ⟨289, true, (460093/1000000)⟩⟩, ⟨.polynomial 70, [69, 17, 58], ⟨347, true, (143159/500000)⟩⟩, ⟨.polynomial 38, [31, 18, 55], ⟨136, true, (62521/200000)⟩⟩, ⟨.polynomial 41, [8, 53], ⟨15, true, (30453/200000)⟩⟩, ⟨.polynomial 43, [7], ⟨123, true, (43083/125000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 2,3, false⟩, [54, 17, 35, 82, 87, 8, 0], ⟨237, true, (2239/12500)⟩⟩]
def state29 : List Endpoint := [⟨237, true, (2239/12500)⟩, ⟨123, true, (43083/125000)⟩, ⟨15, true, (30453/200000)⟩, ⟨136, true, (62521/200000)⟩, ⟨347, true, (143159/500000)⟩, ⟨289, true, (460093/1000000)⟩, ⟨258, true, (455073/1000000)⟩, ⟨249, true, (255629/500000)⟩] ++ kept29
theorem checked29 : replayWithCorners facts clauses kept29 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.barycentric ⟨(0,4,1), 7, 2,6, false⟩, [55, 18, 36, 83, 39, 79, 30], ⟨267, true, (71687/500000)⟩⟩, ⟨.barycentric ⟨(0,6,1), 7, 4,5, false⟩, [39, 60, 38, 37, 13, 67, 66], ⟨457, true, (131241/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,7, true⟩, [55, 76, 81, 30, 36, 23, 85], ⟨67, true, (107891/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 3,1, false⟩, [56, 77, 82, 31, 4, 51], ⟨136, false, (36307/62500)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 3,9, false⟩, [57, 78, 83, 32, 31, 51], ⟨369, false, (548301/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 4,9, false⟩, [58, 79, 84, 33, 12, 77], ⟨469, true, (84917/500000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 1,9, true⟩, [58, 75, 84, 6, 83, 30, 66], ⟨179, true, (19281/200000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 0,9, true⟩, [58, 5, 85, 24, 91, 38, 33], ⟨79, true, (3859/25000)⟩⟩]
def state30 : List Endpoint := [⟨79, true, (3859/25000)⟩, ⟨179, true, (19281/200000)⟩, ⟨469, true, (84917/500000)⟩, ⟨369, false, (548301/1000000)⟩, ⟨136, false, (36307/62500)⟩, ⟨67, true, (107891/1000000)⟩, ⟨457, true, (131241/1000000)⟩, ⟨267, true, (71687/500000)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

def steps31 : List Step := [⟨.barycentric ⟨(2,6,9), 7, 3,8, false⟩, [49, 23, 22, 7, 89, 76, 37], ⟨378, true, (27563/200000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 2,3, false⟩, [57, 55, 12, 83, 18, 10], ⟨236, true, (19937/125000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 0,1, true⟩, [57, 43, 77, 14, 35, 21, 92], ⟨17, true, (10527/62500)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 2,1, true⟩, [58, 44, 78, 15, 12, 91, 88], ⟨127, true, (3257/15625)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 3,1, true⟩, [59, 45, 79, 16, 87, 36], ⟨137, true, (3749/31250)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,2, false⟩, [55, 45, 0, 82, 101, 100, 99], ⟨27, true, (106531/1000000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 4,9, false⟩, [10, 73, 36, 1, 86, 37, 8], ⟨479, true, (215959/1000000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 5,1, false⟩, [11, 74, 37, 2, 86, 55], ⟨157, true, (3237/25000)⟩⟩]
def state31 : List Endpoint := [⟨157, true, (3237/25000)⟩, ⟨479, true, (215959/1000000)⟩, ⟨27, true, (106531/1000000)⟩, ⟨137, true, (3749/31250)⟩, ⟨127, true, (3257/15625)⟩, ⟨17, true, (10527/62500)⟩, ⟨236, true, (19937/125000)⟩, ⟨378, true, (27563/200000)⟩] ++ state30
theorem checked31 : replayWithCorners facts clauses state30 steps31 = some state31 := by
  decide +kernel

def steps32 : List Step := [⟨.polynomial 47, [99, 32, 14], ⟨45, true, (327359/1000000)⟩⟩, ⟨.polynomial 48, [100, 6, 35], ⟨14, true, (428603/1000000)⟩⟩, ⟨.polynomial 49, [101, 10, 3], ⟨49, true, (463319/1000000)⟩⟩, ⟨.polynomial 50, [16, 11, 34], ⟨69, true, (36129/100000)⟩⟩, ⟨.polynomial 51, [40, 12, 77], ⟨89, true, (430789/1000000)⟩⟩, ⟨.polynomial 52, [11, 100, 95], ⟨234, true, (43187/125000)⟩⟩, ⟨.polynomial 55, [10, 21, 81], ⟨126, true, (222411/500000)⟩⟩, ⟨.polynomial 72, [22, 37, 38], ⟨269, true, (42101/100000)⟩⟩]
def state32 : List Endpoint := [⟨269, true, (42101/100000)⟩, ⟨126, true, (222411/500000)⟩, ⟨234, true, (43187/125000)⟩, ⟨89, true, (430789/1000000)⟩, ⟨69, true, (36129/100000)⟩, ⟨49, true, (463319/1000000)⟩, ⟨14, true, (428603/1000000)⟩, ⟨45, true, (327359/1000000)⟩] ++ state31
theorem checked32 : replayWithCorners facts clauses state31 steps32 = some state32 := by
  decide +kernel

def kept33 : List Endpoint := [⟨269, true, (42101/100000)⟩, ⟨126, true, (222411/500000)⟩, ⟨234, true, (43187/125000)⟩, ⟨89, true, (430789/1000000)⟩, ⟨69, true, (36129/100000)⟩, ⟨49, true, (463319/1000000)⟩, ⟨14, true, (428603/1000000)⟩, ⟨45, true, (327359/1000000)⟩, ⟨157, true, (3237/25000)⟩, ⟨479, true, (215959/1000000)⟩, ⟨27, true, (106531/1000000)⟩, ⟨137, true, (3749/31250)⟩, ⟨17, true, (10527/62500)⟩, ⟨378, true, (27563/200000)⟩, ⟨179, true, (19281/200000)⟩, ⟨369, false, (548301/1000000)⟩, ⟨67, true, (107891/1000000)⟩, ⟨457, true, (131241/1000000)⟩, ⟨123, true, (43083/125000)⟩, ⟨15, true, (30453/200000)⟩, ⟨289, true, (460093/1000000)⟩, ⟨258, true, (455073/1000000)⟩, ⟨248, true, (4033/12500)⟩, ⟨48, true, (161301/500000)⟩, ⟨34, true, (747/2000)⟩, ⟨247, true, (117187/1000000)⟩, ⟨367, true, (50159/500000)⟩, ⟨149, true, (110171/1000000)⟩, ⟨139, true, (120573/1000000)⟩, ⟨16, false, (327359/500000)⟩, ⟨26, true, (125509/1000000)⟩, ⟨156, true, (212467/1000000)⟩, ⟨269, false, (735583/1000000)⟩, ⟨135, false, (721/1000)⟩, ⟨145, false, (153/500)⟩, ⟨578, true, (173577/1000000)⟩, ⟨46, true, (49513/500000)⟩, ⟨146, true, (86589/500000)⟩, ⟨349, false, (26011502391/31500500000)⟩, ⟨134, false, (220/251)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (41186462732701/62750000000000)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (41186462732701/62750000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨689, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (279/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (8354738617/15625000000)⟩, ⟨349, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (279/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (267493/500000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨29, true, (93/1000)⟩, ⟨28, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (5491363033/31500500000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked33 : references state32 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 15, 17, 19, 21, 22, 25, 26, 29, 30, 32, 34, 37, 41, 46, 47, 48, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112] = some kept33 := by decide +kernel

def steps33 : List Step := [⟨.polynomial 56, [11, 26, 50], ⟨136, true, (156643/500000)⟩⟩, ⟨.polynomial 57, [14, 59, 49], ⟨389, true, (64763/200000)⟩⟩, ⟨.polynomial 73, [4, 1, 20, 67, 41], ⟨236, true, (160061/1000000)⟩⟩, ⟨.polynomial 58, [5, 31, 21, 66, 42], ⟨239, true, (320429/1000000)⟩⟩, ⟨.polynomial 59, [11, 55, 23, 59, 38], ⟨59, true, (18221/125000)⟩⟩, ⟨.polynomial 10, [82, 71, 11, 23, 46], ⟨13, true, (3784/15625)⟩⟩, ⟨.polynomial 11, [0, 33, 79, 72, 52], ⟨139, true, (121147/1000000)⟩⟩, ⟨.polynomial 61, [73, 58, 0, 64, 40], ⟨149, true, (110269/1000000)⟩⟩]
def state33 : List Endpoint := [⟨149, true, (110269/1000000)⟩, ⟨139, true, (121147/1000000)⟩, ⟨13, true, (3784/15625)⟩, ⟨59, true, (18221/125000)⟩, ⟨239, true, (320429/1000000)⟩, ⟨236, true, (160061/1000000)⟩, ⟨389, true, (64763/200000)⟩, ⟨136, true, (156643/500000)⟩] ++ kept33
theorem checked33 : replayWithCorners facts clauses kept33 steps33 = some state33 := by
  decide +kernel

def steps34 : List Step := [⟨.polynomial 62, [7, 82, 58, 32, 19, 44, 54], ⟨367, true, (503/5000)⟩⟩, ⟨.polynomial 74, [11, 21, 75, 19, 27, 83, 50], ⟨37, true, (187313/1000000)⟩⟩, ⟨.polynomial 19, [84, 31, 62, 88, 33, 79, 52], ⟨78, true, (18429/100000)⟩⟩, ⟨.polynomial 21, [60, 35, 14, 76, 15, 75, 49], ⟨68, true, (131273/1000000)⟩⟩, ⟨.polynomial 75, [61, 14, 32, 77, 12, 76, 50], ⟨268, true, (27629/200000)⟩⟩, ⟨.polynomial 63, [38, 11, 65, 9, 35, 71, 51], ⟨278, true, (47639/250000)⟩⟩, ⟨.polynomial 23, [51, 72, 64, 77, 68, 7, 29], ⟨147, true, (83817/500000)⟩⟩, ⟨.polynomial 64, [93, 67, 36, 89, 91, 32, 60], ⟨247, true, (1177/10000)⟩⟩]
def state34 : List Endpoint := [⟨247, true, (1177/10000)⟩, ⟨147, true, (83817/500000)⟩, ⟨278, true, (47639/250000)⟩, ⟨268, true, (27629/200000)⟩, ⟨68, true, (131273/1000000)⟩, ⟨78, true, (18429/100000)⟩, ⟨37, true, (187313/1000000)⟩, ⟨367, true, (503/5000)⟩] ++ state33
theorem checked34 : replayWithCorners facts clauses state33 steps34 = some state34 := by
  decide +kernel

def steps35 : List Step := [⟨.polynomial 65, [94, 25, 85, 21, 26, 71, 56], ⟨57, true, (20683/200000)⟩⟩, ⟨.polynomial 27, [9, 8, 10, 71, 80, 67, 56], ⟨679, true, (49573/500000)⟩⟩, ⟨.polynomial 30, [20, 32, 89, 76, 36, 27, 57], ⟨279, true, (89843/500000)⟩⟩, ⟨.polynomial 66, [93, 2, 36], ⟨45, true, (40957/125000)⟩⟩, ⟨.polynomial 32, [94, 32, 5], ⟨14, true, (214533/500000)⟩⟩, ⟨.polynomial 33, [57, 9, 74], ⟨48, true, (323299/1000000)⟩⟩, ⟨.polynomial 35, [19, 92, 87], ⟨234, true, (346061/1000000)⟩⟩, ⟨.polynomial 36, [93, 10, 76], ⟨248, true, (64829/200000)⟩⟩]
def state35 : List Endpoint := [⟨248, true, (64829/200000)⟩, ⟨234, true, (346061/1000000)⟩, ⟨48, true, (323299/1000000)⟩, ⟨14, true, (214533/500000)⟩, ⟨45, true, (40957/125000)⟩, ⟨279, true, (89843/500000)⟩, ⟨679, true, (49573/500000)⟩, ⟨57, true, (20683/200000)⟩] ++ state34
theorem checked35 : replayWithCorners facts clauses state34 steps35 = some state35 := by
  decide +kernel

def steps36 : List Step := [⟨.polynomial 68, [8, 5, 33], ⟨249, true, (102669/200000)⟩⟩, ⟨.polynomial 69, [94, 11, 60], ⟨258, true, (457133/1000000)⟩⟩, ⟨.polynomial 71, [12, 7, 74], ⟨289, true, (231621/500000)⟩⟩, ⟨.polynomial 70, [92, 18, 81], ⟨347, true, (1433/5000)⟩⟩, ⟨.polynomial 38, [39, 19, 78], ⟨136, true, (9799/31250)⟩⟩, ⟨.polynomial 41, [8, 76], ⟨15, true, (9611/62500)⟩⟩, ⟨.polynomial 43, [7], ⟨123, true, (346061/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 2,3, false⟩, [77, 16, 43, 105, 110, 8, 0], ⟨237, true, (9043/50000)⟩⟩]
def state36 : List Endpoint := [⟨237, true, (9043/50000)⟩, ⟨123, true, (346061/1000000)⟩, ⟨15, true, (9611/62500)⟩, ⟨136, true, (9799/31250)⟩, ⟨347, true, (1433/5000)⟩, ⟨289, true, (231621/500000)⟩, ⟨258, true, (457133/1000000)⟩, ⟨249, true, (102669/200000)⟩] ++ state35
theorem checked36 : replayWithCorners facts clauses state35 steps36 = some state36 := by
  decide +kernel

def steps37 : List Step := [⟨.barycentric ⟨(0,4,1), 7, 2,6, false⟩, [78, 17, 44, 106, 62, 102, 33], ⟨267, true, (14369/100000)⟩⟩, ⟨.barycentric ⟨(0,6,1), 7, 4,5, false⟩, [62, 83, 49, 45, 13, 90, 89], ⟨457, true, (131359/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,7, true⟩, [78, 99, 104, 31, 44, 24, 108], ⟨67, true, (27049/250000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 3,1, false⟩, [79, 100, 105, 32, 4, 74], ⟨136, false, (116143/200000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 3,9, false⟩, [80, 101, 106, 33, 32, 74], ⟨369, false, (547883/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 4,9, false⟩, [81, 102, 107, 34, 12, 100], ⟨469, true, (10633/62500)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 1,9, true⟩, [81, 98, 107, 6, 106, 31, 89], ⟨179, true, (24119/250000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 0,9, true⟩, [81, 5, 108, 23, 114, 44, 34], ⟨79, true, (154933/1000000)⟩⟩]
def state37 : List Endpoint := [⟨79, true, (154933/1000000)⟩, ⟨179, true, (24119/250000)⟩, ⟨469, true, (10633/62500)⟩, ⟨369, false, (547883/1000000)⟩, ⟨136, false, (116143/200000)⟩, ⟨67, true, (27049/250000)⟩, ⟨457, true, (131359/1000000)⟩, ⟨267, true, (14369/100000)⟩] ++ state36
theorem checked37 : replayWithCorners facts clauses state36 steps37 = some state37 := by
  decide +kernel

def kept38 : List Endpoint := [⟨79, true, (154933/1000000)⟩, ⟨179, true, (24119/250000)⟩, ⟨469, true, (10633/62500)⟩, ⟨369, false, (547883/1000000)⟩, ⟨136, false, (116143/200000)⟩, ⟨67, true, (27049/250000)⟩, ⟨457, true, (131359/1000000)⟩, ⟨267, true, (14369/100000)⟩, ⟨123, true, (346061/1000000)⟩, ⟨15, true, (9611/62500)⟩, ⟨136, true, (9799/31250)⟩, ⟨347, true, (1433/5000)⟩, ⟨289, true, (231621/500000)⟩, ⟨258, true, (457133/1000000)⟩, ⟨248, true, (64829/200000)⟩, ⟨234, true, (346061/1000000)⟩, ⟨48, true, (323299/1000000)⟩, ⟨14, true, (214533/500000)⟩, ⟨279, true, (89843/500000)⟩, ⟨679, true, (49573/500000)⟩, ⟨57, true, (20683/200000)⟩, ⟨247, true, (1177/10000)⟩, ⟨147, true, (83817/500000)⟩, ⟨78, true, (18429/100000)⟩, ⟨367, true, (503/5000)⟩, ⟨149, true, (110269/1000000)⟩, ⟨139, true, (121147/1000000)⟩, ⟨13, true, (3784/15625)⟩, ⟨389, true, (64763/200000)⟩, ⟨157, true, (3237/25000)⟩, ⟨479, true, (215959/1000000)⟩, ⟨34, true, (747/2000)⟩, ⟨16, false, (327359/500000)⟩, ⟨26, true, (125509/1000000)⟩, ⟨156, true, (212467/1000000)⟩, ⟨269, false, (735583/1000000)⟩, ⟨135, false, (721/1000)⟩, ⟨145, false, (153/500)⟩, ⟨578, true, (173577/1000000)⟩, ⟨46, true, (49513/500000)⟩, ⟨146, true, (86589/500000)⟩, ⟨349, false, (26011502391/31500500000)⟩, ⟨134, false, (220/251)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (41186462732701/62750000000000)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (41186462732701/62750000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨689, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (279/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (8354738617/15625000000)⟩, ⟨349, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (279/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (267493/500000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨29, true, (93/1000)⟩, ⟨28, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (5491363033/31500500000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked38 : references state37 [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 12, 13, 14, 16, 17, 18, 19, 21, 22, 23, 24, 25, 29, 31, 32, 33, 34, 38, 48, 49, 64, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119] = some kept38 := by decide +kernel

def steps38 : List Step := [⟨.barycentric ⟨(2,6,9), 7, 3,8, false⟩, [35, 19, 18, 7, 75, 62, 28], ⟨378, true, (138087/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 2,3, false⟩, [43, 41, 11, 69, 16, 9], ⟨236, true, (80261/500000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 0,1, true⟩, [43, 32, 63, 13, 29, 19, 78], ⟨17, true, (169863/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 2,1, true⟩, [44, 33, 64, 14, 11, 77, 74], ⟨127, true, (104481/500000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 3,1, true⟩, [45, 34, 65, 15, 73, 30], ⟨137, true, (120209/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,2, false⟩, [41, 34, 0, 68, 87, 86, 85], ⟨27, true, (106559/1000000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 4,9, false⟩, [10, 59, 30, 1, 72, 31, 8], ⟨479, true, (108071/500000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 5,1, false⟩, [11, 60, 31, 2, 72, 41], ⟨157, true, (32403/250000)⟩⟩]
def state38 : List Endpoint := [⟨157, true, (32403/250000)⟩, ⟨479, true, (108071/500000)⟩, ⟨27, true, (106559/1000000)⟩, ⟨137, true, (120209/1000000)⟩, ⟨127, true, (104481/500000)⟩, ⟨17, true, (169863/1000000)⟩, ⟨236, true, (80261/500000)⟩, ⟨378, true, (138087/1000000)⟩] ++ kept38
theorem checked38 : replayWithCorners facts clauses kept38 steps38 = some state38 := by
  decide +kernel

def steps39 : List Step := [⟨.polynomial 47, [85, 28, 14], ⟨45, true, (163887/500000)⟩⟩, ⟨.polynomial 48, [86, 6, 31], ⟨14, true, (430497/1000000)⟩⟩, ⟨.polynomial 49, [87, 10, 3], ⟨49, true, (18563/40000)⟩⟩, ⟨.polynomial 50, [16, 11, 30], ⟨69, true, (14491/40000)⟩⟩, ⟨.polynomial 51, [35, 12, 63], ⟨89, true, (432223/1000000)⟩⟩, ⟨.polynomial 52, [11, 86, 81], ⟨234, true, (173261/500000)⟩⟩, ⟨.polynomial 55, [10, 21, 67], ⟨126, true, (111413/250000)⟩⟩, ⟨.polynomial 72, [22, 33, 34], ⟨269, true, (211261/500000)⟩⟩]
def state39 : List Endpoint := [⟨269, true, (211261/500000)⟩, ⟨126, true, (111413/250000)⟩, ⟨234, true, (173261/500000)⟩, ⟨89, true, (432223/1000000)⟩, ⟨69, true, (14491/40000)⟩, ⟨49, true, (18563/40000)⟩, ⟨14, true, (430497/1000000)⟩, ⟨45, true, (163887/500000)⟩] ++ state38
theorem checked39 : replayWithCorners facts clauses state38 steps39 = some state39 := by
  decide +kernel

def steps40 : List Step := [⟨.polynomial 56, [11, 40, 69], ⟨136, true, (313809/1000000)⟩⟩, ⟨.polynomial 57, [16, 78, 68], ⟨389, true, (324087/1000000)⟩⟩, ⟨.polynomial 73, [4, 1, 26, 86, 60], ⟨236, true, (160783/1000000)⟩⟩, ⟨.polynomial 58, [5, 45, 27, 85, 61], ⟨239, true, (321903/1000000)⟩⟩, ⟨.polynomial 59, [11, 74, 29, 78, 57], ⟨59, true, (146353/1000000)⟩⟩, ⟨.polynomial 10, [101, 90, 11, 29, 65], ⟨13, true, (243607/1000000)⟩⟩, ⟨.polynomial 11, [0, 47, 98, 91, 71], ⟨139, true, (30347/250000)⟩⟩, ⟨.polynomial 61, [92, 77, 0, 83, 59], ⟨149, true, (11031/100000)⟩⟩]
def state40 : List Endpoint := [⟨149, true, (11031/100000)⟩, ⟨139, true, (30347/250000)⟩, ⟨13, true, (243607/1000000)⟩, ⟨59, true, (146353/1000000)⟩, ⟨239, true, (321903/1000000)⟩, ⟨236, true, (160783/1000000)⟩, ⟨389, true, (324087/1000000)⟩, ⟨136, true, (313809/1000000)⟩] ++ state39
theorem checked40 : replayWithCorners facts clauses state39 steps40 = some state40 := by
  decide +kernel

def steps41 : List Step := [⟨.polynomial 62, [7, 101, 77, 55, 19, 63, 73], ⟨367, true, (12587/125000)⟩⟩, ⟨.polynomial 74, [11, 22, 94, 19, 33, 102, 69], ⟨37, true, (94123/500000)⟩⟩, ⟨.polynomial 19, [103, 39, 81, 107, 42, 98, 71], ⟨78, true, (184681/1000000)⟩⟩, ⟨.polynomial 21, [79, 58, 14, 95, 15, 94, 68], ⟨68, true, (26309/200000)⟩⟩, ⟨.polynomial 75, [80, 14, 40, 96, 12, 95, 69], ⟨268, true, (69393/500000)⟩⟩, ⟨.polynomial 63, [50, 11, 84, 9, 43, 90, 70], ⟨278, true, (23933/125000)⟩⟩, ⟨.polynomial 23, [70, 91, 83, 96, 87, 7, 33], ⟨147, true, (167803/1000000)⟩⟩, ⟨.polynomial 64, [112, 86, 44, 108, 110, 37, 79], ⟨247, true, (29483/250000)⟩⟩]
def state41 : List Endpoint := [⟨247, true, (29483/250000)⟩, ⟨147, true, (167803/1000000)⟩, ⟨278, true, (23933/125000)⟩, ⟨268, true, (69393/500000)⟩, ⟨68, true, (26309/200000)⟩, ⟨78, true, (184681/1000000)⟩, ⟨37, true, (94123/500000)⟩, ⟨367, true, (12587/125000)⟩] ++ state40
theorem checked41 : replayWithCorners facts clauses state40 steps41 = some state41 := by
  decide +kernel

def kept42 : List Endpoint := [⟨247, true, (29483/250000)⟩, ⟨147, true, (167803/1000000)⟩, ⟨278, true, (23933/125000)⟩, ⟨268, true, (69393/500000)⟩, ⟨68, true, (26309/200000)⟩, ⟨78, true, (184681/1000000)⟩, ⟨37, true, (94123/500000)⟩, ⟨367, true, (12587/125000)⟩, ⟨149, true, (11031/100000)⟩, ⟨139, true, (30347/250000)⟩, ⟨13, true, (243607/1000000)⟩, ⟨59, true, (146353/1000000)⟩, ⟨239, true, (321903/1000000)⟩, ⟨236, true, (160783/1000000)⟩, ⟨389, true, (324087/1000000)⟩, ⟨126, true, (111413/250000)⟩, ⟨234, true, (173261/500000)⟩, ⟨49, true, (18563/40000)⟩, ⟨157, true, (32403/250000)⟩, ⟨479, true, (108071/500000)⟩, ⟨27, true, (106559/1000000)⟩, ⟨137, true, (120209/1000000)⟩, ⟨17, true, (169863/1000000)⟩, ⟨179, true, (24119/250000)⟩, ⟨67, true, (27049/250000)⟩, ⟨457, true, (131359/1000000)⟩, ⟨123, true, (346061/1000000)⟩, ⟨34, true, (747/2000)⟩, ⟨16, false, (327359/500000)⟩, ⟨26, true, (125509/1000000)⟩, ⟨156, true, (212467/1000000)⟩, ⟨269, false, (735583/1000000)⟩, ⟨135, false, (721/1000)⟩, ⟨145, false, (153/500)⟩, ⟨578, true, (173577/1000000)⟩, ⟨46, true, (49513/500000)⟩, ⟨146, true, (86589/500000)⟩, ⟨349, false, (26011502391/31500500000)⟩, ⟨134, false, (220/251)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (41186462732701/62750000000000)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (41186462732701/62750000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨689, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (279/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (8354738617/15625000000)⟩, ⟨349, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (279/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (267493/500000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨29, true, (93/1000)⟩, ⟨28, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (5491363033/31500500000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked42 : references state41 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 17, 18, 21, 24, 25, 26, 27, 29, 33, 37, 38, 40, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114] = some kept42 := by decide +kernel

def steps42 : List Step := [⟨.polynomial 65, [77, 19, 68, 17, 20, 54, 39], ⟨57, true, (20707/200000)⟩⟩, ⟨.polynomial 27, [9, 8, 10, 54, 63, 50, 39], ⟨679, true, (99189/1000000)⟩⟩, ⟨.polynomial 30, [18, 25, 72, 59, 28, 21, 40], ⟨279, true, (45061/250000)⟩⟩, ⟨.polynomial 66, [76, 2, 28], ⟨45, true, (163947/500000)⟩⟩, ⟨.polynomial 32, [77, 26, 5], ⟨14, true, (215333/500000)⟩⟩, ⟨.polynomial 33, [40, 9, 57], ⟨48, true, (323571/1000000)⟩⟩, ⟨.polynomial 35, [19, 75, 70], ⟨234, true, (346783/1000000)⟩⟩, ⟨.polynomial 36, [76, 10, 59], ⟨248, true, (162393/500000)⟩⟩]
def state42 : List Endpoint := [⟨248, true, (162393/500000)⟩, ⟨234, true, (346783/1000000)⟩, ⟨48, true, (323571/1000000)⟩, ⟨14, true, (215333/500000)⟩, ⟨45, true, (163947/500000)⟩, ⟨279, true, (45061/250000)⟩, ⟨679, true, (99189/1000000)⟩, ⟨57, true, (20707/200000)⟩] ++ kept42
theorem checked42 : replayWithCorners facts clauses kept42 steps42 = some state42 := by
  decide +kernel

def steps43 : List Step := [⟨.polynomial 68, [8, 5, 27], ⟨249, true, (257159/500000)⟩⟩, ⟨.polynomial 69, [77, 11, 43], ⟨258, true, (458041/1000000)⟩⟩, ⟨.polynomial 71, [12, 7, 57], ⟨289, true, (116177/250000)⟩⟩, ⟨.polynomial 70, [75, 18, 64], ⟨347, true, (35837/125000)⟩⟩, ⟨.polynomial 38, [33, 19, 61], ⟨136, true, (62781/200000)⟩⟩, ⟨.polynomial 41, [8, 59], ⟨15, true, (3087/20000)⟩⟩, ⟨.polynomial 43, [7], ⟨123, true, (346783/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 2,3, false⟩, [60, 16, 37, 88, 93, 8, 0], ⟨237, true, (181593/1000000)⟩⟩]
def state43 : List Endpoint := [⟨237, true, (181593/1000000)⟩, ⟨123, true, (346783/1000000)⟩, ⟨15, true, (3087/20000)⟩, ⟨136, true, (62781/200000)⟩, ⟨347, true, (35837/125000)⟩, ⟨289, true, (116177/250000)⟩, ⟨258, true, (458041/1000000)⟩, ⟨249, true, (257159/500000)⟩] ++ state42
theorem checked43 : replayWithCorners facts clauses state42 steps43 = some state43 := by
  decide +kernel

def steps44 : List Step := [⟨.barycentric ⟨(0,4,1), 7, 2,6, false⟩, [61, 17, 38, 89, 45, 85, 31], ⟨267, true, (143799/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,1), 7, 4,5, false⟩, [45, 66, 41, 39, 13, 73, 72], ⟨457, true, (131407/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,7, true⟩, [61, 82, 87, 31, 38, 24, 91], ⟨67, true, (108331/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 3,1, false⟩, [62, 83, 88, 32, 4, 57], ⟨136, false, (580613/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 3,9, false⟩, [63, 84, 89, 33, 32, 57], ⟨369, false, (21907/40000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 4,9, false⟩, [64, 85, 90, 34, 12, 83], ⟨469, true, (34053/200000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 1,9, true⟩, [64, 81, 90, 6, 89, 31, 72], ⟨179, true, (48253/500000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 0,9, true⟩, [64, 5, 91, 23, 97, 40, 34], ⟨79, true, (38791/250000)⟩⟩]
def state44 : List Endpoint := [⟨79, true, (38791/250000)⟩, ⟨179, true, (48253/500000)⟩, ⟨469, true, (34053/200000)⟩, ⟨369, false, (21907/40000)⟩, ⟨136, false, (580613/1000000)⟩, ⟨67, true, (108331/1000000)⟩, ⟨457, true, (131407/1000000)⟩, ⟨267, true, (143799/1000000)⟩] ++ state43
theorem checked44 : replayWithCorners facts clauses state43 steps44 = some state44 := by
  decide +kernel

def steps45 : List Step := [⟨.barycentric ⟨(2,6,9), 7, 3,8, false⟩, [55, 22, 21, 7, 95, 82, 38], ⟨378, true, (5527/40000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 2,3, false⟩, [63, 61, 12, 89, 18, 10], ⟨236, true, (160991/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 0,1, true⟩, [63, 45, 83, 14, 36, 21, 98], ⟨17, true, (170451/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 2,1, true⟩, [64, 46, 84, 15, 12, 97, 94], ⟨127, true, (209207/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 3,1, true⟩, [65, 47, 85, 16, 93, 37], ⟨137, true, (120307/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,2, false⟩, [61, 47, 0, 88, 107, 106, 105], ⟨27, true, (10657/100000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 4,9, false⟩, [10, 79, 37, 1, 92, 38, 8], ⟨479, true, (8649/40000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 5,1, false⟩, [11, 80, 38, 2, 92, 61], ⟨157, true, (129671/1000000)⟩⟩]
def state45 : List Endpoint := [⟨157, true, (129671/1000000)⟩, ⟨479, true, (8649/40000)⟩, ⟨27, true, (10657/100000)⟩, ⟨137, true, (120307/1000000)⟩, ⟨127, true, (209207/1000000)⟩, ⟨17, true, (170451/1000000)⟩, ⟨236, true, (160991/1000000)⟩, ⟨378, true, (5527/40000)⟩] ++ state44
theorem checked45 : replayWithCorners facts clauses state44 steps45 = some state45 := by
  decide +kernel

def steps46 : List Step := [⟨.polynomial 47, [105, 31, 14], ⟨45, true, (163971/500000)⟩⟩, ⟨.polynomial 48, [106, 6, 34], ⟨14, true, (215627/500000)⟩⟩, ⟨.polynomial 49, [107, 10, 3], ⟨49, true, (464389/1000000)⟩⟩, ⟨.polynomial 50, [16, 11, 33], ⟨69, true, (90671/250000)⟩⟩, ⟨.polynomial 51, [41, 12, 83], ⟨89, true, (86569/200000)⟩⟩, ⟨.polynomial 52, [11, 106, 101], ⟨234, true, (346991/1000000)⟩⟩, ⟨.polynomial 55, [10, 21, 87], ⟨126, true, (223003/500000)⟩⟩, ⟨.polynomial 72, [22, 36, 37], ⟨269, true, (6613/15625)⟩⟩]
def state46 : List Endpoint := [⟨269, true, (6613/15625)⟩, ⟨126, true, (223003/500000)⟩, ⟨234, true, (346991/1000000)⟩, ⟨89, true, (86569/200000)⟩, ⟨69, true, (90671/250000)⟩, ⟨49, true, (464389/1000000)⟩, ⟨14, true, (215627/500000)⟩, ⟨45, true, (163971/500000)⟩] ++ state45
theorem checked46 : replayWithCorners facts clauses state45 steps46 = some state46 := by
  decide +kernel

def kept47 : List Endpoint := [⟨269, true, (6613/15625)⟩, ⟨126, true, (223003/500000)⟩, ⟨234, true, (346991/1000000)⟩, ⟨89, true, (86569/200000)⟩, ⟨69, true, (90671/250000)⟩, ⟨49, true, (464389/1000000)⟩, ⟨14, true, (215627/500000)⟩, ⟨45, true, (163971/500000)⟩, ⟨157, true, (129671/1000000)⟩, ⟨479, true, (8649/40000)⟩, ⟨27, true, (10657/100000)⟩, ⟨137, true, (120307/1000000)⟩, ⟨17, true, (170451/1000000)⟩, ⟨378, true, (5527/40000)⟩, ⟨179, true, (48253/500000)⟩, ⟨369, false, (21907/40000)⟩, ⟨67, true, (108331/1000000)⟩, ⟨457, true, (131407/1000000)⟩, ⟨123, true, (346783/1000000)⟩, ⟨15, true, (3087/20000)⟩, ⟨289, true, (116177/250000)⟩, ⟨258, true, (458041/1000000)⟩, ⟨248, true, (162393/500000)⟩, ⟨48, true, (323571/1000000)⟩, ⟨247, true, (29483/250000)⟩, ⟨367, true, (12587/125000)⟩, ⟨149, true, (11031/100000)⟩, ⟨139, true, (30347/250000)⟩, ⟨34, true, (747/2000)⟩, ⟨16, false, (327359/500000)⟩, ⟨26, true, (125509/1000000)⟩, ⟨156, true, (212467/1000000)⟩, ⟨269, false, (735583/1000000)⟩, ⟨135, false, (721/1000)⟩, ⟨145, false, (153/500)⟩, ⟨578, true, (173577/1000000)⟩, ⟨46, true, (49513/500000)⟩, ⟨146, true, (86589/500000)⟩, ⟨349, false, (26011502391/31500500000)⟩, ⟨134, false, (220/251)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (41186462732701/62750000000000)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (41186462732701/62750000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨689, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (279/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (8354738617/15625000000)⟩, ⟨349, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (279/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (267493/500000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨29, true, (93/1000)⟩, ⟨28, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (5491363033/31500500000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked47 : references state46 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 15, 17, 19, 21, 22, 25, 26, 29, 30, 32, 34, 40, 47, 48, 49, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118] = some kept47 := by decide +kernel

def steps47 : List Step := [⟨.polynomial 56, [11, 25, 50], ⟨136, true, (314003/1000000)⟩⟩, ⟨.polynomial 57, [14, 59, 49], ⟨389, true, (12967/40000)⟩⟩, ⟨.polynomial 73, [4, 1, 20, 67, 41], ⟨236, true, (10069/62500)⟩⟩, ⟨.polynomial 58, [5, 30, 21, 66, 42], ⟨239, true, (64527/200000)⟩⟩, ⟨.polynomial 59, [11, 55, 23, 59, 38], ⟨59, true, (73289/500000)⟩⟩, ⟨.polynomial 10, [82, 71, 11, 23, 46], ⟨13, true, (244261/1000000)⟩⟩, ⟨.polynomial 11, [0, 32, 79, 72, 52], ⟨139, true, (121497/1000000)⟩⟩, ⟨.polynomial 61, [73, 58, 0, 64, 40], ⟨149, true, (110329/1000000)⟩⟩]
def state47 : List Endpoint := [⟨149, true, (110329/1000000)⟩, ⟨139, true, (121497/1000000)⟩, ⟨13, true, (244261/1000000)⟩, ⟨59, true, (73289/500000)⟩, ⟨239, true, (64527/200000)⟩, ⟨236, true, (10069/62500)⟩, ⟨389, true, (12967/40000)⟩, ⟨136, true, (314003/1000000)⟩] ++ kept47
theorem checked47 : replayWithCorners facts clauses kept47 steps47 = some state47 := by
  decide +kernel

def steps48 : List Step := [⟨.polynomial 62, [7, 82, 58, 36, 19, 44, 54], ⟨367, true, (100733/1000000)⟩⟩, ⟨.polynomial 74, [11, 21, 75, 19, 27, 83, 50], ⟨37, true, (37731/200000)⟩⟩, ⟨.polynomial 19, [84, 31, 62, 88, 33, 79, 52], ⟨78, true, (11553/62500)⟩⟩, ⟨.polynomial 21, [60, 39, 14, 76, 15, 75, 49], ⟨68, true, (131661/1000000)⟩⟩, ⟨.polynomial 75, [61, 14, 32, 77, 12, 76, 50], ⟨268, true, (34771/250000)⟩⟩, ⟨.polynomial 63, [37, 11, 65, 9, 35, 71, 51], ⟨278, true, (191887/1000000)⟩⟩, ⟨.polynomial 23, [51, 72, 64, 77, 68, 7, 29], ⟨147, true, (33577/200000)⟩⟩, ⟨.polynomial 64, [93, 67, 36, 89, 91, 32, 60], ⟨247, true, (118033/1000000)⟩⟩]
def state48 : List Endpoint := [⟨247, true, (118033/1000000)⟩, ⟨147, true, (33577/200000)⟩, ⟨278, true, (191887/1000000)⟩, ⟨268, true, (34771/250000)⟩, ⟨68, true, (131661/1000000)⟩, ⟨78, true, (11553/62500)⟩, ⟨37, true, (37731/200000)⟩, ⟨367, true, (100733/1000000)⟩] ++ state47
theorem checked48 : replayWithCorners facts clauses state47 steps48 = some state48 := by
  decide +kernel

def steps49 : List Step := [⟨.polynomial 65, [94, 25, 85, 21, 26, 71, 56], ⟨57, true, (51793/500000)⟩⟩, ⟨.polynomial 27, [9, 8, 10, 71, 80, 67, 56], ⟨679, true, (99207/1000000)⟩⟩, ⟨.polynomial 30, [20, 32, 89, 76, 36, 27, 57], ⟨279, true, (90259/500000)⟩⟩, ⟨.polynomial 66, [93, 2, 36], ⟨45, true, (327993/1000000)⟩⟩, ⟨.polynomial 32, [94, 32, 5], ⟨14, true, (53917/125000)⟩⟩, ⟨.polynomial 33, [57, 9, 74], ⟨48, true, (323687/1000000)⟩⟩, ⟨.polynomial 35, [19, 92, 87], ⟨234, true, (10847/31250)⟩⟩, ⟨.polynomial 36, [93, 10, 76], ⟨248, true, (81271/250000)⟩⟩]
def state49 : List Endpoint := [⟨248, true, (81271/250000)⟩, ⟨234, true, (10847/31250)⟩, ⟨48, true, (323687/1000000)⟩, ⟨14, true, (53917/125000)⟩, ⟨45, true, (327993/1000000)⟩, ⟨279, true, (90259/500000)⟩, ⟨679, true, (99207/1000000)⟩, ⟨57, true, (51793/500000)⟩] ++ state48
theorem checked49 : replayWithCorners facts clauses state48 steps49 = some state49 := by
  decide +kernel

def steps50 : List Step := [⟨.polynomial 68, [8, 5, 33], ⟨249, true, (64347/125000)⟩⟩, ⟨.polynomial 69, [94, 11, 60], ⟨258, true, (14327/31250)⟩⟩, ⟨.polynomial 71, [12, 7, 74], ⟨289, true, (93081/200000)⟩⟩, ⟨.polynomial 70, [92, 18, 81], ⟨347, true, (286733/1000000)⟩⟩, ⟨.polynomial 38, [39, 19, 78], ⟨136, true, (7851/25000)⟩⟩, ⟨.polynomial 41, [8, 76], ⟨15, true, (15459/100000)⟩⟩, ⟨.polynomial 43, [7], ⟨123, true, (10847/31250)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 2,3, false⟩, [77, 16, 43, 105, 110, 8, 0], ⟨237, true, (11369/62500)⟩⟩]
def state50 : List Endpoint := [⟨237, true, (11369/62500)⟩, ⟨123, true, (10847/31250)⟩, ⟨15, true, (15459/100000)⟩, ⟨136, true, (7851/25000)⟩, ⟨347, true, (286733/1000000)⟩, ⟨289, true, (93081/200000)⟩, ⟨258, true, (14327/31250)⟩, ⟨249, true, (64347/125000)⟩] ++ state49
theorem checked50 : replayWithCorners facts clauses state49 steps50 = some state50 := by
  decide +kernel

def steps51 : List Step := [⟨.barycentric ⟨(0,4,1), 7, 2,6, false⟩, [78, 17, 44, 106, 62, 102, 33], ⟨267, true, (143847/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,1), 7, 4,5, false⟩, [62, 83, 49, 45, 13, 90, 89], ⟨457, true, (131427/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,7, true⟩, [78, 99, 104, 31, 44, 24, 108], ⟨67, true, (108391/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 3,1, false⟩, [79, 100, 105, 32, 4, 74], ⟨136, false, (72571/125000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 3,9, false⟩, [80, 101, 106, 33, 32, 74], ⟨369, false, (136893/250000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 4,9, false⟩, [81, 102, 107, 34, 12, 100], ⟨469, true, (17033/100000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 1,9, true⟩, [81, 98, 107, 6, 106, 31, 89], ⟨179, true, (96519/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 0,9, true⟩, [81, 5, 108, 23, 114, 44, 34], ⟨79, true, (155257/1000000)⟩⟩]
def state51 : List Endpoint := [⟨79, true, (155257/1000000)⟩, ⟨179, true, (96519/1000000)⟩, ⟨469, true, (17033/100000)⟩, ⟨369, false, (136893/250000)⟩, ⟨136, false, (72571/125000)⟩, ⟨67, true, (108391/1000000)⟩, ⟨457, true, (131427/1000000)⟩, ⟨267, true, (143847/1000000)⟩] ++ state50
theorem checked51 : replayWithCorners facts clauses state50 steps51 = some state51 := by
  decide +kernel

def kept52 : List Endpoint := [⟨79, true, (155257/1000000)⟩, ⟨179, true, (96519/1000000)⟩, ⟨469, true, (17033/100000)⟩, ⟨369, false, (136893/250000)⟩, ⟨136, false, (72571/125000)⟩, ⟨67, true, (108391/1000000)⟩, ⟨457, true, (131427/1000000)⟩, ⟨267, true, (143847/1000000)⟩, ⟨123, true, (10847/31250)⟩, ⟨15, true, (15459/100000)⟩, ⟨136, true, (7851/25000)⟩, ⟨347, true, (286733/1000000)⟩, ⟨289, true, (93081/200000)⟩, ⟨258, true, (14327/31250)⟩, ⟨248, true, (81271/250000)⟩, ⟨234, true, (10847/31250)⟩, ⟨48, true, (323687/1000000)⟩, ⟨14, true, (53917/125000)⟩, ⟨279, true, (90259/500000)⟩, ⟨679, true, (99207/1000000)⟩, ⟨57, true, (51793/500000)⟩, ⟨247, true, (118033/1000000)⟩, ⟨147, true, (33577/200000)⟩, ⟨78, true, (11553/62500)⟩, ⟨367, true, (100733/1000000)⟩, ⟨149, true, (110329/1000000)⟩, ⟨139, true, (121497/1000000)⟩, ⟨13, true, (244261/1000000)⟩, ⟨389, true, (12967/40000)⟩, ⟨157, true, (129671/1000000)⟩, ⟨479, true, (8649/40000)⟩, ⟨34, true, (747/2000)⟩, ⟨16, false, (327359/500000)⟩, ⟨26, true, (125509/1000000)⟩, ⟨156, true, (212467/1000000)⟩, ⟨269, false, (735583/1000000)⟩, ⟨135, false, (721/1000)⟩, ⟨145, false, (153/500)⟩, ⟨578, true, (173577/1000000)⟩, ⟨46, true, (49513/500000)⟩, ⟨146, true, (86589/500000)⟩, ⟨349, false, (26011502391/31500500000)⟩, ⟨134, false, (220/251)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (41186462732701/62750000000000)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (41186462732701/62750000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨689, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (279/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (8354738617/15625000000)⟩, ⟨349, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (279/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (267493/500000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨29, true, (93/1000)⟩, ⟨28, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (5491363033/31500500000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked52 : references state51 [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 12, 13, 14, 16, 17, 18, 19, 21, 22, 23, 24, 25, 29, 31, 32, 33, 34, 38, 48, 49, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119] = some kept52 := by decide +kernel

def steps52 : List Step := [⟨.barycentric ⟨(2,6,9), 7, 3,8, false⟩, [35, 19, 18, 7, 75, 62, 28], ⟨378, true, (138207/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 2,3, false⟩, [43, 41, 11, 69, 16, 9], ⟨236, true, (161193/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 0,1, true⟩, [43, 32, 63, 13, 29, 19, 78], ⟨17, true, (170713/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 2,1, true⟩, [44, 33, 64, 14, 11, 77, 74], ⟨127, true, (52329/250000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 3,1, true⟩, [45, 34, 65, 15, 73, 30], ⟨137, true, (2407/20000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,2, false⟩, [41, 34, 0, 68, 87, 86, 85], ⟨27, true, (4263/40000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 4,9, false⟩, [10, 59, 30, 1, 72, 31, 8], ⟨479, true, (27033/125000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 5,1, false⟩, [11, 60, 31, 2, 72, 41], ⟨157, true, (4053/31250)⟩⟩]
def state52 : List Endpoint := [⟨157, true, (4053/31250)⟩, ⟨479, true, (27033/125000)⟩, ⟨27, true, (4263/40000)⟩, ⟨137, true, (2407/20000)⟩, ⟨127, true, (52329/250000)⟩, ⟨17, true, (170713/1000000)⟩, ⟨236, true, (161193/1000000)⟩, ⟨378, true, (138207/1000000)⟩] ++ kept52
theorem checked52 : replayWithCorners facts clauses kept52 steps52 = some state52 := by
  decide +kernel

def steps53 : List Step := [⟨.polynomial 47, [85, 28, 14], ⟨45, true, (328013/1000000)⟩⟩, ⟨.polynomial 48, [86, 6, 31], ⟨14, true, (215799/500000)⟩⟩, ⟨.polynomial 49, [87, 10, 3], ⟨49, true, (464521/1000000)⟩⟩, ⟨.polynomial 50, [16, 11, 30], ⟨69, true, (72571/200000)⟩⟩, ⟨.polynomial 51, [35, 12, 63], ⟨89, true, (86621/200000)⟩⟩, ⟨.polynomial 52, [11, 86, 81], ⟨234, true, (347193/1000000)⟩⟩, ⟨.polynomial 55, [10, 21, 67], ⟨126, true, (446163/1000000)⟩⟩, ⟨.polynomial 72, [22, 33, 34], ⟨269, true, (105893/250000)⟩⟩]
def state53 : List Endpoint := [⟨269, true, (105893/250000)⟩, ⟨126, true, (446163/1000000)⟩, ⟨234, true, (347193/1000000)⟩, ⟨89, true, (86621/200000)⟩, ⟨69, true, (72571/200000)⟩, ⟨49, true, (464521/1000000)⟩, ⟨14, true, (215799/500000)⟩, ⟨45, true, (328013/1000000)⟩] ++ state52
theorem checked53 : replayWithCorners facts clauses state52 steps53 = some state53 := by
  decide +kernel

def steps54 : List Step := [⟨.polynomial 56, [11, 40, 69], ⟨136, true, (314083/1000000)⟩⟩, ⟨.polynomial 57, [16, 78, 68], ⟨389, true, (324207/1000000)⟩⟩, ⟨.polynomial 73, [4, 1, 26, 86, 60], ⟨236, true, (80621/500000)⟩⟩, ⟨.polynomial 58, [5, 45, 27, 85, 61], ⟨239, true, (4037/12500)⟩⟩, ⟨.polynomial 59, [11, 74, 29, 78, 57], ⟨59, true, (146673/1000000)⟩⟩, ⟨.polynomial 10, [101, 90, 11, 29, 65], ⟨13, true, (48911/200000)⟩⟩, ⟨.polynomial 11, [0, 47, 98, 91, 71], ⟨139, true, (121547/1000000)⟩⟩, ⟨.polynomial 61, [92, 77, 0, 83, 59], ⟨149, true, (55169/500000)⟩⟩]
def state54 : List Endpoint := [⟨149, true, (55169/500000)⟩, ⟨139, true, (121547/1000000)⟩, ⟨13, true, (48911/200000)⟩, ⟨59, true, (146673/1000000)⟩, ⟨239, true, (4037/12500)⟩, ⟨236, true, (80621/500000)⟩, ⟨389, true, (324207/1000000)⟩, ⟨136, true, (314083/1000000)⟩] ++ state53
theorem checked54 : replayWithCorners facts clauses state53 steps54 = some state54 := by
  decide +kernel

def steps55 : List Step := [⟨.polynomial 62, [7, 101, 77, 55, 19, 63, 73], ⟨367, true, (100749/1000000)⟩⟩, ⟨.polynomial 74, [11, 22, 94, 19, 33, 102, 69], ⟨37, true, (47209/250000)⟩⟩, ⟨.polynomial 19, [103, 39, 81, 107, 42, 98, 71], ⟨78, true, (7397/40000)⟩⟩, ⟨.polynomial 21, [79, 58, 14, 95, 15, 94, 68], ⟨68, true, (13171/100000)⟩⟩, ⟨.polynomial 75, [80, 14, 40, 96, 12, 95, 69], ⟨268, true, (139223/1000000)⟩⟩, ⟨.polynomial 63, [50, 11, 84, 9, 43, 90, 70], ⟨278, true, (7683/40000)⟩⟩, ⟨.polynomial 23, [70, 91, 83, 96, 87, 7, 33], ⟨147, true, (6717/40000)⟩⟩, ⟨.polynomial 64, [112, 86, 44, 108, 110, 37, 79], ⟨247, true, (369/3125)⟩⟩]
def state55 : List Endpoint := [⟨247, true, (369/3125)⟩, ⟨147, true, (6717/40000)⟩, ⟨278, true, (7683/40000)⟩, ⟨268, true, (139223/1000000)⟩, ⟨68, true, (13171/100000)⟩, ⟨78, true, (7397/40000)⟩, ⟨37, true, (47209/250000)⟩, ⟨367, true, (100749/1000000)⟩] ++ state54
theorem checked55 : replayWithCorners facts clauses state54 steps55 = some state55 := by
  decide +kernel

def kept56 : List Endpoint := [⟨247, true, (369/3125)⟩, ⟨147, true, (6717/40000)⟩, ⟨278, true, (7683/40000)⟩, ⟨268, true, (139223/1000000)⟩, ⟨68, true, (13171/100000)⟩, ⟨78, true, (7397/40000)⟩, ⟨37, true, (47209/250000)⟩, ⟨367, true, (100749/1000000)⟩, ⟨149, true, (55169/500000)⟩, ⟨139, true, (121547/1000000)⟩, ⟨13, true, (48911/200000)⟩, ⟨59, true, (146673/1000000)⟩, ⟨239, true, (4037/12500)⟩, ⟨236, true, (80621/500000)⟩, ⟨389, true, (324207/1000000)⟩, ⟨126, true, (446163/1000000)⟩, ⟨234, true, (347193/1000000)⟩, ⟨49, true, (464521/1000000)⟩, ⟨157, true, (4053/31250)⟩, ⟨479, true, (27033/125000)⟩, ⟨27, true, (4263/40000)⟩, ⟨137, true, (2407/20000)⟩, ⟨17, true, (170713/1000000)⟩, ⟨179, true, (96519/1000000)⟩, ⟨67, true, (108391/1000000)⟩, ⟨457, true, (131427/1000000)⟩, ⟨123, true, (10847/31250)⟩, ⟨34, true, (747/2000)⟩, ⟨16, false, (327359/500000)⟩, ⟨26, true, (125509/1000000)⟩, ⟨156, true, (212467/1000000)⟩, ⟨269, false, (735583/1000000)⟩, ⟨135, false, (721/1000)⟩, ⟨145, false, (153/500)⟩, ⟨578, true, (173577/1000000)⟩, ⟨46, true, (49513/500000)⟩, ⟨146, true, (86589/500000)⟩, ⟨349, false, (26011502391/31500500000)⟩, ⟨134, false, (220/251)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (41186462732701/62750000000000)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (41186462732701/62750000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨689, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (279/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (8354738617/15625000000)⟩, ⟨349, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (279/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (267493/500000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨29, true, (93/1000)⟩, ⟨28, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (5491363033/31500500000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked56 : references state55 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 17, 18, 21, 24, 25, 26, 27, 29, 33, 37, 38, 40, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114] = some kept56 := by decide +kernel

def steps56 : List Step := [⟨.polynomial 65, [77, 19, 68, 17, 20, 54, 39], ⟨57, true, (12951/125000)⟩⟩, ⟨.polynomial 27, [9, 8, 10, 54, 63, 50, 39], ⟨679, true, (6201/62500)⟩⟩, ⟨.polynomial 30, [18, 25, 72, 59, 28, 21, 40], ⟨279, true, (1129/6250)⟩⟩, ⟨.polynomial 66, [76, 2, 28], ⟨45, true, (65607/200000)⟩⟩, ⟨.polynomial 32, [77, 26, 5], ⟨14, true, (215819/500000)⟩⟩, ⟨.polynomial 33, [40, 9, 57], ⟨48, true, (40467/125000)⟩⟩, ⟨.polynomial 35, [19, 75, 70], ⟨234, true, (173621/500000)⟩⟩, ⟨.polynomial 36, [76, 10, 59], ⟨248, true, (325223/1000000)⟩⟩]
def state56 : List Endpoint := [⟨248, true, (325223/1000000)⟩, ⟨234, true, (173621/500000)⟩, ⟨48, true, (40467/125000)⟩, ⟨14, true, (215819/500000)⟩, ⟨45, true, (65607/200000)⟩, ⟨279, true, (1129/6250)⟩, ⟨679, true, (6201/62500)⟩, ⟨57, true, (12951/125000)⟩] ++ kept56
theorem checked56 : replayWithCorners facts clauses kept56 steps56 = some state56 := by
  decide +kernel

def steps57 : List Step := [⟨.polynomial 68, [8, 5, 27], ⟨249, true, (64373/125000)⟩⟩, ⟨.polynomial 69, [77, 11, 43], ⟨258, true, (114663/250000)⟩⟩, ⟨.polynomial 70, [74, 17, 63], ⟨347, true, (286749/1000000)⟩⟩, ⟨.polynomial 38, [32, 18, 60], ⟨136, true, (314099/1000000)⟩⟩, ⟨.polynomial 41, [7, 58], ⟨15, true, (77349/500000)⟩⟩, ⟨.polynomial 43, [6], ⟨123, true, (173621/500000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 2,3, false⟩, [59, 15, 36, 87, 92, 7, 0], ⟨237, true, (182041/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 2,6, false⟩, [60, 16, 37, 88, 44, 84, 30], ⟨267, true, (35967/250000)⟩⟩]
def state57 : List Endpoint := [⟨267, true, (35967/250000)⟩, ⟨237, true, (182041/1000000)⟩, ⟨123, true, (173621/500000)⟩, ⟨15, true, (77349/500000)⟩, ⟨136, true, (314099/1000000)⟩, ⟨347, true, (286749/1000000)⟩, ⟨258, true, (114663/250000)⟩, ⟨249, true, (64373/125000)⟩] ++ state56
theorem checked57 : replayWithCorners facts clauses state56 steps57 = some state57 := by
  decide +kernel

def steps58 : List Step := [⟨.barycentric ⟨(0,6,1), 7, 4,5, false⟩, [44, 65, 40, 38, 12, 72, 71], ⟨457, true, (32859/250000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,7, true⟩, [60, 81, 86, 30, 37, 23, 90], ⟨67, true, (108417/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 3,1, false⟩, [61, 82, 87, 31, 4, 56], ⟨136, false, (145137/250000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 3,9, false⟩, [62, 83, 88, 32, 31, 56], ⟨369, false, (273763/500000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 4,9, false⟩, [63, 84, 89, 33, 11, 82], ⟨469, true, (170359/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 1,9, true⟩, [63, 80, 89, 6, 88, 30, 71], ⟨179, true, (3861/40000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 0,9, true⟩, [63, 5, 90, 22, 96, 39, 33], ⟨79, true, (155297/1000000)⟩⟩, ⟨.barycentric ⟨(2,6,9), 7, 3,8, false⟩, [54, 21, 20, 7, 94, 81, 37], ⟨378, true, (6911/50000)⟩⟩]
def state58 : List Endpoint := [⟨378, true, (6911/50000)⟩, ⟨79, true, (155297/1000000)⟩, ⟨179, true, (3861/40000)⟩, ⟨469, true, (170359/1000000)⟩, ⟨369, false, (273763/500000)⟩, ⟨136, false, (145137/250000)⟩, ⟨67, true, (108417/1000000)⟩, ⟨457, true, (32859/250000)⟩] ++ state57
theorem checked58 : replayWithCorners facts clauses state57 steps58 = some state58 := by
  decide +kernel

def steps59 : List Step := [⟨.barycentric ⟨(3,4,1), 6, 2,3, false⟩, [62, 60, 12, 88, 17, 10], ⟨236, true, (161281/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 0,1, true⟩, [62, 44, 82, 14, 35, 20, 97], ⟨17, true, (170831/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 2,1, true⟩, [63, 45, 83, 15, 12, 96, 93], ⟨127, true, (52341/250000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 3,1, true⟩, [64, 46, 84, 16, 92, 36], ⟨137, true, (12037/100000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,2, false⟩, [60, 46, 0, 87, 106, 105, 104], ⟨27, true, (106577/1000000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 4,9, false⟩, [10, 78, 36, 1, 91, 37, 8], ⟨479, true, (216281/1000000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 5,1, false⟩, [11, 79, 37, 2, 91, 60], ⟨157, true, (32427/250000)⟩⟩, ⟨.polynomial 47, [104, 30, 14], ⟨45, true, (82011/250000)⟩⟩]
def state59 : List Endpoint := [⟨45, true, (82011/250000)⟩, ⟨157, true, (32427/250000)⟩, ⟨479, true, (216281/1000000)⟩, ⟨27, true, (106577/1000000)⟩, ⟨137, true, (12037/100000)⟩, ⟨127, true, (52341/250000)⟩, ⟨17, true, (170831/1000000)⟩, ⟨236, true, (161281/1000000)⟩] ++ state58
theorem checked59 : replayWithCorners facts clauses state58 steps59 = some state59 := by
  decide +kernel

def kept60 : List Endpoint := [⟨45, true, (82011/250000)⟩, ⟨157, true, (32427/250000)⟩, ⟨479, true, (216281/1000000)⟩, ⟨27, true, (106577/1000000)⟩, ⟨137, true, (12037/100000)⟩, ⟨127, true, (52341/250000)⟩, ⟨17, true, (170831/1000000)⟩, ⟨236, true, (161281/1000000)⟩, ⟨378, true, (6911/50000)⟩, ⟨79, true, (155297/1000000)⟩, ⟨179, true, (3861/40000)⟩, ⟨369, false, (273763/500000)⟩, ⟨67, true, (108417/1000000)⟩, ⟨457, true, (32859/250000)⟩, ⟨267, true, (35967/250000)⟩, ⟨123, true, (173621/500000)⟩, ⟨15, true, (77349/500000)⟩, ⟨258, true, (114663/250000)⟩, ⟨248, true, (325223/1000000)⟩, ⟨48, true, (40467/125000)⟩, ⟨679, true, (6201/62500)⟩, ⟨247, true, (369/3125)⟩, ⟨147, true, (6717/40000)⟩, ⟨78, true, (7397/40000)⟩, ⟨367, true, (100749/1000000)⟩, ⟨149, true, (55169/500000)⟩, ⟨139, true, (121547/1000000)⟩, ⟨34, true, (747/2000)⟩, ⟨16, false, (327359/500000)⟩, ⟨26, true, (125509/1000000)⟩, ⟨135, false, (721/1000)⟩, ⟨145, false, (153/500)⟩, ⟨578, true, (173577/1000000)⟩, ⟨46, true, (49513/500000)⟩, ⟨146, true, (86589/500000)⟩, ⟨349, false, (26011502391/31500500000)⟩, ⟨134, false, (220/251)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (41186462732701/62750000000000)⟩, ⟨234, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨14, false, (189/251)⟩, ⟨789, true, (93/1000)⟩, ⟨689, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (279/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨349, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (279/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (267493/500000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨29, true, (93/1000)⟩, ⟨28, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (5491363033/31500500000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked60 : references state59 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 14, 15, 16, 18, 19, 22, 24, 26, 30, 32, 33, 37, 39, 40, 41, 59, 60, 61, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 75, 76, 77, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 91, 92, 94, 95, 96, 97, 98, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110] = some kept60 := by decide +kernel

def steps60 : List Step := [⟨.polynomial 48, [66, 6, 22], ⟨14, true, (107939/250000)⟩⟩, ⟨.polynomial 49, [67, 10, 3], ⟨49, true, (232289/500000)⟩⟩, ⟨.polynomial 50, [14, 11, 22], ⟨69, true, (36293/100000)⟩⟩, ⟨.polynomial 51, [26, 12, 46], ⟨89, true, (216611/500000)⟩⟩, ⟨.polynomial 52, [11, 66, 62], ⟨234, true, (347281/1000000)⟩⟩, ⟨.polynomial 55, [10, 19, 50], ⟨126, true, (55779/125000)⟩⟩, ⟨.polynomial 56, [10, 30, 51], ⟨136, true, (314119/1000000)⟩⟩, ⟨.polynomial 57, [15, 60, 50], ⟨389, true, (16211/50000)⟩⟩]
def state60 : List Endpoint := [⟨389, true, (16211/50000)⟩, ⟨136, true, (314119/1000000)⟩, ⟨126, true, (55779/125000)⟩, ⟨234, true, (347281/1000000)⟩, ⟨89, true, (216611/500000)⟩, ⟨69, true, (36293/100000)⟩, ⟨49, true, (232289/500000)⟩, ⟨14, true, (107939/250000)⟩] ++ kept60
theorem checked60 : replayWithCorners facts clauses kept60 steps60 = some state60 := by
  decide +kernel

def steps61 : List Step := [⟨.polynomial 73, [3, 1, 23, 66, 44], ⟨236, true, (80651/500000)⟩⟩, ⟨.polynomial 58, [4, 35, 24, 65, 45], ⟨239, true, (323101/1000000)⟩⟩, ⟨.polynomial 59, [10, 56, 26, 60, 41], ⟨59, true, (29343/200000)⟩⟩, ⟨.polynomial 10, [80, 70, 10, 26, 49], ⟨13, true, (122343/500000)⟩⟩, ⟨.polynomial 11, [0, 37, 77, 71, 54], ⟨139, true, (121569/1000000)⟩⟩, ⟨.polynomial 61, [72, 59, 0, 65, 43], ⟨149, true, (110341/1000000)⟩⟩, ⟨.polynomial 62, [7, 80, 59, 41, 18, 47, 56], ⟨367, true, (25189/250000)⟩⟩, ⟨.polynomial 74, [10, 21, 74, 18, 30, 81, 53], ⟨37, true, (47229/250000)⟩⟩]
def state61 : List Endpoint := [⟨37, true, (47229/250000)⟩, ⟨367, true, (25189/250000)⟩, ⟨149, true, (110341/1000000)⟩, ⟨139, true, (121569/1000000)⟩, ⟨13, true, (122343/500000)⟩, ⟨59, true, (29343/200000)⟩, ⟨239, true, (323101/1000000)⟩, ⟨236, true, (80651/500000)⟩] ++ state60
theorem checked61 : replayWithCorners facts clauses state60 steps61 = some state61 := by
  decide +kernel

def steps62 : List Step := [⟨.polynomial 19, [82, 33, 63, 86, 35, 77, 55], ⟨78, true, (92479/500000)⟩⟩, ⟨.polynomial 21, [61, 44, 13, 75, 14, 74, 52], ⟨68, true, (32933/250000)⟩⟩, ⟨.polynomial 63, [39, 10, 65, 8, 36, 71, 53], ⟨278, true, (96079/500000)⟩⟩, ⟨.polynomial 23, [53, 72, 64, 75, 68, 6, 30], ⟨147, true, (167943/1000000)⟩⟩, ⟨.polynomial 64, [90, 67, 37, 86, 88, 33, 61], ⟨247, true, (118101/1000000)⟩⟩, ⟨.polynomial 65, [91, 23, 82, 19, 24, 71, 58], ⟨57, true, (51809/500000)⟩⟩, ⟨.polynomial 27, [8, 7, 9, 71, 78, 67, 58], ⟨679, true, (99219/1000000)⟩⟩, ⟨.polynomial 30, [18, 33, 86, 76, 38, 25, 59], ⟨279, true, (180693/1000000)⟩⟩]
def state62 : List Endpoint := [⟨279, true, (180693/1000000)⟩, ⟨679, true, (99219/1000000)⟩, ⟨57, true, (51809/500000)⟩, ⟨247, true, (118101/1000000)⟩, ⟨147, true, (167943/1000000)⟩, ⟨278, true, (96079/500000)⟩, ⟨68, true, (32933/250000)⟩, ⟨78, true, (92479/500000)⟩] ++ state61
theorem checked62 : replayWithCorners facts clauses state61 steps62 = some state62 := by
  decide +kernel

def kept63 : List Endpoint := [⟨279, true, (180693/1000000)⟩, ⟨679, true, (99219/1000000)⟩, ⟨57, true, (51809/500000)⟩, ⟨247, true, (118101/1000000)⟩, ⟨147, true, (167943/1000000)⟩, ⟨278, true, (96079/500000)⟩, ⟨68, true, (32933/250000)⟩, ⟨78, true, (92479/500000)⟩, ⟨37, true, (47229/250000)⟩, ⟨367, true, (25189/250000)⟩, ⟨149, true, (110341/1000000)⟩, ⟨139, true, (121569/1000000)⟩, ⟨13, true, (122343/500000)⟩, ⟨59, true, (29343/200000)⟩, ⟨239, true, (323101/1000000)⟩, ⟨236, true, (80651/500000)⟩, ⟨126, true, (55779/125000)⟩, ⟨49, true, (232289/500000)⟩, ⟨157, true, (32427/250000)⟩, ⟨479, true, (216281/1000000)⟩, ⟨27, true, (106577/1000000)⟩, ⟨137, true, (12037/100000)⟩, ⟨17, true, (170831/1000000)⟩, ⟨67, true, (108417/1000000)⟩, ⟨457, true, (32859/250000)⟩, ⟨34, true, (747/2000)⟩, ⟨16, false, (327359/500000)⟩, ⟨26, true, (125509/1000000)⟩, ⟨135, false, (721/1000)⟩, ⟨578, true, (173577/1000000)⟩, ⟨46, true, (49513/500000)⟩, ⟨146, true, (86589/500000)⟩, ⟨349, false, (26011502391/31500500000)⟩, ⟨134, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (41186462732701/62750000000000)⟩, ⟨234, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨789, true, (93/1000)⟩, ⟨689, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (279/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨349, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (279/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨29, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (5491363033/31500500000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked63 : references state62 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 18, 22, 25, 26, 27, 28, 30, 36, 37, 51, 52, 53, 54, 56, 57, 58, 59, 60, 62, 63, 64, 66, 67, 68, 69, 70, 71, 72, 73, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 88, 89, 90, 91, 93, 94, 95] = some kept63 := by decide +kernel

def steps63 : List Step := [⟨.polynomial 66, [59, 2, 24], ⟨45, true, (164027/500000)⟩⟩, ⟨.polynomial 32, [60, 23, 5], ⟨14, true, (215887/500000)⟩⟩, ⟨.polynomial 33, [32, 8, 45], ⟨48, true, (161879/500000)⟩⟩, ⟨.polynomial 35, [18, 59, 55], ⟨234, true, (173651/500000)⟩⟩, ⟨.polynomial 68, [7, 4, 23], ⟨249, true, (20603/40000)⟩⟩, ⟨.polynomial 69, [60, 10, 34], ⟨258, true, (91747/200000)⟩⟩, ⟨.polynomial 71, [11, 6, 44], ⟨289, true, (465851/1000000)⟩⟩, ⟨.polynomial 70, [59, 16, 51], ⟨347, true, (71689/250000)⟩⟩]
def state63 : List Endpoint := [⟨347, true, (71689/250000)⟩, ⟨289, true, (465851/1000000)⟩, ⟨258, true, (91747/200000)⟩, ⟨249, true, (20603/40000)⟩, ⟨234, true, (173651/500000)⟩, ⟨48, true, (161879/500000)⟩, ⟨14, true, (215887/500000)⟩, ⟨45, true, (164027/500000)⟩] ++ kept63
theorem checked63 : replayWithCorners facts clauses kept63 steps63 = some state63 := by
  decide +kernel

def steps64 : List Step := [⟨.polynomial 38, [29, 17, 48], ⟨136, true, (157063/500000)⟩⟩, ⟨.polynomial 43, [5], ⟨123, true, (173651/500000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 2,6, false⟩, [47, 14, 32, 69, 37, 66, 26], ⟨267, true, (143877/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,1), 7, 4,5, false⟩, [37, 51, 34, 33, 10, 57, 56], ⟨457, true, (1643/12500)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,7, true⟩, [48, 64, 68, 27, 32, 20, 71], ⟨67, true, (27107/250000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 3,1, false⟩, [49, 65, 69, 28, 3, 46], ⟨136, false, (29027/50000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 3,9, false⟩, [50, 66, 70, 29, 28, 46], ⟨369, false, (273753/500000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 4,9, false⟩, [51, 67, 71, 30, 10, 65], ⟨469, true, (42593/250000)⟩⟩]
def state64 : List Endpoint := [⟨469, true, (42593/250000)⟩, ⟨369, false, (273753/500000)⟩, ⟨136, false, (29027/50000)⟩, ⟨67, true, (27107/250000)⟩, ⟨457, true, (1643/12500)⟩, ⟨267, true, (143877/1000000)⟩, ⟨123, true, (173651/500000)⟩, ⟨136, true, (157063/500000)⟩] ++ state63
theorem checked64 : replayWithCorners facts clauses state63 steps64 = some state64 := by
  decide +kernel

def steps65 : List Step := [⟨.barycentric ⟨(2,4,5), 7, 0,9, true⟩, [51, 4, 71, 19, 76, 33, 29], ⟨79, true, (77657/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 2,3, false⟩, [50, 48, 8, 69, 13, 7], ⟨236, true, (161319/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 0,1, true⟩, [50, 37, 65, 10, 30, 16, 76], ⟨17, true, (42721/250000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 3,1, true⟩, [51, 38, 66, 11, 72, 30], ⟨137, true, (60189/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,2, false⟩, [48, 38, 0, 68, 83, 82, 81], ⟨27, true, (53289/500000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 4,9, false⟩, [7, 61, 30, 1, 71, 31, 5], ⟨479, true, (6759/31250)⟩⟩, ⟨.polynomial 48, [81, 3, 26], ⟨14, true, (431827/1000000)⟩⟩, ⟨.polynomial 49, [82, 6, 1], ⟨49, true, (232301/500000)⟩⟩]
def state65 : List Endpoint := [⟨49, true, (232301/500000)⟩, ⟨14, true, (431827/1000000)⟩, ⟨479, true, (6759/31250)⟩, ⟨27, true, (53289/500000)⟩, ⟨137, true, (60189/500000)⟩, ⟨17, true, (42721/250000)⟩, ⟨236, true, (161319/1000000)⟩, ⟨79, true, (77657/500000)⟩] ++ state64
theorem checked65 : replayWithCorners facts clauses state64 steps65 = some state65 := by
  decide +kernel

def kept66 : List Endpoint := [⟨49, true, (232301/500000)⟩, ⟨14, true, (431827/1000000)⟩, ⟨479, true, (6759/31250)⟩, ⟨27, true, (53289/500000)⟩, ⟨137, true, (60189/500000)⟩, ⟨17, true, (42721/250000)⟩, ⟨236, true, (161319/1000000)⟩, ⟨79, true, (77657/500000)⟩, ⟨369, false, (273753/500000)⟩, ⟨67, true, (27107/250000)⟩, ⟨267, true, (143877/1000000)⟩, ⟨123, true, (173651/500000)⟩, ⟨289, true, (465851/1000000)⟩, ⟨258, true, (91747/200000)⟩, ⟨48, true, (161879/500000)⟩, ⟨279, true, (180693/1000000)⟩, ⟨679, true, (99219/1000000)⟩, ⟨78, true, (92479/500000)⟩, ⟨367, true, (25189/250000)⟩, ⟨149, true, (110341/1000000)⟩, ⟨34, true, (747/2000)⟩, ⟨135, false, (721/1000)⟩, ⟨46, true, (49513/500000)⟩, ⟨146, true, (86589/500000)⟩, ⟨349, false, (26011502391/31500500000)⟩, ⟨134, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (41186462732701/62750000000000)⟩, ⟨234, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨789, true, (93/1000)⟩, ⟨689, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (279/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨349, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (279/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (5491363033/31500500000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked66 : references state65 [0, 1, 2, 3, 4, 5, 6, 7, 9, 11, 13, 14, 17, 18, 21, 24, 25, 31, 33, 34, 49, 52, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 71, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 85, 86, 87] = some kept66 := by decide +kernel

def steps66 : List Step := [⟨.polynomial 76, [5, 9, 32], ⟨16, true, (46539/125000)⟩⟩, ⟨.polynomial 50, [10, 8, 17], ⟨69, true, (362961/1000000)⟩⟩, ⟨.polynomial 51, [19, 9, 32], ⟨89, true, (54159/125000)⟩⟩, ⟨.polynomial 52, [9, 48, 44], ⟨234, true, (347319/1000000)⟩⟩, ⟨.polynomial 72, [14, 19, 20], ⟨269, true, (423789/1000000)⟩⟩, ⟨.polynomial 56, [9, 23, 37], ⟨136, true, (157067/500000)⟩⟩, ⟨.polynomial 73, [2, 0, 17, 47, 31], ⟨236, true, (10083/62500)⟩⟩, ⟨.polynomial 10, [56, 49, 8, 18, 33], ⟨13, true, (244743/1000000)⟩⟩]
def state66 : List Endpoint := [⟨13, true, (244743/1000000)⟩, ⟨236, true, (10083/62500)⟩, ⟨136, true, (157067/500000)⟩, ⟨269, true, (423789/1000000)⟩, ⟨234, true, (347319/1000000)⟩, ⟨89, true, (54159/125000)⟩, ⟨69, true, (362961/1000000)⟩, ⟨16, true, (46539/125000)⟩] ++ kept66
theorem checked66 : replayWithCorners facts clauses kept66 steps66 = some state66 := by
  decide +kernel

def steps67 : List Step := [⟨.polynomial 11, [0, 27, 55, 50, 37], ⟨139, true, (60789/500000)⟩⟩, ⟨.polynomial 62, [3, 57, 41, 29, 13, 31, 38], ⟨367, true, (100759/1000000)⟩⟩, ⟨.polynomial 74, [6, 15, 52, 13, 21, 58, 36], ⟨37, true, (23619/125000)⟩⟩, ⟨.polynomial 19, [59, 24, 45, 61, 25, 55, 38], ⟨78, true, (184973/1000000)⟩⟩, ⟨.polynomial 21, [43, 32, 9, 53, 10, 52, 36], ⟨68, true, (131741/1000000)⟩⟩, ⟨.polynomial 75, [44, 9, 25, 54, 8, 53, 37], ⟨268, true, (8707/62500)⟩⟩, ⟨.polynomial 23, [37, 51, 46, 53, 50, 5, 22], ⟨147, true, (167951/1000000)⟩⟩, ⟨.polynomial 32, [63, 20, 0], ⟨14, true, (86367/200000)⟩⟩]
def state67 : List Endpoint := [⟨14, true, (86367/200000)⟩, ⟨147, true, (167951/1000000)⟩, ⟨268, true, (8707/62500)⟩, ⟨68, true, (131741/1000000)⟩, ⟨78, true, (184973/1000000)⟩, ⟨37, true, (23619/125000)⟩, ⟨367, true, (100759/1000000)⟩, ⟨139, true, (60789/500000)⟩] ++ state66
theorem checked67 : replayWithCorners facts clauses state66 steps67 = some state67 := by
  decide +kernel

def steps68 : List Step := [⟨.polynomial 33, [38, 3, 51], ⟨48, true, (323767/1000000)⟩⟩, ⟨.polynomial 35, [10, 62, 58], ⟨234, true, (5427/15625)⟩⟩, ⟨.polynomial 36, [63, 4, 53], ⟨248, true, (5083/15625)⟩⟩, ⟨.polynomial 70, [60, 9, 55], ⟨347, true, (286759/1000000)⟩⟩, ⟨.polynomial 38, [24, 10, 52], ⟨136, true, (314137/1000000)⟩⟩, ⟨.polynomial 43, [3], ⟨123, true, (5427/15625)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,7, true⟩, [50, 63, 67, 15, 25, 11, 70], ⟨67, true, (54217/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 2,3, false⟩, [48, 46, 2, 64, 5, 1], ⟨236, true, (20167/125000)⟩⟩]
def state68 : List Endpoint := [⟨236, true, (20167/125000)⟩, ⟨67, true, (54217/500000)⟩, ⟨123, true, (5427/15625)⟩, ⟨136, true, (314137/1000000)⟩, ⟨347, true, (286759/1000000)⟩, ⟨248, true, (5083/15625)⟩, ⟨234, true, (5427/15625)⟩, ⟨48, true, (323767/1000000)⟩] ++ state67
theorem checked68 : replayWithCorners facts clauses state67 steps68 = some state68 := by
  decide +kernel

def kept69 : List Endpoint := [⟨236, true, (20167/125000)⟩, ⟨67, true, (54217/500000)⟩, ⟨347, true, (286759/1000000)⟩, ⟨248, true, (5083/15625)⟩, ⟨48, true, (323767/1000000)⟩, ⟨14, true, (86367/200000)⟩, ⟨147, true, (167951/1000000)⟩, ⟨68, true, (131741/1000000)⟩, ⟨78, true, (184973/1000000)⟩, ⟨13, true, (244743/1000000)⟩, ⟨16, true, (46539/125000)⟩, ⟨49, true, (232301/500000)⟩, ⟨479, true, (6759/31250)⟩, ⟨135, false, (721/1000)⟩, ⟨349, false, (26011502391/31500500000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (279/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨349, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (279/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked69 : references state68 [0, 1, 4, 5, 7, 8, 9, 11, 12, 16, 23, 24, 26, 45, 48, 56, 57, 58, 59, 61, 62, 63, 64, 67, 68, 69, 70, 71, 72, 73, 75] = some kept69 := by decide +kernel

def steps69 : List Step := [⟨.barycentric ⟨(3,4,9), 7, 0,1, true⟩, [14, 12, 19, 2, 9, 5, 27], ⟨17, true, (170907/1000000)⟩⟩]
def state69 : List Endpoint := [⟨17, true, (170907/1000000)⟩] ++ kept69
theorem checked69 : replayWithCorners facts clauses kept69 steps69 = some state69 := by
  decide +kernel

def factor0 : Polynomial := [(-1,[11]), (1,[0]), (1,[3, 10]), (-1,[0, 10]), ((-323767/1000000),[])]
def factor1 : Polynomial := [(1,[13]), (-1,[0]), (-1,[3, 12]), (1,[0, 12]), ((-232301/500000),[])]
def factor2 : Polynomial := [(1,[5]), (-1,[0]), ((-86367/200000),[])]
def factor3 : Polynomial := [(-1,[11]), (1,[1, 11]), (1,[3, 10]), (-1,[1, 3]), ((-5083/15625),[])]
def factor4 : Polynomial := [(-1,[11]), (1,[2, 11]), (1,[3, 10]), (-1,[2, 3]), ((-93/1000),[])]
def factor5 : Polynomial := [(1,[13]), (-1,[2, 13]), (-1,[3, 12]), (1,[2, 3]), ((-347/500),[])]
def factor6 : Polynomial := [(-1,[4, 5]), (1,[2, 5]), (-1,[2]), ((721/1000),[])]
def factor7 : Polynomial := [(1,[4, 13]), (1,[5, 12]), (-1,[4, 5]), (-1,[12]), ((-93/1000),[])]
def factor8 : Polynomial := [(1,[2, 7]), (-1,[1, 7]), ((-20167/125000),[])]
def factor9 : Polynomial := [(1,[5, 6]), (-1,[0, 6]), ((-46539/125000),[])]
def factor10 : Polynomial := [(1,[5, 8]), (-1,[0, 8]), ((-170907/1000000),[])]
def factor11 : Polynomial := [(1,[6, 9]), (-1,[0, 6]), (-1,[7, 8]), (1,[0, 8]), ((-54217/500000),[])]
def factor12 : Polynomial := [(-1,[6, 9]), (1,[5, 6]), (1,[7, 8]), (-1,[5, 8]), ((-93/1000),[])]
def factor13 : Polynomial := [(-1,[9]), (-1,[5, 8]), (1,[5]), (1,[3, 8]), ((-167951/1000000),[])]
def factor14 : Polynomial := [(-1,[6, 11]), (1,[0, 6]), (1,[7, 10]), (-1,[0, 10]), ((-131741/1000000),[])]
def factor15 : Polynomial := [(-1,[8, 11]), (1,[0, 8]), (1,[9, 10]), (-1,[0, 10]), ((-184973/1000000),[])]
def factor16 : Polynomial := [(1,[9]), (-1,[0]), (-1,[3, 8]), (1,[0, 8]), ((-93/1000),[])]
def factor17 : Polynomial := [(-1,[4, 9]), (1,[1, 9]), (1,[8]), (-1,[1]), ((-93/1000),[])]
def factor18 : Polynomial := [(-1,[4, 7]), (1,[2, 7]), (1,[6]), (-1,[2]), ((-93/1000),[])]
def factor19 : Polynomial := [(1,[5]),(-1,[3])]
def factor20 : Polynomial := [(1,[2]),(-1,[4])]
def factor21 : Polynomial := [(1,[3]), (-1,[11]), (-1,[2, 3]), (1,[2, 11]), ((-93/1000),[])]
def factor22 : Polynomial := [(1,[5, 12]), (-1,[0, 12]), ((-93/1000),[])]
def factor23 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor24 : Polynomial := [(1,[4]),(-1,[3])]
namespace CoordinateRelation25
def rel : Relation := Relation.quad (2,3,8,4) [6] false
end CoordinateRelation25
def factor25 : Polynomial := [(1,[2, 11]), (-1,[11]), (1,[3, 10]), (-1,[1, 3]), ((-449/1000),[])]
namespace CoordinateRelation26
def terms : SignedPoly := [(1,[(0,3,1)]),(-1,[(0,5,1)])]
end CoordinateRelation26
def factor26 : Polynomial := [(1,[2, 5]), (-1,[0, 2]), (-1,[4, 5]), (1,[0, 4])]
def factor27 : Polynomial := [(-1,[0, 1]), (1,[0, 2]), ((-93/1000),[])]
def factor28 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor29 : Polynomial := [(1,[5, 12]), (-1,[0, 12]), ((-93/1000),[])]
def factor30 : Polynomial := [(1,[2, 11]), (-1,[1, 11]), ((-93/1000),[])]
def factor31 : Polynomial := [((721/1000),[]), (-1,[2]), (-1,[3, 4]), (1,[2, 3])]
def factor32 : Polynomial := [(1,[6, 11]), (-1,[3, 6]), (-1,[11]), (-1,[7, 10]), (1,[7]), (1,[3, 10]), ((-93/1000),[])]
def factor33 : Polynomial := [(1,[8, 11]), (-1,[3, 8]), (-1,[11]), (-1,[9, 10]), (1,[9]), (1,[3, 10]), ((-279/1000),[])]
def factor34 : Polynomial := [(-1,[7]), (1,[1, 7]), (1,[3, 6]), (-1,[1, 3]), ((-93/1000),[])]
def factor35 : Polynomial := [(1,[0, 2]), (-1,[0, 1]), ((-93/1000),[])]
def factor36 : Polynomial := [(1,[2, 11]), (-1,[1, 11]), ((-93/1000),[])]
namespace CoordinateRelation37
def rel : Relation := Relation.quad (3,8,4,5) [6] false
end CoordinateRelation37
def factor37 : Polynomial := [((551/1000),[]), (-1,[2]), (-1,[3, 4]), (-1,[11]), (1,[2, 11]), (1,[3, 10])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13, factor14, factor15, factor16, factor17, factor18, factor19, factor20, factor21, factor22, factor23, factor24, factor25, factor26, factor27, factor28, factor29, factor30, factor31, factor32, factor33, factor34, factor35, factor36, factor37]
theorem coordinateFactors_hold (p : UpperPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state69, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
  · have he := hb (⟨48, true, (323767/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,8) false hs (by decide) (by decide +kernel)
    change (((323767/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,8)) at he
    rw [← hsg] at he
    unfold factor0
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨49, true, (232301/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,9) true hs (by decide) (by decide +kernel)
    change (((232301/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,9)) at he
    rw [← hsg] at he
    unfold factor1
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨14, true, (86367/200000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,1) true hs (by decide) (by decide +kernel)
    change (((86367/200000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,1)) at he
    rw [← hsg] at he
    unfold factor2
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨248, true, (5083/15625)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,8) false hs (by decide) (by decide +kernel)
    change (((5083/15625):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,8)) at he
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
  · have he := hb (⟨349, true, (347/500)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,9) true hs (by decide) (by decide +kernel)
    change (((347/500):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,9)) at he
    rw [← hsg] at he
    unfold factor5
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨135, false, (721/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,5,1) true hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (3,5,1)) ≤ (((721/1000):ℚ):ℝ) at he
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
  · have he := hb (⟨236, true, (20167/125000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,6) true hs (by decide) (by decide +kernel)
    change (((20167/125000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,6)) at he
    rw [← hsg] at he
    unfold factor8
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨16, true, (46539/125000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,6) false hs (by decide) (by decide +kernel)
    change (((46539/125000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,6)) at he
    rw [← hsg] at he
    unfold factor9
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨17, true, (170907/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,7) false hs (by decide) (by decide +kernel)
    change (((170907/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,7)) at he
    rw [← hsg] at he
    unfold factor10
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨67, true, (54217/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,6,7) true hs (by decide) (by decide +kernel)
    change (((54217/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,6,7)) at he
    rw [← hsg] at he
    unfold factor11
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨167, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (1,6,7) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (1,6,7)) at he
    rw [← hsg] at he
    unfold factor12
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨147, true, (167951/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,7) true hs (by decide) (by decide +kernel)
    change (((167951/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,7)) at he
    rw [← hsg] at he
    unfold factor13
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨68, true, (131741/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,6,8) false hs (by decide) (by decide +kernel)
    change (((131741/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,6,8)) at he
    rw [← hsg] at he
    unfold factor14
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨78, true, (184973/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,7,8) false hs (by decide) (by decide +kernel)
    change (((184973/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,7,8)) at he
    rw [← hsg] at he
    unfold factor15
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨47, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,7)) at he
    rw [← hsg] at he
    unfold factor16
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨257, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,5,7) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,5,7)) at he
    rw [← hsg] at he
    unfold factor17
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨356, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,5,6) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,5,6)) at he
    rw [← hsg] at he
    unfold factor18
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.1
    unfold factor19
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.2.2
    unfold factor20
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.projected_budgets.2.t4
    unfold factor21
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t8
    unfold factor22
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t1
    unfold factor23
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.contact_order
    unfold factor24
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have hr := quad_cost_clause p.domain hs (2,3,8,4) [6] false (by decide +kernel)
    change Clause.Holds (areaVars W) [(CoordinateRelation25.rel.index facts true).getD []] at hr
    have hel : (CoordinateRelation25.rel.index facts true).getD [] = (CoordinateRelation25.rel.terms.index facts).getD [] := by decide +kernel
    rw [hel] at hr
    have hrel := nonneg_of_index_clause (p := CoordinateRelation25.rel.terms) hs (by decide +kernel) hr
    unfold factor25
    norm_num [CoordinateRelation25.rel,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]
  · have hr := signed_clause hs CoordinateRelation26.terms (by simpa [CoordinateRelation26.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.2.2) (by decide +kernel)
    have hrel := nonneg_of_index_clause (p := CoordinateRelation26.terms) hs (by decide +kernel) hr
    unfold factor26
    norm_num [CoordinateRelation26.terms,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]
  · have he := hb (⟨23, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,3) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,3)) at he
    rw [← hsg] at he
    unfold factor27
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨12, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,1) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,1)) at he
    rw [← hsg] at he
    unfold factor28
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨19, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,9)) at he
    rw [← hsg] at he
    unfold factor29
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨238, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,8) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,8)) at he
    rw [← hsg] at he
    unfold factor30
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨345, true, (279/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,5) true hs (by decide) (by decide +kernel)
    change (((279/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,5)) at he
    rw [← hsg] at he
    unfold factor31
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨468, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,6,8) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,6,8)) at he
    rw [← hsg] at he
    unfold factor32
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨478, true, (279/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,7,8) true hs (by decide) (by decide +kernel)
    change (((279/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,7,8)) at he
    rw [← hsg] at he
    unfold factor33
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨246, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,6) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,6)) at he
    rw [← hsg] at he
    unfold factor34
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.projected_budgets.2.t2
    unfold factor35
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t3
    unfold factor36
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have hr := quad_cost_clause p.domain hs (3,8,4,5) [6] false (by decide +kernel)
    change Clause.Holds (areaVars W) [(CoordinateRelation37.rel.index facts true).getD []] at hr
    have hel : (CoordinateRelation37.rel.index facts true).getD [] = (CoordinateRelation37.rel.terms.index facts).getD [] := by decide +kernel
    rw [hel] at hr
    have hrel := nonneg_of_index_clause (p := CoordinateRelation37.rel.terms) hs (by decide +kernel) hr
    unfold factor37
    norm_num [CoordinateRelation37.rel,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]

def terminalBox : Box := [((124291/1000000),(220303/500000)), ((125159/1000000),(218357/500000)), ((599509/1000000),(108087/125000)), ((599509/1000000),(825269/1000000)), ((599509/1000000),(825269/1000000)), ((599509/1000000),(867343/1000000)), ((335559/500000),(872461/1000000)), ((247301/1000000),(155643/250000)), ((99323/250000),(308691/500000)), ((49591/125000),(82807/125000)), ((93547/125000),1), ((124291/1000000),(404253/1000000)), ((125159/1000000),(129549/500000)), ((188577/250000),1)]

def box0 : Box := [((31/251),(22233/50000)), ((31/251),(470329/1000000)), ((267189/500000),(220/251)), ((555837/1000000),(220/251)), ((267493/500000),(220/251)), ((27767/50000),(220/251)), ((20641/50000),(220/251)), ((18321/100000),(161721/250000)), ((31/251),(629477/1000000)), ((133663/500000),(184509/250000)), ((176523/250000),1), ((31/251),(505343/1000000)), ((31/251),(13691/50000)), ((176523/250000),1)]
def cutGroup0 : List Cut := [⟨0,11,false,(69091/125000)⟩, ⟨1,0,false,(535957/1000000)⟩, ⟨2,0,false,(22233/50000)⟩, ⟨2,5,true,(27767/50000)⟩, ⟨3,11,false,(505343/1000000)⟩, ⟨4,10,true,(176523/250000)⟩, ⟨5,3,true,(555837/1000000)⟩, ⟨5,12,false,(13691/50000)⟩]
theorem cutCheck0 : refineBox coordinateFactors BoundsRmmmpm.Stage1.terminalBox cutGroup0 = some box0 := by
  decide +kernel

def box1 : Box := [((31/251),(22233/50000)), ((31/251),(470329/1000000)), ((267189/500000),(220/251)), ((555837/1000000),(220/251)), ((267493/500000),(217607/250000)), ((27767/50000),(87549/100000)), ((247553/500000),(220/251)), ((214261/1000000),(161721/250000)), ((113637/500000),(629477/1000000)), ((270751/1000000),(710109/1000000)), ((176523/250000),1), ((31/251),(505343/1000000)), ((31/251),(13691/50000)), ((725277/1000000),1)]
def cutGroup1 : List Cut := [⟨6,4,false,(217607/250000)⟩, ⟨7,5,false,(87549/100000)⟩, ⟨7,13,true,(725277/1000000)⟩, ⟨8,7,true,(214261/1000000)⟩, ⟨9,6,true,(247553/500000)⟩, ⟨10,8,true,(113637/500000)⟩, ⟨11,9,true,(270751/1000000)⟩, ⟨12,9,false,(710109/1000000)⟩]
theorem cutCheck1 : refineBox coordinateFactors box0 cutGroup1 = some box1 := by
  decide +kernel

def box2 : Box := [((31/251),(22233/50000)), ((31/251),(470329/1000000)), ((267189/500000),(220/251)), ((555837/1000000),(87549/100000)), ((267493/500000),(217607/250000)), ((555837/1000000),(87549/100000)), ((627519/1000000),(220/251)), ((232579/1000000),(161721/250000)), ((43253/125000),(629477/1000000)), ((314763/1000000),(177043/250000)), ((176523/250000),1), ((31/251),(505343/1000000)), ((31/251),(13691/50000)), ((725277/1000000),1)]
def cutGroup2 : List Cut := [⟨13,9,false,(177043/250000)⟩, ⟨14,7,true,(232579/1000000)⟩, ⟨15,9,true,(154239/500000)⟩, ⟨16,9,true,(314763/1000000)⟩, ⟨17,8,true,(43253/125000)⟩, ⟨18,6,true,(627519/1000000)⟩, ⟨19,3,false,(87549/100000)⟩, ⟨19,5,true,(555837/1000000)⟩]
theorem cutCheck2 : refineBox coordinateFactors box1 cutGroup2 = some box2 := by
  decide +kernel

def box3 : Box := [((31/251),(22233/50000)), ((15459/125000),(233307/500000)), ((555837/1000000),(109541/125000)), ((555837/1000000),(217607/250000)), ((555837/1000000),(217607/250000)), ((555837/1000000),(87549/100000)), ((627519/1000000),(220/251)), ((232579/1000000),(161721/250000)), ((43253/125000),(629477/1000000)), ((314763/1000000),(177043/250000)), ((176523/250000),1), ((31/251),(505343/1000000)), ((15459/125000),(13691/50000)), ((725277/1000000),1)]
def cutGroup3 : List Cut := [⟨20,2,true,(267493/500000)⟩, ⟨21,2,false,(109541/125000)⟩, ⟨22,12,true,(15459/125000)⟩, ⟨23,1,true,(15459/125000)⟩, ⟨24,3,false,(217607/250000)⟩, ⟨24,4,true,(555837/1000000)⟩, ⟨25,1,false,(233307/500000)⟩, ⟨26,2,true,(555837/1000000)⟩]
theorem cutCheck3 : refineBox coordinateFactors box2 cutGroup3 = some box3 := by
  decide +kernel

def box4 : Box := [((61781/500000),(88731/200000)), ((61841/500000),(233307/500000)), ((555837/1000000),(21887/25000)), ((555837/1000000),(217607/250000)), ((555837/1000000),(217607/250000)), ((555837/1000000),(87549/100000)), ((627519/1000000),(220/251)), ((232579/1000000),(161721/250000)), ((43253/125000),(629477/1000000)), ((314763/1000000),(177043/250000)), ((725733/1000000),1), ((30891/250000),(499203/1000000)), ((61841/500000),(13691/50000)), ((725277/1000000),1)]
def cutGroup4 : List Cut := [⟨27,0,true,(61781/500000)⟩, ⟨28,1,true,(61841/500000)⟩, ⟨2,0,false,(88731/200000)⟩, ⟨29,12,true,(61841/500000)⟩, ⟨30,11,true,(30891/250000)⟩, ⟨3,11,false,(499203/1000000)⟩, ⟨4,2,false,(21887/25000)⟩, ⟨4,10,true,(725733/1000000)⟩]
theorem cutCheck4 : refineBox coordinateFactors box3 cutGroup4 = some box4 := by
  decide +kernel

def box5 : Box := [((61781/500000),(88731/200000)), ((61841/500000),(233307/500000)), ((555837/1000000),(21887/25000)), ((289059/500000),(217607/250000)), ((555837/1000000),(42649/50000)), ((555837/1000000),(872481/1000000)), ((627519/1000000),(21887/25000)), ((232579/1000000),(161721/250000)), ((43253/125000),(626439/1000000)), ((314763/1000000),(177043/250000)), ((725733/1000000),1), ((30891/250000),(443807/1000000)), ((61841/500000),(26881/100000)), ((72927/100000),1)]
def cutGroup5 : List Cut := [⟨31,4,false,(42649/50000)⟩, ⟨5,3,true,(289059/500000)⟩, ⟨5,12,false,(26881/100000)⟩, ⟨7,5,false,(872481/1000000)⟩, ⟨7,13,true,(72927/100000)⟩, ⟨32,6,false,(21887/25000)⟩, ⟨33,8,false,(626439/1000000)⟩, ⟨33,11,false,(443807/1000000)⟩]
theorem cutCheck5 : refineBox coordinateFactors box4 cutGroup5 = some box5 := by
  decide +kernel

def box6 : Box := [((123703/1000000),(88731/200000)), ((61841/500000),(233307/500000)), ((555837/1000000),(21887/25000)), ((289059/500000),(217607/250000)), ((555837/1000000),(42649/50000)), ((289059/500000),(872481/1000000)), ((648837/1000000),(21887/25000)), ((59761/250000),(32031/50000)), ((189121/500000),(626439/1000000)), ((373849/1000000),(677089/1000000)), ((725733/1000000),1), ((30891/250000),(443807/1000000)), ((61841/500000),(26881/100000)), ((72927/100000),1)]
def cutGroup6 : List Cut := [⟨12,9,false,(677089/1000000)⟩, ⟨14,7,true,(59761/250000)⟩, ⟨16,9,true,(373849/1000000)⟩, ⟨34,7,false,(32031/50000)⟩, ⟨17,8,true,(189121/500000)⟩, ⟨18,6,true,(648837/1000000)⟩, ⟨19,5,true,(289059/500000)⟩, ⟨35,0,true,(123703/1000000)⟩]
theorem cutCheck6 : refineBox coordinateFactors box5 cutGroup6 = some box6 := by
  decide +kernel

def box7 : Box := [((123703/1000000),(88731/200000)), ((62101/500000),(455549/1000000)), ((289059/500000),(875457/1000000)), ((289059/500000),(42649/50000)), ((289059/500000),(42649/50000)), ((289059/500000),(872481/1000000)), ((648837/1000000),(21887/25000)), ((59761/250000),(32031/50000)), ((189121/500000),(626439/1000000)), ((373849/1000000),(677089/1000000)), ((725733/1000000),1), ((123703/1000000),(443807/1000000)), ((62101/500000),(26881/100000)), ((72927/100000),1)]
def cutGroup7 : List Cut := [⟨36,11,true,(123703/1000000)⟩, ⟨21,2,false,(875457/1000000)⟩, ⟨22,12,true,(62101/500000)⟩, ⟨23,1,true,(62101/500000)⟩, ⟨24,3,false,(42649/50000)⟩, ⟨24,4,true,(289059/500000)⟩, ⟨25,1,false,(455549/1000000)⟩, ⟨26,2,true,(289059/500000)⟩]
theorem cutCheck7 : refineBox coordinateFactors box6 cutGroup7 = some box7 := by
  decide +kernel

def box8 : Box := [((7737/62500),(220323/500000)), ((124217/1000000),(455549/1000000)), ((289059/500000),(872461/1000000)), ((289059/500000),(42649/50000)), ((289059/500000),(825269/1000000)), ((289059/500000),(872481/1000000)), ((648837/1000000),(21887/25000)), ((59761/250000),(32031/50000)), ((189121/500000),(626439/1000000)), ((373849/1000000),(677089/1000000)), ((93547/125000),1), ((24759/200000),(443807/1000000)), ((124217/1000000),(26881/100000)), ((72927/100000),1)]
def cutGroup8 : List Cut := [⟨27,0,true,(7737/62500)⟩, ⟨28,1,true,(124217/1000000)⟩, ⟨2,0,false,(220323/500000)⟩, ⟨29,12,true,(124217/1000000)⟩, ⟨30,11,true,(24759/200000)⟩, ⟨4,2,false,(872461/1000000)⟩, ⟨4,10,true,(93547/125000)⟩, ⟨31,4,false,(825269/1000000)⟩]
theorem cutCheck8 : refineBox coordinateFactors box7 cutGroup8 = some box8 := by
  decide +kernel

def box9 : Box := [((7737/62500),(220303/500000)), ((124217/1000000),(455549/1000000)), ((289059/500000),(872461/1000000)), ((599509/1000000),(42649/50000)), ((289059/500000),(825269/1000000)), ((289059/500000),(867343/1000000)), ((648837/1000000),(872461/1000000)), ((59761/250000),(32031/50000)), ((189121/500000),(308691/500000)), ((373849/1000000),(677089/1000000)), ((93547/125000),1), ((24759/200000),(404253/1000000)), ((124217/1000000),(129549/500000)), ((188577/250000),1)]
def cutGroup9 : List Cut := [⟨5,3,true,(599509/1000000)⟩, ⟨5,12,false,(129549/500000)⟩, ⟨7,5,false,(867343/1000000)⟩, ⟨7,13,true,(188577/250000)⟩, ⟨32,6,false,(872461/1000000)⟩, ⟨9,0,false,(220303/500000)⟩, ⟨33,8,false,(308691/500000)⟩, ⟨33,11,false,(404253/1000000)⟩]
theorem cutCheck9 : refineBox coordinateFactors box8 cutGroup9 = some box9 := by
  decide +kernel

def box10 : Box := [((124291/1000000),(220303/500000)), ((124217/1000000),(455549/1000000)), ((289059/500000),(872461/1000000)), ((599509/1000000),(42649/50000)), ((289059/500000),(825269/1000000)), ((599509/1000000),(867343/1000000)), ((335559/500000),(872461/1000000)), ((247301/1000000),(155643/250000)), ((99323/250000),(308691/500000)), ((49591/125000),(82807/125000)), ((93547/125000),1), ((24759/200000),(404253/1000000)), ((124217/1000000),(129549/500000)), ((188577/250000),1)]
def cutGroup10 : List Cut := [⟨12,9,false,(82807/125000)⟩, ⟨14,7,true,(247301/1000000)⟩, ⟨16,9,true,(49591/125000)⟩, ⟨34,7,false,(155643/250000)⟩, ⟨17,8,true,(99323/250000)⟩, ⟨18,6,true,(335559/500000)⟩, ⟨19,5,true,(599509/1000000)⟩, ⟨35,0,true,(124291/1000000)⟩]
theorem cutCheck10 : refineBox coordinateFactors box9 cutGroup10 = some box10 := by
  decide +kernel

def box11 : Box := [((124291/1000000),(220303/500000)), ((125159/1000000),(218357/500000)), ((289059/500000),(108087/125000)), ((599509/1000000),(825269/1000000)), ((599509/1000000),(825269/1000000)), ((599509/1000000),(867343/1000000)), ((335559/500000),(872461/1000000)), ((247301/1000000),(155643/250000)), ((99323/250000),(308691/500000)), ((49591/125000),(82807/125000)), ((93547/125000),1), ((124291/1000000),(404253/1000000)), ((125159/1000000),(129549/500000)), ((188577/250000),1)]
def cutGroup11 : List Cut := [⟨36,11,true,(124291/1000000)⟩, ⟨21,2,false,(436187/500000)⟩, ⟨22,12,true,(125159/1000000)⟩, ⟨23,1,true,(125159/1000000)⟩, ⟨24,3,false,(825269/1000000)⟩, ⟨24,4,true,(599509/1000000)⟩, ⟨25,1,false,(218357/500000)⟩, ⟨37,2,false,(108087/125000)⟩]
theorem cutCheck11 : refineBox coordinateFactors box10 cutGroup11 = some box11 := by
  decide +kernel

def cutGroup12 : List Cut := [⟨26,2,true,(599509/1000000)⟩]
theorem cutCheck12 : refineBox coordinateFactors box11 cutGroup12 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : UpperPlacement a h b c e f X) (hbox : BoundsRmmmpm.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state69, e.Holds (areaVars W)) :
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
  exact hbox

theorem phaseOne_box (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 3 7)
    (hbox : BoundsRmmmpm.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds false (Bracket.eval W (0,5,7)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAEQ : OrientHolds true (Bracket.eval W (0,4,7)))
    (hBEP : OrientHolds false (Bracket.eval W (2,4,6)))
    (hBFQ : OrientHolds false (Bracket.eval W (2,5,7)))
    (hCFP : OrientHolds false (Bracket.eval W (3,5,6)))
    (hCQS : OrientHolds true (Bracket.eval W (3,7,9))) : terminalBox.Holds (coords a h b c e f X) := by
  have hs := signs_hold p hc hbox hAFP hAFQ hAEP hAEQ hBEP hBFQ hCFP hCQS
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
  have hstate46 := replayWithCorners_sound hs hx hr hstate45 checked46
  have hkept47 := retain_endpoints hstate46 retainChecked47
  have hstate47 := replayWithCorners_sound hs hx hr hkept47 checked47
  have hstate48 := replayWithCorners_sound hs hx hr hstate47 checked48
  have hstate49 := replayWithCorners_sound hs hx hr hstate48 checked49
  have hstate50 := replayWithCorners_sound hs hx hr hstate49 checked50
  have hstate51 := replayWithCorners_sound hs hx hr hstate50 checked51
  have hkept52 := retain_endpoints hstate51 retainChecked52
  have hstate52 := replayWithCorners_sound hs hx hr hkept52 checked52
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
  have hkept63 := retain_endpoints hstate62 retainChecked63
  have hstate63 := replayWithCorners_sound hs hx hr hkept63 checked63
  have hstate64 := replayWithCorners_sound hs hx hr hstate63 checked64
  have hstate65 := replayWithCorners_sound hs hx hr hstate64 checked65
  have hkept66 := retain_endpoints hstate65 retainChecked66
  have hstate66 := replayWithCorners_sound hs hx hr hkept66 checked66
  have hstate67 := replayWithCorners_sound hs hx hr hstate66 checked67
  have hstate68 := replayWithCorners_sound hs hx hr hstate67 checked68
  have hkept69 := retain_endpoints hstate68 retainChecked69
  have hstate69 := replayWithCorners_sound hs hx hr hkept69 checked69
  exact coordinate_bounds p hbox hs hstate69


end Stage0

namespace Stage1

def facts : List SFact := [Bracket.fact (6,1,8) true, Bracket.fact (8,9,6) false, Bracket.fact (8,9,7) true, Bracket.fact (2,6,8) false, Bracket.fact (5,7,8) true, Bracket.fact (4,7,9) false, Bracket.fact (4,6,9) false, Bracket.fact (3,6,9) true, Bracket.fact (3,5,7) true, Bracket.fact (2,7,9) true, Bracket.fact (2,7,8) false, Bracket.fact (2,6,9) true, Bracket.fact (2,1,7) false, Bracket.fact (2,1,6) false, Bracket.fact (2,5,6) false, Bracket.fact (2,4,7) true, Bracket.fact (0,7,9) true, Bracket.fact (0,6,9) true, Bracket.fact (0,3,7) true, Bracket.fact (0,3,6) true, Bracket.fact (0,5,6) false, Bracket.fact (0,5,7) false, Bracket.fact (0,4,6) false, Bracket.fact (0,4,7) true, Bracket.fact (2,4,6) false, Bracket.fact (2,5,7) false, Bracket.fact (3,5,6) false, Bracket.fact (3,7,9) true] ++ base

theorem signs_hold (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 3 7)
    (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds false (Bracket.eval W (0,5,7)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAEQ : OrientHolds true (Bracket.eval W (0,4,7)))
    (hBEP : OrientHolds false (Bracket.eval W (2,4,6)))
    (hBFQ : OrientHolds false (Bracket.eval W (2,5,7)))
    (hCFP : OrientHolds false (Bracket.eval W (3,5,6)))
    (hCQS : OrientHolds true (Bracket.eval W (3,7,9))) : AllHold (SFact.Holds W) facts := by
  have hP := p.upper_in_radial_octagon 0 p.upperP
  have hQ := p.upper_in_radial_octagon 1 p.upperQ
  let tb0 := Bracket.fact (0,5,6) false :: Bracket.fact (0,5,7) false :: Bracket.fact (0,4,6) false :: Bracket.fact (0,4,7) true :: Bracket.fact (2,4,6) false :: Bracket.fact (2,5,7) false :: Bracket.fact (3,5,6) false :: Bracket.fact (3,7,9) true :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) false hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,7) false hAFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,6) false hAEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,7) true hAEQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,4,6) false hBEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,5,7) false hBFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,5,6) false hCFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,7,9) true hCQS, base_holds p hc⟩⟩⟩⟩⟩⟩⟩⟩
  have hf0 : SFact.Holds W (Bracket.fact (0,3,6) true) := by
    apply Bracket.fact_intro (0,3,6) true
    have hl := p.domain.abs_clearance (a := 0) (b := 3) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 6 false
            [(-1,[2, 7]), (1,[0, 2]), (-1,[0, 6])] ((-32137139307/250000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb1 := (Bracket.fact (0,3,6) true) :: tb0
  have ht1 : AllHold (SFact.Holds W) tb1 :=
    List.forall_mem_cons.mpr ⟨hf0,ht0⟩
  have hf1 : SFact.Holds W (Bracket.fact (0,3,7) true) := by
    apply Bracket.fact_intro (0,3,7) true
    have hl := p.domain.abs_clearance (a := 0) (b := 3) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 7 false
            [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((-17138513483/125000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb2 := (Bracket.fact (0,3,7) true) :: tb1
  have ht2 : AllHold (SFact.Holds W) tb2 :=
    List.forall_mem_cons.mpr ⟨hf1,ht1⟩
  have hf2 : SFact.Holds W (Bracket.fact (0,6,9) true) := by
    apply Bracket.fact_intro (0,6,9) true
    have hl := p.domain.abs_clearance (a := 0) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 6 9 false
            [(-1,[6, 13]), (1,[0, 6]), (1,[7, 12]), (-1,[0, 12])] ((-20423004021/125000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb3 := (Bracket.fact (0,6,9) true) :: tb2
  have ht3 : AllHold (SFact.Holds W) tb3 :=
    List.forall_mem_cons.mpr ⟨hf2,ht2⟩
  have hf3 : SFact.Holds W (Bracket.fact (0,7,9) true) := by
    apply Bracket.fact_intro (0,7,9) true
    have hl := p.domain.abs_clearance (a := 0) (b := 7) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 7 9 false
            [(-1,[8, 13]), (1,[0, 8]), (1,[9, 12]), (-1,[0, 12])] ((-16787600921/250000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb4 := (Bracket.fact (0,7,9) true) :: tb3
  have ht4 : AllHold (SFact.Holds W) tb4 :=
    List.forall_mem_cons.mpr ⟨hf3,ht3⟩
  have hf4 : SFact.Holds W (Bracket.fact (2,4,7) true) := by
    apply Bracket.fact_intro (2,4,7) true
    have hl := p.domain.abs_clearance (a := 2) (b := 4) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 7 false
            [(-1,[9]), (1,[1, 9]), (1,[3, 8]), (-1,[1, 3])] ((59142462739/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb5 := (Bracket.fact (2,4,7) true) :: tb4
  have ht5 : AllHold (SFact.Holds W) tb5 :=
    List.forall_mem_cons.mpr ⟨hf4,ht4⟩
  have hf5 : SFact.Holds W (Bracket.fact (2,5,6) false) := by
    apply Bracket.fact_intro (2,5,6) false
    have hl := p.domain.abs_clearance (a := 2) (b := 5) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 5 6 true
            [(1,[4, 7]), (-1,[1, 7]), (-1,[6]), (1,[1])] ((374973173/50000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb6 := (Bracket.fact (2,5,6) false) :: tb5
  have ht6 : AllHold (SFact.Holds W) tb6 :=
    List.forall_mem_cons.mpr ⟨hf5,ht5⟩
  have hf6 : SFact.Holds W (Bracket.fact (2,1,6) false) := by
    apply Bracket.fact_intro (2,1,6) false
    have hl := p.domain.abs_clearance (a := 2) (b := 1) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 1 6 true
            [(-1,[1, 7]), (-1,[5, 6]), (1,[1, 5])] ((-4970542331/20000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb7 := (Bracket.fact (2,1,6) false) :: tb6
  have ht7 : AllHold (SFact.Holds W) tb7 :=
    List.forall_mem_cons.mpr ⟨hf6,ht6⟩
  have hf7 : SFact.Holds W (Bracket.fact (2,1,7) false) := by
    apply Bracket.fact_intro (2,1,7) false
    have hl := p.domain.abs_clearance (a := 2) (b := 1) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 1 7 true
            [(-1,[1, 9]), (-1,[5, 8]), (1,[1, 5])] ((-69532138023/500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb8 := (Bracket.fact (2,1,7) false) :: tb7
  have ht8 : AllHold (SFact.Holds W) tb8 :=
    List.forall_mem_cons.mpr ⟨hf7,ht7⟩
  have hf8 : SFact.Holds W (Bracket.fact (2,6,9) true) := by
    apply Bracket.fact_intro (2,6,9) true
    have hl := p.domain.abs_clearance (a := 2) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 6 9 false
            [(-1,[6, 13]), (1,[1, 13]), (1,[7, 12]), (-1,[1, 7])] ((-6898044589/31250000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb9 := (Bracket.fact (2,6,9) true) :: tb8
  have ht9 : AllHold (SFact.Holds W) tb9 :=
    List.forall_mem_cons.mpr ⟨hf8,ht8⟩
  have hf9 : SFact.Holds W (Bracket.fact (2,7,8) false) := by
    apply Bracket.fact_intro (2,7,8) false
    have hl := p.domain.abs_clearance (a := 2) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 7 8 true
            [(1,[8, 11]), (-1,[1, 11]), (-1,[9, 10]), (1,[1, 9])] ((-48265009557/1000000000000))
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
            [(-1,[8, 13]), (1,[1, 13]), (1,[9, 12]), (-1,[1, 9])] ((-60631329/1953125000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb11 := (Bracket.fact (2,7,9) true) :: tb10
  have ht11 : AllHold (SFact.Holds W) tb11 :=
    List.forall_mem_cons.mpr ⟨hf10,ht10⟩
  have hf11 : SFact.Holds W (Bracket.fact (3,5,7) true) := by
    apply Bracket.fact_intro (3,5,7) true
    have hl := p.domain.abs_clearance (a := 3) (b := 5) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 7 false
            [(-1,[4, 9]), (1,[2, 9]), (1,[8]), (-1,[2])] ((17873/1000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb12 := (Bracket.fact (3,5,7) true) :: tb11
  have ht12 : AllHold (SFact.Holds W) tb12 :=
    List.forall_mem_cons.mpr ⟨hf11,ht11⟩
  have hf12 : SFact.Holds W (Bracket.fact (3,6,9) true) := by
    apply Bracket.fact_intro (3,6,9) true
    have hl := p.domain.abs_clearance (a := 3) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 6 9 false
            [(-1,[6, 13]), (1,[2, 13]), (1,[7, 12]), (-1,[2, 7])] ((21906504501/500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb13 := (Bracket.fact (3,6,9) true) :: tb12
  have ht13 : AllHold (SFact.Holds W) tb13 :=
    List.forall_mem_cons.mpr ⟨hf12,ht12⟩
  have hf13 : SFact.Holds W (Bracket.fact (4,6,9) false) := by
    apply Bracket.fact_intro (4,6,9) false
    have hl := p.domain.abs_clearance (a := 4) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 6 9 true
            [(1,[6, 13]), (-1,[3, 6]), (-1,[13]), (-1,[7, 12]), (1,[7]), (1,[3, 12])] ((216774161/500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb14 := (Bracket.fact (4,6,9) false) :: tb13
  have ht14 : AllHold (SFact.Holds W) tb14 :=
    List.forall_mem_cons.mpr ⟨hf13,ht13⟩
  have hf14 : SFact.Holds W (Bracket.fact (4,7,9) false) := by
    apply Bracket.fact_intro (4,7,9) false
    have hl := p.domain.abs_clearance (a := 4) (b := 7) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 7 9 true
            [(1,[8, 13]), (-1,[3, 8]), (-1,[13]), (-1,[9, 12]), (1,[9]), (1,[3, 12])] ((-832053471/200000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb15 := (Bracket.fact (4,7,9) false) :: tb14
  have ht15 : AllHold (SFact.Holds W) tb15 :=
    List.forall_mem_cons.mpr ⟨hf14,ht14⟩
  have hf15 : SFact.Holds W (Bracket.fact (5,7,8) true) := by
    apply Bracket.fact_intro (5,7,8) true
    have hl := p.domain.abs_clearance (a := 5) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 7 8 false
            [(-1,[8, 11]), (1,[8]), (1,[4, 11]), (1,[9, 10]), (-1,[4, 9]), (-1,[10])] ((-34597615691/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb16 := (Bracket.fact (5,7,8) true) :: tb15
  have ht16 : AllHold (SFact.Holds W) tb16 :=
    List.forall_mem_cons.mpr ⟨hf15,ht15⟩
  let tb17 := (Bracket.fact (2,6,8) false) :: tb16
  have ht17 : AllHold (SFact.Holds W) tb17 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨3, .hull 6, .central false, .hull 5, false, false⟩]) ht16 (by rfl)
  have hf17 : SFact.Holds W (Bracket.fact (8,9,7) true) := by
    apply Bracket.fact_intro (8,9,7) true
    exact p.entry_cap_outside (k := 3) hc hP hQ
      (p.interior 2).2.1 (p.interior 3).2.2.2 (by decide) (by decide)
  let tb18 := (Bracket.fact (8,9,7) true) :: tb17
  have ht18 : AllHold (SFact.Holds W) tb18 :=
    List.forall_mem_cons.mpr ⟨hf17,ht17⟩
  have hf18 : SFact.Holds W (Bracket.fact (8,9,6) false) := by
    apply Bracket.fact_intro (8,9,6) false
    change sarea (W 8) (W 9) (W 6) < 0
    by_contra! hn
    have hne := p.actual_noncollinear 8 9 6 (by decide) (by decide) (by decide)
    have hp : OrientHolds true (Bracket.eval W (8,9,6)) :=
      lt_of_le_of_ne hn hne.symm
    let ts := (Bracket.fact (8,9,6) true) :: tb18
    have hts : AllHold (SFact.Holds W) ts :=
      List.forall_mem_cons.mpr ⟨Bracket.fact_intro (8,9,6) true hp,ht18⟩
    have hl := p.domain.triangle_checked (t := (3,8,9)) (sg := true) (ps := [7, 6]) hts (by decide +kernel)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 8 9 true
          [(1,[10, 13]), (-1,[2, 13]), (-1,[11, 12]), (1,[2, 11])] ((11844968211/20000000000))
          (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
          (by decide +kernel) (by decide +kernel) hbox
    norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,sgArea,quadArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hl hu
    nlinarith only [hl,hu]
  let tb19 := (Bracket.fact (8,9,6) false) :: tb18
  have ht19 : AllHold (SFact.Holds W) tb19 :=
    List.forall_mem_cons.mpr ⟨hf18,ht18⟩
  have hf19 : SFact.Holds W (Bracket.fact (6,1,8) true) :=
    Plucker.infer_sound (p := ⟨6,0,1,8,9⟩) ht19
      (by decide : Plucker.infer ⟨6,0,1,8,9⟩ tb19 = some (Bracket.fact (6,1,8) true))
  let tb20 := (Bracket.fact (6,1,8) true) :: tb19
  have ht20 : AllHold (SFact.Holds W) tb20 :=
    List.forall_mem_cons.mpr ⟨hf19,ht19⟩
  exact ht20

def seeds : List Endpoint := [⟨478, false, (52810631053/125000000000)⟩, ⟨458, false, (162350946671/500000000000)⟩, ⟨389, false, (11844968211/20000000000)⟩, ⟨369, false, (2841345141/5000000000)⟩, ⟨139, false, (250817274309/500000000000)⟩, ⟨136, false, (152495130921/250000000000)⟩, ⟨359, false, (177449224621/250000000000)⟩, ⟨349, false, (15839147003/20000000000)⟩, ⟨347, false, (4753669783/10000000000)⟩, ⟨134, false, (421059629167/500000000000)⟩, ⟨345, false, (400491/1000000)⟩, ⟨258, false, (16317671283/20000000000)⟩, ⟨249, false, (874841/1000000)⟩, ⟨124, false, (431038530117/500000000000)⟩, ⟨245, false, (11809278117/20000000000)⟩, ⟨239, false, (739537/1000000)⟩, ⟨123, false, (641432240191/1000000000000)⟩, ⟨235, false, (739537/1000000)⟩, ⟨234, false, (610316960453/1000000000000)⟩, ⟨16, false, (162070972743/250000000000)⟩, ⟨15, false, (153304445247/250000000000)⟩, ⟨14, false, (185763/250000)⟩, ⟨45, false, (295405766019/500000000000)⟩, ⟨13, false, (20078565381/31250000000)⟩, ⟨35, false, (859795578743/1000000000000)⟩, ⟨34, false, (96652819681/125000000000)⟩, ⟨24, false, (304296858691/500000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨689, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (188451968921/500000000000)⟩, ⟨156, true, (47154183593/200000000000)⟩, ⟨489, true, (279/1000)⟩, ⟨478, true, (279/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨457, true, (95303704061/1000000000000)⟩, ⟨456, true, (93/1000)⟩, ⟨145, true, (78940370833/500000000000)⟩, ⟨379, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨139, true, (93/1000)⟩, ⟨359, true, (340411/1000000)⟩, ⟨357, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (599509/1000000)⟩, ⟨349, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (279/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (279/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨259, true, (1119334999/5000000000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (279/1000)⟩, ⟨125, true, (8190721883/20000000000)⟩, ⟨249, true, (66421690829/125000000000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (599509/1000000)⟩, ⟨238, true, (93/1000)⟩, ⟨235, true, (279/1000)⟩, ⟨234, true, (279/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨49, true, (279/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨14, true, (279/1000)⟩, ⟨39, true, (15200811167/62500000000)⟩, ⟨35, true, (599509/1000000)⟩, ⟨34, true, (204594233981/500000000000)⟩, ⟨29, true, (23602108743/250000000000)⟩, ⟨28, true, (11627050177/125000000000)⟩, ⟨27, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (3682328717/20000000000)⟩, ⟨24, true, (91884404831/500000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : UpperPlacement a h b c e f X) (hbox : Stage0.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (4,7,8) true (52810631053/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 7 8 true
              [(1,[8, 11]), (-1,[3, 8]), (-1,[11]), (-1,[9, 10]), (1,[9]), (1,[3, 10])] ((52810631053/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,5,8) true (162350946671/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 5 8 true
              [(1,[4, 11]), (-1,[3, 4]), (-1,[11]), (-1,[10]), (1,[]), (1,[3, 10])] ((162350946671/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,8,9) true (11844968211/20000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 8 9 true
              [(1,[10, 13]), (-1,[2, 13]), (-1,[11, 12]), (1,[2, 11])] ((11844968211/20000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,6,9) true (2841345141/5000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 6 9 true
              [(1,[6, 13]), (-1,[2, 13]), (-1,[7, 12]), (1,[2, 7])] ((2841345141/5000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,1,9) false (250817274309/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 1 9 false
              [(1,[2, 13]), (1,[5, 12]), (-1,[2, 5])] ((250817274309/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,1,6) false (152495130921/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 1 6 false
              [(1,[2, 7]), (1,[5, 6]), (-1,[2, 5])] ((152495130921/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,9) true (177449224621/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 9 true
              [(1,[4, 13]), (-1,[2, 13]), (-1,[12]), (1,[2])] ((177449224621/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,9) true (15839147003/20000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 9 true
              [(1,[13]), (-1,[2, 13]), (-1,[3, 12]), (1,[2, 3])] ((15839147003/20000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,7) true (4753669783/10000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 7 true
              [(1,[9]), (-1,[2, 9]), (-1,[3, 8]), (1,[2, 3])] ((4753669783/10000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,1) true (421059629167/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 1 true
              [(1,[5]), (-1,[2, 5]), (1,[2, 3])] ((421059629167/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,5) true (400491/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 5 true
              [(1,[]), (-1,[2]), (-1,[3, 4]), (1,[2, 3])] ((400491/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,8) false (16317671283/20000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 5 8 false
              [(-1,[4, 11]), (1,[1, 11]), (1,[10]), (-1,[1])] ((16317671283/20000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,9) true (874841/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 9 true
              [(1,[13]), (-1,[1, 13]), (-1,[3, 12]), (1,[1, 3])] ((874841/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,1) true (431038530117/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 1 true
              [(1,[5]), (-1,[1, 5]), (1,[1, 3])] ((431038530117/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,5) true (11809278117/20000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 5 true
              [(1,[]), (-1,[1]), (-1,[3, 4]), (1,[1, 3])] ((11809278117/20000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,9) true (739537/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 3 9 true
              [(1,[2, 13]), (-1,[1, 13])] ((739537/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,1) true (641432240191/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 3 1 true
              [(1,[2, 5]), (-1,[1, 5])] ((641432240191/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,5) true (739537/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 3 5 true
              [(1,[2]), (-1,[1])] ((739537/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,4) true (610316960453/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 3 4 true
              [(1,[2, 3]), (-1,[1, 3])] ((610316960453/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,1,6) false (162070972743/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 1 6 false
              [(1,[5, 6]), (-1,[0, 6])] ((162070972743/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,1) true (153304445247/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 5 1 true
              [(1,[4, 5]), (-1,[0, 4])] ((153304445247/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,1) true (185763/250000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 4 1 true
              [(1,[5]), (-1,[0])] ((185763/250000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,5) true (295405766019/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 4 5 true
              [(1,[]), (-1,[0]), (-1,[3, 4]), (1,[0, 4])] ((295405766019/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,1) true (20078565381/31250000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 1 true
              [(1,[2, 5]), (-1,[0, 2])] ((20078565381/31250000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,5) true (859795578743/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 5 true
              [(1,[2]), (-1,[0, 2]), (1,[0, 4])] ((859795578743/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,4) true (96652819681/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 4 true
              [(1,[2, 3]), (-1,[0, 2]), (1,[0])] ((96652819681/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,4) true (304296858691/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 4 true
              [(1,[1, 3]), (-1,[0, 1]), (1,[0])] ((304296858691/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cost_seed p.domain hs (7,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (6,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (6,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (5,1,8) true (188451968921/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 1 8 false
              [(1,[4, 11]), (1,[5, 10]), (-1,[4, 5]), (-1,[10])] ((-188451968921/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (5,1,6) true (47154183593/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 1 6 false
              [(1,[4, 7]), (1,[5, 6]), (-1,[4, 5]), (-1,[6])] ((-47154183593/200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (4,8,9) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,7,8) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (4,5,7) true (95303704061/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 5 7 false
              [(-1,[4, 9]), (1,[3, 4]), (1,[9]), (1,[8]), (-1,[]), (-1,[3, 8])] ((-95303704061/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (4,5,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (4,5,1) true (78940370833/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 5 1 false
              [(-1,[4, 5]), (1,[3, 4]), (1,[5]), (-1,[])] ((-78940370833/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,5,9) true (340411/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 9 false
              [(-1,[4, 13]), (1,[2, 13]), (1,[12]), (-1,[2])] ((-340411/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,5,1) true (599509/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 1 false
              [(-1,[4, 5]), (1,[2, 5]), (-1,[2])] ((-599509/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,4,9) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,1) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,5) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,5,9) true (1119334999/5000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 5 9 false
              [(-1,[4, 13]), (1,[1, 13]), (1,[12]), (-1,[1])] ((-1119334999/5000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,6) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,5,1) true (8190721883/20000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 5 1 false
              [(-1,[4, 5]), (1,[1, 5]), (-1,[1])] ((-8190721883/20000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (2,4,9) true (66421690829/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 9 false
              [(-1,[13]), (1,[1, 13]), (1,[3, 12]), (-1,[1, 3])] ((-66421690829/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,4,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,4,1) true (599509/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 1 false
              [(-1,[5]), (1,[1, 5]), (-1,[1, 3])] ((-599509/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,4) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,3,9) true (15200811167/62500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 9 false
              [(-1,[2, 13]), (1,[0, 2]), (-1,[0, 12])] ((-15200811167/62500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,3,5) true (599509/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 5 false
              [(-1,[2]), (1,[0, 2]), (-1,[0, 4])] ((-599509/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,3,4) true (204594233981/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 4 false
              [(-1,[2, 3]), (1,[0, 2]), (-1,[0])] ((-204594233981/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,2,9) true (23602108743/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 9 false
              [(-1,[1, 13]), (1,[0, 1]), (-1,[0, 12])] ((-23602108743/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,2,8) true (11627050177/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 8 false
              [(-1,[1, 11]), (1,[0, 1]), (-1,[0, 10])] ((-11627050177/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,2,5) true (3682328717/20000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 5 false
              [(-1,[1]), (1,[0, 1]), (-1,[0, 4])] ((-3682328717/20000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,2,4) true (91884404831/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 4 false
              [(-1,[1, 3]), (1,[0, 1]), (-1,[0])] ((-91884404831/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def rel : Relation := Relation.fan (0,4,5) 7
def clause : Clause := [[(1,[45]), (-1,[47]), (-1,[457]), (-1,[57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C0

namespace C1
def rel : Relation := Relation.fan (2,3,4) 6
def clause : Clause := [[(1,[234]), (-1,[236]), (-1,[346]), (-1,[246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.fan (3,4,5) 6
def clause : Clause := [[(1,[345]), (-1,[346]), (-1,[456]), (-1,[356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.fan (3,4,9) 7
def clause : Clause := [[(1,[349]), (-1,[347]), (-1,[479]), (-1,[379])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨2,0,3,4,1⟩
def clause : Clause := [[(-1,[23, 124]), (1,[24, 123]), (-1,[12, 234])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨3,0,2,4,9⟩
def clause : Clause := [[(-1,[23, 349]), (1,[34, 239]), (-1,[39, 234])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨3,0,4,5,6⟩
def clause : Clause := [[(-1,[34, 356]), (-1,[35, 346]), (1,[36, 345])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨3,4,5,1,6⟩
def clause : Clause := [[(1,[345, 136]), (-1,[134, 356]), (-1,[346, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨3,4,1,7,9⟩
def clause : Clause := [[(-1,[134, 379]), (-1,[347, 139]), (1,[349, 137])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨4,2,3,1,6⟩
def clause : Clause := [[(1,[234, 146]), (-1,[124, 346]), (-1,[246, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨4,2,3,6,9⟩
def clause : Clause := [[(1,[234, 469]), (-1,[246, 349]), (-1,[249, 346])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.plucker ⟨5,0,2,3,7⟩
def clause : Clause := [[(-1,[25, 357]), (-1,[35, 257]), (1,[57, 235])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.plucker ⟨1,0,2,3,4⟩
def clause : Clause := [[(-1,[12, 134]), (1,[13, 124]), (-1,[14, 123])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.plucker ⟨1,0,3,5,9⟩
def clause : Clause := [[(-1,[13, 159]), (1,[15, 139]), (-1,[19, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.plucker ⟨1,3,4,6,7⟩
def clause : Clause := [[(-1,[134, 167]), (1,[136, 147]), (-1,[137, 146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.plucker ⟨6,2,3,4,5⟩
def clause : Clause := [[(1,[236, 456]), (-1,[246, 356]), (-1,[256, 346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.plucker ⟨7,3,4,8,9⟩
def clause : Clause := [[(-1,[347, 789]), (1,[378, 479]), (-1,[379, 478])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.plucker ⟨9,0,3,5,1⟩
def clause : Clause := [[(-1,[39, 159]), (1,[59, 139]), (-1,[19, 359])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.plucker ⟨9,3,4,5,1⟩
def clause : Clause := [[(-1,[349, 159]), (1,[359, 149]), (-1,[139, 459])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.plucker ⟨9,3,4,7,8⟩
def clause : Clause := [[(-1,[349, 789]), (-1,[379, 489]), (1,[389, 479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.six 0 2 3 4 5 6
def clause : Clause := [[(1,[345, 26]), (-1,[456, 23]), (-1,[356, 24]), (-1,[346, 25])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.six 0 4 3 1 6 7
def clause : Clause := [[(-1,[136, 47]), (-1,[167, 34]), (1,[367, 14]), (-1,[137, 46])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.six 2 5 0 3 4 7
def clause : Clause := [[(-1,[34, 257]), (-1,[347, 25]), (-1,[47, 235]), (1,[37, 245])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.six 2 5 0 4 1 7
def clause : Clause := [[(-1,[14, 257]), (-1,[147, 25]), (1,[17, 245]), (-1,[47, 125])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.six 2 5 0 4 7 9
def clause : Clause := [[(-1,[47, 259]), (-1,[479, 25]), (1,[79, 245]), (-1,[49, 257])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.six 3 9 4 1 6 7
def clause : Clause := [[(-1,[146, 379]), (-1,[167, 349]), (-1,[467, 139]), (1,[147, 369])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.six 4 6 0 2 3 5
def clause : Clause := [[(-1,[23, 456]), (1,[235, 46]), (-1,[35, 246]), (-1,[25, 346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.six 1 6 0 4 5 7
def clause : Clause := [[(-1,[45, 167]), (1,[457, 16]), (-1,[57, 146]), (-1,[47, 156])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.six 1 6 3 4 7 9
def clause : Clause := [[(-1,[347, 169]), (1,[479, 136]), (-1,[379, 146]), (-1,[349, 167])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.six 6 7 3 4 5 1
def clause : Clause := [[(-1,[345, 167]), (-1,[145, 367]), (-1,[135, 467]), (1,[134, 567])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.six 6 7 3 4 1 9
def clause : Clause := [[(1,[134, 679]), (-1,[149, 367]), (-1,[139, 467]), (-1,[349, 167])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.six 6 8 0 3 4 7
def clause : Clause := [[(-1,[34, 678]), (1,[347, 68]), (-1,[47, 368]), (-1,[37, 468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.six 6 8 2 3 4 9
def clause : Clause := [[(-1,[234, 689]), (1,[349, 268]), (-1,[249, 368]), (-1,[239, 468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.six 6 8 3 4 1 9
def clause : Clause := [[(-1,[134, 689]), (-1,[149, 368]), (-1,[139, 468]), (1,[349, 168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.affine (0,3,4,6)
def clause : Clause := [[(1,[34]), (-1,[46]), (-1,[36]), (-1,[346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.affine (0,4,5,7)
def clause : Clause := [[(1,[45]), (-1,[57]), (-1,[47]), (-1,[457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.affine (0,4,1,7)
def clause : Clause := [[(1,[14]), (-1,[17]), (-1,[47]), (-1,[147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.affine (0,4,6,8)
def clause : Clause := [[(-1,[46]), (-1,[68]), (1,[48]), (-1,[468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C37

namespace C38
def rel : Relation := Relation.affine (0,4,7,9)
def clause : Clause := [[(-1,[47]), (-1,[79]), (1,[49]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C38

namespace C39
def rel : Relation := Relation.affine (2,3,4,6)
def clause : Clause := [[(1,[234]), (-1,[246]), (-1,[236]), (-1,[346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C39

namespace C40
def rel : Relation := Relation.affine (2,4,6,8)
def clause : Clause := [[(-1,[246]), (-1,[268]), (1,[248]), (-1,[468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C40

namespace C41
def rel : Relation := Relation.affine (2,5,6,7)
def clause : Clause := [[(1,[256]), (-1,[267]), (-1,[257]), (-1,[567])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C41

namespace C42
def rel : Relation := Relation.affine (3,4,5,9)
def clause : Clause := [[(1,[345]), (1,[359]), (-1,[349]), (-1,[459])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C42

namespace C43
def rel : Relation := Relation.affine (3,4,6,7)
def clause : Clause := [[(-1,[346]), (-1,[367]), (1,[347]), (-1,[467])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C43

namespace C44
def rel : Relation := Relation.affine (3,1,6,7)
def clause : Clause := [[(1,[136]), (-1,[367]), (-1,[137]), (-1,[167])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C44

namespace C45
def rel : Relation := Relation.affine (3,7,8,9)
def clause : Clause := [[(-1,[378]), (1,[389]), (-1,[379]), (-1,[789])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C45

namespace C46
def rel : Relation := Relation.quad (2,8,4,5) [6, 7] true
def clause : Clause := [(rel.index facts true).getD []]
end C46

namespace C47
def rel : Relation := Relation.supportPent (4,7,0,2,3) true
def clause : Clause := [(rel.index facts true).getD []]
end C47

namespace C48
def rel : Relation := Relation.supportPent (3,2,0,7,4) false
def clause : Clause := [(rel.index facts true).getD []]
end C48

namespace C49
def rel : Relation := Relation.supportPent (0,1,9,5,4) false
def clause : Clause := [(rel.index facts true).getD []]
end C49

namespace C50
def rel : Relation := Relation.supportPent (8,7,9,5,4) false
def clause : Clause := [(rel.index facts true).getD []]
end C50

namespace C51
def terms : SignedPoly := [(1,[(2,3,1)]),(-1,[(2,3,4)])]
def clause : Clause := [(terms.index facts).getD []]
end C51

namespace C52
def terms : SignedPoly := [(1,[]),(-1,[(1,3,5)]),(-1,[(3,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C52

namespace C53
def rel : Relation := Relation.fan (0,3,4) 6
def clause : Clause := [[(1,[34]), (-1,[36]), (-1,[346]), (-1,[46])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C53

namespace C54
def rel : Relation := Relation.fan (0,4,1) 7
def clause : Clause := [[(1,[14]), (-1,[47]), (-1,[147]), (-1,[17])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C54

namespace C55
def rel : Relation := Relation.fan (0,4,9) 7
def clause : Clause := [[(1,[49]), (-1,[47]), (-1,[479]), (-1,[79])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C55

namespace C56
def rel : Relation := Relation.fan (0,1,6) 7
def clause : Clause := [[(1,[16]), (-1,[17]), (-1,[167]), (-1,[67])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C56

namespace C57
def rel : Relation := Relation.fan (2,3,5) 7
def clause : Clause := [[(1,[235]), (-1,[237]), (-1,[357]), (-1,[257])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C57

namespace C58
def rel : Relation := Relation.fan (2,4,5) 7
def clause : Clause := [[(1,[245]), (-1,[247]), (-1,[457]), (-1,[257])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C58

namespace C59
def rel : Relation := Relation.fan (2,5,6) 7
def clause : Clause := [[(1,[256]), (-1,[257]), (-1,[567]), (-1,[267])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C59

namespace C60
def rel : Relation := Relation.fan (2,5,8) 7
def clause : Clause := [[(1,[258]), (-1,[257]), (-1,[578]), (-1,[278])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C60

namespace C61
def rel : Relation := Relation.fan (2,1,6) 7
def clause : Clause := [[(1,[126]), (-1,[127]), (-1,[167]), (-1,[267])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C61

namespace C62
def rel : Relation := Relation.fan (3,1,6) 7
def clause : Clause := [[(1,[136]), (-1,[137]), (-1,[167]), (-1,[367])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C62

namespace C63
def rel : Relation := Relation.fan (3,8,9) 7
def clause : Clause := [[(1,[389]), (-1,[378]), (-1,[789]), (-1,[379])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C63

namespace C64
def rel : Relation := Relation.plucker ⟨3,2,4,1,9⟩
def clause : Clause := [[(-1,[234, 139]), (-1,[123, 349]), (1,[239, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C64

namespace C65
def rel : Relation := Relation.plucker ⟨4,2,3,5,6⟩
def clause : Clause := [[(1,[234, 456]), (-1,[245, 346]), (-1,[246, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C65

namespace C66
def rel : Relation := Relation.plucker ⟨5,2,3,1,9⟩
def clause : Clause := [[(-1,[235, 159]), (-1,[125, 359]), (1,[259, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C66

namespace C67
def rel : Relation := Relation.plucker ⟨1,3,4,5,9⟩
def clause : Clause := [[(-1,[134, 159]), (1,[135, 149]), (-1,[139, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C67

namespace C68
def rel : Relation := Relation.six 2 5 0 4 7 8
def clause : Clause := [[(-1,[47, 258]), (-1,[478, 25]), (1,[78, 245]), (-1,[48, 257])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C68

namespace C69
def rel : Relation := Relation.six 3 4 0 6 7 8
def clause : Clause := [[(-1,[67, 348]), (-1,[678, 34]), (-1,[78, 346]), (1,[68, 347])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C69

namespace C70
def rel : Relation := Relation.six 3 9 2 4 7 8
def clause : Clause := [[(-1,[247, 389]), (-1,[478, 239]), (1,[278, 349]), (-1,[248, 379])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C70

namespace C71
def rel : Relation := Relation.six 1 6 0 2 4 7
def clause : Clause := [[(-1,[24, 167]), (1,[247, 16]), (-1,[47, 126]), (-1,[27, 146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C71

namespace C72
def rel : Relation := Relation.six 1 6 0 2 5 7
def clause : Clause := [[(-1,[25, 167]), (-1,[257, 16]), (1,[57, 126]), (-1,[27, 156])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C72

namespace C73
def rel : Relation := Relation.six 6 8 2 3 4 1
def clause : Clause := [[(-1,[234, 168]), (1,[134, 268]), (-1,[124, 368]), (-1,[123, 468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C73

namespace C74
def rel : Relation := Relation.six 7 9 2 3 4 1
def clause : Clause := [[(-1,[234, 179]), (1,[134, 279]), (-1,[124, 379]), (-1,[123, 479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C74

namespace C75
def rel : Relation := Relation.affine (2,4,5,7)
def clause : Clause := [[(1,[245]), (-1,[257]), (-1,[247]), (-1,[457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C75

namespace C76
def rel : Relation := Relation.affine (2,4,7,9)
def clause : Clause := [[(-1,[247]), (-1,[279]), (1,[249]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C76

namespace C77
def rel : Relation := Relation.affine (2,5,7,8)
def clause : Clause := [[(-1,[257]), (-1,[278]), (1,[258]), (-1,[578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C77

namespace C78
def rel : Relation := Relation.affine (3,4,5,6)
def clause : Clause := [[(1,[345]), (-1,[356]), (-1,[346]), (-1,[456])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C78

namespace C79
def rel : Relation := Relation.plucker ⟨3,2,4,5,1⟩
def clause : Clause := [[(-1,[234, 135]), (1,[235, 134]), (-1,[123, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C79

namespace C80
def rel : Relation := Relation.affine (0,7,8,9)
def clause : Clause := [[(-1,[78]), (1,[89]), (-1,[79]), (-1,[789])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C80

namespace C81
def rel : Relation := Relation.fan (0,6,9) 7
def clause : Clause := [[(1,[69]), (-1,[67]), (-1,[679]), (-1,[79])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C81

namespace C82
def rel : Relation := Relation.six 3 4 0 6 8 9
def clause : Clause := [[(1,[68, 349]), (-1,[689, 34]), (-1,[89, 346]), (-1,[69, 348])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C82

namespace C83
def rel : Relation := Relation.affine (2,7,8,9)
def clause : Clause := [[(-1,[278]), (1,[289]), (-1,[279]), (-1,[789])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C83

namespace C84
def rel : Relation := Relation.fan (2,6,9) 7
def clause : Clause := [[(1,[269]), (-1,[267]), (-1,[679]), (-1,[279])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C84

namespace C85
def rel : Relation := Relation.plucker ⟨3,2,4,1,6⟩
def clause : Clause := [[(-1,[234, 136]), (-1,[123, 346]), (1,[236, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C85

namespace C86
def rel : Relation := Relation.six 3 4 2 6 8 9
def clause : Clause := [[(1,[268, 349]), (-1,[689, 234]), (-1,[289, 346]), (-1,[269, 348])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C86

namespace C87
def rel : Relation := Relation.affine (0,1,6,7)
def clause : Clause := [[(1,[16]), (-1,[67]), (-1,[17]), (-1,[167])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C87

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause, C63.clause, C64.clause, C65.clause, C66.clause, C67.clause, C68.clause, C69.clause, C70.clause, C71.clause, C72.clause, C73.clause, C74.clause, C75.clause, C76.clause, C77.clause, C78.clause, C79.clause, C80.clause, C81.clause, C82.clause, C83.clause, C84.clause, C85.clause, C86.clause, C87.clause]
theorem clauses_hold (p : UpperPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel true (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel true (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel true (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel true (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel true (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel false (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel false (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel false (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel false (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel true (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel false (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel true (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel false (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel false (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel true (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel true (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel false (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel true (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel true (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel false (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel true (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel true (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel true (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel true (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel false (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel true (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel true (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel true (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel false (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel true (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel false (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel true (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel true (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel true (by decide) (by decide +kernel)),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel true (by decide) (by decide +kernel)),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel true (by decide) (by decide +kernel)),
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel true (by decide) (by decide +kernel)),
    (by rw [← C37.index_eq]; exact equation_clause hs C37.rel true (by decide) (by decide +kernel)),
    (by rw [← C38.index_eq]; exact equation_clause hs C38.rel false (by decide) (by decide +kernel)),
    (by rw [← C39.index_eq]; exact equation_clause hs C39.rel true (by decide) (by decide +kernel)),
    (by rw [← C40.index_eq]; exact equation_clause hs C40.rel true (by decide) (by decide +kernel)),
    (by rw [← C41.index_eq]; exact equation_clause hs C41.rel false (by decide) (by decide +kernel)),
    (by rw [← C42.index_eq]; exact equation_clause hs C42.rel true (by decide) (by decide +kernel)),
    (by rw [← C43.index_eq]; exact equation_clause hs C43.rel false (by decide) (by decide +kernel)),
    (by rw [← C44.index_eq]; exact equation_clause hs C44.rel false (by decide) (by decide +kernel)),
    (by rw [← C45.index_eq]; exact equation_clause hs C45.rel true (by decide) (by decide +kernel)),
    quad_cost_clause p.domain hs (2,8,4,5) [6, 7] true (by decide +kernel),
    support_pent_clause p.domain hs (4,7,0,2,3) true (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (3,2,0,7,4) false (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (0,1,9,5,4) false (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (8,7,9,5,4) false (by decide +kernel) (by decide +kernel),
    signed_clause hs C51.terms (by simpa [C51.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.1) (by decide +kernel),
    signed_clause hs C52.terms (by
      have h := p.upper_area.2
      norm_num [C52.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    (by rw [← C53.index_eq]; exact equation_clause hs C53.rel true (by decide) (by decide +kernel)),
    (by rw [← C54.index_eq]; exact equation_clause hs C54.rel true (by decide) (by decide +kernel)),
    (by rw [← C55.index_eq]; exact equation_clause hs C55.rel true (by decide) (by decide +kernel)),
    (by rw [← C56.index_eq]; exact equation_clause hs C56.rel false (by decide) (by decide +kernel)),
    (by rw [← C57.index_eq]; exact equation_clause hs C57.rel true (by decide) (by decide +kernel)),
    (by rw [← C58.index_eq]; exact equation_clause hs C58.rel true (by decide) (by decide +kernel)),
    (by rw [← C59.index_eq]; exact equation_clause hs C59.rel false (by decide) (by decide +kernel)),
    (by rw [← C60.index_eq]; exact equation_clause hs C60.rel false (by decide) (by decide +kernel)),
    (by rw [← C61.index_eq]; exact equation_clause hs C61.rel false (by decide) (by decide +kernel)),
    (by rw [← C62.index_eq]; exact equation_clause hs C62.rel false (by decide) (by decide +kernel)),
    (by rw [← C63.index_eq]; exact equation_clause hs C63.rel true (by decide) (by decide +kernel)),
    (by rw [← C64.index_eq]; exact equation_clause hs C64.rel false (by decide) (by decide +kernel)),
    (by rw [← C65.index_eq]; exact equation_clause hs C65.rel true (by decide) (by decide +kernel)),
    (by rw [← C66.index_eq]; exact equation_clause hs C66.rel true (by decide) (by decide +kernel)),
    (by rw [← C67.index_eq]; exact equation_clause hs C67.rel false (by decide) (by decide +kernel)),
    (by rw [← C68.index_eq]; exact equation_clause hs C68.rel true (by decide) (by decide +kernel)),
    (by rw [← C69.index_eq]; exact equation_clause hs C69.rel true (by decide) (by decide +kernel)),
    (by rw [← C70.index_eq]; exact equation_clause hs C70.rel true (by decide) (by decide +kernel)),
    (by rw [← C71.index_eq]; exact equation_clause hs C71.rel true (by decide) (by decide +kernel)),
    (by rw [← C72.index_eq]; exact equation_clause hs C72.rel true (by decide) (by decide +kernel)),
    (by rw [← C73.index_eq]; exact equation_clause hs C73.rel true (by decide) (by decide +kernel)),
    (by rw [← C74.index_eq]; exact equation_clause hs C74.rel false (by decide) (by decide +kernel)),
    (by rw [← C75.index_eq]; exact equation_clause hs C75.rel true (by decide) (by decide +kernel)),
    (by rw [← C76.index_eq]; exact equation_clause hs C76.rel false (by decide) (by decide +kernel)),
    (by rw [← C77.index_eq]; exact equation_clause hs C77.rel true (by decide) (by decide +kernel)),
    (by rw [← C78.index_eq]; exact equation_clause hs C78.rel true (by decide) (by decide +kernel)),
    (by rw [← C79.index_eq]; exact equation_clause hs C79.rel true (by decide) (by decide +kernel)),
    (by rw [← C80.index_eq]; exact equation_clause hs C80.rel true (by decide) (by decide +kernel)),
    (by rw [← C81.index_eq]; exact equation_clause hs C81.rel true (by decide) (by decide +kernel)),
    (by rw [← C82.index_eq]; exact equation_clause hs C82.rel false (by decide) (by decide +kernel)),
    (by rw [← C83.index_eq]; exact equation_clause hs C83.rel true (by decide) (by decide +kernel)),
    (by rw [← C84.index_eq]; exact equation_clause hs C84.rel true (by decide) (by decide +kernel)),
    (by rw [← C85.index_eq]; exact equation_clause hs C85.rel false (by decide) (by decide +kernel)),
    (by rw [← C86.index_eq]; exact equation_clause hs C86.rel false (by decide) (by decide +kernel)),
    (by rw [← C87.index_eq]; exact equation_clause hs C87.rel false (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [72, 70, 40], ⟨45, true, (281303/1000000)⟩⟩, ⟨.polynomial 1, [19, 64, 54], ⟨236, false, (424317/1000000)⟩⟩, ⟨.polynomial 2, [12, 55, 50], ⟨456, false, (214491/1000000)⟩⟩, ⟨.polynomial 3, [10, 55, 46], ⟨479, false, (209979/500000)⟩⟩, ⟨.polynomial 4, [88, 68, 85, 71, 30], ⟨123, true, (67123/500000)⟩⟩, ⟨.polynomial 5, [89, 55, 80, 72, 30], ⟨239, true, (171229/1000000)⟩⟩, ⟨.polynomial 6, [83, 54, 82, 59, 16], ⟨36, true, (117117/500000)⟩⟩, ⟨.polynomial 7, [61, 55, 60, 56, 17], ⟨136, true, (75093/250000)⟩⟩]
def state0 : List Endpoint := [⟨136, true, (75093/250000)⟩, ⟨36, true, (117117/500000)⟩, ⟨239, true, (171229/1000000)⟩, ⟨123, true, (67123/500000)⟩, ⟨479, false, (209979/500000)⟩, ⟨456, false, (214491/1000000)⟩, ⟨236, false, (424317/1000000)⟩, ⟨45, true, (281303/1000000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [62, 51, 60, 53, 15], ⟨137, true, (114259/1000000)⟩⟩, ⟨.polynomial 9, [73, 62, 72, 63, 27], ⟨146, true, (12319/62500)⟩⟩, ⟨.polynomial 10, [73, 60, 72, 63, 28], ⟨469, true, (93361/500000)⟩⟩, ⟨.polynomial 11, [93, 58, 87, 70, 28], ⟨57, true, (6159/62500)⟩⟩, ⟨.polynomial 12, [93, 66, 86, 7, 25], ⟨13, true, (59157/500000)⟩⟩, ⟨.polynomial 13, [0, 45, 82, 62, 33], ⟨139, true, (1701/15625)⟩⟩, ⟨.polynomial 14, [68, 45, 5, 4, 19], ⟨147, true, (14273/100000)⟩⟩, ⟨.polynomial 15, [78, 63, 75, 68, 12], ⟨236, true, (161293/1000000)⟩⟩]
def state1 : List Endpoint := [⟨236, true, (161293/1000000)⟩, ⟨147, true, (14273/100000)⟩, ⟨139, true, (1701/15625)⟩, ⟨13, true, (59157/500000)⟩, ⟨57, true, (6159/62500)⟩, ⟨469, true, (93361/500000)⟩, ⟨146, true, (12319/62500)⟩, ⟨137, true, (114259/1000000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 16, [68, 43, 59, 52, 12], ⟨378, true, (123569/1000000)⟩⟩, ⟨.polynomial 17, [92, 49, 86, 63, 21], ⟨59, true, (541/5000)⟩⟩, ⟨.polynomial 18, [68, 50, 4, 57, 24], ⟨149, true, (105193/1000000)⟩⟩, ⟨.polynomial 19, [69, 46, 62, 54, 21], ⟨479, true, (38197/250000)⟩⟩, ⟨.polynomial 20, [61, 104, 68, 103, 73, 102, 30], ⟨26, true, (6689/62500)⟩⟩, ⟨.polynomial 21, [13, 93, 52, 98, 12, 94, 42], ⟨367, true, (25777/250000)⟩⟩, ⟨.polynomial 22, [99, 81, 74, 104, 94, 88, 36], ⟨37, true, (48847/250000)⟩⟩, ⟨.polynomial 23, [97, 82, 8, 105, 95, 84, 37], ⟨17, true, (19119/125000)⟩⟩]
def state2 : List Endpoint := [⟨17, true, (19119/125000)⟩, ⟨37, true, (48847/250000)⟩, ⟨367, true, (25777/250000)⟩, ⟨26, true, (6689/62500)⟩, ⟨479, true, (38197/250000)⟩, ⟨149, true, (105193/1000000)⟩, ⟨59, true, (541/5000)⟩, ⟨378, true, (123569/1000000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 24, [96, 82, 4, 106, 95, 83, 38], ⟨79, true, (25369/200000)⟩⟩, ⟨.polynomial 25, [15, 68, 56, 75, 63, 11, 28], ⟨147, true, (163649/1000000)⟩⟩, ⟨.polynomial 26, [110, 67, 102, 89, 108, 79, 43], ⟨46, true, (110239/1000000)⟩⟩, ⟨.polynomial 27, [26, 58, 15, 17, 99, 61, 46], ⟨457, true, (52069/500000)⟩⟩, ⟨.polynomial 28, [80, 58, 71, 18, 78, 59, 33], ⟨479, true, (89199/500000)⟩⟩, ⟨.polynomial 29, [84, 60, 71, 7, 78, 67, 38], ⟨567, true, (116349/1000000)⟩⟩, ⟨.polynomial 30, [11, 8, 16, 68, 80, 61, 39], ⟨679, true, (12693/125000)⟩⟩, ⟨.polynomial 31, [108, 60, 103, 75, 8, 68, 39], ⟨68, true, (17059/125000)⟩⟩]
def state3 : List Endpoint := [⟨68, true, (17059/125000)⟩, ⟨679, true, (12693/125000)⟩, ⟨567, true, (116349/1000000)⟩, ⟨479, true, (89199/500000)⟩, ⟨457, true, (52069/500000)⟩, ⟨46, true, (110239/1000000)⟩, ⟨147, true, (163649/1000000)⟩, ⟨79, true, (25369/200000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.polynomial 32, [99, 60, 94, 76, 26, 69, 39], ⟨268, true, (11527/100000)⟩⟩, ⟨.polynomial 33, [87, 61, 14, 77, 19, 70, 40], ⟨168, true, (106633/1000000)⟩⟩, ⟨.polynomial 34, [27, 7, 87], ⟨34, true, (437473/1000000)⟩⟩, ⟨.polynomial 35, [107, 23, 7], ⟨45, true, (147841/500000)⟩⟩, ⟨.polynomial 36, [108, 12, 10], ⟨14, true, (409601/1000000)⟩⟩, ⟨.polynomial 37, [10, 5, 74], ⟨48, true, (339711/1000000)⟩⟩, ⟨.polynomial 38, [110, 13, 9], ⟨49, true, (398243/1000000)⟩⟩, ⟨.polynomial 39, [23, 102, 92], ⟨234, true, (347293/1000000)⟩⟩]
def state4 : List Endpoint := [⟨234, true, (347293/1000000)⟩, ⟨49, true, (398243/1000000)⟩, ⟨48, true, (339711/1000000)⟩, ⟨14, true, (409601/1000000)⟩, ⟨45, true, (147841/500000)⟩, ⟨34, true, (437473/1000000)⟩, ⟨168, true, (106633/1000000)⟩, ⟨268, true, (11527/100000)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def kept5 : List Endpoint := [⟨234, true, (347293/1000000)⟩, ⟨49, true, (398243/1000000)⟩, ⟨48, true, (339711/1000000)⟩, ⟨14, true, (409601/1000000)⟩, ⟨45, true, (147841/500000)⟩, ⟨34, true, (437473/1000000)⟩, ⟨168, true, (106633/1000000)⟩, ⟨268, true, (11527/100000)⟩, ⟨679, true, (12693/125000)⟩, ⟨567, true, (116349/1000000)⟩, ⟨457, true, (52069/500000)⟩, ⟨46, true, (110239/1000000)⟩, ⟨17, true, (19119/125000)⟩, ⟨37, true, (48847/250000)⟩, ⟨367, true, (25777/250000)⟩, ⟨26, true, (6689/62500)⟩, ⟨149, true, (105193/1000000)⟩, ⟨59, true, (541/5000)⟩, ⟨378, true, (123569/1000000)⟩, ⟨236, true, (161293/1000000)⟩, ⟨139, true, (1701/15625)⟩, ⟨57, true, (6159/62500)⟩, ⟨469, true, (93361/500000)⟩, ⟨146, true, (12319/62500)⟩, ⟨137, true, (114259/1000000)⟩, ⟨36, true, (117117/500000)⟩, ⟨456, false, (214491/1000000)⟩, ⟨236, false, (424317/1000000)⟩, ⟨478, false, (52810631053/125000000000)⟩, ⟨458, false, (162350946671/500000000000)⟩, ⟨349, false, (15839147003/20000000000)⟩, ⟨347, false, (4753669783/10000000000)⟩, ⟨134, false, (421059629167/500000000000)⟩, ⟨345, false, (400491/1000000)⟩, ⟨258, false, (16317671283/20000000000)⟩, ⟨249, false, (874841/1000000)⟩, ⟨124, false, (431038530117/500000000000)⟩, ⟨245, false, (11809278117/20000000000)⟩, ⟨239, false, (739537/1000000)⟩, ⟨123, false, (641432240191/1000000000000)⟩, ⟨235, false, (739537/1000000)⟩, ⟨234, false, (610316960453/1000000000000)⟩, ⟨15, false, (153304445247/250000000000)⟩, ⟨14, false, (185763/250000)⟩, ⟨45, false, (295405766019/500000000000)⟩, ⟨13, false, (20078565381/31250000000)⟩, ⟨35, false, (859795578743/1000000000000)⟩, ⟨34, false, (96652819681/125000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨689, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (188451968921/500000000000)⟩, ⟨478, true, (279/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨145, true, (78940370833/500000000000)⟩, ⟨379, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (599509/1000000)⟩, ⟨349, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (279/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨259, true, (1119334999/5000000000)⟩, ⟨257, true, (93/1000)⟩, ⟨125, true, (8190721883/20000000000)⟩, ⟨249, true, (66421690829/125000000000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (599509/1000000)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨35, true, (599509/1000000)⟩, ⟨29, true, (23602108743/250000000000)⟩, ⟨28, true, (11627050177/125000000000)⟩, ⟨27, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (3682328717/20000000000)⟩, ⟨24, true, (91884404831/500000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked5 : references state4 [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 12, 13, 16, 17, 18, 19, 21, 22, 23, 24, 26, 28, 29, 30, 31, 33, 37, 38, 40, 41, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 60, 61, 62, 63, 64, 65, 67, 68, 69, 71, 72, 73, 76, 77, 78, 79, 81, 82, 83, 84, 87, 88, 89, 90, 91, 93, 94, 95, 96, 97, 98, 99, 101, 102, 103, 104, 105, 108, 109, 112, 116, 118, 119, 120, 121, 122, 123, 124] = some kept5 := by decide +kernel

def steps5 : List Step := [⟨.polynomial 40, [76, 7, 55], ⟨248, true, (30127/100000)⟩⟩, ⟨.polynomial 41, [74, 71, 10], ⟨256, true, (302349/1000000)⟩⟩, ⟨.polynomial 42, [35, 67, 59], ⟨359, true, (386509/1000000)⟩⟩, ⟨.polynomial 43, [70, 17, 59], ⟨347, true, (72277/250000)⟩⟩, ⟨.polynomial 44, [28, 18, 55], ⟨136, true, (310367/1000000)⟩⟩, ⟨.polynomial 45, [23, 65, 53], ⟨389, true, (309569/1000000)⟩⟩, ⟨.polynomial 46, [35], ⟨258, true, (209649/500000)⟩⟩, ⟨.polynomial 47, [3, 48], ⟨247, true, (116627/1000000)⟩⟩]
def state5 : List Endpoint := [⟨247, true, (116627/1000000)⟩, ⟨258, true, (209649/500000)⟩, ⟨389, true, (309569/1000000)⟩, ⟨136, true, (310367/1000000)⟩, ⟨347, true, (72277/250000)⟩, ⟨359, true, (386509/1000000)⟩, ⟨256, true, (302349/1000000)⟩, ⟨248, true, (30127/100000)⟩] ++ kept5
theorem checked5 : replayWithCorners facts clauses kept5 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.polynomial 48, [8, 39], ⟨237, true, (185913/1000000)⟩⟩, ⟨.polynomial 49, [12, 53], ⟨15, true, (43261/250000)⟩⟩, ⟨.polynomial 50, [64, 39], ⟨578, true, (47611/250000)⟩⟩, ⟨.polynomial 51, [11], ⟨123, true, (347293/1000000)⟩⟩, ⟨.polynomial 52, [81], ⟨135, false, (721/1000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 0,1, false⟩, [60, 80, 24, 38, 58, 56], ⟨16, false, (159837/250000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 2,6, false⟩, [58, 24, 35, 95, 29, 90, 12], ⟨267, true, (5137/40000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 2,8, false⟩, [59, 25, 36, 96, 99, 14, 8], ⟨278, true, (22389/125000)⟩⟩]
def state6 : List Endpoint := [⟨278, true, (22389/125000)⟩, ⟨267, true, (5137/40000)⟩, ⟨16, false, (159837/250000)⟩, ⟨135, false, (721/1000)⟩, ⟨123, true, (347293/1000000)⟩, ⟨578, true, (47611/250000)⟩, ⟨15, true, (43261/250000)⟩, ⟨237, true, (185913/1000000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.barycentric ⟨(0,4,5), 7, 1,9, true⟩, [60, 26, 37, 97, 96, 32, 68], ⟨179, true, (95033/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,1), 7, 4,5, false⟩, [3, 68, 96, 29, 21, 76, 75], ⟨457, true, (131919/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,7, true⟩, [59, 85, 94, 37, 103, 31, 99], ⟨67, true, (108601/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 2,1, false⟩, [60, 86, 95, 38, 58, 55], ⟨126, false, (697093/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 2,9, false⟩, [61, 87, 96, 39, 58, 55], ⟨269, false, (180229/250000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 3,1, false⟩, [62, 88, 97, 40, 9, 53], ⟨136, false, (106511/200000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,1, false⟩, [63, 89, 98, 41, 96, 86, 81], ⟨156, true, (263523/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 0,1, true⟩, [60, 5, 96, 15, 109, 26, 13], ⟨17, true, (6347/40000)⟩⟩]
def state7 : List Endpoint := [⟨17, true, (6347/40000)⟩, ⟨156, true, (263523/1000000)⟩, ⟨136, false, (106511/200000)⟩, ⟨269, false, (180229/250000)⟩, ⟨126, false, (697093/1000000)⟩, ⟨67, true, (108601/1000000)⟩, ⟨457, true, (131919/1000000)⟩, ⟨179, true, (95033/1000000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.barycentric ⟨(2,4,5), 7, 0,9, true⟩, [61, 6, 97, 16, 107, 25, 41], ⟨79, true, (144987/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 2,1, true⟩, [62, 7, 98, 17, 102, 99], ⟨127, true, (35063/200000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 2,9, true⟩, [63, 8, 99, 18, 101, 98], ⟨279, true, (12791/100000)⟩⟩, ⟨.barycentric ⟨(2,8,5), 7, 5,1, false⟩, [61, 16, 11, 100, 101, 80], ⟨157, true, (34639/250000)⟩⟩, ⟨.barycentric ⟨(2,6,1), 7, 4,9, false⟩, [8, 79, 13, 2, 103, 44, 50], ⟨479, true, (91277/500000)⟩⟩, ⟨.barycentric ⟨(2,6,9), 7, 3,8, false⟩, [8, 37, 2, 14, 107, 90, 23], ⟨378, true, (131579/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 0,2, false⟩, [63, 88, 93, 97, 119, 118, 117], ⟨26, true, (33809/250000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 0,3, false⟩, [64, 89, 94, 98, 36, 113], ⟨36, true, (120401/500000)⟩⟩]
def state8 : List Endpoint := [⟨36, true, (120401/500000)⟩, ⟨26, true, (33809/250000)⟩, ⟨378, true, (131579/1000000)⟩, ⟨479, true, (91277/500000)⟩, ⟨157, true, (34639/250000)⟩, ⟨279, true, (12791/100000)⟩, ⟨127, true, (35063/200000)⟩, ⟨79, true, (144987/1000000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def kept9 : List Endpoint := [⟨36, true, (120401/500000)⟩, ⟨26, true, (33809/250000)⟩, ⟨378, true, (131579/1000000)⟩, ⟨479, true, (91277/500000)⟩, ⟨157, true, (34639/250000)⟩, ⟨79, true, (144987/1000000)⟩, ⟨17, true, (6347/40000)⟩, ⟨156, true, (263523/1000000)⟩, ⟨136, false, (106511/200000)⟩, ⟨269, false, (180229/250000)⟩, ⟨126, false, (697093/1000000)⟩, ⟨67, true, (108601/1000000)⟩, ⟨179, true, (95033/1000000)⟩, ⟨278, true, (22389/125000)⟩, ⟨267, true, (5137/40000)⟩, ⟨135, false, (721/1000)⟩, ⟨123, true, (347293/1000000)⟩, ⟨578, true, (47611/250000)⟩, ⟨237, true, (185913/1000000)⟩, ⟨247, true, (116627/1000000)⟩, ⟨136, true, (310367/1000000)⟩, ⟨347, true, (72277/250000)⟩, ⟨359, true, (386509/1000000)⟩, ⟨248, true, (30127/100000)⟩, ⟨234, true, (347293/1000000)⟩, ⟨48, true, (339711/1000000)⟩, ⟨168, true, (106633/1000000)⟩, ⟨567, true, (116349/1000000)⟩, ⟨46, true, (110239/1000000)⟩, ⟨367, true, (25777/250000)⟩, ⟨149, true, (105193/1000000)⟩, ⟨139, true, (1701/15625)⟩, ⟨469, true, (93361/500000)⟩, ⟨146, true, (12319/62500)⟩, ⟨456, false, (214491/1000000)⟩, ⟨236, false, (424317/1000000)⟩, ⟨478, false, (52810631053/125000000000)⟩, ⟨349, false, (15839147003/20000000000)⟩, ⟨134, false, (421059629167/500000000000)⟩, ⟨345, false, (400491/1000000)⟩, ⟨124, false, (431038530117/500000000000)⟩, ⟨245, false, (11809278117/20000000000)⟩, ⟨235, false, (739537/1000000)⟩, ⟨234, false, (610316960453/1000000000000)⟩, ⟨15, false, (153304445247/250000000000)⟩, ⟨14, false, (185763/250000)⟩, ⟨45, false, (295405766019/500000000000)⟩, ⟨13, false, (20078565381/31250000000)⟩, ⟨35, false, (859795578743/1000000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨689, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (279/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨145, true, (78940370833/500000000000)⟩, ⟨379, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (599509/1000000)⟩, ⟨349, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (279/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨125, true, (8190721883/20000000000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (599509/1000000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨35, true, (599509/1000000)⟩, ⟨28, true, (11627050177/125000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (3682328717/20000000000)⟩, ⟨24, true, (91884404831/500000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked9 : references state8 [0, 1, 2, 3, 4, 7, 8, 9, 10, 11, 12, 13, 15, 16, 17, 19, 20, 21, 23, 24, 27, 28, 29, 31, 32, 34, 38, 41, 43, 46, 48, 52, 54, 55, 58, 59, 60, 62, 64, 65, 68, 69, 72, 73, 74, 75, 76, 77, 78, 80, 81, 82, 83, 84, 86, 87, 88, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 103, 105, 106, 108, 109, 110, 112, 113, 114, 116, 118, 119, 120, 121] = some kept9 := by decide +kernel

def steps9 : List Step := [⟨.barycentric ⟨(3,4,1), 6, 0,1, false⟩, [38, 33, 20, 66, 47, 45], ⟨16, false, (637461/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 3,9, false⟩, [39, 34, 21, 67, 38, 32], ⟨369, false, (63389/125000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 2,1, true⟩, [39, 5, 61, 23, 18, 75, 71], ⟨127, true, (26387/125000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 3,1, true⟩, [40, 6, 62, 24, 70, 34], ⟨137, true, (60619/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,2, false⟩, [19, 8, 0, 65, 86, 84, 83], ⟨27, true, (108321/1000000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 4,5, false⟩, [13, 57, 34, 1, 73, 63, 62], ⟨457, true, (69021/500000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 4,1, false⟩, [14, 58, 35, 2, 73, 39], ⟨147, true, (10379/62500)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 4,9, false⟩, [15, 59, 36, 3, 71, 37, 39], ⟨479, true, (14161/62500)⟩⟩]
def state9 : List Endpoint := [⟨479, true, (14161/62500)⟩, ⟨147, true, (10379/62500)⟩, ⟨457, true, (69021/500000)⟩, ⟨27, true, (108321/1000000)⟩, ⟨137, true, (60619/500000)⟩, ⟨127, true, (26387/125000)⟩, ⟨369, false, (63389/125000)⟩, ⟨16, false, (637461/1000000)⟩] ++ kept9
theorem checked9 : replayWithCorners facts clauses kept9 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.barycentric ⟨(3,6,1), 7, 5,1, false⟩, [16, 60, 37, 4, 71, 15], ⟨157, true, (41171/250000)⟩⟩, ⟨.barycentric ⟨(4,7,8), 6, 2,3, false⟩, [45, 60, 64, 65, 33, 27, 83], ⟨236, true, (169429/1000000)⟩⟩, ⟨.polynomial 53, [10, 38, 76], ⟨34, true, (444041/1000000)⟩⟩, ⟨.polynomial 54, [87, 17, 4], ⟨14, true, (417739/1000000)⟩⟩, ⟨.polynomial 55, [88, 17, 4], ⟨49, true, (464563/1000000)⟩⟩, ⟨.polynomial 56, [19, 24, 65], ⟨16, true, (90069/250000)⟩⟩, ⟨.polynomial 1, [4, 86, 80], ⟨234, true, (355429/1000000)⟩⟩, ⟨.polynomial 57, [33, 85, 76], ⟨235, true, (371913/1000000)⟩⟩]
def state10 : List Endpoint := [⟨235, true, (371913/1000000)⟩, ⟨234, true, (355429/1000000)⟩, ⟨16, true, (90069/250000)⟩, ⟨49, true, (464563/1000000)⟩, ⟨14, true, (417739/1000000)⟩, ⟨34, true, (444041/1000000)⟩, ⟨236, true, (169429/1000000)⟩, ⟨157, true, (41171/250000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.polynomial 58, [35, 86, 10], ⟨245, true, (347669/1000000)⟩⟩, ⟨.polynomial 59, [87, 31, 44], ⟨256, true, (168887/500000)⟩⟩, ⟨.polynomial 60, [88, 31, 35], ⟨258, true, (115639/250000)⟩⟩, ⟨.polynomial 61, [16, 33, 71], ⟨126, true, (432521/1000000)⟩⟩, ⟨.polynomial 3, [57, 79, 12], ⟨347, false, (236191/500000)⟩⟩, ⟨.polynomial 62, [17, 50, 73], ⟨136, true, (158673/500000)⟩⟩, ⟨.polynomial 63, [24, 81, 71], ⟨389, true, (317579/1000000)⟩⟩, ⟨.polynomial 6, [12, 85, 100, 89, 62], ⟨36, true, (242327/1000000)⟩⟩]
def state11 : List Endpoint := [⟨36, true, (242327/1000000)⟩, ⟨389, true, (317579/1000000)⟩, ⟨136, true, (158673/500000)⟩, ⟨347, false, (236191/500000)⟩, ⟨126, true, (432521/1000000)⟩, ⟨258, true, (115639/250000)⟩, ⟨256, true, (168887/500000)⟩, ⟨245, true, (347669/1000000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.polynomial 64, [9, 55, 40, 88, 62], ⟨239, true, (66431/200000)⟩⟩, ⟨.polynomial 65, [8, 91, 97, 93, 68], ⟨456, true, (95491/1000000)⟩⟩, ⟨.polynomial 66, [10, 79, 97, 48, 41], ⟨259, true, (267513/1000000)⟩⟩, ⟨.polynomial 12, [106, 94, 15, 43, 67], ⟨13, true, (60789/250000)⟩⟩, ⟨.polynomial 13, [0, 81, 103, 91, 72], ⟨139, true, (127797/1000000)⟩⟩, ⟨.polynomial 67, [96, 82, 0, 87, 44], ⟨149, true, (117501/1000000)⟩⟩, ⟨.polynomial 15, [102, 92, 12, 96, 64], ⟨236, true, (23347/125000)⟩⟩, ⟨.polynomial 21, [9, 107, 83, 20, 27, 59, 76], ⟨367, true, (113281/1000000)⟩⟩]
def state12 : List Endpoint := [⟨367, true, (113281/1000000)⟩, ⟨236, true, (23347/125000)⟩, ⟨149, true, (117501/1000000)⟩, ⟨139, true, (127797/1000000)⟩, ⟨13, true, (60789/250000)⟩, ⟨259, true, (267513/1000000)⟩, ⟨456, true, (95491/1000000)⟩, ⟨239, true, (66431/200000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.polynomial 22, [21, 102, 53, 112, 108, 16, 73], ⟨37, true, (27333/125000)⟩⟩, ⟨.polynomial 23, [21, 103, 26, 113, 109, 104, 74], ⟨17, true, (569/3125)⟩⟩, ⟨.polynomial 68, [110, 15, 88, 114, 59, 104, 75], ⟨78, true, (53339/250000)⟩⟩, ⟨.polynomial 24, [111, 8, 27, 115, 22, 105, 76], ⟨79, true, (92977/500000)⟩⟩, ⟨.polynomial 69, [47, 101, 87, 25, 1, 102, 15], ⟨68, true, (30161/200000)⟩⟩, ⟨.polynomial 70, [56, 14, 91, 12, 60, 96, 74], ⟨278, true, (199161/1000000)⟩⟩, ⟨.polynomial 25, [71, 97, 90, 102, 94, 9, 36], ⟨147, true, (186857/1000000)⟩⟩, ⟨.polynomial 26, [121, 13, 116, 111, 119, 105, 81], ⟨46, true, (13819/125000)⟩⟩]
def state13 : List Endpoint := [⟨46, true, (13819/125000)⟩, ⟨147, true, (186857/1000000)⟩, ⟨278, true, (199161/1000000)⟩, ⟨68, true, (30161/200000)⟩, ⟨79, true, (92977/500000)⟩, ⟨78, true, (53339/250000)⟩, ⟨17, true, (569/3125)⟩, ⟨37, true, (27333/125000)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def kept14 : List Endpoint := [⟨46, true, (13819/125000)⟩, ⟨147, true, (186857/1000000)⟩, ⟨278, true, (199161/1000000)⟩, ⟨68, true, (30161/200000)⟩, ⟨79, true, (92977/500000)⟩, ⟨17, true, (569/3125)⟩, ⟨37, true, (27333/125000)⟩, ⟨367, true, (113281/1000000)⟩, ⟨236, true, (23347/125000)⟩, ⟨149, true, (117501/1000000)⟩, ⟨139, true, (127797/1000000)⟩, ⟨456, true, (95491/1000000)⟩, ⟨239, true, (66431/200000)⟩, ⟨36, true, (242327/1000000)⟩, ⟨389, true, (317579/1000000)⟩, ⟨126, true, (432521/1000000)⟩, ⟨234, true, (355429/1000000)⟩, ⟨16, true, (90069/250000)⟩, ⟨157, true, (41171/250000)⟩, ⟨479, true, (14161/62500)⟩, ⟨457, true, (69021/500000)⟩, ⟨27, true, (108321/1000000)⟩, ⟨127, true, (26387/125000)⟩, ⟨16, false, (637461/1000000)⟩, ⟨26, true, (33809/250000)⟩, ⟨156, true, (263523/1000000)⟩, ⟨269, false, (180229/250000)⟩, ⟨126, false, (697093/1000000)⟩, ⟨179, true, (95033/1000000)⟩, ⟨123, true, (347293/1000000)⟩, ⟨578, true, (47611/250000)⟩, ⟨359, true, (386509/1000000)⟩, ⟨168, true, (106633/1000000)⟩, ⟨146, true, (12319/62500)⟩, ⟨456, false, (214491/1000000)⟩, ⟨236, false, (424317/1000000)⟩, ⟨349, false, (15839147003/20000000000)⟩, ⟨134, false, (421059629167/500000000000)⟩, ⟨345, false, (400491/1000000)⟩, ⟨124, false, (431038530117/500000000000)⟩, ⟨245, false, (11809278117/20000000000)⟩, ⟨235, false, (739537/1000000)⟩, ⟨234, false, (610316960453/1000000000000)⟩, ⟨15, false, (153304445247/250000000000)⟩, ⟨14, false, (185763/250000)⟩, ⟨45, false, (295405766019/500000000000)⟩, ⟨35, false, (859795578743/1000000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨689, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (279/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨145, true, (78940370833/500000000000)⟩, ⟨379, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (599509/1000000)⟩, ⟨349, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (279/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨125, true, (8190721883/20000000000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (599509/1000000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨35, true, (599509/1000000)⟩, ⟨28, true, (11627050177/125000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (3682328717/20000000000)⟩, ⟨24, true, (91884404831/500000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked14 : references state13 [0, 1, 2, 3, 4, 6, 7, 8, 9, 10, 11, 14, 15, 16, 17, 20, 25, 26, 31, 32, 34, 35, 37, 39, 41, 47, 49, 50, 52, 56, 57, 62, 66, 73, 74, 75, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 88, 89, 90, 91, 92, 93, 94, 95, 96, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122] = some kept14 := by decide +kernel

def steps14 : List Step := [⟨.polynomial 71, [78, 50, 73, 15, 21, 33, 23], ⟨247, true, (30851/250000)⟩⟩, ⟨.polynomial 72, [78, 51, 68, 18, 22, 26, 28], ⟨57, true, (14197/125000)⟩⟩, ⟨.polynomial 29, [67, 52, 57, 9, 62, 56, 39], ⟨567, true, (7391/62500)⟩⟩, ⟨.polynomial 30, [12, 10, 13, 57, 64, 53, 40], ⟨679, true, (106561/1000000)⟩⟩, ⟨.polynomial 73, [20, 36, 74, 61, 33, 57, 41], ⟨268, true, (74783/500000)⟩⟩, ⟨.polynomial 33, [69, 53, 14, 62, 15, 58, 41], ⟨168, true, (55151/500000)⟩⟩, ⟨.polynomial 74, [22, 34, 76, 62, 35, 25, 43], ⟨279, true, (99879/500000)⟩⟩, ⟨.polynomial 34, [20, 7, 70], ⟨34, true, (445879/1000000)⟩⟩]
def state14 : List Endpoint := [⟨34, true, (445879/1000000)⟩, ⟨279, true, (99879/500000)⟩, ⟨168, true, (55151/500000)⟩, ⟨268, true, (74783/500000)⟩, ⟨679, true, (106561/1000000)⟩, ⟨567, true, (7391/62500)⟩, ⟨57, true, (14197/125000)⟩, ⟨247, true, (30851/250000)⟩] ++ kept14
theorem checked14 : replayWithCorners facts clauses kept14 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.polynomial 36, [81, 13, 9], ⟨14, true, (461937/1000000)⟩⟩, ⟨.polynomial 37, [9, 12, 62], ⟨48, true, (354357/1000000)⟩⟩, ⟨.polynomial 39, [18, 79, 73], ⟨234, true, (46597/125000)⟩⟩, ⟨.polynomial 75, [10, 78, 31], ⟨245, true, (177223/500000)⟩⟩, ⟨.polynomial 40, [81, 7, 65], ⟨248, true, (167783/500000)⟩⟩, ⟨.polynomial 76, [12, 6, 32], ⟨249, true, (274869/500000)⟩⟩, ⟨.polynomial 77, [81, 16, 44], ⟨258, true, (96521/200000)⟩⟩, ⟨.polynomial 78, [78, 74, 26], ⟨345, true, (281491/1000000)⟩⟩]
def state15 : List Endpoint := [⟨345, true, (281491/1000000)⟩, ⟨258, true, (96521/200000)⟩, ⟨249, true, (274869/500000)⟩, ⟨248, true, (167783/500000)⟩, ⟨245, true, (177223/500000)⟩, ⟨234, true, (46597/125000)⟩, ⟨48, true, (354357/1000000)⟩, ⟨14, true, (461937/1000000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.polynomial 43, [79, 23, 70], ⟨347, true, (299281/1000000)⟩⟩, ⟨.polynomial 51, [6], ⟨123, true, (46597/125000)⟩⟩, ⟨.polynomial 52, [2], ⟨135, false, (718509/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 2,8, false⟩, [64, 39, 17, 92, 94, 6, 4], ⟨278, true, (25121/125000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 1,9, true⟩, [65, 40, 18, 93, 92, 29, 71], ⟨179, true, (9771/100000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 2,6, false⟩, [65, 22, 26, 94, 45, 90, 36], ⟨267, true, (29223/200000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,7, true⟩, [64, 85, 91, 30, 43, 28, 95], ⟨67, true, (114483/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 3,1, false⟩, [65, 86, 92, 31, 5, 60], ⟨136, false, (16521/31250)⟩⟩]
def state16 : List Endpoint := [⟨136, false, (16521/31250)⟩, ⟨67, true, (114483/1000000)⟩, ⟨267, true, (29223/200000)⟩, ⟨179, true, (9771/100000)⟩, ⟨278, true, (25121/125000)⟩, ⟨135, false, (718509/1000000)⟩, ⟨123, true, (46597/125000)⟩, ⟨347, true, (299281/1000000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.barycentric ⟨(2,3,4), 6, 3,9, false⟩, [66, 87, 93, 32, 36, 60], ⟨369, false, (499987/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 4,5, false⟩, [67, 88, 94, 33, 13, 9], ⟨456, true, (96903/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 4,9, false⟩, [68, 89, 95, 34, 12, 87], ⟨469, true, (2369/12500)⟩⟩, ⟨.barycentric ⟨(2,6,1), 7, 4,5, false⟩, [54, 77, 5, 49, 15, 82, 1], ⟨457, true, (144043/1000000)⟩⟩, ⟨.barycentric ⟨(2,6,9), 7, 3,8, false⟩, [54, 24, 21, 6, 99, 85, 42], ⟨378, true, (138517/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 0,3, false⟩, [67, 3, 88, 92, 21, 103], ⟨36, true, (121377/500000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 2,1, true⟩, [66, 49, 86, 13, 12, 100, 96], ⟨127, true, (116261/500000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 3,1, true⟩, [67, 50, 87, 14, 95, 41], ⟨137, true, (129791/1000000)⟩⟩]
def state17 : List Endpoint := [⟨137, true, (129791/1000000)⟩, ⟨127, true, (116261/500000)⟩, ⟨36, true, (121377/500000)⟩, ⟨378, true, (138517/1000000)⟩, ⟨457, true, (144043/1000000)⟩, ⟨469, true, (2369/12500)⟩, ⟨456, true, (96903/1000000)⟩, ⟨369, false, (499987/1000000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def kept18 : List Endpoint := [⟨137, true, (129791/1000000)⟩, ⟨127, true, (116261/500000)⟩, ⟨36, true, (121377/500000)⟩, ⟨378, true, (138517/1000000)⟩, ⟨457, true, (144043/1000000)⟩, ⟨469, true, (2369/12500)⟩, ⟨456, true, (96903/1000000)⟩, ⟨369, false, (499987/1000000)⟩, ⟨136, false, (16521/31250)⟩, ⟨67, true, (114483/1000000)⟩, ⟨267, true, (29223/200000)⟩, ⟨179, true, (9771/100000)⟩, ⟨278, true, (25121/125000)⟩, ⟨135, false, (718509/1000000)⟩, ⟨123, true, (46597/125000)⟩, ⟨347, true, (299281/1000000)⟩, ⟨234, true, (46597/125000)⟩, ⟨48, true, (354357/1000000)⟩, ⟨14, true, (461937/1000000)⟩, ⟨168, true, (55151/500000)⟩, ⟨567, true, (7391/62500)⟩, ⟨46, true, (13819/125000)⟩, ⟨147, true, (186857/1000000)⟩, ⟨79, true, (92977/500000)⟩, ⟨17, true, (569/3125)⟩, ⟨367, true, (113281/1000000)⟩, ⟨149, true, (117501/1000000)⟩, ⟨139, true, (127797/1000000)⟩, ⟨157, true, (41171/250000)⟩, ⟨16, false, (637461/1000000)⟩, ⟨26, true, (33809/250000)⟩, ⟨156, true, (263523/1000000)⟩, ⟨269, false, (180229/250000)⟩, ⟨126, false, (697093/1000000)⟩, ⟨578, true, (47611/250000)⟩, ⟨359, true, (386509/1000000)⟩, ⟨146, true, (12319/62500)⟩, ⟨456, false, (214491/1000000)⟩, ⟨236, false, (424317/1000000)⟩, ⟨349, false, (15839147003/20000000000)⟩, ⟨134, false, (421059629167/500000000000)⟩, ⟨345, false, (400491/1000000)⟩, ⟨124, false, (431038530117/500000000000)⟩, ⟨245, false, (11809278117/20000000000)⟩, ⟨235, false, (739537/1000000)⟩, ⟨234, false, (610316960453/1000000000000)⟩, ⟨15, false, (153304445247/250000000000)⟩, ⟨14, false, (185763/250000)⟩, ⟨35, false, (859795578743/1000000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨689, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (279/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨145, true, (78940370833/500000000000)⟩, ⟨379, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (599509/1000000)⟩, ⟨349, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨129, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨125, true, (8190721883/20000000000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (599509/1000000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨35, true, (599509/1000000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (3682328717/20000000000)⟩, ⟨24, true, (91884404831/500000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked18 : references state17 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 21, 22, 23, 26, 29, 32, 33, 36, 37, 39, 41, 42, 50, 55, 56, 57, 58, 59, 62, 63, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 98, 99, 100, 101, 102, 103, 104, 105, 106, 108, 109, 110, 111] = some kept18 := by decide +kernel

def steps18 : List Step := [⟨.barycentric ⟨(3,5,1), 7, 0,2, false⟩, [13, 28, 0, 60, 79, 77, 76], ⟨27, true, (109459/1000000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 4,9, false⟩, [9, 53, 26, 1, 64, 27, 6], ⟨479, true, (47319/200000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 5,1, false⟩, [10, 54, 27, 2, 64, 33], ⟨157, true, (170157/1000000)⟩⟩, ⟨.polynomial 53, [5, 24, 68], ⟨34, true, (223153/500000)⟩⟩, ⟨.polynomial 55, [78, 27, 2], ⟨49, true, (515549/1000000)⟩⟩, ⟨.polynomial 56, [29, 14, 57], ⟨16, true, (389563/1000000)⟩⟩, ⟨.polynomial 59, [74, 16, 26], ⟨256, true, (357371/1000000)⟩⟩, ⟨.polynomial 60, [75, 19, 41], ⟨258, true, (121103/250000)⟩⟩]
def state18 : List Endpoint := [⟨258, true, (121103/250000)⟩, ⟨256, true, (357371/1000000)⟩, ⟨16, true, (389563/1000000)⟩, ⟨49, true, (515549/1000000)⟩, ⟨34, true, (223153/500000)⟩, ⟨157, true, (170157/1000000)⟩, ⟨479, true, (47319/200000)⟩, ⟨27, true, (109459/1000000)⟩] ++ kept18
theorem checked18 : replayWithCorners facts clauses kept18 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.polynomial 61, [9, 18, 60], ⟨126, true, (471637/1000000)⟩⟩, ⟨.polynomial 2, [74, 70, 15], ⟨345, true, (282903/1000000)⟩⟩, ⟨.polynomial 62, [10, 35, 62], ⟨136, true, (42009/125000)⟩⟩, ⟨.polynomial 63, [14, 69, 60], ⟨389, true, (324517/1000000)⟩⟩, ⟨.polynomial 6, [8, 73, 87, 77, 53], ⟨36, true, (242853/1000000)⟩⟩, ⟨.polynomial 79, [29, 75, 27, 3, 53], ⟨235, true, (97653/250000)⟩⟩, ⟨.polynomial 64, [30, 41, 28, 77, 54], ⟨239, true, (18189/50000)⟩⟩, ⟨.polynomial 66, [1, 68, 84, 50, 28], ⟨259, true, (270861/1000000)⟩⟩]
def state19 : List Endpoint := [⟨259, true, (270861/1000000)⟩, ⟨239, true, (18189/50000)⟩, ⟨235, true, (97653/250000)⟩, ⟨36, true, (242853/1000000)⟩, ⟨389, true, (324517/1000000)⟩, ⟨136, true, (42009/125000)⟩, ⟨345, true, (282903/1000000)⟩, ⟨126, true, (471637/1000000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.polynomial 12, [92, 82, 34, 30, 58], ⟨13, true, (274617/1000000)⟩⟩, ⟨.polynomial 13, [0, 70, 90, 79, 63], ⟨139, true, (132569/1000000)⟩⟩, ⟨.polynomial 67, [84, 71, 0, 75, 31], ⟨149, true, (118957/1000000)⟩⟩, ⟨.polynomial 15, [89, 80, 12, 84, 56], ⟨236, true, (195273/1000000)⟩⟩, ⟨.polynomial 15, [90, 81, 13, 85, 58], ⟨456, true, (9871/100000)⟩⟩, ⟨.polynomial 21, [10, 95, 73, 17, 21, 42, 68], ⟨367, true, (7327/62500)⟩⟩, ⟨.polynomial 22, [18, 90, 37, 99, 96, 8, 65], ⟨37, true, (112569/500000)⟩⟩, ⟨.polynomial 23, [41, 91, 45, 100, 97, 92, 66], ⟨17, true, (48881/250000)⟩⟩]
def state20 : List Endpoint := [⟨17, true, (48881/250000)⟩, ⟨37, true, (112569/500000)⟩, ⟨367, true, (7327/62500)⟩, ⟨456, true, (9871/100000)⟩, ⟨236, true, (195273/1000000)⟩, ⟨149, true, (118957/1000000)⟩, ⟨139, true, (132569/1000000)⟩, ⟨13, true, (274617/1000000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.polynomial 68, [98, 16, 78, 101, 41, 92, 67], ⟨78, true, (43821/200000)⟩⟩, ⟨.polynomial 24, [99, 9, 23, 102, 20, 93, 68], ⟨79, true, (49409/250000)⟩⟩, ⟨.polynomial 25, [62, 84, 78, 89, 82, 8, 33], ⟨147, true, (23801/125000)⟩⟩, ⟨.polynomial 26, [106, 6, 102, 97, 104, 92, 71], ⟨46, true, (110957/1000000)⟩⟩, ⟨.polynomial 71, [106, 80, 102, 19, 27, 64, 57], ⟨247, true, (64731/500000)⟩⟩, ⟨.polynomial 72, [106, 81, 97, 23, 28, 60, 62], ⟨57, true, (58957/500000)⟩⟩, ⟨.polynomial 29, [20, 82, 87, 8, 92, 86, 70], ⟨567, true, (29857/250000)⟩⟩, ⟨.polynomial 30, [12, 9, 13, 87, 94, 83, 71], ⟨679, true, (53921/500000)⟩⟩]
def state21 : List Endpoint := [⟨679, true, (53921/500000)⟩, ⟨567, true, (29857/250000)⟩, ⟨57, true, (58957/500000)⟩, ⟨247, true, (64731/500000)⟩, ⟨46, true, (110957/1000000)⟩, ⟨147, true, (23801/125000)⟩, ⟨79, true, (49409/250000)⟩, ⟨78, true, (43821/200000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def kept22 : List Endpoint := [⟨679, true, (53921/500000)⟩, ⟨567, true, (29857/250000)⟩, ⟨57, true, (58957/500000)⟩, ⟨247, true, (64731/500000)⟩, ⟨46, true, (110957/1000000)⟩, ⟨147, true, (23801/125000)⟩, ⟨79, true, (49409/250000)⟩, ⟨78, true, (43821/200000)⟩, ⟨17, true, (48881/250000)⟩, ⟨37, true, (112569/500000)⟩, ⟨367, true, (7327/62500)⟩, ⟨456, true, (9871/100000)⟩, ⟨236, true, (195273/1000000)⟩, ⟨149, true, (118957/1000000)⟩, ⟨139, true, (132569/1000000)⟩, ⟨239, true, (18189/50000)⟩, ⟨36, true, (242853/1000000)⟩, ⟨389, true, (324517/1000000)⟩, ⟨126, true, (471637/1000000)⟩, ⟨157, true, (170157/1000000)⟩, ⟨479, true, (47319/200000)⟩, ⟨27, true, (109459/1000000)⟩, ⟨137, true, (129791/1000000)⟩, ⟨127, true, (116261/500000)⟩, ⟨457, true, (144043/1000000)⟩, ⟨179, true, (9771/100000)⟩, ⟨123, true, (46597/125000)⟩, ⟨234, true, (46597/125000)⟩, ⟨168, true, (55151/500000)⟩, ⟨16, false, (637461/1000000)⟩, ⟨26, true, (33809/250000)⟩, ⟨156, true, (263523/1000000)⟩, ⟨269, false, (180229/250000)⟩, ⟨126, false, (697093/1000000)⟩, ⟨578, true, (47611/250000)⟩, ⟨359, true, (386509/1000000)⟩, ⟨146, true, (12319/62500)⟩, ⟨456, false, (214491/1000000)⟩, ⟨236, false, (424317/1000000)⟩, ⟨349, false, (15839147003/20000000000)⟩, ⟨134, false, (421059629167/500000000000)⟩, ⟨345, false, (400491/1000000)⟩, ⟨124, false, (431038530117/500000000000)⟩, ⟨245, false, (11809278117/20000000000)⟩, ⟨235, false, (739537/1000000)⟩, ⟨234, false, (610316960453/1000000000000)⟩, ⟨15, false, (153304445247/250000000000)⟩, ⟨14, false, (185763/250000)⟩, ⟨35, false, (859795578743/1000000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨689, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (279/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨145, true, (78940370833/500000000000)⟩, ⟨379, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (599509/1000000)⟩, ⟨349, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨129, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨125, true, (8190721883/20000000000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (599509/1000000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨35, true, (599509/1000000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (3682328717/20000000000)⟩, ⟨24, true, (91884404831/500000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked22 : references state21 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 17, 19, 20, 23, 29, 30, 31, 32, 33, 36, 43, 46, 48, 51, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111] = some kept22 := by decide +kernel

def steps22 : List Step := [⟨.polynomial 73, [27, 28, 71, 59, 26, 55, 40], ⟨268, true, (156201/1000000)⟩⟩, ⟨.polynomial 74, [28, 26, 72, 59, 27, 21, 41], ⟨279, true, (13387/62500)⟩⟩, ⟨.polynomial 34, [18, 6, 67], ⟨34, true, (44681/100000)⟩⟩, ⟨.polynomial 36, [77, 11, 8], ⟨14, true, (119733/250000)⟩⟩, ⟨.polynomial 80, [11, 10, 53], ⟨89, true, (509741/1000000)⟩⟩, ⟨.polynomial 39, [17, 75, 70], ⟨234, true, (381273/1000000)⟩⟩, ⟨.polynomial 75, [9, 74, 30], ⟨245, true, (73301/200000)⟩⟩, ⟨.polynomial 40, [77, 6, 62], ⟨248, true, (342201/1000000)⟩⟩]
def state22 : List Endpoint := [⟨248, true, (342201/1000000)⟩, ⟨245, true, (73301/200000)⟩, ⟨234, true, (381273/1000000)⟩, ⟨89, true, (509741/1000000)⟩, ⟨14, true, (119733/250000)⟩, ⟨34, true, (44681/100000)⟩, ⟨279, true, (13387/62500)⟩, ⟨268, true, (156201/1000000)⟩] ++ kept22
theorem checked22 : replayWithCorners facts clauses kept22 steps22 = some state22 := by
  decide +kernel

def steps23 : List Step := [⟨.polynomial 76, [11, 6, 28], ⟨249, true, (580249/1000000)⟩⟩, ⟨.polynomial 78, [74, 70, 20], ⟨345, true, (28471/100000)⟩⟩, ⟨.polynomial 43, [75, 20, 66], ⟨347, true, (4738/15625)⟩⟩, ⟨.polynomial 44, [33, 21, 63], ⟨136, true, (340023/1000000)⟩⟩, ⟨.polynomial 51, [6], ⟨123, true, (381273/1000000)⟩⟩, ⟨.polynomial 52, [3], ⟨135, false, (71529/100000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [62, 74, 16, 23, 87, 28, 67], ⟨179, true, (49213/500000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 2,6, false⟩, [62, 20, 23, 89, 45, 85, 33], ⟨267, true, (151213/1000000)⟩⟩]
def state23 : List Endpoint := [⟨267, true, (151213/1000000)⟩, ⟨179, true, (49213/500000)⟩, ⟨135, false, (71529/100000)⟩, ⟨123, true, (381273/1000000)⟩, ⟨136, true, (340023/1000000)⟩, ⟨347, true, (4738/15625)⟩, ⟨345, true, (28471/100000)⟩, ⟨249, true, (580249/1000000)⟩] ++ state22
theorem checked23 : replayWithCorners facts clauses state22 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.barycentric ⟨(2,3,4), 6, 0,7, true⟩, [61, 81, 86, 28, 37, 25, 90], ⟨67, true, (115643/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 3,1, false⟩, [62, 82, 87, 29, 4, 57], ⟨136, false, (527377/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 3,9, false⟩, [63, 83, 88, 30, 33, 57], ⟨369, false, (7737/15625)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 4,5, false⟩, [64, 84, 89, 31, 12, 9], ⟨456, true, (3101/31250)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 4,9, false⟩, [65, 85, 90, 32, 11, 83], ⟨469, true, (194169/1000000)⟩⟩, ⟨.barycentric ⟨(2,6,1), 7, 4,5, false⟩, [54, 73, 5, 44, 14, 78, 1], ⟨457, true, (147611/1000000)⟩⟩, ⟨.barycentric ⟨(2,6,9), 7, 3,8, false⟩, [54, 22, 20, 6, 94, 81, 39], ⟨378, true, (3539/25000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 0,3, false⟩, [64, 3, 84, 88, 20, 98], ⟨36, true, (24297/100000)⟩⟩]
def state24 : List Endpoint := [⟨36, true, (24297/100000)⟩, ⟨378, true, (3539/25000)⟩, ⟨457, true, (147611/1000000)⟩, ⟨469, true, (194169/1000000)⟩, ⟨456, true, (3101/31250)⟩, ⟨369, false, (7737/15625)⟩, ⟨136, false, (527377/1000000)⟩, ⟨67, true, (115643/1000000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.barycentric ⟨(3,4,1), 6, 2,3, false⟩, [64, 60, 12, 89, 18, 11], ⟨236, true, (49013/250000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 2,1, true⟩, [64, 45, 83, 14, 12, 96, 92], ⟨127, true, (1193/5000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 3,1, true⟩, [65, 46, 84, 15, 92, 40], ⟨137, true, (4133/31250)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,2, false⟩, [13, 46, 0, 87, 106, 104, 103], ⟨27, true, (109847/1000000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 4,9, false⟩, [10, 80, 38, 1, 91, 41, 7], ⟨479, true, (29903/125000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 5,1, false⟩, [11, 81, 39, 2, 91, 60], ⟨157, true, (85903/500000)⟩⟩, ⟨.polynomial 53, [6, 34, 95], ⟨34, true, (446927/1000000)⟩⟩, ⟨.polynomial 55, [105, 37, 2], ⟨49, true, (26493/50000)⟩⟩]
def state25 : List Endpoint := [⟨49, true, (26493/50000)⟩, ⟨34, true, (446927/1000000)⟩, ⟨157, true, (85903/500000)⟩, ⟨479, true, (29903/125000)⟩, ⟨27, true, (109847/1000000)⟩, ⟨137, true, (4133/31250)⟩, ⟨127, true, (1193/5000)⟩, ⟨236, true, (49013/250000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def steps26 : List Step := [⟨.polynomial 56, [40, 15, 84], ⟨16, true, (404167/1000000)⟩⟩, ⟨.polynomial 81, [16, 39, 33], ⟨69, true, (421121/1000000)⟩⟩, ⟨.polynomial 1, [9, 104, 99], ⟨234, true, (95513/250000)⟩⟩, ⟨.polynomial 59, [103, 19, 36], ⟨256, true, (363641/1000000)⟩⟩, ⟨.polynomial 61, [10, 20, 88], ⟨126, true, (482813/1000000)⟩⟩, ⟨.polynomial 2, [102, 98, 17], ⟨345, true, (17827/62500)⟩⟩, ⟨.polynomial 62, [11, 48, 90], ⟨136, true, (42811/125000)⟩⟩, ⟨.polynomial 63, [16, 97, 88], ⟨389, true, (8189/25000)⟩⟩]
def state26 : List Endpoint := [⟨389, true, (8189/25000)⟩, ⟨136, true, (42811/125000)⟩, ⟨345, true, (17827/62500)⟩, ⟨126, true, (482813/1000000)⟩, ⟨256, true, (363641/1000000)⟩, ⟨234, true, (95513/250000)⟩, ⟨69, true, (421121/1000000)⟩, ⟨16, true, (404167/1000000)⟩] ++ state25
theorem checked26 : replayWithCorners facts clauses state25 steps26 = some state26 := by
  decide +kernel

def kept27 : List Endpoint := [⟨389, true, (8189/25000)⟩, ⟨136, true, (42811/125000)⟩, ⟨345, true, (17827/62500)⟩, ⟨126, true, (482813/1000000)⟩, ⟨256, true, (363641/1000000)⟩, ⟨234, true, (95513/250000)⟩, ⟨69, true, (421121/1000000)⟩, ⟨16, true, (404167/1000000)⟩, ⟨49, true, (26493/50000)⟩, ⟨34, true, (446927/1000000)⟩, ⟨157, true, (85903/500000)⟩, ⟨479, true, (29903/125000)⟩, ⟨27, true, (109847/1000000)⟩, ⟨137, true, (4133/31250)⟩, ⟨127, true, (1193/5000)⟩, ⟨457, true, (147611/1000000)⟩, ⟨369, false, (7737/15625)⟩, ⟨179, true, (49213/500000)⟩, ⟨135, false, (71529/100000)⟩, ⟨123, true, (381273/1000000)⟩, ⟨347, true, (4738/15625)⟩, ⟨248, true, (342201/1000000)⟩, ⟨89, true, (509741/1000000)⟩, ⟨14, true, (119733/250000)⟩, ⟨247, true, (64731/500000)⟩, ⟨46, true, (110957/1000000)⟩, ⟨147, true, (23801/125000)⟩, ⟨139, true, (132569/1000000)⟩, ⟨16, false, (637461/1000000)⟩, ⟨26, true, (33809/250000)⟩, ⟨156, true, (263523/1000000)⟩, ⟨269, false, (180229/250000)⟩, ⟨126, false, (697093/1000000)⟩, ⟨578, true, (47611/250000)⟩, ⟨359, true, (386509/1000000)⟩, ⟨146, true, (12319/62500)⟩, ⟨456, false, (214491/1000000)⟩, ⟨236, false, (424317/1000000)⟩, ⟨349, false, (15839147003/20000000000)⟩, ⟨134, false, (421059629167/500000000000)⟩, ⟨345, false, (400491/1000000)⟩, ⟨124, false, (431038530117/500000000000)⟩, ⟨245, false, (11809278117/20000000000)⟩, ⟨235, false, (739537/1000000)⟩, ⟨234, false, (610316960453/1000000000000)⟩, ⟨15, false, (153304445247/250000000000)⟩, ⟨14, false, (185763/250000)⟩, ⟨35, false, (859795578743/1000000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨689, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (279/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨145, true, (78940370833/500000000000)⟩, ⟨379, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (599509/1000000)⟩, ⟨349, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨129, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨125, true, (8190721883/20000000000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (599509/1000000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨35, true, (599509/1000000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (3682328717/20000000000)⟩, ⟨24, true, (91884404831/500000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked27 : references state26 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 18, 21, 25, 26, 27, 29, 32, 35, 36, 43, 44, 45, 54, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119] = some kept27 := by decide +kernel

def steps27 : List Step := [⟨.polynomial 6, [9, 60, 74, 64, 40], ⟨36, true, (121499/500000)⟩⟩, ⟨.polynomial 79, [6, 62, 20, 3, 40], ⟨235, true, (100281/250000)⟩⟩, ⟨.polynomial 64, [7, 29, 21, 64, 41], ⟨239, true, (74871/200000)⟩⟩, ⟨.polynomial 66, [1, 55, 71, 37, 21], ⟨259, true, (273447/1000000)⟩⟩, ⟨.polynomial 12, [79, 69, 27, 23, 45], ⟨13, true, (143343/500000)⟩⟩, ⟨.polynomial 13, [0, 57, 77, 66, 50], ⟨139, true, (134399/1000000)⟩⟩, ⟨.polynomial 67, [71, 58, 0, 62, 24], ⟨149, true, (14987/125000)⟩⟩, ⟨.polynomial 15, [76, 67, 11, 71, 43], ⟨236, true, (24749/125000)⟩⟩]
def state27 : List Endpoint := [⟨236, true, (24749/125000)⟩, ⟨149, true, (14987/125000)⟩, ⟨139, true, (134399/1000000)⟩, ⟨13, true, (143343/500000)⟩, ⟨259, true, (273447/1000000)⟩, ⟨239, true, (74871/200000)⟩, ⟨235, true, (100281/250000)⟩, ⟨36, true, (121499/500000)⟩] ++ kept27
theorem checked27 : replayWithCorners facts clauses kept27 steps27 = some state27 := by
  decide +kernel

def steps28 : List Step := [⟨.polynomial 15, [77, 68, 12, 72, 45], ⟨456, true, (25021/250000)⟩⟩, ⟨.polynomial 21, [10, 82, 60, 18, 22, 34, 55], ⟨367, true, (14819/125000)⟩⟩, ⟨.polynomial 22, [19, 77, 30, 86, 83, 8, 52], ⟨37, true, (228123/1000000)⟩⟩, ⟨.polynomial 23, [34, 78, 37, 87, 84, 79, 53], ⟨17, true, (199309/1000000)⟩⟩, ⟨.polynomial 24, [85, 8, 23, 88, 20, 79, 54], ⟨79, true, (201117/1000000)⟩⟩, ⟨.polynomial 82, [62, 22, 35, 77, 19, 76, 51], ⟨68, true, (80897/500000)⟩⟩, ⟨.polynomial 70, [38, 14, 67, 11, 35, 71, 52], ⟨278, true, (225613/1000000)⟩⟩, ⟨.polynomial 25, [50, 72, 66, 77, 70, 9, 31], ⟨147, true, (48151/250000)⟩⟩]
def state28 : List Endpoint := [⟨147, true, (48151/250000)⟩, ⟨278, true, (225613/1000000)⟩, ⟨68, true, (80897/500000)⟩, ⟨79, true, (201117/1000000)⟩, ⟨17, true, (199309/1000000)⟩, ⟨37, true, (228123/1000000)⟩, ⟨367, true, (14819/125000)⟩, ⟨456, true, (25021/250000)⟩] ++ state27
theorem checked28 : replayWithCorners facts clauses state27 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.polynomial 26, [94, 7, 90, 85, 92, 80, 59], ⟨46, true, (11113/100000)⟩⟩, ⟨.polynomial 71, [94, 68, 90, 20, 29, 52, 45], ⟨247, true, (131213/1000000)⟩⟩, ⟨.polynomial 72, [94, 69, 85, 25, 30, 48, 50], ⟨57, true, (120009/1000000)⟩⟩, ⟨.polynomial 29, [21, 70, 75, 9, 80, 74, 58], ⟨567, true, (119933/1000000)⟩⟩, ⟨.polynomial 30, [13, 10, 14, 75, 82, 71, 59], ⟨679, true, (108363/1000000)⟩⟩, ⟨.polynomial 74, [26, 38, 91, 78, 40, 32, 60], ⟨279, true, (21917/100000)⟩⟩, ⟨.polynomial 34, [21, 5, 86], ⟨34, true, (55891/125000)⟩⟩, ⟨.polynomial 36, [96, 11, 7], ⟨14, true, (484913/1000000)⟩⟩]
def state29 : List Endpoint := [⟨14, true, (484913/1000000)⟩, ⟨34, true, (55891/125000)⟩, ⟨279, true, (21917/100000)⟩, ⟨679, true, (108363/1000000)⟩, ⟨567, true, (119933/1000000)⟩, ⟨57, true, (120009/1000000)⟩, ⟨247, true, (131213/1000000)⟩, ⟨46, true, (11113/100000)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.polynomial 37, [7, 10, 78], ⟨48, true, (91481/250000)⟩⟩, ⟨.polynomial 39, [17, 94, 89], ⟨234, true, (47999/125000)⟩⟩, ⟨.polynomial 75, [8, 93, 41], ⟨245, true, (23239/62500)⟩⟩, ⟨.polynomial 76, [9, 5, 38], ⟨249, true, (589607/1000000)⟩⟩, ⟨.polynomial 77, [95, 13, 61], ⟨258, true, (509057/1000000)⟩⟩, ⟨.polynomial 83, [14, 7, 77], ⟨289, true, (537783/1000000)⟩⟩, ⟨.polynomial 78, [94, 90, 21], ⟨345, true, (71521/250000)⟩⟩, ⟨.polynomial 43, [95, 21, 86], ⟨347, true, (38069/125000)⟩⟩]
def state30 : List Endpoint := [⟨347, true, (38069/125000)⟩, ⟨345, true, (71521/250000)⟩, ⟨289, true, (537783/1000000)⟩, ⟨258, true, (509057/1000000)⟩, ⟨249, true, (589607/1000000)⟩, ⟨245, true, (23239/62500)⟩, ⟨234, true, (47999/125000)⟩, ⟨48, true, (91481/250000)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

def steps31 : List Step := [⟨.polynomial 44, [45, 22, 83], ⟨136, true, (5372/15625)⟩⟩, ⟨.polynomial 51, [7], ⟨123, true, (47999/125000)⟩⟩, ⟨.polynomial 52, [3], ⟨135, false, (178479/250000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [82, 94, 16, 24, 107, 29, 87], ⟨179, true, (49389/500000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 2,6, false⟩, [82, 20, 24, 109, 65, 105, 39], ⟨267, true, (4773/31250)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,7, true⟩, [81, 101, 106, 29, 49, 26, 110], ⟨67, true, (116157/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 3,1, false⟩, [82, 102, 107, 30, 4, 77], ⟨136, false, (526963/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 3,9, false⟩, [83, 103, 108, 31, 36, 77], ⟨369, false, (493557/1000000)⟩⟩]
def state31 : List Endpoint := [⟨369, false, (493557/1000000)⟩, ⟨136, false, (526963/1000000)⟩, ⟨67, true, (116157/1000000)⟩, ⟨267, true, (4773/31250)⟩, ⟨179, true, (49389/500000)⟩, ⟨135, false, (178479/250000)⟩, ⟨123, true, (47999/125000)⟩, ⟨136, true, (5372/15625)⟩] ++ state30
theorem checked31 : replayWithCorners facts clauses state30 steps31 = some state31 := by
  decide +kernel

def kept32 : List Endpoint := [⟨369, false, (493557/1000000)⟩, ⟨136, false, (526963/1000000)⟩, ⟨67, true, (116157/1000000)⟩, ⟨267, true, (4773/31250)⟩, ⟨179, true, (49389/500000)⟩, ⟨135, false, (178479/250000)⟩, ⟨123, true, (47999/125000)⟩, ⟨136, true, (5372/15625)⟩, ⟨347, true, (38069/125000)⟩, ⟨345, true, (71521/250000)⟩, ⟨289, true, (537783/1000000)⟩, ⟨258, true, (509057/1000000)⟩, ⟨249, true, (589607/1000000)⟩, ⟨245, true, (23239/62500)⟩, ⟨234, true, (47999/125000)⟩, ⟨48, true, (91481/250000)⟩, ⟨14, true, (484913/1000000)⟩, ⟨34, true, (55891/125000)⟩, ⟨279, true, (21917/100000)⟩, ⟨679, true, (108363/1000000)⟩, ⟨567, true, (119933/1000000)⟩, ⟨46, true, (11113/100000)⟩, ⟨147, true, (48151/250000)⟩, ⟨79, true, (201117/1000000)⟩, ⟨17, true, (199309/1000000)⟩, ⟨367, true, (14819/125000)⟩, ⟨236, true, (24749/125000)⟩, ⟨149, true, (14987/125000)⟩, ⟨139, true, (134399/1000000)⟩, ⟨389, true, (8189/25000)⟩, ⟨157, true, (85903/500000)⟩, ⟨479, true, (29903/125000)⟩, ⟨127, true, (1193/5000)⟩, ⟨16, false, (637461/1000000)⟩, ⟨26, true, (33809/250000)⟩, ⟨156, true, (263523/1000000)⟩, ⟨269, false, (180229/250000)⟩, ⟨126, false, (697093/1000000)⟩, ⟨578, true, (47611/250000)⟩, ⟨359, true, (386509/1000000)⟩, ⟨146, true, (12319/62500)⟩, ⟨236, false, (424317/1000000)⟩, ⟨349, false, (15839147003/20000000000)⟩, ⟨134, false, (421059629167/500000000000)⟩, ⟨345, false, (400491/1000000)⟩, ⟨124, false, (431038530117/500000000000)⟩, ⟨245, false, (11809278117/20000000000)⟩, ⟨235, false, (739537/1000000)⟩, ⟨234, false, (610316960453/1000000000000)⟩, ⟨15, false, (153304445247/250000000000)⟩, ⟨14, false, (185763/250000)⟩, ⟨35, false, (859795578743/1000000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨689, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (279/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨145, true, (78940370833/500000000000)⟩, ⟨379, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (599509/1000000)⟩, ⟨349, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨129, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨125, true, (8190721883/20000000000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (599509/1000000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨35, true, (599509/1000000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (3682328717/20000000000)⟩, ⟨24, true, (91884404831/500000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked32 : references state31 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 23, 24, 27, 28, 30, 32, 33, 34, 40, 50, 51, 54, 68, 69, 70, 71, 72, 73, 74, 75, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118] = some kept32 := by decide +kernel

def steps32 : List Step := [⟨.barycentric ⟨(2,3,4), 6, 4,5, false⟩, [48, 68, 73, 26, 13, 9], ⟨456, true, (100251/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 4,9, false⟩, [49, 69, 74, 27, 13, 67], ⟨469, true, (39119/200000)⟩⟩, ⟨.barycentric ⟨(2,6,1), 7, 4,5, false⟩, [39, 57, 5, 34, 15, 62, 1], ⟨457, true, (37277/250000)⟩⟩, ⟨.barycentric ⟨(2,6,9), 7, 3,8, false⟩, [39, 22, 21, 6, 78, 65, 32], ⟨378, true, (71347/500000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 0,3, false⟩, [48, 3, 68, 72, 21, 82], ⟨36, true, (60761/250000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 2,3, false⟩, [48, 45, 12, 73, 19, 11], ⟨236, true, (24897/125000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 2,1, true⟩, [48, 37, 67, 14, 12, 80, 76], ⟨127, true, (120189/500000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 3,1, true⟩, [49, 38, 68, 15, 76, 35], ⟨137, true, (6659/50000)⟩⟩]
def state32 : List Endpoint := [⟨137, true, (6659/50000)⟩, ⟨127, true, (120189/500000)⟩, ⟨236, true, (24897/125000)⟩, ⟨36, true, (60761/250000)⟩, ⟨378, true, (71347/500000)⟩, ⟨457, true, (37277/250000)⟩, ⟨469, true, (39119/200000)⟩, ⟨456, true, (100251/1000000)⟩] ++ kept32
theorem checked32 : replayWithCorners facts clauses kept32 steps32 = some state32 := by
  decide +kernel

def steps33 : List Step := [⟨.barycentric ⟨(3,5,1), 7, 0,2, false⟩, [13, 38, 0, 71, 90, 88, 87], ⟨27, true, (109997/1000000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 4,9, false⟩, [10, 64, 34, 1, 75, 36, 7], ⟨479, true, (240347/1000000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 5,1, false⟩, [11, 65, 35, 2, 75, 45], ⟨157, true, (172403/1000000)⟩⟩, ⟨.polynomial 53, [6, 32, 79], ⟨34, true, (223587/500000)⟩⟩, ⟨.polynomial 55, [89, 35, 2], ⟨49, true, (8351/15625)⟩⟩, ⟨.polynomial 56, [37, 15, 68], ⟨16, true, (204233/500000)⟩⟩, ⟨.polynomial 1, [8, 87, 82], ⟨234, true, (48147/125000)⟩⟩, ⟨.polynomial 59, [86, 18, 35], ⟨256, true, (365669/1000000)⟩⟩]
def state33 : List Endpoint := [⟨256, true, (365669/1000000)⟩, ⟨234, true, (48147/125000)⟩, ⟨16, true, (204233/500000)⟩, ⟨49, true, (8351/15625)⟩, ⟨34, true, (223587/500000)⟩, ⟨157, true, (172403/1000000)⟩, ⟨479, true, (240347/1000000)⟩, ⟨27, true, (109997/1000000)⟩] ++ state32
theorem checked33 : replayWithCorners facts clauses state32 steps33 = some state33 := by
  decide +kernel

def steps34 : List Step := [⟨.polynomial 61, [9, 19, 71], ⟨126, true, (243057/500000)⟩⟩, ⟨.polynomial 84, [20, 35, 36], ⟨269, true, (480269/1000000)⟩⟩, ⟨.polynomial 2, [86, 82, 17], ⟨345, true, (286251/1000000)⟩⟩, ⟨.polynomial 62, [11, 44, 74], ⟨136, true, (86183/250000)⟩⟩, ⟨.polynomial 63, [16, 81, 72], ⟨389, true, (164347/500000)⟩⟩, ⟨.polynomial 6, [9, 85, 99, 89, 65], ⟨36, true, (48611/200000)⟩⟩, ⟨.polynomial 79, [7, 87, 28, 3, 65], ⟨235, true, (202367/500000)⟩⟩, ⟨.polynomial 85, [8, 3, 29, 91, 66], ⟨236, true, (200083/1000000)⟩⟩]
def state34 : List Endpoint := [⟨236, true, (200083/1000000)⟩, ⟨235, true, (202367/500000)⟩, ⟨36, true, (48611/200000)⟩, ⟨389, true, (164347/500000)⟩, ⟨136, true, (86183/250000)⟩, ⟨345, true, (286251/1000000)⟩, ⟨269, true, (480269/1000000)⟩, ⟨126, true, (243057/500000)⟩] ++ state33
theorem checked34 : replayWithCorners facts clauses state33 steps34 = some state34 := by
  decide +kernel

def steps35 : List Step := [⟨.polynomial 64, [9, 52, 30, 90, 67], ⟨239, true, (94481/250000)⟩⟩, ⟨.polynomial 66, [2, 81, 97, 64, 30], ⟨259, true, (274443/1000000)⟩⟩, ⟨.polynomial 12, [105, 95, 42, 32, 71], ⟨13, true, (290861/1000000)⟩⟩, ⟨.polynomial 13, [0, 83, 103, 92, 76], ⟨139, true, (16879/125000)⟩⟩, ⟨.polynomial 67, [97, 84, 0, 88, 33], ⟨149, true, (120267/1000000)⟩⟩, ⟨.polynomial 15, [102, 93, 13, 97, 70], ⟨456, true, (100529/1000000)⟩⟩, ⟨.polynomial 21, [10, 107, 85, 18, 22, 51, 80], ⟨367, true, (14879/125000)⟩⟩, ⟨.polynomial 22, [19, 102, 39, 111, 108, 8, 77], ⟨37, true, (114571/500000)⟩⟩]
def state35 : List Endpoint := [⟨37, true, (114571/500000)⟩, ⟨367, true, (14879/125000)⟩, ⟨456, true, (100529/1000000)⟩, ⟨149, true, (120267/1000000)⟩, ⟨139, true, (16879/125000)⟩, ⟨13, true, (290861/1000000)⟩, ⟨259, true, (274443/1000000)⟩, ⟨239, true, (94481/250000)⟩] ++ state34
theorem checked35 : replayWithCorners facts clauses state34 steps35 = some state35 := by
  decide +kernel

def kept36 : List Endpoint := [⟨37, true, (114571/500000)⟩, ⟨367, true, (14879/125000)⟩, ⟨456, true, (100529/1000000)⟩, ⟨149, true, (120267/1000000)⟩, ⟨139, true, (16879/125000)⟩, ⟨259, true, (274443/1000000)⟩, ⟨239, true, (94481/250000)⟩, ⟨236, true, (200083/1000000)⟩, ⟨36, true, (48611/200000)⟩, ⟨389, true, (164347/500000)⟩, ⟨269, true, (480269/1000000)⟩, ⟨126, true, (243057/500000)⟩, ⟨234, true, (48147/125000)⟩, ⟨16, true, (204233/500000)⟩, ⟨49, true, (8351/15625)⟩, ⟨157, true, (172403/1000000)⟩, ⟨479, true, (240347/1000000)⟩, ⟨27, true, (109997/1000000)⟩, ⟨137, true, (6659/50000)⟩, ⟨127, true, (120189/500000)⟩, ⟨457, true, (37277/250000)⟩, ⟨369, false, (493557/1000000)⟩, ⟨179, true, (49389/500000)⟩, ⟨123, true, (47999/125000)⟩, ⟨289, true, (537783/1000000)⟩, ⟨258, true, (509057/1000000)⟩, ⟨48, true, (91481/250000)⟩, ⟨14, true, (484913/1000000)⟩, ⟨147, true, (48151/250000)⟩, ⟨16, false, (637461/1000000)⟩, ⟨26, true, (33809/250000)⟩, ⟨156, true, (263523/1000000)⟩, ⟨269, false, (180229/250000)⟩, ⟨126, false, (697093/1000000)⟩, ⟨578, true, (47611/250000)⟩, ⟨359, true, (386509/1000000)⟩, ⟨146, true, (12319/62500)⟩, ⟨349, false, (15839147003/20000000000)⟩, ⟨134, false, (421059629167/500000000000)⟩, ⟨345, false, (400491/1000000)⟩, ⟨124, false, (431038530117/500000000000)⟩, ⟨245, false, (11809278117/20000000000)⟩, ⟨235, false, (739537/1000000)⟩, ⟨234, false, (610316960453/1000000000000)⟩, ⟨15, false, (153304445247/250000000000)⟩, ⟨14, false, (185763/250000)⟩, ⟨35, false, (859795578743/1000000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨689, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (279/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨145, true, (78940370833/500000000000)⟩, ⟨379, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (599509/1000000)⟩, ⟨349, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨129, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨125, true, (8190721883/20000000000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (599509/1000000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨35, true, (599509/1000000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (3682328717/20000000000)⟩, ⟨24, true, (91884404831/500000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked36 : references state35 [0, 1, 2, 3, 4, 6, 7, 8, 10, 11, 14, 15, 17, 18, 19, 21, 22, 23, 24, 25, 29, 32, 36, 38, 42, 43, 47, 48, 54, 65, 66, 67, 68, 69, 70, 71, 72, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114] = some kept36 := by decide +kernel

def steps36 : List Step := [⟨.polynomial 23, [27, 66, 28, 75, 72, 67, 41], ⟨17, true, (40187/200000)⟩⟩, ⟨.polynomial 68, [73, 26, 53, 76, 27, 67, 42], ⟨78, true, (224809/1000000)⟩⟩, ⟨.polynomial 24, [74, 7, 18, 77, 16, 68, 43], ⟨79, true, (202349/1000000)⟩⟩, ⟨.polynomial 86, [51, 15, 27, 66, 13, 65, 40], ⟨268, true, (164781/1000000)⟩⟩, ⟨.polynomial 25, [40, 60, 54, 65, 58, 8, 25], ⟨147, true, (24169/125000)⟩⟩, ⟨.polynomial 26, [82, 7, 78, 73, 80, 68, 47], ⟨46, true, (55593/500000)⟩⟩, ⟨.polynomial 71, [82, 56, 78, 17, 23, 42, 35], ⟨247, true, (131741/1000000)⟩⟩, ⟨.polynomial 72, [82, 57, 73, 20, 24, 38, 40], ⟨57, true, (120639/1000000)⟩⟩]
def state36 : List Endpoint := [⟨57, true, (120639/1000000)⟩, ⟨247, true, (131741/1000000)⟩, ⟨46, true, (55593/500000)⟩, ⟨147, true, (24169/125000)⟩, ⟨268, true, (164781/1000000)⟩, ⟨79, true, (202349/1000000)⟩, ⟨78, true, (224809/1000000)⟩, ⟨17, true, (40187/200000)⟩] ++ kept36
theorem checked36 : replayWithCorners facts clauses kept36 steps36 = some state36 := by
  decide +kernel

def steps37 : List Step := [⟨.polynomial 30, [11, 9, 12, 62, 69, 58, 46], ⟨679, true, (54277/500000)⟩⟩, ⟨.polynomial 74, [21, 31, 78, 65, 32, 25, 47], ⟨279, true, (220981/1000000)⟩⟩, ⟨.polynomial 34, [18, 4, 73], ⟨34, true, (447241/1000000)⟩⟩, ⟨.polynomial 36, [83, 10, 6], ⟨14, true, (487287/1000000)⟩⟩, ⟨.polynomial 80, [10, 9, 59], ⟨89, true, (260079/500000)⟩⟩, ⟨.polynomial 39, [20, 81, 76], ⟨234, true, (386083/1000000)⟩⟩, ⟨.polynomial 75, [7, 80, 34], ⟨245, true, (373849/1000000)⟩⟩, ⟨.polynomial 40, [83, 11, 68], ⟨248, true, (350781/1000000)⟩⟩]
def state37 : List Endpoint := [⟨248, true, (350781/1000000)⟩, ⟨245, true, (373849/1000000)⟩, ⟨234, true, (386083/1000000)⟩, ⟨89, true, (260079/500000)⟩, ⟨14, true, (487287/1000000)⟩, ⟨34, true, (447241/1000000)⟩, ⟨279, true, (220981/1000000)⟩, ⟨679, true, (54277/500000)⟩] ++ state36
theorem checked37 : replayWithCorners facts clauses state36 steps37 = some state37 := by
  decide +kernel

def steps38 : List Step := [⟨.polynomial 76, [9, 6, 32], ⟨249, true, (593069/1000000)⟩⟩, ⟨.polynomial 78, [80, 76, 19], ⟨345, true, (286529/1000000)⟩⟩, ⟨.polynomial 43, [81, 19, 72], ⟨347, true, (38129/125000)⟩⟩, ⟨.polynomial 44, [37, 20, 69], ⟨136, true, (86303/250000)⟩⟩, ⟨.polynomial 51, [6], ⟨123, true, (386083/1000000)⟩⟩, ⟨.polynomial 52, [3], ⟨135, false, (713471/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [68, 80, 14, 22, 93, 26, 73], ⟨179, true, (98897/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 2,6, false⟩, [68, 18, 22, 95, 53, 91, 34], ⟨267, true, (19149/125000)⟩⟩]
def state38 : List Endpoint := [⟨267, true, (19149/125000)⟩, ⟨179, true, (98897/1000000)⟩, ⟨135, false, (713471/1000000)⟩, ⟨123, true, (386083/1000000)⟩, ⟨136, true, (86303/250000)⟩, ⟨347, true, (38129/125000)⟩, ⟨345, true, (286529/1000000)⟩, ⟨249, true, (593069/1000000)⟩] ++ state37
theorem checked38 : replayWithCorners facts clauses state37 steps38 = some state38 := by
  decide +kernel

def steps39 : List Step := [⟨.barycentric ⟨(2,3,4), 6, 0,7, true⟩, [67, 87, 92, 31, 41, 24, 96], ⟨67, true, (23267/200000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 3,1, false⟩, [68, 88, 93, 32, 4, 63], ⟨136, false, (131661/250000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 3,9, false⟩, [69, 89, 94, 33, 32, 63], ⟨369, false, (493013/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 4,5, false⟩, [70, 90, 95, 34, 12, 9], ⟨456, true, (25157/250000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 4,9, false⟩, [71, 91, 96, 35, 11, 89], ⟨469, true, (196123/1000000)⟩⟩, ⟨.barycentric ⟨(2,6,1), 7, 4,5, false⟩, [62, 79, 5, 48, 14, 84, 1], ⟨457, true, (7483/50000)⟩⟩, ⟨.barycentric ⟨(2,6,9), 7, 3,8, false⟩, [62, 21, 20, 6, 100, 87, 39], ⟨378, true, (35771/250000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 0,3, false⟩, [70, 3, 90, 94, 20, 104], ⟨36, true, (243071/1000000)⟩⟩]
def state39 : List Endpoint := [⟨36, true, (243071/1000000)⟩, ⟨378, true, (35771/250000)⟩, ⟨457, true, (7483/50000)⟩, ⟨469, true, (196123/1000000)⟩, ⟨456, true, (25157/250000)⟩, ⟨369, false, (493013/1000000)⟩, ⟨136, false, (131661/250000)⟩, ⟨67, true, (23267/200000)⟩] ++ state38
theorem checked39 : replayWithCorners facts clauses state38 steps39 = some state39 := by
  decide +kernel

def kept40 : List Endpoint := [⟨36, true, (243071/1000000)⟩, ⟨378, true, (35771/250000)⟩, ⟨457, true, (7483/50000)⟩, ⟨469, true, (196123/1000000)⟩, ⟨456, true, (25157/250000)⟩, ⟨369, false, (493013/1000000)⟩, ⟨136, false, (131661/250000)⟩, ⟨67, true, (23267/200000)⟩, ⟨267, true, (19149/125000)⟩, ⟨179, true, (98897/1000000)⟩, ⟨135, false, (713471/1000000)⟩, ⟨123, true, (386083/1000000)⟩, ⟨136, true, (86303/250000)⟩, ⟨347, true, (38129/125000)⟩, ⟨248, true, (350781/1000000)⟩, ⟨234, true, (386083/1000000)⟩, ⟨89, true, (260079/500000)⟩, ⟨14, true, (487287/1000000)⟩, ⟨679, true, (54277/500000)⟩, ⟨247, true, (131741/1000000)⟩, ⟨46, true, (55593/500000)⟩, ⟨147, true, (24169/125000)⟩, ⟨79, true, (202349/1000000)⟩, ⟨17, true, (40187/200000)⟩, ⟨367, true, (14879/125000)⟩, ⟨149, true, (120267/1000000)⟩, ⟨139, true, (16879/125000)⟩, ⟨157, true, (172403/1000000)⟩, ⟨479, true, (240347/1000000)⟩, ⟨16, false, (637461/1000000)⟩, ⟨26, true, (33809/250000)⟩, ⟨156, true, (263523/1000000)⟩, ⟨269, false, (180229/250000)⟩, ⟨126, false, (697093/1000000)⟩, ⟨578, true, (47611/250000)⟩, ⟨359, true, (386509/1000000)⟩, ⟨146, true, (12319/62500)⟩, ⟨349, false, (15839147003/20000000000)⟩, ⟨134, false, (421059629167/500000000000)⟩, ⟨345, false, (400491/1000000)⟩, ⟨124, false, (431038530117/500000000000)⟩, ⟨245, false, (11809278117/20000000000)⟩, ⟨235, false, (739537/1000000)⟩, ⟨234, false, (610316960453/1000000000000)⟩, ⟨15, false, (153304445247/250000000000)⟩, ⟨14, false, (185763/250000)⟩, ⟨35, false, (859795578743/1000000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨689, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (279/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨145, true, (78940370833/500000000000)⟩, ⟨379, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (599509/1000000)⟩, ⟨349, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨129, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨125, true, (8190721883/20000000000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (599509/1000000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨35, true, (599509/1000000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (3682328717/20000000000)⟩, ⟨24, true, (91884404831/500000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked40 : references state39 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 16, 18, 19, 20, 23, 25, 26, 27, 29, 31, 33, 35, 36, 47, 48, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109] = some kept40 := by decide +kernel

def steps40 : List Step := [⟨.barycentric ⟨(3,4,1), 6, 2,3, false⟩, [38, 36, 12, 63, 15, 11], ⟨236, true, (40181/200000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 2,1, true⟩, [38, 29, 57, 14, 12, 70, 66], ⟨127, true, (9657/40000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 3,1, true⟩, [39, 30, 58, 15, 66, 28], ⟨137, true, (66753/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,2, false⟩, [13, 30, 0, 61, 80, 78, 77], ⟨27, true, (110049/1000000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 4,9, false⟩, [10, 54, 28, 1, 65, 29, 7], ⟨479, true, (60203/250000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 5,1, false⟩, [11, 55, 29, 2, 65, 36], ⟨157, true, (172671/1000000)⟩⟩, ⟨.polynomial 53, [6, 26, 69], ⟨34, true, (447257/1000000)⟩⟩, ⟨.polynomial 55, [79, 29, 2], ⟨49, true, (536161/1000000)⟩⟩]
def state40 : List Endpoint := [⟨49, true, (536161/1000000)⟩, ⟨34, true, (447257/1000000)⟩, ⟨157, true, (172671/1000000)⟩, ⟨479, true, (60203/250000)⟩, ⟨27, true, (110049/1000000)⟩, ⟨137, true, (66753/500000)⟩, ⟨127, true, (9657/40000)⟩, ⟨236, true, (40181/200000)⟩] ++ kept40
theorem checked40 : replayWithCorners facts clauses kept40 steps40 = some state40 := by
  decide +kernel

def steps41 : List Step := [⟨.polynomial 56, [31, 15, 58], ⟨16, true, (41027/100000)⟩⟩, ⟨.polynomial 81, [16, 31, 27], ⟨69, true, (213619/500000)⟩⟩, ⟨.polynomial 1, [9, 78, 73], ⟨234, true, (77381/200000)⟩⟩, ⟨.polynomial 58, [30, 77, 13], ⟨245, true, (374401/1000000)⟩⟩, ⟨.polynomial 61, [10, 20, 62], ⟨126, true, (487617/1000000)⟩⟩, ⟨.polynomial 2, [76, 72, 17], ⟨345, true, (71657/250000)⟩⟩, ⟨.polynomial 62, [11, 38, 64], ⟨136, true, (172769/500000)⟩⟩, ⟨.polynomial 63, [16, 71, 62], ⟨389, true, (82271/250000)⟩⟩]
def state41 : List Endpoint := [⟨389, true, (82271/250000)⟩, ⟨136, true, (172769/500000)⟩, ⟨345, true, (71657/250000)⟩, ⟨126, true, (487617/1000000)⟩, ⟨245, true, (374401/1000000)⟩, ⟨234, true, (77381/200000)⟩, ⟨69, true, (213619/500000)⟩, ⟨16, true, (41027/100000)⟩] ++ state40
theorem checked41 : replayWithCorners facts clauses state40 steps41 = some state41 := by
  decide +kernel

def steps42 : List Step := [⟨.polynomial 6, [9, 75, 89, 79, 55], ⟨36, true, (121537/500000)⟩⟩, ⟨.polynomial 79, [6, 77, 28, 3, 55], ⟨235, true, (6357/15625)⟩⟩, ⟨.polynomial 85, [7, 3, 29, 81, 56], ⟨236, true, (12587/62500)⟩⟩, ⟨.polynomial 64, [8, 45, 30, 80, 57], ⟨239, true, (190107/500000)⟩⟩, ⟨.polynomial 65, [8, 83, 88, 6, 63], ⟨456, true, (100727/1000000)⟩⟩, ⟨.polynomial 66, [3, 72, 88, 56, 31], ⟨259, true, (27489/100000)⟩⟩, ⟨.polynomial 12, [96, 86, 39, 33, 62], ⟨13, true, (2931/10000)⟩⟩, ⟨.polynomial 13, [0, 74, 94, 83, 67], ⟨139, true, (33843/250000)⟩⟩]
def state42 : List Endpoint := [⟨139, true, (33843/250000)⟩, ⟨13, true, (2931/10000)⟩, ⟨259, true, (27489/100000)⟩, ⟨456, true, (100727/1000000)⟩, ⟨239, true, (190107/500000)⟩, ⟨236, true, (12587/62500)⟩, ⟨235, true, (6357/15625)⟩, ⟨36, true, (121537/500000)⟩] ++ state41
theorem checked42 : replayWithCorners facts clauses state41 steps42 = some state42 := by
  decide +kernel

def steps43 : List Step := [⟨.polynomial 67, [88, 75, 0, 79, 34], ⟨149, true, (120417/1000000)⟩⟩, ⟨.polynomial 21, [10, 97, 75, 18, 22, 45, 70], ⟨367, true, (59601/500000)⟩⟩, ⟨.polynomial 22, [19, 92, 39, 101, 98, 8, 67], ⟨37, true, (114819/500000)⟩⟩, ⟨.polynomial 23, [44, 93, 48, 102, 99, 94, 68], ⟨17, true, (100771/500000)⟩⟩, ⟨.polynomial 24, [100, 6, 23, 103, 20, 94, 69], ⟨79, true, (12677/62500)⟩⟩, ⟨.polynomial 82, [77, 22, 45, 92, 19, 91, 66], ⟨68, true, (81887/500000)⟩⟩, ⟨.polynomial 70, [49, 14, 82, 10, 44, 86, 67], ⟨278, true, (229881/1000000)⟩⟩, ⟨.polynomial 25, [67, 87, 81, 92, 85, 7, 36], ⟨147, true, (19363/100000)⟩⟩]
def state43 : List Endpoint := [⟨147, true, (19363/100000)⟩, ⟨278, true, (229881/1000000)⟩, ⟨68, true, (81887/500000)⟩, ⟨79, true, (12677/62500)⟩, ⟨17, true, (100771/500000)⟩, ⟨37, true, (114819/500000)⟩, ⟨367, true, (59601/500000)⟩, ⟨149, true, (120417/1000000)⟩] ++ state42
theorem checked43 : replayWithCorners facts clauses state42 steps43 = some state43 := by
  decide +kernel

def kept44 : List Endpoint := [⟨147, true, (19363/100000)⟩, ⟨278, true, (229881/1000000)⟩, ⟨68, true, (81887/500000)⟩, ⟨79, true, (12677/62500)⟩, ⟨17, true, (100771/500000)⟩, ⟨37, true, (114819/500000)⟩, ⟨367, true, (59601/500000)⟩, ⟨149, true, (120417/1000000)⟩, ⟨139, true, (33843/250000)⟩, ⟨456, true, (100727/1000000)⟩, ⟨239, true, (190107/500000)⟩, ⟨236, true, (12587/62500)⟩, ⟨36, true, (121537/500000)⟩, ⟨389, true, (82271/250000)⟩, ⟨126, true, (487617/1000000)⟩, ⟨234, true, (77381/200000)⟩, ⟨16, true, (41027/100000)⟩, ⟨157, true, (172671/1000000)⟩, ⟨479, true, (60203/250000)⟩, ⟨27, true, (110049/1000000)⟩, ⟨137, true, (66753/500000)⟩, ⟨127, true, (9657/40000)⟩, ⟨457, true, (7483/50000)⟩, ⟨179, true, (98897/1000000)⟩, ⟨123, true, (386083/1000000)⟩, ⟨16, false, (637461/1000000)⟩, ⟨26, true, (33809/250000)⟩, ⟨156, true, (263523/1000000)⟩, ⟨269, false, (180229/250000)⟩, ⟨126, false, (697093/1000000)⟩, ⟨578, true, (47611/250000)⟩, ⟨359, true, (386509/1000000)⟩, ⟨146, true, (12319/62500)⟩, ⟨349, false, (15839147003/20000000000)⟩, ⟨134, false, (421059629167/500000000000)⟩, ⟨345, false, (400491/1000000)⟩, ⟨124, false, (431038530117/500000000000)⟩, ⟨245, false, (11809278117/20000000000)⟩, ⟨235, false, (739537/1000000)⟩, ⟨234, false, (610316960453/1000000000000)⟩, ⟨15, false, (153304445247/250000000000)⟩, ⟨14, false, (185763/250000)⟩, ⟨35, false, (859795578743/1000000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨689, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (279/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨145, true, (78940370833/500000000000)⟩, ⟨379, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (599509/1000000)⟩, ⟨349, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨129, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨125, true, (8190721883/20000000000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (599509/1000000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨35, true, (599509/1000000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (3682328717/20000000000)⟩, ⟨24, true, (91884404831/500000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked44 : references state43 [0, 1, 2, 3, 4, 5, 6, 7, 8, 11, 12, 13, 15, 16, 19, 21, 23, 26, 27, 28, 29, 30, 34, 41, 43, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109] = some kept44 := by decide +kernel

def steps44 : List Step := [⟨.polynomial 26, [73, 9, 69, 64, 71, 59, 38], ⟨46, true, (111211/1000000)⟩⟩, ⟨.polynomial 71, [73, 47, 69, 15, 20, 33, 26], ⟨247, true, (16497/125000)⟩⟩, ⟨.polynomial 72, [73, 48, 64, 18, 21, 29, 31], ⟨57, true, (120899/1000000)⟩⟩, ⟨.polynomial 30, [10, 9, 11, 53, 60, 49, 37], ⟨679, true, (108637/1000000)⟩⟩, ⟨.polynomial 74, [19, 27, 69, 56, 28, 22, 38], ⟨279, true, (6939/31250)⟩⟩, ⟨.polynomial 34, [17, 4, 64], ⟨34, true, (89457/200000)⟩⟩, ⟨.polynomial 36, [74, 10, 6], ⟨14, true, (122043/250000)⟩⟩, ⟨.polynomial 37, [6, 9, 56], ⟨48, true, (73597/200000)⟩⟩]
def state44 : List Endpoint := [⟨48, true, (73597/200000)⟩, ⟨14, true, (122043/250000)⟩, ⟨34, true, (89457/200000)⟩, ⟨279, true, (6939/31250)⟩, ⟨679, true, (108637/1000000)⟩, ⟨57, true, (120899/1000000)⟩, ⟨247, true, (16497/125000)⟩, ⟨46, true, (111211/1000000)⟩] ++ kept44
theorem checked44 : replayWithCorners facts clauses kept44 steps44 = some state44 := by
  decide +kernel

def steps45 : List Step := [⟨.polynomial 39, [19, 72, 67], ⟨234, true, (6053/15625)⟩⟩, ⟨.polynomial 75, [7, 71, 31], ⟨245, true, (93659/250000)⟩⟩, ⟨.polynomial 76, [8, 5, 28], ⟨249, true, (148709/250000)⟩⟩, ⟨.polynomial 77, [73, 12, 41], ⟨258, true, (20533/40000)⟩⟩, ⟨.polynomial 83, [13, 7, 55], ⟨289, true, (544929/1000000)⟩⟩, ⟨.polynomial 78, [72, 68, 22], ⟨345, true, (286727/1000000)⟩⟩, ⟨.polynomial 43, [73, 20, 64], ⟨347, true, (152601/500000)⟩⟩, ⟨.polynomial 44, [35, 21, 61], ⟨136, true, (86427/250000)⟩⟩]
def state45 : List Endpoint := [⟨136, true, (86427/250000)⟩, ⟨347, true, (152601/500000)⟩, ⟨345, true, (286727/1000000)⟩, ⟨289, true, (544929/1000000)⟩, ⟨258, true, (20533/40000)⟩, ⟨249, true, (148709/250000)⟩, ⟨245, true, (93659/250000)⟩, ⟨234, true, (6053/15625)⟩] ++ state44
theorem checked45 : replayWithCorners facts clauses state44 steps45 = some state45 := by
  decide +kernel

def steps46 : List Step := [⟨.polynomial 51, [7], ⟨123, true, (6053/15625)⟩⟩, ⟨.polynomial 52, [3], ⟨135, false, (713273/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [60, 72, 15, 23, 85, 26, 65], ⟨179, true, (49479/500000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 2,6, false⟩, [60, 19, 23, 87, 45, 83, 33], ⟨267, true, (38349/250000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,7, true⟩, [59, 79, 84, 31, 39, 25, 88], ⟨67, true, (58209/500000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 3,1, false⟩, [60, 80, 85, 32, 4, 55], ⟨136, false, (105289/200000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 3,9, false⟩, [61, 81, 86, 33, 32, 55], ⟨369, false, (61583/125000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 4,5, false⟩, [62, 82, 87, 34, 13, 9], ⟨456, true, (50389/500000)⟩⟩]
def state46 : List Endpoint := [⟨456, true, (50389/500000)⟩, ⟨369, false, (61583/125000)⟩, ⟨136, false, (105289/200000)⟩, ⟨67, true, (58209/500000)⟩, ⟨267, true, (38349/250000)⟩, ⟨179, true, (49479/500000)⟩, ⟨135, false, (713273/1000000)⟩, ⟨123, true, (6053/15625)⟩] ++ state45
theorem checked46 : replayWithCorners facts clauses state45 steps46 = some state46 := by
  decide +kernel

def steps47 : List Step := [⟨.barycentric ⟨(2,3,4), 6, 4,9, false⟩, [63, 83, 88, 35, 13, 81], ⟨469, true, (24549/125000)⟩⟩, ⟨.barycentric ⟨(2,6,1), 7, 4,5, false⟩, [54, 71, 5, 46, 15, 76, 1], ⟨457, true, (149879/1000000)⟩⟩, ⟨.barycentric ⟨(2,6,9), 7, 3,8, false⟩, [54, 22, 21, 6, 92, 79, 39], ⟨378, true, (143233/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 0,3, false⟩, [62, 3, 82, 86, 21, 96], ⟨36, true, (243081/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 2,3, false⟩, [62, 60, 12, 87, 19, 11], ⟨236, true, (100907/500000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 2,1, true⟩, [62, 47, 81, 14, 12, 94, 90], ⟨127, true, (48399/200000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 3,1, true⟩, [63, 48, 82, 15, 90, 38], ⟨137, true, (66833/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,2, false⟩, [13, 48, 0, 85, 104, 102, 101], ⟨27, true, (4403/40000)⟩⟩]
def state47 : List Endpoint := [⟨27, true, (4403/40000)⟩, ⟨137, true, (66833/500000)⟩, ⟨127, true, (48399/200000)⟩, ⟨236, true, (100907/500000)⟩, ⟨36, true, (243081/1000000)⟩, ⟨378, true, (143233/1000000)⟩, ⟨457, true, (149879/1000000)⟩, ⟨469, true, (24549/125000)⟩] ++ state46
theorem checked47 : replayWithCorners facts clauses state46 steps47 = some state47 := by
  decide +kernel

def steps48 : List Step := [⟨.barycentric ⟨(3,6,1), 7, 4,9, false⟩, [10, 78, 38, 1, 89, 39, 7], ⟨479, true, (120517/500000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 5,1, false⟩, [11, 79, 39, 2, 89, 60], ⟨157, true, (10801/62500)⟩⟩, ⟨.polynomial 53, [6, 33, 93], ⟨34, true, (111823/250000)⟩⟩, ⟨.polynomial 55, [103, 38, 2], ⟨49, true, (268433/500000)⟩⟩, ⟨.polynomial 56, [40, 15, 82], ⟨16, true, (5137/12500)⟩⟩, ⟨.polynomial 1, [8, 101, 96], ⟨234, true, (193907/500000)⟩⟩, ⟨.polynomial 58, [36, 100, 12], ⟨245, true, (74971/200000)⟩⟩, ⟨.polynomial 61, [9, 19, 85], ⟨126, true, (488391/1000000)⟩⟩]
def state48 : List Endpoint := [⟨126, true, (488391/1000000)⟩, ⟨245, true, (74971/200000)⟩, ⟨234, true, (193907/500000)⟩, ⟨16, true, (5137/12500)⟩, ⟨49, true, (268433/500000)⟩, ⟨34, true, (111823/250000)⟩, ⟨157, true, (10801/62500)⟩, ⟨479, true, (120517/500000)⟩] ++ state47
theorem checked48 : replayWithCorners facts clauses state47 steps48 = some state48 := by
  decide +kernel

def kept49 : List Endpoint := [⟨126, true, (488391/1000000)⟩, ⟨245, true, (74971/200000)⟩, ⟨234, true, (193907/500000)⟩, ⟨16, true, (5137/12500)⟩, ⟨49, true, (268433/500000)⟩, ⟨34, true, (111823/250000)⟩, ⟨157, true, (10801/62500)⟩, ⟨479, true, (120517/500000)⟩, ⟨27, true, (4403/40000)⟩, ⟨137, true, (66833/500000)⟩, ⟨127, true, (48399/200000)⟩, ⟨378, true, (143233/1000000)⟩, ⟨457, true, (149879/1000000)⟩, ⟨456, true, (50389/500000)⟩, ⟨369, false, (61583/125000)⟩, ⟨267, true, (38349/250000)⟩, ⟨179, true, (49479/500000)⟩, ⟨135, false, (713273/1000000)⟩, ⟨123, true, (6053/15625)⟩, ⟨347, true, (152601/500000)⟩, ⟨289, true, (544929/1000000)⟩, ⟨258, true, (20533/40000)⟩, ⟨48, true, (73597/200000)⟩, ⟨14, true, (122043/250000)⟩, ⟨279, true, (6939/31250)⟩, ⟨679, true, (108637/1000000)⟩, ⟨46, true, (111211/1000000)⟩, ⟨147, true, (19363/100000)⟩, ⟨367, true, (59601/500000)⟩, ⟨139, true, (33843/250000)⟩, ⟨16, false, (637461/1000000)⟩, ⟨26, true, (33809/250000)⟩, ⟨156, true, (263523/1000000)⟩, ⟨269, false, (180229/250000)⟩, ⟨126, false, (697093/1000000)⟩, ⟨578, true, (47611/250000)⟩, ⟨359, true, (386509/1000000)⟩, ⟨146, true, (12319/62500)⟩, ⟨349, false, (15839147003/20000000000)⟩, ⟨134, false, (421059629167/500000000000)⟩, ⟨345, false, (400491/1000000)⟩, ⟨124, false, (431038530117/500000000000)⟩, ⟨245, false, (11809278117/20000000000)⟩, ⟨235, false, (739537/1000000)⟩, ⟨234, false, (610316960453/1000000000000)⟩, ⟨15, false, (153304445247/250000000000)⟩, ⟨14, false, (185763/250000)⟩, ⟨35, false, (859795578743/1000000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨689, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (279/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨145, true, (78940370833/500000000000)⟩, ⟨379, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (599509/1000000)⟩, ⟨349, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨129, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨125, true, (8190721883/20000000000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (599509/1000000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨35, true, (599509/1000000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (3682328717/20000000000)⟩, ⟨24, true, (91884404831/500000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked49 : references state48 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 13, 14, 16, 17, 20, 21, 22, 23, 25, 27, 28, 32, 33, 35, 36, 39, 40, 46, 48, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113] = some kept49 := by decide +kernel

def steps49 : List Step := [⟨.polynomial 84, [15, 24, 25], ⟨269, true, (484081/1000000)⟩⟩, ⟨.polynomial 2, [65, 61, 14], ⟨345, true, (143389/500000)⟩⟩, ⟨.polynomial 62, [11, 30, 53], ⟨136, true, (86467/250000)⟩⟩, ⟨.polynomial 63, [14, 60, 51], ⟨389, true, (329233/1000000)⟩⟩, ⟨.polynomial 6, [9, 64, 78, 68, 44], ⟨36, true, (121541/500000)⟩⟩, ⟨.polynomial 79, [7, 66, 23, 3, 44], ⟨235, true, (40801/100000)⟩⟩, ⟨.polynomial 85, [8, 3, 24, 70, 45], ⟨236, true, (202061/1000000)⟩⟩, ⟨.polynomial 64, [9, 36, 25, 69, 46], ⟨239, true, (76319/200000)⟩⟩]
def state49 : List Endpoint := [⟨239, true, (76319/200000)⟩, ⟨236, true, (202061/1000000)⟩, ⟨235, true, (40801/100000)⟩, ⟨36, true, (121541/500000)⟩, ⟨389, true, (329233/1000000)⟩, ⟨136, true, (86467/250000)⟩, ⟨345, true, (143389/500000)⟩, ⟨269, true, (484081/1000000)⟩] ++ kept49
theorem checked49 : replayWithCorners facts clauses kept49 steps49 = some state49 := by
  decide +kernel

def steps50 : List Step := [⟨.polynomial 65, [9, 72, 77, 6, 52], ⟨456, true, (100819/1000000)⟩⟩, ⟨.polynomial 66, [3, 61, 77, 45, 26], ⟨259, true, (137559/500000)⟩⟩, ⟨.polynomial 12, [85, 75, 33, 28, 51], ⟨13, true, (147119/500000)⟩⟩, ⟨.polynomial 13, [0, 63, 83, 72, 56], ⟨139, true, (16943/125000)⟩⟩, ⟨.polynomial 67, [77, 64, 0, 68, 29], ⟨149, true, (120489/1000000)⟩⟩, ⟨.polynomial 21, [10, 86, 64, 18, 22, 39, 59], ⟨367, true, (29819/250000)⟩⟩, ⟨.polynomial 22, [19, 81, 33, 90, 87, 8, 56], ⟨37, true, (229879/1000000)⟩⟩, ⟨.polynomial 23, [38, 82, 42, 91, 88, 83, 57], ⟨17, true, (201769/1000000)⟩⟩]
def state50 : List Endpoint := [⟨17, true, (201769/1000000)⟩, ⟨37, true, (229879/1000000)⟩, ⟨367, true, (29819/250000)⟩, ⟨149, true, (120489/1000000)⟩, ⟨139, true, (16943/125000)⟩, ⟨13, true, (147119/500000)⟩, ⟨259, true, (137559/500000)⟩, ⟨456, true, (100819/1000000)⟩] ++ state49
theorem checked50 : replayWithCorners facts clauses state49 steps50 = some state50 := by
  decide +kernel

def steps51 : List Step := [⟨.polynomial 68, [89, 37, 69, 92, 38, 83, 58], ⟨78, true, (112903/500000)⟩⟩, ⟨.polynomial 24, [90, 7, 24, 93, 21, 84, 59], ⟨79, true, (25381/125000)⟩⟩, ⟨.polynomial 86, [67, 20, 38, 82, 17, 81, 56], ⟨268, true, (83189/500000)⟩⟩, ⟨.polynomial 25, [56, 76, 70, 81, 74, 7, 33], ⟨147, true, (193799/1000000)⟩⟩, ⟨.polynomial 26, [98, 11, 94, 89, 96, 84, 63], ⟨46, true, (55611/500000)⟩⟩, ⟨.polynomial 71, [98, 72, 94, 21, 29, 58, 51], ⟨247, true, (132097/1000000)⟩⟩, ⟨.polynomial 72, [98, 73, 89, 25, 30, 54, 56], ⟨57, true, (121001/1000000)⟩⟩, ⟨.polynomial 30, [10, 9, 11, 78, 85, 74, 62], ⟨679, true, (108677/1000000)⟩⟩]
def state51 : List Endpoint := [⟨679, true, (108677/1000000)⟩, ⟨57, true, (121001/1000000)⟩, ⟨247, true, (132097/1000000)⟩, ⟨46, true, (55611/500000)⟩, ⟨147, true, (193799/1000000)⟩, ⟨268, true, (83189/500000)⟩, ⟨79, true, (25381/125000)⟩, ⟨78, true, (112903/500000)⟩] ++ state50
theorem checked51 : replayWithCorners facts clauses state50 steps51 = some state51 := by
  decide +kernel

def steps52 : List Step := [⟨.polynomial 74, [26, 40, 94, 81, 42, 31, 63], ⟨279, true, (11133/50000)⟩⟩, ⟨.polynomial 34, [20, 4, 89], ⟨34, true, (55913/125000)⟩⟩, ⟨.polynomial 36, [99, 10, 6], ⟨14, true, (61071/125000)⟩⟩, ⟨.polynomial 80, [10, 9, 75], ⟨89, true, (260927/500000)⟩⟩, ⟨.polynomial 39, [21, 97, 92], ⟨234, true, (388061/1000000)⟩⟩, ⟨.polynomial 75, [7, 96, 41], ⟨245, true, (5859/15625)⟩⟩, ⟨.polynomial 40, [99, 11, 84], ⟨248, true, (176189/500000)⟩⟩, ⟨.polynomial 76, [9, 6, 38], ⟨249, true, (595791/1000000)⟩⟩]
def state52 : List Endpoint := [⟨249, true, (595791/1000000)⟩, ⟨248, true, (176189/500000)⟩, ⟨245, true, (5859/15625)⟩, ⟨234, true, (388061/1000000)⟩, ⟨89, true, (260927/500000)⟩, ⟨14, true, (61071/125000)⟩, ⟨34, true, (55913/125000)⟩, ⟨279, true, (11133/50000)⟩] ++ state51
theorem checked52 : replayWithCorners facts clauses state51 steps52 = some state52 := by
  decide +kernel

def kept53 : List Endpoint := [⟨249, true, (595791/1000000)⟩, ⟨248, true, (176189/500000)⟩, ⟨245, true, (5859/15625)⟩, ⟨234, true, (388061/1000000)⟩, ⟨89, true, (260927/500000)⟩, ⟨14, true, (61071/125000)⟩, ⟨34, true, (55913/125000)⟩, ⟨279, true, (11133/50000)⟩, ⟨679, true, (108677/1000000)⟩, ⟨57, true, (121001/1000000)⟩, ⟨247, true, (132097/1000000)⟩, ⟨46, true, (55611/500000)⟩, ⟨147, true, (193799/1000000)⟩, ⟨79, true, (25381/125000)⟩, ⟨17, true, (201769/1000000)⟩, ⟨37, true, (229879/1000000)⟩, ⟨367, true, (29819/250000)⟩, ⟨149, true, (120489/1000000)⟩, ⟨139, true, (16943/125000)⟩, ⟨456, true, (100819/1000000)⟩, ⟨239, true, (76319/200000)⟩, ⟨236, true, (202061/1000000)⟩, ⟨389, true, (329233/1000000)⟩, ⟨126, true, (488391/1000000)⟩, ⟨157, true, (10801/62500)⟩, ⟨479, true, (120517/500000)⟩, ⟨27, true, (4403/40000)⟩, ⟨137, true, (66833/500000)⟩, ⟨127, true, (48399/200000)⟩, ⟨16, false, (637461/1000000)⟩, ⟨26, true, (33809/250000)⟩, ⟨156, true, (263523/1000000)⟩, ⟨269, false, (180229/250000)⟩, ⟨126, false, (697093/1000000)⟩, ⟨578, true, (47611/250000)⟩, ⟨359, true, (386509/1000000)⟩, ⟨146, true, (12319/62500)⟩, ⟨349, false, (15839147003/20000000000)⟩, ⟨134, false, (421059629167/500000000000)⟩, ⟨345, false, (400491/1000000)⟩, ⟨124, false, (431038530117/500000000000)⟩, ⟨245, false, (11809278117/20000000000)⟩, ⟨235, false, (739537/1000000)⟩, ⟨234, false, (610316960453/1000000000000)⟩, ⟨15, false, (153304445247/250000000000)⟩, ⟨14, false, (185763/250000)⟩, ⟨35, false, (859795578743/1000000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨689, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (279/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨145, true, (78940370833/500000000000)⟩, ⟨379, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (599509/1000000)⟩, ⟨349, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨129, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨125, true, (8190721883/20000000000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (599509/1000000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨35, true, (599509/1000000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (3682328717/20000000000)⟩, ⟨24, true, (91884404831/500000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked53 : references state52 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 16, 17, 18, 19, 20, 23, 24, 25, 28, 32, 38, 39, 40, 41, 42, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110] = some kept53 := by decide +kernel

def steps53 : List Step := [⟨.polynomial 78, [63, 59, 19], ⟨345, true, (286819/1000000)⟩⟩, ⟨.polynomial 43, [64, 17, 55], ⟨347, true, (76319/250000)⟩⟩, ⟨.polynomial 44, [29, 18, 52], ⟨136, true, (172971/500000)⟩⟩, ⟨.polynomial 51, [6], ⟨123, true, (388061/1000000)⟩⟩, ⟨.polynomial 52, [3], ⟨135, false, (713181/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [51, 63, 14, 20, 76, 23, 56], ⟨179, true, (98987/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 2,6, false⟩, [51, 18, 20, 78, 36, 74, 29], ⟨267, true, (76751/500000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,7, true⟩, [50, 70, 75, 28, 33, 22, 79], ⟨67, true, (116459/1000000)⟩⟩]
def state53 : List Endpoint := [⟨67, true, (116459/1000000)⟩, ⟨267, true, (76751/500000)⟩, ⟨179, true, (98987/1000000)⟩, ⟨135, false, (713181/1000000)⟩, ⟨123, true, (388061/1000000)⟩, ⟨136, true, (172971/500000)⟩, ⟨347, true, (76319/250000)⟩, ⟨345, true, (286819/1000000)⟩] ++ kept53
theorem checked53 : replayWithCorners facts clauses kept53 steps53 = some state53 := by
  decide +kernel

def steps54 : List Step := [⟨.barycentric ⟨(2,3,4), 6, 3,1, false⟩, [51, 71, 76, 29, 4, 46], ⟨136, false, (526343/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 3,9, false⟩, [52, 72, 77, 30, 29, 46], ⟨369, false, (246227/500000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 4,5, false⟩, [53, 73, 78, 31, 12, 9], ⟨456, true, (25211/250000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 4,9, false⟩, [54, 74, 79, 32, 11, 72], ⟨469, true, (98269/500000)⟩⟩, ⟨.barycentric ⟨(2,6,1), 7, 4,5, false⟩, [45, 62, 5, 40, 14, 67, 1], ⟨457, true, (5999/40000)⟩⟩, ⟨.barycentric ⟨(2,6,9), 7, 3,8, false⟩, [45, 21, 20, 6, 83, 70, 35], ⟨378, true, (1433/10000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 0,3, false⟩, [53, 3, 73, 77, 20, 87], ⟨36, true, (48617/200000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 2,3, false⟩, [53, 51, 12, 78, 18, 11], ⟨236, true, (20227/100000)⟩⟩]
def state54 : List Endpoint := [⟨236, true, (20227/100000)⟩, ⟨36, true, (48617/200000)⟩, ⟨378, true, (1433/10000)⟩, ⟨457, true, (5999/40000)⟩, ⟨469, true, (98269/500000)⟩, ⟨456, true, (25211/250000)⟩, ⟨369, false, (246227/500000)⟩, ⟨136, false, (526343/1000000)⟩] ++ state53
theorem checked54 : replayWithCorners facts clauses state53 steps54 = some state54 := by
  decide +kernel

def steps55 : List Step := [⟨.barycentric ⟨(3,4,9), 7, 2,1, true⟩, [53, 41, 72, 14, 12, 85, 81], ⟨127, true, (121141/500000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 3,1, true⟩, [54, 42, 73, 15, 81, 35], ⟨137, true, (8359/62500)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,2, false⟩, [13, 42, 0, 76, 95, 93, 92], ⟨27, true, (110087/1000000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 4,9, false⟩, [10, 69, 35, 1, 80, 36, 7], ⟨479, true, (241147/1000000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 5,1, false⟩, [11, 70, 36, 2, 80, 51], ⟨157, true, (172889/1000000)⟩⟩, ⟨.polynomial 53, [6, 32, 84], ⟨34, true, (447307/1000000)⟩⟩, ⟨.polynomial 55, [94, 35, 2], ⟨49, true, (107439/200000)⟩⟩, ⟨.polynomial 81, [15, 36, 31], ⟨69, true, (53523/125000)⟩⟩]
def state55 : List Endpoint := [⟨69, true, (53523/125000)⟩, ⟨49, true, (107439/200000)⟩, ⟨34, true, (447307/1000000)⟩, ⟨157, true, (172889/1000000)⟩, ⟨479, true, (241147/1000000)⟩, ⟨27, true, (110087/1000000)⟩, ⟨137, true, (8359/62500)⟩, ⟨127, true, (121141/500000)⟩] ++ state54
theorem checked55 : replayWithCorners facts clauses state54 steps55 = some state55 := by
  decide +kernel

def steps56 : List Step := [⟨.polynomial 1, [8, 92, 87], ⟨234, true, (38827/100000)⟩⟩, ⟨.polynomial 58, [35, 91, 12], ⟨245, true, (11721/31250)⟩⟩, ⟨.polynomial 61, [9, 19, 76], ⟨126, true, (30549/62500)⟩⟩, ⟨.polynomial 2, [90, 86, 16], ⟨345, true, (71711/250000)⟩⟩, ⟨.polynomial 62, [10, 44, 78], ⟨136, true, (17301/50000)⟩⟩, ⟨.polynomial 63, [15, 85, 76], ⟨389, true, (3293/10000)⟩⟩, ⟨.polynomial 6, [8, 89, 103, 93, 69], ⟨36, true, (121543/500000)⟩⟩, ⟨.polynomial 79, [6, 91, 27, 3, 69], ⟨235, true, (408593/1000000)⟩⟩]
def state56 : List Endpoint := [⟨235, true, (408593/1000000)⟩, ⟨36, true, (121543/500000)⟩, ⟨389, true, (3293/10000)⟩, ⟨136, true, (17301/50000)⟩, ⟨345, true, (71711/250000)⟩, ⟨126, true, (30549/62500)⟩, ⟨245, true, (11721/31250)⟩, ⟨234, true, (38827/100000)⟩] ++ state55
theorem checked56 : replayWithCorners facts clauses state55 steps56 = some state56 := by
  decide +kernel

def kept57 : List Endpoint := [⟨235, true, (408593/1000000)⟩, ⟨36, true, (121543/500000)⟩, ⟨389, true, (3293/10000)⟩, ⟨136, true, (17301/50000)⟩, ⟨345, true, (71711/250000)⟩, ⟨126, true, (30549/62500)⟩, ⟨245, true, (11721/31250)⟩, ⟨234, true, (38827/100000)⟩, ⟨69, true, (53523/125000)⟩, ⟨49, true, (107439/200000)⟩, ⟨34, true, (447307/1000000)⟩, ⟨157, true, (172889/1000000)⟩, ⟨479, true, (241147/1000000)⟩, ⟨27, true, (110087/1000000)⟩, ⟨137, true, (8359/62500)⟩, ⟨127, true, (121141/500000)⟩, ⟨457, true, (5999/40000)⟩, ⟨369, false, (246227/500000)⟩, ⟨179, true, (98987/1000000)⟩, ⟨135, false, (713181/1000000)⟩, ⟨123, true, (388061/1000000)⟩, ⟨248, true, (176189/500000)⟩, ⟨89, true, (260927/500000)⟩, ⟨14, true, (61071/125000)⟩, ⟨247, true, (132097/1000000)⟩, ⟨46, true, (55611/500000)⟩, ⟨147, true, (193799/1000000)⟩, ⟨139, true, (16943/125000)⟩, ⟨16, false, (637461/1000000)⟩, ⟨26, true, (33809/250000)⟩, ⟨126, false, (697093/1000000)⟩, ⟨578, true, (47611/250000)⟩, ⟨359, true, (386509/1000000)⟩, ⟨146, true, (12319/62500)⟩, ⟨349, false, (15839147003/20000000000)⟩, ⟨134, false, (421059629167/500000000000)⟩, ⟨345, false, (400491/1000000)⟩, ⟨124, false, (431038530117/500000000000)⟩, ⟨245, false, (11809278117/20000000000)⟩, ⟨235, false, (739537/1000000)⟩, ⟨234, false, (610316960453/1000000000000)⟩, ⟨15, false, (153304445247/250000000000)⟩, ⟨14, false, (185763/250000)⟩, ⟨789, true, (93/1000)⟩, ⟨689, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (279/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨145, true, (78940370833/500000000000)⟩, ⟨379, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (599509/1000000)⟩, ⟨349, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨129, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨125, true, (8190721883/20000000000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (599509/1000000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨35, true, (599509/1000000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (3682328717/20000000000)⟩, ⟨24, true, (91884404831/500000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked57 : references state56 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 19, 22, 26, 27, 28, 33, 36, 37, 42, 43, 44, 50, 61, 62, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109] = some kept57 := by decide +kernel

def steps57 : List Step := [⟨.polynomial 85, [7, 3, 20, 59, 35], ⟨236, true, (25299/125000)⟩⟩, ⟨.polynomial 64, [8, 28, 21, 58, 36], ⟨239, true, (382299/1000000)⟩⟩, ⟨.polynomial 65, [8, 61, 66, 6, 42], ⟨456, true, (50431/500000)⟩⟩, ⟨.polynomial 66, [3, 50, 66, 35, 22], ⟨259, true, (275229/1000000)⟩⟩, ⟨.polynomial 12, [74, 64, 27, 24, 41], ⟨13, true, (58959/200000)⟩⟩, ⟨.polynomial 13, [0, 52, 72, 61, 46], ⟨139, true, (135629/1000000)⟩⟩, ⟨.polynomial 67, [66, 53, 0, 57, 25], ⟨149, true, (120523/1000000)⟩⟩, ⟨.polynomial 21, [10, 75, 53, 17, 21, 32, 49], ⟨367, true, (119311/1000000)⟩⟩]
def state57 : List Endpoint := [⟨367, true, (119311/1000000)⟩, ⟨149, true, (120523/1000000)⟩, ⟨139, true, (135629/1000000)⟩, ⟨13, true, (58959/200000)⟩, ⟨259, true, (275229/1000000)⟩, ⟨456, true, (50431/500000)⟩, ⟨239, true, (382299/1000000)⟩, ⟨236, true, (25299/125000)⟩] ++ kept57
theorem checked57 : replayWithCorners facts clauses kept57 steps57 = some state57 := by
  decide +kernel

def steps58 : List Step := [⟨.polynomial 23, [31, 70, 34, 79, 76, 71, 46], ⟨17, true, (50471/250000)⟩⟩, ⟨.polynomial 24, [77, 5, 21, 80, 18, 71, 47], ⟨79, true, (203153/1000000)⟩⟩, ⟨.polynomial 82, [54, 20, 32, 69, 18, 68, 44], ⟨68, true, (164091/1000000)⟩⟩, ⟨.polynomial 70, [35, 13, 59, 9, 32, 63, 45], ⟨278, true, (230987/1000000)⟩⟩, ⟨.polynomial 25, [45, 64, 58, 69, 62, 6, 29], ⟨147, true, (96949/500000)⟩⟩, ⟨.polynomial 26, [86, 10, 82, 77, 84, 72, 52], ⟨46, true, (27807/250000)⟩⟩, ⟨.polynomial 71, [86, 60, 82, 19, 27, 47, 42], ⟨247, true, (66079/500000)⟩⟩, ⟨.polynomial 74, [22, 33, 80, 67, 35, 27, 50], ⟨279, true, (22297/100000)⟩⟩]
def state58 : List Endpoint := [⟨279, true, (22297/100000)⟩, ⟨247, true, (66079/500000)⟩, ⟨46, true, (27807/250000)⟩, ⟨147, true, (96949/500000)⟩, ⟨278, true, (230987/1000000)⟩, ⟨68, true, (164091/1000000)⟩, ⟨79, true, (203153/1000000)⟩, ⟨17, true, (50471/250000)⟩] ++ state57
theorem checked58 : replayWithCorners facts clauses state57 steps58 = some state58 := by
  decide +kernel

def steps59 : List Step := [⟨.polynomial 34, [17, 2, 75], ⟨34, true, (223657/500000)⟩⟩, ⟨.polynomial 36, [85, 8, 4], ⟨14, true, (244391/500000)⟩⟩, ⟨.polynomial 37, [4, 7, 67], ⟨48, true, (368319/1000000)⟩⟩, ⟨.polynomial 39, [18, 83, 78], ⟨234, true, (48549/125000)⟩⟩, ⟨.polynomial 75, [5, 82, 36], ⟨245, true, (375133/1000000)⟩⟩, ⟨.polynomial 76, [6, 5, 33], ⟨249, true, (23851/40000)⟩⟩, ⟨.polynomial 77, [84, 10, 53], ⟨258, true, (514431/1000000)⟩⟩, ⟨.polynomial 78, [82, 78, 20], ⟨345, true, (143431/500000)⟩⟩]
def state59 : List Endpoint := [⟨345, true, (143431/500000)⟩, ⟨258, true, (514431/1000000)⟩, ⟨249, true, (23851/40000)⟩, ⟨245, true, (375133/1000000)⟩, ⟨234, true, (48549/125000)⟩, ⟨48, true, (368319/1000000)⟩, ⟨14, true, (244391/500000)⟩, ⟨34, true, (223657/500000)⟩] ++ state58
theorem checked59 : replayWithCorners facts clauses state58 steps59 = some state59 := by
  decide +kernel

def steps60 : List Step := [⟨.polynomial 43, [83, 16, 74], ⟨347, true, (305311/1000000)⟩⟩, ⟨.polynomial 44, [39, 17, 71], ⟨136, true, (69211/200000)⟩⟩, ⟨.polynomial 51, [6], ⟨123, true, (48549/125000)⟩⟩, ⟨.polynomial 52, [3], ⟨135, false, (356569/500000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 2,6, false⟩, [70, 15, 19, 96, 57, 92, 33], ⟨267, true, (153557/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 3,1, false⟩, [69, 88, 93, 28, 2, 64], ⟨136, false, (526293/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 3,9, false⟩, [70, 89, 94, 29, 28, 64], ⟨369, false, (492347/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 4,5, false⟩, [71, 90, 95, 30, 10, 7], ⟨456, true, (50437/500000)⟩⟩]
def state60 : List Endpoint := [⟨456, true, (50437/500000)⟩, ⟨369, false, (492347/1000000)⟩, ⟨136, false, (526293/1000000)⟩, ⟨267, true, (153557/1000000)⟩, ⟨135, false, (356569/500000)⟩, ⟨123, true, (48549/125000)⟩, ⟨136, true, (69211/200000)⟩, ⟨347, true, (305311/1000000)⟩] ++ state59
theorem checked60 : replayWithCorners facts clauses state59 steps60 = some state60 := by
  decide +kernel

def kept61 : List Endpoint := [⟨456, true, (50437/500000)⟩, ⟨369, false, (492347/1000000)⟩, ⟨136, false, (526293/1000000)⟩, ⟨267, true, (153557/1000000)⟩, ⟨135, false, (356569/500000)⟩, ⟨123, true, (48549/125000)⟩, ⟨136, true, (69211/200000)⟩, ⟨347, true, (305311/1000000)⟩, ⟨258, true, (514431/1000000)⟩, ⟨249, true, (23851/40000)⟩, ⟨245, true, (375133/1000000)⟩, ⟨234, true, (48549/125000)⟩, ⟨48, true, (368319/1000000)⟩, ⟨14, true, (244391/500000)⟩, ⟨34, true, (223657/500000)⟩, ⟨247, true, (66079/500000)⟩, ⟨46, true, (27807/250000)⟩, ⟨147, true, (96949/500000)⟩, ⟨79, true, (203153/1000000)⟩, ⟨367, true, (119311/1000000)⟩, ⟨149, true, (120523/1000000)⟩, ⟨139, true, (135629/1000000)⟩, ⟨236, true, (25299/125000)⟩, ⟨157, true, (172889/1000000)⟩, ⟨479, true, (241147/1000000)⟩, ⟨127, true, (121141/500000)⟩, ⟨16, false, (637461/1000000)⟩, ⟨26, true, (33809/250000)⟩, ⟨126, false, (697093/1000000)⟩, ⟨359, true, (386509/1000000)⟩, ⟨146, true, (12319/62500)⟩, ⟨349, false, (15839147003/20000000000)⟩, ⟨134, false, (421059629167/500000000000)⟩, ⟨345, false, (400491/1000000)⟩, ⟨124, false, (431038530117/500000000000)⟩, ⟨245, false, (11809278117/20000000000)⟩, ⟨235, false, (739537/1000000)⟩, ⟨234, false, (610316960453/1000000000000)⟩, ⟨15, false, (153304445247/250000000000)⟩, ⟨14, false, (185763/250000)⟩, ⟨789, true, (93/1000)⟩, ⟨689, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (279/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨145, true, (78940370833/500000000000)⟩, ⟨379, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (599509/1000000)⟩, ⟨349, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨129, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨125, true, (8190721883/20000000000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (599509/1000000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨35, true, (599509/1000000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (3682328717/20000000000)⟩, ⟨24, true, (91884404831/500000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked61 : references state60 [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 12, 13, 14, 15, 17, 18, 19, 22, 24, 25, 26, 31, 43, 44, 47, 60, 61, 62, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105] = some kept61 := by decide +kernel

def steps61 : List Step := [⟨.barycentric ⟨(2,3,4), 6, 4,9, false⟩, [37, 56, 61, 22, 9, 54], ⟨469, true, (196611/1000000)⟩⟩, ⟨.barycentric ⟨(2,6,1), 7, 4,5, false⟩, [29, 44, 4, 26, 11, 49, 1], ⟨457, true, (7501/50000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 0,3, false⟩, [35, 2, 54, 58, 16, 68], ⟨36, true, (243087/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 2,3, false⟩, [35, 33, 9, 59, 14, 8], ⟨236, true, (40499/200000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 2,1, true⟩, [35, 28, 53, 11, 9, 66, 62], ⟨127, true, (9697/40000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 3,1, true⟩, [36, 29, 54, 12, 62, 26], ⟨137, true, (133783/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,2, false⟩, [10, 29, 0, 57, 76, 74, 73], ⟨27, true, (110093/1000000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 4,9, false⟩, [9, 50, 26, 1, 61, 27, 6], ⟨479, true, (120601/500000)⟩⟩]
def state61 : List Endpoint := [⟨479, true, (120601/500000)⟩, ⟨27, true, (110093/1000000)⟩, ⟨137, true, (133783/1000000)⟩, ⟨127, true, (9697/40000)⟩, ⟨236, true, (40499/200000)⟩, ⟨36, true, (243087/1000000)⟩, ⟨457, true, (7501/50000)⟩, ⟨469, true, (196611/1000000)⟩] ++ kept61
theorem checked61 : replayWithCorners facts clauses kept61 steps61 = some state61 := by
  decide +kernel

def steps62 : List Step := [⟨.polynomial 53, [5, 24, 64], ⟨34, true, (89463/200000)⟩⟩, ⟨.polynomial 55, [74, 27, 1], ⟨49, true, (107471/200000)⟩⟩, ⟨.polynomial 1, [6, 71, 66], ⟨234, true, (77699/200000)⟩⟩, ⟨.polynomial 58, [26, 70, 9], ⟨245, true, (187589/500000)⟩⟩, ⟨.polynomial 61, [7, 15, 55], ⟨126, true, (244491/500000)⟩⟩, ⟨.polynomial 2, [69, 65, 13], ⟨345, true, (143437/500000)⟩⟩, ⟨.polynomial 62, [8, 33, 57], ⟨136, true, (173047/500000)⟩⟩, ⟨.polynomial 6, [6, 67, 81, 71, 48], ⟨36, true, (15193/62500)⟩⟩]
def state62 : List Endpoint := [⟨36, true, (15193/62500)⟩, ⟨136, true, (173047/500000)⟩, ⟨345, true, (143437/500000)⟩, ⟨126, true, (244491/500000)⟩, ⟨245, true, (187589/500000)⟩, ⟨234, true, (77699/200000)⟩, ⟨49, true, (107471/200000)⟩, ⟨34, true, (89463/200000)⟩] ++ state61
theorem checked62 : replayWithCorners facts clauses state61 steps62 = some state62 := by
  decide +kernel

def steps63 : List Step := [⟨.polynomial 79, [5, 69, 21, 2, 48], ⟨235, true, (5111/12500)⟩⟩, ⟨.polynomial 85, [6, 2, 22, 73, 49], ⟨236, true, (40511/200000)⟩⟩, ⟨.polynomial 64, [7, 39, 23, 72, 50], ⟨239, true, (382647/1000000)⟩⟩, ⟨.polynomial 65, [7, 75, 80, 5, 56], ⟨456, true, (100883/1000000)⟩⟩, ⟨.polynomial 66, [3, 64, 80, 49, 24], ⟨259, true, (275283/1000000)⟩⟩, ⟨.polynomial 12, [88, 78, 34, 26, 55], ⟨13, true, (295079/1000000)⟩⟩, ⟨.polynomial 13, [0, 66, 86, 75, 60], ⟨139, true, (16959/125000)⟩⟩, ⟨.polynomial 67, [80, 67, 0, 71, 27], ⟨149, true, (6027/50000)⟩⟩]
def state63 : List Endpoint := [⟨149, true, (6027/50000)⟩, ⟨139, true, (16959/125000)⟩, ⟨13, true, (295079/1000000)⟩, ⟨259, true, (275283/1000000)⟩, ⟨456, true, (100883/1000000)⟩, ⟨239, true, (382647/1000000)⟩, ⟨236, true, (40511/200000)⟩, ⟨235, true, (5111/12500)⟩] ++ state62
theorem checked63 : replayWithCorners facts clauses state62 steps63 = some state63 := by
  decide +kernel

def steps64 : List Step := [⟨.polynomial 21, [9, 89, 67, 15, 18, 40, 63], ⟨367, true, (3729/31250)⟩⟩, ⟨.polynomial 22, [16, 84, 32, 93, 90, 8, 60], ⟨37, true, (115027/500000)⟩⟩, ⟨.polynomial 23, [39, 85, 43, 94, 91, 86, 61], ⟨17, true, (50487/250000)⟩⟩, ⟨.polynomial 68, [92, 35, 72, 95, 39, 86, 62], ⟨78, true, (14127/62500)⟩⟩, ⟨.polynomial 24, [93, 7, 20, 96, 18, 87, 63], ⟨79, true, (203203/1000000)⟩⟩, ⟨.polynomial 25, [59, 78, 72, 83, 76, 6, 30], ⟨147, true, (48487/250000)⟩⟩, ⟨.polynomial 26, [100, 10, 96, 91, 98, 86, 66], ⟨46, true, (11123/100000)⟩⟩, ⟨.polynomial 71, [100, 74, 96, 18, 24, 61, 57], ⟨247, true, (132189/1000000)⟩⟩]
def state64 : List Endpoint := [⟨247, true, (132189/1000000)⟩, ⟨46, true, (11123/100000)⟩, ⟨147, true, (48487/250000)⟩, ⟨79, true, (203203/1000000)⟩, ⟨78, true, (14127/62500)⟩, ⟨17, true, (50487/250000)⟩, ⟨37, true, (115027/500000)⟩, ⟨367, true, (3729/31250)⟩] ++ state63
theorem checked64 : replayWithCorners facts clauses state63 steps64 = some state64 := by
  decide +kernel

def kept65 : List Endpoint := [⟨247, true, (132189/1000000)⟩, ⟨46, true, (11123/100000)⟩, ⟨147, true, (48487/250000)⟩, ⟨79, true, (203203/1000000)⟩, ⟨78, true, (14127/62500)⟩, ⟨17, true, (50487/250000)⟩, ⟨37, true, (115027/500000)⟩, ⟨367, true, (3729/31250)⟩, ⟨149, true, (6027/50000)⟩, ⟨139, true, (16959/125000)⟩, ⟨456, true, (100883/1000000)⟩, ⟨239, true, (382647/1000000)⟩, ⟨236, true, (40511/200000)⟩, ⟨36, true, (15193/62500)⟩, ⟨126, true, (244491/500000)⟩, ⟨479, true, (120601/500000)⟩, ⟨27, true, (110093/1000000)⟩, ⟨137, true, (133783/1000000)⟩, ⟨127, true, (9697/40000)⟩, ⟨457, true, (7501/50000)⟩, ⟨26, true, (33809/250000)⟩, ⟨126, false, (697093/1000000)⟩, ⟨146, true, (12319/62500)⟩, ⟨349, false, (15839147003/20000000000)⟩, ⟨134, false, (421059629167/500000000000)⟩, ⟨124, false, (431038530117/500000000000)⟩, ⟨245, false, (11809278117/20000000000)⟩, ⟨234, false, (610316960453/1000000000000)⟩, ⟨15, false, (153304445247/250000000000)⟩, ⟨14, false, (185763/250000)⟩, ⟨789, true, (93/1000)⟩, ⟨689, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (279/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨145, true, (78940370833/500000000000)⟩, ⟨379, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (599509/1000000)⟩, ⟨349, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨257, true, (93/1000)⟩, ⟨125, true, (8190721883/20000000000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (3682328717/20000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked65 : references state64 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 12, 13, 14, 16, 19, 24, 25, 26, 27, 30, 59, 60, 62, 63, 64, 66, 67, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 84, 85, 86, 87, 88, 89, 91, 92, 93, 95, 96, 97, 99, 100, 102] = some kept65 := by decide +kernel

def steps65 : List Step := [⟨.polynomial 30, [8, 7, 9, 37, 43, 33, 24], ⟨679, true, (21741/200000)⟩⟩, ⟨.polynomial 34, [14, 2, 46], ⟨34, true, (223659/500000)⟩⟩, ⟨.polynomial 36, [54, 7, 4], ⟨14, true, (7639/15625)⟩⟩, ⟨.polynomial 80, [7, 6, 33], ⟨89, true, (104447/200000)⟩⟩, ⟨.polynomial 39, [16, 53, 49], ⟨234, true, (77711/200000)⟩⟩, ⟨.polynomial 75, [5, 52, 24], ⟨245, true, (375209/1000000)⟩⟩, ⟨.polynomial 78, [51, 47, 16], ⟨345, true, (286883/1000000)⟩⟩, ⟨.polynomial 43, [52, 14, 44], ⟨347, true, (19083/62500)⟩⟩]
def state65 : List Endpoint := [⟨347, true, (19083/62500)⟩, ⟨345, true, (286883/1000000)⟩, ⟨245, true, (375209/1000000)⟩, ⟨234, true, (77711/200000)⟩, ⟨89, true, (104447/200000)⟩, ⟨14, true, (7639/15625)⟩, ⟨34, true, (223659/500000)⟩, ⟨679, true, (21741/200000)⟩] ++ kept65
theorem checked65 : replayWithCorners facts clauses kept65 steps65 = some state65 := by
  decide +kernel

def steps66 : List Step := [⟨.polynomial 44, [25, 15, 41], ⟨136, true, (346111/1000000)⟩⟩, ⟨.polynomial 51, [4], ⟨123, true, (77711/200000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 2,6, false⟩, [39, 12, 15, 62, 30, 59, 24], ⟨267, true, (30717/200000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,7, true⟩, [38, 56, 60, 23, 27, 17, 63], ⟨67, true, (14561/125000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 3,9, false⟩, [39, 57, 61, 24, 23, 35], ⟨369, false, (492293/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 4,5, false⟩, [40, 58, 62, 25, 7, 6], ⟨456, true, (100889/1000000)⟩⟩, ⟨.barycentric ⟨(2,6,1), 7, 4,5, false⟩, [35, 47, 3, 32, 8, 52, 0], ⟨457, true, (75021/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 2,3, false⟩, [39, 37, 6, 60, 10, 5], ⟨236, true, (101303/500000)⟩⟩]
def state66 : List Endpoint := [⟨236, true, (101303/500000)⟩, ⟨457, true, (75021/500000)⟩, ⟨456, true, (100889/1000000)⟩, ⟨369, false, (492293/1000000)⟩, ⟨67, true, (14561/125000)⟩, ⟨267, true, (30717/200000)⟩, ⟨123, true, (77711/200000)⟩, ⟨136, true, (346111/1000000)⟩] ++ state65
theorem checked66 : replayWithCorners facts clauses state65 steps66 = some state66 := by
  decide +kernel

def steps67 : List Step := [⟨.barycentric ⟨(3,4,9), 7, 3,1, true⟩, [39, 31, 55, 8, 62, 25], ⟨137, true, (133803/1000000)⟩⟩, ⟨.polynomial 81, [5, 20, 16], ⟨69, true, (107099/250000)⟩⟩, ⟨.polynomial 1, [2, 67, 63], ⟨234, true, (194303/500000)⟩⟩, ⟨.polynomial 58, [19, 66, 4], ⟨245, true, (375231/1000000)⟩⟩, ⟨.polynomial 2, [65, 61, 6], ⟨345, true, (286889/1000000)⟩⟩, ⟨.polynomial 62, [4, 28, 54], ⟨136, true, (346131/1000000)⟩⟩, ⟨.polynomial 85, [3, 0, 12, 67, 46], ⟨236, true, (50659/250000)⟩⟩, ⟨.polynomial 65, [3, 68, 72, 2, 50], ⟨456, true, (100893/1000000)⟩⟩]
def state67 : List Endpoint := [⟨456, true, (100893/1000000)⟩, ⟨236, true, (50659/250000)⟩, ⟨136, true, (346131/1000000)⟩, ⟨345, true, (286889/1000000)⟩, ⟨245, true, (375231/1000000)⟩, ⟨234, true, (194303/500000)⟩, ⟨69, true, (107099/250000)⟩, ⟨137, true, (133803/1000000)⟩] ++ state66
theorem checked67 : replayWithCorners facts clauses state66 steps67 = some state67 := by
  decide +kernel

def kept68 : List Endpoint := [⟨456, true, (100893/1000000)⟩, ⟨236, true, (50659/250000)⟩, ⟨136, true, (346131/1000000)⟩, ⟨69, true, (107099/250000)⟩, ⟨137, true, (133803/1000000)⟩, ⟨369, false, (492293/1000000)⟩, ⟨67, true, (14561/125000)⟩, ⟨123, true, (77711/200000)⟩, ⟨89, true, (104447/200000)⟩, ⟨14, true, (7639/15625)⟩, ⟨34, true, (223659/500000)⟩, ⟨46, true, (11123/100000)⟩, ⟨147, true, (48487/250000)⟩, ⟨146, true, (12319/62500)⟩, ⟨349, false, (15839147003/20000000000)⟩, ⟨134, false, (421059629167/500000000000)⟩, ⟨124, false, (431038530117/500000000000)⟩, ⟨245, false, (11809278117/20000000000)⟩, ⟨15, false, (153304445247/250000000000)⟩, ⟨14, false, (185763/250000)⟩, ⟨689, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (279/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (599509/1000000)⟩, ⟨349, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨257, true, (93/1000)⟩, ⟨125, true, (8190721883/20000000000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (3682328717/20000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked68 : references state67 [0, 1, 2, 6, 7, 11, 12, 14, 20, 21, 22, 25, 26, 46, 47, 48, 49, 50, 52, 53, 55, 56, 57, 58, 59, 60, 61, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79] = some kept68 := by decide +kernel

def steps68 : List Step := [⟨.polynomial 12, [41, 34, 9, 7, 16], ⟨13, true, (295223/1000000)⟩⟩, ⟨.polynomial 13, [0, 24, 40, 31, 19], ⟨139, true, (67847/500000)⟩⟩, ⟨.polynomial 21, [4, 42, 24, 12, 6, 13, 21], ⟨367, true, (119337/1000000)⟩⟩, ⟨.polynomial 23, [12, 38, 15, 45, 43, 39, 20], ⟨17, true, (100991/500000)⟩⟩, ⟨.polynomial 82, [24, 14, 12, 37, 7, 36, 18], ⟨68, true, (164161/1000000)⟩⟩, ⟨.polynomial 25, [18, 32, 27, 36, 31, 3, 10], ⟨147, true, (96987/500000)⟩⟩, ⟨.polynomial 36, [46, 2, 0], ⟨14, true, (122239/250000)⟩⟩, ⟨.polynomial 87, [3, 13, 29], ⟨16, true, (41147/100000)⟩⟩]
def state68 : List Endpoint := [⟨16, true, (41147/100000)⟩, ⟨14, true, (122239/250000)⟩, ⟨147, true, (96987/500000)⟩, ⟨68, true, (164161/1000000)⟩, ⟨17, true, (100991/500000)⟩, ⟨367, true, (119337/1000000)⟩, ⟨139, true, (67847/500000)⟩, ⟨13, true, (295223/1000000)⟩] ++ kept68
theorem checked68 : replayWithCorners facts clauses kept68 steps68 = some state68 := by
  decide +kernel

def steps69 : List Step := [⟨.polynomial 39, [9, 45, 41], ⟨234, true, (97159/250000)⟩⟩, ⟨.polynomial 78, [42, 38, 9], ⟨345, true, (286893/1000000)⟩⟩, ⟨.polynomial 44, [14, 7, 32], ⟨136, true, (17307/50000)⟩⟩, ⟨.polynomial 51, [2], ⟨123, true, (97159/250000)⟩⟩, ⟨.polynomial 52, [2], ⟨135, false, (713107/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 2,3, false⟩, [28, 26, 2, 46, 4, 1], ⟨236, true, (101331/500000)⟩⟩]
def state69 : List Endpoint := [⟨236, true, (101331/500000)⟩, ⟨135, false, (713107/1000000)⟩, ⟨123, true, (97159/250000)⟩, ⟨136, true, (17307/50000)⟩, ⟨345, true, (286893/1000000)⟩, ⟨234, true, (97159/250000)⟩] ++ state68
theorem checked69 : replayWithCorners facts clauses state68 steps69 = some state69 := by
  decide +kernel

def factor0 : Polynomial := [(-1,[0, 1]), (1,[0, 2]), ((-93/1000),[])]
def factor1 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor2 : Polynomial := [(1,[5]), (-1,[0]), ((-122239/250000),[])]
def factor3 : Polynomial := [(1,[5, 12]), (-1,[0, 12]), ((-93/1000),[])]
def factor4 : Polynomial := [(1,[2, 11]), (-1,[1, 11]), ((-93/1000),[])]
def factor5 : Polynomial := [(1,[2, 3]), (-1,[1, 3]), ((-97159/250000),[])]
def factor6 : Polynomial := [(-1,[11]), (1,[2, 11]), (1,[3, 10]), (-1,[2, 3]), ((-93/1000),[])]
def factor7 : Polynomial := [((713107/1000000),[]), (-1,[2]), (-1,[3, 4]), (1,[2, 3])]
def factor8 : Polynomial := [(1,[13]), (-1,[2, 13]), (-1,[3, 12]), (1,[2, 3]), ((-347/500),[])]
def factor9 : Polynomial := [(-1,[4, 5]), (1,[2, 5]), (-1,[2]), ((713107/1000000),[])]
def factor10 : Polynomial := [(1,[4, 13]), (1,[5, 12]), (-1,[4, 5]), (-1,[12]), ((-93/1000),[])]
def factor11 : Polynomial := [(1,[2, 7]), (-1,[1, 7]), ((-101331/500000),[])]
def factor12 : Polynomial := [(1,[6, 11]), (-1,[3, 6]), (-1,[11]), (-1,[7, 10]), (1,[7]), (1,[3, 10]), ((-93/1000),[])]
def factor13 : Polynomial := [(1,[7]), (-1,[2, 7]), (-1,[3, 6]), (1,[2, 3]), ((-93/1000),[])]
def factor14 : Polynomial := [(1,[8, 11]), (-1,[3, 8]), (-1,[11]), (-1,[9, 10]), (1,[9]), (1,[3, 10]), ((-279/1000),[])]
def factor15 : Polynomial := [(-1,[6, 9]), (1,[5, 6]), (1,[7, 8]), (-1,[5, 8]), ((-93/1000),[])]
def factor16 : Polynomial := [(-1,[6, 11]), (1,[0, 6]), (1,[7, 10]), (-1,[0, 10]), ((-164161/1000000),[])]
def factor17 : Polynomial := [(1,[9]), (-1,[0]), (-1,[3, 8]), (1,[0, 8]), ((-93/1000),[])]
def factor18 : Polynomial := [(-1,[7]), (1,[1, 7]), (1,[3, 6]), (-1,[1, 3]), ((-93/1000),[])]
def factor19 : Polynomial := [(-1,[4, 9]), (1,[1, 9]), (1,[8]), (-1,[1]), ((-93/1000),[])]
def factor20 : Polynomial := [(-1,[4, 7]), (1,[2, 7]), (1,[6]), (-1,[2]), ((-93/1000),[])]
def factor21 : Polynomial := [(1,[5]),(-1,[3])]
def factor22 : Polynomial := [(1,[0, 2]), (-1,[0, 1]), ((-93/1000),[])]
def factor23 : Polynomial := [(1,[5, 12]), (-1,[0, 12]), ((-93/1000),[])]
def factor24 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor25 : Polynomial := [(1,[4]),(-1,[3])]
namespace CoordinateRelation26
def rel : Relation := Relation.quad (3,8,4,5) [6] false
end CoordinateRelation26
def factor26 : Polynomial := [((551/1000),[]), (-1,[2]), (-1,[3, 4]), (-1,[11]), (1,[2, 11]), (1,[3, 10])]
namespace CoordinateRelation27
def terms : SignedPoly := [(1,[(0,3,1)]),(-1,[(0,5,1)])]
end CoordinateRelation27
def factor27 : Polynomial := [(1,[2, 5]), (-1,[0, 2]), (-1,[4, 5]), (1,[0, 4])]
def factor28 : Polynomial := [(1,[8, 11]), (-1,[7, 8]), (-1,[6, 11]), (-1,[9, 10]), (1,[6, 9]), (1,[7, 10]), ((-93/1000),[])]
def factor29 : Polynomial := [(-1,[6, 11]), (1,[2, 11]), (1,[7, 10]), (-1,[2, 7]), ((-93/1000),[])]
def factor30 : Polynomial := [(1,[5, 6]), (-1,[0, 6]), ((-41147/100000),[])]
namespace CoordinateRelation31
def rel : Relation := Relation.quad (3,8,4,7) [6] false
end CoordinateRelation31
def factor31 : Polynomial := [(1,[9]), (-1,[2, 9]), (-1,[3, 8]), (-1,[11]), (1,[2, 11]), (1,[3, 10]), ((-449/1000),[])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13, factor14, factor15, factor16, factor17, factor18, factor19, factor20, factor21, factor22, factor23, factor24, factor25, factor26, factor27, factor28, factor29, factor30, factor31]
theorem coordinateFactors_hold (p : UpperPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state69, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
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
  · have he := hb (⟨14, true, (122239/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,1) true hs (by decide) (by decide +kernel)
    change (((122239/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,1)) at he
    rw [← hsg] at he
    unfold factor2
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨19, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,9)) at he
    rw [← hsg] at he
    unfold factor3
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨238, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,8) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,8)) at he
    rw [← hsg] at he
    unfold factor4
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨234, true, (97159/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,4) true hs (by decide) (by decide +kernel)
    change (((97159/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,4)) at he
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
  · have he := hb (⟨345, true, (286893/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,5) true hs (by decide) (by decide +kernel)
    change (((286893/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,5)) at he
    rw [← hsg] at he
    unfold factor7
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨349, true, (347/500)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,9) true hs (by decide) (by decide +kernel)
    change (((347/500):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,9)) at he
    rw [← hsg] at he
    unfold factor8
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨135, false, (713107/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,5,1) true hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (3,5,1)) ≤ (((713107/1000000):ℚ):ℝ) at he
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
  · have he := hb (⟨236, true, (101331/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,6) true hs (by decide) (by decide +kernel)
    change (((101331/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,6)) at he
    rw [← hsg] at he
    unfold factor11
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨468, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,6,8) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,6,8)) at he
    rw [← hsg] at he
    unfold factor12
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨346, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,6)) at he
    rw [← hsg] at he
    unfold factor13
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨478, true, (279/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,7,8) true hs (by decide) (by decide +kernel)
    change (((279/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,7,8)) at he
    rw [← hsg] at he
    unfold factor14
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨167, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (1,6,7) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (1,6,7)) at he
    rw [← hsg] at he
    unfold factor15
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨68, true, (164161/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,6,8) false hs (by decide) (by decide +kernel)
    change (((164161/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,6,8)) at he
    rw [← hsg] at he
    unfold factor16
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨47, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,7)) at he
    rw [← hsg] at he
    unfold factor17
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨246, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,6) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,6)) at he
    rw [← hsg] at he
    unfold factor18
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨257, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,5,7) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,5,7)) at he
    rw [← hsg] at he
    unfold factor19
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨356, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,5,6) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,5,6)) at he
    rw [← hsg] at he
    unfold factor20
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.1
    unfold factor21
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.projected_budgets.2.t2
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
  · have hr := quad_cost_clause p.domain hs (3,8,4,5) [6] false (by decide +kernel)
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
  · have hr := signed_clause hs CoordinateRelation27.terms (by simpa [CoordinateRelation27.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.2.2) (by decide +kernel)
    have hrel := nonneg_of_index_clause (p := CoordinateRelation27.terms) hs (by decide +kernel) hr
    unfold factor27
    norm_num [CoordinateRelation27.terms,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]
  · have he := hb (⟨678, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (6,7,8) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (6,7,8)) at he
    rw [← hsg] at he
    unfold factor28
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨368, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,6,8) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,6,8)) at he
    rw [← hsg] at he
    unfold factor29
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨16, true, (41147/100000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,6) false hs (by decide) (by decide +kernel)
    change (((41147/100000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,6)) at he
    rw [← hsg] at he
    unfold factor30
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have hr := quad_cost_clause p.domain hs (3,8,4,7) [6] false (by decide +kernel)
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

def terminalBox : Box := [((69379/500000),(337281/1000000)), ((130593/1000000),(146911/500000)), ((163837/250000),(390113/500000)), ((163837/250000),(376787/500000)), ((163837/250000),(376787/500000)), ((163837/250000),(850889/1000000)), ((733889/1000000),(820693/1000000)), ((47763/125000),(100511/200000)), ((7128/15625),(556343/1000000)), ((114143/250000),(284387/500000)), ((847097/1000000),1), ((69379/500000),(273447/1000000)), ((130593/1000000),(204621/1000000)), ((420119/500000),1)]

def box0 : Box := [((62877/500000),(378387/1000000)), ((62703/500000),(24611/62500)), ((599509/1000000),(108087/125000)), ((599509/1000000),(825269/1000000)), ((599509/1000000),(825269/1000000)), ((61471/100000),(867343/1000000)), ((335559/500000),(872461/1000000)), ((247301/1000000),(155643/250000)), ((99323/250000),(308691/500000)), ((49591/125000),(82807/125000)), ((386623/500000),1), ((31449/250000),(404253/1000000)), ((62703/500000),(129549/500000)), ((188577/250000),1)]
def cutGroup0 : List Cut := [⟨0,0,true,(62877/500000)⟩, ⟨1,1,true,(62703/500000)⟩, ⟨2,0,false,(378387/1000000)⟩, ⟨2,5,true,(61471/100000)⟩, ⟨3,12,true,(62703/500000)⟩, ⟨4,11,true,(31449/250000)⟩, ⟨5,1,false,(24611/62500)⟩, ⟨6,10,true,(386623/500000)⟩]
theorem cutCheck0 : refineBox coordinateFactors Stage0.terminalBox cutGroup0 = some box0 := by
  decide +kernel

def box1 : Box := [((62877/500000),(378387/1000000)), ((62703/500000),(24611/62500)), ((599509/1000000),(108087/125000)), ((309541/500000),(825269/1000000)), ((599509/1000000),(784309/1000000)), ((61471/100000),(858857/1000000)), ((335559/500000),(867043/1000000)), ((27413/100000),(155643/250000)), ((99323/250000),(308691/500000)), ((49591/125000),(82807/125000)), ((386623/500000),1), ((31449/250000),(404253/1000000)), ((62703/500000),(243857/1000000)), ((794891/1000000),1)]
def cutGroup1 : List Cut := [⟨7,4,false,(157799/200000)⟩, ⟨8,3,true,(309541/500000)⟩, ⟨8,12,false,(243857/1000000)⟩, ⟨9,4,false,(784309/1000000)⟩, ⟨10,5,false,(858857/1000000)⟩, ⟨10,13,true,(794891/1000000)⟩, ⟨11,7,true,(27413/100000)⟩, ⟨12,6,false,(867043/1000000)⟩]
theorem cutCheck1 : refineBox coordinateFactors box0 cutGroup1 = some box1 := by
  decide +kernel

def box2 : Box := [((62877/500000),(378387/1000000)), ((62703/500000),(24611/62500)), ((599509/1000000),(108087/125000)), ((309541/500000),(825269/1000000)), ((599509/1000000),(784309/1000000)), ((61471/100000),(858857/1000000)), ((335559/500000),(427039/500000)), ((289943/1000000),(290621/500000)), ((415039/1000000),(601129/1000000)), ((414749/1000000),(128011/200000)), ((386623/500000),1), ((31449/250000),(362359/1000000)), ((62703/500000),(243857/1000000)), ((794891/1000000),1)]
def cutGroup2 : List Cut := [⟨13,6,false,(427039/500000)⟩, ⟨14,8,false,(601129/1000000)⟩, ⟨14,11,false,(362359/1000000)⟩, ⟨15,9,false,(128011/200000)⟩, ⟨16,7,true,(289943/1000000)⟩, ⟨17,9,true,(414749/1000000)⟩, ⟨18,7,false,(290621/500000)⟩, ⟨19,8,true,(415039/1000000)⟩]
theorem cutCheck2 : refineBox coordinateFactors box1 cutGroup2 = some box2 := by
  decide +kernel

def box3 : Box := [((31449/250000),(378387/1000000)), ((25373/200000),(24611/62500)), ((599509/1000000),(414069/500000)), ((309541/500000),(784309/1000000)), ((309541/500000),(784309/1000000)), ((309541/500000),(858857/1000000)), ((692509/1000000),(427039/500000)), ((289943/1000000),(290621/500000)), ((415039/1000000),(601129/1000000)), ((414749/1000000),(128011/200000)), ((386623/500000),1), ((31449/250000),(362359/1000000)), ((25373/200000),(243857/1000000)), ((794891/1000000),1)]
def cutGroup3 : List Cut := [⟨20,6,true,(692509/1000000)⟩, ⟨21,5,true,(309541/500000)⟩, ⟨22,0,true,(31449/250000)⟩, ⟨23,12,true,(25373/200000)⟩, ⟨24,1,true,(25373/200000)⟩, ⟨25,3,false,(784309/1000000)⟩, ⟨25,4,true,(309541/500000)⟩, ⟨26,2,false,(414069/500000)⟩]
theorem cutCheck3 : refineBox coordinateFactors box2 cutGroup3 = some box3 := by
  decide +kernel

def box4 : Box := [((26523/200000),(369901/1000000)), ((16007/125000),(2661/8000)), ((309541/500000),(414069/500000)), ((309541/500000),(784309/1000000)), ((309541/500000),(784309/1000000)), ((621571/1000000),(858857/1000000)), ((692509/1000000),(427039/500000)), ((289943/1000000),(290621/500000)), ((415039/1000000),(601129/1000000)), ((414749/1000000),(128011/200000)), ((386623/500000),1), ((132841/1000000),(362359/1000000)), ((16007/125000),(243857/1000000)), ((794891/1000000),1)]
def cutGroup4 : List Cut := [⟨27,2,true,(309541/500000)⟩, ⟨0,0,true,(26523/200000)⟩, ⟨1,1,true,(16007/125000)⟩, ⟨2,0,false,(369901/1000000)⟩, ⟨2,5,true,(621571/1000000)⟩, ⟨3,12,true,(16007/125000)⟩, ⟨4,11,true,(132841/1000000)⟩, ⟨5,1,false,(2661/8000)⟩]
theorem cutCheck4 : refineBox coordinateFactors box3 cutGroup4 = some box4 := by
  decide +kernel

def box5 : Box := [((26523/200000),(369901/1000000)), ((16007/125000),(2661/8000)), ((623569/1000000),(414069/500000)), ((640889/1000000),(784309/1000000)), ((309541/500000),(767621/1000000)), ((621571/1000000),(854589/1000000)), ((692509/1000000),(427039/500000)), ((289943/1000000),(290621/500000)), ((415039/1000000),(601129/1000000)), ((414749/1000000),(128011/200000)), ((402951/500000),1), ((132841/1000000),(362359/1000000)), ((16007/125000),(218667/1000000)), ((81121/100000),1)]
def cutGroup5 : List Cut := [⟨5,2,true,(623569/1000000)⟩, ⟨6,10,true,(402951/500000)⟩, ⟨7,4,false,(3841/5000)⟩, ⟨8,3,true,(640889/1000000)⟩, ⟨8,12,false,(218667/1000000)⟩, ⟨8,13,true,(81121/100000)⟩, ⟨9,4,false,(767621/1000000)⟩, ⟨10,5,false,(854589/1000000)⟩]
theorem cutCheck5 : refineBox coordinateFactors box4 cutGroup5 = some box5 := by
  decide +kernel

def box6 : Box := [((26523/200000),(369901/1000000)), ((16007/125000),(2661/8000)), ((623569/1000000),(414069/500000)), ((640889/1000000),(784309/1000000)), ((309541/500000),(767621/1000000)), ((621571/1000000),(854589/1000000)), ((692509/1000000),(167779/200000)), ((327961/1000000),(266369/500000)), ((217711/500000),(571737/1000000)), ((54571/125000),(152123/250000)), ((402951/500000),1), ((132841/1000000),(61471/200000)), ((16007/125000),(218667/1000000)), ((81121/100000),1)]
def cutGroup6 : List Cut := [⟨13,6,false,(167779/200000)⟩, ⟨14,8,false,(571737/1000000)⟩, ⟨14,11,false,(61471/200000)⟩, ⟨28,7,true,(327961/1000000)⟩, ⟨15,9,false,(152123/250000)⟩, ⟨17,9,true,(54571/125000)⟩, ⟨18,7,false,(266369/500000)⟩, ⟨19,8,true,(217711/500000)⟩]
theorem cutCheck6 : refineBox coordinateFactors box5 cutGroup6 = some box6 := by
  decide +kernel

def box7 : Box := [((132841/1000000),(369901/1000000)), ((128853/1000000),(2661/8000)), ((623569/1000000),(200027/250000)), ((640889/1000000),(767621/1000000)), ((640889/1000000),(767621/1000000)), ((640889/1000000),(854589/1000000)), ((357089/500000),(167779/200000)), ((327961/1000000),(266369/500000)), ((217711/500000),(571737/1000000)), ((54571/125000),(152123/250000)), ((402951/500000),1), ((132841/1000000),(61471/200000)), ((128853/1000000),(218667/1000000)), ((81121/100000),1)]
def cutGroup7 : List Cut := [⟨20,6,true,(357089/500000)⟩, ⟨21,5,true,(640889/1000000)⟩, ⟨22,0,true,(132841/1000000)⟩, ⟨23,12,true,(128853/1000000)⟩, ⟨24,1,true,(128853/1000000)⟩, ⟨25,3,false,(767621/1000000)⟩, ⟨25,4,true,(640889/1000000)⟩, ⟨26,2,false,(200027/250000)⟩]
theorem cutCheck7 : refineBox coordinateFactors box6 cutGroup7 = some box7 := by
  decide +kernel

def box8 : Box := [((69273/500000),(365633/1000000)), ((3247/25000),(146911/500000)), ((640889/1000000),(200027/250000)), ((640889/1000000),(767621/1000000)), ((640889/1000000),(767621/1000000)), ((640889/1000000),(854589/1000000)), ((357089/500000),(167779/200000)), ((327961/1000000),(266369/500000)), ((217711/500000),(571737/1000000)), ((54571/125000),(152123/250000)), ((206739/250000),1), ((69379/500000),(61471/200000)), ((3247/25000),(218667/1000000)), ((81121/100000),1)]
def cutGroup8 : List Cut := [⟨27,2,true,(640889/1000000)⟩, ⟨0,0,true,(69273/500000)⟩, ⟨1,1,true,(3247/25000)⟩, ⟨2,0,false,(365633/1000000)⟩, ⟨3,12,true,(3247/25000)⟩, ⟨4,11,true,(69379/500000)⟩, ⟨5,1,false,(146911/500000)⟩, ⟨6,10,true,(206739/250000)⟩]
theorem cutCheck8 : refineBox coordinateFactors box7 cutGroup8 = some box8 := by
  decide +kernel

def box9 : Box := [((69273/500000),(360399/1000000)), ((3247/25000),(146911/500000)), ((640889/1000000),(200027/250000)), ((163837/250000),(767621/1000000)), ((640889/1000000),(376787/500000)), ((640889/1000000),(850889/1000000)), ((357089/500000),(820693/1000000)), ((327961/1000000),(266369/500000)), ((217711/500000),(571737/1000000)), ((54571/125000),(152123/250000)), ((834547/1000000),1), ((69379/500000),(61471/200000)), ((3247/25000),(204621/1000000)), ((420119/500000),1)]
def cutGroup9 : List Cut := [⟨7,4,false,(376787/500000)⟩, ⟨8,3,true,(163837/250000)⟩, ⟨8,12,false,(204621/1000000)⟩, ⟨8,13,true,(420119/500000)⟩, ⟨10,5,false,(850889/1000000)⟩, ⟨29,10,true,(834547/1000000)⟩, ⟨30,0,false,(360399/1000000)⟩, ⟨13,6,false,(820693/1000000)⟩]
theorem cutCheck9 : refineBox coordinateFactors box8 cutGroup9 = some box9 := by
  decide +kernel

def box10 : Box := [((69273/500000),(337281/1000000)), ((3247/25000),(146911/500000)), ((640889/1000000),(200027/250000)), ((163837/250000),(767621/1000000)), ((640889/1000000),(376787/500000)), ((640889/1000000),(850889/1000000)), ((357089/500000),(820693/1000000)), ((47763/125000),(100511/200000)), ((7128/15625),(556343/1000000)), ((114143/250000),(284387/500000)), ((834547/1000000),1), ((69379/500000),(273447/1000000)), ((3247/25000),(204621/1000000)), ((420119/500000),1)]
def cutGroup10 : List Cut := [⟨14,8,false,(556343/1000000)⟩, ⟨14,11,false,(273447/1000000)⟩, ⟨28,7,true,(47763/125000)⟩, ⟨15,9,false,(284387/500000)⟩, ⟨17,0,false,(337281/1000000)⟩, ⟨17,9,true,(114143/250000)⟩, ⟨18,7,false,(100511/200000)⟩, ⟨19,8,true,(7128/15625)⟩]
theorem cutCheck10 : refineBox coordinateFactors box9 cutGroup10 = some box10 := by
  decide +kernel

def box11 : Box := [((69379/500000),(337281/1000000)), ((130593/1000000),(146911/500000)), ((640889/1000000),(390113/500000)), ((163837/250000),(376787/500000)), ((163837/250000),(376787/500000)), ((163837/250000),(850889/1000000)), ((733889/1000000),(820693/1000000)), ((47763/125000),(100511/200000)), ((7128/15625),(556343/1000000)), ((114143/250000),(284387/500000)), ((834547/1000000),1), ((69379/500000),(273447/1000000)), ((130593/1000000),(204621/1000000)), ((420119/500000),1)]
def cutGroup11 : List Cut := [⟨20,6,true,(733889/1000000)⟩, ⟨21,5,true,(163837/250000)⟩, ⟨22,0,true,(69379/500000)⟩, ⟨23,12,true,(130593/1000000)⟩, ⟨24,1,true,(130593/1000000)⟩, ⟨25,3,false,(376787/500000)⟩, ⟨25,4,true,(163837/250000)⟩, ⟨26,2,false,(390113/500000)⟩]
theorem cutCheck11 : refineBox coordinateFactors box10 cutGroup11 = some box11 := by
  decide +kernel

def cutGroup12 : List Cut := [⟨26,10,true,(168151/200000)⟩, ⟨31,10,true,(847097/1000000)⟩, ⟨27,2,true,(163837/250000)⟩]
theorem cutCheck12 : refineBox coordinateFactors box11 cutGroup12 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : UpperPlacement a h b c e f X) (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state69, e.Holds (areaVars W)) :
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
  exact hbox

theorem phaseOne_box (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 3 7)
    (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds false (Bracket.eval W (0,5,7)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAEQ : OrientHolds true (Bracket.eval W (0,4,7)))
    (hBEP : OrientHolds false (Bracket.eval W (2,4,6)))
    (hBFQ : OrientHolds false (Bracket.eval W (2,5,7)))
    (hCFP : OrientHolds false (Bracket.eval W (3,5,6)))
    (hCQS : OrientHolds true (Bracket.eval W (3,7,9))) : terminalBox.Holds (coords a h b c e f X) := by
  have hs := signs_hold p hc hbox hAFP hAFQ hAEP hAEQ hBEP hBFQ hCFP hCQS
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
  have hkept22 := retain_endpoints hstate21 retainChecked22
  have hstate22 := replayWithCorners_sound hs hx hr hkept22 checked22
  have hstate23 := replayWithCorners_sound hs hx hr hstate22 checked23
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
  have hkept44 := retain_endpoints hstate43 retainChecked44
  have hstate44 := replayWithCorners_sound hs hx hr hkept44 checked44
  have hstate45 := replayWithCorners_sound hs hx hr hstate44 checked45
  have hstate46 := replayWithCorners_sound hs hx hr hstate45 checked46
  have hstate47 := replayWithCorners_sound hs hx hr hstate46 checked47
  have hstate48 := replayWithCorners_sound hs hx hr hstate47 checked48
  have hkept49 := retain_endpoints hstate48 retainChecked49
  have hstate49 := replayWithCorners_sound hs hx hr hkept49 checked49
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
  have hkept61 := retain_endpoints hstate60 retainChecked61
  have hstate61 := replayWithCorners_sound hs hx hr hkept61 checked61
  have hstate62 := replayWithCorners_sound hs hx hr hstate61 checked62
  have hstate63 := replayWithCorners_sound hs hx hr hstate62 checked63
  have hstate64 := replayWithCorners_sound hs hx hr hstate63 checked64
  have hkept65 := retain_endpoints hstate64 retainChecked65
  have hstate65 := replayWithCorners_sound hs hx hr hkept65 checked65
  have hstate66 := replayWithCorners_sound hs hx hr hstate65 checked66
  have hstate67 := replayWithCorners_sound hs hx hr hstate66 checked67
  have hkept68 := retain_endpoints hstate67 retainChecked68
  have hstate68 := replayWithCorners_sound hs hx hr hkept68 checked68
  have hstate69 := replayWithCorners_sound hs hx hr hstate68 checked69
  exact coordinate_bounds p hbox hs hstate69


end Stage1

namespace Stage2

def facts : List SFact := [Bracket.fact (1,8,7) false, Bracket.fact (8,9,6) false, Bracket.fact (8,9,7) true, Bracket.fact (1,6,8) false, Bracket.fact (5,7,8) true, Bracket.fact (5,6,8) true, Bracket.fact (4,7,9) false, Bracket.fact (4,6,9) false, Bracket.fact (3,6,9) true, Bracket.fact (3,5,7) true, Bracket.fact (2,7,9) true, Bracket.fact (2,7,8) false, Bracket.fact (2,6,9) true, Bracket.fact (2,6,8) false, Bracket.fact (2,1,7) false, Bracket.fact (2,1,6) false, Bracket.fact (2,5,6) false, Bracket.fact (2,4,7) true, Bracket.fact (0,7,9) true, Bracket.fact (0,6,9) true, Bracket.fact (0,3,7) true, Bracket.fact (0,3,6) true, Bracket.fact (0,5,6) false, Bracket.fact (0,5,7) false, Bracket.fact (0,4,6) false, Bracket.fact (0,4,7) true, Bracket.fact (2,4,6) false, Bracket.fact (2,5,7) false, Bracket.fact (3,5,6) false, Bracket.fact (3,7,9) true] ++ base

theorem signs_hold (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 3 7)
    (hbox : Stage1.terminalBox.Holds (coords a h b c e f X))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds false (Bracket.eval W (0,5,7)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAEQ : OrientHolds true (Bracket.eval W (0,4,7)))
    (hBEP : OrientHolds false (Bracket.eval W (2,4,6)))
    (hBFQ : OrientHolds false (Bracket.eval W (2,5,7)))
    (hCFP : OrientHolds false (Bracket.eval W (3,5,6)))
    (hCQS : OrientHolds true (Bracket.eval W (3,7,9))) : AllHold (SFact.Holds W) facts := by
  have hP := p.upper_in_radial_octagon 0 p.upperP
  have hQ := p.upper_in_radial_octagon 1 p.upperQ
  let tb0 := Bracket.fact (0,5,6) false :: Bracket.fact (0,5,7) false :: Bracket.fact (0,4,6) false :: Bracket.fact (0,4,7) true :: Bracket.fact (2,4,6) false :: Bracket.fact (2,5,7) false :: Bracket.fact (3,5,6) false :: Bracket.fact (3,7,9) true :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) false hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,7) false hAFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,6) false hAEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,7) true hAEQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,4,6) false hBEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,5,7) false hBFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,5,6) false hCFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,7,9) true hCQS, base_holds p hc⟩⟩⟩⟩⟩⟩⟩⟩
  have hf0 : SFact.Holds W (Bracket.fact (0,3,6) true) := by
    apply Bracket.fact_intro (0,3,6) true
    have hl := p.domain.abs_clearance (a := 0) (b := 3) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 3 6 false
            [(-1,[2, 7]), (1,[0, 2]), (-1,[0, 6])] ((-26130928427/100000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb1 := (Bracket.fact (0,3,6) true) :: tb0
  have ht1 : AllHold (SFact.Holds W) tb1 :=
    List.forall_mem_cons.mpr ⟨hf0,ht0⟩
  have hf1 : SFact.Holds W (Bracket.fact (0,3,7) true) := by
    apply Bracket.fact_intro (0,3,7) true
    have hl := p.domain.abs_clearance (a := 0) (b := 3) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 3 7 false
            [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((-11602100611/50000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb2 := (Bracket.fact (0,3,7) true) :: tb1
  have ht2 : AllHold (SFact.Holds W) tb2 :=
    List.forall_mem_cons.mpr ⟨hf1,ht1⟩
  have hf2 : SFact.Holds W (Bracket.fact (0,6,9) true) := by
    apply Bracket.fact_intro (0,6,9) true
    have hl := p.domain.abs_clearance (a := 0) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 6 9 false
            [(-1,[6, 13]), (1,[0, 6]), (1,[7, 12]), (-1,[0, 12])] ((-335296078619/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb3 := (Bracket.fact (0,6,9) true) :: tb2
  have ht3 : AllHold (SFact.Holds W) tb3 :=
    List.forall_mem_cons.mpr ⟨hf2,ht2⟩
  have hf3 : SFact.Holds W (Bracket.fact (0,7,9) true) := by
    apply Bracket.fact_intro (0,7,9) true
    have hl := p.domain.abs_clearance (a := 0) (b := 7) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 7 9 false
            [(-1,[8, 13]), (1,[0, 8]), (1,[9, 12]), (-1,[0, 12])] ((-182076630591/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb4 := (Bracket.fact (0,7,9) true) :: tb3
  have ht4 : AllHold (SFact.Holds W) tb4 :=
    List.forall_mem_cons.mpr ⟨hf3,ht3⟩
  have hf4 : SFact.Holds W (Bracket.fact (2,4,7) true) := by
    apply Bracket.fact_intro (2,4,7) true
    have hl := p.domain.abs_clearance (a := 2) (b := 4) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 4 7 false
            [(-1,[9]), (1,[1, 9]), (1,[3, 8]), (-1,[1, 3])] ((-1189261911/15625000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb5 := (Bracket.fact (2,4,7) true) :: tb4
  have ht5 : AllHold (SFact.Holds W) tb5 :=
    List.forall_mem_cons.mpr ⟨hf4,ht4⟩
  have hf5 : SFact.Holds W (Bracket.fact (2,5,6) false) := by
    apply Bracket.fact_intro (2,5,6) false
    have hl := p.domain.abs_clearance (a := 2) (b := 5) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 5 6 true
            [(1,[4, 7]), (-1,[1, 7]), (-1,[6]), (1,[1])] ((-5225408341/25000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb6 := (Bracket.fact (2,5,6) false) :: tb5
  have ht6 : AllHold (SFact.Holds W) tb6 :=
    List.forall_mem_cons.mpr ⟨hf5,ht5⟩
  have hf6 : SFact.Holds W (Bracket.fact (2,1,6) false) := by
    apply Bracket.fact_intro (2,1,6) false
    have hl := p.domain.abs_clearance (a := 2) (b := 1) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 1 6 true
            [(-1,[1, 7]), (-1,[5, 6]), (1,[1, 5])] ((-100166897451/250000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb7 := (Bracket.fact (2,1,6) false) :: tb6
  have ht7 : AllHold (SFact.Holds W) tb7 :=
    List.forall_mem_cons.mpr ⟨hf6,ht6⟩
  have hf7 : SFact.Holds W (Bracket.fact (2,1,7) false) := by
    apply Bracket.fact_intro (2,1,7) false
    have hl := p.domain.abs_clearance (a := 2) (b := 1) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 1 7 true
            [(-1,[1, 9]), (-1,[5, 8]), (1,[1, 5])] ((-15034984559/62500000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 6 8 true
            [(1,[6, 11]), (-1,[1, 11]), (-1,[7, 10]), (1,[1, 7])] ((-67337296263/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb9 := (Bracket.fact (2,6,8) false) :: tb8
  have ht9 : AllHold (SFact.Holds W) tb9 :=
    List.forall_mem_cons.mpr ⟨hf8,ht8⟩
  have hf9 : SFact.Holds W (Bracket.fact (2,6,9) true) := by
    apply Bracket.fact_intro (2,6,9) true
    have hl := p.domain.abs_clearance (a := 2) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 6 9 false
            [(-1,[6, 13]), (1,[1, 13]), (1,[7, 12]), (-1,[1, 7])] ((-8076901497/20000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb10 := (Bracket.fact (2,6,9) true) :: tb9
  have ht10 : AllHold (SFact.Holds W) tb10 :=
    List.forall_mem_cons.mpr ⟨hf9,ht9⟩
  have hf10 : SFact.Holds W (Bracket.fact (2,7,8) false) := by
    apply Bracket.fact_intro (2,7,8) false
    have hl := p.domain.abs_clearance (a := 2) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 7 8 true
            [(1,[8, 11]), (-1,[1, 11]), (-1,[9, 10]), (1,[1, 9])] ((-180824293413/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb11 := (Bracket.fact (2,7,8) false) :: tb10
  have ht11 : AllHold (SFact.Holds W) tb11 :=
    List.forall_mem_cons.mpr ⟨hf10,ht10⟩
  have hf11 : SFact.Holds W (Bracket.fact (2,7,9) true) := by
    apply Bracket.fact_intro (2,7,9) true
    have hl := p.domain.abs_clearance (a := 2) (b := 7) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 7 9 false
            [(-1,[8, 13]), (1,[1, 13]), (1,[9, 12]), (-1,[1, 9])] ((-22144515379/125000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb12 := (Bracket.fact (2,7,9) true) :: tb11
  have ht12 : AllHold (SFact.Holds W) tb12 :=
    List.forall_mem_cons.mpr ⟨hf11,ht11⟩
  have hf12 : SFact.Holds W (Bracket.fact (3,5,7) true) := by
    apply Bracket.fact_intro (3,5,7) true
    have hl := p.domain.abs_clearance (a := 3) (b := 5) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 3 5 7 false
            [(-1,[4, 9]), (1,[2, 9]), (1,[8]), (-1,[2])] ((-19801/200000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb13 := (Bracket.fact (3,5,7) true) :: tb12
  have ht13 : AllHold (SFact.Holds W) tb13 :=
    List.forall_mem_cons.mpr ⟨hf12,ht12⟩
  have hf13 : SFact.Holds W (Bracket.fact (3,6,9) true) := by
    apply Bracket.fact_intro (3,6,9) true
    have hl := p.domain.abs_clearance (a := 3) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 3 6 9 false
            [(-1,[6, 13]), (1,[2, 13]), (1,[7, 12]), (-1,[2, 7])] ((-4340099323/25000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb14 := (Bracket.fact (3,6,9) true) :: tb13
  have ht14 : AllHold (SFact.Holds W) tb14 :=
    List.forall_mem_cons.mpr ⟨hf13,ht13⟩
  have hf14 : SFact.Holds W (Bracket.fact (4,6,9) false) := by
    apply Bracket.fact_intro (4,6,9) false
    have hl := p.domain.abs_clearance (a := 4) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 4 6 9 true
            [(1,[6, 13]), (-1,[3, 6]), (-1,[13]), (-1,[7, 12]), (1,[7]), (1,[3, 12])] ((-154680414777/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb15 := (Bracket.fact (4,6,9) false) :: tb14
  have ht15 : AllHold (SFact.Holds W) tb15 :=
    List.forall_mem_cons.mpr ⟨hf14,ht14⟩
  have hf15 : SFact.Holds W (Bracket.fact (4,7,9) false) := by
    apply Bracket.fact_intro (4,7,9) false
    have hl := p.domain.abs_clearance (a := 4) (b := 7) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 4 7 9 true
            [(1,[8, 13]), (-1,[3, 8]), (-1,[13]), (-1,[9, 12]), (1,[9]), (1,[3, 12])] ((-37721721069/250000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb16 := (Bracket.fact (4,7,9) false) :: tb15
  have ht16 : AllHold (SFact.Holds W) tb16 :=
    List.forall_mem_cons.mpr ⟨hf15,ht15⟩
  have hf16 : SFact.Holds W (Bracket.fact (5,6,8) true) := by
    apply Bracket.fact_intro (5,6,8) true
    have hl := p.domain.abs_clearance (a := 5) (b := 6) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 5 6 8 false
            [(-1,[6, 11]), (1,[6]), (1,[4, 11]), (1,[7, 10]), (-1,[4, 7]), (-1,[10])] ((9403495437/200000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb17 := (Bracket.fact (5,6,8) true) :: tb16
  have ht17 : AllHold (SFact.Holds W) tb17 :=
    List.forall_mem_cons.mpr ⟨hf16,ht16⟩
  have hf17 : SFact.Holds W (Bracket.fact (5,7,8) true) := by
    apply Bracket.fact_intro (5,7,8) true
    have hl := p.domain.abs_clearance (a := 5) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 5 7 8 false
            [(-1,[8, 11]), (1,[8]), (1,[4, 11]), (1,[9, 10]), (-1,[4, 9]), (-1,[10])] ((-154619534039/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb18 := (Bracket.fact (5,7,8) true) :: tb17
  have ht18 : AllHold (SFact.Holds W) tb18 :=
    List.forall_mem_cons.mpr ⟨hf17,ht17⟩
  have hf18 : SFact.Holds W (Bracket.fact (1,6,8) false) := by
    apply Bracket.fact_intro (1,6,8) false
    have hl := p.domain.abs_clearance (a := 1) (b := 6) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 1 6 8 true
            [(1,[6, 11]), (-1,[5, 6]), (-1,[7, 10]), (1,[5, 10])] ((22503334031/500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb19 := (Bracket.fact (1,6,8) false) :: tb18
  have ht19 : AllHold (SFact.Holds W) tb19 :=
    List.forall_mem_cons.mpr ⟨hf18,ht18⟩
  have hf19 : SFact.Holds W (Bracket.fact (8,9,7) true) := by
    apply Bracket.fact_intro (8,9,7) true
    exact p.entry_cap_outside (k := 3) hc hP hQ
      (p.interior 2).2.1 (p.interior 3).2.2.2 (by decide) (by decide)
  let tb20 := (Bracket.fact (8,9,7) true) :: tb19
  have ht20 : AllHold (SFact.Holds W) tb20 :=
    List.forall_mem_cons.mpr ⟨hf19,ht19⟩
  have hf20 : SFact.Holds W (Bracket.fact (8,9,6) false) := by
    apply Bracket.fact_intro (8,9,6) false
    change sarea (W 8) (W 9) (W 6) < 0
    by_contra! hn
    have hne := p.actual_noncollinear 8 9 6 (by decide) (by decide) (by decide)
    have hp : OrientHolds true (Bracket.eval W (8,9,6)) :=
      lt_of_le_of_ne hn hne.symm
    let ts := (Bracket.fact (8,9,6) true) :: tb20
    have hts : AllHold (SFact.Holds W) ts :=
      List.forall_mem_cons.mpr ⟨Bracket.fact_intro (8,9,6) true hp,ht20⟩
    have hl := p.domain.triangle_checked (t := (3,8,9)) (sg := true) (ps := [7, 6]) hts (by decide +kernel)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 3 8 9 true
          [(1,[10, 13]), (-1,[2, 13]), (-1,[11, 12]), (1,[2, 11])] ((97628936097/200000000000))
          (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
          (by decide +kernel) (by decide +kernel) hbox
    norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,sgArea,quadArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hl hu
    nlinarith only [hl,hu]
  let tb21 := (Bracket.fact (8,9,6) false) :: tb20
  have ht21 : AllHold (SFact.Holds W) tb21 :=
    List.forall_mem_cons.mpr ⟨hf20,ht20⟩
  have hf21 : SFact.Holds W (Bracket.fact (1,8,7) false) := by
    apply Bracket.fact_intro (1,8,7) false
    change sarea (W 1) (W 8) (W 7) < 0
    by_contra! hn
    have hne := p.actual_noncollinear 1 8 7 (by decide) (by decide) (by decide)
    have hp : OrientHolds true (Bracket.eval W (1,8,7)) :=
      lt_of_le_of_ne hn hne.symm
    let ts := (Bracket.fact (1,8,7) true) :: tb21
    have hts : AllHold (SFact.Holds W) ts :=
      List.forall_mem_cons.mpr ⟨Bracket.fact_intro (1,8,7) true hp,ht21⟩
    have hl := p.domain.triangle_checked (t := (4,1,8)) (sg := true) (ps := [6, 7]) hts (by decide +kernel)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 4 1 8 true
          [(-1,[11]), (-1,[5, 10]), (1,[5]), (1,[3, 10])] ((125939151089/200000000000))
          (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
          (by decide +kernel) (by decide +kernel) hbox
    norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,sgArea,quadArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hl hu
    nlinarith only [hl,hu]
  let tb22 := (Bracket.fact (1,8,7) false) :: tb21
  have ht22 : AllHold (SFact.Holds W) tb22 :=
    List.forall_mem_cons.mpr ⟨hf21,ht21⟩
  exact ht22

def seeds : List Endpoint := [⟨578, false, (97508164193/250000000000)⟩, ⟨389, false, (97628936097/200000000000)⟩, ⟨378, false, (12524385369/50000000000)⟩, ⟨138, false, (59057942523/125000000000)⟩, ⟨349, false, (74009372437/100000000000)⟩, ⟨347, false, (5768520853/15625000000)⟩, ⟨345, false, (86163/250000)⟩, ⟨245, false, (26275493013/50000000000)⟩, ⟨234, false, (244773269171/500000000000)⟩, ⟨15, false, (268321703097/500000000000)⟩, ⟨14, false, (712131/1000000)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨568, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨156, true, (337710912911/1000000000000)⟩, ⟨478, true, (279/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨458, true, (47055167913/500000000000)⟩, ⟨379, true, (93/1000)⟩, ⟨139, true, (102809960051/1000000000000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (163837/250000)⟩, ⟨349, true, (347/500)⟩, ⟨347, true, (279/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨257, true, (93/1000)⟩, ⟨125, true, (23724506987/50000000000)⟩, ⟨246, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨13, true, (52111143079/250000000000)⟩, ⟨35, true, (163837/250000)⟩, ⟨34, true, (11932605583/25000000000)⟩, ⟨26, true, (3340306351/25000000000)⟩, ⟨25, true, (20340695429/100000000000)⟩]
theorem seeds_hold (p : UpperPlacement a h b c e f X) (hbox : Stage1.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (5,7,8) true (97508164193/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 5 7 8 true
              [(1,[8, 11]), (-1,[8]), (-1,[4, 11]), (-1,[9, 10]), (1,[4, 9]), (1,[10])] ((97508164193/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,8,9) true (97628936097/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 3 8 9 true
              [(1,[10, 13]), (-1,[2, 13]), (-1,[11, 12]), (1,[2, 11])] ((97628936097/200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,7,8) false (12524385369/50000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 3 7 8 false
              [(-1,[8, 11]), (1,[2, 11]), (1,[9, 10]), (-1,[2, 9])] ((12524385369/50000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,1,8) false (59057942523/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 3 1 8 false
              [(1,[2, 11]), (1,[5, 10]), (-1,[2, 5])] ((59057942523/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,9) true (74009372437/100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 3 4 9 true
              [(1,[13]), (-1,[2, 13]), (-1,[3, 12]), (1,[2, 3])] ((74009372437/100000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,7) true (5768520853/15625000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 3 4 7 true
              [(1,[9]), (-1,[2, 9]), (-1,[3, 8]), (1,[2, 3])] ((5768520853/15625000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,5) true (86163/250000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 3 4 5 true
              [(1,[]), (-1,[2]), (-1,[3, 4]), (1,[2, 3])] ((86163/250000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,5) true (26275493013/50000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 4 5 true
              [(1,[]), (-1,[1]), (-1,[3, 4]), (1,[1, 3])] ((26275493013/50000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,4) true (244773269171/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 3 4 true
              [(1,[2, 3]), (-1,[1, 3])] ((244773269171/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,1) true (268321703097/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 5 1 true
              [(1,[4, 5]), (-1,[0, 4])] ((268321703097/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,1) true (712131/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 4 1 true
              [(1,[5]), (-1,[0])] ((712131/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cost_seed p.domain hs (1,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (5,1,6) true (337710912911/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 5 1 6 false
              [(1,[4, 7]), (1,[5, 6]), (-1,[4, 5]), (-1,[6])] ((-337710912911/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (4,7,8) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (4,5,8) true (47055167913/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 4 5 8 false
              [(-1,[4, 11]), (1,[3, 4]), (1,[11]), (1,[10]), (-1,[]), (-1,[3, 10])] ((-47055167913/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,1,9) false (102809960051/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 3 1 9 true
              [(-1,[2, 13]), (-1,[5, 12]), (1,[2, 5])] ((-102809960051/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,5,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,5,1) true (163837/250000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 3 5 1 false
              [(-1,[4, 5]), (1,[2, 5]), (-1,[2])] ((-163837/250000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,4,9) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,1) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,5,1) true (23724506987/50000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 5 1 false
              [(-1,[4, 5]), (1,[1, 5]), (-1,[1])] ((-23724506987/50000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,4,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,3,1) true (52111143079/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 3 1 false
              [(-1,[2, 5]), (1,[0, 2])] ((-52111143079/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,3,5) true (163837/250000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 3 5 false
              [(-1,[2]), (1,[0, 2]), (-1,[0, 4])] ((-163837/250000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,3,4) true (11932605583/25000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 3 4 false
              [(-1,[2, 3]), (1,[0, 2]), (-1,[0])] ((-11932605583/25000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,2,6) true (3340306351/25000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 2 6 false
              [(-1,[1, 7]), (1,[0, 1]), (-1,[0, 6])] ((-3340306351/25000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,2,5) true (20340695429/100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 2 5 false
              [(-1,[1]), (1,[0, 1]), (-1,[0, 4])] ((-20340695429/100000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    List.forall_mem_nil _⟩

namespace C0
def rel : Relation := Relation.fan (2,3,4) 6
def clause : Clause := [[(1,[234]), (-1,[236]), (-1,[346]), (-1,[246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C0

namespace C1
def rel : Relation := Relation.fan (3,4,5) 6
def clause : Clause := [[(1,[345]), (-1,[346]), (-1,[456]), (-1,[356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.fan (3,4,7) 6
def clause : Clause := [[(1,[347]), (-1,[346]), (-1,[467]), (-1,[367])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.fan (3,4,9) 7
def clause : Clause := [[(1,[349]), (-1,[347]), (-1,[479]), (-1,[379])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.fan (5,1,8) 6
def clause : Clause := [[(1,[158]), (-1,[156]), (-1,[168]), (-1,[568])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨3,0,4,5,6⟩
def clause : Clause := [[(-1,[34, 356]), (-1,[35, 346]), (1,[36, 345])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨3,4,5,1,6⟩
def clause : Clause := [[(1,[345, 136]), (-1,[134, 356]), (-1,[346, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨3,4,1,7,9⟩
def clause : Clause := [[(-1,[134, 379]), (-1,[347, 139]), (1,[349, 137])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨1,0,3,5,9⟩
def clause : Clause := [[(-1,[13, 159]), (1,[15, 139]), (-1,[19, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨1,3,6,7,8⟩
def clause : Clause := [[(-1,[136, 178]), (-1,[137, 168]), (1,[138, 167])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨6,0,2,3,4⟩
def clause : Clause := [[(-1,[26, 346]), (-1,[36, 246]), (1,[46, 236])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.plucker ⟨6,2,3,4,5⟩
def clause : Clause := [[(1,[236, 456]), (-1,[246, 356]), (-1,[256, 346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.plucker ⟨7,3,4,1,8⟩
def clause : Clause := [[(-1,[347, 178]), (-1,[137, 478]), (1,[378, 147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.plucker ⟨7,3,4,1,9⟩
def clause : Clause := [[(-1,[347, 179]), (1,[137, 479]), (-1,[379, 147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.plucker ⟨8,4,5,1,7⟩
def clause : Clause := [[(-1,[458, 178]), (1,[148, 578]), (-1,[478, 158])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.six 0 4 3 1 6 7
def clause : Clause := [[(-1,[136, 47]), (-1,[167, 34]), (1,[367, 14]), (-1,[137, 46])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.six 2 5 0 4 1 7
def clause : Clause := [[(-1,[14, 257]), (-1,[147, 25]), (1,[17, 245]), (-1,[47, 125])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.six 3 9 4 1 7 8
def clause : Clause := [[(1,[147, 389]), (-1,[178, 349]), (-1,[478, 139]), (-1,[148, 379])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.affine (2,4,5,6)
def clause : Clause := [[(-1,[245]), (1,[256]), (-1,[246]), (1,[456])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C18

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause]
theorem clauses_hold (_p : UpperPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel true (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel true (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel true (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel true (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel true (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel false (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel false (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel false (by decide) (by decide +kernel)),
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
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel false (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [8, 30, 26], ⟨236, false, (303547/1000000)⟩⟩, ⟨.polynomial 1, [7, 27, 23], ⟨456, false, (39663/250000)⟩⟩, ⟨.polynomial 2, [7, 28, 20], ⟨367, false, (91593/500000)⟩⟩, ⟨.polynomial 3, [7, 28, 23], ⟨479, false, (184047/500000)⟩⟩, ⟨.polynomial 4, [20, 18, 17], ⟨158, true, (52371/100000)⟩⟩, ⟨.polynomial 5, [40, 27, 39, 31, 11], ⟨36, true, (305631/1000000)⟩⟩, ⟨.polynomial 6, [33, 28, 32, 29, 12], ⟨136, true, (45513/125000)⟩⟩, ⟨.polynomial 7, [34, 27, 32, 28, 11], ⟨137, true, (25193/200000)⟩⟩]
def state0 : List Endpoint := [⟨137, true, (25193/200000)⟩, ⟨136, true, (45513/125000)⟩, ⟨36, true, (305631/1000000)⟩, ⟨158, true, (52371/100000)⟩, ⟨479, false, (184047/500000)⟩, ⟨367, false, (91593/500000)⟩, ⟨456, false, (39663/250000)⟩, ⟨236, false, (303547/1000000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [41, 23, 39, 31, 17], ⟨139, true, (74847/500000)⟩⟩, ⟨.polynomial 9, [2, 21, 1, 22, 12], ⟨167, true, (19293/200000)⟩⟩, ⟨.polynomial 10, [46, 36, 4, 40, 9], ⟨46, true, (67287/500000)⟩⟩, ⟨.polynomial 11, [10, 9, 41, 33, 37], ⟨256, false, (6638/15625)⟩⟩, ⟨.polynomial 12, [37, 24, 4, 29, 14], ⟨147, true, (243889/1000000)⟩⟩, ⟨.polynomial 13, [38, 24, 33, 0, 9], ⟨137, true, (132109/1000000)⟩⟩, ⟨.polynomial 14, [33, 26, 31, 9, 14], ⟨148, true, (198531/500000)⟩⟩, ⟨.polynomial 15, [8, 47, 5, 50, 1, 4, 12], ⟨14, true, (266623/500000)⟩⟩]
def state1 : List Endpoint := [⟨14, true, (266623/500000)⟩, ⟨148, true, (198531/500000)⟩, ⟨137, true, (132109/1000000)⟩, ⟨147, true, (243889/1000000)⟩, ⟨256, false, (6638/15625)⟩, ⟨46, true, (67287/500000)⟩, ⟨167, true, (19293/200000)⟩, ⟨139, true, (74847/500000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def kept2 : List Endpoint := [⟨14, true, (266623/500000)⟩, ⟨148, true, (198531/500000)⟩, ⟨147, true, (243889/1000000)⟩, ⟨256, false, (6638/15625)⟩, ⟨139, true, (74847/500000)⟩, ⟨456, false, (39663/250000)⟩, ⟨389, false, (97628936097/200000000000)⟩, ⟨245, false, (26275493013/50000000000)⟩, ⟨14, false, (712131/1000000)⟩, ⟨178, true, (93/1000)⟩, ⟨478, true, (279/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨349, true, (347/500)⟩, ⟨257, true, (93/1000)⟩, ⟨125, true, (23724506987/50000000000)⟩, ⟨246, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨25, true, (20340695429/100000000000)⟩]
theorem retainChecked2 : references state1 [0, 1, 3, 4, 7, 14, 17, 23, 26, 28, 33, 36, 40, 44, 45, 46, 48, 53] = some kept2 := by decide +kernel

def steps2 : List Step := [⟨.polynomial 16, [0, 13, 2, 17, 16, 14, 7], ⟨17, true, (272741/1000000)⟩⟩, ⟨.polynomial 17, [10, 13, 11, 5, 2, 12, 7], ⟨147, true, (18339/62500)⟩⟩, ⟨.polynomial 18, [17, 5, 7], ⟨245, false, (122621/250000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 2,5, false⟩, [11, 1, 2, 19, 20, 0, 17], ⟨257, false, (19639/250000)⟩⟩]
def state2 : List Endpoint := [⟨257, false, (19639/250000)⟩, ⟨245, false, (122621/250000)⟩, ⟨147, true, (18339/62500)⟩, ⟨17, true, (272741/1000000)⟩] ++ kept2
theorem checked2 : replayWithCorners facts clauses kept2 steps2 = some state2 := by
  decide +kernel

theorem excluded (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 3 7)
    (hbox : Stage1.terminalBox.Holds (coords a h b c e f X))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds false (Bracket.eval W (0,5,7)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAEQ : OrientHolds true (Bracket.eval W (0,4,7)))
    (hBEP : OrientHolds false (Bracket.eval W (2,4,6)))
    (hBFQ : OrientHolds false (Bracket.eval W (2,5,7)))
    (hCFP : OrientHolds false (Bracket.eval W (3,5,6)))
    (hCQS : OrientHolds true (Bracket.eval W (3,7,9))) : False := by
  have hs := signs_hold p hc hbox hAFP hAFQ hAEP hAEQ hBEP hBFQ hCFP hCQS
  have hx := p.domain.area_vars
  have hr := clauses_hold p hs
  have hb := seeds_hold p hbox hs
  have hstate0 := replayWithCorners_sound hs hx hr hb checked0
  have hstate1 := replayWithCorners_sound hs hx hr hstate0 checked1
  have hkept2 := retain_endpoints hstate1 retainChecked2
  have hstate2 := replayWithCorners_sound hs hx hr hkept2 checked2
  exact false_of_endpoints (index := areaIndex (2,5,7))
    (l := 17) (u := 0) (low := (93/1000)) (high := (19639/250000))
    hstate2 (by decide +kernel) (by decide +kernel) (by norm_num)


end Stage2

theorem excluded (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 3 7)
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds false (Bracket.eval W (0,5,7)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAEQ : OrientHolds true (Bracket.eval W (0,4,7)))
    (hBEP : OrientHolds false (Bracket.eval W (2,4,6)))
    (hBFQ : OrientHolds false (Bracket.eval W (2,5,7)))
    (hCFP : OrientHolds false (Bracket.eval W (3,5,6)))
    (hCQS : OrientHolds true (Bracket.eval W (3,7,9))) : False := by
  have hbox := BoundsRmmmpm.bounds_hold p hc  hAFP hAFQ hAEP hAEQ hBEP
  have hbox := Stage0.phaseOne_box p hc hbox hAFP hAFQ hAEP hAEQ hBEP hBFQ hCFP hCQS
  have hbox := Stage1.phaseOne_box p hc hbox hAFP hAFQ hAEP hAEQ hBEP hBFQ hCFP hCQS
  exact Stage2.excluded p hc hbox hAFP hAFQ hAEP hAEQ hBEP hBFQ hCFP hCQS

end Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.RE_HA.Rmmmpmmmp
