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

/-! The scalar contradiction of the HA/RE route BoundsRmpppmmmp. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.RE_HA.BoundsRmpppmmmp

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

def facts : List SFact := [Bracket.fact (0,7,9) true, Bracket.fact (0,4,7) false, Bracket.fact (5,0,7) true, Bracket.fact (7,9,4) false, Bracket.fact (7,9,3) true, Bracket.fact (7,9,2) true, Bracket.fact (6,9,0) true, Bracket.fact (6,8,1) true, Bracket.fact (6,8,9) true, Bracket.fact (7,2,5) false, Bracket.fact (3,6,9) false, Bracket.fact (7,0,3) true, Bracket.fact (2,7,8) false, Bracket.fact (2,6,4) false, Bracket.fact (5,6,8) true, Bracket.fact (4,6,9) false, Bracket.fact (3,5,6) true, Bracket.fact (2,6,8) false, Bracket.fact (2,1,7) false, Bracket.fact (0,5,6) false, Bracket.fact (0,4,6) true, Bracket.fact (2,4,7) true, Bracket.fact (2,5,6) true, Bracket.fact (2,1,6) false, Bracket.fact (2,6,9) false, Bracket.fact (3,5,7) false, Bracket.fact (5,7,8) true] ++ base

theorem signs_hold (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 7 3)
    (hbox : BoundsRmpppm.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAEP : OrientHolds true (Bracket.eval W (0,4,6)))
    (hBEQ : OrientHolds true (Bracket.eval W (2,4,7)))
    (hBFP : OrientHolds true (Bracket.eval W (2,5,6)))
    (hBHP : OrientHolds false (Bracket.eval W (2,1,6)))
    (hBPS : OrientHolds false (Bracket.eval W (2,6,9)))
    (hCFQ : OrientHolds false (Bracket.eval W (3,5,7)))
    (hFQR : OrientHolds true (Bracket.eval W (5,7,8))) : AllHold (SFact.Holds W) facts := by
  have hP := p.lower_in_radial_octagon
  have hQ := p.upper_in_radial_octagon
  let tb0 := Bracket.fact (0,5,6) false :: Bracket.fact (0,4,6) true :: Bracket.fact (2,4,7) true :: Bracket.fact (2,5,6) true :: Bracket.fact (2,1,6) false :: Bracket.fact (2,6,9) false :: Bracket.fact (3,5,7) false :: Bracket.fact (5,7,8) true :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) false hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,6) true hAEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,4,7) true hBEQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,5,6) true hBFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,1,6) false hBHP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,6,9) false hBPS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,5,7) false hCFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (5,7,8) true hFQR, base_holds p hc⟩⟩⟩⟩⟩⟩⟩⟩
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
  let tb13 := (Bracket.fact (6,9,0) true) :: (Bracket.fact (6,8,1) true) :: (Bracket.fact (6,8,9) true) :: (Bracket.fact (7,2,5) false) :: (Bracket.fact (3,6,9) false) :: (Bracket.fact (7,0,3) true) :: (Bracket.fact (2,7,8) false) :: (Bracket.fact (2,6,4) false) :: tb5
  have ht13 : AllHold (SFact.Holds W) tb13 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨4, .hull 5, .central false, .hull 4, false, false⟩, ⟨3, .hull 6, .central true, .hull 5, false, false⟩, ⟨2, .hull 6, .central true, .hull 5, false, true⟩, ⟨6, .hull 4, .central false, .hull 3, false, false⟩, ⟨5, .central true, .hull 4, .hull 5, false, false⟩, ⟨6, .hull 5, .central false, .hull 3, false, true⟩, ⟨7, .hull 4, .central false, .hull 3, false, true⟩, ⟨0, .hull 6, .central false, .hull 5, false, true⟩]) ht5 (by rfl)
  let tb16 := (Bracket.fact (7,9,4) false) :: (Bracket.fact (7,9,3) true) :: (Bracket.fact (7,9,2) true) :: tb13
  have ht16 : AllHold (SFact.Holds W) tb16 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨1, .hull 5, .central true, .hull 4, false, true⟩, ⟨2, .hull 4, .central true, .hull 3, false, true⟩, ⟨4, .central true, .hull 2, .hull 3, false, false⟩]) ht13 (by rfl)
  have hf16 : SFact.Holds W (Bracket.fact (5,0,7) true) := by
    apply Bracket.fact_intro (5,0,7) true
    exact p.entry_cap_outside (k := 5) hc hP hQ
      (p.interior 2).2.1 (p.interior 3).2.2.2 (by decide) (by decide)
  let tb17 := (Bracket.fact (5,0,7) true) :: tb16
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

def seeds : List Endpoint := [⟨158, false, (52059629949/63001000000)⟩, ⟨149, false, (321200918117/605000000000)⟩, ⟨145, false, (141208199/251000000)⟩, ⟨138, false, (69/100)⟩, ⟨358, false, (5819870356361/11000000000000)⟩, ⟨134, false, (220/251)⟩, ⟨345, false, (141208199/251000000)⟩, ⟨129, false, (142668919/251000000)⟩, ⟨128, false, (52743206361/63001000000)⟩, ⟨258, false, (2908323117/3465055000)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (41580/63001)⟩, ⟨89, false, (220/251)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (26266112273/31500500000)⟩, ⟨29, false, (3015767497713/5500000000000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨678, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨569, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (3062019155167/13805000000000)⟩, ⟨478, true, (93/1000)⟩, ⟨468, true, (279/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (279/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (109791801/251000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (109791801/251000000)⟩, ⟨345, true, (279/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨125, true, (3905302593403/13805000000000)⟩, ⟨249, true, (279/1000)⟩, ⟨248, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨246, true, (279/1000)⟩, ⟨124, true, (347/500)⟩, ⟨245, true, (279/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨59, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (279/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨48, true, (279/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨45, true, (279/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨35, true, (2605761437727/5500000000000)⟩, ⟨34, true, (3905302593403/13805000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (279/1000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : MixedPlacement a h b c e f X) (hbox : BoundsRmpppm.Stage1.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (5,1,8) true (52059629949/63001000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpppm.Stage1.terminalBox 5 1 8 true
              [(-1,[4, 11]), (-1,[5, 10]), (1,[4, 5]), (1,[10])] ((52059629949/63001000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,1,9) false (321200918117/605000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpppm.Stage1.terminalBox 4 1 9 false
              [(1,[13]), (1,[5, 12]), (-1,[5]), (-1,[3, 12])] ((321200918117/605000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,5,1) true (141208199/251000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpppm.Stage1.terminalBox 4 5 1 true
              [(1,[4, 5]), (-1,[3, 4]), (-1,[5]), (1,[])] ((141208199/251000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,1,8) false (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.2.2.2.2.2.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cap_seed hs (3,5,8) false (5819870356361/11000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpppm.Stage1.terminalBox 3 5 8 false
              [(-1,[4, 11]), (1,[2, 11]), (1,[10]), (-1,[2])] ((5819870356361/11000000000000))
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
    cap_seed hs (2,5,8) false (2908323117/3465055000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpppm.Stage1.terminalBox 2 5 8 false
              [(-1,[4, 11]), (1,[1, 11]), (1,[10]), (-1,[1])] ((2908323117/3465055000))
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
    cap_seed hs (0,8,9) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpppm.Stage1.terminalBox 0 8 9 true
              [(1,[10, 13]), (-1,[0, 10]), (-1,[11, 12]), (1,[0, 12])] ((220/251))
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
    cost_seed p.domain hs (5,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (5,1,8) true (3062019155167/13805000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpppm.Stage1.terminalBox 5 1 8 false
              [(1,[4, 11]), (1,[5, 10]), (-1,[4, 5]), (-1,[10])] ((-3062019155167/13805000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (4,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (4,5,1) true (31/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpppm.Stage1.terminalBox 4 5 1 false
              [(-1,[4, 5]), (1,[3, 4]), (1,[5]), (-1,[])] ((-31/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    cost_seed p.domain hs (3,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,9) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,5,1) true (3905302593403/13805000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpppm.Stage1.terminalBox 2 5 1 false
              [(-1,[4, 5]), (1,[1, 5]), (-1,[1])] ((-3905302593403/13805000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,4,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,6) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,1) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,1) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,8) false [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,7) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,5) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,3,5) true (2605761437727/5500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpppm.Stage1.terminalBox 0 3 5 false
              [(-1,[2]), (1,[0, 2]), (-1,[0, 4])] ((-2605761437727/5500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,3,4) true (3905302593403/13805000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpppm.Stage1.terminalBox 0 3 4 false
              [(-1,[2, 3]), (1,[0, 2]), (-1,[0])] ((-3905302593403/13805000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,5) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def rel : Relation := Relation.fan (0,5,8) 6
def clause : Clause := [[(1,[58]), (-1,[56]), (-1,[568]), (-1,[68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C0

namespace C1
def rel : Relation := Relation.plucker ⟨0,2,3,5,8⟩
def clause : Clause := [[(-1,[23, 58]), (-1,[25, 38]), (1,[28, 35])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.plucker ⟨0,3,4,5,6⟩
def clause : Clause := [[(-1,[34, 56]), (-1,[35, 46]), (1,[36, 45])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.plucker ⟨0,4,5,6,8⟩
def clause : Clause := [[(1,[45, 68]), (-1,[46, 58]), (-1,[48, 56])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨2,3,4,1,8⟩
def clause : Clause := [[(1,[234, 128]), (-1,[123, 248]), (-1,[238, 124])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨3,2,5,1,8⟩
def clause : Clause := [[(1,[235, 138]), (-1,[123, 358]), (-1,[238, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨5,0,4,8,9⟩
def clause : Clause := [[(1,[45, 589]), (-1,[58, 459]), (-1,[59, 458])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨5,3,4,1,9⟩
def clause : Clause := [[(-1,[345, 159]), (-1,[135, 459]), (1,[359, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨5,3,1,7,8⟩
def clause : Clause := [[(-1,[135, 578]), (-1,[357, 158]), (1,[358, 157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨1,2,3,4,6⟩
def clause : Clause := [[(1,[123, 146]), (-1,[124, 136]), (-1,[126, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨1,2,3,5,6⟩
def clause : Clause := [[(1,[123, 156]), (-1,[125, 136]), (-1,[126, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.plucker ⟨8,0,2,3,5⟩
def clause : Clause := [[(-1,[28, 358]), (1,[38, 258]), (-1,[58, 238])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.plucker ⟨8,0,5,6,7⟩
def clause : Clause := [[(-1,[58, 678]), (-1,[68, 578]), (1,[78, 568])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.plucker ⟨9,2,4,5,1⟩
def clause : Clause := [[(-1,[249, 159]), (1,[259, 149]), (-1,[129, 459])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.six 0 4 2 3 1 6
def clause : Clause := [[(-1,[123, 46]), (-1,[136, 24]), (-1,[126, 34]), (1,[236, 14])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.six 0 8 2 5 6 9
def clause : Clause := [[(1,[256, 89]), (-1,[569, 28]), (-1,[269, 58]), (-1,[259, 68])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.six 2 4 0 3 5 7
def clause : Clause := [[(-1,[35, 247]), (-1,[357, 24]), (-1,[57, 234]), (1,[37, 245])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.six 2 4 3 5 1 6
def clause : Clause := [[(-1,[135, 246]), (-1,[156, 234]), (-1,[136, 245]), (1,[356, 124])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.six 2 4 3 5 1 7
def clause : Clause := [[(-1,[135, 247]), (-1,[157, 234]), (1,[137, 245]), (-1,[357, 124])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.six 3 5 0 2 4 7
def clause : Clause := [[(-1,[24, 357]), (-1,[247, 35]), (-1,[47, 235]), (1,[27, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.six 3 5 2 4 6 7
def clause : Clause := [[(-1,[246, 357]), (-1,[467, 235]), (1,[267, 345]), (-1,[247, 356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.six 3 1 0 4 5 6
def clause : Clause := [[(-1,[45, 136]), (1,[456, 13]), (-1,[56, 134]), (-1,[46, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.six 3 1 0 5 6 7
def clause : Clause := [[(-1,[56, 137]), (1,[567, 13]), (-1,[67, 135]), (-1,[57, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.six 5 7 2 3 4 1
def clause : Clause := [[(-1,[234, 157]), (1,[134, 257]), (-1,[124, 357]), (-1,[123, 457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.six 1 6 0 3 5 8
def clause : Clause := [[(1,[35, 168]), (-1,[358, 16]), (-1,[58, 136]), (-1,[38, 156])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.affine (0,2,5,6)
def clause : Clause := [[(1,[25]), (-1,[56]), (-1,[26]), (-1,[256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.affine (0,3,4,7)
def clause : Clause := [[(1,[34]), (-1,[47]), (-1,[37]), (-1,[347])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.affine (0,4,5,6)
def clause : Clause := [[(1,[45]), (-1,[56]), (-1,[46]), (-1,[456])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.affine (0,4,1,6)
def clause : Clause := [[(1,[14]), (-1,[16]), (-1,[46]), (-1,[146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.affine (0,4,7,8)
def clause : Clause := [[(-1,[47]), (-1,[78]), (1,[48]), (-1,[478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.affine (0,5,6,7)
def clause : Clause := [[(-1,[56]), (-1,[67]), (1,[57]), (-1,[567])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.affine (2,3,1,6)
def clause : Clause := [[(1,[123]), (-1,[126]), (-1,[236]), (-1,[136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.affine (2,4,1,6)
def clause : Clause := [[(1,[124]), (-1,[126]), (-1,[246]), (-1,[146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.affine (2,4,6,7)
def clause : Clause := [[(1,[246]), (-1,[267]), (-1,[247]), (-1,[467])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.affine (2,5,1,6)
def clause : Clause := [[(1,[125]), (-1,[126]), (-1,[256]), (-1,[156])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.supportPent (4,8,3,2,6) false
def clause : Clause := [(rel.index facts true).getD []]
end C35

namespace C36
def terms : SignedPoly := earSupportTerms (2,4,5,9,1) true (20164/15625)
def clause : Clause := [(terms.index facts).getD []]
end C36

namespace C37
def terms : SignedPoly := earSupportTerms (2,1,9,5,4) false (20164/15625)
def clause : Clause := [(terms.index facts).getD []]
end C37

namespace C38
def terms : SignedPoly := [((-10137/20000),[]), (1,[(2,4,1)]), (-1,[(4,6,7)]), (-1,[(1,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C38

namespace C39
def rel : Relation := Relation.fan (0,3,4) 7
def clause : Clause := [[(1,[34]), (-1,[37]), (-1,[347]), (-1,[47])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C39

namespace C40
def rel : Relation := Relation.fan (0,4,5) 6
def clause : Clause := [[(1,[45]), (-1,[46]), (-1,[456]), (-1,[56])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C40

namespace C41
def rel : Relation := Relation.fan (0,4,8) 7
def clause : Clause := [[(1,[48]), (-1,[47]), (-1,[478]), (-1,[78])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C41

namespace C42
def rel : Relation := Relation.fan (0,5,7) 6
def clause : Clause := [[(1,[57]), (-1,[56]), (-1,[567]), (-1,[67])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C42

namespace C43
def rel : Relation := Relation.fan (0,1,7) 6
def clause : Clause := [[(1,[17]), (-1,[16]), (-1,[167]), (-1,[67])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C43

namespace C44
def rel : Relation := Relation.fan (2,3,1) 6
def clause : Clause := [[(1,[123]), (-1,[236]), (-1,[136]), (-1,[126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C44

namespace C45
def rel : Relation := Relation.fan (2,4,6) 7
def clause : Clause := [[(1,[246]), (-1,[247]), (-1,[467]), (-1,[267])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C45

namespace C46
def rel : Relation := Relation.fan (2,1,9) 6
def clause : Clause := [[(1,[129]), (-1,[126]), (-1,[169]), (-1,[269])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C46

namespace C47
def rel : Relation := Relation.fan (3,5,8) 7
def clause : Clause := [[(1,[358]), (-1,[357]), (-1,[578]), (-1,[378])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C47

namespace C48
def rel : Relation := Relation.six 1 6 0 5 8 9
def clause : Clause := [[(-1,[58, 169]), (-1,[589, 16]), (1,[89, 156]), (-1,[59, 168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C48

namespace C49
def rel : Relation := Relation.supportPent (0,1,9,5,7) false
def clause : Clause := [(rel.index facts true).getD []]
end C49

namespace C50
def rel : Relation := Relation.supportPent (2,6,9,5,4) false
def clause : Clause := [(rel.index facts true).getD []]
end C50

namespace C51
def rel : Relation := Relation.fan (0,2,5) 6
def clause : Clause := [[(1,[25]), (-1,[26]), (-1,[256]), (-1,[56])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C51

namespace C52
def rel : Relation := Relation.plucker ⟨2,3,4,1,6⟩
def clause : Clause := [[(-1,[234, 126]), (-1,[123, 246]), (1,[236, 124])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C52

namespace C53
def rel : Relation := Relation.plucker ⟨5,0,1,8,9⟩
def clause : Clause := [[(-1,[15, 589]), (-1,[58, 159]), (1,[59, 158])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C53

namespace C54
def rel : Relation := Relation.plucker ⟨4,0,2,1,7⟩
def clause : Clause := [[(1,[24, 147]), (-1,[14, 247]), (-1,[47, 124])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C54

namespace C55
def rel : Relation := Relation.affine (0,1,6,8)
def clause : Clause := [[(-1,[16]), (-1,[68]), (1,[18]), (-1,[168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C55

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause]
theorem clauses_hold (p : MixedPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel false (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel true (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel true (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel false (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel false (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel true (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel false (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel true (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel true (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel false (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel false (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel true (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel false (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel true (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel false (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel true (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel false (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel false (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel false (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel true (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel true (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel false (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel false (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel true (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel true (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel true (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel true (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel true (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel true (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel true (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel true (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel true (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel true (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel true (by decide) (by decide +kernel)),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (4,8,3,2,6) false (by decide +kernel) (by decide +kernel),
    ear_support_clause hs 2 4 5 9 1 true (66/125) (38/125) (38/125) (20164/15625) (by decide +kernel) (by norm_num)
      (square_floor hs (2,4,5) true (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (2,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (4,5,9) true (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (5,9,1) true (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (5,9,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]))) (by decide +kernel),
    ear_support_clause hs 2 1 9 5 4 false (66/125) (38/125) (38/125) (20164/15625) (by decide +kernel) (by norm_num)
      (square_floor hs (2,1,9) false (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (2,1,9) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (1,9,5) false (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (1,9,5) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (9,5,4) false (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (9,5,4) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]))) (by decide +kernel),
    signed_clause hs C38.terms (by
      have hS := p.triangle_spread (i := 1) (j := 4) (k := 7) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 2) (b := 4) (c := 1) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 2) (b := 4) (c := 1) (x := 7) hs (by decide +kernel)) (Or.inr ⟨Bracket.read_sound (b := (6,7,2)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,4)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,1)) (sg := true) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 4)|+|sarea (W 6) (W 7) (W 1)| ≤ sarea (W 2) (W 4) (W 1) at hS
      have hb : 0 < sarea (W 6) (W 7) (W 4) := Bracket.read_sound (b := (6,7,4)) (sg := true) hs (by decide +kernel)
      have hc : 0 < sarea (W 6) (W 7) (W 1) := Bracket.read_sound (b := (6,7,1)) (sg := true) hs (by decide +kernel)
      rw [abs_of_pos hb,abs_of_pos hc] at hS
      norm_num [C38.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 4) (W 6) (W 7),sarea_cycle (W 1) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    (by rw [← C39.index_eq]; exact equation_clause hs C39.rel true (by decide) (by decide +kernel)),
    (by rw [← C40.index_eq]; exact equation_clause hs C40.rel true (by decide) (by decide +kernel)),
    (by rw [← C41.index_eq]; exact equation_clause hs C41.rel false (by decide) (by decide +kernel)),
    (by rw [← C42.index_eq]; exact equation_clause hs C42.rel false (by decide) (by decide +kernel)),
    (by rw [← C43.index_eq]; exact equation_clause hs C43.rel false (by decide) (by decide +kernel)),
    (by rw [← C44.index_eq]; exact equation_clause hs C44.rel true (by decide) (by decide +kernel)),
    (by rw [← C45.index_eq]; exact equation_clause hs C45.rel true (by decide) (by decide +kernel)),
    (by rw [← C46.index_eq]; exact equation_clause hs C46.rel false (by decide) (by decide +kernel)),
    (by rw [← C47.index_eq]; exact equation_clause hs C47.rel false (by decide) (by decide +kernel)),
    (by rw [← C48.index_eq]; exact equation_clause hs C48.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (0,1,9,5,7) false (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (2,6,9,5,4) false (by decide +kernel) (by decide +kernel),
    (by rw [← C51.index_eq]; exact equation_clause hs C51.rel true (by decide) (by decide +kernel)),
    (by rw [← C52.index_eq]; exact equation_clause hs C52.rel true (by decide) (by decide +kernel)),
    (by rw [← C53.index_eq]; exact equation_clause hs C53.rel false (by decide) (by decide +kernel)),
    (by rw [← C54.index_eq]; exact equation_clause hs C54.rel true (by decide) (by decide +kernel)),
    (by rw [← C55.index_eq]; exact equation_clause hs C55.rel true (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [15, 65, 58], ⟨568, false, (138099/200000)⟩⟩, ⟨.polynomial 1, [78, 64, 76, 71, 20], ⟨28, true, (103239/1000000)⟩⟩, ⟨.polynomial 2, [74, 67, 73, 70, 19], ⟨36, true, (20397/200000)⟩⟩, ⟨.polynomial 3, [71, 66, 69, 68, 20], ⟨68, true, (131143/1000000)⟩⟩, ⟨.polynomial 4, [60, 54, 59, 57, 12], ⟨234, true, (108087/1000000)⟩⟩, ⟨.polynomial 5, [61, 43, 60, 45, 8], ⟨235, true, (171769/1000000)⟩⟩, ⟨.polynomial 6, [69, 38, 68, 39, 23], ⟨589, true, (106073/1000000)⟩⟩, ⟨.polynomial 7, [51, 34, 47, 39, 9], ⟨359, true, (11843/100000)⟩⟩]
def state0 : List Endpoint := [⟨359, true, (11843/100000)⟩, ⟨589, true, (106073/1000000)⟩, ⟨235, true, (171769/1000000)⟩, ⟨234, true, (108087/1000000)⟩, ⟨68, true, (131143/1000000)⟩, ⟨36, true, (20397/200000)⟩, ⟨28, true, (103239/1000000)⟩, ⟨568, false, (138099/200000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [48, 33, 47, 36, 12], ⟨157, true, (28969/250000)⟩⟩, ⟨.polynomial 9, [62, 46, 56, 52, 21], ⟨146, true, (159429/1000000)⟩⟩, ⟨.polynomial 10, [58, 47, 57, 50, 22], ⟨156, true, (101499/1000000)⟩⟩, ⟨.polynomial 11, [9, 49, 74, 66, 20], ⟨38, true, (55607/500000)⟩⟩, ⟨.polynomial 12, [75, 36, 8, 37, 11], ⟨78, true, (22227/200000)⟩⟩, ⟨.polynomial 13, [62, 40, 59, 45, 14], ⟨259, true, (19549/200000)⟩⟩, ⟨.polynomial 14, [70, 82, 51, 90, 61, 86, 30], ⟨236, true, (6491/62500)⟩⟩, ⟨.polynomial 15, [41, 13, 60, 78, 1, 11, 28], ⟨256, true, (19843/200000)⟩⟩]
def state1 : List Endpoint := [⟨256, true, (19843/200000)⟩, ⟨236, true, (6491/62500)⟩, ⟨259, true, (19549/200000)⟩, ⟨78, true, (22227/200000)⟩, ⟨38, true, (55607/500000)⟩, ⟨156, true, (101499/1000000)⟩, ⟨146, true, (159429/1000000)⟩, ⟨157, true, (28969/250000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 16, [87, 67, 55, 92, 80, 11, 27], ⟨37, true, (29033/200000)⟩⟩, ⟨.polynomial 17, [57, 69, 6, 12, 54, 71, 27], ⟨356, true, (36271/200000)⟩⟩, ⟨.polynomial 18, [58, 69, 9, 13, 57, 71, 29], ⟨137, true, (170647/1000000)⟩⟩, ⟨.polynomial 19, [95, 58, 70, 90, 86, 13, 25], ⟨27, true, (30567/200000)⟩⟩, ⟨.polynomial 20, [72, 59, 51, 14, 71, 2, 26], ⟨267, true, (20899/200000)⟩⟩, ⟨.polynomial 21, [90, 58, 86, 64, 89, 61, 39], ⟨456, true, (40647/250000)⟩⟩, ⟨.polynomial 22, [87, 3, 81, 62, 86, 59, 40], ⟨567, true, (124997/1000000)⟩⟩, ⟨.polynomial 23, [18, 14, 76, 62, 79, 57, 28], ⟨257, true, (117529/1000000)⟩⟩]
def state2 : List Endpoint := [⟨257, true, (117529/1000000)⟩, ⟨567, true, (124997/1000000)⟩, ⟨456, true, (40647/250000)⟩, ⟨267, true, (20899/200000)⟩, ⟨27, true, (30567/200000)⟩, ⟨137, true, (170647/1000000)⟩, ⟨356, true, (36271/200000)⟩, ⟨37, true, (29033/200000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 24, [62, 85, 87, 61, 12, 13, 43], ⟨168, true, (58059/500000)⟩⟩, ⟨.polynomial 25, [98, 90, 9], ⟨25, true, (57043/200000)⟩⟩, ⟨.polynomial 26, [9, 93, 68], ⟨34, true, (66233/200000)⟩⟩, ⟨.polynomial 27, [95, 92, 5], ⟨45, true, (87147/250000)⟩⟩, ⟨.polynomial 28, [96, 89, 18], ⟨14, true, (345429/1000000)⟩⟩, ⟨.polynomial 29, [96, 16, 58], ⟨48, true, (59427/200000)⟩⟩, ⟨.polynomial 30, [95, 89, 7], ⟨57, true, (310997/1000000)⟩⟩, ⟨.polynomial 31, [16, 78, 68], ⟨123, true, (4529/15625)⟩⟩]
def state3 : List Endpoint := [⟨123, true, (4529/15625)⟩, ⟨57, true, (310997/1000000)⟩, ⟨48, true, (59427/200000)⟩, ⟨14, true, (345429/1000000)⟩, ⟨45, true, (87147/250000)⟩, ⟨34, true, (66233/200000)⟩, ⟨25, true, (57043/200000)⟩, ⟨168, true, (58059/500000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.polynomial 32, [42, 79, 22], ⟨246, false, (312033/500000)⟩⟩, ⟨.polynomial 33, [84, 12, 64], ⟨246, true, (58099/200000)⟩⟩, ⟨.polynomial 34, [18, 81, 23], ⟨125, true, (146857/500000)⟩⟩, ⟨.polynomial 35, [65, 2], ⟨248, true, (68/625)⟩⟩, ⟨.barycentric ⟨(0,2,4), 7, 0,5, false⟩, [59, 87, 103, 16, 58, 53], ⟨57, false, (597/1000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 7, 4,1, false⟩, [60, 88, 104, 17, 8, 90], ⟨147, true, (2189/15625)⟩⟩, ⟨.barycentric ⟨(0,2,4), 7, 5,9, false⟩, [61, 89, 105, 18, 100, 24, 70], ⟨579, true, (93639/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 2,4, true⟩, [61, 23, 104, 112, 62, 50], ⟨246, false, (597/1000)⟩⟩]
def state4 : List Endpoint := [⟨246, false, (597/1000)⟩, ⟨579, true, (93639/1000000)⟩, ⟨147, true, (2189/15625)⟩, ⟨57, false, (597/1000)⟩, ⟨248, true, (68/625)⟩, ⟨125, true, (146857/500000)⟩, ⟨246, true, (58099/200000)⟩, ⟨246, false, (312033/500000)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def kept5 : List Endpoint := [⟨246, false, (597/1000)⟩, ⟨579, true, (93639/1000000)⟩, ⟨147, true, (2189/15625)⟩, ⟨57, false, (597/1000)⟩, ⟨248, true, (68/625)⟩, ⟨125, true, (146857/500000)⟩, ⟨246, true, (58099/200000)⟩, ⟨123, true, (4529/15625)⟩, ⟨57, true, (310997/1000000)⟩, ⟨48, true, (59427/200000)⟩, ⟨45, true, (87147/250000)⟩, ⟨34, true, (66233/200000)⟩, ⟨25, true, (57043/200000)⟩, ⟨168, true, (58059/500000)⟩, ⟨257, true, (117529/1000000)⟩, ⟨137, true, (170647/1000000)⟩, ⟨256, true, (19843/200000)⟩, ⟨78, true, (22227/200000)⟩, ⟨38, true, (55607/500000)⟩, ⟨146, true, (159429/1000000)⟩, ⟨359, true, (11843/100000)⟩, ⟨589, true, (106073/1000000)⟩, ⟨235, true, (171769/1000000)⟩, ⟨36, true, (20397/200000)⟩, ⟨158, false, (52059629949/63001000000)⟩, ⟨149, false, (321200918117/605000000000)⟩, ⟨138, false, (69/100)⟩, ⟨134, false, (220/251)⟩, ⟨345, false, (141208199/251000000)⟩, ⟨129, false, (142668919/251000000)⟩, ⟨128, false, (52743206361/63001000000)⟩, ⟨258, false, (2908323117/3465055000)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (41580/63001)⟩, ⟨89, false, (220/251)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨45, false, (69/100)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (26266112273/31500500000)⟩, ⟨29, false, (3015767497713/5500000000000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨678, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨468, true, (279/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (279/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (109791801/251000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (109791801/251000000)⟩, ⟨345, true, (279/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨59, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (2605761437727/5500000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked5 : references state4 [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 12, 13, 14, 15, 16, 21, 24, 27, 28, 30, 32, 33, 34, 37, 40, 41, 43, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 57, 58, 59, 60, 61, 62, 63, 64, 65, 67, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 91, 93, 95, 97, 99, 100, 101, 102, 103, 105, 107, 108, 111, 113, 114, 117] = some kept5 := by decide +kernel

def steps5 : List Step := [⟨.barycentric ⟨(0,2,5), 6, 1,9, true⟩, [43, 16, 76, 80, 72, 65, 47], ⟨169, true, (118069/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 5,7, true⟩, [43, 65, 71, 81, 9, 15, 2], ⟨567, true, (33639/250000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,5, false⟩, [41, 58, 75, 25, 12, 65, 56], ⟨456, true, (177133/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 0,3, false⟩, [41, 0, 79, 81, 14, 82], ⟨36, true, (108491/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 0,8, false⟩, [42, 1, 80, 82, 13, 79], ⟨68, true, (133587/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 3,4, true⟩, [43, 2, 81, 83, 46, 33], ⟨346, false, (342443/500000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 5,8, false⟩, [44, 3, 82, 84, 43, 58], ⟨568, false, (627687/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 2,3, false⟩, [44, 53, 24, 15, 89, 29, 76], ⟨237, true, (102987/1000000)⟩⟩]
def state5 : List Endpoint := [⟨237, true, (102987/1000000)⟩, ⟨568, false, (627687/1000000)⟩, ⟨346, false, (342443/500000)⟩, ⟨68, true, (133587/1000000)⟩, ⟨36, true, (108491/1000000)⟩, ⟨456, true, (177133/1000000)⟩, ⟨567, true, (33639/250000)⟩, ⟨169, true, (118069/1000000)⟩] ++ kept5
theorem checked5 : replayWithCorners facts clauses kept5 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.barycentric ⟨(0,8,1), 6, 2,3, false⟩, [44, 21, 3, 81, 90, 15, 77], ⟨236, true, (31981/250000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 5,1, false⟩, [43, 65, 75, 0, 14, 68], ⟨156, true, (6439/62500)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 3,8, false⟩, [43, 63, 24, 77, 79, 70, 67], ⟨378, true, (118069/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 3,7, false⟩, [40, 10, 75, 77, 3, 26, 66], ⟨367, true, (53889/500000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,6, true⟩, [40, 65, 70, 73, 3, 18, 28], ⟨267, true, (135581/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 1,6, false⟩, [41, 66, 71, 74, 69, 32, 3], ⟨167, true, (52819/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,9, false⟩, [41, 16, 29, 75, 34, 65, 61], ⟨579, true, (12133/125000)⟩⟩, ⟨.barycentric ⟨(3,4,6), 7, 5,1, false⟩, [9, 65, 3, 76, 74, 69, 5], ⟨157, true, (75827/500000)⟩⟩]
def state6 : List Endpoint := [⟨157, true, (75827/500000)⟩, ⟨579, true, (12133/125000)⟩, ⟨167, true, (52819/500000)⟩, ⟨267, true, (135581/1000000)⟩, ⟨367, true, (53889/500000)⟩, ⟨378, true, (118069/1000000)⟩, ⟨156, true, (6439/62500)⟩, ⟨236, true, (31981/250000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.barycentric ⟨(5,6,8), 7, 0,3, false⟩, [9, 61, 62, 14, 95, 12, 34], ⟨37, true, (40799/250000)⟩⟩, ⟨.barycentric ⟨(5,6,8), 7, 0,8, false⟩, [10, 62, 63, 15, 92, 12], ⟨78, true, (122617/1000000)⟩⟩, ⟨.barycentric ⟨(5,6,8), 7, 2,3, false⟩, [11, 63, 64, 16, 40, 9, 87], ⟨237, true, (21969/200000)⟩⟩, ⟨.polynomial 36, [87, 48], ⟨249, true, (194163/500000)⟩⟩, ⟨.polynomial 37, [88, 53], ⟨125, true, (322933/1000000)⟩⟩, ⟨.polynomial 38, [71, 7], ⟨124, true, (44093/62500)⟩⟩, ⟨.polynomial 39, [5, 99, 83], ⟨34, true, (87299/250000)⟩⟩, ⟨.polynomial 40, [101, 99, 20], ⟨45, true, (363133/1000000)⟩⟩]
def state7 : List Endpoint := [⟨45, true, (363133/1000000)⟩, ⟨34, true, (87299/250000)⟩, ⟨124, true, (44093/62500)⟩, ⟨125, true, (322933/1000000)⟩, ⟨249, true, (194163/500000)⟩, ⟨237, true, (21969/200000)⟩, ⟨78, true, (122617/1000000)⟩, ⟨37, true, (40799/250000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.polynomial 41, [101, 6, 72], ⟨48, true, (308617/1000000)⟩⟩, ⟨.polynomial 42, [101, 96, 23], ⟨57, true, (80139/250000)⟩⟩, ⟨.polynomial 43, [99, 97, 12], ⟨17, true, (145819/500000)⟩⟩, ⟨.polynomial 44, [18, 93, 83], ⟨123, true, (78481/250000)⟩⟩, ⟨.polynomial 45, [95, 15, 78], ⟨246, true, (321581/1000000)⟩⟩, ⟨.polynomial 46, [95, 93, 28], ⟨129, true, (304069/1000000)⟩⟩, ⟨.polynomial 47, [88, 19, 76], ⟨358, true, (304069/1000000)⟩⟩, ⟨.polynomial 1, [113, 106, 43, 49, 71], ⟨28, true, (54913/500000)⟩⟩]
def state8 : List Endpoint := [⟨28, true, (54913/500000)⟩, ⟨358, true, (304069/1000000)⟩, ⟨129, true, (304069/1000000)⟩, ⟨246, true, (321581/1000000)⟩, ⟨123, true, (78481/250000)⟩, ⟨17, true, (145819/500000)⟩, ⟨57, true, (80139/250000)⟩, ⟨48, true, (308617/1000000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def kept9 : List Endpoint := [⟨28, true, (54913/500000)⟩, ⟨358, true, (304069/1000000)⟩, ⟨129, true, (304069/1000000)⟩, ⟨246, true, (321581/1000000)⟩, ⟨123, true, (78481/250000)⟩, ⟨17, true, (145819/500000)⟩, ⟨57, true, (80139/250000)⟩, ⟨48, true, (308617/1000000)⟩, ⟨45, true, (363133/1000000)⟩, ⟨34, true, (87299/250000)⟩, ⟨124, true, (44093/62500)⟩, ⟨125, true, (322933/1000000)⟩, ⟨249, true, (194163/500000)⟩, ⟨237, true, (21969/200000)⟩, ⟨157, true, (75827/500000)⟩, ⟨579, true, (12133/125000)⟩, ⟨267, true, (135581/1000000)⟩, ⟨568, false, (627687/1000000)⟩, ⟨346, false, (342443/500000)⟩, ⟨169, true, (118069/1000000)⟩, ⟨246, false, (597/1000)⟩, ⟨57, false, (597/1000)⟩, ⟨248, true, (68/625)⟩, ⟨359, true, (11843/100000)⟩, ⟨589, true, (106073/1000000)⟩, ⟨158, false, (52059629949/63001000000)⟩, ⟨149, false, (321200918117/605000000000)⟩, ⟨138, false, (69/100)⟩, ⟨134, false, (220/251)⟩, ⟨345, false, (141208199/251000000)⟩, ⟨129, false, (142668919/251000000)⟩, ⟨128, false, (52743206361/63001000000)⟩, ⟨258, false, (2908323117/3465055000)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (41580/63001)⟩, ⟨89, false, (220/251)⟩, ⟨18, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨29, false, (3015767497713/5500000000000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨678, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨468, true, (279/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (109791801/251000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (109791801/251000000)⟩, ⟨345, true, (279/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨59, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (2605761437727/5500000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked9 : references state8 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 16, 17, 19, 25, 26, 31, 32, 35, 36, 52, 53, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 70, 71, 72, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 90, 91, 92, 93, 94, 95, 96, 98, 99, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114] = some kept9 := by decide +kernel

def steps9 : List Step := [⟨.polynomial 2, [9, 72, 75, 74, 38], ⟨36, true, (55461/500000)⟩⟩, ⟨.polynomial 3, [75, 72, 8, 73, 39], ⟨68, true, (27027/200000)⟩⟩, ⟨.polynomial 4, [6, 24, 67, 12, 33], ⟨234, true, (1862/15625)⟩⟩, ⟨.polynomial 5, [7, 4, 68, 60, 30], ⟨235, true, (12331/62500)⟩⟩, ⟨.polynomial 9, [14, 59, 67, 64, 39], ⟨146, true, (20131/125000)⟩⟩, ⟨.polynomial 10, [16, 60, 68, 62, 40], ⟨156, true, (53571/500000)⟩⟩, ⟨.polynomial 11, [6, 7, 77, 71, 38], ⟨38, true, (29171/250000)⟩⟩, ⟨.polynomial 12, [78, 51, 5, 52, 24], ⟨78, true, (122847/1000000)⟩⟩]
def state9 : List Endpoint := [⟨78, true, (122847/1000000)⟩, ⟨38, true, (29171/250000)⟩, ⟨156, true, (53571/500000)⟩, ⟨146, true, (20131/125000)⟩, ⟨235, true, (12331/62500)⟩, ⟨234, true, (1862/15625)⟩, ⟨68, true, (27027/200000)⟩, ⟨36, true, (55461/500000)⟩] ++ kept9
theorem checked9 : replayWithCorners facts clauses kept9 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.polynomial 13, [20, 54, 10, 58, 34], ⟨259, true, (121287/1000000)⟩⟩, ⟨.polynomial 18, [66, 73, 23, 6, 65, 19, 43], ⟨137, true, (36047/200000)⟩⟩, ⟨.polynomial 23, [7, 24, 20, 66, 14, 62, 38], ⟨257, true, (128783/1000000)⟩⟩, ⟨.polynomial 24, [12, 80, 82, 66, 4, 5, 51], ⟨168, true, (120163/1000000)⟩⟩, ⟨.polynomial 48, [83, 31, 36, 81, 82, 0, 48], ⟨156, true, (11749/100000)⟩⟩, ⟨.polynomial 29, [86, 5, 60], ⟨48, true, (308847/1000000)⟩⟩, ⟨.polynomial 49, [19, 35], ⟨15, true, (30361/250000)⟩⟩, ⟨.polynomial 35, [63, 35], ⟨248, true, (116181/1000000)⟩⟩]
def state10 : List Endpoint := [⟨248, true, (116181/1000000)⟩, ⟨15, true, (30361/250000)⟩, ⟨48, true, (308847/1000000)⟩, ⟨156, true, (11749/100000)⟩, ⟨168, true, (120163/1000000)⟩, ⟨257, true, (128783/1000000)⟩, ⟨137, true, (36047/200000)⟩, ⟨259, true, (121287/1000000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.polynomial 50, [19, 50], ⟨256, true, (52339/500000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 1,9, true⟩, [59, 0, 89, 93, 85, 19, 63], ⟨169, true, (15181/125000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 5,7, true⟩, [59, 80, 84, 94, 24, 7, 33], ⟨567, true, (140349/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,5, false⟩, [58, 74, 88, 18, 27, 80, 72], ⟨456, true, (179183/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 0,8, false⟩, [58, 0, 92, 94, 6, 91], ⟨68, true, (67583/500000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 2,3, false⟩, [58, 9, 0, 90, 99, 25, 86], ⟨236, true, (132657/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 5,9, false⟩, [57, 77, 85, 0, 13, 45, 68], ⟨569, true, (100569/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 3,8, false⟩, [57, 75, 12, 87, 88, 81, 24], ⟨378, true, (15181/125000)⟩⟩]
def state11 : List Endpoint := [⟨378, true, (15181/125000)⟩, ⟨569, true, (100569/1000000)⟩, ⟨236, true, (132657/1000000)⟩, ⟨68, true, (67583/500000)⟩, ⟨456, true, (179183/1000000)⟩, ⟨567, true, (140349/1000000)⟩, ⟨169, true, (15181/125000)⟩, ⟨256, true, (52339/500000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.barycentric ⟨(2,4,6), 7, 5,9, false⟩, [44, 73, 40, 88, 15, 74, 1], ⟨579, true, (19717/200000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 3,7, false⟩, [55, 7, 87, 88, 38, 15, 79], ⟨367, true, (13859/125000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,6, true⟩, [55, 78, 82, 85, 4, 29, 9], ⟨267, true, (145159/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 1,6, false⟩, [56, 79, 83, 86, 82, 22, 14], ⟨167, true, (108297/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,6), 7, 5,1, false⟩, [46, 77, 2, 87, 85, 81, 15], ⟨157, true, (80953/500000)⟩⟩, ⟨.barycentric ⟨(5,6,8), 7, 0,8, false⟩, [46, 73, 74, 10, 100, 8], ⟨78, true, (122851/1000000)⟩⟩, ⟨.barycentric ⟨(5,6,8), 7, 2,3, false⟩, [47, 74, 75, 11, 26, 8, 95], ⟨237, true, (14291/125000)⟩⟩, ⟨.polynomial 36, [41, 61], ⟨249, true, (197377/500000)⟩⟩]
def state12 : List Endpoint := [⟨249, true, (197377/500000)⟩, ⟨237, true, (14291/125000)⟩, ⟨78, true, (122851/1000000)⟩, ⟨157, true, (80953/500000)⟩, ⟨167, true, (108297/1000000)⟩, ⟨267, true, (145159/1000000)⟩, ⟨367, true, (13859/125000)⟩, ⟨579, true, (19717/200000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def kept13 : List Endpoint := [⟨249, true, (197377/500000)⟩, ⟨237, true, (14291/125000)⟩, ⟨78, true, (122851/1000000)⟩, ⟨157, true, (80953/500000)⟩, ⟨167, true, (108297/1000000)⟩, ⟨267, true, (145159/1000000)⟩, ⟨579, true, (19717/200000)⟩, ⟨378, true, (15181/125000)⟩, ⟨236, true, (132657/1000000)⟩, ⟨68, true, (67583/500000)⟩, ⟨567, true, (140349/1000000)⟩, ⟨169, true, (15181/125000)⟩, ⟨256, true, (52339/500000)⟩, ⟨248, true, (116181/1000000)⟩, ⟨15, true, (30361/250000)⟩, ⟨156, true, (11749/100000)⟩, ⟨38, true, (29171/250000)⟩, ⟨234, true, (1862/15625)⟩, ⟨568, false, (627687/1000000)⟩, ⟨346, false, (342443/500000)⟩, ⟨246, false, (597/1000)⟩, ⟨57, false, (597/1000)⟩, ⟨359, true, (11843/100000)⟩, ⟨589, true, (106073/1000000)⟩, ⟨158, false, (52059629949/63001000000)⟩, ⟨149, false, (321200918117/605000000000)⟩, ⟨138, false, (69/100)⟩, ⟨134, false, (220/251)⟩, ⟨345, false, (141208199/251000000)⟩, ⟨129, false, (142668919/251000000)⟩, ⟨128, false, (52743206361/63001000000)⟩, ⟨258, false, (2908323117/3465055000)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (41580/63001)⟩, ⟨89, false, (220/251)⟩, ⟨18, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨35, false, (220/251)⟩, ⟨29, false, (3015767497713/5500000000000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨678, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (109791801/251000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (109791801/251000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked13 : references state12 [0, 1, 2, 3, 4, 5, 7, 8, 10, 11, 13, 14, 15, 16, 17, 19, 25, 29, 49, 50, 52, 53, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 72, 73, 74, 75, 76, 77, 78, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 94, 95, 96, 97, 98, 99, 100, 101, 103, 104, 105, 106, 108, 109, 110] = some kept13 := by decide +kernel

def steps13 : List Step := [⟨.polynomial 38, [45, 4], ⟨124, true, (708147/1000000)⟩⟩, ⟨.polynomial 51, [70, 67, 13], ⟨25, true, (145339/500000)⟩⟩, ⟨.polynomial 42, [68, 64, 12], ⟨57, true, (326349/1000000)⟩⟩, ⟨.polynomial 43, [67, 65, 7], ⟨17, true, (294297/1000000)⟩⟩, ⟨.polynomial 44, [12, 62, 55], ⟨123, true, (318657/1000000)⟩⟩, ⟨.polynomial 45, [64, 10, 50], ⟨246, true, (331159/1000000)⟩⟩, ⟨.polynomial 46, [64, 63, 17], ⟨129, true, (38431/125000)⟩⟩, ⟨.polynomial 47, [59, 14, 50], ⟨358, true, (38431/125000)⟩⟩]
def state13 : List Endpoint := [⟨358, true, (38431/125000)⟩, ⟨129, true, (38431/125000)⟩, ⟨246, true, (331159/1000000)⟩, ⟨123, true, (318657/1000000)⟩, ⟨17, true, (294297/1000000)⟩, ⟨57, true, (326349/1000000)⟩, ⟨25, true, (145339/500000)⟩, ⟨124, true, (708147/1000000)⟩] ++ kept13
theorem checked13 : replayWithCorners facts clauses kept13 steps13 = some state13 := by
  decide +kernel

def steps14 : List Step := [⟨.polynomial 1, [79, 73, 6, 24, 46], ⟨28, true, (112333/1000000)⟩⟩, ⟨.polynomial 52, [26, 67, 4, 3, 41], ⟨236, true, (133039/1000000)⟩⟩, ⟨.polynomial 4, [5, 23, 70, 9, 40], ⟨234, true, (15361/125000)⟩⟩, ⟨.polynomial 5, [6, 3, 71, 64, 37], ⟨235, true, (100471/500000)⟩⟩, ⟨.polynomial 53, [26, 35, 77, 56, 36], ⟨59, true, (1464/15625)⟩⟩, ⟨.polynomial 9, [12, 64, 71, 69, 47], ⟨146, true, (161423/1000000)⟩⟩, ⟨.polynomial 11, [5, 6, 79, 74, 45], ⟨38, true, (29511/250000)⟩⟩, ⟨.polynomial 13, [15, 59, 8, 61, 40], ⟨259, true, (24601/200000)⟩⟩]
def state14 : List Endpoint := [⟨259, true, (24601/200000)⟩, ⟨38, true, (29511/250000)⟩, ⟨146, true, (161423/1000000)⟩, ⟨59, true, (1464/15625)⟩, ⟨235, true, (100471/500000)⟩, ⟨234, true, (15361/125000)⟩, ⟨236, true, (133039/1000000)⟩, ⟨28, true, (112333/1000000)⟩] ++ state13
theorem checked14 : replayWithCorners facts clauses state13 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.polynomial 18, [69, 75, 19, 5, 68, 15, 49], ⟨137, true, (183237/1000000)⟩⟩, ⟨.polynomial 23, [6, 20, 16, 69, 12, 65, 44], ⟨257, true, (2057/15625)⟩⟩, ⟨.polynomial 24, [10, 82, 83, 69, 3, 33, 56], ⟨168, true, (122081/1000000)⟩⟩, ⟨.polynomial 48, [84, 30, 42, 83, 6, 0, 54], ⟨156, true, (60233/500000)⟩⟩, ⟨.polynomial 31, [10, 78, 71], ⟨123, true, (319039/1000000)⟩⟩, ⟨.polynomial 49, [17, 42], ⟨15, true, (122551/1000000)⟩⟩, ⟨.polynomial 50, [16, 55], ⟨256, true, (26949/250000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 1,9, true⟩, [63, 0, 89, 92, 86, 16, 67], ⟨169, true, (121903/1000000)⟩⟩]
def state15 : List Endpoint := [⟨169, true, (121903/1000000)⟩, ⟨256, true, (26949/250000)⟩, ⟨15, true, (122551/1000000)⟩, ⟨123, true, (319039/1000000)⟩, ⟨156, true, (60233/500000)⟩, ⟨168, true, (122081/1000000)⟩, ⟨257, true, (2057/15625)⟩, ⟨137, true, (183237/1000000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.barycentric ⟨(0,2,9), 6, 5,7, true⟩, [63, 81, 85, 93, 21, 6, 30], ⟨567, true, (142823/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 2,3, false⟩, [61, 6, 34, 89, 96, 4, 85], ⟨236, true, (5343/40000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 5,9, false⟩, [60, 77, 84, 0, 10, 48, 70], ⟨569, true, (100811/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 3,8, false⟩, [60, 75, 9, 86, 87, 81, 19], ⟨378, true, (121903/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 2,3, false⟩, [60, 14, 86, 22, 17, 7], ⟨236, true, (133579/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,6), 7, 5,9, false⟩, [49, 74, 34, 88, 13, 75, 2], ⟨579, true, (9889/100000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 3,7, false⟩, [59, 6, 87, 88, 31, 13, 80], ⟨367, true, (56169/500000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,6, true⟩, [59, 79, 83, 86, 2, 25, 8], ⟨267, true, (74491/500000)⟩⟩]
def state16 : List Endpoint := [⟨267, true, (74491/500000)⟩, ⟨367, true, (56169/500000)⟩, ⟨579, true, (9889/100000)⟩, ⟨236, true, (133579/1000000)⟩, ⟨378, true, (121903/1000000)⟩, ⟨569, true, (100811/1000000)⟩, ⟨236, true, (5343/40000)⟩, ⟨567, true, (142823/1000000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def kept17 : List Endpoint := [⟨267, true, (74491/500000)⟩, ⟨367, true, (56169/500000)⟩, ⟨579, true, (9889/100000)⟩, ⟨236, true, (133579/1000000)⟩, ⟨378, true, (121903/1000000)⟩, ⟨567, true, (142823/1000000)⟩, ⟨169, true, (121903/1000000)⟩, ⟨256, true, (26949/250000)⟩, ⟨15, true, (122551/1000000)⟩, ⟨156, true, (60233/500000)⟩, ⟨38, true, (29511/250000)⟩, ⟨146, true, (161423/1000000)⟩, ⟨59, true, (1464/15625)⟩, ⟨235, true, (100471/500000)⟩, ⟨234, true, (15361/125000)⟩, ⟨78, true, (122851/1000000)⟩, ⟨68, true, (67583/500000)⟩, ⟨248, true, (116181/1000000)⟩, ⟨568, false, (627687/1000000)⟩, ⟨346, false, (342443/500000)⟩, ⟨57, false, (597/1000)⟩, ⟨158, false, (52059629949/63001000000)⟩, ⟨138, false, (69/100)⟩, ⟨134, false, (220/251)⟩, ⟨345, false, (141208199/251000000)⟩, ⟨129, false, (142668919/251000000)⟩, ⟨128, false, (52743206361/63001000000)⟩, ⟨258, false, (2908323117/3465055000)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (41580/63001)⟩, ⟨89, false, (220/251)⟩, ⟨45, false, (69/100)⟩, ⟨35, false, (220/251)⟩, ⟨29, false, (3015767497713/5500000000000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨678, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (109791801/251000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (109791801/251000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked17 : references state16 [0, 1, 2, 3, 4, 7, 8, 9, 10, 12, 17, 18, 19, 20, 21, 34, 41, 45, 50, 51, 53, 56, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103] = some kept17 := by decide +kernel

def steps17 : List Step := [⟨.barycentric ⟨(3,4,5), 7, 1,6, false⟩, [24, 43, 47, 50, 46, 11, 9], ⟨167, true, (108851/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,6), 7, 5,1, false⟩, [20, 41, 2, 51, 49, 45, 10], ⟨157, true, (164003/1000000)⟩⟩, ⟨.barycentric ⟨(5,6,8), 7, 2,3, false⟩, [20, 39, 40, 7, 15, 5, 57], ⟨237, true, (23001/200000)⟩⟩, ⟨.polynomial 38, [43, 2], ⟨124, true, (708701/1000000)⟩⟩, ⟨.polynomial 51, [68, 65, 11], ⟨25, true, (73449/250000)⟩⟩, ⟨.polynomial 42, [66, 62, 10], ⟨57, true, (328823/1000000)⟩⟩, ⟨.polynomial 43, [65, 63, 5], ⟨17, true, (294851/1000000)⟩⟩, ⟨.polynomial 44, [10, 60, 53], ⟨123, true, (319579/1000000)⟩⟩]
def state17 : List Endpoint := [⟨123, true, (319579/1000000)⟩, ⟨17, true, (294851/1000000)⟩, ⟨57, true, (328823/1000000)⟩, ⟨25, true, (73449/250000)⟩, ⟨124, true, (708701/1000000)⟩, ⟨237, true, (23001/200000)⟩, ⟨157, true, (164003/1000000)⟩, ⟨167, true, (108851/1000000)⟩] ++ kept17
theorem checked17 : replayWithCorners facts clauses kept17 steps17 = some state17 := by
  decide +kernel

def steps18 : List Step := [⟨.polynomial 45, [62, 8, 48], ⟨246, true, (167491/500000)⟩⟩, ⟨.polynomial 46, [62, 61, 15], ⟨129, true, (307903/1000000)⟩⟩, ⟨.polynomial 47, [57, 14, 48], ⟨358, true, (307903/1000000)⟩⟩, ⟨.polynomial 1, [77, 71, 6, 21, 44], ⟨28, true, (28301/250000)⟩⟩, ⟨.polynomial 52, [26, 65, 4, 3, 40], ⟨236, true, (16897/125000)⟩⟩, ⟨.polynomial 4, [5, 30, 68, 9, 39], ⟨234, true, (123077/1000000)⟩⟩, ⟨.polynomial 5, [6, 3, 69, 62, 36], ⟨235, true, (50391/250000)⟩⟩, ⟨.polynomial 6, [75, 56, 27, 57, 47], ⟨589, true, (106167/1000000)⟩⟩]
def state18 : List Endpoint := [⟨589, true, (106167/1000000)⟩, ⟨235, true, (50391/250000)⟩, ⟨234, true, (123077/1000000)⟩, ⟨236, true, (16897/125000)⟩, ⟨28, true, (28301/250000)⟩, ⟨358, true, (307903/1000000)⟩, ⟨129, true, (307903/1000000)⟩, ⟨246, true, (167491/500000)⟩] ++ state17
theorem checked18 : replayWithCorners facts clauses state17 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.polynomial 53, [24, 0, 76, 55, 37], ⟨59, true, (23463/250000)⟩⟩, ⟨.polynomial 9, [13, 63, 70, 68, 47], ⟨146, true, (161501/1000000)⟩⟩, ⟨.polynomial 11, [6, 7, 78, 73, 45], ⟨38, true, (4737/40000)⟩⟩, ⟨.polynomial 18, [67, 73, 17, 5, 66, 15, 48], ⟨137, true, (18373/100000)⟩⟩, ⟨.polynomial 23, [6, 18, 16, 67, 12, 63, 43], ⟨257, true, (66067/500000)⟩⟩, ⟨.polynomial 24, [10, 80, 81, 67, 2, 30, 54], ⟨168, true, (61291/500000)⟩⟩, ⟨.polynomial 48, [82, 28, 6, 81, 5, 0, 53], ⟨156, true, (7557/62500)⟩⟩, ⟨.polynomial 31, [10, 76, 69], ⟨123, true, (40147/125000)⟩⟩]
def state19 : List Endpoint := [⟨123, true, (40147/125000)⟩, ⟨156, true, (7557/62500)⟩, ⟨168, true, (61291/500000)⟩, ⟨257, true, (66067/500000)⟩, ⟨137, true, (18373/100000)⟩, ⟨38, true, (4737/40000)⟩, ⟨146, true, (161501/1000000)⟩, ⟨59, true, (23463/250000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.polynomial 49, [17, 44], ⟨15, true, (61391/500000)⟩⟩, ⟨.polynomial 50, [16, 54], ⟨256, true, (109041/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 1,9, true⟩, [61, 0, 87, 90, 84, 16, 65], ⟨169, true, (24393/200000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 5,7, true⟩, [61, 79, 83, 91, 21, 6, 29], ⟨567, true, (143527/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 3,8, false⟩, [57, 71, 7, 82, 83, 77, 17], ⟨378, true, (24393/200000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 2,3, false⟩, [57, 11, 82, 20, 15, 5], ⟨236, true, (135807/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 3,7, false⟩, [55, 3, 82, 83, 27, 10, 75], ⟨367, true, (56283/500000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,6, true⟩, [55, 74, 78, 81, 1, 22, 5], ⟨267, true, (30163/200000)⟩⟩]
def state20 : List Endpoint := [⟨267, true, (30163/200000)⟩, ⟨367, true, (56283/500000)⟩, ⟨236, true, (135807/1000000)⟩, ⟨378, true, (24393/200000)⟩, ⟨567, true, (143527/1000000)⟩, ⟨169, true, (24393/200000)⟩, ⟨256, true, (109041/1000000)⟩, ⟨15, true, (61391/500000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def kept21 : List Endpoint := [⟨267, true, (30163/200000)⟩, ⟨367, true, (56283/500000)⟩, ⟨236, true, (135807/1000000)⟩, ⟨378, true, (24393/200000)⟩, ⟨567, true, (143527/1000000)⟩, ⟨169, true, (24393/200000)⟩, ⟨256, true, (109041/1000000)⟩, ⟨15, true, (61391/500000)⟩, ⟨156, true, (7557/62500)⟩, ⟨38, true, (4737/40000)⟩, ⟨146, true, (161501/1000000)⟩, ⟨59, true, (23463/250000)⟩, ⟨235, true, (50391/250000)⟩, ⟨234, true, (123077/1000000)⟩, ⟨78, true, (122851/1000000)⟩, ⟨68, true, (67583/500000)⟩, ⟨248, true, (116181/1000000)⟩, ⟨568, false, (627687/1000000)⟩, ⟨346, false, (342443/500000)⟩, ⟨57, false, (597/1000)⟩, ⟨158, false, (52059629949/63001000000)⟩, ⟨134, false, (220/251)⟩, ⟨345, false, (141208199/251000000)⟩, ⟨129, false, (142668919/251000000)⟩, ⟨128, false, (52743206361/63001000000)⟩, ⟨258, false, (2908323117/3465055000)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (41580/63001)⟩, ⟨89, false, (220/251)⟩, ⟨45, false, (69/100)⟩, ⟨35, false, (220/251)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨678, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (109791801/251000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (109791801/251000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked21 : references state20 [0, 1, 2, 3, 4, 5, 6, 7, 9, 13, 14, 15, 17, 18, 47, 48, 49, 50, 51, 52, 53, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98] = some kept21 := by decide +kernel

def steps21 : List Step := [⟨.barycentric ⟨(3,4,5), 7, 1,6, false⟩, [22, 40, 44, 47, 43, 10, 8], ⟨167, true, (108937/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,6), 7, 5,1, false⟩, [19, 38, 2, 48, 46, 42, 9], ⟨157, true, (41079/250000)⟩⟩, ⟨.barycentric ⟨(5,6,8), 7, 2,3, false⟩, [19, 36, 37, 6, 14, 4, 54], ⟨237, true, (115427/1000000)⟩⟩, ⟨.polynomial 38, [40, 2], ⟨124, true, (708787/1000000)⟩⟩, ⟨.polynomial 51, [64, 61, 10], ⟨25, true, (295041/1000000)⟩⟩, ⟨.polynomial 43, [60, 58, 4], ⟨17, true, (294937/1000000)⟩⟩, ⟨.polynomial 44, [8, 56, 49], ⟨123, true, (321807/1000000)⟩⟩, ⟨.polynomial 45, [58, 7, 44], ⟨246, true, (67363/200000)⟩⟩]
def state21 : List Endpoint := [⟨246, true, (67363/200000)⟩, ⟨123, true, (321807/1000000)⟩, ⟨17, true, (294937/1000000)⟩, ⟨25, true, (295041/1000000)⟩, ⟨124, true, (708787/1000000)⟩, ⟨237, true, (115427/1000000)⟩, ⟨157, true, (41079/250000)⟩, ⟨167, true, (108937/1000000)⟩] ++ kept21
theorem checked21 : replayWithCorners facts clauses kept21 steps21 = some state21 := by
  decide +kernel

def steps22 : List Step := [⟨.polynomial 46, [58, 57, 13], ⟨129, true, (61593/200000)⟩⟩, ⟨.polynomial 47, [53, 12, 44], ⟨358, true, (61593/200000)⟩⟩, ⟨.polynomial 1, [72, 66, 5, 19, 41], ⟨28, true, (227/2000)⟩⟩, ⟨.polynomial 52, [24, 61, 4, 3, 37], ⟨236, true, (136721/1000000)⟩⟩, ⟨.polynomial 4, [5, 28, 64, 8, 36], ⟨234, true, (30849/250000)⟩⟩, ⟨.polynomial 6, [69, 51, 24, 52, 43], ⟨589, true, (26547/250000)⟩⟩, ⟨.polynomial 53, [21, 0, 70, 50, 34], ⟨59, true, (23471/250000)⟩⟩, ⟨.polynomial 9, [11, 58, 65, 63, 43], ⟨146, true, (161513/1000000)⟩⟩]
def state22 : List Endpoint := [⟨146, true, (161513/1000000)⟩, ⟨59, true, (23471/250000)⟩, ⟨589, true, (26547/250000)⟩, ⟨234, true, (30849/250000)⟩, ⟨236, true, (136721/1000000)⟩, ⟨28, true, (227/2000)⟩, ⟨358, true, (61593/200000)⟩, ⟨129, true, (61593/200000)⟩] ++ state21
theorem checked22 : replayWithCorners facts clauses state21 steps22 = some state22 := by
  decide +kernel

def steps23 : List Step := [⟨.polynomial 11, [5, 6, 72, 68, 41], ⟨38, true, (59271/500000)⟩⟩, ⟨.polynomial 18, [62, 68, 15, 4, 61, 13, 44], ⟨137, true, (183873/1000000)⟩⟩, ⟨.polynomial 23, [5, 16, 14, 62, 11, 58, 39], ⟨257, true, (132483/1000000)⟩⟩, ⟨.polynomial 24, [9, 74, 75, 62, 2, 27, 50], ⟨168, true, (24533/200000)⟩⟩, ⟨.polynomial 48, [76, 25, 6, 75, 5, 0, 49], ⟨156, true, (7561/62500)⟩⟩, ⟨.polynomial 31, [9, 71, 64], ⟨123, true, (322721/1000000)⟩⟩, ⟨.polynomial 49, [16, 41], ⟨15, true, (61409/500000)⟩⟩, ⟨.polynomial 50, [15, 50], ⟨256, true, (109637/1000000)⟩⟩]
def state23 : List Endpoint := [⟨256, true, (109637/1000000)⟩, ⟨15, true, (61409/500000)⟩, ⟨123, true, (322721/1000000)⟩, ⟨156, true, (7561/62500)⟩, ⟨168, true, (24533/200000)⟩, ⟨257, true, (132483/1000000)⟩, ⟨137, true, (183873/1000000)⟩, ⟨38, true, (59271/500000)⟩] ++ state22
theorem checked23 : replayWithCorners facts clauses state22 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.barycentric ⟨(0,2,5), 6, 1,9, true⟩, [56, 0, 81, 84, 78, 15, 60], ⟨169, true, (121973/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 3,8, false⟩, [52, 65, 6, 76, 77, 71, 15], ⟨378, true, (121973/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 2,3, false⟩, [52, 10, 76, 18, 13, 4], ⟨236, true, (68553/500000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 3,7, false⟩, [50, 2, 76, 77, 24, 9, 69], ⟨367, true, (2817/25000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,6, true⟩, [50, 68, 72, 75, 1, 20, 4], ⟨267, true, (37933/250000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 1,6, false⟩, [51, 69, 73, 76, 72, 13, 8], ⟨167, true, (2179/20000)⟩⟩, ⟨.barycentric ⟨(3,4,6), 7, 5,1, false⟩, [48, 67, 2, 77, 75, 71, 9], ⟨157, true, (164361/1000000)⟩⟩, ⟨.polynomial 38, [68, 1], ⟨124, true, (443/625)⟩⟩]
def state24 : List Endpoint := [⟨124, true, (443/625)⟩, ⟨157, true, (164361/1000000)⟩, ⟨167, true, (2179/20000)⟩, ⟨267, true, (37933/250000)⟩, ⟨367, true, (2817/25000)⟩, ⟨236, true, (68553/500000)⟩, ⟨378, true, (121973/1000000)⟩, ⟨169, true, (121973/1000000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def kept25 : List Endpoint := [⟨124, true, (443/625)⟩, ⟨157, true, (164361/1000000)⟩, ⟨267, true, (37933/250000)⟩, ⟨236, true, (68553/500000)⟩, ⟨378, true, (121973/1000000)⟩, ⟨169, true, (121973/1000000)⟩, ⟨256, true, (109637/1000000)⟩, ⟨15, true, (61409/500000)⟩, ⟨156, true, (7561/62500)⟩, ⟨38, true, (59271/500000)⟩, ⟨59, true, (23471/250000)⟩, ⟨234, true, (30849/250000)⟩, ⟨78, true, (122851/1000000)⟩, ⟨68, true, (67583/500000)⟩, ⟨248, true, (116181/1000000)⟩, ⟨158, false, (52059629949/63001000000)⟩, ⟨134, false, (220/251)⟩, ⟨345, false, (141208199/251000000)⟩, ⟨128, false, (52743206361/63001000000)⟩, ⟨258, false, (2908323117/3465055000)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (41580/63001)⟩, ⟨89, false, (220/251)⟩, ⟨45, false, (69/100)⟩, ⟨35, false, (220/251)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (109791801/251000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked25 : references state24 [0, 1, 3, 5, 6, 7, 8, 9, 11, 15, 17, 19, 46, 47, 48, 52, 53, 54, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 67, 68, 69, 70, 71, 72, 75, 76, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94] = some kept25 := by decide +kernel

def steps25 : List Step := [⟨.polynomial 51, [50, 47, 6], ⟨25, true, (295637/1000000)⟩⟩, ⟨.polynomial 44, [4, 41, 35], ⟨123, true, (161553/500000)⟩⟩, ⟨.polynomial 45, [43, 4, 32], ⟨246, true, (84433/250000)⟩⟩, ⟨.polynomial 46, [43, 42, 8], ⟨129, true, (307973/1000000)⟩⟩, ⟨.polynomial 47, [39, 8, 32], ⟨358, true, (307973/1000000)⟩⟩, ⟨.polynomial 1, [57, 51, 4, 14, 30], ⟨28, true, (5681/50000)⟩⟩, ⟨.polynomial 52, [17, 46, 4, 3, 26], ⟨236, true, (17199/125000)⟩⟩, ⟨.polynomial 4, [5, 21, 49, 7, 25], ⟨234, true, (61789/500000)⟩⟩]
def state25 : List Endpoint := [⟨234, true, (61789/500000)⟩, ⟨236, true, (17199/125000)⟩, ⟨28, true, (5681/50000)⟩, ⟨358, true, (307973/1000000)⟩, ⟨129, true, (307973/1000000)⟩, ⟨246, true, (84433/250000)⟩, ⟨123, true, (161553/500000)⟩, ⟨25, true, (295637/1000000)⟩] ++ kept25
theorem checked25 : replayWithCorners facts clauses kept25 steps25 = some state25 := by
  decide +kernel

def steps26 : List Step := [⟨.polynomial 6, [54, 39, 18, 40, 32], ⟨589, true, (106193/1000000)⟩⟩, ⟨.polynomial 53, [16, 0, 55, 38, 24], ⟨59, true, (9389/100000)⟩⟩, ⟨.polynomial 9, [10, 44, 50, 48, 32], ⟨146, true, (32303/200000)⟩⟩, ⟨.polynomial 11, [5, 6, 57, 53, 30], ⟨38, true, (118587/1000000)⟩⟩, ⟨.polynomial 23, [4, 13, 12, 47, 10, 45, 28], ⟨257, true, (132663/1000000)⟩⟩, ⟨.polynomial 24, [8, 58, 59, 47, 1, 21, 38], ⟨168, true, (122681/1000000)⟩⟩, ⟨.polynomial 48, [60, 19, 5, 59, 4, 0, 37], ⟨156, true, (60493/500000)⟩⟩, ⟨.polynomial 28, [64, 60, 4], ⟨14, true, (69503/200000)⟩⟩]
def state26 : List Endpoint := [⟨14, true, (69503/200000)⟩, ⟨156, true, (60493/500000)⟩, ⟨168, true, (122681/1000000)⟩, ⟨257, true, (132663/1000000)⟩, ⟨38, true, (118587/1000000)⟩, ⟨146, true, (32303/200000)⟩, ⟨59, true, (9389/100000)⟩, ⟨589, true, (106193/1000000)⟩] ++ state25
theorem checked26 : replayWithCorners facts clauses state25 steps26 = some state26 := by
  decide +kernel

def steps27 : List Step := [⟨.polynomial 31, [9, 56, 50], ⟨123, true, (40449/125000)⟩⟩, ⟨.polynomial 50, [14, 38], ⟨256, true, (6871/62500)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 1,9, true⟩, [44, 0, 65, 68, 62, 14, 47], ⟨169, true, (60987/500000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 3,8, false⟩, [40, 52, 6, 60, 61, 55, 14], ⟨378, true, (60987/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 2,3, false⟩, [40, 9, 60, 17, 12, 3], ⟨236, true, (137799/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,6, true⟩, [38, 54, 56, 58, 0, 18, 3], ⟨267, true, (76099/500000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 1,6, false⟩, [39, 55, 57, 59, 56, 11, 7], ⟨167, true, (13619/125000)⟩⟩, ⟨.polynomial 38, [53, 0], ⟨124, true, (354401/500000)⟩⟩]
def state27 : List Endpoint := [⟨124, true, (354401/500000)⟩, ⟨167, true, (13619/125000)⟩, ⟨267, true, (76099/500000)⟩, ⟨236, true, (137799/1000000)⟩, ⟨378, true, (60987/500000)⟩, ⟨169, true, (60987/500000)⟩, ⟨256, true, (6871/62500)⟩, ⟨123, true, (40449/125000)⟩] ++ state26
theorem checked27 : replayWithCorners facts clauses state26 steps27 = some state27 := by
  decide +kernel

def kept28 : List Endpoint := [⟨124, true, (354401/500000)⟩, ⟨167, true, (13619/125000)⟩, ⟨267, true, (76099/500000)⟩, ⟨236, true, (137799/1000000)⟩, ⟨378, true, (60987/500000)⟩, ⟨169, true, (60987/500000)⟩, ⟨256, true, (6871/62500)⟩, ⟨14, true, (69503/200000)⟩, ⟨156, true, (60493/500000)⟩, ⟨38, true, (118587/1000000)⟩, ⟨146, true, (32303/200000)⟩, ⟨59, true, (9389/100000)⟩, ⟨589, true, (106193/1000000)⟩, ⟨234, true, (61789/500000)⟩, ⟨78, true, (122851/1000000)⟩, ⟨68, true, (67583/500000)⟩, ⟨248, true, (116181/1000000)⟩, ⟨345, false, (141208199/251000000)⟩, ⟨128, false, (52743206361/63001000000)⟩, ⟨258, false, (2908323117/3465055000)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨89, false, (220/251)⟩, ⟨35, false, (220/251)⟩, ⟨24, false, (69/100)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked28 : references state27 [0, 1, 2, 3, 4, 5, 6, 8, 9, 12, 13, 14, 15, 16, 36, 37, 38, 41, 42, 43, 44, 45, 47, 49, 51, 52, 53, 54, 57, 58, 59, 60, 61, 63, 64, 65, 66, 67, 69, 70, 71, 72, 74, 75, 76] = some kept28 := by decide +kernel

def steps28 : List Step := [⟨.polynomial 51, [42, 40, 6], ⟨25, true, (4624/15625)⟩⟩, ⟨.polynomial 43, [39, 38, 2], ⟨17, true, (36869/125000)⟩⟩, ⟨.polynomial 44, [5, 36, 31], ⟨123, true, (323799/1000000)⟩⟩, ⟨.polynomial 45, [38, 5, 30], ⟨246, true, (169099/500000)⟩⟩, ⟨.polynomial 46, [38, 37, 9], ⟨129, true, (153987/500000)⟩⟩, ⟨.polynomial 47, [35, 9, 30], ⟨358, true, (153987/500000)⟩⟩, ⟨.polynomial 1, [50, 45, 5, 15, 29], ⟨28, true, (4547/40000)⟩⟩, ⟨.polynomial 52, [20, 41, 4, 3, 27], ⟨236, true, (138051/1000000)⟩⟩]
def state28 : List Endpoint := [⟨236, true, (138051/1000000)⟩, ⟨28, true, (4547/40000)⟩, ⟨358, true, (153987/500000)⟩, ⟨129, true, (153987/500000)⟩, ⟨246, true, (169099/500000)⟩, ⟨123, true, (323799/1000000)⟩, ⟨17, true, (36869/125000)⟩, ⟨25, true, (4624/15625)⟩] ++ kept28
theorem checked28 : replayWithCorners facts clauses kept28 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.polynomial 4, [5, 24, 44, 8, 26], ⟨234, true, (61837/500000)⟩⟩, ⟨.polynomial 54, [16, 44, 50, 9, 33], ⟨147, true, (142373/1000000)⟩⟩, ⟨.polynomial 11, [3, 4, 49, 46, 29], ⟨38, true, (118607/1000000)⟩⟩, ⟨.polynomial 24, [5, 49, 50, 40, 0, 19, 34], ⟨168, true, (24537/200000)⟩⟩, ⟨.polynomial 48, [51, 17, 24, 50, 23, 0, 34], ⟨156, true, (120987/1000000)⟩⟩, ⟨.polynomial 31, [5, 47, 42], ⟨123, true, (324051/1000000)⟩⟩, ⟨.polynomial 50, [10, 35], ⟨256, true, (110087/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 2,3, false⟩, [35, 25, 49, 11, 6, 1], ⟨236, true, (69079/500000)⟩⟩]
def state29 : List Endpoint := [⟨236, true, (69079/500000)⟩, ⟨256, true, (110087/1000000)⟩, ⟨123, true, (324051/1000000)⟩, ⟨156, true, (120987/1000000)⟩, ⟨168, true, (24537/200000)⟩, ⟨38, true, (118607/1000000)⟩, ⟨147, true, (142373/1000000)⟩, ⟨234, true, (61837/500000)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.barycentric ⟨(3,4,5), 7, 2,6, true⟩, [33, 44, 46, 48, 0, 12, 1], ⟨267, true, (38109/250000)⟩⟩, ⟨.polynomial 51, [59, 57, 2], ⟨25, true, (296087/1000000)⟩⟩, ⟨.polynomial 44, [2, 52, 47], ⟨123, true, (162079/500000)⟩⟩, ⟨.polynomial 45, [54, 2, 46], ⟨246, true, (84609/250000)⟩⟩, ⟨.polynomial 1, [64, 59, 2, 9, 43], ⟨28, true, (56851/500000)⟩⟩, ⟨.polynomial 52, [12, 55, 2, 1, 41], ⟨236, true, (138287/1000000)⟩⟩, ⟨.polynomial 4, [3, 38, 58, 22, 40], ⟨234, true, (30931/250000)⟩⟩, ⟨.polynomial 11, [2, 17, 62, 59, 42], ⟨38, true, (118617/1000000)⟩⟩]
def state30 : List Endpoint := [⟨38, true, (118617/1000000)⟩, ⟨234, true, (30931/250000)⟩, ⟨236, true, (138287/1000000)⟩, ⟨28, true, (56851/500000)⟩, ⟨246, true, (84609/250000)⟩, ⟨123, true, (162079/500000)⟩, ⟨25, true, (296087/1000000)⟩, ⟨267, true, (38109/250000)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

def kept31 : List Endpoint := [⟨38, true, (118617/1000000)⟩, ⟨234, true, (30931/250000)⟩, ⟨236, true, (138287/1000000)⟩, ⟨246, true, (84609/250000)⟩, ⟨156, true, (120987/1000000)⟩, ⟨147, true, (142373/1000000)⟩, ⟨358, true, (153987/500000)⟩, ⟨129, true, (153987/500000)⟩, ⟨17, true, (36869/125000)⟩, ⟨124, true, (354401/500000)⟩, ⟨146, true, (32303/200000)⟩, ⟨78, true, (122851/1000000)⟩, ⟨68, true, (67583/500000)⟩, ⟨248, true, (116181/1000000)⟩, ⟨345, false, (141208199/251000000)⟩, ⟨128, false, (52743206361/63001000000)⟩, ⟨258, false, (2908323117/3465055000)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨35, false, (220/251)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨56, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked31 : references state30 [0, 1, 2, 4, 11, 14, 18, 19, 22, 24, 34, 38, 39, 40, 41, 42, 43, 44, 45, 47, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 62, 63, 64, 66, 67, 68] = some kept31 := by decide +kernel

def steps31 : List Step := [⟨.polynomial 31, [2, 28, 23], ⟨123, true, (324287/1000000)⟩⟩, ⟨.polynomial 50, [4, 19], ⟨256, true, (22033/200000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 2,3, false⟩, [19, 12, 30, 5, 3, 1], ⟨236, true, (69171/500000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,6, true⟩, [17, 25, 27, 29, 0, 6, 1], ⟨267, true, (76279/500000)⟩⟩, ⟨.polynomial 51, [38, 37, 2], ⟨25, true, (59233/200000)⟩⟩, ⟨.polynomial 44, [2, 33, 28], ⟨123, true, (162171/500000)⟩⟩, ⟨.polynomial 45, [35, 2, 27], ⟨246, true, (169279/500000)⟩⟩, ⟨.polynomial 1, [43, 39, 2, 7, 26], ⟨28, true, (28429/250000)⟩⟩]
def state31 : List Endpoint := [⟨28, true, (28429/250000)⟩, ⟨246, true, (169279/500000)⟩, ⟨123, true, (162171/500000)⟩, ⟨25, true, (59233/200000)⟩, ⟨267, true, (76279/500000)⟩, ⟨236, true, (69171/500000)⟩, ⟨256, true, (22033/200000)⟩, ⟨123, true, (324287/1000000)⟩] ++ kept31
theorem checked31 : replayWithCorners facts clauses kept31 steps31 = some state31 := by
  decide +kernel

def steps32 : List Step := [⟨.polynomial 52, [9, 36, 2, 1, 25], ⟨236, true, (138409/1000000)⟩⟩, ⟨.polynomial 4, [3, 22, 39, 18, 24], ⟨234, true, (123749/1000000)⟩⟩, ⟨.polynomial 11, [2, 16, 42, 40, 26], ⟨38, true, (59311/500000)⟩⟩, ⟨.polynomial 24, [17, 42, 43, 34, 0, 15, 30], ⟨168, true, (1917/15625)⟩⟩, ⟨.polynomial 55, [43, 24, 0], ⟨18, true, (175427/500000)⟩⟩, ⟨.polynomial 31, [4, 41, 36], ⟨123, true, (324409/1000000)⟩⟩, ⟨.polynomial 50, [7, 32], ⟨256, true, (22041/200000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 2,3, false⟩, [32, 25, 43, 8, 5, 1], ⟨236, true, (138437/1000000)⟩⟩]
def state32 : List Endpoint := [⟨236, true, (138437/1000000)⟩, ⟨256, true, (22041/200000)⟩, ⟨123, true, (324409/1000000)⟩, ⟨18, true, (175427/500000)⟩, ⟨168, true, (1917/15625)⟩, ⟨38, true, (59311/500000)⟩, ⟨234, true, (123749/1000000)⟩, ⟨236, true, (138409/1000000)⟩] ++ state31
theorem checked32 : replayWithCorners facts clauses state31 steps32 = some state32 := by
  decide +kernel

def steps33 : List Step := [⟨.barycentric ⟨(3,4,5), 7, 2,6, true⟩, [30, 38, 40, 42, 0, 9, 1], ⟨267, true, (7631/50000)⟩⟩, ⟨.polynomial 44, [1, 45, 40], ⟨123, true, (324437/1000000)⟩⟩, ⟨.polynomial 45, [47, 1, 39], ⟨246, true, (16931/50000)⟩⟩, ⟨.polynomial 52, [9, 47, 1, 0, 36], ⟨236, true, (138471/1000000)⟩⟩, ⟨.polynomial 31, [0, 48, 43], ⟨123, true, (324471/1000000)⟩⟩]
def state33 : List Endpoint := [⟨123, true, (324471/1000000)⟩, ⟨236, true, (138471/1000000)⟩, ⟨246, true, (16931/50000)⟩, ⟨123, true, (324437/1000000)⟩, ⟨267, true, (7631/50000)⟩] ++ state32
theorem checked33 : replayWithCorners facts clauses state32 steps33 = some state33 := by
  decide +kernel

def factor0 : Polynomial := [(-1,[4, 11]), (1,[0, 4]), (1,[10]), (-1,[0, 10]), ((-347/500),[])]
def factor1 : Polynomial := [(1,[5, 10]), (-1,[0, 10]), ((-175427/500000),[])]
def factor2 : Polynomial := [(1,[2, 5]), (-1,[1, 5]), ((-324471/1000000),[])]
def factor3 : Polynomial := [(1,[5]), (-1,[1, 5]), (1,[1, 3]), ((-354401/500000),[])]
def factor4 : Polynomial := [(1,[1, 13]), (1,[5, 12]), (-1,[1, 5]), ((-153987/500000),[])]
def factor5 : Polynomial := [(-1,[4, 11]), (1,[2, 11]), (1,[10]), (-1,[2]), ((-153987/500000),[])]
def factor6 : Polynomial := [(1,[4, 13]), (1,[5, 12]), (-1,[4, 5]), (-1,[12]), ((-93/1000),[])]
def factor7 : Polynomial := [(1,[5, 6]), (-1,[0, 6]), ((-93/1000),[])]
def factor8 : Polynomial := [(-1,[2, 7]), (-1,[5, 6]), (1,[2, 5]), ((-93/1000),[])]
def factor9 : Polynomial := [(-1,[6, 11]), (1,[0, 6]), (1,[7, 10]), (-1,[0, 10]), ((-67583/500000),[])]
def factor10 : Polynomial := [(1,[5, 8]), (-1,[0, 8]), ((-36869/125000),[])]
def factor11 : Polynomial := [(-1,[9]), (-1,[5, 8]), (1,[5]), (1,[3, 8]), ((-142373/1000000),[])]
def factor12 : Polynomial := [(-1,[8, 11]), (1,[0, 8]), (1,[9, 10]), (-1,[0, 10]), ((-122851/1000000),[])]
def factor13 : Polynomial := [(-1,[6, 13]), (1,[1, 13]), (1,[7, 12]), (-1,[1, 7]), ((-93/1000),[])]
def factor14 : Polynomial := [(-1,[4, 9]), (1,[2, 9]), (1,[8]), (-1,[2]), ((-93/1000),[])]
def factor15 : Polynomial := [(1,[5]),(-1,[3])]
def factor16 : Polynomial := [(1,[3]), (-1,[11]), (-1,[2, 3]), (1,[2, 11]), ((-93/1000),[])]
def factor17 : Polynomial := [(1,[3]), (-1,[11]), (-1,[3, 4]), (1,[4, 11]), ((-93/1000),[])]
def factor18 : Polynomial := [(1,[4]), (-1,[12]), (-1,[3, 4]), (1,[3, 12]), ((-93/1000),[])]
def factor19 : Polynomial := [(1,[4]), (-1,[12]), (-1,[4, 5]), (1,[5, 12]), ((-93/1000),[])]
def factor20 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor21 : Polynomial := [(1,[3]),(-1,[3,1]),(-93/250,[])]
namespace CoordinateRelation22
def rel : Relation := Relation.quad (0,2,3,1) [6] false
end CoordinateRelation22
def factor22 : Polynomial := [(-1,[0, 1]), (1,[2, 5]), ((-449/1000),[])]
def factor23 : Polynomial := [(-1,[0, 1]), (1,[0, 2]), ((-93/1000),[])]
def factor24 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor25 : Polynomial := [(1,[2, 11]), (-1,[1, 11]), ((-93/1000),[])]
def factor26 : Polynomial := [(-1,[11]), (1,[2, 11]), (1,[3, 10]), (-1,[2, 3]), ((-93/1000),[])]
def factor27 : Polynomial := [(1,[2]),(-1,[4])]
def factor28 : Polynomial := [(1,[3, 10]), (-1,[1, 3]), ((-93/250),[])]
def factor29 : Polynomial := [(1,[4, 13]), (-1,[0, 4]), ((-93/250),[])]
def factor30 : Polynomial := [(1,[4]),(-1,[3])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13, factor14, factor15, factor16, factor17, factor18, factor19, factor20, factor21, factor22, factor23, factor24, factor25, factor26, factor27, factor28, factor29, factor30]
theorem coordinateFactors_hold (p : MixedPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state33, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
  · have he := hb (⟨58, true, (347/500)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,5,8) false hs (by decide) (by decide +kernel)
    change (((347/500):ℚ):ℝ) ≤ areaVars W (areaIndex (0,5,8)) at he
    rw [← hsg] at he
    unfold factor0
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨18, true, (175427/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,8) false hs (by decide) (by decide +kernel)
    change (((175427/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,8)) at he
    rw [← hsg] at he
    unfold factor1
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨123, true, (324471/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,1) true hs (by decide) (by decide +kernel)
    change (((324471/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,1)) at he
    rw [← hsg] at he
    unfold factor2
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨124, true, (354401/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,1) true hs (by decide) (by decide +kernel)
    change (((354401/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,1)) at he
    rw [← hsg] at he
    unfold factor3
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨129, true, (153987/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,1,9) false hs (by decide) (by decide +kernel)
    change (((153987/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,1,9)) at he
    rw [← hsg] at he
    unfold factor4
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨358, true, (153987/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,5,8) false hs (by decide) (by decide +kernel)
    change (((153987/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,5,8)) at he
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
  · have he := hb (⟨16, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,6) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,6)) at he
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
  · have he := hb (⟨68, true, (67583/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,6,8) false hs (by decide) (by decide +kernel)
    change (((67583/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,6,8)) at he
    rw [← hsg] at he
    unfold factor9
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨17, true, (36869/125000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,7) false hs (by decide) (by decide +kernel)
    change (((36869/125000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,7)) at he
    rw [← hsg] at he
    unfold factor10
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨147, true, (142373/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,7) true hs (by decide) (by decide +kernel)
    change (((142373/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,7)) at he
    rw [← hsg] at he
    unfold factor11
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨78, true, (122851/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,7,8) false hs (by decide) (by decide +kernel)
    change (((122851/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,7,8)) at he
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
  · have he := hb (⟨357, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,5,7) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,5,7)) at he
    rw [← hsg] at he
    unfold factor14
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.1
    unfold factor15
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.projected_budgets.2.t4
    unfold factor16
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t5
    unfold factor17
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t6
    unfold factor18
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t7
    unfold factor19
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t1
    unfold factor20
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.simple_cap_costs.1
    unfold factor21
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    nlinarith only [he]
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
  · have he := hb (⟨23, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,3) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,3)) at he
    rw [← hsg] at he
    unfold factor23
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨12, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,1) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,1)) at he
    rw [← hsg] at he
    unfold factor24
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨238, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,8) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,8)) at he
    rw [← hsg] at he
    unfold factor25
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨348, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,8) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,8)) at he
    rw [← hsg] at he
    unfold factor26
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.2.2
    unfold factor27
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.depth_factors.1
    have hExtra := mul_nonneg (sub_nonneg.mpr (p.square 2).2.1) (p.square 2).2.2.1
    change 0 ≤ (1-(X 2).1)*(X 2).2 at hExtra
    unfold factor28
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical] at he ⊢
    nlinarith only [he,hExtra]
  · have he := p.depth_factors.2
    have hExtra := mul_nonneg (sub_nonneg.mpr (p.square 3).2.2.2) (p.square 3).1
    change 0 ≤ (1-(X 3).2)*(X 3).1 at hExtra
    unfold factor29
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical] at he ⊢
    nlinarith only [he,hExtra]
  · have he := p.contact_order
    unfold factor30
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]

def terminalBox : Box := [((123671/1000000),(522749/1000000)), ((124037/1000000),(504583/1000000)), ((531617/1000000),(875963/1000000)), ((16987/40000),(873447/1000000)), ((424659/1000000),(875963/1000000)), ((540951/1000000),(873447/1000000)), ((124037/1000000),(457279/1000000)), ((258837/1000000),(128721/200000)), ((68293/125000),(220/251)), ((3624/15625),(731211/1000000)), ((780361/1000000),1), ((123671/1000000),(276537/500000)), ((35283/250000),(31657/55000)), ((45067/62500),1)]

def box0 : Box := [((31/251),(525641/1000000)), ((31/251),(506303/1000000)), ((529671/1000000),(220/251)), ((23343/55000),(220/251)), ((23343/55000),(220/251)), ((134207/250000),(874263/1000000)), ((31/251),(6459/12500)), ((25367/100000),(161721/250000)), ((370523/1000000),(220/251)), ((9669/62500),(736399/1000000)), ((194847/250000),1), ((31/251),(553493/1000000)), ((17107/125000),(31657/55000)), ((702049/1000000),1)]
def cutGroup0 : List Cut := [⟨0,10,true,(718173/1000000)⟩, ⟨0,11,false,(553493/1000000)⟩, ⟨1,0,false,(525641/1000000)⟩, ⟨2,1,false,(506303/1000000)⟩, ⟨3,5,true,(134207/250000)⟩, ⟨4,12,true,(17107/125000)⟩, ⟨5,10,true,(194847/250000)⟩, ⟨6,5,false,(874263/1000000)⟩]
theorem cutCheck0 : refineBox coordinateFactors BoundsRmpppm.Stage1.terminalBox cutGroup0 = some box0 := by
  decide +kernel

def box1 : Box := [((31/251),(525641/1000000)), ((31/251),(506303/1000000)), ((529671/1000000),(220/251)), ((23343/55000),(220/251)), ((23343/55000),(220/251)), ((134207/250000),(874263/1000000)), ((61937/500000),(257901/500000)), ((258671/1000000),(3223/5000)), ((49109/125000),(220/251)), ((231027/1000000),(366923/500000)), ((194847/250000),1), ((31/251),(553493/1000000)), ((17107/125000),(31657/55000)), ((178813/250000),1)]
def cutGroup1 : List Cut := [⟨6,13,true,(178813/250000)⟩, ⟨7,6,true,(61937/500000)⟩, ⟨8,6,false,(257901/500000)⟩, ⟨8,7,false,(3223/5000)⟩, ⟨9,7,true,(258671/1000000)⟩, ⟨10,8,true,(49109/125000)⟩, ⟨11,9,false,(366923/500000)⟩, ⟨12,9,true,(231027/1000000)⟩]
theorem cutCheck1 : refineBox coordinateFactors box0 cutGroup1 = some box1 := by
  decide +kernel

def box2 : Box := [((31/251),(525641/1000000)), ((24777/200000),(506303/1000000)), ((529671/1000000),(438063/500000)), ((23343/55000),(874201/1000000)), ((23343/55000),(438063/500000)), ((134207/250000),(874201/1000000)), ((61937/500000),(457961/1000000)), ((258671/1000000),(3223/5000)), ((545431/1000000),(220/251)), ((231027/1000000),(366923/500000)), ((194847/250000),1), ((31/251),(553493/1000000)), ((17107/125000),(31657/55000)), ((178813/250000),1)]
def cutGroup2 : List Cut := [⟨13,6,false,(457961/1000000)⟩, ⟨14,8,true,(545431/1000000)⟩, ⟨15,3,false,(874263/1000000)⟩, ⟨16,2,false,(438063/500000)⟩, ⟨17,4,false,(438063/500000)⟩, ⟨18,3,false,(874201/1000000)⟩, ⟨19,5,false,(874201/1000000)⟩, ⟨20,1,true,(24777/200000)⟩]
theorem cutCheck2 : refineBox coordinateFactors box1 cutGroup2 = some box2 := by
  decide +kernel

def box3 : Box := [((12363/100000),(523347/1000000)), ((24781/200000),(126241/250000)), ((265557/500000),(438063/500000)), ((424601/1000000),(874201/1000000)), ((23343/55000),(438063/500000)), ((134207/250000),(874201/1000000)), ((61937/500000),(457961/1000000)), ((258671/1000000),(3223/5000)), ((545431/1000000),(220/251)), ((231027/1000000),(366923/500000)), ((194847/250000),1), ((123633/1000000),(22133/40000)), ((17107/125000),(31657/55000)), ((178813/250000),1)]
def cutGroup3 : List Cut := [⟨21,3,true,(424601/1000000)⟩, ⟨22,2,true,(265557/500000)⟩, ⟨23,0,true,(12363/100000)⟩, ⟨24,1,true,(24781/200000)⟩, ⟨0,11,false,(22133/40000)⟩, ⟨1,0,false,(523347/1000000)⟩, ⟨25,11,true,(123633/1000000)⟩, ⟨2,1,false,(126241/250000)⟩]
theorem cutCheck3 : refineBox coordinateFactors box2 cutGroup3 = some box3 := by
  decide +kernel

def box4 : Box := [((12363/100000),(523347/1000000)), ((24781/200000),(126241/250000)), ((265557/500000),(438047/500000)), ((424601/1000000),(874201/1000000)), ((23343/55000),(438063/500000)), ((108017/200000),(6989/8000)), ((31/250),(457961/1000000)), ((258671/1000000),(321911/500000)), ((545431/1000000),(220/251)), ((231027/1000000),(366923/500000)), ((15601/20000),1), ((123633/1000000),(22133/40000)), ((5609/40000),(31657/55000)), ((179961/250000),1)]
def cutGroup4 : List Cut := [⟨3,5,true,(108017/200000)⟩, ⟨4,12,true,(5609/40000)⟩, ⟨26,2,false,(438047/500000)⟩, ⟨5,10,true,(15601/20000)⟩, ⟨6,5,false,(6989/8000)⟩, ⟨6,13,true,(179961/250000)⟩, ⟨7,6,true,(31/250)⟩, ⟨8,7,false,(321911/500000)⟩]
theorem cutCheck4 : refineBox coordinateFactors box3 cutGroup4 = some box4 := by
  decide +kernel

def box5 : Box := [((12363/100000),(523347/1000000)), ((24781/200000),(126241/250000)), ((265557/500000),(438047/500000)), ((424611/1000000),(6989/8000)), ((23343/55000),(438047/500000)), ((108017/200000),(6989/8000)), ((31/250),(45743/100000)), ((64699/250000),(321911/500000)), ((273019/500000),(220/251)), ((28963/125000),(731757/1000000)), ((15601/20000),1), ((123633/1000000),(22133/40000)), ((5609/40000),(31657/55000)), ((179961/250000),1)]
def cutGroup5 : List Cut := [⟨9,7,true,(64699/250000)⟩, ⟨11,9,false,(731757/1000000)⟩, ⟨12,9,true,(28963/125000)⟩, ⟨13,6,false,(45743/100000)⟩, ⟨14,8,true,(273019/500000)⟩, ⟨15,3,false,(6989/8000)⟩, ⟨27,4,false,(438047/500000)⟩, ⟨28,3,true,(424611/1000000)⟩]
theorem cutCheck5 : refineBox coordinateFactors box4 cutGroup5 = some box5 := by
  decide +kernel

def box6 : Box := [((12363/100000),(523347/1000000)), ((31001/250000),(126241/250000)), ((265557/500000),(875999/1000000)), ((424659/1000000),(873603/1000000)), ((424611/1000000),(875999/1000000)), ((108017/200000),(873603/1000000)), ((31/250),(45743/100000)), ((64699/250000),(321911/500000)), ((273019/500000),(220/251)), ((28963/125000),(731757/1000000)), ((15601/20000),1), ((123633/1000000),(22133/40000)), ((5609/40000),(31657/55000)), ((179961/250000),1)]
def cutGroup6 : List Cut := [⟨29,4,true,(212239/500000)⟩, ⟨16,2,false,(875999/1000000)⟩, ⟨17,4,false,(875999/1000000)⟩, ⟨18,3,false,(873603/1000000)⟩, ⟨19,5,false,(873603/1000000)⟩, ⟨20,1,true,(31001/250000)⟩, ⟨30,4,true,(424611/1000000)⟩, ⟨21,3,true,(424659/1000000)⟩]
theorem cutCheck6 : refineBox coordinateFactors box5 cutGroup6 = some box6 := by
  decide +kernel

def box7 : Box := [((123671/1000000),(522749/1000000)), ((31001/250000),(504583/1000000)), ((66439/125000),(875999/1000000)), ((424659/1000000),(873603/1000000)), ((424611/1000000),(875999/1000000)), ((540951/1000000),(873603/1000000)), ((31/250),(45743/100000)), ((64699/250000),(321911/500000)), ((273019/500000),(220/251)), ((28963/125000),(731757/1000000)), ((15601/20000),1), ((123671/1000000),(276537/500000)), ((35283/250000),(31657/55000)), ((179961/250000),1)]
def cutGroup7 : List Cut := [⟨22,2,true,(66439/125000)⟩, ⟨23,0,true,(123671/1000000)⟩, ⟨0,11,false,(276537/500000)⟩, ⟨1,0,false,(522749/1000000)⟩, ⟨25,11,true,(123671/1000000)⟩, ⟨2,1,false,(504583/1000000)⟩, ⟨3,5,true,(540951/1000000)⟩, ⟨4,12,true,(35283/250000)⟩]
theorem cutCheck7 : refineBox coordinateFactors box6 cutGroup7 = some box7 := by
  decide +kernel

def box8 : Box := [((123671/1000000),(522749/1000000)), ((31001/250000),(504583/1000000)), ((66439/125000),(875989/1000000)), ((424659/1000000),(873603/1000000)), ((424611/1000000),(875999/1000000)), ((540951/1000000),(873447/1000000)), ((124037/1000000),(45743/100000)), ((258837/1000000),(128721/200000)), ((273019/500000),(220/251)), ((28963/125000),(731211/1000000)), ((780361/1000000),1), ((123671/1000000),(276537/500000)), ((35283/250000),(31657/55000)), ((45067/62500),1)]
def cutGroup8 : List Cut := [⟨26,2,false,(875989/1000000)⟩, ⟨5,10,true,(780361/1000000)⟩, ⟨6,5,false,(873447/1000000)⟩, ⟨6,13,true,(45067/62500)⟩, ⟨7,6,true,(124037/1000000)⟩, ⟨8,7,false,(128721/200000)⟩, ⟨9,7,true,(258837/1000000)⟩, ⟨11,9,false,(731211/1000000)⟩]
theorem cutCheck8 : refineBox coordinateFactors box7 cutGroup8 = some box8 := by
  decide +kernel

def box9 : Box := [((123671/1000000),(522749/1000000)), ((124037/1000000),(504583/1000000)), ((66439/125000),(875963/1000000)), ((424659/1000000),(873447/1000000)), ((424611/1000000),(875963/1000000)), ((540951/1000000),(873447/1000000)), ((124037/1000000),(457279/1000000)), ((258837/1000000),(128721/200000)), ((68293/125000),(220/251)), ((3624/15625),(731211/1000000)), ((780361/1000000),1), ((123671/1000000),(276537/500000)), ((35283/250000),(31657/55000)), ((45067/62500),1)]
def cutGroup9 : List Cut := [⟨12,9,true,(3624/15625)⟩, ⟨13,6,false,(457279/1000000)⟩, ⟨14,8,true,(68293/125000)⟩, ⟨15,3,false,(873447/1000000)⟩, ⟨27,4,false,(875989/1000000)⟩, ⟨16,2,false,(875963/1000000)⟩, ⟨17,4,false,(875963/1000000)⟩, ⟨20,1,true,(124037/1000000)⟩]
theorem cutCheck9 : refineBox coordinateFactors box8 cutGroup9 = some box9 := by
  decide +kernel

def cutGroup10 : List Cut := [⟨30,4,true,(424659/1000000)⟩, ⟨21,3,true,(16987/40000)⟩, ⟨22,2,true,(531617/1000000)⟩]
theorem cutCheck10 : refineBox coordinateFactors box9 cutGroup10 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : MixedPlacement a h b c e f X) (hbox : BoundsRmpppm.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state33, e.Holds (areaVars W)) :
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
    (hCFQ : OrientHolds false (Bracket.eval W (3,5,7)))
    (hFQR : OrientHolds true (Bracket.eval W (5,7,8))) : terminalBox.Holds (coords a h b c e f X) := by
  have hs := signs_hold p hc hbox hAFP hAEP hBEQ hBFP hBHP hBPS hCFQ hFQR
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
  have hkept28 := retain_endpoints hstate27 retainChecked28
  have hstate28 := replayWithCorners_sound hs hx hr hkept28 checked28
  have hstate29 := replayWithCorners_sound hs hx hr hstate28 checked29
  have hstate30 := replayWithCorners_sound hs hx hr hstate29 checked30
  have hkept31 := retain_endpoints hstate30 retainChecked31
  have hstate31 := replayWithCorners_sound hs hx hr hkept31 checked31
  have hstate32 := replayWithCorners_sound hs hx hr hstate31 checked32
  have hstate33 := replayWithCorners_sound hs hx hr hstate32 checked33
  exact coordinate_bounds p hbox hs hstate33


end Stage0

namespace Stage1

def facts : List SFact := [Bracket.fact (0,4,7) false, Bracket.fact (7,9,4) false, Bracket.fact (7,9,3) true, Bracket.fact (6,9,0) true, Bracket.fact (6,8,1) true, Bracket.fact (6,8,9) true, Bracket.fact (7,2,5) false, Bracket.fact (3,6,9) false, Bracket.fact (2,7,8) false, Bracket.fact (5,6,8) true, Bracket.fact (4,6,9) false, Bracket.fact (3,5,6) true, Bracket.fact (2,7,9) true, Bracket.fact (2,6,8) false, Bracket.fact (2,1,7) false, Bracket.fact (2,4,6) true, Bracket.fact (0,7,9) true, Bracket.fact (0,5,7) false, Bracket.fact (0,3,7) true, Bracket.fact (0,5,6) false, Bracket.fact (0,4,6) true, Bracket.fact (2,4,7) true, Bracket.fact (2,5,6) true, Bracket.fact (2,1,6) false, Bracket.fact (2,6,9) false, Bracket.fact (3,5,7) false, Bracket.fact (5,7,8) true] ++ base

theorem signs_hold (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 7 3)
    (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAEP : OrientHolds true (Bracket.eval W (0,4,6)))
    (hBEQ : OrientHolds true (Bracket.eval W (2,4,7)))
    (hBFP : OrientHolds true (Bracket.eval W (2,5,6)))
    (hBHP : OrientHolds false (Bracket.eval W (2,1,6)))
    (hBPS : OrientHolds false (Bracket.eval W (2,6,9)))
    (hCFQ : OrientHolds false (Bracket.eval W (3,5,7)))
    (hFQR : OrientHolds true (Bracket.eval W (5,7,8))) : AllHold (SFact.Holds W) facts := by
  have hP := p.lower_in_radial_octagon
  have hQ := p.upper_in_radial_octagon
  let tb0 := Bracket.fact (0,5,6) false :: Bracket.fact (0,4,6) true :: Bracket.fact (2,4,7) true :: Bracket.fact (2,5,6) true :: Bracket.fact (2,1,6) false :: Bracket.fact (2,6,9) false :: Bracket.fact (3,5,7) false :: Bracket.fact (5,7,8) true :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) false hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,6) true hAEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,4,7) true hBEQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,5,6) true hBFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,1,6) false hBHP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,6,9) false hBPS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,5,7) false hCFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (5,7,8) true hFQR, base_holds p hc⟩⟩⟩⟩⟩⟩⟩⟩
  have hf0 : SFact.Holds W (Bracket.fact (0,3,7) true) := by
    apply Bracket.fact_intro (0,3,7) true
    have hl := p.domain.abs_clearance (a := 0) (b := 3) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 7 false
            [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((-30859351737/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb1 := (Bracket.fact (0,3,7) true) :: tb0
  have ht1 : AllHold (SFact.Holds W) tb1 :=
    List.forall_mem_cons.mpr ⟨hf0,ht0⟩
  have hf1 : SFact.Holds W (Bracket.fact (0,5,7) false) := by
    apply Bracket.fact_intro (0,5,7) false
    have hl := p.domain.abs_clearance (a := 0) (b := 5) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 5 7 true
            [(1,[4, 9]), (-1,[0, 4]), (-1,[8]), (1,[0, 8])] ((13351367461/250000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb2 := (Bracket.fact (0,5,7) false) :: tb1
  have ht2 : AllHold (SFact.Holds W) tb2 :=
    List.forall_mem_cons.mpr ⟨hf1,ht1⟩
  have hf2 : SFact.Holds W (Bracket.fact (0,7,9) true) := by
    apply Bracket.fact_intro (0,7,9) true
    have hl := p.domain.abs_clearance (a := 0) (b := 7) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 7 9 false
            [(-1,[8, 13]), (1,[0, 8]), (1,[9, 12]), (-1,[0, 12])] ((32040973077/1375000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb3 := (Bracket.fact (0,7,9) true) :: tb2
  have ht3 : AllHold (SFact.Holds W) tb3 :=
    List.forall_mem_cons.mpr ⟨hf2,ht2⟩
  have hf3 : SFact.Holds W (Bracket.fact (2,4,6) true) := by
    apply Bracket.fact_intro (2,4,6) true
    have hl := p.domain.abs_clearance (a := 2) (b := 4) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 6 false
            [(-1,[7]), (1,[1, 7]), (1,[3, 6]), (-1,[1, 3])] ((64337590143/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb4 := (Bracket.fact (2,4,6) true) :: tb3
  have ht4 : AllHold (SFact.Holds W) tb4 :=
    List.forall_mem_cons.mpr ⟨hf3,ht3⟩
  have hf4 : SFact.Holds W (Bracket.fact (2,1,7) false) := by
    apply Bracket.fact_intro (2,1,7) false
    have hl := p.domain.abs_clearance (a := 2) (b := 1) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 1 7 true
            [(-1,[1, 9]), (-1,[5, 8]), (1,[1, 5])] ((-139621617399/1000000000000))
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
            [(1,[6, 11]), (-1,[1, 11]), (-1,[7, 10]), (1,[1, 7])] ((45082971/3125000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb6 := (Bracket.fact (2,6,8) false) :: tb5
  have ht6 : AllHold (SFact.Holds W) tb6 :=
    List.forall_mem_cons.mpr ⟨hf5,ht5⟩
  have hf6 : SFact.Holds W (Bracket.fact (2,7,9) true) := by
    apply Bracket.fact_intro (2,7,9) true
    have hl := p.domain.abs_clearance (a := 2) (b := 7) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 7 9 false
            [(-1,[8, 13]), (1,[1, 13]), (1,[9, 12]), (-1,[1, 9])] ((282268634379/11000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb7 := (Bracket.fact (2,7,9) true) :: tb6
  have ht7 : AllHold (SFact.Holds W) tb7 :=
    List.forall_mem_cons.mpr ⟨hf6,ht6⟩
  have hf7 : SFact.Holds W (Bracket.fact (3,5,6) true) := by
    apply Bracket.fact_intro (3,5,6) true
    have hl := p.domain.abs_clearance (a := 3) (b := 5) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 6 false
            [(-1,[4, 7]), (1,[2, 7]), (1,[6]), (-1,[2])] ((-549929641/100000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb8 := (Bracket.fact (3,5,6) true) :: tb7
  have ht8 : AllHold (SFact.Holds W) tb8 :=
    List.forall_mem_cons.mpr ⟨hf7,ht7⟩
  have hf8 : SFact.Holds W (Bracket.fact (4,6,9) false) := by
    apply Bracket.fact_intro (4,6,9) false
    have hl := p.domain.abs_clearance (a := 4) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 6 9 true
            [(1,[6, 13]), (-1,[3, 6]), (-1,[13]), (-1,[7, 12]), (1,[7]), (1,[3, 12])] ((15807324887/440000000000))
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
            [(-1,[6, 11]), (1,[6]), (1,[4, 11]), (1,[7, 10]), (-1,[4, 7]), (-1,[10])] ((-9818456231/100000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb10 := (Bracket.fact (5,6,8) true) :: tb9
  have ht10 : AllHold (SFact.Holds W) tb10 :=
    List.forall_mem_cons.mpr ⟨hf9,ht9⟩
  let tb18 := (Bracket.fact (7,9,4) false) :: (Bracket.fact (7,9,3) true) :: (Bracket.fact (6,9,0) true) :: (Bracket.fact (6,8,1) true) :: (Bracket.fact (6,8,9) true) :: (Bracket.fact (7,2,5) false) :: (Bracket.fact (3,6,9) false) :: (Bracket.fact (2,7,8) false) :: tb10
  have ht18 : AllHold (SFact.Holds W) tb18 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨3, .hull 6, .central true, .hull 5, false, false⟩, ⟨6, .hull 4, .central false, .hull 3, false, false⟩, ⟨5, .central true, .hull 4, .hull 5, false, false⟩, ⟨6, .hull 5, .central false, .hull 3, false, true⟩, ⟨7, .hull 4, .central false, .hull 3, false, true⟩, ⟨0, .hull 6, .central false, .hull 5, false, true⟩, ⟨2, .hull 4, .central true, .hull 3, false, true⟩, ⟨4, .central true, .hull 2, .hull 3, false, false⟩]) ht10 (by rfl)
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

def seeds : List Endpoint := [⟨158, false, (2576783877/3125000000)⟩, ⟨149, false, (7232161083/13750000000)⟩, ⟨145, false, (140225618447/250000000000)⟩, ⟨138, false, (69/100)⟩, ⟨358, false, (131884672223/250000000000)⟩, ⟨134, false, (873447/1000000)⟩, ⟨345, false, (280902572113/500000000000)⟩, ⟨129, false, (6232563752189/11000000000000)⟩, ⟨128, false, (833708894199/1000000000000)⟩, ⟨258, false, (419392388319/500000000000)⟩, ⟨124, false, (873447/1000000)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (328383754461/500000000000)⟩, ⟨89, false, (876329/1000000)⟩, ⟨18, false, (46861/62500)⟩, ⟨58, false, (876329/1000000)⟩, ⟨14, false, (46861/62500)⟩, ⟨45, false, (69/100)⟩, ⟨13, false, (41048502143/62500000000)⟩, ⟨35, false, (875963/1000000)⟩, ⟨34, false, (414973736087/500000000000)⟩, ⟨29, false, (5958673173263/11000000000000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨678, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨569, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (2935078793/12500000000)⟩, ⟨478, true, (93/1000)⟩, ⟨468, true, (279/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨456, true, (97191882867/1000000000000)⟩, ⟨145, true, (126553/1000000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (279/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (219097427887/500000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (109774381553/250000000000)⟩, ⟨345, true, (279/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨125, true, (143329385761/500000000000)⟩, ⟨249, true, (279/1000)⟩, ⟨248, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨246, true, (279/1000)⟩, ⟨124, true, (347/500)⟩, ⟨245, true, (279/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨59, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (279/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨48, true, (279/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨35, true, (237852406229/500000000000)⟩, ⟨34, true, (70922460867/250000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨25, true, (279/1000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : MixedPlacement a h b c e f X) (hbox : Stage0.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (5,1,8) true (2576783877/3125000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 1 8 true
              [(-1,[4, 11]), (-1,[5, 10]), (1,[4, 5]), (1,[10])] ((2576783877/3125000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,1,9) false (7232161083/13750000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 1 9 false
              [(1,[13]), (1,[5, 12]), (-1,[5]), (-1,[3, 12])] ((7232161083/13750000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,5,1) true (140225618447/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 5 1 true
              [(1,[4, 5]), (-1,[3, 4]), (-1,[5]), (1,[])] ((140225618447/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,1,8) false (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.2.2.2.2.2.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cap_seed hs (3,5,8) false (131884672223/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 8 false
              [(-1,[4, 11]), (1,[2, 11]), (1,[10]), (-1,[2])] ((131884672223/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,1) true (873447/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 1 true
              [(1,[5]), (-1,[2, 5]), (1,[2, 3])] ((873447/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,5) true (280902572113/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 5 true
              [(1,[]), (-1,[2]), (-1,[3, 4]), (1,[2, 3])] ((280902572113/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,1,9) false (6232563752189/11000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 1 9 false
              [(1,[1, 13]), (1,[5, 12]), (-1,[1, 5])] ((6232563752189/11000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,1,8) false (833708894199/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 1 8 false
              [(1,[1, 11]), (1,[5, 10]), (-1,[1, 5])] ((833708894199/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,8) false (419392388319/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 5 8 false
              [(-1,[4, 11]), (1,[1, 11]), (1,[10]), (-1,[1])] ((419392388319/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,1) true (873447/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 1 true
              [(1,[5]), (-1,[1, 5]), (1,[1, 3])] ((873447/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,5) true (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cap_seed hs (2,3,1) true (328383754461/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 3 1 true
              [(1,[2, 5]), (-1,[1, 5])] ((328383754461/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,8,9) true (876329/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 8 9 true
              [(1,[10, 13]), (-1,[0, 10]), (-1,[11, 12]), (1,[0, 12])] ((876329/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,1,8) false (46861/62500) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 1 8 false
              [(1,[5, 10]), (-1,[0, 10])] ((46861/62500))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,8) false (876329/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 5 8 false
              [(-1,[4, 11]), (1,[0, 4]), (1,[10]), (-1,[0, 10])] ((876329/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,1) true (46861/62500) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 4 1 true
              [(1,[5]), (-1,[0])] ((46861/62500))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,5) true (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cap_seed hs (0,3,1) true (41048502143/62500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 1 true
              [(1,[2, 5]), (-1,[0, 2])] ((41048502143/62500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,5) true (875963/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 5 true
              [(1,[2]), (-1,[0, 2]), (1,[0, 4])] ((875963/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,4) true (414973736087/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 4 true
              [(1,[2, 3]), (-1,[0, 2]), (1,[0])] ((414973736087/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,9) true (5958673173263/11000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 9 true
              [(1,[1, 13]), (-1,[0, 1]), (1,[0, 12])] ((5958673173263/11000000000000))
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
    cost_seed p.domain hs (5,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (5,1,8) true (2935078793/12500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 1 8 false
              [(1,[4, 11]), (1,[5, 10]), (-1,[4, 5]), (-1,[10])] ((-2935078793/12500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (4,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (4,5,6) true (97191882867/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 5 6 false
              [(-1,[4, 7]), (1,[3, 4]), (1,[7]), (1,[6]), (-1,[]), (-1,[3, 6])] ((-97191882867/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (4,5,1) true (126553/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 5 1 false
              [(-1,[4, 5]), (1,[3, 4]), (1,[5]), (-1,[])] ((-126553/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,5,1) true (219097427887/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 1 false
              [(-1,[4, 5]), (1,[2, 5]), (-1,[2])] ((-219097427887/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,4,1) true (109774381553/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 1 false
              [(-1,[5]), (1,[2, 5]), (-1,[2, 3])] ((-109774381553/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,9) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,5,1) true (143329385761/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 5 1 false
              [(-1,[4, 5]), (1,[1, 5]), (-1,[1])] ((-143329385761/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,4,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,6) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,1) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,1) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,8) false [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,7) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,3,5) true (237852406229/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 5 false
              [(-1,[2]), (1,[0, 2]), (-1,[0, 4])] ((-237852406229/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,3,4) true (70922460867/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 4 false
              [(-1,[2, 3]), (1,[0, 2]), (-1,[0])] ((-70922460867/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,5) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def rel : Relation := Relation.fan (0,4,5) 6
def clause : Clause := [[(1,[45]), (-1,[46]), (-1,[456]), (-1,[56])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C0

namespace C1
def rel : Relation := Relation.fan (0,5,8) 6
def clause : Clause := [[(1,[58]), (-1,[56]), (-1,[568]), (-1,[68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.plucker ⟨0,2,3,5,8⟩
def clause : Clause := [[(-1,[23, 58]), (-1,[25, 38]), (1,[28, 35])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.plucker ⟨0,3,4,5,6⟩
def clause : Clause := [[(-1,[34, 56]), (-1,[35, 46]), (1,[36, 45])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨0,4,5,6,8⟩
def clause : Clause := [[(1,[45, 68]), (-1,[46, 58]), (-1,[48, 56])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨2,3,4,1,8⟩
def clause : Clause := [[(1,[234, 128]), (-1,[123, 248]), (-1,[238, 124])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨3,2,5,1,8⟩
def clause : Clause := [[(1,[235, 138]), (-1,[123, 358]), (-1,[238, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨5,0,4,8,9⟩
def clause : Clause := [[(1,[45, 589]), (-1,[58, 459]), (-1,[59, 458])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨5,3,4,1,9⟩
def clause : Clause := [[(-1,[345, 159]), (-1,[135, 459]), (1,[359, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨5,3,1,7,8⟩
def clause : Clause := [[(-1,[135, 578]), (-1,[357, 158]), (1,[358, 157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨1,2,3,4,6⟩
def clause : Clause := [[(1,[123, 146]), (-1,[124, 136]), (-1,[126, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.plucker ⟨1,2,3,5,6⟩
def clause : Clause := [[(1,[123, 156]), (-1,[125, 136]), (-1,[126, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.plucker ⟨8,0,2,3,5⟩
def clause : Clause := [[(-1,[28, 358]), (1,[38, 258]), (-1,[58, 238])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.plucker ⟨8,0,5,6,7⟩
def clause : Clause := [[(-1,[58, 678]), (-1,[68, 578]), (1,[78, 568])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.plucker ⟨9,2,4,5,1⟩
def clause : Clause := [[(-1,[249, 159]), (1,[259, 149]), (-1,[129, 459])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.six 0 4 2 3 1 6
def clause : Clause := [[(-1,[123, 46]), (-1,[136, 24]), (-1,[126, 34]), (1,[236, 14])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.six 0 8 2 5 6 9
def clause : Clause := [[(1,[256, 89]), (-1,[569, 28]), (-1,[269, 58]), (-1,[259, 68])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.six 2 4 0 3 5 7
def clause : Clause := [[(-1,[35, 247]), (-1,[357, 24]), (-1,[57, 234]), (1,[37, 245])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.six 2 4 3 5 1 6
def clause : Clause := [[(-1,[135, 246]), (-1,[156, 234]), (-1,[136, 245]), (1,[356, 124])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.six 2 4 3 5 1 7
def clause : Clause := [[(-1,[135, 247]), (-1,[157, 234]), (1,[137, 245]), (-1,[357, 124])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.six 3 5 0 2 4 7
def clause : Clause := [[(-1,[24, 357]), (-1,[247, 35]), (-1,[47, 235]), (1,[27, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.six 3 5 2 4 6 7
def clause : Clause := [[(-1,[246, 357]), (-1,[467, 235]), (1,[267, 345]), (-1,[247, 356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.six 3 1 0 4 5 6
def clause : Clause := [[(-1,[45, 136]), (1,[456, 13]), (-1,[56, 134]), (-1,[46, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.six 3 1 0 5 6 7
def clause : Clause := [[(-1,[56, 137]), (1,[567, 13]), (-1,[67, 135]), (-1,[57, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.six 5 7 2 3 4 1
def clause : Clause := [[(-1,[234, 157]), (1,[134, 257]), (-1,[124, 357]), (-1,[123, 457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.six 1 6 0 3 5 8
def clause : Clause := [[(1,[35, 168]), (-1,[358, 16]), (-1,[58, 136]), (-1,[38, 156])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.affine (0,2,4,7)
def clause : Clause := [[(1,[24]), (-1,[47]), (-1,[27]), (-1,[247])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.affine (0,2,5,6)
def clause : Clause := [[(1,[25]), (-1,[56]), (-1,[26]), (-1,[256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.affine (0,3,4,7)
def clause : Clause := [[(1,[34]), (-1,[47]), (-1,[37]), (-1,[347])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.affine (0,4,5,6)
def clause : Clause := [[(1,[45]), (-1,[56]), (-1,[46]), (-1,[456])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.affine (0,4,1,6)
def clause : Clause := [[(1,[14]), (-1,[16]), (-1,[46]), (-1,[146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.affine (0,4,7,8)
def clause : Clause := [[(-1,[47]), (-1,[78]), (1,[48]), (-1,[478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.affine (0,5,6,7)
def clause : Clause := [[(-1,[56]), (-1,[67]), (1,[57]), (-1,[567])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.affine (2,3,1,6)
def clause : Clause := [[(1,[123]), (-1,[126]), (-1,[236]), (-1,[136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.affine (2,4,1,6)
def clause : Clause := [[(1,[124]), (-1,[126]), (-1,[246]), (-1,[146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.affine (2,4,6,7)
def clause : Clause := [[(1,[246]), (-1,[267]), (-1,[247]), (-1,[467])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.affine (2,5,1,6)
def clause : Clause := [[(1,[125]), (-1,[126]), (-1,[256]), (-1,[156])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.supportPent (4,8,3,2,6) false
def clause : Clause := [(rel.index facts true).getD []]
end C37

namespace C38
def terms : SignedPoly := earSupportTerms (2,4,5,9,1) true (20164/15625)
def clause : Clause := [(terms.index facts).getD []]
end C38

namespace C39
def terms : SignedPoly := earSupportTerms (2,1,9,5,4) false (20164/15625)
def clause : Clause := [(terms.index facts).getD []]
end C39

namespace C40
def terms : SignedPoly := [((-10137/20000),[]), (1,[(2,4,1)]), (-1,[(4,6,7)]), (-1,[(1,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C40

namespace C41
def rel : Relation := Relation.fan (0,2,4) 7
def clause : Clause := [[(1,[24]), (-1,[27]), (-1,[247]), (-1,[47])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C41

namespace C42
def rel : Relation := Relation.fan (0,3,4) 7
def clause : Clause := [[(1,[34]), (-1,[37]), (-1,[347]), (-1,[47])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C42

namespace C43
def rel : Relation := Relation.fan (0,4,8) 7
def clause : Clause := [[(1,[48]), (-1,[47]), (-1,[478]), (-1,[78])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C43

namespace C44
def rel : Relation := Relation.fan (0,5,7) 6
def clause : Clause := [[(1,[57]), (-1,[56]), (-1,[567]), (-1,[67])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C44

namespace C45
def rel : Relation := Relation.fan (0,1,7) 6
def clause : Clause := [[(1,[17]), (-1,[16]), (-1,[167]), (-1,[67])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C45

namespace C46
def rel : Relation := Relation.fan (2,3,1) 6
def clause : Clause := [[(1,[123]), (-1,[236]), (-1,[136]), (-1,[126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C46

namespace C47
def rel : Relation := Relation.fan (2,4,6) 7
def clause : Clause := [[(1,[246]), (-1,[247]), (-1,[467]), (-1,[267])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C47

namespace C48
def rel : Relation := Relation.fan (2,1,9) 6
def clause : Clause := [[(1,[129]), (-1,[126]), (-1,[169]), (-1,[269])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C48

namespace C49
def rel : Relation := Relation.fan (3,5,8) 7
def clause : Clause := [[(1,[358]), (-1,[357]), (-1,[578]), (-1,[378])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C49

namespace C50
def rel : Relation := Relation.six 1 6 0 5 8 9
def clause : Clause := [[(-1,[58, 169]), (-1,[589, 16]), (1,[89, 156]), (-1,[59, 168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C50

namespace C51
def rel : Relation := Relation.supportPent (0,1,9,5,7) false
def clause : Clause := [(rel.index facts true).getD []]
end C51

namespace C52
def rel : Relation := Relation.plucker ⟨2,3,4,1,6⟩
def clause : Clause := [[(-1,[234, 126]), (-1,[123, 246]), (1,[236, 124])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C52

namespace C53
def rel : Relation := Relation.plucker ⟨5,0,1,8,9⟩
def clause : Clause := [[(-1,[15, 589]), (-1,[58, 159]), (1,[59, 158])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C53

namespace C54
def rel : Relation := Relation.supportPent (2,6,9,5,4) false
def clause : Clause := [(rel.index facts true).getD []]
end C54

namespace C55
def rel : Relation := Relation.fan (0,2,5) 6
def clause : Clause := [[(1,[25]), (-1,[26]), (-1,[256]), (-1,[56])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C55

namespace C56
def rel : Relation := Relation.affine (0,1,6,8)
def clause : Clause := [[(-1,[16]), (-1,[68]), (1,[18]), (-1,[168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C56

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause]
theorem clauses_hold (p : MixedPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel true (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel false (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel true (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel true (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel false (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel false (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel true (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel false (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel true (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel true (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel false (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel false (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel true (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel false (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel true (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel false (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel true (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel false (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel false (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel false (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel true (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel true (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel false (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel false (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel true (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel true (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel true (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel true (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel true (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel true (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel true (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel true (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel true (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel true (by decide) (by decide +kernel)),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel true (by decide) (by decide +kernel)),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel true (by decide) (by decide +kernel)),
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (4,8,3,2,6) false (by decide +kernel) (by decide +kernel),
    ear_support_clause hs 2 4 5 9 1 true (66/125) (38/125) (38/125) (20164/15625) (by decide +kernel) (by norm_num)
      (square_floor hs (2,4,5) true (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (2,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (4,5,9) true (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (5,9,1) true (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (5,9,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]))) (by decide +kernel),
    ear_support_clause hs 2 1 9 5 4 false (66/125) (38/125) (38/125) (20164/15625) (by decide +kernel) (by norm_num)
      (square_floor hs (2,1,9) false (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (2,1,9) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (1,9,5) false (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (1,9,5) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (9,5,4) false (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (9,5,4) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]))) (by decide +kernel),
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
    (by rw [← C43.index_eq]; exact equation_clause hs C43.rel false (by decide) (by decide +kernel)),
    (by rw [← C44.index_eq]; exact equation_clause hs C44.rel false (by decide) (by decide +kernel)),
    (by rw [← C45.index_eq]; exact equation_clause hs C45.rel false (by decide) (by decide +kernel)),
    (by rw [← C46.index_eq]; exact equation_clause hs C46.rel true (by decide) (by decide +kernel)),
    (by rw [← C47.index_eq]; exact equation_clause hs C47.rel true (by decide) (by decide +kernel)),
    (by rw [← C48.index_eq]; exact equation_clause hs C48.rel false (by decide) (by decide +kernel)),
    (by rw [← C49.index_eq]; exact equation_clause hs C49.rel false (by decide) (by decide +kernel)),
    (by rw [← C50.index_eq]; exact equation_clause hs C50.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (0,1,9,5,7) false (by decide +kernel) (by decide +kernel),
    (by rw [← C52.index_eq]; exact equation_clause hs C52.rel true (by decide) (by decide +kernel)),
    (by rw [← C53.index_eq]; exact equation_clause hs C53.rel false (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (2,6,9,5,4) false (by decide +kernel) (by decide +kernel),
    (by rw [← C55.index_eq]; exact equation_clause hs C55.rel true (by decide) (by decide +kernel)),
    (by rw [← C56.index_eq]; exact equation_clause hs C56.rel true (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [69, 66, 35], ⟨45, true, (283191/1000000)⟩⟩, ⟨.polynomial 1, [16, 67, 60], ⟨568, false, (690329/1000000)⟩⟩, ⟨.polynomial 2, [78, 66, 76, 72, 21], ⟨28, true, (51651/500000)⟩⟩, ⟨.polynomial 3, [75, 69, 74, 72, 20], ⟨36, true, (102353/1000000)⟩⟩, ⟨.polynomial 4, [73, 68, 71, 70, 21], ⟨68, true, (131143/1000000)⟩⟩, ⟨.polynomial 5, [62, 56, 61, 59, 13], ⟨234, true, (108537/1000000)⟩⟩, ⟨.polynomial 6, [63, 45, 62, 47, 9], ⟨235, true, (85937/500000)⟩⟩, ⟨.polynomial 7, [71, 39, 70, 40, 24], ⟨589, true, (106073/1000000)⟩⟩]
def state0 : List Endpoint := [⟨589, true, (106073/1000000)⟩, ⟨235, true, (85937/500000)⟩, ⟨234, true, (108537/1000000)⟩, ⟨68, true, (131143/1000000)⟩, ⟨36, true, (102353/1000000)⟩, ⟨28, true, (51651/500000)⟩, ⟨568, false, (690329/1000000)⟩, ⟨45, true, (283191/1000000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [53, 35, 49, 40, 10], ⟨359, true, (118913/1000000)⟩⟩, ⟨.polynomial 9, [50, 34, 49, 37, 13], ⟨157, true, (118643/1000000)⟩⟩, ⟨.polynomial 10, [64, 48, 58, 54, 22], ⟨146, true, (160449/1000000)⟩⟩, ⟨.polynomial 11, [60, 49, 59, 52, 23], ⟨156, true, (102641/1000000)⟩⟩, ⟨.polynomial 12, [9, 51, 76, 68, 21], ⟨38, true, (111307/1000000)⟩⟩, ⟨.polynomial 13, [77, 37, 8, 38, 11], ⟨78, true, (111161/1000000)⟩⟩, ⟨.polynomial 14, [64, 41, 61, 46, 15], ⟨259, true, (49331/500000)⟩⟩, ⟨.polynomial 15, [72, 84, 53, 90, 63, 87, 31], ⟨236, true, (261/2500)⟩⟩]
def state1 : List Endpoint := [⟨236, true, (261/2500)⟩, ⟨259, true, (49331/500000)⟩, ⟨78, true, (111161/1000000)⟩, ⟨38, true, (111307/1000000)⟩, ⟨156, true, (102641/1000000)⟩, ⟨146, true, (160449/1000000)⟩, ⟨157, true, (118643/1000000)⟩, ⟨359, true, (118913/1000000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 16, [42, 13, 62, 80, 1, 11, 29], ⟨256, true, (49689/500000)⟩⟩, ⟨.polynomial 17, [88, 69, 57, 92, 82, 11, 28], ⟨37, true, (145607/1000000)⟩⟩, ⟨.polynomial 18, [59, 71, 6, 12, 56, 73, 28], ⟨356, true, (18243/100000)⟩⟩, ⟨.polynomial 19, [60, 71, 9, 13, 59, 73, 30], ⟨137, true, (85631/500000)⟩⟩, ⟨.polynomial 20, [95, 60, 72, 91, 88, 13, 26], ⟨27, true, (153383/1000000)⟩⟩, ⟨.polynomial 21, [74, 61, 52, 14, 73, 2, 27], ⟨267, true, (20967/200000)⟩⟩, ⟨.polynomial 22, [21, 60, 88, 66, 91, 63, 40], ⟨456, true, (6573/40000)⟩⟩, ⟨.polynomial 23, [89, 3, 83, 64, 88, 61, 41], ⟨567, true, (62903/500000)⟩⟩]
def state2 : List Endpoint := [⟨567, true, (62903/500000)⟩, ⟨456, true, (6573/40000)⟩, ⟨267, true, (20967/200000)⟩, ⟨27, true, (153383/1000000)⟩, ⟨137, true, (85631/500000)⟩, ⟨356, true, (18243/100000)⟩, ⟨37, true, (145607/1000000)⟩, ⟨256, true, (49689/500000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 24, [18, 14, 78, 64, 81, 58, 29], ⟨257, true, (59171/500000)⟩⟩, ⟨.polynomial 25, [64, 87, 89, 63, 12, 13, 44], ⟨168, true, (14543/125000)⟩⟩, ⟨.polynomial 26, [5, 94, 78], ⟨24, true, (339383/1000000)⟩⟩, ⟨.polynomial 27, [100, 93, 10], ⟨25, true, (142689/500000)⟩⟩, ⟨.polynomial 28, [10, 96, 71], ⟨34, true, (331607/1000000)⟩⟩, ⟨.polynomial 29, [98, 95, 6], ⟨45, true, (14013/40000)⟩⟩, ⟨.polynomial 30, [99, 92, 19], ⟨14, true, (346449/1000000)⟩⟩, ⟨.polynomial 31, [99, 17, 60], ⟨48, true, (297161/1000000)⟩⟩]
def state3 : List Endpoint := [⟨48, true, (297161/1000000)⟩, ⟨14, true, (346449/1000000)⟩, ⟨45, true, (14013/40000)⟩, ⟨34, true, (331607/1000000)⟩, ⟨25, true, (142689/500000)⟩, ⟨24, true, (339383/1000000)⟩, ⟨168, true, (14543/125000)⟩, ⟨257, true, (59171/500000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.polynomial 32, [98, 92, 8], ⟨57, true, (155903/500000)⟩⟩, ⟨.polynomial 33, [17, 81, 71], ⟨123, true, (363/1250)⟩⟩, ⟨.polynomial 34, [44, 82, 23], ⟨246, false, (309999/500000)⟩⟩, ⟨.polynomial 35, [87, 13, 66], ⟨246, true, (58167/200000)⟩⟩, ⟨.polynomial 36, [19, 84, 24], ⟨125, true, (295019/1000000)⟩⟩, ⟨.polynomial 37, [67, 2], ⟨248, true, (109909/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 7, 0,5, false⟩, [61, 90, 106, 17, 60, 55], ⟨57, false, (597/1000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 7, 4,1, false⟩, [62, 91, 107, 18, 8, 93], ⟨147, true, (70117/500000)⟩⟩]
def state4 : List Endpoint := [⟨147, true, (70117/500000)⟩, ⟨57, false, (597/1000)⟩, ⟨248, true, (109909/1000000)⟩, ⟨125, true, (295019/1000000)⟩, ⟨246, true, (58167/200000)⟩, ⟨246, false, (309999/500000)⟩, ⟨123, true, (363/1250)⟩, ⟨57, true, (155903/500000)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def kept5 : List Endpoint := [⟨147, true, (70117/500000)⟩, ⟨57, false, (597/1000)⟩, ⟨248, true, (109909/1000000)⟩, ⟨125, true, (295019/1000000)⟩, ⟨246, true, (58167/200000)⟩, ⟨123, true, (363/1250)⟩, ⟨57, true, (155903/500000)⟩, ⟨48, true, (297161/1000000)⟩, ⟨45, true, (14013/40000)⟩, ⟨34, true, (331607/1000000)⟩, ⟨25, true, (142689/500000)⟩, ⟨24, true, (339383/1000000)⟩, ⟨168, true, (14543/125000)⟩, ⟨257, true, (59171/500000)⟩, ⟨27, true, (153383/1000000)⟩, ⟨137, true, (85631/500000)⟩, ⟨256, true, (49689/500000)⟩, ⟨259, true, (49331/500000)⟩, ⟨78, true, (111161/1000000)⟩, ⟨38, true, (111307/1000000)⟩, ⟨146, true, (160449/1000000)⟩, ⟨359, true, (118913/1000000)⟩, ⟨589, true, (106073/1000000)⟩, ⟨235, true, (85937/500000)⟩, ⟨36, true, (102353/1000000)⟩, ⟨158, false, (2576783877/3125000000)⟩, ⟨149, false, (7232161083/13750000000)⟩, ⟨138, false, (69/100)⟩, ⟨134, false, (873447/1000000)⟩, ⟨345, false, (280902572113/500000000000)⟩, ⟨129, false, (6232563752189/11000000000000)⟩, ⟨128, false, (833708894199/1000000000000)⟩, ⟨258, false, (419392388319/500000000000)⟩, ⟨124, false, (873447/1000000)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (328383754461/500000000000)⟩, ⟨89, false, (876329/1000000)⟩, ⟨18, false, (46861/62500)⟩, ⟨58, false, (876329/1000000)⟩, ⟨45, false, (69/100)⟩, ⟨13, false, (41048502143/62500000000)⟩, ⟨35, false, (875963/1000000)⟩, ⟨34, false, (414973736087/500000000000)⟩, ⟨29, false, (5958673173263/11000000000000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨678, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨468, true, (279/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (126553/1000000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (279/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (219097427887/500000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (109774381553/250000000000)⟩, ⟨345, true, (279/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨59, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (237852406229/500000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked5 : references state4 [0, 1, 2, 3, 4, 6, 7, 8, 10, 11, 12, 13, 14, 15, 19, 20, 23, 25, 26, 27, 29, 31, 32, 33, 36, 40, 41, 43, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 57, 58, 59, 60, 61, 62, 63, 64, 65, 67, 69, 70, 71, 72, 73, 74, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 92, 94, 96, 98, 100, 101, 102, 103, 104, 106, 108, 109, 111, 113, 116] = some kept5 := by decide +kernel

def steps5 : List Step := [⟨.barycentric ⟨(0,2,4), 7, 5,9, false⟩, [45, 68, 78, 14, 75, 17, 52], ⟨579, true, (93763/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 2,4, true⟩, [45, 17, 78, 82, 46, 35], ⟨246, false, (597/1000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 1,9, true⟩, [46, 18, 79, 83, 75, 68, 50], ⟨169, true, (118069/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 5,7, true⟩, [46, 68, 74, 84, 9, 16, 2], ⟨567, true, (16927/125000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,5, false⟩, [44, 61, 78, 28, 12, 68, 59], ⟨456, true, (7193/40000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 0,3, false⟩, [44, 0, 82, 84, 14, 85], ⟨36, true, (108811/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 0,8, false⟩, [45, 1, 83, 85, 13, 82], ⟨68, true, (133591/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 3,4, true⟩, [46, 2, 84, 86, 49, 36], ⟨346, false, (136389/200000)⟩⟩]
def state5 : List Endpoint := [⟨346, false, (136389/200000)⟩, ⟨68, true, (133591/1000000)⟩, ⟨36, true, (108811/1000000)⟩, ⟨456, true, (7193/40000)⟩, ⟨567, true, (16927/125000)⟩, ⟨169, true, (118069/1000000)⟩, ⟨246, false, (597/1000)⟩, ⟨579, true, (93763/1000000)⟩] ++ kept5
theorem checked5 : replayWithCorners facts clauses kept5 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.barycentric ⟨(0,4,5), 6, 5,8, false⟩, [47, 3, 85, 87, 46, 61], ⟨568, false, (627567/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 2,3, false⟩, [47, 56, 27, 15, 91, 32, 79], ⟨237, true, (20601/200000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 2,3, false⟩, [47, 22, 3, 84, 92, 15, 80], ⟨236, true, (128171/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 5,1, false⟩, [46, 68, 78, 0, 14, 71], ⟨156, true, (4153/40000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 5,9, false⟩, [47, 69, 79, 1, 29, 33, 60], ⟨569, true, (97471/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 3,8, false⟩, [47, 67, 26, 81, 83, 74, 71], ⟨378, true, (118069/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 3,7, false⟩, [44, 11, 79, 81, 4, 29, 70], ⟨367, true, (10793/100000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 0,2, false⟩, [44, 69, 74, 77, 97, 26, 25], ⟨27, true, (165631/1000000)⟩⟩]
def state6 : List Endpoint := [⟨27, true, (165631/1000000)⟩, ⟨367, true, (10793/100000)⟩, ⟨378, true, (118069/1000000)⟩, ⟨569, true, (97471/1000000)⟩, ⟨156, true, (4153/40000)⟩, ⟨236, true, (128171/1000000)⟩, ⟨237, true, (20601/200000)⟩, ⟨568, false, (627567/1000000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.barycentric ⟨(3,4,5), 7, 2,6, true⟩, [45, 70, 75, 78, 5, 20, 32], ⟨267, true, (135837/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 1,6, false⟩, [46, 71, 76, 79, 74, 37, 5], ⟨167, true, (105957/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,9, false⟩, [46, 18, 33, 80, 39, 70, 66], ⟨579, true, (2429/25000)⟩⟩, ⟨.barycentric ⟨(3,4,6), 7, 5,1, false⟩, [11, 70, 4, 81, 79, 74, 7], ⟨157, true, (153021/1000000)⟩⟩, ⟨.barycentric ⟨(5,6,8), 7, 0,3, false⟩, [11, 66, 67, 16, 100, 14, 39], ⟨37, true, (4093/25000)⟩⟩, ⟨.barycentric ⟨(5,6,8), 7, 0,8, false⟩, [12, 67, 68, 17, 97, 14], ⟨78, true, (122641/1000000)⟩⟩, ⟨.barycentric ⟨(5,6,8), 7, 2,3, false⟩, [13, 68, 69, 18, 45, 11, 92], ⟨237, true, (1099/10000)⟩⟩, ⟨.polynomial 38, [92, 53], ⟨249, true, (24331/62500)⟩⟩]
def state7 : List Endpoint := [⟨249, true, (24331/62500)⟩, ⟨237, true, (1099/10000)⟩, ⟨78, true, (122641/1000000)⟩, ⟨37, true, (4093/25000)⟩, ⟨157, true, (153021/1000000)⟩, ⟨579, true, (2429/25000)⟩, ⟨167, true, (105957/1000000)⟩, ⟨267, true, (135837/1000000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.polynomial 39, [93, 58], ⟨125, true, (322933/1000000)⟩⟩, ⟨.polynomial 40, [76, 7], ⟨124, true, (705807/1000000)⟩⟩, ⟨.polynomial 41, [10, 104, 94], ⟨24, true, (351631/1000000)⟩⟩, ⟨.polynomial 42, [6, 105, 89], ⟨34, true, (8743/25000)⟩⟩, ⟨.polynomial 0, [107, 105, 23], ⟨45, true, (14633/40000)⟩⟩, ⟨.polynomial 43, [107, 7, 78], ⟨48, true, (308641/1000000)⟩⟩, ⟨.polynomial 44, [107, 102, 26], ⟨57, true, (40177/125000)⟩⟩, ⟨.polynomial 45, [105, 103, 13], ⟨17, true, (291957/1000000)⟩⟩]
def state8 : List Endpoint := [⟨17, true, (291957/1000000)⟩, ⟨57, true, (40177/125000)⟩, ⟨48, true, (308641/1000000)⟩, ⟨45, true, (14633/40000)⟩, ⟨34, true, (8743/25000)⟩, ⟨24, true, (351631/1000000)⟩, ⟨124, true, (705807/1000000)⟩, ⟨125, true, (322933/1000000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def kept9 : List Endpoint := [⟨17, true, (291957/1000000)⟩, ⟨57, true, (40177/125000)⟩, ⟨48, true, (308641/1000000)⟩, ⟨45, true, (14633/40000)⟩, ⟨34, true, (8743/25000)⟩, ⟨24, true, (351631/1000000)⟩, ⟨124, true, (705807/1000000)⟩, ⟨125, true, (322933/1000000)⟩, ⟨249, true, (24331/62500)⟩, ⟨237, true, (1099/10000)⟩, ⟨157, true, (153021/1000000)⟩, ⟨579, true, (2429/25000)⟩, ⟨267, true, (135837/1000000)⟩, ⟨378, true, (118069/1000000)⟩, ⟨569, true, (97471/1000000)⟩, ⟨236, true, (128171/1000000)⟩, ⟨568, false, (627567/1000000)⟩, ⟨346, false, (136389/200000)⟩, ⟨169, true, (118069/1000000)⟩, ⟨246, false, (597/1000)⟩, ⟨57, false, (597/1000)⟩, ⟨248, true, (109909/1000000)⟩, ⟨25, true, (142689/500000)⟩, ⟨38, true, (111307/1000000)⟩, ⟨359, true, (118913/1000000)⟩, ⟨589, true, (106073/1000000)⟩, ⟨158, false, (2576783877/3125000000)⟩, ⟨149, false, (7232161083/13750000000)⟩, ⟨138, false, (69/100)⟩, ⟨134, false, (873447/1000000)⟩, ⟨345, false, (280902572113/500000000000)⟩, ⟨129, false, (6232563752189/11000000000000)⟩, ⟨128, false, (833708894199/1000000000000)⟩, ⟨258, false, (419392388319/500000000000)⟩, ⟨124, false, (873447/1000000)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (328383754461/500000000000)⟩, ⟨89, false, (876329/1000000)⟩, ⟨18, false, (46861/62500)⟩, ⟨45, false, (69/100)⟩, ⟨13, false, (41048502143/62500000000)⟩, ⟨35, false, (875963/1000000)⟩, ⟨29, false, (5958673173263/11000000000000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨678, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨468, true, (279/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (126553/1000000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (219097427887/500000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (109774381553/250000000000)⟩, ⟨345, true, (279/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨59, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (237852406229/500000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked9 : references state8 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 12, 13, 15, 18, 19, 21, 23, 24, 29, 30, 33, 34, 42, 51, 53, 54, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 71, 72, 73, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 91, 92, 93, 94, 95, 96, 97, 99, 100, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114] = some kept9 := by decide +kernel

def steps9 : List Step := [⟨.polynomial 46, [15, 64, 56], ⟨123, true, (314171/1000000)⟩⟩, ⟨.polynomial 47, [66, 13, 51], ⟨246, true, (321837/1000000)⟩⟩, ⟨.polynomial 48, [66, 65, 20], ⟨129, true, (304069/1000000)⟩⟩, ⟨.polynomial 49, [60, 16, 49], ⟨358, true, (304069/1000000)⟩⟩, ⟨.polynomial 2, [82, 76, 26, 27, 45], ⟨28, true, (109943/1000000)⟩⟩, ⟨.polynomial 3, [9, 78, 81, 80, 44], ⟨36, true, (27813/250000)⟩⟩, ⟨.polynomial 4, [81, 78, 8, 79, 45], ⟨68, true, (67569/500000)⟩⟩, ⟨.polynomial 5, [6, 28, 73, 13, 39], ⟨234, true, (2403/20000)⟩⟩]
def state9 : List Endpoint := [⟨234, true, (2403/20000)⟩, ⟨68, true, (67569/500000)⟩, ⟨36, true, (27813/250000)⟩, ⟨28, true, (109943/1000000)⟩, ⟨358, true, (304069/1000000)⟩, ⟨129, true, (304069/1000000)⟩, ⟨246, true, (321837/1000000)⟩, ⟨123, true, (314171/1000000)⟩] ++ kept9
theorem checked9 : replayWithCorners facts clauses kept9 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.polynomial 6, [7, 4, 74, 66, 36], ⟨235, true, (197509/1000000)⟩⟩, ⟨.polynomial 10, [15, 65, 73, 70, 45], ⟨146, true, (162121/1000000)⟩⟩, ⟨.polynomial 11, [17, 66, 74, 68, 46], ⟨156, true, (107777/1000000)⟩⟩, ⟨.polynomial 12, [6, 7, 83, 77, 44], ⟨38, true, (58401/500000)⟩⟩, ⟨.polynomial 13, [84, 57, 5, 58, 28], ⟨78, true, (122871/1000000)⟩⟩, ⟨.polynomial 14, [21, 60, 10, 64, 40], ⟨259, true, (30649/250000)⟩⟩, ⟨.polynomial 16, [28, 9, 77, 86, 0, 7, 51], ⟨256, true, (6549/62500)⟩⟩, ⟨.polynomial 19, [73, 80, 25, 7, 72, 21, 50], ⟨137, true, (180837/1000000)⟩⟩]
def state10 : List Endpoint := [⟨137, true, (180837/1000000)⟩, ⟨256, true, (6549/62500)⟩, ⟨259, true, (30649/250000)⟩, ⟨78, true, (122871/1000000)⟩, ⟨38, true, (58401/500000)⟩, ⟨156, true, (107777/1000000)⟩, ⟨146, true, (162121/1000000)⟩, ⟨235, true, (197509/1000000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.polynomial 20, [21, 73, 81, 92, 90, 7, 46], ⟨27, true, (3393/20000)⟩⟩, ⟨.polynomial 24, [9, 27, 23, 74, 16, 70, 46], ⟨257, true, (129651/1000000)⟩⟩, ⟨.polynomial 25, [14, 88, 90, 74, 6, 7, 59], ⟨168, true, (60167/500000)⟩⟩, ⟨.polynomial 50, [91, 37, 44, 89, 90, 0, 56], ⟨156, true, (11753/100000)⟩⟩, ⟨.polynomial 26, [3, 94, 85], ⟨24, true, (7113/20000)⟩⟩, ⟨.polynomial 27, [98, 94, 6], ⟨25, true, (9087/31250)⟩⟩, ⟨.polynomial 31, [96, 9, 70], ⟨48, true, (308871/1000000)⟩⟩, ⟨.polynomial 51, [23, 43], ⟨15, true, (121577/1000000)⟩⟩]
def state11 : List Endpoint := [⟨15, true, (121577/1000000)⟩, ⟨48, true, (308871/1000000)⟩, ⟨25, true, (9087/31250)⟩, ⟨24, true, (7113/20000)⟩, ⟨156, true, (11753/100000)⟩, ⟨168, true, (60167/500000)⟩, ⟨257, true, (129651/1000000)⟩, ⟨27, true, (3393/20000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.polynomial 37, [73, 43], ⟨248, true, (116181/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 1,9, true⟩, [68, 10, 98, 102, 94, 22, 72], ⟨169, true, (15181/125000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 5,7, true⟩, [68, 89, 93, 103, 27, 8, 37], ⟨567, true, (70619/500000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,5, false⟩, [67, 83, 97, 21, 30, 89, 81], ⟨456, true, (9101/50000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 0,8, false⟩, [67, 0, 101, 103, 5, 100], ⟨68, true, (135169/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 2,3, false⟩, [67, 10, 0, 99, 107, 28, 95], ⟨236, true, (16609/125000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 5,9, false⟩, [66, 86, 94, 0, 16, 54, 77], ⟨569, true, (5043/50000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 3,8, false⟩, [66, 84, 13, 96, 97, 90, 27], ⟨378, true, (15181/125000)⟩⟩]
def state12 : List Endpoint := [⟨378, true, (15181/125000)⟩, ⟨569, true, (5043/50000)⟩, ⟨236, true, (16609/125000)⟩, ⟨68, true, (135169/1000000)⟩, ⟨456, true, (9101/50000)⟩, ⟨567, true, (70619/500000)⟩, ⟨169, true, (15181/125000)⟩, ⟨248, true, (116181/1000000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def kept13 : List Endpoint := [⟨378, true, (15181/125000)⟩, ⟨569, true, (5043/50000)⟩, ⟨236, true, (16609/125000)⟩, ⟨68, true, (135169/1000000)⟩, ⟨567, true, (70619/500000)⟩, ⟨169, true, (15181/125000)⟩, ⟨248, true, (116181/1000000)⟩, ⟨15, true, (121577/1000000)⟩, ⟨25, true, (9087/31250)⟩, ⟨24, true, (7113/20000)⟩, ⟨156, true, (11753/100000)⟩, ⟨137, true, (180837/1000000)⟩, ⟨256, true, (6549/62500)⟩, ⟨259, true, (30649/250000)⟩, ⟨38, true, (58401/500000)⟩, ⟨146, true, (162121/1000000)⟩, ⟨235, true, (197509/1000000)⟩, ⟨234, true, (2403/20000)⟩, ⟨246, true, (321837/1000000)⟩, ⟨124, true, (705807/1000000)⟩, ⟨237, true, (1099/10000)⟩, ⟨267, true, (135837/1000000)⟩, ⟨568, false, (627567/1000000)⟩, ⟨346, false, (136389/200000)⟩, ⟨246, false, (597/1000)⟩, ⟨57, false, (597/1000)⟩, ⟨359, true, (118913/1000000)⟩, ⟨589, true, (106073/1000000)⟩, ⟨158, false, (2576783877/3125000000)⟩, ⟨149, false, (7232161083/13750000000)⟩, ⟨138, false, (69/100)⟩, ⟨134, false, (873447/1000000)⟩, ⟨345, false, (280902572113/500000000000)⟩, ⟨129, false, (6232563752189/11000000000000)⟩, ⟨128, false, (833708894199/1000000000000)⟩, ⟨258, false, (419392388319/500000000000)⟩, ⟨124, false, (873447/1000000)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (328383754461/500000000000)⟩, ⟨89, false, (876329/1000000)⟩, ⟨18, false, (46861/62500)⟩, ⟨45, false, (69/100)⟩, ⟨35, false, (875963/1000000)⟩, ⟨29, false, (5958673173263/11000000000000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨678, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (126553/1000000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (219097427887/500000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (109774381553/250000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (237852406229/500000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked13 : references state12 [0, 1, 2, 3, 5, 6, 7, 8, 10, 11, 12, 16, 17, 18, 20, 22, 23, 24, 30, 38, 41, 44, 48, 49, 51, 52, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 73, 74, 75, 76, 77, 78, 79, 80, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 95, 96, 97, 98, 99, 100, 101, 102, 104, 105, 106, 107, 108, 109, 110] = some kept13 := by decide +kernel

def steps13 : List Step := [⟨.barycentric ⟨(2,4,6), 7, 5,9, false⟩, [24, 50, 21, 64, 13, 51, 1], ⟨579, true, (49417/500000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 3,7, false⟩, [34, 6, 63, 64, 21, 12, 56], ⟨367, true, (111039/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,6, true⟩, [34, 55, 59, 62, 4, 20, 14], ⟨267, true, (36341/250000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 1,6, false⟩, [35, 56, 60, 63, 59, 18, 13], ⟨167, true, (54251/500000)⟩⟩, ⟨.barycentric ⟨(3,4,6), 7, 5,1, false⟩, [27, 54, 2, 64, 62, 58, 14], ⟨157, true, (162729/1000000)⟩⟩, ⟨.barycentric ⟨(5,6,8), 7, 0,8, false⟩, [27, 51, 52, 9, 75, 8], ⟨78, true, (983/8000)⟩⟩, ⟨.barycentric ⟨(5,6,8), 7, 2,3, false⟩, [28, 52, 53, 10, 22, 8, 71], ⟨237, true, (28599/250000)⟩⟩, ⟨.polynomial 38, [26, 40], ⟨249, true, (4949/12500)⟩⟩]
def state13 : List Endpoint := [⟨249, true, (4949/12500)⟩, ⟨237, true, (28599/250000)⟩, ⟨78, true, (983/8000)⟩, ⟨157, true, (162729/1000000)⟩, ⟨167, true, (54251/500000)⟩, ⟨267, true, (36341/250000)⟩, ⟨367, true, (111039/1000000)⟩, ⟨579, true, (49417/500000)⟩] ++ kept13
theorem checked13 : replayWithCorners facts clauses kept13 steps13 = some state13 := by
  decide +kernel

def steps14 : List Step := [⟨.polynomial 40, [58, 4], ⟨124, true, (11068/15625)⟩⟩, ⟨.polynomial 43, [81, 3, 58], ⟨48, true, (2471/8000)⟩⟩, ⟨.polynomial 44, [81, 77, 14], ⟨57, true, (163619/500000)⟩⟩, ⟨.polynomial 45, [80, 78, 7], ⟨17, true, (147251/500000)⟩⟩, ⟨.polynomial 46, [14, 75, 68], ⟨123, true, (39859/125000)⟩⟩, ⟨.polynomial 47, [77, 10, 63], ⟨246, true, (82841/250000)⟩⟩, ⟨.polynomial 48, [77, 76, 19], ⟨129, true, (38431/125000)⟩⟩, ⟨.polynomial 49, [72, 15, 62], ⟨358, true, (38431/125000)⟩⟩]
def state14 : List Endpoint := [⟨358, true, (38431/125000)⟩, ⟨129, true, (38431/125000)⟩, ⟨246, true, (82841/250000)⟩, ⟨123, true, (39859/125000)⟩, ⟨17, true, (147251/500000)⟩, ⟨57, true, (163619/500000)⟩, ⟨48, true, (2471/8000)⟩, ⟨124, true, (11068/15625)⟩] ++ state13
theorem checked14 : replayWithCorners facts clauses state13 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.polynomial 2, [92, 86, 24, 30, 58], ⟨28, true, (56227/500000)⟩⟩, ⟨.polynomial 4, [90, 87, 7, 88, 58], ⟨68, true, (13517/100000)⟩⟩, ⟨.polynomial 52, [35, 81, 5, 4, 54], ⟨236, true, (26753/200000)⟩⟩, ⟨.polynomial 5, [6, 25, 84, 10, 53], ⟨234, true, (30863/250000)⟩⟩, ⟨.polynomial 6, [7, 4, 85, 78, 50], ⟨235, true, (201143/1000000)⟩⟩, ⟨.polynomial 53, [28, 48, 91, 69, 49], ⟨59, true, (93913/1000000)⟩⟩, ⟨.polynomial 10, [13, 78, 85, 83, 60], ⟨146, true, (162481/1000000)⟩⟩, ⟨.polynomial 12, [6, 7, 93, 88, 58], ⟨38, true, (23633/200000)⟩⟩]
def state15 : List Endpoint := [⟨38, true, (23633/200000)⟩, ⟨146, true, (162481/1000000)⟩, ⟨59, true, (93913/1000000)⟩, ⟨235, true, (201143/1000000)⟩, ⟨234, true, (30863/250000)⟩, ⟨236, true, (26753/200000)⟩, ⟨68, true, (13517/100000)⟩, ⟨28, true, (56227/500000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.polynomial 14, [16, 72, 9, 75, 53], ⟨259, true, (24873/200000)⟩⟩, ⟨.polynomial 19, [83, 89, 20, 5, 82, 16, 62], ⟨137, true, (183649/1000000)⟩⟩, ⟨.polynomial 20, [35, 83, 90, 100, 98, 5, 58], ⟨27, true, (170917/1000000)⟩⟩, ⟨.polynomial 24, [7, 22, 18, 84, 14, 80, 58], ⟨257, true, (132373/1000000)⟩⟩, ⟨.polynomial 25, [12, 97, 98, 84, 4, 38, 70], ⟨168, true, (122177/1000000)⟩⟩, ⟨.polynomial 50, [99, 34, 56, 98, 7, 0, 68], ⟨156, true, (120529/1000000)⟩⟩, ⟨.polynomial 26, [3, 102, 94], ⟨24, true, (356917/1000000)⟩⟩, ⟨.polynomial 33, [12, 94, 87], ⟨123, true, (63953/200000)⟩⟩]
def state16 : List Endpoint := [⟨123, true, (63953/200000)⟩, ⟨24, true, (356917/1000000)⟩, ⟨156, true, (120529/1000000)⟩, ⟨168, true, (122177/1000000)⟩, ⟨257, true, (132373/1000000)⟩, ⟨27, true, (170917/1000000)⟩, ⟨137, true, (183649/1000000)⟩, ⟨259, true, (24873/200000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def kept17 : List Endpoint := [⟨123, true, (63953/200000)⟩, ⟨24, true, (356917/1000000)⟩, ⟨156, true, (120529/1000000)⟩, ⟨168, true, (122177/1000000)⟩, ⟨257, true, (132373/1000000)⟩, ⟨137, true, (183649/1000000)⟩, ⟨259, true, (24873/200000)⟩, ⟨38, true, (23633/200000)⟩, ⟨146, true, (162481/1000000)⟩, ⟨59, true, (93913/1000000)⟩, ⟨235, true, (201143/1000000)⟩, ⟨234, true, (30863/250000)⟩, ⟨68, true, (13517/100000)⟩, ⟨358, true, (38431/125000)⟩, ⟨129, true, (38431/125000)⟩, ⟨246, true, (82841/250000)⟩, ⟨17, true, (147251/500000)⟩, ⟨57, true, (163619/500000)⟩, ⟨237, true, (28599/250000)⟩, ⟨78, true, (983/8000)⟩, ⟨267, true, (36341/250000)⟩, ⟨579, true, (49417/500000)⟩, ⟨248, true, (116181/1000000)⟩, ⟨568, false, (627567/1000000)⟩, ⟨346, false, (136389/200000)⟩, ⟨246, false, (597/1000)⟩, ⟨57, false, (597/1000)⟩, ⟨359, true, (118913/1000000)⟩, ⟨158, false, (2576783877/3125000000)⟩, ⟨138, false, (69/100)⟩, ⟨134, false, (873447/1000000)⟩, ⟨345, false, (280902572113/500000000000)⟩, ⟨129, false, (6232563752189/11000000000000)⟩, ⟨128, false, (833708894199/1000000000000)⟩, ⟨258, false, (419392388319/500000000000)⟩, ⟨124, false, (873447/1000000)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (328383754461/500000000000)⟩, ⟨89, false, (876329/1000000)⟩, ⟨18, false, (46861/62500)⟩, ⟨45, false, (69/100)⟩, ⟨35, false, (875963/1000000)⟩, ⟨29, false, (5958673173263/11000000000000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨678, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (126553/1000000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (219097427887/500000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (109774381553/250000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (237852406229/500000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked17 : references state16 [0, 1, 2, 3, 4, 6, 7, 8, 9, 10, 11, 12, 14, 16, 17, 18, 20, 21, 25, 26, 29, 31, 38, 54, 55, 56, 57, 58, 60, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108] = some kept17 := by decide +kernel

def steps17 : List Step := [⟨.polynomial 51, [16, 26], ⟨15, true, (122637/1000000)⟩⟩, ⟨.polynomial 54, [16, 37], ⟨256, true, (107863/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 1,9, true⟩, [45, 0, 71, 75, 68, 16, 49], ⟨169, true, (121903/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 5,7, true⟩, [45, 63, 67, 76, 20, 7, 24], ⟨567, true, (28761/200000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 2,3, false⟩, [43, 7, 16, 71, 78, 4, 67], ⟨236, true, (133881/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 5,9, false⟩, [42, 59, 66, 0, 11, 32, 52], ⟨569, true, (10111/100000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 3,8, false⟩, [42, 57, 10, 68, 69, 63, 19], ⟨378, true, (121903/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 2,3, false⟩, [42, 15, 68, 22, 18, 7], ⟨236, true, (26891/200000)⟩⟩]
def state17 : List Endpoint := [⟨236, true, (26891/200000)⟩, ⟨378, true, (121903/1000000)⟩, ⟨569, true, (10111/100000)⟩, ⟨236, true, (133881/1000000)⟩, ⟨567, true, (28761/200000)⟩, ⟨169, true, (121903/1000000)⟩, ⟨256, true, (107863/1000000)⟩, ⟨15, true, (122637/1000000)⟩] ++ kept17
theorem checked17 : replayWithCorners facts clauses kept17 steps17 = some state17 := by
  decide +kernel

def steps18 : List Step := [⟨.barycentric ⟨(2,4,6), 7, 5,9, false⟩, [33, 56, 28, 70, 14, 57, 2], ⟨579, true, (99149/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 3,7, false⟩, [41, 6, 69, 70, 27, 14, 62], ⟨367, true, (56241/500000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,6, true⟩, [41, 61, 65, 68, 2, 25, 8], ⟨267, true, (74631/500000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 1,6, false⟩, [42, 62, 66, 69, 65, 19, 13], ⟨167, true, (54529/500000)⟩⟩, ⟨.barycentric ⟨(3,4,6), 7, 5,1, false⟩, [36, 60, 2, 70, 68, 64, 14], ⟨157, true, (41211/250000)⟩⟩, ⟨.barycentric ⟨(5,6,8), 7, 2,3, false⟩, [36, 58, 59, 9, 23, 5, 76], ⟨237, true, (115169/1000000)⟩⟩, ⟨.polynomial 40, [62, 2], ⟨124, true, (177227/250000)⟩⟩, ⟨.polynomial 55, [88, 84, 13], ⟨25, true, (293863/1000000)⟩⟩]
def state18 : List Endpoint := [⟨25, true, (293863/1000000)⟩, ⟨124, true, (177227/250000)⟩, ⟨237, true, (115169/1000000)⟩, ⟨157, true, (41211/250000)⟩, ⟨167, true, (54529/500000)⟩, ⟨267, true, (74631/500000)⟩, ⟨367, true, (56241/500000)⟩, ⟨579, true, (99149/1000000)⟩] ++ state17
theorem checked18 : replayWithCorners facts clauses state17 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.polynomial 44, [85, 81, 12], ⟨57, true, (65961/200000)⟩⟩, ⟨.polynomial 45, [84, 82, 5], ⟨17, true, (147529/500000)⟩⟩, ⟨.polynomial 46, [10, 79, 72], ⟨123, true, (64091/200000)⟩⟩, ⟨.polynomial 47, [81, 8, 67], ⟨246, true, (167631/500000)⟩⟩, ⟨.polynomial 48, [81, 80, 17], ⟨129, true, (307903/1000000)⟩⟩, ⟨.polynomial 49, [76, 14, 67], ⟨358, true, (307903/1000000)⟩⟩, ⟨.polynomial 2, [96, 90, 6, 29, 63], ⟨28, true, (56661/500000)⟩⟩, ⟨.polynomial 52, [34, 84, 4, 3, 58], ⟨236, true, (136147/1000000)⟩⟩]
def state19 : List Endpoint := [⟨236, true, (136147/1000000)⟩, ⟨28, true, (56661/500000)⟩, ⟨358, true, (307903/1000000)⟩, ⟨129, true, (307903/1000000)⟩, ⟨246, true, (167631/500000)⟩, ⟨123, true, (64091/200000)⟩, ⟨17, true, (147529/500000)⟩, ⟨57, true, (65961/200000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.polynomial 5, [5, 46, 87, 9, 57], ⟨234, true, (24747/200000)⟩⟩, ⟨.polynomial 6, [6, 3, 88, 81, 54], ⟨235, true, (202059/1000000)⟩⟩, ⟨.polynomial 7, [94, 75, 35, 76, 66], ⟨589, true, (26549/250000)⟩⟩, ⟨.polynomial 53, [26, 0, 95, 74, 55], ⟨59, true, (94067/1000000)⟩⟩, ⟨.polynomial 10, [13, 82, 89, 87, 65], ⟨146, true, (508/3125)⟩⟩, ⟨.polynomial 12, [6, 7, 97, 92, 63], ⟨38, true, (23709/200000)⟩⟩, ⟨.polynomial 19, [86, 92, 17, 5, 85, 15, 66], ⟨137, true, (18417/100000)⟩⟩, ⟨.polynomial 20, [32, 86, 93, 103, 101, 5, 62], ⟨27, true, (85639/500000)⟩⟩]
def state20 : List Endpoint := [⟨27, true, (85639/500000)⟩, ⟨137, true, (18417/100000)⟩, ⟨38, true, (23709/200000)⟩, ⟨146, true, (508/3125)⟩, ⟨59, true, (94067/1000000)⟩, ⟨589, true, (26549/250000)⟩, ⟨235, true, (202059/1000000)⟩, ⟨234, true, (24747/200000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def kept21 : List Endpoint := [⟨27, true, (85639/500000)⟩, ⟨137, true, (18417/100000)⟩, ⟨38, true, (23709/200000)⟩, ⟨146, true, (508/3125)⟩, ⟨59, true, (94067/1000000)⟩, ⟨589, true, (26549/250000)⟩, ⟨235, true, (202059/1000000)⟩, ⟨234, true, (24747/200000)⟩, ⟨236, true, (136147/1000000)⟩, ⟨358, true, (307903/1000000)⟩, ⟨129, true, (307903/1000000)⟩, ⟨246, true, (167631/500000)⟩, ⟨123, true, (64091/200000)⟩, ⟨17, true, (147529/500000)⟩, ⟨57, true, (65961/200000)⟩, ⟨124, true, (177227/250000)⟩, ⟨237, true, (115169/1000000)⟩, ⟨157, true, (41211/250000)⟩, ⟨579, true, (99149/1000000)⟩, ⟨169, true, (121903/1000000)⟩, ⟨156, true, (120529/1000000)⟩, ⟨68, true, (13517/100000)⟩, ⟨78, true, (983/8000)⟩, ⟨248, true, (116181/1000000)⟩, ⟨568, false, (627567/1000000)⟩, ⟨346, false, (136389/200000)⟩, ⟨57, false, (597/1000)⟩, ⟨158, false, (2576783877/3125000000)⟩, ⟨138, false, (69/100)⟩, ⟨134, false, (873447/1000000)⟩, ⟨345, false, (280902572113/500000000000)⟩, ⟨129, false, (6232563752189/11000000000000)⟩, ⟨128, false, (833708894199/1000000000000)⟩, ⟨258, false, (419392388319/500000000000)⟩, ⟨124, false, (873447/1000000)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (328383754461/500000000000)⟩, ⟨89, false, (876329/1000000)⟩, ⟨45, false, (69/100)⟩, ⟨35, false, (875963/1000000)⟩, ⟨29, false, (5958673173263/11000000000000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨678, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (126553/1000000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (219097427887/500000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (109774381553/250000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (237852406229/500000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked21 : references state20 [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 12, 13, 14, 15, 17, 18, 19, 23, 29, 34, 44, 51, 54, 55, 56, 58, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106] = some kept21 := by decide +kernel

def steps21 : List Step := [⟨.polynomial 24, [7, 17, 15, 53, 12, 49, 29], ⟨257, true, (132953/1000000)⟩⟩, ⟨.polynomial 25, [10, 66, 67, 53, 3, 21, 40], ⟨168, true, (61341/500000)⟩⟩, ⟨.polynomial 50, [68, 21, 7, 67, 6, 0, 39], ⟨156, true, (60489/500000)⟩⟩, ⟨.polynomial 26, [3, 71, 63], ⟨24, true, (178639/500000)⟩⟩, ⟨.polynomial 33, [12, 63, 56], ⟨123, true, (322147/1000000)⟩⟩, ⟨.polynomial 51, [18, 31], ⟨15, true, (30717/250000)⟩⟩, ⟨.polynomial 54, [17, 41], ⟨256, true, (27283/250000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 1,9, true⟩, [48, 0, 74, 78, 71, 17, 52], ⟨169, true, (24393/200000)⟩⟩]
def state21 : List Endpoint := [⟨169, true, (24393/200000)⟩, ⟨256, true, (27283/250000)⟩, ⟨15, true, (30717/250000)⟩, ⟨123, true, (322147/1000000)⟩, ⟨24, true, (178639/500000)⟩, ⟨156, true, (60489/500000)⟩, ⟨168, true, (61341/500000)⟩, ⟨257, true, (132953/1000000)⟩] ++ kept21
theorem checked21 : replayWithCorners facts clauses kept21 steps21 = some state21 := by
  decide +kernel

def steps22 : List Step := [⟨.barycentric ⟨(0,2,9), 6, 5,7, true⟩, [48, 66, 70, 79, 22, 7, 26], ⟨567, true, (18069/125000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 3,8, false⟩, [44, 58, 8, 69, 70, 64, 18], ⟨378, true, (24393/200000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 2,3, false⟩, [44, 13, 69, 21, 17, 5], ⟨236, true, (68413/500000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 3,7, false⟩, [42, 3, 69, 70, 27, 12, 62], ⟨367, true, (3523/31250)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,6, true⟩, [42, 61, 65, 68, 1, 23, 5], ⟨267, true, (151149/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 1,6, false⟩, [43, 62, 66, 69, 65, 16, 10], ⟨167, true, (54573/500000)⟩⟩, ⟨.barycentric ⟨(3,4,6), 7, 5,1, false⟩, [39, 60, 2, 70, 68, 64, 11], ⟨157, true, (165159/1000000)⟩⟩, ⟨.barycentric ⟨(5,6,8), 7, 2,3, false⟩, [39, 58, 59, 6, 21, 4, 76], ⟨237, true, (14457/125000)⟩⟩]
def state22 : List Endpoint := [⟨237, true, (14457/125000)⟩, ⟨157, true, (165159/1000000)⟩, ⟨167, true, (54573/500000)⟩, ⟨267, true, (151149/1000000)⟩, ⟨367, true, (3523/31250)⟩, ⟨236, true, (68413/500000)⟩, ⟨378, true, (24393/200000)⟩, ⟨567, true, (18069/125000)⟩] ++ state21
theorem checked22 : replayWithCorners facts clauses state21 steps22 = some state22 := by
  decide +kernel

def steps23 : List Step := [⟨.polynomial 40, [62, 2], ⟨124, true, (177249/250000)⟩⟩, ⟨.polynomial 55, [88, 84, 10], ⟨25, true, (73783/250000)⟩⟩, ⟨.polynomial 45, [83, 81, 4], ⟨17, true, (147573/500000)⟩⟩, ⟨.polynomial 46, [8, 78, 71], ⟨123, true, (161413/500000)⟩⟩, ⟨.polynomial 47, [80, 7, 66], ⟨246, true, (337149/1000000)⟩⟩, ⟨.polynomial 48, [80, 79, 13], ⟨129, true, (61593/200000)⟩⟩, ⟨.polynomial 49, [75, 12, 66], ⟨358, true, (61593/200000)⟩⟩, ⟨.polynomial 2, [95, 89, 5, 25, 62], ⟨28, true, (113621/1000000)⟩⟩]
def state23 : List Endpoint := [⟨28, true, (113621/1000000)⟩, ⟨358, true, (61593/200000)⟩, ⟨129, true, (61593/200000)⟩, ⟨246, true, (337149/1000000)⟩, ⟨123, true, (161413/500000)⟩, ⟨17, true, (147573/500000)⟩, ⟨25, true, (73783/250000)⟩, ⟨124, true, (177249/250000)⟩] ++ state22
theorem checked23 : replayWithCorners facts clauses state22 steps23 = some state23 := by
  decide +kernel

def kept24 : List Endpoint := [⟨28, true, (113621/1000000)⟩, ⟨358, true, (61593/200000)⟩, ⟨129, true, (61593/200000)⟩, ⟨246, true, (337149/1000000)⟩, ⟨123, true, (161413/500000)⟩, ⟨17, true, (147573/500000)⟩, ⟨124, true, (177249/250000)⟩, ⟨237, true, (14457/125000)⟩, ⟨157, true, (165159/1000000)⟩, ⟨169, true, (24393/200000)⟩, ⟨15, true, (30717/250000)⟩, ⟨24, true, (178639/500000)⟩, ⟨156, true, (60489/500000)⟩, ⟨59, true, (94067/1000000)⟩, ⟨234, true, (24747/200000)⟩, ⟨68, true, (13517/100000)⟩, ⟨78, true, (983/8000)⟩, ⟨248, true, (116181/1000000)⟩, ⟨346, false, (136389/200000)⟩, ⟨57, false, (597/1000)⟩, ⟨158, false, (2576783877/3125000000)⟩, ⟨138, false, (69/100)⟩, ⟨134, false, (873447/1000000)⟩, ⟨345, false, (280902572113/500000000000)⟩, ⟨129, false, (6232563752189/11000000000000)⟩, ⟨128, false, (833708894199/1000000000000)⟩, ⟨258, false, (419392388319/500000000000)⟩, ⟨124, false, (873447/1000000)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (328383754461/500000000000)⟩, ⟨89, false, (876329/1000000)⟩, ⟨45, false, (69/100)⟩, ⟨35, false, (875963/1000000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (126553/1000000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (219097427887/500000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (109774381553/250000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (237852406229/500000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked24 : references state23 [0, 1, 2, 3, 4, 5, 7, 8, 9, 16, 18, 20, 21, 28, 31, 45, 46, 47, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 65, 66, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 88, 89, 90, 91, 92, 93, 94, 95, 96] = some kept24 := by decide +kernel

def steps24 : List Step := [⟨.polynomial 52, [14, 50, 4, 3, 27], ⟨236, true, (17223/125000)⟩⟩, ⟨.polynomial 5, [5, 18, 53, 7, 26], ⟨234, true, (4963/40000)⟩⟩, ⟨.polynomial 6, [6, 3, 54, 47, 23], ⟨235, true, (101573/500000)⟩⟩, ⟨.polynomial 7, [58, 41, 16, 42, 34], ⟨589, true, (106217/1000000)⟩⟩, ⟨.polynomial 53, [14, 0, 59, 40, 24], ⟨59, true, (941/10000)⟩⟩, ⟨.polynomial 10, [11, 48, 55, 53, 34], ⟨146, true, (162573/1000000)⟩⟩, ⟨.polynomial 12, [6, 7, 61, 58, 32], ⟨38, true, (118663/1000000)⟩⟩, ⟨.polynomial 19, [52, 58, 15, 5, 51, 13, 35], ⟨137, true, (576/3125)⟩⟩]
def state24 : List Endpoint := [⟨137, true, (576/3125)⟩, ⟨38, true, (118663/1000000)⟩, ⟨146, true, (162573/1000000)⟩, ⟨59, true, (941/10000)⟩, ⟨589, true, (106217/1000000)⟩, ⟨235, true, (101573/500000)⟩, ⟨234, true, (4963/40000)⟩, ⟨236, true, (17223/125000)⟩] ++ kept24
theorem checked24 : replayWithCorners facts clauses kept24 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.polynomial 20, [19, 52, 59, 67, 65, 5, 31], ⟨27, true, (85759/500000)⟩⟩, ⟨.polynomial 24, [7, 17, 15, 53, 13, 49, 31], ⟨257, true, (33331/250000)⟩⟩, ⟨.polynomial 25, [11, 64, 65, 53, 3, 22, 42], ⟨168, true, (24553/200000)⟩⟩, ⟨.polynomial 50, [66, 20, 7, 65, 6, 0, 41], ⟨156, true, (121043/1000000)⟩⟩, ⟨.polynomial 26, [3, 69, 63], ⟨24, true, (178759/500000)⟩⟩, ⟨.polynomial 33, [12, 63, 56], ⟨123, true, (40473/125000)⟩⟩, ⟨.polynomial 51, [19, 33], ⟨15, true, (24581/200000)⟩⟩, ⟨.polynomial 54, [18, 43], ⟨256, true, (54873/500000)⟩⟩]
def state25 : List Endpoint := [⟨256, true, (54873/500000)⟩, ⟨15, true, (24581/200000)⟩, ⟨123, true, (40473/125000)⟩, ⟨24, true, (178759/500000)⟩, ⟨156, true, (121043/1000000)⟩, ⟨168, true, (24553/200000)⟩, ⟨257, true, (33331/250000)⟩, ⟨27, true, (85759/500000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def steps26 : List Step := [⟨.barycentric ⟨(0,2,5), 6, 1,9, true⟩, [49, 0, 72, 76, 69, 18, 52], ⟨169, true, (121973/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 3,8, false⟩, [45, 57, 7, 68, 69, 63, 18], ⟨378, true, (121973/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 2,3, false⟩, [45, 12, 68, 21, 16, 4], ⟨236, true, (13819/100000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 3,7, false⟩, [43, 2, 68, 69, 26, 11, 61], ⟨367, true, (56433/500000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,6, true⟩, [43, 60, 64, 67, 1, 23, 4], ⟨267, true, (76049/500000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 1,6, false⟩, [44, 61, 65, 68, 64, 15, 9], ⟨167, true, (109159/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,6), 7, 5,1, false⟩, [40, 59, 2, 69, 67, 63, 10], ⟨157, true, (82603/500000)⟩⟩, ⟨.polynomial 40, [60, 1], ⟨124, true, (709009/1000000)⟩⟩]
def state26 : List Endpoint := [⟨124, true, (709009/1000000)⟩, ⟨157, true, (82603/500000)⟩, ⟨167, true, (109159/1000000)⟩, ⟨267, true, (76049/500000)⟩, ⟨367, true, (56433/500000)⟩, ⟨236, true, (13819/100000)⟩, ⟨378, true, (121973/1000000)⟩, ⟨169, true, (121973/1000000)⟩] ++ state25
theorem checked26 : replayWithCorners facts clauses state25 steps26 = some state26 := by
  decide +kernel

def steps27 : List Step := [⟨.polynomial 55, [84, 80, 8], ⟨25, true, (147873/500000)⟩⟩, ⟨.polynomial 46, [6, 75, 68], ⟨123, true, (32419/100000)⟩⟩, ⟨.polynomial 47, [77, 5, 63], ⟨246, true, (169049/500000)⟩⟩, ⟨.polynomial 48, [77, 76, 10], ⟨129, true, (307973/1000000)⟩⟩, ⟨.polynomial 49, [72, 10, 63], ⟨358, true, (307973/1000000)⟩⟩, ⟨.polynomial 2, [90, 84, 4, 22, 61], ⟨28, true, (7109/62500)⟩⟩, ⟨.polynomial 52, [28, 80, 4, 3, 57], ⟨236, true, (138699/1000000)⟩⟩, ⟨.polynomial 5, [5, 48, 83, 7, 56], ⟨234, true, (124267/1000000)⟩⟩]
def state27 : List Endpoint := [⟨234, true, (124267/1000000)⟩, ⟨236, true, (138699/1000000)⟩, ⟨28, true, (7109/62500)⟩, ⟨358, true, (307973/1000000)⟩, ⟨129, true, (307973/1000000)⟩, ⟨246, true, (169049/500000)⟩, ⟨123, true, (32419/100000)⟩, ⟨25, true, (147873/500000)⟩] ++ state26
theorem checked27 : replayWithCorners facts clauses state26 steps27 = some state27 := by
  decide +kernel

def kept28 : List Endpoint := [⟨234, true, (124267/1000000)⟩, ⟨236, true, (138699/1000000)⟩, ⟨28, true, (7109/62500)⟩, ⟨358, true, (307973/1000000)⟩, ⟨129, true, (307973/1000000)⟩, ⟨246, true, (169049/500000)⟩, ⟨123, true, (32419/100000)⟩, ⟨124, true, (709009/1000000)⟩, ⟨157, true, (82603/500000)⟩, ⟨169, true, (121973/1000000)⟩, ⟨15, true, (24581/200000)⟩, ⟨24, true, (178759/500000)⟩, ⟨156, true, (121043/1000000)⟩, ⟨59, true, (941/10000)⟩, ⟨68, true, (13517/100000)⟩, ⟨78, true, (983/8000)⟩, ⟨248, true, (116181/1000000)⟩, ⟨158, false, (2576783877/3125000000)⟩, ⟨138, false, (69/100)⟩, ⟨134, false, (873447/1000000)⟩, ⟨345, false, (280902572113/500000000000)⟩, ⟨128, false, (833708894199/1000000000000)⟩, ⟨258, false, (419392388319/500000000000)⟩, ⟨124, false, (873447/1000000)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (328383754461/500000000000)⟩, ⟨89, false, (876329/1000000)⟩, ⟨45, false, (69/100)⟩, ⟨35, false, (875963/1000000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (219097427887/500000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (109774381553/250000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (237852406229/500000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked28 : references state27 [0, 1, 2, 3, 4, 5, 6, 8, 9, 15, 17, 19, 20, 27, 47, 48, 49, 52, 53, 54, 55, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93] = some kept28 := by decide +kernel

def steps28 : List Step := [⟨.polynomial 6, [6, 3, 46, 39, 18], ⟨235, true, (203759/1000000)⟩⟩, ⟨.polynomial 7, [50, 35, 14, 36, 28], ⟨589, true, (53111/500000)⟩⟩, ⟨.polynomial 53, [12, 0, 51, 34, 19], ⟨59, true, (47053/500000)⟩⟩, ⟨.polynomial 10, [10, 40, 47, 45, 28], ⟨146, true, (81287/500000)⟩⟩, ⟨.polynomial 12, [6, 7, 53, 50, 26], ⟨38, true, (118709/1000000)⟩⟩, ⟨.polynomial 20, [16, 43, 50, 58, 56, 4, 25], ⟨27, true, (171659/1000000)⟩⟩, ⟨.polynomial 24, [6, 14, 13, 44, 12, 42, 25], ⟨257, true, (133513/1000000)⟩⟩, ⟨.polynomial 25, [10, 55, 56, 44, 2, 19, 35], ⟨168, true, (122781/1000000)⟩⟩]
def state28 : List Endpoint := [⟨168, true, (122781/1000000)⟩, ⟨257, true, (133513/1000000)⟩, ⟨27, true, (171659/1000000)⟩, ⟨38, true, (118709/1000000)⟩, ⟨146, true, (81287/500000)⟩, ⟨59, true, (47053/500000)⟩, ⟨589, true, (53111/500000)⟩, ⟨235, true, (203759/1000000)⟩] ++ kept28
theorem checked28 : replayWithCorners facts clauses kept28 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.polynomial 50, [57, 17, 6, 56, 5, 0, 34], ⟨156, true, (121053/1000000)⟩⟩, ⟨.polynomial 26, [3, 60, 54], ⟨24, true, (357659/1000000)⟩⟩, ⟨.polynomial 33, [11, 54, 47], ⟨123, true, (324699/1000000)⟩⟩, ⟨.polynomial 54, [16, 35], ⟨256, true, (22011/200000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 1,9, true⟩, [41, 0, 62, 66, 59, 16, 44], ⟨169, true, (60987/500000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 3,8, false⟩, [37, 49, 6, 58, 59, 53, 16], ⟨378, true, (60987/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 2,3, false⟩, [37, 10, 58, 19, 14, 3], ⟨236, true, (138917/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,6, true⟩, [35, 51, 53, 56, 0, 20, 3], ⟨267, true, (76291/500000)⟩⟩]
def state29 : List Endpoint := [⟨267, true, (76291/500000)⟩, ⟨236, true, (138917/1000000)⟩, ⟨378, true, (60987/500000)⟩, ⟨169, true, (60987/500000)⟩, ⟨256, true, (22011/200000)⟩, ⟨123, true, (324699/1000000)⟩, ⟨24, true, (357659/1000000)⟩, ⟨156, true, (121053/1000000)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.barycentric ⟨(3,4,5), 7, 1,6, false⟩, [36, 52, 54, 57, 53, 12, 7], ⟨167, true, (2729/25000)⟩⟩, ⟨.polynomial 40, [50, 0], ⟨124, true, (70901/100000)⟩⟩, ⟨.polynomial 55, [72, 68, 6], ⟨25, true, (59211/200000)⟩⟩, ⟨.polynomial 46, [4, 63, 56], ⟨123, true, (324917/1000000)⟩⟩, ⟨.polynomial 47, [65, 4, 53], ⟨246, true, (169291/500000)⟩⟩, ⟨.polynomial 48, [65, 64, 8], ⟨129, true, (153987/500000)⟩⟩, ⟨.polynomial 49, [60, 8, 53], ⟨358, true, (153987/500000)⟩⟩, ⟨.polynomial 2, [78, 72, 4, 18, 51], ⟨28, true, (56901/500000)⟩⟩]
def state30 : List Endpoint := [⟨28, true, (56901/500000)⟩, ⟨358, true, (153987/500000)⟩, ⟨129, true, (153987/500000)⟩, ⟨246, true, (169291/500000)⟩, ⟨123, true, (324917/1000000)⟩, ⟨25, true, (59211/200000)⟩, ⟨124, true, (70901/100000)⟩, ⟨167, true, (2729/25000)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

def kept31 : List Endpoint := [⟨28, true, (56901/500000)⟩, ⟨358, true, (153987/500000)⟩, ⟨129, true, (153987/500000)⟩, ⟨246, true, (169291/500000)⟩, ⟨123, true, (324917/1000000)⟩, ⟨124, true, (70901/100000)⟩, ⟨169, true, (60987/500000)⟩, ⟨24, true, (357659/1000000)⟩, ⟨156, true, (121053/1000000)⟩, ⟨59, true, (47053/500000)⟩, ⟨589, true, (53111/500000)⟩, ⟨234, true, (124267/1000000)⟩, ⟨68, true, (13517/100000)⟩, ⟨78, true, (983/8000)⟩, ⟨248, true, (116181/1000000)⟩, ⟨138, false, (69/100)⟩, ⟨345, false, (280902572113/500000000000)⟩, ⟨128, false, (833708894199/1000000000000)⟩, ⟨258, false, (419392388319/500000000000)⟩, ⟨124, false, (873447/1000000)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (328383754461/500000000000)⟩, ⟨89, false, (876329/1000000)⟩, ⟨35, false, (875963/1000000)⟩, ⟨24, false, (69/100)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (219097427887/500000000000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (109774381553/250000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (237852406229/500000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked31 : references state30 [0, 1, 2, 3, 4, 6, 11, 14, 15, 21, 22, 24, 38, 39, 40, 42, 44, 45, 46, 47, 48, 49, 50, 52, 54, 56, 57, 60, 61, 62, 63, 65, 66, 67, 68, 69, 70, 72, 73, 74, 75, 76, 77, 78, 79] = some kept31 := by decide +kernel

def steps31 : List Step := [⟨.polynomial 52, [11, 34, 4, 3, 19], ⟨236, true, (139181/1000000)⟩⟩, ⟨.polynomial 5, [5, 15, 37, 6, 18], ⟨234, true, (7773/62500)⟩⟩, ⟨.polynomial 6, [6, 3, 38, 32, 17], ⟨235, true, (51021/250000)⟩⟩, ⟨.polynomial 10, [8, 31, 37, 35, 24], ⟨146, true, (6503/40000)⟩⟩, ⟨.polynomial 12, [4, 5, 42, 40, 22], ⟨38, true, (118731/1000000)⟩⟩, ⟨.polynomial 20, [12, 34, 40, 47, 45, 2, 21], ⟨27, true, (21467/125000)⟩⟩, ⟨.polynomial 25, [7, 43, 44, 34, 1, 14, 29], ⟨168, true, (61393/500000)⟩⟩, ⟨.polynomial 50, [45, 13, 17, 44, 16, 0, 29], ⟨156, true, (60527/500000)⟩⟩]
def state31 : List Endpoint := [⟨156, true, (60527/500000)⟩, ⟨168, true, (61393/500000)⟩, ⟨27, true, (21467/125000)⟩, ⟨38, true, (118731/1000000)⟩, ⟨146, true, (6503/40000)⟩, ⟨235, true, (51021/250000)⟩, ⟨234, true, (7773/62500)⟩, ⟨236, true, (139181/1000000)⟩] ++ kept31
theorem checked31 : replayWithCorners facts clauses kept31 steps31 = some state31 := by
  decide +kernel

def steps32 : List Step := [⟨.polynomial 30, [49, 45, 4], ⟨14, true, (13943/40000)⟩⟩, ⟨.polynomial 33, [8, 43, 37], ⟨123, true, (325181/1000000)⟩⟩, ⟨.polynomial 54, [13, 30], ⟨256, true, (27553/250000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 7, 4,1, false⟩, [35, 46, 51, 5, 2, 16], ⟨147, true, (8909/62500)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 2,3, false⟩, [31, 8, 46, 15, 10, 2], ⟨236, true, (69647/500000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,6, true⟩, [29, 40, 42, 44, 0, 16, 2], ⟨267, true, (15283/100000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 1,6, false⟩, [30, 41, 43, 45, 42, 10, 6], ⟨167, true, (109161/1000000)⟩⟩, ⟨.polynomial 40, [41, 0], ⟨124, true, (709011/1000000)⟩⟩]
def state32 : List Endpoint := [⟨124, true, (709011/1000000)⟩, ⟨167, true, (109161/1000000)⟩, ⟨267, true, (15283/100000)⟩, ⟨236, true, (69647/500000)⟩, ⟨147, true, (8909/62500)⟩, ⟨256, true, (27553/250000)⟩, ⟨123, true, (325181/1000000)⟩, ⟨14, true, (13943/40000)⟩] ++ state31
theorem checked32 : replayWithCorners facts clauses state31 steps32 = some state32 := by
  decide +kernel

def steps33 : List Step := [⟨.polynomial 55, [59, 55, 5], ⟨25, true, (74053/250000)⟩⟩, ⟨.polynomial 46, [4, 51, 45], ⟨123, true, (162647/500000)⟩⟩, ⟨.polynomial 47, [53, 4, 44], ⟨246, true, (33883/100000)⟩⟩, ⟨.polynomial 2, [63, 57, 2, 14, 42], ⟨28, true, (11383/100000)⟩⟩, ⟨.polynomial 52, [18, 54, 2, 1, 39], ⟨236, true, (139431/1000000)⟩⟩, ⟨.polynomial 5, [3, 35, 57, 5, 38], ⟨234, true, (124421/1000000)⟩⟩, ⟨.polynomial 12, [2, 23, 60, 58, 40], ⟨38, true, (118741/1000000)⟩⟩, ⟨.polynomial 33, [2, 57, 51], ⟨123, true, (325431/1000000)⟩⟩]
def state33 : List Endpoint := [⟨123, true, (325431/1000000)⟩, ⟨38, true, (118741/1000000)⟩, ⟨234, true, (124421/1000000)⟩, ⟨236, true, (139431/1000000)⟩, ⟨28, true, (11383/100000)⟩, ⟨246, true, (33883/100000)⟩, ⟨123, true, (162647/500000)⟩, ⟨25, true, (74053/250000)⟩] ++ state32
theorem checked33 : replayWithCorners facts clauses state32 steps33 = some state33 := by
  decide +kernel

def kept34 : List Endpoint := [⟨123, true, (325431/1000000)⟩, ⟨38, true, (118741/1000000)⟩, ⟨234, true, (124421/1000000)⟩, ⟨246, true, (33883/100000)⟩, ⟨124, true, (709011/1000000)⟩, ⟨147, true, (8909/62500)⟩, ⟨156, true, (60527/500000)⟩, ⟨146, true, (6503/40000)⟩, ⟨358, true, (153987/500000)⟩, ⟨129, true, (153987/500000)⟩, ⟨68, true, (13517/100000)⟩, ⟨78, true, (983/8000)⟩, ⟨248, true, (116181/1000000)⟩, ⟨345, false, (280902572113/500000000000)⟩, ⟨128, false, (833708894199/1000000000000)⟩, ⟨258, false, (419392388319/500000000000)⟩, ⟨124, false, (873447/1000000)⟩, ⟨245, false, (69/100)⟩, ⟨35, false, (875963/1000000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨56, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked34 : references state33 [0, 1, 2, 5, 8, 12, 16, 20, 25, 26, 36, 37, 38, 40, 41, 42, 43, 44, 47, 49, 50, 51, 52, 53, 55, 57, 58, 59, 60, 61, 62, 63, 67, 68] = some kept34 := by decide +kernel

def steps34 : List Step := [⟨.polynomial 54, [3, 17], ⟨256, true, (110293/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 2,3, false⟩, [17, 8, 27, 4, 3, 1], ⟨236, true, (139489/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,6, true⟩, [15, 23, 25, 26, 0, 5, 1], ⟨267, true, (152957/1000000)⟩⟩, ⟨.polynomial 55, [35, 34, 2], ⟨25, true, (296293/1000000)⟩⟩, ⟨.polynomial 46, [2, 30, 26], ⟨123, true, (325489/1000000)⟩⟩, ⟨.polynomial 47, [32, 2, 25], ⟨246, true, (338957/1000000)⟩⟩, ⟨.polynomial 2, [39, 36, 2, 7, 24], ⟨28, true, (22769/200000)⟩⟩, ⟨.polynomial 52, [9, 33, 2, 1, 23], ⟨236, true, (139559/1000000)⟩⟩]
def state34 : List Endpoint := [⟨236, true, (139559/1000000)⟩, ⟨28, true, (22769/200000)⟩, ⟨246, true, (338957/1000000)⟩, ⟨123, true, (325489/1000000)⟩, ⟨25, true, (296293/1000000)⟩, ⟨267, true, (152957/1000000)⟩, ⟨236, true, (139489/1000000)⟩, ⟨256, true, (110293/1000000)⟩] ++ kept34
theorem checked34 : replayWithCorners facts clauses kept34 steps34 = some state34 := by
  decide +kernel

def steps35 : List Step := [⟨.polynomial 5, [3, 20, 36, 12, 22], ⟨234, true, (3889/31250)⟩⟩, ⟨.polynomial 12, [2, 17, 39, 37, 24], ⟨38, true, (118747/1000000)⟩⟩, ⟨.polynomial 33, [2, 36, 32], ⟨123, true, (325559/1000000)⟩⟩, ⟨.polynomial 54, [5, 28], ⟨256, true, (55167/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 2,3, false⟩, [28, 19, 38, 6, 3, 1], ⟨236, true, (139589/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,6, true⟩, [26, 34, 36, 37, 0, 7, 1], ⟨267, true, (76511/500000)⟩⟩, ⟨.polynomial 55, [46, 45, 2], ⟨25, true, (148167/500000)⟩⟩, ⟨.polynomial 46, [2, 41, 37], ⟨123, true, (325589/1000000)⟩⟩]
def state35 : List Endpoint := [⟨123, true, (325589/1000000)⟩, ⟨25, true, (148167/500000)⟩, ⟨267, true, (76511/500000)⟩, ⟨236, true, (139589/1000000)⟩, ⟨256, true, (55167/500000)⟩, ⟨123, true, (325559/1000000)⟩, ⟨38, true, (118747/1000000)⟩, ⟨234, true, (3889/31250)⟩] ++ state34
theorem checked35 : replayWithCorners facts clauses state34 steps35 = some state35 := by
  decide +kernel

def steps36 : List Step := [⟨.polynomial 47, [43, 2, 36], ⟨246, true, (169511/500000)⟩⟩, ⟨.polynomial 2, [50, 47, 2, 7, 35], ⟨28, true, (28463/250000)⟩⟩, ⟨.polynomial 52, [9, 44, 2, 1, 34], ⟨236, true, (1117/8000)⟩⟩, ⟨.polynomial 12, [1, 27, 49, 47, 34], ⟨38, true, (118749/1000000)⟩⟩, ⟨.polynomial 25, [28, 49, 50, 42, 0, 26, 38], ⟨168, true, (122789/1000000)⟩⟩, ⟨.polynomial 56, [50, 31, 0], ⟨18, true, (350959/1000000)⟩⟩, ⟨.polynomial 33, [3, 48, 44], ⟨123, true, (521/1600)⟩⟩]
def state36 : List Endpoint := [⟨123, true, (521/1600)⟩, ⟨18, true, (350959/1000000)⟩, ⟨168, true, (122789/1000000)⟩, ⟨38, true, (118749/1000000)⟩, ⟨236, true, (1117/8000)⟩, ⟨28, true, (28463/250000)⟩, ⟨246, true, (169511/500000)⟩] ++ state35
theorem checked36 : replayWithCorners facts clauses state35 steps36 = some state36 := by
  decide +kernel

def factor0 : Polynomial := [(-1,[0, 1]), (1,[0, 2]), ((-93/1000),[])]
def factor1 : Polynomial := [(-1,[4, 11]), (1,[0, 4]), (1,[10]), (-1,[0, 10]), ((-347/500),[])]
def factor2 : Polynomial := [(1,[5, 10]), (-1,[0, 10]), ((-350959/1000000),[])]
def factor3 : Polynomial := [(1,[2, 11]), (-1,[1, 11]), ((-93/1000),[])]
def factor4 : Polynomial := [(1,[2, 5]), (-1,[1, 5]), ((-521/1600),[])]
def factor5 : Polynomial := [(1,[5]), (-1,[1, 5]), (1,[1, 3]), ((-709011/1000000),[])]
def factor6 : Polynomial := [(1,[1, 13]), (1,[5, 12]), (-1,[1, 5]), ((-153987/500000),[])]
def factor7 : Polynomial := [(-1,[4, 11]), (1,[2, 11]), (1,[10]), (-1,[2]), ((-153987/500000),[])]
def factor8 : Polynomial := [(1,[4, 13]), (1,[5, 12]), (-1,[4, 5]), (-1,[12]), ((-93/1000),[])]
def factor9 : Polynomial := [(1,[5, 6]), (-1,[0, 6]), ((-93/1000),[])]
def factor10 : Polynomial := [(-1,[2, 7]), (-1,[5, 6]), (1,[2, 5]), ((-93/1000),[])]
def factor11 : Polynomial := [(-1,[6, 11]), (1,[0, 6]), (1,[7, 10]), (-1,[0, 10]), ((-13517/100000),[])]
def factor12 : Polynomial := [(-1,[9]), (-1,[5, 8]), (1,[5]), (1,[3, 8]), ((-8909/62500),[])]
def factor13 : Polynomial := [(-1,[8, 11]), (1,[0, 8]), (1,[9, 10]), (-1,[0, 10]), ((-983/8000),[])]
def factor14 : Polynomial := [(-1,[6, 13]), (1,[1, 13]), (1,[7, 12]), (-1,[1, 7]), ((-93/1000),[])]
def factor15 : Polynomial := [(-1,[4, 9]), (1,[2, 9]), (1,[8]), (-1,[2]), ((-93/1000),[])]
def factor16 : Polynomial := [(1,[5]),(-1,[3])]
def factor17 : Polynomial := [(1,[3]), (-1,[11]), (-1,[2, 3]), (1,[2, 11]), ((-93/1000),[])]
def factor18 : Polynomial := [(1,[3]), (-1,[11]), (-1,[3, 4]), (1,[4, 11]), ((-93/1000),[])]
def factor19 : Polynomial := [(1,[4]), (-1,[12]), (-1,[3, 4]), (1,[3, 12]), ((-93/1000),[])]
def factor20 : Polynomial := [(1,[4]), (-1,[12]), (-1,[4, 5]), (1,[5, 12]), ((-93/1000),[])]
def factor21 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor22 : Polynomial := [(1,[4]),(-1,[3])]
def factor23 : Polynomial := [(1,[3]),(-1,[3,1]),(-93/250,[])]
namespace CoordinateRelation24
def rel : Relation := Relation.quad (0,2,3,1) [6] false
end CoordinateRelation24
def factor24 : Polynomial := [(-1,[0, 1]), (1,[2, 5]), ((-449/1000),[])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13, factor14, factor15, factor16, factor17, factor18, factor19, factor20, factor21, factor22, factor23, factor24]
theorem coordinateFactors_hold (p : MixedPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state36, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
  · have he := hb (⟨23, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,3) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,3)) at he
    rw [← hsg] at he
    unfold factor0
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨58, true, (347/500)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,5,8) false hs (by decide) (by decide +kernel)
    change (((347/500):ℚ):ℝ) ≤ areaVars W (areaIndex (0,5,8)) at he
    rw [← hsg] at he
    unfold factor1
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨18, true, (350959/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,8) false hs (by decide) (by decide +kernel)
    change (((350959/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,8)) at he
    rw [← hsg] at he
    unfold factor2
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨238, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,8) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,8)) at he
    rw [← hsg] at he
    unfold factor3
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨123, true, (521/1600)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,1) true hs (by decide) (by decide +kernel)
    change (((521/1600):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,1)) at he
    rw [← hsg] at he
    unfold factor4
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨124, true, (709011/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,1) true hs (by decide) (by decide +kernel)
    change (((709011/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,1)) at he
    rw [← hsg] at he
    unfold factor5
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨129, true, (153987/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,1,9) false hs (by decide) (by decide +kernel)
    change (((153987/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,1,9)) at he
    rw [← hsg] at he
    unfold factor6
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨358, true, (153987/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,5,8) false hs (by decide) (by decide +kernel)
    change (((153987/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,5,8)) at he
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
  · have he := hb (⟨68, true, (13517/100000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,6,8) false hs (by decide) (by decide +kernel)
    change (((13517/100000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,6,8)) at he
    rw [← hsg] at he
    unfold factor11
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨147, true, (8909/62500)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,7) true hs (by decide) (by decide +kernel)
    change (((8909/62500):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,7)) at he
    rw [← hsg] at he
    unfold factor12
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨78, true, (983/8000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,7,8) false hs (by decide) (by decide +kernel)
    change (((983/8000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,7,8)) at he
    rw [← hsg] at he
    unfold factor13
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨269, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,6,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,6,9)) at he
    rw [← hsg] at he
    unfold factor14
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨357, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,5,7) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,5,7)) at he
    rw [← hsg] at he
    unfold factor15
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.1
    unfold factor16
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.projected_budgets.2.t4
    unfold factor17
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t5
    unfold factor18
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t6
    unfold factor19
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t7
    unfold factor20
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t1
    unfold factor21
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.contact_order
    unfold factor22
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.simple_cap_costs.1
    unfold factor23
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    nlinarith only [he]
  · have hr := quad_cost_clause p.domain hs (0,2,3,1) [6] false (by decide +kernel)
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

def terminalBox : Box := [((15463/125000),(260993/500000)), ((993/8000),(502857/1000000)), ((265979/500000),(7007/8000)), ((212359/500000),(174583/200000)), ((212359/500000),(7007/8000)), ((67899/125000),(174583/200000)), ((993/8000),(228311/500000)), ((129437/500000),(64303/100000)), ((546617/1000000),(220/251)), ((46439/200000),(365199/500000)), ((390311/500000),1), ((15463/125000),(552931/1000000)), ((144083/1000000),(31657/55000)), ((724517/1000000),1)]

def box0 : Box := [((61841/500000),(65311/125000)), ((124037/1000000),(503159/1000000)), ((531617/1000000),(875963/1000000)), ((16987/40000),(873447/1000000)), ((424659/1000000),(875963/1000000)), ((542483/1000000),(873447/1000000)), ((124037/1000000),(457279/1000000)), ((258837/1000000),(128721/200000)), ((68293/125000),(220/251)), ((3624/15625),(731211/1000000)), ((390221/500000),1), ((61841/500000),(553011/1000000)), ((143359/1000000),(31657/55000)), ((45067/62500),1)]
def cutGroup0 : List Cut := [⟨0,0,true,(61841/500000)⟩, ⟨1,11,false,(553011/1000000)⟩, ⟨2,0,false,(65311/125000)⟩, ⟨3,11,true,(61841/500000)⟩, ⟨4,1,false,(503159/1000000)⟩, ⟨5,5,true,(542483/1000000)⟩, ⟨6,12,true,(143359/1000000)⟩, ⟨7,10,true,(390221/500000)⟩]
theorem cutCheck0 : refineBox coordinateFactors Stage0.terminalBox cutGroup0 = some box0 := by
  decide +kernel

def box1 : Box := [((61841/500000),(65311/125000)), ((124037/1000000),(503159/1000000)), ((531617/1000000),(875963/1000000)), ((16987/40000),(873447/1000000)), ((424659/1000000),(875963/1000000)), ((542483/1000000),(27283/31250)), ((124103/1000000),(228371/500000)), ((64713/250000),(160799/250000)), ((68293/125000),(220/251)), ((116021/500000),(146171/200000)), ((390221/500000),1), ((61841/500000),(553011/1000000)), ((143359/1000000),(31657/55000)), ((90441/125000),1)]
def cutGroup1 : List Cut := [⟨8,5,false,(27283/31250)⟩, ⟨8,13,true,(90441/125000)⟩, ⟨9,6,true,(124103/1000000)⟩, ⟨10,7,false,(160799/250000)⟩, ⟨11,7,true,(64713/250000)⟩, ⟨12,9,false,(146171/200000)⟩, ⟨13,9,true,(116021/500000)⟩, ⟨14,6,false,(228371/500000)⟩]
theorem cutCheck1 : refineBox coordinateFactors box0 cutGroup1 = some box1 := by
  decide +kernel

def box2 : Box := [((61841/500000),(65311/125000)), ((24821/200000),(503159/1000000)), ((531617/1000000),(875897/1000000)), ((16987/40000),(174609/200000)), ((16987/40000),(875897/1000000)), ((542483/1000000),(174609/200000)), ((124103/1000000),(228371/500000)), ((64713/250000),(160799/250000)), ((273223/500000),(220/251)), ((116021/500000),(146171/200000)), ((390221/500000),1), ((61841/500000),(553011/1000000)), ((143359/1000000),(31657/55000)), ((90441/125000),1)]
def cutGroup2 : List Cut := [⟨15,8,true,(273223/500000)⟩, ⟨16,3,false,(27283/31250)⟩, ⟨17,2,false,(875897/1000000)⟩, ⟨18,4,false,(875897/1000000)⟩, ⟨19,3,false,(174609/200000)⟩, ⟨20,5,false,(174609/200000)⟩, ⟨21,1,true,(24821/200000)⟩, ⟨22,4,true,(16987/40000)⟩]
theorem cutCheck2 : refineBox coordinateFactors box1 cutGroup2 = some box2 := by
  decide +kernel

def box3 : Box := [((15463/125000),(261043/500000)), ((24821/200000),(502921/1000000)), ((531873/1000000),(875897/1000000)), ((106177/250000),(174609/200000)), ((16987/40000),(875897/1000000)), ((543049/1000000),(174609/200000)), ((124103/1000000),(228371/500000)), ((64713/250000),(160799/250000)), ((273223/500000),(220/251)), ((116021/500000),(146171/200000)), ((390221/500000),1), ((15463/125000),(110593/200000)), ((143359/1000000),(31657/55000)), ((90441/125000),1)]
def cutGroup3 : List Cut := [⟨23,3,true,(106177/250000)⟩, ⟨24,2,true,(531873/1000000)⟩, ⟨0,0,true,(15463/125000)⟩, ⟨1,11,false,(110593/200000)⟩, ⟨2,0,false,(261043/500000)⟩, ⟨3,11,true,(15463/125000)⟩, ⟨4,1,false,(502921/1000000)⟩, ⟨5,5,true,(543049/1000000)⟩]
theorem cutCheck3 : refineBox coordinateFactors box2 cutGroup3 = some box3 := by
  decide +kernel

def box4 : Box := [((15463/125000),(261043/500000)), ((24821/200000),(502921/1000000)), ((531873/1000000),(875897/1000000)), ((106177/250000),(174609/200000)), ((16987/40000),(875897/1000000)), ((543049/1000000),(174589/200000)), ((993/8000),(228371/500000)), ((129437/500000),(321531/500000)), ((273223/500000),(220/251)), ((116021/500000),(730489/1000000)), ((78057/100000),1), ((15463/125000),(110593/200000)), ((71967/500000),(31657/55000)), ((144863/200000),1)]
def cutGroup4 : List Cut := [⟨6,12,true,(71967/500000)⟩, ⟨7,10,true,(78057/100000)⟩, ⟨8,5,false,(174589/200000)⟩, ⟨8,13,true,(144863/200000)⟩, ⟨9,6,true,(993/8000)⟩, ⟨10,7,false,(321531/500000)⟩, ⟨11,7,true,(129437/500000)⟩, ⟨12,9,false,(730489/1000000)⟩]
theorem cutCheck4 : refineBox coordinateFactors box3 cutGroup4 = some box4 := by
  decide +kernel

def box5 : Box := [((15463/125000),(261043/500000)), ((993/8000),(502921/1000000)), ((531873/1000000),(7007/8000)), ((106177/250000),(174589/200000)), ((106177/250000),(7007/8000)), ((543049/1000000),(174589/200000)), ((993/8000),(456647/1000000)), ((129437/500000),(321531/500000)), ((273283/500000),(220/251)), ((232163/1000000),(730489/1000000)), ((78057/100000),1), ((15463/125000),(110593/200000)), ((71967/500000),(31657/55000)), ((144863/200000),1)]
def cutGroup5 : List Cut := [⟨13,9,true,(232163/1000000)⟩, ⟨14,6,false,(456647/1000000)⟩, ⟨15,8,true,(273283/500000)⟩, ⟨16,3,false,(174589/200000)⟩, ⟨17,2,false,(7007/8000)⟩, ⟨18,4,false,(7007/8000)⟩, ⟨21,1,true,(993/8000)⟩, ⟨22,4,true,(106177/250000)⟩]
theorem cutCheck5 : refineBox coordinateFactors box4 cutGroup5 = some box5 := by
  decide +kernel

def box6 : Box := [((15463/125000),(260993/500000)), ((993/8000),(502857/1000000)), ((26597/50000),(7007/8000)), ((212359/500000),(174589/200000)), ((106177/250000),(7007/8000)), ((67899/125000),(174589/200000)), ((993/8000),(456647/1000000)), ((129437/500000),(321531/500000)), ((273283/500000),(220/251)), ((232163/1000000),(730489/1000000)), ((390311/500000),1), ((15463/125000),(552931/1000000)), ((144083/1000000),(31657/55000)), ((144863/200000),1)]
def cutGroup6 : List Cut := [⟨23,3,true,(212359/500000)⟩, ⟨24,2,true,(26597/50000)⟩, ⟨1,11,false,(552931/1000000)⟩, ⟨2,0,false,(260993/500000)⟩, ⟨4,1,false,(502857/1000000)⟩, ⟨5,5,true,(67899/125000)⟩, ⟨6,12,true,(144083/1000000)⟩, ⟨7,10,true,(390311/500000)⟩]
theorem cutCheck6 : refineBox coordinateFactors box5 cutGroup6 = some box6 := by
  decide +kernel

def box7 : Box := [((15463/125000),(260993/500000)), ((993/8000),(502857/1000000)), ((26597/50000),(7007/8000)), ((212359/500000),(174583/200000)), ((106177/250000),(7007/8000)), ((67899/125000),(174583/200000)), ((993/8000),(228311/500000)), ((129437/500000),(64303/100000)), ((546617/1000000),(220/251)), ((46439/200000),(365199/500000)), ((390311/500000),1), ((15463/125000),(552931/1000000)), ((144083/1000000),(31657/55000)), ((724517/1000000),1)]
def cutGroup7 : List Cut := [⟨8,5,false,(174583/200000)⟩, ⟨8,13,true,(724517/1000000)⟩, ⟨10,7,false,(64303/100000)⟩, ⟨12,9,false,(365199/500000)⟩, ⟨13,9,true,(46439/200000)⟩, ⟨14,6,false,(228311/500000)⟩, ⟨15,8,true,(546617/1000000)⟩, ⟨16,3,false,(174583/200000)⟩]
theorem cutCheck7 : refineBox coordinateFactors box6 cutGroup7 = some box7 := by
  decide +kernel

def cutGroup8 : List Cut := [⟨22,4,true,(212359/500000)⟩, ⟨24,2,true,(265979/500000)⟩]
theorem cutCheck8 : refineBox coordinateFactors box7 cutGroup8 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : MixedPlacement a h b c e f X) (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state36, e.Holds (areaVars W)) :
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
    (hc : Crossings V (X 0) (X 1) 7 3)
    (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAEP : OrientHolds true (Bracket.eval W (0,4,6)))
    (hBEQ : OrientHolds true (Bracket.eval W (2,4,7)))
    (hBFP : OrientHolds true (Bracket.eval W (2,5,6)))
    (hBHP : OrientHolds false (Bracket.eval W (2,1,6)))
    (hBPS : OrientHolds false (Bracket.eval W (2,6,9)))
    (hCFQ : OrientHolds false (Bracket.eval W (3,5,7)))
    (hFQR : OrientHolds true (Bracket.eval W (5,7,8))) : terminalBox.Holds (coords a h b c e f X) := by
  have hs := signs_hold p hc hbox hAFP hAEP hBEQ hBFP hBHP hBPS hCFQ hFQR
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
  have hkept24 := retain_endpoints hstate23 retainChecked24
  have hstate24 := replayWithCorners_sound hs hx hr hkept24 checked24
  have hstate25 := replayWithCorners_sound hs hx hr hstate24 checked25
  have hstate26 := replayWithCorners_sound hs hx hr hstate25 checked26
  have hstate27 := replayWithCorners_sound hs hx hr hstate26 checked27
  have hkept28 := retain_endpoints hstate27 retainChecked28
  have hstate28 := replayWithCorners_sound hs hx hr hkept28 checked28
  have hstate29 := replayWithCorners_sound hs hx hr hstate28 checked29
  have hstate30 := replayWithCorners_sound hs hx hr hstate29 checked30
  have hkept31 := retain_endpoints hstate30 retainChecked31
  have hstate31 := replayWithCorners_sound hs hx hr hkept31 checked31
  have hstate32 := replayWithCorners_sound hs hx hr hstate31 checked32
  have hstate33 := replayWithCorners_sound hs hx hr hstate32 checked33
  have hkept34 := retain_endpoints hstate33 retainChecked34
  have hstate34 := replayWithCorners_sound hs hx hr hkept34 checked34
  have hstate35 := replayWithCorners_sound hs hx hr hstate34 checked35
  have hstate36 := replayWithCorners_sound hs hx hr hstate35 checked36
  exact coordinate_bounds p hbox hs hstate36


end Stage1

theorem bounds_hold (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 7 3)
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAEP : OrientHolds true (Bracket.eval W (0,4,6)))
    (hBEQ : OrientHolds true (Bracket.eval W (2,4,7)))
    (hBFP : OrientHolds true (Bracket.eval W (2,5,6)))
    (hBHP : OrientHolds false (Bracket.eval W (2,1,6)))
    (hBPS : OrientHolds false (Bracket.eval W (2,6,9)))
    (hCFQ : OrientHolds false (Bracket.eval W (3,5,7)))
    (hFQR : OrientHolds true (Bracket.eval W (5,7,8))) : Stage1.terminalBox.Holds (coords a h b c e f X) := by
  have hbox := BoundsRmpppm.bounds_hold p hc  hAFP hAEP hBEQ hBFP hBHP
  have hbox := Stage0.phaseOne_box p hc hbox hAFP hAEP hBEQ hBFP hBHP hBPS hCFQ hFQR
  exact Stage1.phaseOne_box p hc hbox hAFP hAEP hBEQ hBFP hBHP hBPS hCFQ hFQR

end Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.RE_HA.BoundsRmpppmmmp
