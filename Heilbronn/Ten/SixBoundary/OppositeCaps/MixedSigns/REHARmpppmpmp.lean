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

/-! The scalar contradiction of the HA/RE route Rmpppmpmp. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.RE_HA.Rmpppmpmp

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

def facts : List SFact := [Bracket.fact (0,7,9) true, Bracket.fact (0,4,7) false, Bracket.fact (5,0,7) true, Bracket.fact (7,9,4) false, Bracket.fact (6,9,8) false, Bracket.fact (6,9,3) false, Bracket.fact (7,9,3) true, Bracket.fact (7,9,2) true, Bracket.fact (6,8,1) true, Bracket.fact (7,2,5) false, Bracket.fact (7,0,3) true, Bracket.fact (2,7,8) false, Bracket.fact (6,0,9) false, Bracket.fact (2,6,4) false, Bracket.fact (5,6,8) true, Bracket.fact (4,6,9) false, Bracket.fact (3,5,6) true, Bracket.fact (2,6,8) false, Bracket.fact (2,1,7) false, Bracket.fact (0,5,6) false, Bracket.fact (0,4,6) true, Bracket.fact (2,4,7) true, Bracket.fact (2,5,6) true, Bracket.fact (2,1,6) false, Bracket.fact (2,6,9) true, Bracket.fact (3,5,7) false, Bracket.fact (5,7,8) true] ++ base

theorem signs_hold (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 7 3)
    (hbox : BoundsRmpppm.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAEP : OrientHolds true (Bracket.eval W (0,4,6)))
    (hBEQ : OrientHolds true (Bracket.eval W (2,4,7)))
    (hBFP : OrientHolds true (Bracket.eval W (2,5,6)))
    (hBHP : OrientHolds false (Bracket.eval W (2,1,6)))
    (hBPS : OrientHolds true (Bracket.eval W (2,6,9)))
    (hCFQ : OrientHolds false (Bracket.eval W (3,5,7)))
    (hFQR : OrientHolds true (Bracket.eval W (5,7,8))) : AllHold (SFact.Holds W) facts := by
  have hP := p.lower_in_radial_octagon
  have hQ := p.upper_in_radial_octagon
  let tb0 := Bracket.fact (0,5,6) false :: Bracket.fact (0,4,6) true :: Bracket.fact (2,4,7) true :: Bracket.fact (2,5,6) true :: Bracket.fact (2,1,6) false :: Bracket.fact (2,6,9) true :: Bracket.fact (3,5,7) false :: Bracket.fact (5,7,8) true :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) false hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,6) true hAEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,4,7) true hBEQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,5,6) true hBFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,1,6) false hBHP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,6,9) true hBPS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,5,7) false hCFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (5,7,8) true hFQR, base_holds p hc⟩⟩⟩⟩⟩⟩⟩⟩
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
  let tb13 := (Bracket.fact (7,9,3) true) :: (Bracket.fact (7,9,2) true) :: (Bracket.fact (6,8,1) true) :: (Bracket.fact (7,2,5) false) :: (Bracket.fact (7,0,3) true) :: (Bracket.fact (2,7,8) false) :: (Bracket.fact (6,0,9) false) :: (Bracket.fact (2,6,4) false) :: tb5
  have ht13 : AllHold (SFact.Holds W) tb13 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨4, .hull 5, .central false, .hull 4, false, false⟩, ⟨6, .central false, .hull 2, .hull 3, false, false⟩, ⟨3, .hull 6, .central true, .hull 5, false, false⟩, ⟨2, .hull 6, .central true, .hull 5, false, true⟩, ⟨5, .central true, .hull 4, .hull 5, false, false⟩, ⟨7, .hull 4, .central false, .hull 3, false, true⟩, ⟨1, .hull 5, .central true, .hull 4, false, true⟩, ⟨2, .hull 4, .central true, .hull 3, false, true⟩]) ht5 (by rfl)
  let tb16 := (Bracket.fact (7,9,4) false) :: (Bracket.fact (6,9,8) false) :: (Bracket.fact (6,9,3) false) :: tb13
  have ht16 : AllHold (SFact.Holds W) tb16 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨2, .central false, .hull 4, .hull 5, false, false⟩, ⟨3, .central false, .hull 3, .hull 4, false, false⟩, ⟨4, .central true, .hull 2, .hull 3, false, false⟩]) ht13 (by rfl)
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

def seeds : List Endpoint := [⟨138, false, (69/100)⟩, ⟨358, false, (5819870356361/11000000000000)⟩, ⟨349, false, (52059629949/63001000000)⟩, ⟨345, false, (141208199/251000000)⟩, ⟨289, false, (220/251)⟩, ⟨128, false, (52743206361/63001000000)⟩, ⟨259, false, (189/251)⟩, ⟨258, false, (2908323117/3465055000)⟩, ⟨125, false, (52426270669/63001000000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (2908323117/3465055000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (26266112273/31500500000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨678, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (3062019155167/13805000000000)⟩, ⟨478, true, (93/1000)⟩, ⟨468, true, (279/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (279/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (109791801/251000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨346, true, (279/1000)⟩, ⟨134, true, (109791801/251000000)⟩, ⟨345, true, (279/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨259, true, (279/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨125, true, (3905302593403/13805000000000)⟩, ⟨249, true, (347/500)⟩, ⟨248, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨246, true, (279/1000)⟩, ⟨124, true, (347/500)⟩, ⟨245, true, (279/1000)⟩, ⟨239, true, (279/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (279/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨49, true, (279/1000)⟩, ⟨48, true, (279/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨45, true, (279/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨35, true, (2605761437727/5500000000000)⟩, ⟨34, true, (3905302593403/13805000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (279/1000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : MixedPlacement a h b c e f X) (hbox : BoundsRmpppm.Stage1.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (3,1,8) false (69/100) (by decide) (by decide +kernel) (by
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
    cap_seed hs (3,4,9) true (52059629949/63001000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpppm.Stage1.terminalBox 3 4 9 true
              [(1,[13]), (-1,[2, 13]), (-1,[3, 12]), (1,[2, 3])] ((52059629949/63001000000))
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
    cap_seed hs (2,8,9) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpppm.Stage1.terminalBox 2 8 9 true
              [(1,[10, 13]), (-1,[1, 13]), (-1,[11, 12]), (1,[1, 11])] ((220/251))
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
    cap_seed hs (2,5,9) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpppm.Stage1.terminalBox 2 5 9 true
              [(1,[4, 13]), (-1,[1, 13]), (-1,[12]), (1,[1])] ((189/251))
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
    cap_seed hs (2,3,9) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpppm.Stage1.terminalBox 2 3 9 true
              [(1,[2, 13]), (-1,[1, 13])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,1) true (41580/63001) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpppm.Stage1.terminalBox 2 3 1 true
              [(1,[2, 5]), (-1,[1, 5])] ((41580/63001))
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
    cap_seed hs (0,5,1) true (41580/63001) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpppm.Stage1.terminalBox 0 5 1 true
              [(1,[4, 5]), (-1,[0, 4])] ((41580/63001))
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
    cap_seed hs (0,2,5) true (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.2.2.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cap_seed hs (0,2,4) true (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.2.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cost_seed p.domain hs (6,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    cost_seed p.domain hs (4,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    cost_seed p.domain hs (3,4,6) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,4,1) true (109791801/251000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpppm.Stage1.terminalBox 3 4 1 false
              [(-1,[5]), (1,[2, 5]), (-1,[2, 3])] ((-109791801/251000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,5,1) true (3905302593403/13805000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpppm.Stage1.terminalBox 2 5 1 false
              [(-1,[4, 5]), (1,[1, 5]), (-1,[1])] ((-3905302593403/13805000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,4,9) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,6) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,1) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,1) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,8) false [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,7) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,5) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,1) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
def rel : Relation := Relation.fan (2,4,1) 6
def clause : Clause := [[(1,[124]), (-1,[246]), (-1,[146]), (-1,[126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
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
def rel : Relation := Relation.plucker ⟨2,4,1,6,9⟩
def clause : Clause := [[(-1,[124, 269]), (-1,[246, 129]), (1,[249, 126])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨3,2,5,1,8⟩
def clause : Clause := [[(1,[235, 138]), (-1,[123, 358]), (-1,[238, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨4,0,2,7,9⟩
def clause : Clause := [[(1,[24, 479]), (-1,[47, 249]), (-1,[49, 247])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨5,3,1,7,8⟩
def clause : Clause := [[(-1,[135, 578]), (-1,[357, 158]), (1,[358, 157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨1,0,2,4,9⟩
def clause : Clause := [[(-1,[12, 149]), (1,[14, 129]), (-1,[19, 124])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.plucker ⟨1,0,3,5,9⟩
def clause : Clause := [[(-1,[13, 159]), (1,[15, 139]), (-1,[19, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.plucker ⟨1,2,3,5,6⟩
def clause : Clause := [[(1,[123, 156]), (-1,[125, 136]), (-1,[126, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.plucker ⟨6,2,3,4,1⟩
def clause : Clause := [[(1,[236, 146]), (-1,[246, 136]), (-1,[126, 346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.plucker ⟨8,0,2,3,5⟩
def clause : Clause := [[(-1,[28, 358]), (1,[38, 258]), (-1,[58, 238])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.plucker ⟨8,0,5,6,7⟩
def clause : Clause := [[(-1,[58, 678]), (-1,[68, 578]), (1,[78, 568])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.plucker ⟨9,2,4,5,1⟩
def clause : Clause := [[(-1,[249, 159]), (1,[259, 149]), (-1,[129, 459])]]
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
def rel : Relation := Relation.six 2 4 3 1 6 9
def clause : Clause := [[(-1,[136, 249]), (-1,[169, 234]), (1,[369, 124]), (-1,[139, 246])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.six 2 9 3 4 1 6
def clause : Clause := [[(-1,[134, 269]), (1,[146, 239]), (-1,[136, 249]), (-1,[346, 129])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.six 2 9 3 5 1 6
def clause : Clause := [[(-1,[135, 269]), (1,[156, 239]), (-1,[136, 259]), (-1,[356, 129])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.six 3 5 0 2 4 7
def clause : Clause := [[(-1,[24, 357]), (-1,[247, 35]), (-1,[47, 235]), (1,[27, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.six 3 5 2 4 6 7
def clause : Clause := [[(-1,[246, 357]), (-1,[467, 235]), (1,[267, 345]), (-1,[247, 356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.six 3 1 0 4 5 6
def clause : Clause := [[(-1,[45, 136]), (1,[456, 13]), (-1,[56, 134]), (-1,[46, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.six 3 1 0 5 6 7
def clause : Clause := [[(-1,[56, 137]), (1,[567, 13]), (-1,[67, 135]), (-1,[57, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.six 3 1 2 4 6 9
def clause : Clause := [[(-1,[246, 139]), (1,[469, 123]), (-1,[269, 134]), (-1,[249, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.six 3 1 2 5 6 9
def clause : Clause := [[(-1,[256, 139]), (1,[569, 123]), (-1,[269, 135]), (-1,[259, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.six 3 7 2 4 5 9
def clause : Clause := [[(1,[245, 379]), (-1,[459, 237]), (-1,[259, 347]), (-1,[249, 357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.six 5 7 2 3 4 9
def clause : Clause := [[(-1,[234, 579]), (1,[349, 257]), (-1,[249, 357]), (-1,[239, 457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.six 1 6 0 3 5 8
def clause : Clause := [[(1,[35, 168]), (-1,[358, 16]), (-1,[58, 136]), (-1,[38, 156])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.affine (0,2,4,7)
def clause : Clause := [[(1,[24]), (-1,[47]), (-1,[27]), (-1,[247])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.affine (0,3,4,7)
def clause : Clause := [[(1,[34]), (-1,[47]), (-1,[37]), (-1,[347])]]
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
def rel : Relation := Relation.affine (0,4,7,8)
def clause : Clause := [[(-1,[47]), (-1,[78]), (1,[48]), (-1,[478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.affine (0,5,6,7)
def clause : Clause := [[(-1,[56]), (-1,[67]), (1,[57]), (-1,[567])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C37

namespace C38
def rel : Relation := Relation.affine (2,3,1,6)
def clause : Clause := [[(1,[123]), (-1,[126]), (-1,[236]), (-1,[136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C38

namespace C39
def rel : Relation := Relation.affine (2,3,6,9)
def clause : Clause := [[(-1,[236]), (-1,[269]), (1,[239]), (-1,[369])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C39

namespace C40
def rel : Relation := Relation.affine (2,4,5,7)
def clause : Clause := [[(1,[245]), (-1,[257]), (-1,[247]), (-1,[457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C40

namespace C41
def rel : Relation := Relation.affine (2,4,6,7)
def clause : Clause := [[(1,[246]), (-1,[267]), (-1,[247]), (-1,[467])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C41

namespace C42
def rel : Relation := Relation.affine (2,4,6,9)
def clause : Clause := [[(-1,[246]), (-1,[269]), (1,[249]), (-1,[469])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C42

namespace C43
def rel : Relation := Relation.affine (2,5,6,9)
def clause : Clause := [[(-1,[256]), (-1,[269]), (1,[259]), (-1,[569])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C43

namespace C44
def rel : Relation := Relation.affine (3,4,7,9)
def clause : Clause := [[(-1,[347]), (-1,[379]), (1,[349]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C44

namespace C45
def rel : Relation := Relation.supportPent (0,1,9,5,4) false
def clause : Clause := [(rel.index facts true).getD []]
end C45

namespace C46
def rel : Relation := Relation.supportPent (4,8,3,2,6) false
def clause : Clause := [(rel.index facts true).getD []]
end C46

namespace C47
def terms : SignedPoly := [((-10137/20000),[]), (1,[(2,4,1)]), (-1,[(4,6,7)]), (-1,[(1,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C47

namespace C48
def terms : SignedPoly := [((-10137/20000),[]), (1,[(2,4,9)]), (-1,[(4,6,7)]), (-1,[(9,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C48

namespace C49
def rel : Relation := Relation.fan (0,2,4) 7
def clause : Clause := [[(1,[24]), (-1,[27]), (-1,[247]), (-1,[47])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C49

namespace C50
def rel : Relation := Relation.fan (0,3,4) 7
def clause : Clause := [[(1,[34]), (-1,[37]), (-1,[347]), (-1,[47])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C50

namespace C51
def rel : Relation := Relation.fan (0,4,5) 6
def clause : Clause := [[(1,[45]), (-1,[46]), (-1,[456]), (-1,[56])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C51

namespace C52
def rel : Relation := Relation.fan (0,4,1) 6
def clause : Clause := [[(1,[14]), (-1,[46]), (-1,[146]), (-1,[16])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C52

namespace C53
def rel : Relation := Relation.fan (0,4,8) 7
def clause : Clause := [[(1,[48]), (-1,[47]), (-1,[478]), (-1,[78])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C53

namespace C54
def rel : Relation := Relation.fan (0,5,7) 6
def clause : Clause := [[(1,[57]), (-1,[56]), (-1,[567]), (-1,[67])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C54

namespace C55
def rel : Relation := Relation.fan (0,1,7) 6
def clause : Clause := [[(1,[17]), (-1,[16]), (-1,[167]), (-1,[67])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C55

namespace C56
def rel : Relation := Relation.fan (2,3,1) 6
def clause : Clause := [[(1,[123]), (-1,[236]), (-1,[136]), (-1,[126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C56

namespace C57
def rel : Relation := Relation.fan (2,3,9) 6
def clause : Clause := [[(1,[239]), (-1,[236]), (-1,[369]), (-1,[269])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C57

namespace C58
def rel : Relation := Relation.fan (2,4,6) 7
def clause : Clause := [[(1,[246]), (-1,[247]), (-1,[467]), (-1,[267])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C58

namespace C59
def rel : Relation := Relation.fan (2,4,9) 6
def clause : Clause := [[(1,[249]), (-1,[246]), (-1,[469]), (-1,[269])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C59

namespace C60
def rel : Relation := Relation.fan (2,5,1) 6
def clause : Clause := [[(1,[125]), (-1,[256]), (-1,[156]), (-1,[126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C60

namespace C61
def rel : Relation := Relation.fan (2,5,9) 6
def clause : Clause := [[(1,[259]), (-1,[256]), (-1,[569]), (-1,[269])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C61

namespace C62
def rel : Relation := Relation.fan (3,4,6) 7
def clause : Clause := [[(1,[346]), (-1,[347]), (-1,[467]), (-1,[367])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C62

namespace C63
def rel : Relation := Relation.fan (3,5,8) 7
def clause : Clause := [[(1,[358]), (-1,[357]), (-1,[578]), (-1,[378])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C63

namespace C64
def rel : Relation := Relation.plucker ⟨2,0,4,1,9⟩
def clause : Clause := [[(-1,[24, 129]), (-1,[12, 249]), (1,[29, 124])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C64

namespace C65
def rel : Relation := Relation.plucker ⟨4,2,6,7,9⟩
def clause : Clause := [[(1,[246, 479]), (-1,[247, 469]), (-1,[249, 467])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C65

namespace C66
def rel : Relation := Relation.plucker ⟨1,3,4,6,9⟩
def clause : Clause := [[(-1,[134, 169]), (-1,[136, 149]), (1,[139, 146])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C66

namespace C67
def rel : Relation := Relation.plucker ⟨6,2,3,4,9⟩
def clause : Clause := [[(1,[236, 469]), (-1,[246, 369]), (-1,[269, 346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C67

namespace C68
def rel : Relation := Relation.six 2 9 0 3 4 6
def clause : Clause := [[(-1,[34, 269]), (-1,[346, 29]), (-1,[46, 239]), (1,[36, 249])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C68

namespace C69
def rel : Relation := Relation.six 6 9 0 2 4 1
def clause : Clause := [[(-1,[24, 169]), (1,[124, 69]), (-1,[14, 269]), (-1,[12, 469])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C69

namespace C70
def rel : Relation := Relation.supportPent (0,1,9,5,7) false
def clause : Clause := [(rel.index facts true).getD []]
end C70

namespace C71
def rel : Relation := Relation.fan (0,7,9) 6
def clause : Clause := [[(1,[79]), (-1,[67]), (-1,[679]), (-1,[69])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C71

namespace C72
def rel : Relation := Relation.fan (2,4,5) 7
def clause : Clause := [[(1,[245]), (-1,[247]), (-1,[457]), (-1,[257])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C72

namespace C73
def rel : Relation := Relation.fan (2,4,9) 7
def clause : Clause := [[(1,[249]), (-1,[247]), (-1,[479]), (-1,[279])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C73

namespace C74
def rel : Relation := Relation.fan (3,4,9) 7
def clause : Clause := [[(1,[349]), (-1,[347]), (-1,[479]), (-1,[379])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C74

namespace C75
def rel : Relation := Relation.plucker ⟨2,3,4,8,9⟩
def clause : Clause := [[(1,[234, 289]), (-1,[238, 249]), (-1,[239, 248])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C75

namespace C76
def rel : Relation := Relation.plucker ⟨4,0,2,5,7⟩
def clause : Clause := [[(1,[24, 457]), (-1,[45, 247]), (-1,[47, 245])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C76

namespace C77
def rel : Relation := Relation.plucker ⟨7,0,2,4,9⟩
def clause : Clause := [[(1,[27, 479]), (-1,[47, 279]), (-1,[79, 247])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C77

namespace C78
def rel : Relation := Relation.plucker ⟨9,2,3,4,5⟩
def clause : Clause := [[(-1,[239, 459]), (1,[249, 359]), (-1,[259, 349])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C78

namespace C79
def rel : Relation := Relation.affine (3,4,5,7)
def clause : Clause := [[(1,[345]), (-1,[357]), (-1,[347]), (-1,[457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C79

namespace C80
def rel : Relation := Relation.plucker ⟨2,3,4,6,9⟩
def clause : Clause := [[(-1,[234, 269]), (1,[236, 249]), (-1,[239, 246])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C80

namespace C81
def rel : Relation := Relation.fan (3,4,1) 7
def clause : Clause := [[(1,[134]), (-1,[347]), (-1,[147]), (-1,[137])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C81

namespace C82
def rel : Relation := Relation.plucker ⟨7,2,4,6,9⟩
def clause : Clause := [[(-1,[247, 679]), (1,[267, 479]), (-1,[279, 467])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C82

namespace C83
def rel : Relation := Relation.affine (0,3,1,6)
def clause : Clause := [[(1,[13]), (-1,[16]), (-1,[36]), (-1,[136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C83

namespace C84
def rel : Relation := Relation.affine (0,1,6,8)
def clause : Clause := [[(-1,[16]), (-1,[68]), (1,[18]), (-1,[168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C84

namespace C85
def terms : SignedPoly := [(1,[]),(-1,[(1,3,5)]),(-1,[(3,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C85

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause, C63.clause, C64.clause, C65.clause, C66.clause, C67.clause, C68.clause, C69.clause, C70.clause, C71.clause, C72.clause, C73.clause, C74.clause, C75.clause, C76.clause, C77.clause, C78.clause, C79.clause, C80.clause, C81.clause, C82.clause, C83.clause, C84.clause, C85.clause]
theorem clauses_hold (p : MixedPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel false (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel true (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel true (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel true (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel false (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel false (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel false (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel true (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel false (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel true (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel false (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel false (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel false (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel true (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel true (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel false (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel true (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel false (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel false (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel false (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel false (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel true (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel true (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel true (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel true (by decide) (by decide +kernel)),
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
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel true (by decide) (by decide +kernel)),
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel true (by decide) (by decide +kernel)),
    (by rw [← C37.index_eq]; exact equation_clause hs C37.rel true (by decide) (by decide +kernel)),
    (by rw [← C38.index_eq]; exact equation_clause hs C38.rel true (by decide) (by decide +kernel)),
    (by rw [← C39.index_eq]; exact equation_clause hs C39.rel false (by decide) (by decide +kernel)),
    (by rw [← C40.index_eq]; exact equation_clause hs C40.rel true (by decide) (by decide +kernel)),
    (by rw [← C41.index_eq]; exact equation_clause hs C41.rel true (by decide) (by decide +kernel)),
    (by rw [← C42.index_eq]; exact equation_clause hs C42.rel false (by decide) (by decide +kernel)),
    (by rw [← C43.index_eq]; exact equation_clause hs C43.rel false (by decide) (by decide +kernel)),
    (by rw [← C44.index_eq]; exact equation_clause hs C44.rel false (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (0,1,9,5,4) false (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (4,8,3,2,6) false (by decide +kernel) (by decide +kernel),
    signed_clause hs C47.terms (by
      have hS := p.triangle_spread (i := 1) (j := 4) (k := 7) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 2) (b := 4) (c := 1) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 2) (b := 4) (c := 1) (x := 7) hs (by decide +kernel)) (Or.inr ⟨Bracket.read_sound (b := (6,7,2)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,4)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,1)) (sg := true) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 4)|+|sarea (W 6) (W 7) (W 1)| ≤ sarea (W 2) (W 4) (W 1) at hS
      have hb : 0 < sarea (W 6) (W 7) (W 4) := Bracket.read_sound (b := (6,7,4)) (sg := true) hs (by decide +kernel)
      have hc : 0 < sarea (W 6) (W 7) (W 1) := Bracket.read_sound (b := (6,7,1)) (sg := true) hs (by decide +kernel)
      rw [abs_of_pos hb,abs_of_pos hc] at hS
      norm_num [C47.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 4) (W 6) (W 7),sarea_cycle (W 1) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    signed_clause hs C48.terms (by
      have hS := p.triangle_spread (i := 1) (j := 4) (k := 6) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 2) (b := 4) (c := 9) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 2) (b := 4) (c := 9) (x := 7) hs (by decide +kernel)) (Or.inr ⟨Bracket.read_sound (b := (6,7,2)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,4)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,9)) (sg := true) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 4)|+|sarea (W 6) (W 7) (W 9)| ≤ sarea (W 2) (W 4) (W 9) at hS
      have hb : 0 < sarea (W 6) (W 7) (W 4) := Bracket.read_sound (b := (6,7,4)) (sg := true) hs (by decide +kernel)
      have hc : 0 < sarea (W 6) (W 7) (W 9) := Bracket.read_sound (b := (6,7,9)) (sg := true) hs (by decide +kernel)
      rw [abs_of_pos hb,abs_of_pos hc] at hS
      norm_num [C48.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 4) (W 6) (W 7),sarea_cycle (W 9) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    (by rw [← C49.index_eq]; exact equation_clause hs C49.rel true (by decide) (by decide +kernel)),
    (by rw [← C50.index_eq]; exact equation_clause hs C50.rel true (by decide) (by decide +kernel)),
    (by rw [← C51.index_eq]; exact equation_clause hs C51.rel true (by decide) (by decide +kernel)),
    (by rw [← C52.index_eq]; exact equation_clause hs C52.rel true (by decide) (by decide +kernel)),
    (by rw [← C53.index_eq]; exact equation_clause hs C53.rel false (by decide) (by decide +kernel)),
    (by rw [← C54.index_eq]; exact equation_clause hs C54.rel false (by decide) (by decide +kernel)),
    (by rw [← C55.index_eq]; exact equation_clause hs C55.rel false (by decide) (by decide +kernel)),
    (by rw [← C56.index_eq]; exact equation_clause hs C56.rel true (by decide) (by decide +kernel)),
    (by rw [← C57.index_eq]; exact equation_clause hs C57.rel true (by decide) (by decide +kernel)),
    (by rw [← C58.index_eq]; exact equation_clause hs C58.rel true (by decide) (by decide +kernel)),
    (by rw [← C59.index_eq]; exact equation_clause hs C59.rel true (by decide) (by decide +kernel)),
    (by rw [← C60.index_eq]; exact equation_clause hs C60.rel true (by decide) (by decide +kernel)),
    (by rw [← C61.index_eq]; exact equation_clause hs C61.rel true (by decide) (by decide +kernel)),
    (by rw [← C62.index_eq]; exact equation_clause hs C62.rel true (by decide) (by decide +kernel)),
    (by rw [← C63.index_eq]; exact equation_clause hs C63.rel false (by decide) (by decide +kernel)),
    (by rw [← C64.index_eq]; exact equation_clause hs C64.rel false (by decide) (by decide +kernel)),
    (by rw [← C65.index_eq]; exact equation_clause hs C65.rel true (by decide) (by decide +kernel)),
    (by rw [← C66.index_eq]; exact equation_clause hs C66.rel false (by decide) (by decide +kernel)),
    (by rw [← C67.index_eq]; exact equation_clause hs C67.rel true (by decide) (by decide +kernel)),
    (by rw [← C68.index_eq]; exact equation_clause hs C68.rel true (by decide) (by decide +kernel)),
    (by rw [← C69.index_eq]; exact equation_clause hs C69.rel false (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (0,1,9,5,7) false (by decide +kernel) (by decide +kernel),
    (by rw [← C71.index_eq]; exact equation_clause hs C71.rel true (by decide) (by decide +kernel)),
    (by rw [← C72.index_eq]; exact equation_clause hs C72.rel true (by decide) (by decide +kernel)),
    (by rw [← C73.index_eq]; exact equation_clause hs C73.rel true (by decide) (by decide +kernel)),
    (by rw [← C74.index_eq]; exact equation_clause hs C74.rel true (by decide) (by decide +kernel)),
    (by rw [← C75.index_eq]; exact equation_clause hs C75.rel true (by decide) (by decide +kernel)),
    (by rw [← C76.index_eq]; exact equation_clause hs C76.rel true (by decide) (by decide +kernel)),
    (by rw [← C77.index_eq]; exact equation_clause hs C77.rel true (by decide) (by decide +kernel)),
    (by rw [← C78.index_eq]; exact equation_clause hs C78.rel false (by decide) (by decide +kernel)),
    (by rw [← C79.index_eq]; exact equation_clause hs C79.rel true (by decide) (by decide +kernel)),
    (by rw [← C80.index_eq]; exact equation_clause hs C80.rel false (by decide) (by decide +kernel)),
    (by rw [← C81.index_eq]; exact equation_clause hs C81.rel true (by decide) (by decide +kernel)),
    (by rw [← C82.index_eq]; exact equation_clause hs C82.rel true (by decide) (by decide +kernel)),
    (by rw [← C83.index_eq]; exact equation_clause hs C83.rel true (by decide) (by decide +kernel)),
    (by rw [← C84.index_eq]; exact equation_clause hs C84.rel true (by decide) (by decide +kernel)),
    signed_clause hs C85.terms (by
      have h := p.upper_area.2
      norm_num [C85.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [15, 70, 64], ⟨568, false, (138099/200000)⟩⟩, ⟨.polynomial 1, [11, 58, 51], ⟨146, false, (100899/200000)⟩⟩, ⟨.polynomial 2, [86, 70, 84, 78, 23], ⟨28, true, (103239/1000000)⟩⟩, ⟨.polynomial 3, [82, 73, 81, 77, 21], ⟨36, true, (20397/200000)⟩⟩, ⟨.polynomial 4, [78, 72, 76, 74, 22], ⟨68, true, (131143/1000000)⟩⟩, ⟨.polynomial 5, [68, 60, 66, 63, 10], ⟨234, true, (108087/1000000)⟩⟩, ⟨.polynomial 6, [64, 54, 63, 55, 15], ⟨126, true, (103239/1000000)⟩⟩, ⟨.polynomial 7, [70, 47, 68, 49, 7], ⟨235, true, (171769/1000000)⟩⟩]
def state0 : List Endpoint := [⟨235, true, (171769/1000000)⟩, ⟨126, true, (103239/1000000)⟩, ⟨234, true, (108087/1000000)⟩, ⟨68, true, (131143/1000000)⟩, ⟨36, true, (20397/200000)⟩, ⟨28, true, (103239/1000000)⟩, ⟨146, false, (100899/200000)⟩, ⟨568, false, (138099/200000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [81, 62, 79, 64, 32], ⟨479, true, (131143/1000000)⟩⟩, ⟨.polynomial 9, [51, 37, 50, 39, 10], ⟨157, true, (28969/250000)⟩⟩, ⟨.polynomial 10, [91, 44, 76, 68, 27], ⟨129, true, (243/2500)⟩⟩, ⟨.polynomial 11, [88, 40, 77, 53, 27], ⟨139, true, (100951/1000000)⟩⟩, ⟨.polynomial 12, [65, 51, 5, 54, 25], ⟨156, true, (21657/200000)⟩⟩, ⟨.polynomial 13, [70, 52, 6, 58, 11], ⟨236, true, (4341/40000)⟩⟩, ⟨.polynomial 14, [11, 54, 82, 75, 21], ⟨38, true, (55607/500000)⟩⟩, ⟨.polynomial 15, [83, 40, 10, 43, 14], ⟨78, true, (22227/200000)⟩⟩]
def state1 : List Endpoint := [⟨78, true, (22227/200000)⟩, ⟨38, true, (55607/500000)⟩, ⟨236, true, (4341/40000)⟩, ⟨156, true, (21657/200000)⟩, ⟨139, true, (100951/1000000)⟩, ⟨129, true, (243/2500)⟩, ⟨157, true, (28969/250000)⟩, ⟨479, true, (131143/1000000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 16, [70, 45, 5, 51, 22], ⟨149, true, (97719/1000000)⟩⟩, ⟨.polynomial 17, [95, 73, 58, 100, 86, 11, 28], ⟨37, true, (29033/200000)⟩⟩, ⟨.polynomial 18, [60, 75, 5, 12, 57, 77, 28], ⟨356, true, (11387/62500)⟩⟩, ⟨.polynomial 19, [61, 75, 9, 13, 60, 77, 30], ⟨137, true, (170647/1000000)⟩⟩, ⟨.polynomial 20, [59, 74, 46, 14, 8, 77, 30], ⟨369, true, (117239/1000000)⟩⟩, ⟨.polynomial 21, [67, 69, 60, 75, 66, 10, 33], ⟨146, true, (175753/1000000)⟩⟩, ⟨.polynomial 22, [64, 70, 61, 73, 3, 11, 34], ⟨156, true, (112001/1000000)⟩⟩, ⟨.polynomial 23, [106, 64, 79, 101, 96, 15, 26], ⟨27, true, (30567/200000)⟩⟩]
def state2 : List Endpoint := [⟨27, true, (30567/200000)⟩, ⟨156, true, (112001/1000000)⟩, ⟨146, true, (175753/1000000)⟩, ⟨369, true, (117239/1000000)⟩, ⟨137, true, (170647/1000000)⟩, ⟨356, true, (11387/62500)⟩, ⟨37, true, (29033/200000)⟩, ⟨149, true, (97719/1000000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 24, [81, 65, 57, 16, 80, 5, 27], ⟨267, true, (52317/500000)⟩⟩, ⟨.polynomial 25, [100, 64, 95, 71, 99, 67, 45], ⟨456, true, (40647/250000)⟩⟩, ⟨.polynomial 26, [96, 6, 91, 68, 95, 65, 46], ⟨567, true, (124997/1000000)⟩⟩, ⟨.polynomial 27, [84, 15, 75, 73, 81, 66, 40], ⟨469, true, (25263/125000)⟩⟩, ⟨.polynomial 28, [80, 16, 76, 70, 79, 67, 41], ⟨569, true, (14397/125000)⟩⟩, ⟨.polynomial 29, [64, 91, 80, 73, 83, 70, 40], ⟨379, true, (71839/500000)⟩⟩, ⟨.polynomial 30, [24, 57, 84, 71, 90, 67, 32], ⟨257, true, (121671/1000000)⟩⟩, ⟨.polynomial 31, [71, 98, 99, 70, 16, 8, 52], ⟨168, true, (2349/20000)⟩⟩]
def state3 : List Endpoint := [⟨168, true, (2349/20000)⟩, ⟨257, true, (121671/1000000)⟩, ⟨379, true, (71839/500000)⟩, ⟨569, true, (14397/125000)⟩, ⟨469, true, (25263/125000)⟩, ⟨567, true, (124997/1000000)⟩, ⟨456, true, (40647/250000)⟩, ⟨267, true, (52317/500000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def kept4 : List Endpoint := [⟨168, true, (2349/20000)⟩, ⟨257, true, (121671/1000000)⟩, ⟨379, true, (71839/500000)⟩, ⟨569, true, (14397/125000)⟩, ⟨469, true, (25263/125000)⟩, ⟨567, true, (124997/1000000)⟩, ⟨456, true, (40647/250000)⟩, ⟨267, true, (52317/500000)⟩, ⟨27, true, (30567/200000)⟩, ⟨156, true, (112001/1000000)⟩, ⟨146, true, (175753/1000000)⟩, ⟨369, true, (117239/1000000)⟩, ⟨137, true, (170647/1000000)⟩, ⟨356, true, (11387/62500)⟩, ⟨37, true, (29033/200000)⟩, ⟨149, true, (97719/1000000)⟩, ⟨78, true, (22227/200000)⟩, ⟨38, true, (55607/500000)⟩, ⟨236, true, (4341/40000)⟩, ⟨139, true, (100951/1000000)⟩, ⟨129, true, (243/2500)⟩, ⟨479, true, (131143/1000000)⟩, ⟨235, true, (171769/1000000)⟩, ⟨126, true, (103239/1000000)⟩, ⟨36, true, (20397/200000)⟩, ⟨138, false, (69/100)⟩, ⟨349, false, (52059629949/63001000000)⟩, ⟨345, false, (141208199/251000000)⟩, ⟨289, false, (220/251)⟩, ⟨128, false, (52743206361/63001000000)⟩, ⟨259, false, (189/251)⟩, ⟨258, false, (2908323117/3465055000)⟩, ⟨125, false, (52426270669/63001000000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (2908323117/3465055000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (26266112273/31500500000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨678, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨468, true, (279/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (279/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (109791801/251000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (109791801/251000000)⟩, ⟨345, true, (279/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (2605761437727/5500000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked4 : references state3 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 20, 21, 23, 24, 25, 28, 32, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 49, 50, 51, 52, 53, 54, 55, 56, 57, 60, 61, 63, 64, 65, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 78, 79, 80, 84, 86, 88, 90, 93, 97, 98, 99, 100, 102, 105, 106, 110, 112, 113, 114, 116] = some kept4 := by decide +kernel

def steps4 : List Step := [⟨.polynomial 32, [8, 77, 69], ⟨24, true, (67767/200000)⟩⟩, ⟨.polynomial 33, [15, 78, 64], ⟨34, true, (66233/200000)⟩⟩, ⟨.polynomial 34, [80, 78, 8], ⟨45, true, (87147/250000)⟩⟩, ⟨.polynomial 35, [81, 77, 13], ⟨14, true, (361753/1000000)⟩⟩, ⟨.polynomial 36, [81, 20, 55], ⟨48, true, (59427/200000)⟩⟩, ⟨.polynomial 37, [81, 77, 10], ⟨57, true, (310997/1000000)⟩⟩, ⟨.polynomial 38, [24, 29, 64], ⟨123, true, (76191/250000)⟩⟩, ⟨.polynomial 39, [25, 73, 18], ⟨239, true, (79691/250000)⟩⟩]
def state4 : List Endpoint := [⟨239, true, (79691/250000)⟩, ⟨123, true, (76191/250000)⟩, ⟨57, true, (310997/1000000)⟩, ⟨48, true, (59427/200000)⟩, ⟨14, true, (361753/1000000)⟩, ⟨45, true, (87147/250000)⟩, ⟨34, true, (66233/200000)⟩, ⟨24, true, (67767/200000)⟩] ++ kept4
theorem checked4 : replayWithCorners facts clauses kept4 steps4 = some state4 := by
  decide +kernel

def steps5 : List Step := [⟨.polynomial 40, [77, 9, 64], ⟨245, true, (307671/1000000)⟩⟩, ⟨.polynomial 41, [78, 16, 62], ⟨246, true, (145317/500000)⟩⟩, ⟨.polynomial 42, [43, 76, 14], ⟨246, false, (581391/1000000)⟩⟩, ⟨.polynomial 43, [78, 77, 14], ⟨259, true, (37647/125000)⟩⟩, ⟨.polynomial 44, [75, 14, 33], ⟨349, true, (367821/1000000)⟩⟩, ⟨.polynomial 45, [9, 54], ⟨15, true, (23551/200000)⟩⟩, ⟨.polynomial 46, [66, 3], ⟨248, true, (60219/500000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 7, 0,5, false⟩, [62, 84, 92, 23, 61, 56], ⟨57, false, (597/1000)⟩⟩]
def state5 : List Endpoint := [⟨57, false, (597/1000)⟩, ⟨248, true, (60219/500000)⟩, ⟨15, true, (23551/200000)⟩, ⟨349, true, (367821/1000000)⟩, ⟨259, true, (37647/125000)⟩, ⟨246, false, (581391/1000000)⟩, ⟨246, true, (145317/500000)⟩, ⟨245, true, (307671/1000000)⟩] ++ state4
theorem checked5 : replayWithCorners facts clauses state4 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.barycentric ⟨(0,2,4), 7, 2,1, false⟩, [63, 85, 93, 24, 97, 50], ⟨127, false, (627687/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 7, 5,1, false⟩, [62, 80, 94, 31, 3, 78, 74], ⟨157, true, (154409/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [62, 31, 94, 42, 91, 37, 68], ⟨169, true, (93843/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,5, false⟩, [62, 77, 93, 43, 16, 84, 76], ⟨456, true, (177133/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 5,7, true⟩, [63, 78, 94, 44, 14, 80, 2], ⟨567, true, (133207/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 0,3, false⟩, [62, 1, 97, 99, 19, 100], ⟨36, true, (108491/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 0,8, false⟩, [63, 2, 98, 100, 17, 97], ⟨68, true, (133587/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 3,4, true⟩, [64, 3, 99, 101, 68, 50], ⟨346, false, (342443/500000)⟩⟩]
def state6 : List Endpoint := [⟨346, false, (342443/500000)⟩, ⟨68, true, (133587/1000000)⟩, ⟨36, true, (108491/1000000)⟩, ⟨567, true, (133207/1000000)⟩, ⟨456, true, (177133/1000000)⟩, ⟨169, true, (93843/1000000)⟩, ⟨157, true, (154409/1000000)⟩, ⟨127, false, (627687/1000000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.barycentric ⟨(0,4,5), 6, 5,8, false⟩, [65, 4, 100, 102, 63, 79], ⟨568, false, (627687/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 2,3, false⟩, [64, 74, 41, 19, 108, 47, 96], ⟨237, true, (102987/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 2,3, false⟩, [64, 26, 3, 100, 109, 19, 97], ⟨236, true, (16321/125000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,9, false⟩, [64, 85, 50, 0, 95, 14, 42], ⟨469, true, (27999/125000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 3,8, false⟩, [63, 84, 29, 97, 99, 90, 87], ⟨378, true, (118069/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 5,9, false⟩, [63, 39, 52, 19, 17, 83, 79], ⟨569, true, (134743/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,6), 7, 5,9, false⟩, [19, 83, 37, 99, 18, 84, 0], ⟨579, true, (132977/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 0,1, true⟩, [64, 3, 97, 21, 112, 27, 104], ⟨16, true, (24303/200000)⟩⟩]
def state7 : List Endpoint := [⟨16, true, (24303/200000)⟩, ⟨579, true, (132977/1000000)⟩, ⟨569, true, (134743/1000000)⟩, ⟨378, true, (118069/1000000)⟩, ⟨469, true, (27999/125000)⟩, ⟨236, true, (16321/125000)⟩, ⟨237, true, (102987/1000000)⟩, ⟨568, false, (627687/1000000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def kept8 : List Endpoint := [⟨16, true, (24303/200000)⟩, ⟨579, true, (132977/1000000)⟩, ⟨569, true, (134743/1000000)⟩, ⟨378, true, (118069/1000000)⟩, ⟨469, true, (27999/125000)⟩, ⟨236, true, (16321/125000)⟩, ⟨237, true, (102987/1000000)⟩, ⟨568, false, (627687/1000000)⟩, ⟨346, false, (342443/500000)⟩, ⟨68, true, (133587/1000000)⟩, ⟨36, true, (108491/1000000)⟩, ⟨567, true, (133207/1000000)⟩, ⟨456, true, (177133/1000000)⟩, ⟨169, true, (93843/1000000)⟩, ⟨127, false, (627687/1000000)⟩, ⟨57, false, (597/1000)⟩, ⟨248, true, (60219/500000)⟩, ⟨259, true, (37647/125000)⟩, ⟨246, true, (145317/500000)⟩, ⟨245, true, (307671/1000000)⟩, ⟨239, true, (79691/250000)⟩, ⟨24, true, (67767/200000)⟩, ⟨156, true, (112001/1000000)⟩, ⟨146, true, (175753/1000000)⟩, ⟨369, true, (117239/1000000)⟩, ⟨137, true, (170647/1000000)⟩, ⟨149, true, (97719/1000000)⟩, ⟨38, true, (55607/500000)⟩, ⟨129, true, (243/2500)⟩, ⟨235, true, (171769/1000000)⟩, ⟨138, false, (69/100)⟩, ⟨349, false, (52059629949/63001000000)⟩, ⟨345, false, (141208199/251000000)⟩, ⟨289, false, (220/251)⟩, ⟨128, false, (52743206361/63001000000)⟩, ⟨259, false, (189/251)⟩, ⟨258, false, (2908323117/3465055000)⟩, ⟨125, false, (52426270669/63001000000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (2908323117/3465055000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (26266112273/31500500000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨678, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨468, true, (279/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (109791801/251000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (109791801/251000000)⟩, ⟨345, true, (279/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (2605761437727/5500000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked8 : references state7 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 16, 17, 20, 22, 23, 24, 31, 41, 42, 43, 44, 47, 49, 52, 54, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 88, 89, 90, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 107, 108, 109, 110, 111, 112, 113, 114, 115] = some kept8 := by decide +kernel

def steps8 : List Step := [⟨.barycentric ⟨(2,4,9), 6, 2,4, true⟩, [38, 4, 67, 18, 38], ⟨246, false, (559503/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 2,1, true⟩, [39, 5, 68, 19, 72, 29], ⟨126, true, (52933/500000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 4,1, true⟩, [40, 6, 69, 20, 41, 28], ⟨146, false, (230229/500000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 6, 3,7, false⟩, [40, 25, 1, 71, 9, 64, 28], ⟨367, true, (103021/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 0,2, false⟩, [36, 62, 65, 68, 87, 25, 86], ⟨27, true, (82193/500000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,6, true⟩, [37, 63, 66, 69, 10, 23, 73], ⟨267, true, (131881/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,9, true⟩, [38, 64, 67, 70, 26, 75, 23], ⟨279, true, (18451/50000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 1,6, false⟩, [39, 65, 68, 71, 67, 30, 29], ⟨167, true, (5491/50000)⟩⟩]
def state8 : List Endpoint := [⟨167, true, (5491/50000)⟩, ⟨279, true, (18451/50000)⟩, ⟨267, true, (131881/1000000)⟩, ⟨27, true, (82193/500000)⟩, ⟨367, true, (103021/1000000)⟩, ⟨146, false, (230229/500000)⟩, ⟨126, true, (52933/500000)⟩, ⟨246, false, (559503/1000000)⟩] ++ kept8
theorem checked8 : replayWithCorners facts clauses kept8 steps8 = some state8 := by
  decide +kernel

def steps9 : List Step := [⟨.barycentric ⟨(3,4,5), 7, 6,9, true⟩, [40, 66, 69, 72, 32, 12, 10], ⟨679, true, (137779/1000000)⟩⟩, ⟨.barycentric ⟨(5,6,8), 7, 0,3, false⟩, [16, 60, 61, 20, 88, 19, 36], ⟨37, true, (16319/100000)⟩⟩, ⟨.barycentric ⟨(5,6,8), 7, 0,8, false⟩, [17, 61, 62, 21, 85, 19], ⟨78, true, (122617/1000000)⟩⟩, ⟨.barycentric ⟨(5,6,8), 7, 2,3, false⟩, [18, 62, 63, 22, 40, 16, 83], ⟨237, true, (27559/250000)⟩⟩, ⟨.polynomial 47, [68, 4], ⟨124, true, (70967/100000)⟩⟩, ⟨.polynomial 48, [69, 4], ⟨249, true, (737629/1000000)⟩⟩, ⟨.polynomial 49, [9, 91, 84], ⟨24, true, (175193/500000)⟩⟩, ⟨.polynomial 50, [5, 92, 79], ⟨34, true, (34919/100000)⟩⟩]
def state9 : List Endpoint := [⟨34, true, (34919/100000)⟩, ⟨24, true, (175193/500000)⟩, ⟨249, true, (737629/1000000)⟩, ⟨124, true, (70967/100000)⟩, ⟨237, true, (27559/250000)⟩, ⟨78, true, (122617/1000000)⟩, ⟨37, true, (16319/100000)⟩, ⟨679, true, (137779/1000000)⟩] ++ state8
theorem checked9 : replayWithCorners facts clauses state8 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.polynomial 51, [94, 92, 28], ⟨45, true, (363133/1000000)⟩⟩, ⟨.polynomial 52, [95, 17, 40], ⟨14, true, (97567/250000)⟩⟩, ⟨.polynomial 53, [95, 7, 72], ⟨48, true, (308617/1000000)⟩⟩, ⟨.polynomial 54, [95, 92, 30], ⟨57, true, (319207/1000000)⟩⟩, ⟨.polynomial 55, [20, 93, 12], ⟨17, true, (64867/200000)⟩⟩, ⟨.polynomial 56, [26, 19, 81], ⟨123, true, (164717/500000)⟩⟩, ⟨.polynomial 57, [27, 89, 46], ⟨239, true, (340807/1000000)⟩⟩, ⟨.polynomial 58, [93, 17, 79], ⟨246, true, (317881/1000000)⟩⟩]
def state10 : List Endpoint := [⟨246, true, (317881/1000000)⟩, ⟨239, true, (340807/1000000)⟩, ⟨123, true, (164717/500000)⟩, ⟨17, true, (64867/200000)⟩, ⟨57, true, (319207/1000000)⟩, ⟨48, true, (308617/1000000)⟩, ⟨14, true, (97567/250000)⟩, ⟨45, true, (363133/1000000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.polynomial 59, [62, 0, 91], ⟨469, false, (232807/500000)⟩⟩, ⟨.polynomial 60, [93, 23, 47], ⟨125, true, (310867/1000000)⟩⟩, ⟨.polynomial 61, [94, 93, 28], ⟨259, true, (320743/1000000)⟩⟩, ⟨.polynomial 62, [91, 23, 83], ⟨346, true, (289021/1000000)⟩⟩, ⟨.polynomial 63, [89, 31, 80], ⟨358, true, (304069/1000000)⟩⟩, ⟨.polynomial 2, [112, 104, 111, 56, 76], ⟨28, true, (109037/1000000)⟩⟩, ⟨.polynomial 4, [108, 105, 11, 106, 74], ⟨68, true, (27027/200000)⟩⟩, ⟨.polynomial 64, [16, 59, 112, 17, 70], ⟨29, true, (58561/500000)⟩⟩]
def state11 : List Endpoint := [⟨29, true, (58561/500000)⟩, ⟨68, true, (27027/200000)⟩, ⟨28, true, (109037/1000000)⟩, ⟨358, true, (304069/1000000)⟩, ⟨346, true, (289021/1000000)⟩, ⟨259, true, (320743/1000000)⟩, ⟨125, true, (310867/1000000)⟩, ⟨469, false, (232807/500000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.polynomial 5, [10, 48, 104, 19, 66], ⟨234, true, (31557/250000)⟩⟩, ⟨.polynomial 6, [20, 100, 9, 61, 71], ⟨126, true, (110551/1000000)⟩⟩, ⟨.polynomial 7, [12, 5, 106, 96, 64], ⟨235, true, (204131/1000000)⟩⟩, ⟨.polynomial 65, [105, 39, 21, 91, 34], ⟨479, true, (159839/1000000)⟩⟩, ⟨.polynomial 10, [117, 62, 110, 23, 79], ⟨129, true, (49859/500000)⟩⟩, ⟨.polynomial 12, [11, 97, 3, 99, 79], ⟨156, true, (117073/1000000)⟩⟩, ⟨.polynomial 66, [103, 51, 98, 64, 35], ⟨139, true, (108883/1000000)⟩⟩, ⟨.polynomial 67, [15, 63, 106, 11, 14], ⟨236, true, (17221/125000)⟩⟩]
def state12 : List Endpoint := [⟨236, true, (17221/125000)⟩, ⟨139, true, (108883/1000000)⟩, ⟨156, true, (117073/1000000)⟩, ⟨129, true, (49859/500000)⟩, ⟨479, true, (159839/1000000)⟩, ⟨235, true, (204131/1000000)⟩, ⟨126, true, (110551/1000000)⟩, ⟨234, true, (31557/250000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def kept13 : List Endpoint := [⟨236, true, (17221/125000)⟩, ⟨139, true, (108883/1000000)⟩, ⟨156, true, (117073/1000000)⟩, ⟨129, true, (49859/500000)⟩, ⟨479, true, (159839/1000000)⟩, ⟨235, true, (204131/1000000)⟩, ⟨126, true, (110551/1000000)⟩, ⟨234, true, (31557/250000)⟩, ⟨29, true, (58561/500000)⟩, ⟨68, true, (27027/200000)⟩, ⟨28, true, (109037/1000000)⟩, ⟨358, true, (304069/1000000)⟩, ⟨346, true, (289021/1000000)⟩, ⟨259, true, (320743/1000000)⟩, ⟨246, true, (317881/1000000)⟩, ⟨239, true, (340807/1000000)⟩, ⟨17, true, (64867/200000)⟩, ⟨57, true, (319207/1000000)⟩, ⟨14, true, (97567/250000)⟩, ⟨45, true, (363133/1000000)⟩, ⟨34, true, (34919/100000)⟩, ⟨24, true, (175193/500000)⟩, ⟨249, true, (737629/1000000)⟩, ⟨124, true, (70967/100000)⟩, ⟨237, true, (27559/250000)⟩, ⟨167, true, (5491/50000)⟩, ⟨279, true, (18451/50000)⟩, ⟨267, true, (131881/1000000)⟩, ⟨246, false, (559503/1000000)⟩, ⟨16, true, (24303/200000)⟩, ⟨579, true, (132977/1000000)⟩, ⟨469, true, (27999/125000)⟩, ⟨568, false, (627687/1000000)⟩, ⟨346, false, (342443/500000)⟩, ⟨169, true, (93843/1000000)⟩, ⟨127, false, (627687/1000000)⟩, ⟨57, false, (597/1000)⟩, ⟨245, true, (307671/1000000)⟩, ⟨138, false, (69/100)⟩, ⟨349, false, (52059629949/63001000000)⟩, ⟨345, false, (141208199/251000000)⟩, ⟨289, false, (220/251)⟩, ⟨128, false, (52743206361/63001000000)⟩, ⟨259, false, (189/251)⟩, ⟨258, false, (2908323117/3465055000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (2908323117/3465055000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (26266112273/31500500000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨678, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨468, true, (279/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (109791801/251000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (109791801/251000000)⟩, ⟨345, true, (279/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (2605761437727/5500000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked13 : references state12 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 16, 17, 19, 20, 22, 23, 24, 25, 26, 27, 28, 32, 33, 34, 39, 40, 41, 44, 47, 48, 53, 54, 55, 59, 70, 71, 72, 73, 74, 75, 76, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 110, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123] = some kept13 := by decide +kernel

def steps13 : List Step := [⟨.polynomial 14, [10, 11, 80, 77, 44], ⟨38, true, (58199/500000)⟩⟩, ⟨.polynomial 15, [81, 59, 10, 60, 33], ⟨78, true, (122847/1000000)⟩⟩, ⟨.polynomial 16, [24, 62, 5, 66, 45], ⟨149, true, (103419/1000000)⟩⟩, ⟨.polynomial 17, [87, 79, 71, 24, 20, 10, 50], ⟨37, true, (169477/1000000)⟩⟩, ⟨.polynomial 18, [73, 18, 6, 11, 71, 41, 50], ⟨356, true, (41629/200000)⟩⟩, ⟨.polynomial 20, [72, 27, 39, 12, 6, 19, 51], ⟨369, true, (131269/1000000)⟩⟩, ⟨.polynomial 68, [26, 80, 18, 14, 89, 21, 51], ⟨36, true, (13979/125000)⟩⟩, ⟨.polynomial 21, [79, 81, 74, 29, 19, 10, 55], ⟨146, true, (91701/500000)⟩⟩]
def state13 : List Endpoint := [⟨146, true, (91701/500000)⟩, ⟨36, true, (13979/125000)⟩, ⟨369, true, (131269/1000000)⟩, ⟨356, true, (41629/200000)⟩, ⟨37, true, (169477/1000000)⟩, ⟨149, true, (103419/1000000)⟩, ⟨78, true, (122847/1000000)⟩, ⟨38, true, (58199/500000)⟩] ++ kept13
theorem checked13 : replayWithCorners facts clauses kept13 steps13 = some state13 := by
  decide +kernel

def steps14 : List Step := [⟨.polynomial 22, [77, 82, 75, 21, 3, 11, 56], ⟨156, true, (121203/1000000)⟩⟩, ⟨.polynomial 23, [30, 77, 85, 93, 91, 14, 49], ⟨27, true, (33997/200000)⟩⟩, ⟨.polynomial 29, [74, 34, 23, 81, 32, 78, 57], ⟨379, true, (39377/250000)⟩⟩, ⟨.polynomial 30, [18, 41, 33, 79, 26, 76, 50], ⟨257, true, (70843/500000)⟩⟩, ⟨.polynomial 69, [33, 46, 30, 86, 98, 43, 58], ⟨69, true, (10269/100000)⟩⟩, ⟨.polynomial 32, [3, 95, 89], ⟨24, true, (71197/200000)⟩⟩, ⟨.polynomial 33, [10, 96, 85], ⟨34, true, (355477/1000000)⟩⟩, ⟨.polynomial 36, [97, 13, 76], ⟨48, true, (308847/1000000)⟩⟩]
def state14 : List Endpoint := [⟨48, true, (308847/1000000)⟩, ⟨34, true, (355477/1000000)⟩, ⟨24, true, (71197/200000)⟩, ⟨69, true, (10269/100000)⟩, ⟨257, true, (70843/500000)⟩, ⟨379, true, (39377/250000)⟩, ⟨27, true, (33997/200000)⟩, ⟨156, true, (121203/1000000)⟩] ++ state13
theorem checked14 : replayWithCorners facts clauses state13 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.polynomial 39, [16, 90, 10], ⟨239, true, (362037/1000000)⟩⟩, ⟨.polynomial 40, [93, 5, 82], ⟨245, true, (163843/500000)⟩⟩, ⟨.polynomial 44, [89, 7, 22], ⟨349, true, (410347/1000000)⟩⟩, ⟨.polynomial 70, [35, 55], ⟨15, true, (6753/50000)⟩⟩, ⟨.polynomial 46, [82, 48], ⟨248, true, (15801/125000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 7, 4,5, false⟩, [78, 97, 103, 11, 40, 3], ⟨457, true, (9311/100000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 3,7, false⟩, [78, 97, 103, 107, 18, 46, 90], ⟨367, true, (10563/100000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 7, 5,1, false⟩, [78, 94, 105, 19, 3, 92, 89], ⟨157, true, (79903/500000)⟩⟩]
def state15 : List Endpoint := [⟨157, true, (79903/500000)⟩, ⟨367, true, (10563/100000)⟩, ⟨457, true, (9311/100000)⟩, ⟨248, true, (15801/125000)⟩, ⟨15, true, (6753/50000)⟩, ⟨349, true, (410347/1000000)⟩, ⟨245, true, (163843/500000)⟩, ⟨239, true, (362037/1000000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.barycentric ⟨(0,3,4), 7, 1,9, true⟩, [79, 95, 106, 20, 103, 25, 21], ⟨179, true, (96889/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [79, 20, 106, 18, 104, 26, 85], ⟨169, true, (18937/200000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,5, false⟩, [79, 93, 55, 19, 45, 99, 92], ⟨456, true, (185901/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 5,7, true⟩, [80, 94, 56, 20, 44, 95, 3], ⟨567, true, (27239/200000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 0,8, false⟩, [79, 1, 109, 111, 12, 108], ⟨68, true, (67583/500000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,9, false⟩, [78, 96, 35, 29, 51, 10, 26], ⟨469, true, (122099/500000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,9, false⟩, [79, 97, 36, 30, 56, 19, 5], ⟨679, true, (145389/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 3,8, false⟩, [78, 9, 19, 107, 108, 101, 42], ⟨378, true, (15181/125000)⟩⟩]
def state16 : List Endpoint := [⟨378, true, (15181/125000)⟩, ⟨679, true, (145389/1000000)⟩, ⟨469, true, (122099/500000)⟩, ⟨68, true, (67583/500000)⟩, ⟨567, true, (27239/200000)⟩, ⟨456, true, (185901/1000000)⟩, ⟨169, true, (18937/200000)⟩, ⟨179, true, (96889/1000000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def kept17 : List Endpoint := [⟨378, true, (15181/125000)⟩, ⟨679, true, (145389/1000000)⟩, ⟨469, true, (122099/500000)⟩, ⟨68, true, (67583/500000)⟩, ⟨567, true, (27239/200000)⟩, ⟨456, true, (185901/1000000)⟩, ⟨169, true, (18937/200000)⟩, ⟨367, true, (10563/100000)⟩, ⟨457, true, (9311/100000)⟩, ⟨248, true, (15801/125000)⟩, ⟨239, true, (362037/1000000)⟩, ⟨34, true, (355477/1000000)⟩, ⟨24, true, (71197/200000)⟩, ⟨69, true, (10269/100000)⟩, ⟨257, true, (70843/500000)⟩, ⟨379, true, (39377/250000)⟩, ⟨156, true, (121203/1000000)⟩, ⟨146, true, (91701/500000)⟩, ⟨369, true, (131269/1000000)⟩, ⟨149, true, (103419/1000000)⟩, ⟨38, true, (58199/500000)⟩, ⟨129, true, (49859/500000)⟩, ⟨235, true, (204131/1000000)⟩, ⟨126, true, (110551/1000000)⟩, ⟨234, true, (31557/250000)⟩, ⟨259, true, (320743/1000000)⟩, ⟨246, true, (317881/1000000)⟩, ⟨17, true, (64867/200000)⟩, ⟨249, true, (737629/1000000)⟩, ⟨124, true, (70967/100000)⟩, ⟨167, true, (5491/50000)⟩, ⟨279, true, (18451/50000)⟩, ⟨267, true, (131881/1000000)⟩, ⟨246, false, (559503/1000000)⟩, ⟨568, false, (627687/1000000)⟩, ⟨346, false, (342443/500000)⟩, ⟨127, false, (627687/1000000)⟩, ⟨138, false, (69/100)⟩, ⟨349, false, (52059629949/63001000000)⟩, ⟨345, false, (141208199/251000000)⟩, ⟨289, false, (220/251)⟩, ⟨128, false, (52743206361/63001000000)⟩, ⟨259, false, (189/251)⟩, ⟨258, false, (2908323117/3465055000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨39, false, (2908323117/3465055000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨678, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨468, true, (279/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (109791801/251000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (109791801/251000000)⟩, ⟨269, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (2605761437727/5500000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked17 : references state16 [0, 1, 2, 3, 4, 5, 6, 9, 10, 11, 15, 17, 18, 19, 20, 21, 23, 24, 26, 29, 31, 35, 37, 38, 39, 45, 46, 48, 54, 55, 57, 58, 59, 60, 64, 65, 67, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 84, 85, 86, 88, 89, 90, 91, 92, 93, 94, 95, 96, 98, 99, 100, 101, 102, 103, 104, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120] = some kept17 := by decide +kernel

def steps17 : List Step := [⟨.barycentric ⟨(2,4,1), 6, 5,9, false⟩, [45, 17, 23, 26, 25, 61, 57], ⟨569, true, (70327/500000)⟩⟩, ⟨.barycentric ⟨(2,4,6), 7, 4,9, false⟩, [34, 61, 33, 72, 29, 3], ⟨479, true, (81599/500000)⟩⟩, ⟨.barycentric ⟨(2,4,6), 7, 5,9, false⟩, [35, 62, 34, 73, 27, 63, 1], ⟨579, true, (17347/125000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 2,3, false⟩, [47, 5, 72, 29, 27, 13], ⟨236, true, (72347/500000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 2,4, true⟩, [48, 6, 73, 30, 48], ⟨246, false, (539297/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 2,1, true⟩, [49, 7, 74, 31, 34, 26], ⟨126, true, (13933/125000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 4,1, true⟩, [50, 8, 75, 32, 51, 25], ⟨146, false, (214053/500000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 2,9, false⟩, [51, 5, 38, 78, 51], ⟨279, false, (620297/1000000)⟩⟩]
def state17 : List Endpoint := [⟨279, false, (620297/1000000)⟩, ⟨146, false, (214053/500000)⟩, ⟨126, true, (13933/125000)⟩, ⟨246, false, (539297/1000000)⟩, ⟨236, true, (72347/500000)⟩, ⟨579, true, (17347/125000)⟩, ⟨479, true, (81599/500000)⟩, ⟨569, true, (70327/500000)⟩] ++ kept17
theorem checked17 : replayWithCorners facts clauses kept17 steps17 = some state17 := by
  decide +kernel

def steps18 : List Step := [⟨.barycentric ⟨(2,7,1), 6, 5,9, false⟩, [44, 38, 40, 2, 33, 65, 5], ⟨569, true, (70487/500000)⟩⟩, ⟨.barycentric ⟨(2,7,9), 6, 0,1, true⟩, [1, 10, 78, 41, 90, 36, 83], ⟨16, true, (127683/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,6, true⟩, [49, 18, 74, 77, 6, 36, 80], ⟨267, true, (13873/100000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,9, true⟩, [50, 19, 75, 78, 21, 39, 36], ⟨279, true, (99123/250000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 1,6, false⟩, [51, 20, 76, 79, 75, 29, 28], ⟨167, true, (56303/500000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 6,9, true⟩, [52, 21, 77, 80, 31, 15, 4], ⟨679, true, (151541/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,6), 7, 5,1, false⟩, [49, 74, 21, 81, 79, 76, 30], ⟨157, true, (10281/62500)⟩⟩, ⟨.barycentric ⟨(5,6,8), 7, 0,8, false⟩, [49, 70, 71, 19, 90, 18], ⟨78, true, (122851/1000000)⟩⟩]
def state18 : List Endpoint := [⟨78, true, (122851/1000000)⟩, ⟨157, true, (10281/62500)⟩, ⟨679, true, (151541/1000000)⟩, ⟨167, true, (56303/500000)⟩, ⟨279, true, (99123/250000)⟩, ⟨267, true, (13873/100000)⟩, ⟨16, true, (127683/1000000)⟩, ⟨569, true, (70487/500000)⟩] ++ state17
theorem checked18 : replayWithCorners facts clauses state17 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.barycentric ⟨(5,6,8), 7, 2,3, false⟩, [50, 71, 72, 20, 38, 12, 88], ⟨237, true, (29281/250000)⟩⟩, ⟨.polynomial 47, [77, 4], ⟨124, true, (89057/125000)⟩⟩, ⟨.polynomial 48, [78, 4], ⟨249, true, (751391/1000000)⟩⟩, ⟨.polynomial 51, [97, 95, 24], ⟨45, true, (371901/1000000)⟩⟩, ⟨.polynomial 52, [98, 10, 37], ⟨14, true, (80817/200000)⟩⟩, ⟨.polynomial 53, [98, 5, 79], ⟨48, true, (308851/1000000)⟩⟩, ⟨.polynomial 54, [98, 95, 26], ⟨57, true, (64439/200000)⟩⟩, ⟨.polynomial 55, [13, 96, 10], ⟨17, true, (333289/1000000)⟩⟩]
def state19 : List Endpoint := [⟨17, true, (333289/1000000)⟩, ⟨57, true, (64439/200000)⟩, ⟨48, true, (308851/1000000)⟩, ⟨14, true, (80817/200000)⟩, ⟨45, true, (371901/1000000)⟩, ⟨249, true, (751391/1000000)⟩, ⟨124, true, (89057/125000)⟩, ⟨237, true, (29281/250000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.polynomial 71, [97, 37, 10], ⟨79, true, (347231/1000000)⟩⟩, ⟨.polynomial 56, [21, 19, 88], ⟨123, true, (174579/500000)⟩⟩, ⟨.polynomial 57, [22, 95, 44], ⟨239, true, (368963/1000000)⟩⟩, ⟨.polynomial 72, [98, 41, 35], ⟨245, true, (81949/250000)⟩⟩, ⟨.polynomial 58, [99, 17, 88], ⟨246, true, (32473/100000)⟩⟩, ⟨.polynomial 59, [73, 0, 98], ⟨469, false, (91753/200000)⟩⟩, ⟨.polynomial 73, [74, 101, 18], ⟨479, false, (387003/1000000)⟩⟩, ⟨.polynomial 61, [101, 100, 22], ⟨259, true, (163487/500000)⟩⟩]
def state20 : List Endpoint := [⟨259, true, (163487/500000)⟩, ⟨479, false, (387003/1000000)⟩, ⟨469, false, (91753/200000)⟩, ⟨246, true, (32473/100000)⟩, ⟨245, true, (81949/250000)⟩, ⟨239, true, (368963/1000000)⟩, ⟨123, true, (174579/500000)⟩, ⟨79, true, (347231/1000000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.polynomial 62, [99, 39, 92], ⟨346, true, (29163/100000)⟩⟩, ⟨.polynomial 74, [100, 48, 31], ⟨349, true, (206853/500000)⟩⟩, ⟨.polynomial 63, [98, 34, 90], ⟨358, true, (38431/125000)⟩⟩, ⟨.polynomial 2, [118, 110, 117, 55, 87], ⟨28, true, (110687/1000000)⟩⟩, ⟨.polynomial 64, [48, 57, 117, 17, 81], ⟨29, true, (60113/500000)⟩⟩, ⟨.polynomial 75, [109, 18, 10, 46, 77], ⟨234, true, (132937/1000000)⟩⟩, ⟨.polynomial 6, [20, 107, 9, 59, 82], ⟨126, true, (112539/1000000)⟩⟩, ⟨.polynomial 7, [13, 4, 111, 104, 76], ⟨235, true, (53633/250000)⟩⟩]
def state21 : List Endpoint := [⟨235, true, (53633/250000)⟩, ⟨126, true, (112539/1000000)⟩, ⟨234, true, (132937/1000000)⟩, ⟨29, true, (60113/500000)⟩, ⟨28, true, (110687/1000000)⟩, ⟨358, true, (38431/125000)⟩, ⟨349, true, (206853/500000)⟩, ⟨346, true, (29163/100000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def kept22 : List Endpoint := [⟨235, true, (53633/250000)⟩, ⟨126, true, (112539/1000000)⟩, ⟨234, true, (132937/1000000)⟩, ⟨29, true, (60113/500000)⟩, ⟨28, true, (110687/1000000)⟩, ⟨358, true, (38431/125000)⟩, ⟨349, true, (206853/500000)⟩, ⟨346, true, (29163/100000)⟩, ⟨259, true, (163487/500000)⟩, ⟨479, false, (387003/1000000)⟩, ⟨469, false, (91753/200000)⟩, ⟨246, true, (32473/100000)⟩, ⟨245, true, (81949/250000)⟩, ⟨239, true, (368963/1000000)⟩, ⟨79, true, (347231/1000000)⟩, ⟨17, true, (333289/1000000)⟩, ⟨57, true, (64439/200000)⟩, ⟨48, true, (308851/1000000)⟩, ⟨14, true, (80817/200000)⟩, ⟨45, true, (371901/1000000)⟩, ⟨249, true, (751391/1000000)⟩, ⟨124, true, (89057/125000)⟩, ⟨237, true, (29281/250000)⟩, ⟨78, true, (122851/1000000)⟩, ⟨157, true, (10281/62500)⟩, ⟨679, true, (151541/1000000)⟩, ⟨167, true, (56303/500000)⟩, ⟨279, true, (99123/250000)⟩, ⟨267, true, (13873/100000)⟩, ⟨16, true, (127683/1000000)⟩, ⟨146, false, (214053/500000)⟩, ⟨246, false, (539297/1000000)⟩, ⟨579, true, (17347/125000)⟩, ⟨469, true, (122099/500000)⟩, ⟨68, true, (67583/500000)⟩, ⟨169, true, (18937/200000)⟩, ⟨34, true, (355477/1000000)⟩, ⟨24, true, (71197/200000)⟩, ⟨156, true, (121203/1000000)⟩, ⟨369, true, (131269/1000000)⟩, ⟨149, true, (103419/1000000)⟩, ⟨568, false, (627687/1000000)⟩, ⟨346, false, (342443/500000)⟩, ⟨127, false, (627687/1000000)⟩, ⟨138, false, (69/100)⟩, ⟨349, false, (52059629949/63001000000)⟩, ⟨345, false, (141208199/251000000)⟩, ⟨289, false, (220/251)⟩, ⟨128, false, (52743206361/63001000000)⟩, ⟨259, false, (189/251)⟩, ⟨258, false, (2908323117/3465055000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨39, false, (2908323117/3465055000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨678, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨468, true, (279/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (109791801/251000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (109791801/251000000)⟩, ⟨269, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (2605761437727/5500000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked22 : references state21 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 33, 35, 37, 42, 43, 46, 51, 52, 56, 58, 59, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123] = some kept22 := by decide +kernel

def steps22 : List Step := [⟨.polynomial 76, [19, 78, 84, 12, 61], ⟨457, true, (47153/500000)⟩⟩, ⟨.polynomial 65, [79, 34, 21, 68, 32], ⟨479, true, (85843/500000)⟩⟩, ⟨.polynomial 10, [90, 42, 83, 23, 58], ⟨129, true, (100767/1000000)⟩⟩, ⟨.polynomial 66, [78, 38, 73, 43, 33], ⟨139, true, (11921/100000)⟩⟩, ⟨.polynomial 67, [15, 43, 80, 11, 14], ⟨236, true, (30407/200000)⟩⟩, ⟨.polynomial 77, [89, 32, 19, 83, 14], ⟨27, true, (89361/500000)⟩⟩, ⟨.polynomial 14, [10, 11, 88, 85, 56], ⟨38, true, (117441/1000000)⟩⟩, ⟨.polynomial 78, [20, 75, 15, 13, 58], ⟨359, true, (4837/25000)⟩⟩]
def state22 : List Endpoint := [⟨359, true, (4837/25000)⟩, ⟨38, true, (117441/1000000)⟩, ⟨27, true, (89361/500000)⟩, ⟨236, true, (30407/200000)⟩, ⟨139, true, (11921/100000)⟩, ⟨129, true, (100767/1000000)⟩, ⟨479, true, (85843/500000)⟩, ⟨457, true, (47153/500000)⟩] ++ kept22
theorem checked22 : replayWithCorners facts clauses kept22 steps22 = some state22 := by
  decide +kernel

def steps23 : List Step := [⟨.polynomial 16, [28, 72, 5, 76, 57], ⟨149, true, (3289/31250)⟩⟩, ⟨.polynomial 17, [95, 87, 80, 46, 25, 11, 62], ⟨37, true, (21739/125000)⟩⟩, ⟨.polynomial 18, [82, 21, 48, 12, 80, 22, 62], ⟨356, true, (215221/1000000)⟩⟩, ⟨.polynomial 20, [81, 31, 46, 13, 7, 22, 63], ⟨369, true, (34563/250000)⟩⟩, ⟨.polynomial 68, [48, 88, 19, 15, 97, 25, 63], ⟨36, true, (29217/250000)⟩⟩, ⟨.polynomial 21, [88, 89, 83, 33, 20, 10, 67], ⟨146, true, (92927/500000)⟩⟩, ⟨.polynomial 22, [86, 90, 84, 22, 3, 11, 68], ⟨156, true, (123209/1000000)⟩⟩, ⟨.polynomial 29, [83, 37, 23, 89, 35, 86, 68], ⟨379, true, (161131/1000000)⟩⟩]
def state23 : List Endpoint := [⟨379, true, (161131/1000000)⟩, ⟨156, true, (123209/1000000)⟩, ⟨146, true, (92927/500000)⟩, ⟨36, true, (29217/250000)⟩, ⟨369, true, (34563/250000)⟩, ⟨356, true, (215221/1000000)⟩, ⟨37, true, (21739/125000)⟩, ⟨149, true, (3289/31250)⟩] ++ state22
theorem checked23 : replayWithCorners facts clauses state22 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.polynomial 30, [18, 48, 36, 87, 29, 15, 61], ⟨257, true, (149/1000)⟩⟩, ⟨.polynomial 69, [54, 52, 35, 93, 105, 50, 69], ⟨69, true, (107241/1000000)⟩⟩, ⟨.polynomial 32, [12, 102, 96], ⟨24, true, (182361/500000)⟩⟩, ⟨.polynomial 33, [9, 103, 93], ⟨34, true, (44989/125000)⟩⟩, ⟨.polynomial 39, [15, 96, 8], ⟨239, true, (383287/1000000)⟩⟩, ⟨.polynomial 40, [99, 4, 20], ⟨245, true, (168153/500000)⟩⟩, ⟨.polynomial 79, [96, 93, 21], ⟨345, true, (140153/500000)⟩⟩, ⟨.polynomial 44, [97, 7, 21], ⟨349, true, (425817/1000000)⟩⟩]
def state24 : List Endpoint := [⟨349, true, (425817/1000000)⟩, ⟨345, true, (140153/500000)⟩, ⟨245, true, (168153/500000)⟩, ⟨239, true, (383287/1000000)⟩, ⟨34, true, (44989/125000)⟩, ⟨24, true, (182361/500000)⟩, ⟨69, true, (107241/1000000)⟩, ⟨257, true, (149/1000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.polynomial 46, [90, 55], ⟨248, true, (131919/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 7, 4,5, false⟩, [86, 103, 109, 19, 44, 3], ⟨457, true, (95453/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 3,7, false⟩, [86, 103, 109, 113, 16, 48, 97], ⟨367, true, (107157/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [86, 16, 110, 14, 108, 23, 91], ⟨169, true, (95781/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,5, false⟩, [86, 98, 57, 15, 47, 5, 97], ⟨456, true, (94421/500000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 5,7, true⟩, [87, 99, 58, 16, 45, 100, 53], ⟨567, true, (34489/250000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,9, false⟩, [85, 100, 31, 25, 50, 6, 21], ⟨469, true, (250959/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 5,9, false⟩, [86, 101, 32, 26, 39, 23, 95], ⟨569, true, (143103/1000000)⟩⟩]
def state25 : List Endpoint := [⟨569, true, (143103/1000000)⟩, ⟨469, true, (250959/1000000)⟩, ⟨567, true, (34489/250000)⟩, ⟨456, true, (94421/500000)⟩, ⟨169, true, (95781/1000000)⟩, ⟨367, true, (107157/1000000)⟩, ⟨457, true, (95453/1000000)⟩, ⟨248, true, (131919/1000000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def kept26 : List Endpoint := [⟨569, true, (143103/1000000)⟩, ⟨469, true, (250959/1000000)⟩, ⟨567, true, (34489/250000)⟩, ⟨456, true, (94421/500000)⟩, ⟨169, true, (95781/1000000)⟩, ⟨367, true, (107157/1000000)⟩, ⟨457, true, (95453/1000000)⟩, ⟨248, true, (131919/1000000)⟩, ⟨239, true, (383287/1000000)⟩, ⟨34, true, (44989/125000)⟩, ⟨24, true, (182361/500000)⟩, ⟨69, true, (107241/1000000)⟩, ⟨257, true, (149/1000)⟩, ⟨379, true, (161131/1000000)⟩, ⟨156, true, (123209/1000000)⟩, ⟨146, true, (92927/500000)⟩, ⟨369, true, (34563/250000)⟩, ⟨149, true, (3289/31250)⟩, ⟨38, true, (117441/1000000)⟩, ⟨129, true, (100767/1000000)⟩, ⟨235, true, (53633/250000)⟩, ⟨234, true, (132937/1000000)⟩, ⟨358, true, (38431/125000)⟩, ⟨259, true, (163487/500000)⟩, ⟨246, true, (32473/100000)⟩, ⟨17, true, (333289/1000000)⟩, ⟨48, true, (308851/1000000)⟩, ⟨249, true, (751391/1000000)⟩, ⟨124, true, (89057/125000)⟩, ⟨78, true, (122851/1000000)⟩, ⟨679, true, (151541/1000000)⟩, ⟨167, true, (56303/500000)⟩, ⟨279, true, (99123/250000)⟩, ⟨267, true, (13873/100000)⟩, ⟨246, false, (539297/1000000)⟩, ⟨68, true, (67583/500000)⟩, ⟨568, false, (627687/1000000)⟩, ⟨346, false, (342443/500000)⟩, ⟨127, false, (627687/1000000)⟩, ⟨138, false, (69/100)⟩, ⟨349, false, (52059629949/63001000000)⟩, ⟨345, false, (141208199/251000000)⟩, ⟨289, false, (220/251)⟩, ⟨128, false, (52743206361/63001000000)⟩, ⟨259, false, (189/251)⟩, ⟨258, false, (2908323117/3465055000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨39, false, (2908323117/3465055000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨678, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨468, true, (279/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (109791801/251000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (109791801/251000000)⟩, ⟨269, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (2605761437727/5500000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked26 : references state25 [0, 1, 2, 3, 4, 5, 6, 7, 11, 12, 13, 14, 15, 16, 17, 18, 20, 23, 25, 29, 32, 34, 37, 40, 43, 47, 49, 52, 53, 55, 57, 58, 59, 60, 63, 66, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122] = some kept26 := by decide +kernel

def steps26 : List Step := [⟨.barycentric ⟨(2,4,5), 7, 3,8, false⟩, [48, 6, 12, 73, 74, 68, 22], ⟨378, true, (121903/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,6), 7, 4,9, false⟩, [35, 63, 34, 74, 28, 2], ⟨479, true, (172851/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,6), 7, 5,9, false⟩, [36, 64, 35, 75, 25, 65, 2], ⟨579, true, (35497/250000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 2,3, false⟩, [49, 4, 74, 27, 24, 11], ⟨236, true, (39027/250000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 2,4, true⟩, [50, 5, 75, 28, 50], ⟨246, false, (66567/125000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 2,1, true⟩, [51, 6, 76, 29, 33, 24], ⟨126, true, (112927/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 4,1, true⟩, [52, 7, 77, 30, 53, 23], ⟨146, false, (419771/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 2,9, false⟩, [53, 5, 39, 80, 53], ⟨279, false, (152661/250000)⟩⟩]
def state26 : List Endpoint := [⟨279, false, (152661/250000)⟩, ⟨146, false, (419771/1000000)⟩, ⟨126, true, (112927/1000000)⟩, ⟨246, false, (66567/125000)⟩, ⟨236, true, (39027/250000)⟩, ⟨579, true, (35497/250000)⟩, ⟨479, true, (172851/1000000)⟩, ⟨378, true, (121903/1000000)⟩] ++ kept26
theorem checked26 : replayWithCorners facts clauses kept26 steps26 = some state26 := by
  decide +kernel

def steps27 : List Step := [⟨.barycentric ⟨(2,7,1), 6, 5,9, false⟩, [46, 39, 41, 2, 31, 67, 5], ⟨569, true, (143787/1000000)⟩⟩, ⟨.barycentric ⟨(2,7,9), 6, 0,1, true⟩, [1, 39, 80, 42, 92, 34, 85], ⟨16, true, (25919/200000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,6, true⟩, [51, 16, 76, 79, 6, 34, 82], ⟨267, true, (71007/500000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,9, true⟩, [52, 17, 77, 80, 19, 38, 34], ⟨279, true, (12709/31250)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 1,6, false⟩, [53, 18, 78, 81, 77, 27, 26], ⟨167, true, (113343/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 6,9, true⟩, [54, 19, 79, 82, 29, 14, 4], ⟨679, true, (78899/500000)⟩⟩, ⟨.barycentric ⟨(3,4,6), 7, 5,1, false⟩, [51, 76, 19, 83, 81, 78, 28], ⟨157, true, (165921/1000000)⟩⟩, ⟨.barycentric ⟨(5,6,8), 7, 2,3, false⟩, [51, 72, 73, 17, 35, 11, 89], ⟨237, true, (30089/250000)⟩⟩]
def state27 : List Endpoint := [⟨237, true, (30089/250000)⟩, ⟨157, true, (165921/1000000)⟩, ⟨679, true, (78899/500000)⟩, ⟨167, true, (113343/1000000)⟩, ⟨279, true, (12709/31250)⟩, ⟨267, true, (71007/500000)⟩, ⟨16, true, (25919/200000)⟩, ⟨569, true, (143787/1000000)⟩] ++ state26
theorem checked27 : replayWithCorners facts clauses state26 steps27 = some state27 := by
  decide +kernel

def steps28 : List Step := [⟨.polynomial 47, [78, 3], ⟨124, true, (713193/1000000)⟩⟩, ⟨.polynomial 48, [79, 3], ⟨249, true, (47353/62500)⟩⟩, ⟨.polynomial 51, [98, 96, 21], ⟨45, true, (187421/500000)⟩⟩, ⟨.polynomial 52, [99, 9, 34], ⟨14, true, (408449/1000000)⟩⟩, ⟨.polynomial 54, [98, 95, 22], ⟨57, true, (80989/250000)⟩⟩, ⟨.polynomial 55, [11, 96, 8], ⟨17, true, (167969/500000)⟩⟩, ⟨.polynomial 71, [97, 33, 8], ⟨79, true, (358039/1000000)⟩⟩, ⟨.polynomial 56, [19, 17, 88], ⟨123, true, (72407/200000)⟩⟩]
def state28 : List Endpoint := [⟨123, true, (72407/200000)⟩, ⟨79, true, (358039/1000000)⟩, ⟨17, true, (167969/500000)⟩, ⟨57, true, (80989/250000)⟩, ⟨14, true, (408449/1000000)⟩, ⟨45, true, (187421/500000)⟩, ⟨249, true, (47353/62500)⟩, ⟨124, true, (713193/1000000)⟩] ++ state27
theorem checked28 : replayWithCorners facts clauses state27 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.polynomial 57, [20, 95, 40], ⟨239, true, (2421/6250)⟩⟩, ⟨.polynomial 72, [98, 37, 31], ⟨245, true, (337453/1000000)⟩⟩, ⟨.polynomial 58, [99, 15, 88], ⟨246, true, (164007/500000)⟩⟩, ⟨.polynomial 73, [73, 100, 15], ⟨479, false, (376807/1000000)⟩⟩, ⟨.polynomial 61, [100, 99, 19], ⟨259, true, (329787/1000000)⟩⟩, ⟨.polynomial 62, [98, 34, 91], ⟨346, true, (293157/1000000)⟩⟩, ⟨.polynomial 74, [99, 43, 28], ⟨349, true, (213491/500000)⟩⟩, ⟨.polynomial 63, [97, 30, 89], ⟨358, true, (307903/1000000)⟩⟩]
def state29 : List Endpoint := [⟨358, true, (307903/1000000)⟩, ⟨349, true, (213491/500000)⟩, ⟨346, true, (293157/1000000)⟩, ⟨259, true, (329787/1000000)⟩, ⟨479, false, (376807/1000000)⟩, ⟨246, true, (164007/500000)⟩, ⟨245, true, (337453/1000000)⟩, ⟨239, true, (2421/6250)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def kept30 : List Endpoint := [⟨358, true, (307903/1000000)⟩, ⟨349, true, (213491/500000)⟩, ⟨346, true, (293157/1000000)⟩, ⟨259, true, (329787/1000000)⟩, ⟨479, false, (376807/1000000)⟩, ⟨246, true, (164007/500000)⟩, ⟨245, true, (337453/1000000)⟩, ⟨239, true, (2421/6250)⟩, ⟨123, true, (72407/200000)⟩, ⟨79, true, (358039/1000000)⟩, ⟨17, true, (167969/500000)⟩, ⟨57, true, (80989/250000)⟩, ⟨14, true, (408449/1000000)⟩, ⟨45, true, (187421/500000)⟩, ⟨249, true, (47353/62500)⟩, ⟨124, true, (713193/1000000)⟩, ⟨237, true, (30089/250000)⟩, ⟨157, true, (165921/1000000)⟩, ⟨679, true, (78899/500000)⟩, ⟨279, true, (12709/31250)⟩, ⟨267, true, (71007/500000)⟩, ⟨16, true, (25919/200000)⟩, ⟨146, false, (419771/1000000)⟩, ⟨246, false, (66567/125000)⟩, ⟨579, true, (35497/250000)⟩, ⟨469, true, (250959/1000000)⟩, ⟨169, true, (95781/1000000)⟩, ⟨248, true, (131919/1000000)⟩, ⟨34, true, (44989/125000)⟩, ⟨24, true, (182361/500000)⟩, ⟨156, true, (123209/1000000)⟩, ⟨149, true, (3289/31250)⟩, ⟨38, true, (117441/1000000)⟩, ⟨129, true, (100767/1000000)⟩, ⟨48, true, (308851/1000000)⟩, ⟨78, true, (122851/1000000)⟩, ⟨68, true, (67583/500000)⟩, ⟨568, false, (627687/1000000)⟩, ⟨346, false, (342443/500000)⟩, ⟨138, false, (69/100)⟩, ⟨349, false, (52059629949/63001000000)⟩, ⟨345, false, (141208199/251000000)⟩, ⟨289, false, (220/251)⟩, ⟨128, false, (52743206361/63001000000)⟩, ⟨259, false, (189/251)⟩, ⟨258, false, (2908323117/3465055000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨39, false, (2908323117/3465055000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨678, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨468, true, (279/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (109791801/251000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (109791801/251000000)⟩, ⟨269, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (2605761437727/5500000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked30 : references state29 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 20, 21, 22, 25, 27, 29, 33, 36, 39, 41, 42, 46, 49, 50, 51, 58, 61, 67, 68, 69, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117] = some kept30 := by decide +kernel

def steps30 : List Step := [⟨.polynomial 2, [85, 77, 84, 32, 54], ⟨28, true, (111019/1000000)⟩⟩, ⟨.polynomial 64, [30, 34, 84, 15, 48], ⟨29, true, (1529/12500)⟩⟩, ⟨.polynomial 5, [10, 29, 76, 17, 45], ⟨234, true, (68137/500000)⟩⟩, ⟨.polynomial 80, [0, 74, 10, 8, 49], ⟨236, true, (79711/500000)⟩⟩, ⟨.polynomial 75, [78, 18, 11, 31, 46], ⟨234, true, (13869/100000)⟩⟩, ⟨.polynomial 6, [20, 76, 10, 38, 51], ⟨126, true, (113383/1000000)⟩⟩, ⟨.polynomial 7, [14, 6, 80, 73, 45], ⟨235, true, (220509/1000000)⟩⟩, ⟨.polynomial 76, [20, 80, 86, 13, 63], ⟨457, true, (24001/250000)⟩⟩]
def state30 : List Endpoint := [⟨457, true, (24001/250000)⟩, ⟨235, true, (220509/1000000)⟩, ⟨126, true, (113383/1000000)⟩, ⟨234, true, (13869/100000)⟩, ⟨236, true, (79711/500000)⟩, ⟨234, true, (68137/500000)⟩, ⟨29, true, (1529/12500)⟩, ⟨28, true, (111019/1000000)⟩] ++ kept30
theorem checked30 : replayWithCorners facts clauses kept30 steps30 = some state30 := by
  decide +kernel

def steps31 : List Step := [⟨.polynomial 65, [81, 33, 22, 70, 31], ⟨479, true, (176139/1000000)⟩⟩, ⟨.polynomial 10, [92, 40, 85, 24, 60], ⟨129, true, (101083/1000000)⟩⟩, ⟨.polynomial 66, [80, 36, 75, 41, 32], ⟨139, true, (197/1600)⟩⟩, ⟨.polynomial 77, [90, 30, 20, 84, 15], ⟨27, true, (94371/500000)⟩⟩, ⟨.polynomial 14, [11, 12, 89, 86, 57], ⟨38, true, (117623/1000000)⟩⟩, ⟨.polynomial 78, [20, 76, 16, 14, 59], ⟨359, true, (40351/200000)⟩⟩, ⟨.polynomial 16, [28, 73, 4, 77, 58], ⟨149, true, (5303/50000)⟩⟩, ⟨.polynomial 17, [96, 88, 81, 44, 26, 10, 63], ⟨37, true, (178129/1000000)⟩⟩]
def state31 : List Endpoint := [⟨37, true, (178129/1000000)⟩, ⟨149, true, (5303/50000)⟩, ⟨359, true, (40351/200000)⟩, ⟨38, true, (117623/1000000)⟩, ⟨27, true, (94371/500000)⟩, ⟨139, true, (197/1600)⟩, ⟨129, true, (101083/1000000)⟩, ⟨479, true, (176139/1000000)⟩] ++ state30
theorem checked31 : replayWithCorners facts clauses state30 steps31 = some state31 := by
  decide +kernel

def steps32 : List Step := [⟨.polynomial 18, [83, 21, 46, 11, 81, 22, 63], ⟨356, true, (218997/1000000)⟩⟩, ⟨.polynomial 19, [84, 90, 34, 12, 83, 32, 65], ⟨137, true, (11777/62500)⟩⟩, ⟨.polynomial 20, [83, 32, 44, 13, 7, 23, 65], ⟨369, true, (141623/1000000)⟩⟩, ⟨.polynomial 68, [47, 90, 21, 17, 99, 26, 65], ⟨36, true, (601/5000)⟩⟩, ⟨.polynomial 21, [90, 91, 85, 34, 22, 10, 69], ⟨146, true, (93477/500000)⟩⟩, ⟨.polynomial 22, [88, 92, 86, 24, 4, 11, 70], ⟨156, true, (62077/500000)⟩⟩, ⟨.polynomial 29, [85, 38, 25, 91, 36, 88, 70], ⟨379, true, (162789/1000000)⟩⟩, ⟨.polynomial 30, [18, 47, 37, 89, 30, 15, 63], ⟨257, true, (30821/200000)⟩⟩]
def state32 : List Endpoint := [⟨257, true, (30821/200000)⟩, ⟨379, true, (162789/1000000)⟩, ⟨156, true, (62077/500000)⟩, ⟨146, true, (93477/500000)⟩, ⟨36, true, (601/5000)⟩, ⟨369, true, (141623/1000000)⟩, ⟨137, true, (11777/62500)⟩, ⟨356, true, (218997/1000000)⟩] ++ state31
theorem checked32 : replayWithCorners facts clauses state31 steps32 = some state32 := by
  decide +kernel

def steps33 : List Step := [⟨.polynomial 69, [53, 50, 36, 95, 107, 49, 71], ⟨69, true, (54911/500000)⟩⟩, ⟨.polynomial 32, [13, 104, 98], ⟨24, true, (187371/500000)⟩⟩, ⟨.polynomial 33, [10, 105, 95], ⟨34, true, (364129/1000000)⟩⟩, ⟨.polynomial 39, [23, 98, 8], ⟨239, true, (78809/200000)⟩⟩, ⟨.polynomial 40, [101, 4, 20], ⟨245, true, (343109/1000000)⟩⟩, ⟨.polynomial 79, [98, 95, 21], ⟨345, true, (70501/250000)⟩⟩, ⟨.polynomial 44, [99, 7, 21], ⟨349, true, (53991/125000)⟩⟩, ⟨.polynomial 46, [92, 54], ⟨248, true, (66881/500000)⟩⟩]
def state33 : List Endpoint := [⟨248, true, (66881/500000)⟩, ⟨349, true, (53991/125000)⟩, ⟨345, true, (70501/250000)⟩, ⟨245, true, (343109/1000000)⟩, ⟨239, true, (78809/200000)⟩, ⟨34, true, (364129/1000000)⟩, ⟨24, true, (187371/500000)⟩, ⟨69, true, (54911/500000)⟩] ++ state32
theorem checked33 : replayWithCorners facts clauses state32 steps33 = some state33 := by
  decide +kernel

def steps34 : List Step := [⟨.barycentric ⟨(0,2,4), 7, 4,5, false⟩, [88, 105, 111, 20, 45, 3], ⟨457, true, (96767/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 3,7, false⟩, [88, 105, 111, 115, 17, 49, 99], ⟨367, true, (108161/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [88, 17, 112, 14, 110, 23, 93], ⟨169, true, (24049/250000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,5, false⟩, [88, 100, 56, 15, 48, 5, 99], ⟨456, true, (47511/250000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 5,7, true⟩, [88, 17, 11, 16, 47, 102, 60], ⟨567, true, (27797/200000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,9, false⟩, [87, 102, 31, 33, 51, 6, 22], ⟨469, true, (126929/500000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 5,9, false⟩, [88, 103, 32, 34, 41, 24, 97], ⟨569, true, (145049/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 3,8, false⟩, [87, 6, 15, 112, 113, 107, 39], ⟨378, true, (24393/200000)⟩⟩]
def state34 : List Endpoint := [⟨378, true, (24393/200000)⟩, ⟨569, true, (145049/1000000)⟩, ⟨469, true, (126929/500000)⟩, ⟨567, true, (27797/200000)⟩, ⟨456, true, (47511/250000)⟩, ⟨169, true, (24049/250000)⟩, ⟨367, true, (108161/1000000)⟩, ⟨457, true, (96767/1000000)⟩] ++ state33
theorem checked34 : replayWithCorners facts clauses state33 steps34 = some state34 := by
  decide +kernel

def kept35 : List Endpoint := [⟨378, true, (24393/200000)⟩, ⟨569, true, (145049/1000000)⟩, ⟨469, true, (126929/500000)⟩, ⟨567, true, (27797/200000)⟩, ⟨456, true, (47511/250000)⟩, ⟨169, true, (24049/250000)⟩, ⟨367, true, (108161/1000000)⟩, ⟨457, true, (96767/1000000)⟩, ⟨248, true, (66881/500000)⟩, ⟨239, true, (78809/200000)⟩, ⟨34, true, (364129/1000000)⟩, ⟨24, true, (187371/500000)⟩, ⟨69, true, (54911/500000)⟩, ⟨257, true, (30821/200000)⟩, ⟨379, true, (162789/1000000)⟩, ⟨156, true, (62077/500000)⟩, ⟨146, true, (93477/500000)⟩, ⟨369, true, (141623/1000000)⟩, ⟨137, true, (11777/62500)⟩, ⟨149, true, (5303/50000)⟩, ⟨38, true, (117623/1000000)⟩, ⟨129, true, (101083/1000000)⟩, ⟨235, true, (220509/1000000)⟩, ⟨234, true, (13869/100000)⟩, ⟨259, true, (329787/1000000)⟩, ⟨246, true, (164007/500000)⟩, ⟨17, true, (167969/500000)⟩, ⟨249, true, (47353/62500)⟩, ⟨124, true, (713193/1000000)⟩, ⟨679, true, (78899/500000)⟩, ⟨279, true, (12709/31250)⟩, ⟨267, true, (71007/500000)⟩, ⟨246, false, (66567/125000)⟩, ⟨48, true, (308851/1000000)⟩, ⟨78, true, (122851/1000000)⟩, ⟨68, true, (67583/500000)⟩, ⟨568, false, (627687/1000000)⟩, ⟨346, false, (342443/500000)⟩, ⟨138, false, (69/100)⟩, ⟨349, false, (52059629949/63001000000)⟩, ⟨345, false, (141208199/251000000)⟩, ⟨289, false, (220/251)⟩, ⟨259, false, (189/251)⟩, ⟨258, false, (2908323117/3465055000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨39, false, (2908323117/3465055000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨678, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨468, true, (279/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (109791801/251000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (2605761437727/5500000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked35 : references state34 [0, 1, 2, 3, 4, 5, 6, 7, 8, 12, 13, 14, 15, 16, 17, 18, 19, 21, 22, 25, 27, 30, 33, 35, 43, 45, 50, 54, 55, 58, 59, 60, 63, 74, 75, 76, 77, 78, 79, 80, 81, 82, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125] = some kept35 := by decide +kernel

def steps35 : List Step := [⟨.barycentric ⟨(2,4,6), 7, 4,1, false⟩, [32, 60, 31, 70, 28, 16], ⟨147, true, (78599/500000)⟩⟩, ⟨.barycentric ⟨(2,4,6), 7, 4,9, false⟩, [33, 61, 32, 71, 28, 3], ⟨479, true, (35329/200000)⟩⟩, ⟨.barycentric ⟨(2,4,6), 7, 5,9, false⟩, [34, 62, 33, 72, 26, 63, 3], ⟨579, true, (143441/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 2,3, false⟩, [47, 5, 71, 28, 26, 12], ⟨236, true, (8109/50000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 2,4, true⟩, [48, 6, 72, 29, 48], ⟨246, false, (529637/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 2,1, true⟩, [49, 7, 73, 30, 33, 26], ⟨126, true, (113501/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 4,1, true⟩, [50, 8, 74, 31, 51, 25], ⟨146, false, (415789/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 2,9, false⟩, [51, 5, 37, 77, 51], ⟨279, false, (12137/20000)⟩⟩]
def state35 : List Endpoint := [⟨279, false, (12137/20000)⟩, ⟨146, false, (415789/1000000)⟩, ⟨126, true, (113501/1000000)⟩, ⟨246, false, (529637/1000000)⟩, ⟨236, true, (8109/50000)⟩, ⟨579, true, (143441/1000000)⟩, ⟨479, true, (35329/200000)⟩, ⟨147, true, (78599/500000)⟩] ++ kept35
theorem checked35 : replayWithCorners facts clauses kept35 steps35 = some state35 := by
  decide +kernel

def steps36 : List Step := [⟨.barycentric ⟨(2,7,9), 6, 0,1, true⟩, [0, 37, 76, 39, 88, 34, 81], ⟨16, true, (13023/100000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,6, true⟩, [49, 16, 73, 76, 5, 34, 78], ⟨267, true, (143749/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,9, true⟩, [50, 17, 74, 77, 19, 37, 34], ⟨279, true, (411569/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 1,6, false⟩, [51, 18, 75, 78, 74, 27, 26], ⟨167, true, (113681/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 6,9, true⟩, [52, 19, 76, 79, 29, 14, 13], ⟨679, true, (80371/500000)⟩⟩, ⟨.barycentric ⟨(3,4,6), 7, 5,1, false⟩, [50, 73, 19, 80, 78, 75, 28], ⟨157, true, (166219/1000000)⟩⟩, ⟨.barycentric ⟨(5,6,8), 7, 2,3, false⟩, [50, 69, 70, 17, 36, 10, 85], ⟨237, true, (61071/500000)⟩⟩, ⟨.polynomial 47, [75, 3], ⟨124, true, (713531/1000000)⟩⟩]
def state36 : List Endpoint := [⟨124, true, (713531/1000000)⟩, ⟨237, true, (61071/500000)⟩, ⟨157, true, (166219/1000000)⟩, ⟨679, true, (80371/500000)⟩, ⟨167, true, (113681/1000000)⟩, ⟨279, true, (411569/1000000)⟩, ⟨267, true, (143749/1000000)⟩, ⟨16, true, (13023/100000)⟩] ++ state35
theorem checked36 : replayWithCorners facts clauses state35 steps36 = some state36 := by
  decide +kernel

def steps37 : List Step := [⟨.polynomial 48, [76, 3], ⟨249, true, (47537/62500)⟩⟩, ⟨.polynomial 51, [94, 92, 21], ⟨45, true, (94011/250000)⟩⟩, ⟨.polynomial 52, [95, 9, 34], ⟨14, true, (51273/125000)⟩⟩, ⟨.polynomial 54, [94, 91, 22], ⟨57, true, (64997/200000)⟩⟩, ⟨.polynomial 55, [11, 92, 8], ⟨17, true, (336911/1000000)⟩⟩, ⟨.polynomial 71, [93, 33, 8], ⟨79, true, (90891/250000)⟩⟩, ⟨.polynomial 56, [18, 16, 85], ⟨123, true, (368681/1000000)⟩⟩, ⟨.polynomial 57, [19, 91, 40], ⟨239, true, (396803/1000000)⟩⟩]
def state37 : List Endpoint := [⟨239, true, (396803/1000000)⟩, ⟨123, true, (368681/1000000)⟩, ⟨79, true, (90891/250000)⟩, ⟨17, true, (336911/1000000)⟩, ⟨57, true, (64997/200000)⟩, ⟨14, true, (51273/125000)⟩, ⟨45, true, (94011/250000)⟩, ⟨249, true, (47537/62500)⟩] ++ state36
theorem checked37 : replayWithCorners facts clauses state36 steps37 = some state37 := by
  decide +kernel

def steps38 : List Step := [⟨.polynomial 72, [94, 37, 31], ⟨245, true, (5373/15625)⟩⟩, ⟨.polynomial 58, [95, 15, 85], ⟨246, true, (329749/1000000)⟩⟩, ⟨.polynomial 73, [70, 96, 15], ⟨479, false, (185963/500000)⟩⟩, ⟨.polynomial 61, [96, 95, 28], ⟨259, true, (331049/1000000)⟩⟩, ⟨.polynomial 81, [95, 46, 27], ⟨134, true, (43863/100000)⟩⟩, ⟨.polynomial 62, [96, 35, 89], ⟨346, true, (294161/1000000)⟩⟩, ⟨.polynomial 74, [97, 44, 28], ⟨349, true, (216217/500000)⟩⟩, ⟨.polynomial 63, [95, 31, 87], ⟨358, true, (61593/200000)⟩⟩]
def state38 : List Endpoint := [⟨358, true, (61593/200000)⟩, ⟨349, true, (216217/500000)⟩, ⟨346, true, (294161/1000000)⟩, ⟨134, true, (43863/100000)⟩, ⟨259, true, (331049/1000000)⟩, ⟨479, false, (185963/500000)⟩, ⟨246, true, (329749/1000000)⟩, ⟨245, true, (5373/15625)⟩] ++ state37
theorem checked38 : replayWithCorners facts clauses state37 steps38 = some state38 := by
  decide +kernel

def steps39 : List Step := [⟨.polynomial 2, [114, 106, 113, 52, 84], ⟨28, true, (111077/1000000)⟩⟩, ⟨.polynomial 64, [44, 54, 113, 16, 78], ⟨29, true, (123919/1000000)⟩⟩, ⟨.polynomial 80, [57, 102, 10, 8, 78], ⟨236, true, (81999/500000)⟩⟩, ⟨.polynomial 75, [106, 18, 11, 43, 76], ⟨234, true, (70629/500000)⟩⟩, ⟨.polynomial 6, [20, 104, 10, 57, 80], ⟨126, true, (113737/1000000)⟩⟩, ⟨.polynomial 7, [14, 5, 108, 102, 75], ⟨235, true, (55877/250000)⟩⟩, ⟨.polynomial 76, [20, 108, 114, 13, 92], ⟨457, true, (12129/125000)⟩⟩, ⟨.polynomial 65, [109, 41, 22, 99, 34], ⟨479, true, (178129/1000000)⟩⟩]
def state39 : List Endpoint := [⟨479, true, (178129/1000000)⟩, ⟨457, true, (12129/125000)⟩, ⟨235, true, (55877/250000)⟩, ⟨126, true, (113737/1000000)⟩, ⟨234, true, (70629/500000)⟩, ⟨236, true, (81999/500000)⟩, ⟨29, true, (123919/1000000)⟩, ⟨28, true, (111077/1000000)⟩] ++ state38
theorem checked39 : replayWithCorners facts clauses state38 steps39 = some state39 := by
  decide +kernel

def kept40 : List Endpoint := [⟨479, true, (178129/1000000)⟩, ⟨457, true, (12129/125000)⟩, ⟨235, true, (55877/250000)⟩, ⟨126, true, (113737/1000000)⟩, ⟨234, true, (70629/500000)⟩, ⟨236, true, (81999/500000)⟩, ⟨29, true, (123919/1000000)⟩, ⟨28, true, (111077/1000000)⟩, ⟨358, true, (61593/200000)⟩, ⟨349, true, (216217/500000)⟩, ⟨346, true, (294161/1000000)⟩, ⟨134, true, (43863/100000)⟩, ⟨259, true, (331049/1000000)⟩, ⟨479, false, (185963/500000)⟩, ⟨246, true, (329749/1000000)⟩, ⟨245, true, (5373/15625)⟩, ⟨239, true, (396803/1000000)⟩, ⟨79, true, (90891/250000)⟩, ⟨17, true, (336911/1000000)⟩, ⟨57, true, (64997/200000)⟩, ⟨14, true, (51273/125000)⟩, ⟨45, true, (94011/250000)⟩, ⟨249, true, (47537/62500)⟩, ⟨124, true, (713531/1000000)⟩, ⟨237, true, (61071/500000)⟩, ⟨157, true, (166219/1000000)⟩, ⟨679, true, (80371/500000)⟩, ⟨279, true, (411569/1000000)⟩, ⟨267, true, (143749/1000000)⟩, ⟨16, true, (13023/100000)⟩, ⟨146, false, (415789/1000000)⟩, ⟨246, false, (529637/1000000)⟩, ⟨579, true, (143441/1000000)⟩, ⟨469, true, (126929/500000)⟩, ⟨169, true, (24049/250000)⟩, ⟨34, true, (364129/1000000)⟩, ⟨24, true, (187371/500000)⟩, ⟨156, true, (62077/500000)⟩, ⟨149, true, (5303/50000)⟩, ⟨48, true, (308851/1000000)⟩, ⟨78, true, (122851/1000000)⟩, ⟨68, true, (67583/500000)⟩, ⟨568, false, (627687/1000000)⟩, ⟨346, false, (342443/500000)⟩, ⟨138, false, (69/100)⟩, ⟨349, false, (52059629949/63001000000)⟩, ⟨345, false, (141208199/251000000)⟩, ⟨289, false, (220/251)⟩, ⟨259, false, (189/251)⟩, ⟨258, false, (2908323117/3465055000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨39, false, (2908323117/3465055000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨678, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨468, true, (279/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (109791801/251000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (2605761437727/5500000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked40 : references state39 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 29, 30, 31, 33, 35, 37, 42, 45, 50, 51, 55, 59, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122] = some kept40 := by decide +kernel

def steps40 : List Step := [⟨.polynomial 10, [86, 38, 79, 23, 55], ⟨129, true, (4049/40000)⟩⟩, ⟨.polynomial 66, [12, 35, 70, 39, 31], ⟨139, true, (125203/1000000)⟩⟩, ⟨.polynomial 77, [84, 29, 19, 78, 15], ⟨27, true, (193821/1000000)⟩⟩, ⟨.polynomial 14, [10, 11, 83, 80, 52], ⟨38, true, (117653/1000000)⟩⟩, ⟨.polynomial 78, [20, 71, 16, 13, 54], ⟨359, true, (205431/1000000)⟩⟩, ⟨.polynomial 16, [27, 68, 4, 72, 53], ⟨149, true, (106441/1000000)⟩⟩, ⟨.polynomial 17, [90, 82, 76, 42, 25, 10, 58], ⟨37, true, (5653/31250)⟩⟩, ⟨.polynomial 18, [78, 21, 44, 11, 76, 22, 58], ⟨356, true, (221057/1000000)⟩⟩]
def state40 : List Endpoint := [⟨356, true, (221057/1000000)⟩, ⟨37, true, (5653/31250)⟩, ⟨149, true, (106441/1000000)⟩, ⟨359, true, (205431/1000000)⟩, ⟨38, true, (117653/1000000)⟩, ⟨27, true, (193821/1000000)⟩, ⟨139, true, (125203/1000000)⟩, ⟨129, true, (4049/40000)⟩] ++ kept40
theorem checked40 : replayWithCorners facts clauses kept40 steps40 = some state40 := by
  decide +kernel

def steps41 : List Step := [⟨.polynomial 19, [79, 84, 33, 12, 78, 31, 60], ⟨137, true, (47289/250000)⟩⟩, ⟨.polynomial 20, [78, 31, 43, 13, 7, 23, 60], ⟨369, true, (35827/250000)⟩⟩, ⟨.polynomial 68, [45, 84, 20, 16, 93, 26, 60], ⟨36, true, (61163/500000)⟩⟩, ⟨.polynomial 21, [22, 85, 80, 33, 21, 10, 64], ⟨146, true, (187657/1000000)⟩⟩, ⟨.polynomial 22, [83, 86, 81, 24, 4, 11, 65], ⟨156, true, (31157/250000)⟩⟩, ⟨.polynomial 29, [80, 37, 25, 86, 35, 83, 65], ⟨379, true, (40899/250000)⟩⟩, ⟨.polynomial 30, [18, 46, 36, 84, 30, 15, 59], ⟨257, true, (39179/250000)⟩⟩, ⟨.polynomial 69, [51, 49, 35, 89, 101, 48, 66], ⟨69, true, (55793/500000)⟩⟩]
def state41 : List Endpoint := [⟨69, true, (55793/500000)⟩, ⟨257, true, (39179/250000)⟩, ⟨379, true, (40899/250000)⟩, ⟨156, true, (31157/250000)⟩, ⟨146, true, (187657/1000000)⟩, ⟨36, true, (61163/500000)⟩, ⟨369, true, (35827/250000)⟩, ⟨137, true, (47289/250000)⟩] ++ state40
theorem checked41 : replayWithCorners facts clauses state40 steps41 = some state41 := by
  decide +kernel

def steps42 : List Step := [⟨.polynomial 32, [13, 98, 92], ⟨24, true, (379821/1000000)⟩⟩, ⟨.polynomial 33, [10, 99, 90], ⟨34, true, (22931/62500)⟩⟩, ⟨.polynomial 39, [23, 92, 8], ⟨239, true, (200153/500000)⟩⟩, ⟨.polynomial 40, [95, 4, 20], ⟨245, true, (86687/250000)⟩⟩, ⟨.polynomial 79, [93, 90, 21], ⟨345, true, (35379/125000)⟩⟩, ⟨.polynomial 44, [94, 7, 21], ⟨349, true, (17389/40000)⟩⟩, ⟨.polynomial 46, [87, 53], ⟨248, true, (134553/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 7, 4,5, false⟩, [83, 99, 105, 20, 44, 3], ⟨457, true, (97419/1000000)⟩⟩]
def state42 : List Endpoint := [⟨457, true, (97419/1000000)⟩, ⟨248, true, (134553/1000000)⟩, ⟨349, true, (17389/40000)⟩, ⟨345, true, (35379/125000)⟩, ⟨245, true, (86687/250000)⟩, ⟨239, true, (200153/500000)⟩, ⟨34, true, (22931/62500)⟩, ⟨24, true, (379821/1000000)⟩] ++ state41
theorem checked42 : replayWithCorners facts clauses state41 steps42 = some state42 := by
  decide +kernel

def steps43 : List Step := [⟨.barycentric ⟨(0,2,5), 6, 3,7, false⟩, [83, 99, 105, 109, 17, 48, 94], ⟨367, true, (54387/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [83, 17, 106, 14, 104, 23, 88], ⟨169, true, (3013/31250)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,5, false⟩, [83, 95, 55, 15, 47, 5, 94], ⟨456, true, (190569/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 5,7, true⟩, [83, 17, 11, 16, 46, 97, 59], ⟨567, true, (3499/25000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,9, false⟩, [82, 97, 31, 33, 50, 6, 22], ⟨469, true, (255191/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 5,9, false⟩, [83, 98, 32, 34, 41, 24, 92], ⟨569, true, (145919/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 3,8, false⟩, [82, 6, 15, 106, 107, 102, 38], ⟨378, true, (121973/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,6), 7, 4,1, false⟩, [62, 97, 59, 107, 54, 19], ⟨147, true, (158241/1000000)⟩⟩]
def state43 : List Endpoint := [⟨147, true, (158241/1000000)⟩, ⟨378, true, (121973/1000000)⟩, ⟨569, true, (145919/1000000)⟩, ⟨469, true, (255191/1000000)⟩, ⟨567, true, (3499/25000)⟩, ⟨456, true, (190569/1000000)⟩, ⟨169, true, (3013/31250)⟩, ⟨367, true, (54387/500000)⟩] ++ state42
theorem checked43 : replayWithCorners facts clauses state42 steps43 = some state43 := by
  decide +kernel

def kept44 : List Endpoint := [⟨147, true, (158241/1000000)⟩, ⟨378, true, (121973/1000000)⟩, ⟨569, true, (145919/1000000)⟩, ⟨469, true, (255191/1000000)⟩, ⟨567, true, (3499/25000)⟩, ⟨456, true, (190569/1000000)⟩, ⟨169, true, (3013/31250)⟩, ⟨367, true, (54387/500000)⟩, ⟨457, true, (97419/1000000)⟩, ⟨248, true, (134553/1000000)⟩, ⟨239, true, (200153/500000)⟩, ⟨34, true, (22931/62500)⟩, ⟨24, true, (379821/1000000)⟩, ⟨69, true, (55793/500000)⟩, ⟨257, true, (39179/250000)⟩, ⟨379, true, (40899/250000)⟩, ⟨156, true, (31157/250000)⟩, ⟨146, true, (187657/1000000)⟩, ⟨369, true, (35827/250000)⟩, ⟨137, true, (47289/250000)⟩, ⟨149, true, (106441/1000000)⟩, ⟨38, true, (117653/1000000)⟩, ⟨129, true, (4049/40000)⟩, ⟨235, true, (55877/250000)⟩, ⟨234, true, (70629/500000)⟩, ⟨259, true, (331049/1000000)⟩, ⟨246, true, (329749/1000000)⟩, ⟨17, true, (336911/1000000)⟩, ⟨249, true, (47537/62500)⟩, ⟨124, true, (713531/1000000)⟩, ⟨679, true, (80371/500000)⟩, ⟨279, true, (411569/1000000)⟩, ⟨267, true, (143749/1000000)⟩, ⟨246, false, (529637/1000000)⟩, ⟨48, true, (308851/1000000)⟩, ⟨78, true, (122851/1000000)⟩, ⟨68, true, (67583/500000)⟩, ⟨568, false, (627687/1000000)⟩, ⟨346, false, (342443/500000)⟩, ⟨138, false, (69/100)⟩, ⟨349, false, (52059629949/63001000000)⟩, ⟨345, false, (141208199/251000000)⟩, ⟨289, false, (220/251)⟩, ⟨259, false, (189/251)⟩, ⟨258, false, (2908323117/3465055000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨39, false, (2908323117/3465055000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨678, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨468, true, (279/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (109791801/251000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (2605761437727/5500000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked44 : references state43 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 13, 14, 15, 16, 17, 18, 19, 20, 22, 23, 26, 28, 31, 34, 36, 44, 46, 50, 54, 55, 58, 59, 60, 63, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120] = some kept44 := by decide +kernel

def steps44 : List Step := [⟨.barycentric ⟨(2,4,6), 7, 4,9, false⟩, [33, 61, 32, 71, 28, 3], ⟨479, true, (178363/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,6), 7, 5,9, false⟩, [34, 62, 33, 72, 26, 63, 3], ⟨579, true, (144091/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 2,3, false⟩, [47, 5, 71, 28, 26, 12], ⟨236, true, (41397/250000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 2,4, true⟩, [48, 6, 72, 29, 48], ⟨246, false, (33019/62500)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 2,1, true⟩, [49, 7, 73, 30, 33, 26], ⟨126, true, (113791/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 4,1, true⟩, [50, 8, 74, 31, 51, 25], ⟨146, false, (413701/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 2,9, false⟩, [51, 5, 37, 77, 51], ⟨279, false, (151283/250000)⟩⟩, ⟨.barycentric ⟨(2,7,9), 6, 0,1, true⟩, [0, 37, 76, 39, 88, 34, 81], ⟨16, true, (26097/200000)⟩⟩]
def state44 : List Endpoint := [⟨16, true, (26097/200000)⟩, ⟨279, false, (151283/250000)⟩, ⟨146, false, (413701/1000000)⟩, ⟨126, true, (113791/1000000)⟩, ⟨246, false, (33019/62500)⟩, ⟨236, true, (41397/250000)⟩, ⟨579, true, (144091/1000000)⟩, ⟨479, true, (178363/1000000)⟩] ++ kept44
theorem checked44 : replayWithCorners facts clauses kept44 steps44 = some state44 := by
  decide +kernel

def steps45 : List Step := [⟨.barycentric ⟨(3,4,5), 7, 2,6, true⟩, [49, 16, 73, 76, 5, 34, 78], ⟨267, true, (72353/500000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,9, true⟩, [50, 17, 74, 77, 19, 37, 34], ⟨279, true, (414049/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 1,6, false⟩, [51, 18, 75, 78, 74, 27, 26], ⟨167, true, (28469/250000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 6,9, true⟩, [52, 19, 76, 79, 29, 14, 13], ⟨679, true, (81117/500000)⟩⟩, ⟨.barycentric ⟨(3,4,6), 7, 5,1, false⟩, [50, 73, 19, 80, 78, 75, 28], ⟨157, true, (41571/250000)⟩⟩, ⟨.barycentric ⟨(5,6,8), 7, 2,3, false⟩, [50, 69, 70, 17, 36, 10, 85], ⟨237, true, (123091/1000000)⟩⟩, ⟨.polynomial 47, [75, 3], ⟨124, true, (356863/500000)⟩⟩, ⟨.polynomial 48, [76, 3], ⟨249, true, (190521/250000)⟩⟩]
def state45 : List Endpoint := [⟨249, true, (190521/250000)⟩, ⟨124, true, (356863/500000)⟩, ⟨237, true, (123091/1000000)⟩, ⟨157, true, (41571/250000)⟩, ⟨679, true, (81117/500000)⟩, ⟨167, true, (28469/250000)⟩, ⟨279, true, (414049/1000000)⟩, ⟨267, true, (72353/500000)⟩] ++ state44
theorem checked45 : replayWithCorners facts clauses state44 steps45 = some state45 := by
  decide +kernel

def steps46 : List Step := [⟨.polynomial 51, [94, 92, 21], ⟨45, true, (376569/1000000)⟩⟩, ⟨.polynomial 52, [95, 9, 34], ⟨14, true, (205571/500000)⟩⟩, ⟨.polynomial 54, [94, 91, 22], ⟨57, true, (8149/25000)⟩⟩, ⟨.polynomial 55, [11, 92, 8], ⟨17, true, (337361/1000000)⟩⟩, ⟨.polynomial 71, [93, 33, 8], ⟨79, true, (18341/50000)⟩⟩, ⟨.polynomial 56, [18, 16, 85], ⟨123, true, (372379/1000000)⟩⟩, ⟨.polynomial 57, [19, 91, 40], ⟨239, true, (50237/125000)⟩⟩, ⟨.polynomial 72, [94, 37, 31], ⟨245, true, (69427/200000)⟩⟩]
def state46 : List Endpoint := [⟨245, true, (69427/200000)⟩, ⟨239, true, (50237/125000)⟩, ⟨123, true, (372379/1000000)⟩, ⟨79, true, (18341/50000)⟩, ⟨17, true, (337361/1000000)⟩, ⟨57, true, (8149/25000)⟩, ⟨14, true, (205571/500000)⟩, ⟨45, true, (376569/1000000)⟩] ++ state45
theorem checked46 : replayWithCorners facts clauses state45 steps46 = some state46 := by
  decide +kernel

def steps47 : List Step := [⟨.polynomial 58, [95, 15, 85], ⟨246, true, (165353/500000)⟩⟩, ⟨.polynomial 73, [70, 96, 15], ⟨479, false, (184723/500000)⟩⟩, ⟨.polynomial 61, [96, 95, 28], ⟨259, true, (331919/1000000)⟩⟩, ⟨.polynomial 81, [95, 46, 27], ⟨134, true, (440397/1000000)⟩⟩, ⟨.polynomial 62, [96, 35, 89], ⟨346, true, (147387/500000)⟩⟩, ⟨.polynomial 74, [97, 44, 28], ⟨349, true, (434959/1000000)⟩⟩, ⟨.polynomial 63, [95, 31, 87], ⟨358, true, (307973/1000000)⟩⟩, ⟨.polynomial 2, [114, 106, 113, 52, 84], ⟨28, true, (111087/1000000)⟩⟩]
def state47 : List Endpoint := [⟨28, true, (111087/1000000)⟩, ⟨358, true, (307973/1000000)⟩, ⟨349, true, (434959/1000000)⟩, ⟨346, true, (147387/500000)⟩, ⟨134, true, (440397/1000000)⟩, ⟨259, true, (331919/1000000)⟩, ⟨479, false, (184723/500000)⟩, ⟨246, true, (165353/500000)⟩] ++ state46
theorem checked47 : replayWithCorners facts clauses state46 steps47 = some state47 := by
  decide +kernel

def steps48 : List Step := [⟨.polynomial 64, [44, 54, 113, 16, 78], ⟨29, true, (4989/40000)⟩⟩, ⟨.polynomial 80, [57, 102, 10, 8, 78], ⟨236, true, (1333/8000)⟩⟩, ⟨.polynomial 75, [106, 18, 11, 43, 76], ⟨234, true, (35639/250000)⟩⟩, ⟨.polynomial 6, [20, 104, 10, 57, 80], ⟨126, true, (56961/500000)⟩⟩, ⟨.polynomial 7, [14, 5, 108, 102, 75], ⟨235, true, (225163/1000000)⟩⟩, ⟨.polynomial 76, [20, 108, 114, 13, 92], ⟨457, true, (48771/500000)⟩⟩, ⟨.polynomial 65, [109, 41, 22, 99, 34], ⟨479, true, (44769/250000)⟩⟩, ⟨.polynomial 10, [120, 59, 113, 24, 89], ⟨129, true, (101297/1000000)⟩⟩]
def state48 : List Endpoint := [⟨129, true, (101297/1000000)⟩, ⟨479, true, (44769/250000)⟩, ⟨457, true, (48771/500000)⟩, ⟨235, true, (225163/1000000)⟩, ⟨126, true, (56961/500000)⟩, ⟨234, true, (35639/250000)⟩, ⟨236, true, (1333/8000)⟩, ⟨29, true, (4989/40000)⟩] ++ state47
theorem checked48 : replayWithCorners facts clauses state47 steps48 = some state48 := by
  decide +kernel

def kept49 : List Endpoint := [⟨129, true, (101297/1000000)⟩, ⟨479, true, (44769/250000)⟩, ⟨457, true, (48771/500000)⟩, ⟨235, true, (225163/1000000)⟩, ⟨126, true, (56961/500000)⟩, ⟨234, true, (35639/250000)⟩, ⟨236, true, (1333/8000)⟩, ⟨29, true, (4989/40000)⟩, ⟨28, true, (111087/1000000)⟩, ⟨358, true, (307973/1000000)⟩, ⟨349, true, (434959/1000000)⟩, ⟨346, true, (147387/500000)⟩, ⟨134, true, (440397/1000000)⟩, ⟨259, true, (331919/1000000)⟩, ⟨479, false, (184723/500000)⟩, ⟨246, true, (165353/500000)⟩, ⟨245, true, (69427/200000)⟩, ⟨239, true, (50237/125000)⟩, ⟨79, true, (18341/50000)⟩, ⟨17, true, (337361/1000000)⟩, ⟨57, true, (8149/25000)⟩, ⟨14, true, (205571/500000)⟩, ⟨45, true, (376569/1000000)⟩, ⟨249, true, (190521/250000)⟩, ⟨124, true, (356863/500000)⟩, ⟨237, true, (123091/1000000)⟩, ⟨157, true, (41571/250000)⟩, ⟨679, true, (81117/500000)⟩, ⟨279, true, (414049/1000000)⟩, ⟨16, true, (26097/200000)⟩, ⟨146, false, (413701/1000000)⟩, ⟨246, false, (33019/62500)⟩, ⟨579, true, (144091/1000000)⟩, ⟨469, true, (255191/1000000)⟩, ⟨169, true, (3013/31250)⟩, ⟨34, true, (22931/62500)⟩, ⟨24, true, (379821/1000000)⟩, ⟨156, true, (31157/250000)⟩, ⟨149, true, (106441/1000000)⟩, ⟨48, true, (308851/1000000)⟩, ⟨78, true, (122851/1000000)⟩, ⟨68, true, (67583/500000)⟩, ⟨568, false, (627687/1000000)⟩, ⟨346, false, (342443/500000)⟩, ⟨138, false, (69/100)⟩, ⟨349, false, (52059629949/63001000000)⟩, ⟨345, false, (141208199/251000000)⟩, ⟨289, false, (220/251)⟩, ⟨259, false, (189/251)⟩, ⟨258, false, (2908323117/3465055000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨39, false, (2908323117/3465055000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨678, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨468, true, (279/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (109791801/251000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (2605761437727/5500000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked49 : references state48 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 30, 32, 34, 36, 38, 43, 46, 51, 52, 56, 60, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123] = some kept49 := by decide +kernel

def steps49 : List Step := [⟨.polynomial 66, [12, 34, 69, 38, 30], ⟨139, true, (25313/200000)⟩⟩, ⟨.polynomial 77, [83, 29, 19, 77, 15], ⟨27, true, (98283/500000)⟩⟩, ⟨.polynomial 82, [78, 29, 30, 68, 16], ⟨267, true, (72533/500000)⟩⟩, ⟨.polynomial 14, [11, 12, 83, 80, 52], ⟨38, true, (117657/1000000)⟩⟩, ⟨.polynomial 78, [21, 71, 17, 14, 54], ⟨359, true, (207357/1000000)⟩⟩, ⟨.polynomial 16, [28, 68, 5, 72, 53], ⟨149, true, (53317/500000)⟩⟩, ⟨.polynomial 17, [90, 82, 76, 42, 26, 11, 58], ⟨37, true, (91197/500000)⟩⟩, ⟨.polynomial 18, [78, 22, 44, 12, 76, 23, 58], ⟨356, true, (111071/500000)⟩⟩]
def state49 : List Endpoint := [⟨356, true, (111071/500000)⟩, ⟨37, true, (91197/500000)⟩, ⟨149, true, (53317/500000)⟩, ⟨359, true, (207357/1000000)⟩, ⟨38, true, (117657/1000000)⟩, ⟨267, true, (72533/500000)⟩, ⟨27, true, (98283/500000)⟩, ⟨139, true, (25313/200000)⟩] ++ kept49
theorem checked49 : replayWithCorners facts clauses kept49 steps49 = some state49 := by
  decide +kernel

def steps50 : List Step := [⟨.polynomial 19, [79, 84, 34, 13, 78, 32, 60], ⟨137, true, (47377/250000)⟩⟩, ⟨.polynomial 20, [78, 32, 43, 14, 8, 24, 60], ⟨369, true, (28859/200000)⟩⟩, ⟨.polynomial 68, [45, 84, 21, 17, 93, 27, 60], ⟨36, true, (61759/500000)⟩⟩, ⟨.polynomial 21, [23, 85, 80, 34, 22, 11, 64], ⟨146, true, (18817/100000)⟩⟩, ⟨.polynomial 22, [83, 86, 81, 25, 4, 12, 65], ⟨156, true, (124903/1000000)⟩⟩, ⟨.polynomial 29, [80, 38, 26, 86, 36, 83, 65], ⟨379, true, (164043/1000000)⟩⟩, ⟨.polynomial 30, [19, 46, 37, 84, 31, 16, 59], ⟨257, true, (39517/250000)⟩⟩, ⟨.polynomial 69, [51, 49, 36, 89, 101, 48, 66], ⟨69, true, (112481/1000000)⟩⟩]
def state50 : List Endpoint := [⟨69, true, (112481/1000000)⟩, ⟨257, true, (39517/250000)⟩, ⟨379, true, (164043/1000000)⟩, ⟨156, true, (124903/1000000)⟩, ⟨146, true, (18817/100000)⟩, ⟨36, true, (61759/500000)⟩, ⟨369, true, (28859/200000)⟩, ⟨137, true, (47377/250000)⟩] ++ state49
theorem checked50 : replayWithCorners facts clauses state49 steps50 = some state50 := by
  decide +kernel

def steps51 : List Step := [⟨.polynomial 32, [14, 98, 92], ⟨24, true, (191283/500000)⟩⟩, ⟨.polynomial 33, [10, 99, 90], ⟨34, true, (184197/500000)⟩⟩, ⟨.polynomial 39, [24, 92, 8], ⟨239, true, (5049/12500)⟩⟩, ⟨.polynomial 40, [95, 4, 21], ⟨245, true, (34861/100000)⟩⟩, ⟨.polynomial 41, [96, 17, 86], ⟨246, true, (165533/500000)⟩⟩, ⟨.polynomial 79, [94, 91, 23], ⟨345, true, (141771/500000)⟩⟩, ⟨.polynomial 44, [95, 8, 23], ⟨349, true, (436119/1000000)⟩⟩, ⟨.polynomial 46, [88, 54], ⟨248, true, (134917/1000000)⟩⟩]
def state51 : List Endpoint := [⟨248, true, (134917/1000000)⟩, ⟨349, true, (436119/1000000)⟩, ⟨345, true, (141771/500000)⟩, ⟨246, true, (165533/500000)⟩, ⟨245, true, (34861/100000)⟩, ⟨239, true, (5049/12500)⟩, ⟨34, true, (184197/500000)⟩, ⟨24, true, (191283/500000)⟩] ++ state50
theorem checked51 : replayWithCorners facts clauses state50 steps51 = some state51 := by
  decide +kernel

def steps52 : List Step := [⟨.barycentric ⟨(0,2,4), 7, 4,5, false⟩, [84, 100, 106, 22, 46, 4], ⟨457, true, (97741/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 3,7, false⟩, [84, 100, 106, 110, 18, 50, 95], ⟨367, true, (6819/62500)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [84, 18, 107, 15, 105, 25, 89], ⟨169, true, (96561/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,5, false⟩, [84, 96, 56, 16, 49, 5, 95], ⟨456, true, (38161/200000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 5,7, true⟩, [84, 18, 12, 17, 48, 98, 60], ⟨567, true, (17571/125000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,9, false⟩, [83, 98, 33, 35, 52, 6, 23], ⟨469, true, (255867/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 5,9, false⟩, [84, 99, 34, 36, 43, 25, 93], ⟨569, true, (29281/200000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 3,8, false⟩, [83, 6, 16, 107, 108, 103, 40], ⟨378, true, (60987/500000)⟩⟩]
def state52 : List Endpoint := [⟨378, true, (60987/500000)⟩, ⟨569, true, (29281/200000)⟩, ⟨469, true, (255867/1000000)⟩, ⟨567, true, (17571/125000)⟩, ⟨456, true, (38161/200000)⟩, ⟨169, true, (96561/1000000)⟩, ⟨367, true, (6819/62500)⟩, ⟨457, true, (97741/1000000)⟩] ++ state51
theorem checked52 : replayWithCorners facts clauses state51 steps52 = some state52 := by
  decide +kernel

def kept53 : List Endpoint := [⟨378, true, (60987/500000)⟩, ⟨569, true, (29281/200000)⟩, ⟨469, true, (255867/1000000)⟩, ⟨567, true, (17571/125000)⟩, ⟨456, true, (38161/200000)⟩, ⟨169, true, (96561/1000000)⟩, ⟨367, true, (6819/62500)⟩, ⟨457, true, (97741/1000000)⟩, ⟨248, true, (134917/1000000)⟩, ⟨246, true, (165533/500000)⟩, ⟨239, true, (5049/12500)⟩, ⟨34, true, (184197/500000)⟩, ⟨24, true, (191283/500000)⟩, ⟨69, true, (112481/1000000)⟩, ⟨257, true, (39517/250000)⟩, ⟨379, true, (164043/1000000)⟩, ⟨156, true, (124903/1000000)⟩, ⟨146, true, (18817/100000)⟩, ⟨369, true, (28859/200000)⟩, ⟨137, true, (47377/250000)⟩, ⟨149, true, (53317/500000)⟩, ⟨38, true, (117657/1000000)⟩, ⟨267, true, (72533/500000)⟩, ⟨129, true, (101297/1000000)⟩, ⟨235, true, (225163/1000000)⟩, ⟨234, true, (35639/250000)⟩, ⟨259, true, (331919/1000000)⟩, ⟨17, true, (337361/1000000)⟩, ⟨249, true, (190521/250000)⟩, ⟨124, true, (356863/500000)⟩, ⟨679, true, (81117/500000)⟩, ⟨279, true, (414049/1000000)⟩, ⟨246, false, (33019/62500)⟩, ⟨48, true, (308851/1000000)⟩, ⟨78, true, (122851/1000000)⟩, ⟨68, true, (67583/500000)⟩, ⟨568, false, (627687/1000000)⟩, ⟨346, false, (342443/500000)⟩, ⟨138, false, (69/100)⟩, ⟨349, false, (52059629949/63001000000)⟩, ⟨345, false, (141208199/251000000)⟩, ⟨289, false, (220/251)⟩, ⟨259, false, (189/251)⟩, ⟨258, false, (2908323117/3465055000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨39, false, (2908323117/3465055000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨678, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨468, true, (279/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (109791801/251000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (2605761437727/5500000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked53 : references state52 [0, 1, 2, 3, 4, 5, 6, 7, 8, 11, 13, 14, 15, 16, 17, 18, 19, 20, 22, 23, 26, 28, 29, 32, 35, 37, 45, 51, 55, 56, 59, 60, 63, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120] = some kept53 := by decide +kernel

def steps53 : List Step := [⟨.barycentric ⟨(2,4,6), 7, 4,1, false⟩, [32, 60, 22, 70, 29, 17], ⟨147, true, (31753/200000)⟩⟩, ⟨.barycentric ⟨(2,4,6), 7, 4,9, false⟩, [33, 61, 23, 71, 29, 3], ⟨479, true, (35839/200000)⟩⟩, ⟨.barycentric ⟨(2,4,6), 7, 5,9, false⟩, [34, 62, 24, 72, 28, 63, 3], ⟨579, true, (144459/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 2,3, false⟩, [47, 5, 71, 12, 28, 13], ⟨236, true, (41923/250000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 2,4, true⟩, [48, 6, 72, 13, 48], ⟨246, false, (131907/250000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 2,1, true⟩, [49, 7, 73, 14, 34, 28], ⟨126, true, (113991/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 4,1, true⟩, [50, 8, 74, 15, 51, 26], ⟨146, false, (412151/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 2,9, false⟩, [51, 5, 38, 77, 51], ⟨279, false, (6043/10000)⟩⟩]
def state53 : List Endpoint := [⟨279, false, (6043/10000)⟩, ⟨146, false, (412151/1000000)⟩, ⟨126, true, (113991/1000000)⟩, ⟨246, false, (131907/250000)⟩, ⟨236, true, (41923/250000)⟩, ⟨579, true, (144459/1000000)⟩, ⟨479, true, (35839/200000)⟩, ⟨147, true, (31753/200000)⟩] ++ kept53
theorem checked53 : replayWithCorners facts clauses kept53 steps53 = some state53 := by
  decide +kernel

def steps54 : List Step := [⟨.barycentric ⟨(2,7,9), 6, 0,1, true⟩, [0, 38, 76, 30, 88, 35, 81], ⟨16, true, (65303/500000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,6, true⟩, [49, 16, 73, 76, 5, 18, 78], ⟨267, true, (145331/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,9, true⟩, [50, 17, 74, 77, 20, 38, 36], ⟨279, true, (207769/500000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 1,6, false⟩, [51, 18, 75, 78, 74, 28, 27], ⟨167, true, (57003/500000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 6,9, true⟩, [52, 19, 76, 79, 30, 14, 13], ⟨679, true, (163087/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,6), 7, 5,1, false⟩, [50, 73, 19, 80, 78, 75, 29], ⟨157, true, (166321/1000000)⟩⟩, ⟨.barycentric ⟨(5,6,8), 7, 2,3, false⟩, [50, 69, 70, 17, 38, 10, 85], ⟨237, true, (1932/15625)⟩⟩, ⟨.polynomial 47, [75, 3], ⟨124, true, (11154/15625)⟩⟩]
def state54 : List Endpoint := [⟨124, true, (11154/15625)⟩, ⟨237, true, (1932/15625)⟩, ⟨157, true, (166321/1000000)⟩, ⟨679, true, (163087/1000000)⟩, ⟨167, true, (57003/500000)⟩, ⟨279, true, (207769/500000)⟩, ⟨267, true, (145331/1000000)⟩, ⟨16, true, (65303/500000)⟩] ++ state53
theorem checked54 : replayWithCorners facts clauses state53 steps54 = some state54 := by
  decide +kernel

def steps55 : List Step := [⟨.polynomial 48, [76, 3], ⟨249, true, (762937/1000000)⟩⟩, ⟨.polynomial 51, [94, 92, 21], ⟨45, true, (75361/200000)⟩⟩, ⟨.polynomial 52, [95, 9, 35], ⟨14, true, (6434/15625)⟩⟩, ⟨.polynomial 54, [94, 91, 22], ⟨57, true, (40821/125000)⟩⟩, ⟨.polynomial 55, [11, 92, 8], ⟨17, true, (84403/250000)⟩⟩, ⟨.polynomial 71, [93, 34, 8], ⟨79, true, (46071/125000)⟩⟩, ⟨.polynomial 56, [18, 16, 85], ⟨123, true, (374683/1000000)⟩⟩, ⟨.polynomial 57, [19, 91, 41], ⟨239, true, (404987/1000000)⟩⟩]
def state55 : List Endpoint := [⟨239, true, (404987/1000000)⟩, ⟨123, true, (374683/1000000)⟩, ⟨79, true, (46071/125000)⟩, ⟨17, true, (84403/250000)⟩, ⟨57, true, (40821/125000)⟩, ⟨14, true, (6434/15625)⟩, ⟨45, true, (75361/200000)⟩, ⟨249, true, (762937/1000000)⟩] ++ state54
theorem checked55 : replayWithCorners facts clauses state54 steps55 = some state55 := by
  decide +kernel

def steps56 : List Step := [⟨.polynomial 72, [94, 38, 31], ⟨245, true, (348809/1000000)⟩⟩, ⟨.polynomial 58, [95, 15, 85], ⟨246, true, (331331/1000000)⟩⟩, ⟨.polynomial 73, [70, 96, 15], ⟨479, false, (367957/1000000)⟩⟩, ⟨.polynomial 61, [96, 95, 28], ⟨259, true, (66481/200000)⟩⟩, ⟨.polynomial 81, [95, 47, 27], ⟨134, true, (441273/1000000)⟩⟩, ⟨.polynomial 62, [96, 35, 89], ⟨346, true, (4611/15625)⟩⟩, ⟨.polynomial 74, [97, 45, 28], ⟨349, true, (218119/500000)⟩⟩, ⟨.polynomial 63, [95, 31, 87], ⟨358, true, (153987/500000)⟩⟩]
def state56 : List Endpoint := [⟨358, true, (153987/500000)⟩, ⟨349, true, (218119/500000)⟩, ⟨346, true, (4611/15625)⟩, ⟨134, true, (441273/1000000)⟩, ⟨259, true, (66481/200000)⟩, ⟨479, false, (367957/1000000)⟩, ⟨246, true, (331331/1000000)⟩, ⟨245, true, (348809/1000000)⟩] ++ state55
theorem checked56 : replayWithCorners facts clauses state55 steps56 = some state56 := by
  decide +kernel

def steps57 : List Step := [⟨.polynomial 2, [114, 106, 113, 53, 84], ⟨28, true, (6943/62500)⟩⟩, ⟨.polynomial 64, [45, 56, 113, 16, 78], ⟨29, true, (31291/250000)⟩⟩, ⟨.polynomial 80, [59, 102, 10, 8, 78], ⟨236, true, (84109/500000)⟩⟩, ⟨.polynomial 75, [106, 18, 11, 43, 76], ⟨234, true, (143289/1000000)⟩⟩, ⟨.polynomial 6, [20, 104, 10, 59, 80], ⟨126, true, (22807/200000)⟩⟩, ⟨.polynomial 7, [14, 5, 108, 102, 75], ⟨235, true, (226191/1000000)⟩⟩, ⟨.polynomial 76, [20, 108, 114, 13, 92], ⟨457, true, (489/5000)⟩⟩, ⟨.polynomial 65, [109, 41, 22, 99, 34], ⟨479, true, (89787/500000)⟩⟩]
def state57 : List Endpoint := [⟨479, true, (89787/500000)⟩, ⟨457, true, (489/5000)⟩, ⟨235, true, (226191/1000000)⟩, ⟨126, true, (22807/200000)⟩, ⟨234, true, (143289/1000000)⟩, ⟨236, true, (84109/500000)⟩, ⟨29, true, (31291/250000)⟩, ⟨28, true, (6943/62500)⟩] ++ state56
theorem checked57 : replayWithCorners facts clauses state56 steps57 = some state57 := by
  decide +kernel

def kept58 : List Endpoint := [⟨479, true, (89787/500000)⟩, ⟨457, true, (489/5000)⟩, ⟨235, true, (226191/1000000)⟩, ⟨126, true, (22807/200000)⟩, ⟨234, true, (143289/1000000)⟩, ⟨236, true, (84109/500000)⟩, ⟨29, true, (31291/250000)⟩, ⟨28, true, (6943/62500)⟩, ⟨358, true, (153987/500000)⟩, ⟨349, true, (218119/500000)⟩, ⟨346, true, (4611/15625)⟩, ⟨134, true, (441273/1000000)⟩, ⟨259, true, (66481/200000)⟩, ⟨479, false, (367957/1000000)⟩, ⟨246, true, (331331/1000000)⟩, ⟨245, true, (348809/1000000)⟩, ⟨239, true, (404987/1000000)⟩, ⟨79, true, (46071/125000)⟩, ⟨17, true, (84403/250000)⟩, ⟨57, true, (40821/125000)⟩, ⟨14, true, (6434/15625)⟩, ⟨45, true, (75361/200000)⟩, ⟨249, true, (762937/1000000)⟩, ⟨124, true, (11154/15625)⟩, ⟨237, true, (1932/15625)⟩, ⟨157, true, (166321/1000000)⟩, ⟨679, true, (163087/1000000)⟩, ⟨279, true, (207769/500000)⟩, ⟨16, true, (65303/500000)⟩, ⟨146, false, (412151/1000000)⟩, ⟨246, false, (131907/250000)⟩, ⟨579, true, (144459/1000000)⟩, ⟨469, true, (255867/1000000)⟩, ⟨169, true, (96561/1000000)⟩, ⟨34, true, (184197/500000)⟩, ⟨24, true, (191283/500000)⟩, ⟨156, true, (124903/1000000)⟩, ⟨149, true, (53317/500000)⟩, ⟨48, true, (308851/1000000)⟩, ⟨78, true, (122851/1000000)⟩, ⟨68, true, (67583/500000)⟩, ⟨568, false, (627687/1000000)⟩, ⟨346, false, (342443/500000)⟩, ⟨138, false, (69/100)⟩, ⟨349, false, (52059629949/63001000000)⟩, ⟨345, false, (141208199/251000000)⟩, ⟨289, false, (220/251)⟩, ⟨259, false, (189/251)⟩, ⟨258, false, (2908323117/3465055000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨39, false, (2908323117/3465055000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨678, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨468, true, (279/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (109791801/251000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (2605761437727/5500000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked58 : references state57 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 29, 31, 33, 35, 37, 42, 45, 51, 52, 56, 60, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 122] = some kept58 := by decide +kernel

def steps58 : List Step := [⟨.polynomial 10, [85, 37, 78, 23, 54], ⟨129, true, (101337/1000000)⟩⟩, ⟨.polynomial 66, [12, 34, 69, 38, 30], ⟨139, true, (25489/200000)⟩⟩, ⟨.polynomial 77, [83, 29, 19, 77, 15], ⟨27, true, (9909/50000)⟩⟩, ⟨.polynomial 82, [78, 29, 30, 68, 16], ⟨267, true, (29249/200000)⟩⟩, ⟨.polynomial 14, [11, 12, 83, 80, 52], ⟨38, true, (58829/500000)⟩⟩, ⟨.polynomial 78, [21, 71, 17, 14, 54], ⟨359, true, (208411/1000000)⟩⟩, ⟨.polynomial 16, [28, 68, 5, 72, 53], ⟨149, true, (13343/125000)⟩⟩, ⟨.polynomial 17, [90, 82, 76, 42, 26, 11, 58], ⟨37, true, (45809/250000)⟩⟩]
def state58 : List Endpoint := [⟨37, true, (45809/250000)⟩, ⟨149, true, (13343/125000)⟩, ⟨359, true, (208411/1000000)⟩, ⟨38, true, (58829/500000)⟩, ⟨267, true, (29249/200000)⟩, ⟨27, true, (9909/50000)⟩, ⟨139, true, (25489/200000)⟩, ⟨129, true, (101337/1000000)⟩] ++ kept58
theorem checked58 : replayWithCorners facts clauses kept58 steps58 = some state58 := by
  decide +kernel

def steps59 : List Step := [⟨.polynomial 18, [78, 22, 44, 12, 76, 23, 58], ⟨356, true, (222781/1000000)⟩⟩, ⟨.polynomial 19, [79, 84, 34, 13, 78, 32, 60], ⟨137, true, (18971/100000)⟩⟩, ⟨.polynomial 20, [78, 32, 43, 14, 8, 24, 60], ⟨369, true, (144913/1000000)⟩⟩, ⟨.polynomial 68, [45, 84, 21, 17, 93, 27, 60], ⟨36, true, (621/5000)⟩⟩, ⟨.polynomial 21, [23, 85, 80, 34, 22, 11, 64], ⟨146, true, (47111/250000)⟩⟩, ⟨.polynomial 22, [83, 86, 81, 25, 4, 12, 65], ⟨156, true, (125061/1000000)⟩⟩, ⟨.polynomial 29, [80, 38, 26, 86, 36, 83, 65], ⟨379, true, (82149/500000)⟩⟩, ⟨.polynomial 30, [19, 46, 37, 84, 31, 16, 59], ⟨257, true, (158847/1000000)⟩⟩]
def state59 : List Endpoint := [⟨257, true, (158847/1000000)⟩, ⟨379, true, (82149/500000)⟩, ⟨156, true, (125061/1000000)⟩, ⟨146, true, (47111/250000)⟩, ⟨36, true, (621/5000)⟩, ⟨369, true, (144913/1000000)⟩, ⟨137, true, (18971/100000)⟩, ⟨356, true, (222781/1000000)⟩] ++ state58
theorem checked59 : replayWithCorners facts clauses state58 steps59 = some state59 := by
  decide +kernel

def steps60 : List Step := [⟨.polynomial 69, [51, 49, 36, 89, 101, 48, 66], ⟨69, true, (56493/500000)⟩⟩, ⟨.polynomial 32, [14, 98, 92], ⟨24, true, (19209/50000)⟩⟩, ⟨.polynomial 33, [10, 99, 90], ⟨34, true, (92309/250000)⟩⟩, ⟨.polynomial 39, [24, 92, 8], ⟨239, true, (406131/1000000)⟩⟩, ⟨.polynomial 40, [95, 4, 21], ⟨245, true, (349647/1000000)⟩⟩, ⟨.polynomial 41, [96, 17, 86], ⟨246, true, (66449/200000)⟩⟩, ⟨.polynomial 79, [94, 91, 23], ⟨345, true, (1419/5000)⟩⟩, ⟨.polynomial 44, [95, 8, 23], ⟨349, true, (54609/125000)⟩⟩]
def state60 : List Endpoint := [⟨349, true, (54609/125000)⟩, ⟨345, true, (1419/5000)⟩, ⟨246, true, (66449/200000)⟩, ⟨245, true, (349647/1000000)⟩, ⟨239, true, (406131/1000000)⟩, ⟨34, true, (92309/250000)⟩, ⟨24, true, (19209/50000)⟩, ⟨69, true, (56493/500000)⟩] ++ state59
theorem checked60 : replayWithCorners facts clauses state59 steps60 = some state60 := by
  decide +kernel

def steps61 : List Step := [⟨.polynomial 46, [88, 54], ⟨248, true, (135101/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 7, 4,5, false⟩, [84, 100, 106, 22, 46, 4], ⟨457, true, (97913/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 3,7, false⟩, [84, 100, 106, 110, 18, 50, 95], ⟨367, true, (109293/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [84, 18, 107, 15, 105, 25, 89], ⟨169, true, (48327/500000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,5, false⟩, [84, 96, 56, 16, 49, 5, 95], ⟨456, true, (190919/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 5,7, true⟩, [84, 18, 12, 17, 48, 98, 60], ⟨567, true, (7047/50000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,9, false⟩, [83, 98, 33, 35, 52, 6, 23], ⟨469, true, (256249/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 5,9, false⟩, [84, 99, 34, 36, 43, 25, 93], ⟨569, true, (5867/40000)⟩⟩]
def state61 : List Endpoint := [⟨569, true, (5867/40000)⟩, ⟨469, true, (256249/1000000)⟩, ⟨567, true, (7047/50000)⟩, ⟨456, true, (190919/1000000)⟩, ⟨169, true, (48327/500000)⟩, ⟨367, true, (109293/1000000)⟩, ⟨457, true, (97913/1000000)⟩, ⟨248, true, (135101/1000000)⟩] ++ state60
theorem checked61 : replayWithCorners facts clauses state60 steps61 = some state61 := by
  decide +kernel

def kept62 : List Endpoint := [⟨569, true, (5867/40000)⟩, ⟨469, true, (256249/1000000)⟩, ⟨567, true, (7047/50000)⟩, ⟨456, true, (190919/1000000)⟩, ⟨169, true, (48327/500000)⟩, ⟨367, true, (109293/1000000)⟩, ⟨457, true, (97913/1000000)⟩, ⟨248, true, (135101/1000000)⟩, ⟨246, true, (66449/200000)⟩, ⟨239, true, (406131/1000000)⟩, ⟨34, true, (92309/250000)⟩, ⟨24, true, (19209/50000)⟩, ⟨69, true, (56493/500000)⟩, ⟨257, true, (158847/1000000)⟩, ⟨379, true, (82149/500000)⟩, ⟨156, true, (125061/1000000)⟩, ⟨146, true, (47111/250000)⟩, ⟨369, true, (144913/1000000)⟩, ⟨137, true, (18971/100000)⟩, ⟨149, true, (13343/125000)⟩, ⟨38, true, (58829/500000)⟩, ⟨267, true, (29249/200000)⟩, ⟨129, true, (101337/1000000)⟩, ⟨235, true, (226191/1000000)⟩, ⟨234, true, (143289/1000000)⟩, ⟨358, true, (153987/500000)⟩, ⟨259, true, (66481/200000)⟩, ⟨17, true, (84403/250000)⟩, ⟨249, true, (762937/1000000)⟩, ⟨124, true, (11154/15625)⟩, ⟨679, true, (163087/1000000)⟩, ⟨279, true, (207769/500000)⟩, ⟨246, false, (131907/250000)⟩, ⟨48, true, (308851/1000000)⟩, ⟨78, true, (122851/1000000)⟩, ⟨68, true, (67583/500000)⟩, ⟨568, false, (627687/1000000)⟩, ⟨346, false, (342443/500000)⟩, ⟨138, false, (69/100)⟩, ⟨349, false, (52059629949/63001000000)⟩, ⟨345, false, (141208199/251000000)⟩, ⟨289, false, (220/251)⟩, ⟨259, false, (189/251)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨39, false, (2908323117/3465055000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨678, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨468, true, (279/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (109791801/251000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (2605761437727/5500000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked62 : references state61 [0, 1, 2, 3, 4, 5, 6, 7, 10, 12, 13, 14, 15, 16, 17, 18, 19, 21, 22, 25, 27, 28, 31, 34, 36, 40, 44, 50, 54, 55, 58, 59, 62, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118] = some kept62 := by decide +kernel

def steps62 : List Step := [⟨.barycentric ⟨(2,4,6), 7, 4,1, false⟩, [32, 59, 21, 69, 29, 16], ⟨147, true, (159039/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,6), 7, 4,9, false⟩, [33, 60, 22, 70, 29, 2], ⟨479, true, (89821/500000)⟩⟩, ⟨.barycentric ⟨(2,4,6), 7, 5,9, false⟩, [34, 61, 23, 71, 28, 62, 2], ⟨579, true, (72329/500000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 2,3, false⟩, [46, 4, 70, 11, 27, 12], ⟨236, true, (2643/15625)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 2,4, true⟩, [47, 5, 71, 12, 47], ⟨246, false, (263623/500000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 2,1, true⟩, [48, 6, 72, 13, 34, 27], ⟨126, true, (28539/250000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 4,1, true⟩, [49, 7, 73, 14, 50, 25], ⟨146, false, (410787/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 2,9, false⟩, [50, 5, 38, 76, 50], ⟨279, false, (603853/1000000)⟩⟩]
def state62 : List Endpoint := [⟨279, false, (603853/1000000)⟩, ⟨146, false, (410787/1000000)⟩, ⟨126, true, (28539/250000)⟩, ⟨246, false, (263623/500000)⟩, ⟨236, true, (2643/15625)⟩, ⟨579, true, (72329/500000)⟩, ⟨479, true, (89821/500000)⟩, ⟨147, true, (159039/1000000)⟩] ++ kept62
theorem checked62 : replayWithCorners facts clauses kept62 steps62 = some state62 := by
  decide +kernel

def steps63 : List Step := [⟨.barycentric ⟨(2,7,9), 6, 0,1, true⟩, [0, 38, 75, 29, 87, 35, 80], ⟨16, true, (8167/62500)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,9, true⟩, [49, 15, 72, 75, 18, 37, 35], ⟨279, true, (416407/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 1,6, false⟩, [50, 16, 73, 76, 72, 26, 25], ⟨167, true, (114077/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 6,9, true⟩, [51, 17, 74, 77, 28, 12, 11], ⟨679, true, (163609/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,6), 7, 5,1, false⟩, [49, 71, 17, 78, 76, 73, 27], ⟨157, true, (83171/500000)⟩⟩, ⟨.barycentric ⟨(5,6,8), 7, 2,3, false⟩, [49, 67, 68, 15, 36, 9, 83], ⟨237, true, (7751/62500)⟩⟩, ⟨.polynomial 47, [73, 3], ⟨124, true, (713927/1000000)⟩⟩, ⟨.polynomial 48, [74, 3], ⟨249, true, (763459/1000000)⟩⟩]
def state63 : List Endpoint := [⟨249, true, (763459/1000000)⟩, ⟨124, true, (713927/1000000)⟩, ⟨237, true, (7751/62500)⟩, ⟨157, true, (83171/500000)⟩, ⟨679, true, (163609/1000000)⟩, ⟨167, true, (114077/1000000)⟩, ⟨279, true, (416407/1000000)⟩, ⟨16, true, (8167/62500)⟩] ++ state62
theorem checked63 : replayWithCorners facts clauses state62 steps63 = some state63 := by
  decide +kernel

def steps64 : List Step := [⟨.polynomial 51, [92, 90, 19], ⟨45, true, (376919/1000000)⟩⟩, ⟨.polynomial 52, [93, 8, 33], ⟨14, true, (103029/250000)⟩⟩, ⟨.polynomial 54, [92, 89, 20], ⟨57, true, (16347/50000)⟩⟩, ⟨.polynomial 55, [10, 90, 8], ⟨17, true, (337749/1000000)⟩⟩, ⟨.polynomial 71, [91, 32, 8], ⟨79, true, (73919/200000)⟩⟩, ⟨.polynomial 56, [17, 15, 83], ⟨123, true, (94077/250000)⟩⟩, ⟨.polynomial 57, [18, 89, 39], ⟨239, true, (81413/200000)⟩⟩, ⟨.polynomial 72, [92, 36, 29], ⟨245, true, (1093/3125)⟩⟩]
def state64 : List Endpoint := [⟨245, true, (1093/3125)⟩, ⟨239, true, (81413/200000)⟩, ⟨123, true, (94077/250000)⟩, ⟨79, true, (73919/200000)⟩, ⟨17, true, (337749/1000000)⟩, ⟨57, true, (16347/50000)⟩, ⟨14, true, (103029/250000)⟩, ⟨45, true, (376919/1000000)⟩] ++ state63
theorem checked64 : replayWithCorners facts clauses state63 steps64 = some state64 := by
  decide +kernel

def steps65 : List Step := [⟨.polynomial 73, [67, 93, 14], ⟨479, false, (22943/62500)⟩⟩, ⟨.polynomial 61, [93, 92, 25], ⟨259, true, (13307/40000)⟩⟩, ⟨.polynomial 81, [92, 44, 25], ⟨134, true, (441749/1000000)⟩⟩, ⟨.polynomial 62, [93, 32, 86], ⟨346, true, (295293/1000000)⟩⟩, ⟨.polynomial 74, [94, 42, 26], ⟨349, true, (21847/50000)⟩⟩, ⟨.polynomial 64, [40, 51, 108, 13, 73], ⟨29, true, (125423/1000000)⟩⟩, ⟨.polynomial 80, [54, 97, 7, 38, 73], ⟨236, true, (84753/500000)⟩⟩, ⟨.polynomial 75, [101, 15, 8, 38, 72], ⟨234, true, (23/160)⟩⟩]
def state65 : List Endpoint := [⟨234, true, (23/160)⟩, ⟨236, true, (84753/500000)⟩, ⟨29, true, (125423/1000000)⟩, ⟨349, true, (21847/50000)⟩, ⟨346, true, (295293/1000000)⟩, ⟨134, true, (441749/1000000)⟩, ⟨259, true, (13307/40000)⟩, ⟨479, false, (22943/62500)⟩] ++ state64
theorem checked65 : replayWithCorners facts clauses state64 steps65 = some state65 := by
  decide +kernel

def steps66 : List Step := [⟨.polynomial 6, [17, 99, 40, 54, 75], ⟨126, true, (114163/1000000)⟩⟩, ⟨.polynomial 7, [11, 58, 103, 97, 71], ⟨235, true, (226917/1000000)⟩⟩, ⟨.polynomial 76, [17, 103, 109, 10, 87], ⟨457, true, (97943/1000000)⟩⟩, ⟨.polynomial 65, [104, 36, 19, 94, 30], ⟨479, true, (22483/125000)⟩⟩, ⟨.polynomial 10, [115, 55, 108, 21, 84], ⟨129, true, (101359/1000000)⟩⟩, ⟨.polynomial 66, [10, 41, 99, 56, 30], ⟨139, true, (25621/200000)⟩⟩, ⟨.polynomial 77, [113, 28, 17, 107, 13], ⟨27, true, (199129/1000000)⟩⟩, ⟨.polynomial 82, [108, 27, 29, 98, 14], ⟨267, true, (2296/15625)⟩⟩]
def state66 : List Endpoint := [⟨267, true, (2296/15625)⟩, ⟨27, true, (199129/1000000)⟩, ⟨139, true, (25621/200000)⟩, ⟨129, true, (101359/1000000)⟩, ⟨479, true, (22483/125000)⟩, ⟨457, true, (97943/1000000)⟩, ⟨235, true, (226917/1000000)⟩, ⟨126, true, (114163/1000000)⟩] ++ state65
theorem checked66 : replayWithCorners facts clauses state65 steps66 = some state66 := by
  decide +kernel

def kept67 : List Endpoint := [⟨267, true, (2296/15625)⟩, ⟨27, true, (199129/1000000)⟩, ⟨139, true, (25621/200000)⟩, ⟨129, true, (101359/1000000)⟩, ⟨479, true, (22483/125000)⟩, ⟨457, true, (97943/1000000)⟩, ⟨235, true, (226917/1000000)⟩, ⟨126, true, (114163/1000000)⟩, ⟨234, true, (23/160)⟩, ⟨236, true, (84753/500000)⟩, ⟨29, true, (125423/1000000)⟩, ⟨349, true, (21847/50000)⟩, ⟨346, true, (295293/1000000)⟩, ⟨134, true, (441749/1000000)⟩, ⟨259, true, (13307/40000)⟩, ⟨245, true, (1093/3125)⟩, ⟨239, true, (81413/200000)⟩, ⟨17, true, (337749/1000000)⟩, ⟨57, true, (16347/50000)⟩, ⟨14, true, (103029/250000)⟩, ⟨45, true, (376919/1000000)⟩, ⟨249, true, (763459/1000000)⟩, ⟨124, true, (713927/1000000)⟩, ⟨237, true, (7751/62500)⟩, ⟨157, true, (83171/500000)⟩, ⟨679, true, (163609/1000000)⟩, ⟨279, true, (416407/1000000)⟩, ⟨16, true, (8167/62500)⟩, ⟨246, false, (263623/500000)⟩, ⟨579, true, (72329/500000)⟩, ⟨469, true, (256249/1000000)⟩, ⟨169, true, (48327/500000)⟩, ⟨246, true, (66449/200000)⟩, ⟨34, true, (92309/250000)⟩, ⟨24, true, (19209/50000)⟩, ⟨156, true, (125061/1000000)⟩, ⟨38, true, (58829/500000)⟩, ⟨358, true, (153987/500000)⟩, ⟨48, true, (308851/1000000)⟩, ⟨78, true, (122851/1000000)⟩, ⟨68, true, (67583/500000)⟩, ⟨568, false, (627687/1000000)⟩, ⟨346, false, (342443/500000)⟩, ⟨138, false, (69/100)⟩, ⟨349, false, (52059629949/63001000000)⟩, ⟨345, false, (141208199/251000000)⟩, ⟨289, false, (220/251)⟩, ⟨259, false, (189/251)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨39, false, (2908323117/3465055000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨678, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨468, true, (279/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (109791801/251000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (2605761437727/5500000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked67 : references state66 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 17, 20, 21, 22, 23, 24, 25, 26, 27, 28, 30, 31, 35, 37, 41, 44, 48, 50, 51, 55, 60, 65, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120] = some kept67 := by decide +kernel

def steps67 : List Step := [⟨.polynomial 78, [16, 65, 14, 11, 48], ⟨359, true, (26129/125000)⟩⟩, ⟨.polynomial 16, [22, 62, 4, 66, 48], ⟨149, true, (106811/1000000)⟩⟩, ⟨.polynomial 17, [84, 76, 70, 36, 20, 10, 52], ⟨37, true, (183749/1000000)⟩⟩, ⟨.polynomial 18, [72, 35, 38, 11, 70, 18, 52], ⟨356, true, (223429/1000000)⟩⟩, ⟨.polynomial 19, [73, 78, 28, 12, 72, 26, 54], ⟨137, true, (37967/200000)⟩⟩, ⟨.polynomial 20, [72, 26, 36, 13, 7, 37, 54], ⟨369, true, (145417/1000000)⟩⟩, ⟨.polynomial 68, [39, 78, 18, 16, 87, 22, 54], ⟨36, true, (7789/62500)⟩⟩, ⟨.polynomial 21, [20, 79, 74, 28, 19, 10, 58], ⟨146, true, (188601/1000000)⟩⟩]
def state67 : List Endpoint := [⟨146, true, (188601/1000000)⟩, ⟨36, true, (7789/62500)⟩, ⟨369, true, (145417/1000000)⟩, ⟨137, true, (37967/200000)⟩, ⟨356, true, (223429/1000000)⟩, ⟨37, true, (183749/1000000)⟩, ⟨149, true, (106811/1000000)⟩, ⟨359, true, (26129/125000)⟩] ++ kept67
theorem checked67 : replayWithCorners facts clauses kept67 steps67 = some state67 := by
  decide +kernel

def steps68 : List Step := [⟨.polynomial 22, [77, 80, 75, 22, 4, 11, 59], ⟨156, true, (31297/250000)⟩⟩, ⟨.polynomial 29, [74, 32, 23, 80, 30, 77, 59], ⟨379, true, (32891/200000)⟩⟩, ⟨.polynomial 30, [18, 39, 31, 78, 26, 15, 54], ⟨257, true, (159337/1000000)⟩⟩, ⟨.polynomial 69, [45, 42, 30, 83, 95, 41, 60], ⟨69, true, (113281/1000000)⟩⟩, ⟨.polynomial 32, [13, 92, 86], ⟨24, true, (385129/1000000)⟩⟩, ⟨.polynomial 33, [10, 93, 84], ⟨34, true, (369749/1000000)⟩⟩, ⟨.polynomial 39, [23, 86, 8], ⟨239, true, (407923/1000000)⟩⟩, ⟨.polynomial 40, [89, 4, 20], ⟨245, true, (8757/25000)⟩⟩]
def state68 : List Endpoint := [⟨245, true, (8757/25000)⟩, ⟨239, true, (407923/1000000)⟩, ⟨34, true, (369749/1000000)⟩, ⟨24, true, (385129/1000000)⟩, ⟨69, true, (113281/1000000)⟩, ⟨257, true, (159337/1000000)⟩, ⟨379, true, (32891/200000)⟩, ⟨156, true, (31297/250000)⟩] ++ state67
theorem checked68 : replayWithCorners facts clauses state67 steps68 = some state68 := by
  decide +kernel

def steps69 : List Step := [⟨.polynomial 41, [90, 16, 80], ⟨246, true, (20809/62500)⟩⟩, ⟨.polynomial 79, [88, 85, 22], ⟨345, true, (283943/1000000)⟩⟩, ⟨.polynomial 44, [89, 8, 22], ⟨349, true, (437319/1000000)⟩⟩, ⟨.polynomial 46, [82, 47], ⟨248, true, (27041/200000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 7, 4,5, false⟩, [78, 94, 100, 21, 40, 4], ⟨457, true, (98013/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 3,7, false⟩, [78, 94, 100, 104, 18, 44, 89], ⟨367, true, (109411/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [78, 18, 101, 15, 99, 24, 83], ⟨169, true, (24181/250000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,5, false⟩, [78, 90, 50, 16, 43, 5, 89], ⟨456, true, (190979/1000000)⟩⟩]
def state69 : List Endpoint := [⟨456, true, (190979/1000000)⟩, ⟨169, true, (24181/250000)⟩, ⟨367, true, (109411/1000000)⟩, ⟨457, true, (98013/1000000)⟩, ⟨248, true, (27041/200000)⟩, ⟨349, true, (437319/1000000)⟩, ⟨345, true, (283943/1000000)⟩, ⟨246, true, (20809/62500)⟩] ++ state68
theorem checked69 : replayWithCorners facts clauses state68 steps69 = some state69 := by
  decide +kernel

def steps70 : List Step := [⟨.barycentric ⟨(0,3,9), 6, 5,7, true⟩, [78, 18, 12, 17, 42, 92, 53], ⟨567, true, (141201/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,9, false⟩, [77, 92, 32, 34, 46, 6, 23], ⟨469, true, (25651/100000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 5,9, false⟩, [78, 93, 33, 35, 40, 25, 87], ⟨569, true, (146843/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,6), 7, 4,1, false⟩, [55, 91, 27, 101, 49, 19], ⟨147, true, (31839/200000)⟩⟩, ⟨.barycentric ⟨(2,4,6), 7, 4,9, false⟩, [56, 92, 28, 102, 49, 2], ⟨479, true, (17991/100000)⟩⟩, ⟨.barycentric ⟨(2,4,6), 7, 5,9, false⟩, [57, 93, 29, 103, 43, 94, 2], ⟨579, true, (144773/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 2,3, false⟩, [78, 4, 102, 13, 38, 15], ⟨236, true, (34041/200000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 2,4, true⟩, [79, 5, 103, 14, 79], ⟨246, false, (105397/200000)⟩⟩]
def state70 : List Endpoint := [⟨246, false, (105397/200000)⟩, ⟨236, true, (34041/200000)⟩, ⟨579, true, (144773/1000000)⟩, ⟨479, true, (17991/100000)⟩, ⟨147, true, (31839/200000)⟩, ⟨569, true, (146843/1000000)⟩, ⟨469, true, (25651/100000)⟩, ⟨567, true, (141201/1000000)⟩] ++ state69
theorem checked70 : replayWithCorners facts clauses state69 steps70 = some state70 := by
  decide +kernel

def kept71 : List Endpoint := [⟨246, false, (105397/200000)⟩, ⟨236, true, (34041/200000)⟩, ⟨579, true, (144773/1000000)⟩, ⟨479, true, (17991/100000)⟩, ⟨147, true, (31839/200000)⟩, ⟨569, true, (146843/1000000)⟩, ⟨469, true, (25651/100000)⟩, ⟨567, true, (141201/1000000)⟩, ⟨456, true, (190979/1000000)⟩, ⟨169, true, (24181/250000)⟩, ⟨367, true, (109411/1000000)⟩, ⟨457, true, (98013/1000000)⟩, ⟨248, true, (27041/200000)⟩, ⟨246, true, (20809/62500)⟩, ⟨239, true, (407923/1000000)⟩, ⟨34, true, (369749/1000000)⟩, ⟨24, true, (385129/1000000)⟩, ⟨69, true, (113281/1000000)⟩, ⟨257, true, (159337/1000000)⟩, ⟨379, true, (32891/200000)⟩, ⟨156, true, (31297/250000)⟩, ⟨146, true, (188601/1000000)⟩, ⟨369, true, (145417/1000000)⟩, ⟨137, true, (37967/200000)⟩, ⟨149, true, (106811/1000000)⟩, ⟨267, true, (2296/15625)⟩, ⟨129, true, (101359/1000000)⟩, ⟨235, true, (226917/1000000)⟩, ⟨234, true, (23/160)⟩, ⟨259, true, (13307/40000)⟩, ⟨17, true, (337749/1000000)⟩, ⟨249, true, (763459/1000000)⟩, ⟨124, true, (713927/1000000)⟩, ⟨679, true, (163609/1000000)⟩, ⟨279, true, (416407/1000000)⟩, ⟨38, true, (58829/500000)⟩, ⟨358, true, (153987/500000)⟩, ⟨48, true, (308851/1000000)⟩, ⟨78, true, (122851/1000000)⟩, ⟨68, true, (67583/500000)⟩, ⟨568, false, (627687/1000000)⟩, ⟨346, false, (342443/500000)⟩, ⟨138, false, (69/100)⟩, ⟨349, false, (52059629949/63001000000)⟩, ⟨345, false, (141208199/251000000)⟩, ⟨289, false, (220/251)⟩, ⟨259, false, (189/251)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨39, false, (2908323117/3465055000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨678, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨468, true, (279/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (109791801/251000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (2605761437727/5500000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked71 : references state70 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 15, 17, 18, 19, 20, 21, 22, 23, 24, 26, 27, 30, 32, 35, 38, 40, 46, 49, 53, 54, 57, 58, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117] = some kept71 := by decide +kernel

def steps71 : List Step := [⟨.barycentric ⟨(2,4,9), 6, 2,1, true⟩, [47, 6, 71, 13, 32, 26], ⟨126, true, (114253/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 4,1, true⟩, [48, 7, 72, 14, 49, 25], ⟨146, false, (409977/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 2,9, false⟩, [49, 5, 36, 75, 49], ⟨279, false, (120717/200000)⟩⟩, ⟨.barycentric ⟨(2,7,9), 6, 0,1, true⟩, [0, 36, 74, 28, 86, 33, 79], ⟨16, true, (13071/100000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,9, true⟩, [48, 15, 71, 74, 18, 35, 33], ⟨279, true, (416997/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 1,6, false⟩, [49, 16, 72, 75, 71, 26, 25], ⟨167, true, (28531/250000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 6,9, true⟩, [50, 17, 73, 76, 28, 12, 11], ⟨679, true, (164017/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,6), 7, 5,1, false⟩, [48, 70, 17, 77, 75, 72, 27], ⟨157, true, (4159/25000)⟩⟩]
def state71 : List Endpoint := [⟨157, true, (4159/25000)⟩, ⟨679, true, (164017/1000000)⟩, ⟨167, true, (28531/250000)⟩, ⟨279, true, (416997/1000000)⟩, ⟨16, true, (13071/100000)⟩, ⟨279, false, (120717/200000)⟩, ⟨146, false, (409977/1000000)⟩, ⟨126, true, (114253/1000000)⟩] ++ kept71
theorem checked71 : replayWithCorners facts clauses kept71 steps71 = some state71 := by
  decide +kernel

def steps72 : List Step := [⟨.barycentric ⟨(5,6,8), 7, 2,3, false⟩, [48, 66, 67, 15, 35, 9, 82], ⟨237, true, (3107/25000)⟩⟩, ⟨.polynomial 47, [72, 3], ⟨124, true, (356987/500000)⟩⟩, ⟨.polynomial 48, [73, 3], ⟨249, true, (763867/1000000)⟩⟩, ⟨.polynomial 51, [91, 89, 19], ⟨45, true, (376979/1000000)⟩⟩, ⟨.polynomial 52, [92, 8, 33], ⟨14, true, (412311/1000000)⟩⟩, ⟨.polynomial 54, [91, 88, 20], ⟨57, true, (327201/1000000)⟩⟩, ⟨.polynomial 55, [10, 89, 8], ⟨17, true, (168917/500000)⟩⟩, ⟨.polynomial 71, [90, 32, 8], ⟨79, true, (185149/500000)⟩⟩]
def state72 : List Endpoint := [⟨79, true, (185149/500000)⟩, ⟨17, true, (168917/500000)⟩, ⟨57, true, (327201/1000000)⟩, ⟨14, true, (412311/1000000)⟩, ⟨45, true, (376979/1000000)⟩, ⟨249, true, (763867/1000000)⟩, ⟨124, true, (356987/500000)⟩, ⟨237, true, (3107/25000)⟩] ++ state71
theorem checked72 : replayWithCorners facts clauses state71 steps72 = some state72 := by
  decide +kernel

def steps73 : List Step := [⟨.polynomial 56, [17, 15, 82], ⟨123, true, (188729/500000)⟩⟩, ⟨.polynomial 57, [18, 88, 39], ⟨239, true, (204311/500000)⟩⟩, ⟨.polynomial 72, [91, 36, 29], ⟨245, true, (7007/20000)⟩⟩, ⟨.polynomial 73, [66, 92, 14], ⟨479, false, (183249/500000)⟩⟩, ⟨.polynomial 61, [92, 91, 25], ⟨259, true, (332843/1000000)⟩⟩, ⟨.polynomial 81, [91, 44, 25], ⟨134, true, (44203/100000)⟩⟩, ⟨.polynomial 62, [92, 32, 85], ⟨346, true, (295411/1000000)⟩⟩, ⟨.polynomial 74, [93, 42, 26], ⟨349, true, (87473/200000)⟩⟩]
def state73 : List Endpoint := [⟨349, true, (87473/200000)⟩, ⟨346, true, (295411/1000000)⟩, ⟨134, true, (44203/100000)⟩, ⟨259, true, (332843/1000000)⟩, ⟨479, false, (183249/500000)⟩, ⟨245, true, (7007/20000)⟩, ⟨239, true, (204311/500000)⟩, ⟨123, true, (188729/500000)⟩] ++ state72
theorem checked73 : replayWithCorners facts clauses state72 steps73 = some state73 := by
  decide +kernel

def steps74 : List Step := [⟨.polynomial 64, [40, 50, 107, 13, 72], ⟨29, true, (62793/500000)⟩⟩, ⟨.polynomial 80, [53, 96, 7, 38, 72], ⟨236, true, (170471/1000000)⟩⟩, ⟨.polynomial 75, [100, 15, 8, 38, 71], ⟨234, true, (72041/500000)⟩⟩, ⟨.polynomial 6, [17, 98, 40, 53, 74], ⟨126, true, (114257/1000000)⟩⟩, ⟨.polynomial 7, [11, 64, 102, 96, 70], ⟨235, true, (22743/100000)⟩⟩, ⟨.polynomial 76, [17, 102, 108, 10, 86], ⟨457, true, (98031/1000000)⟩⟩, ⟨.polynomial 65, [103, 36, 19, 93, 30], ⟨479, true, (180071/1000000)⟩⟩, ⟨.polynomial 10, [114, 55, 107, 21, 83], ⟨129, true, (101373/1000000)⟩⟩]
def state74 : List Endpoint := [⟨129, true, (101373/1000000)⟩, ⟨479, true, (180071/1000000)⟩, ⟨457, true, (98031/1000000)⟩, ⟨235, true, (22743/100000)⟩, ⟨126, true, (114257/1000000)⟩, ⟨234, true, (72041/500000)⟩, ⟨236, true, (170471/1000000)⟩, ⟨29, true, (62793/500000)⟩] ++ state73
theorem checked74 : replayWithCorners facts clauses state73 steps74 = some state74 := by
  decide +kernel

def steps75 : List Step := [⟨.polynomial 66, [10, 41, 98, 56, 30], ⟨139, true, (25703/200000)⟩⟩, ⟨.polynomial 77, [112, 28, 17, 106, 13], ⟨27, true, (99889/500000)⟩⟩, ⟨.polynomial 82, [107, 27, 29, 97, 14], ⟨267, true, (73717/500000)⟩⟩, ⟨.polynomial 78, [17, 99, 14, 11, 82], ⟨359, true, (209443/1000000)⟩⟩, ⟨.polynomial 16, [25, 96, 4, 100, 82], ⟨149, true, (6679/62500)⟩⟩, ⟨.polynomial 17, [118, 110, 104, 53, 23, 10, 86], ⟨37, true, (184089/1000000)⟩⟩, ⟨.polynomial 18, [106, 51, 58, 11, 104, 19, 86], ⟨356, true, (223909/1000000)⟩⟩, ⟨.polynomial 19, [107, 112, 31, 12, 106, 29, 88], ⟨137, true, (7597/40000)⟩⟩]
def state75 : List Endpoint := [⟨137, true, (7597/40000)⟩, ⟨356, true, (223909/1000000)⟩, ⟨37, true, (184089/1000000)⟩, ⟨149, true, (6679/62500)⟩, ⟨359, true, (209443/1000000)⟩, ⟨267, true, (73717/500000)⟩, ⟨27, true, (99889/500000)⟩, ⟨139, true, (25703/200000)⟩] ++ state74
theorem checked75 : replayWithCorners facts clauses state74 steps75 = some state75 := by
  decide +kernel

def kept76 : List Endpoint := [⟨137, true, (7597/40000)⟩, ⟨356, true, (223909/1000000)⟩, ⟨37, true, (184089/1000000)⟩, ⟨149, true, (6679/62500)⟩, ⟨359, true, (209443/1000000)⟩, ⟨267, true, (73717/500000)⟩, ⟨27, true, (99889/500000)⟩, ⟨139, true, (25703/200000)⟩, ⟨129, true, (101373/1000000)⟩, ⟨479, true, (180071/1000000)⟩, ⟨457, true, (98031/1000000)⟩, ⟨235, true, (22743/100000)⟩, ⟨126, true, (114257/1000000)⟩, ⟨234, true, (72041/500000)⟩, ⟨236, true, (170471/1000000)⟩, ⟨29, true, (62793/500000)⟩, ⟨346, true, (295411/1000000)⟩, ⟨134, true, (44203/100000)⟩, ⟨259, true, (332843/1000000)⟩, ⟨239, true, (204311/500000)⟩, ⟨17, true, (168917/500000)⟩, ⟨57, true, (327201/1000000)⟩, ⟨14, true, (412311/1000000)⟩, ⟨45, true, (376979/1000000)⟩, ⟨249, true, (763867/1000000)⟩, ⟨124, true, (356987/500000)⟩, ⟨237, true, (3107/25000)⟩, ⟨679, true, (164017/1000000)⟩, ⟨279, true, (416997/1000000)⟩, ⟨16, true, (13071/100000)⟩, ⟨246, false, (105397/200000)⟩, ⟨579, true, (144773/1000000)⟩, ⟨469, true, (25651/100000)⟩, ⟨169, true, (24181/250000)⟩, ⟨246, true, (20809/62500)⟩, ⟨34, true, (369749/1000000)⟩, ⟨24, true, (385129/1000000)⟩, ⟨38, true, (58829/500000)⟩, ⟨358, true, (153987/500000)⟩, ⟨48, true, (308851/1000000)⟩, ⟨78, true, (122851/1000000)⟩, ⟨68, true, (67583/500000)⟩, ⟨568, false, (627687/1000000)⟩, ⟨138, false, (69/100)⟩, ⟨349, false, (52059629949/63001000000)⟩, ⟨345, false, (141208199/251000000)⟩, ⟨289, false, (220/251)⟩, ⟨259, false, (189/251)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨39, false, (2908323117/3465055000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨678, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨468, true, (279/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (109791801/251000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked76 : references state75 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17, 18, 19, 22, 25, 26, 27, 28, 29, 30, 31, 33, 35, 36, 40, 42, 46, 49, 53, 55, 56, 75, 76, 77, 78, 79, 80, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 122, 123, 124] = some kept76 := by decide +kernel

def steps76 : List Step := [⟨.polynomial 20, [67, 24, 33, 13, 7, 34, 49], ⟨369, true, (145767/1000000)⟩⟩, ⟨.polynomial 68, [36, 73, 17, 16, 82, 20, 49], ⟨36, true, (24983/200000)⟩⟩, ⟨.polynomial 21, [19, 74, 69, 26, 18, 10, 53], ⟨146, true, (47177/250000)⟩⟩, ⟨.polynomial 22, [72, 75, 70, 21, 4, 11, 54], ⟨156, true, (125277/1000000)⟩⟩, ⟨.polynomial 29, [69, 30, 22, 75, 28, 72, 54], ⟨379, true, (20571/125000)⟩⟩, ⟨.polynomial 30, [18, 36, 29, 73, 24, 15, 49], ⟨257, true, (159689/1000000)⟩⟩, ⟨.polynomial 69, [42, 39, 28, 78, 89, 38, 55], ⟨69, true, (22693/200000)⟩⟩, ⟨.polynomial 32, [13, 87, 81], ⟨24, true, (192889/500000)⟩⟩]
def state76 : List Endpoint := [⟨24, true, (192889/500000)⟩, ⟨69, true, (22693/200000)⟩, ⟨257, true, (159689/1000000)⟩, ⟨379, true, (20571/125000)⟩, ⟨156, true, (125277/1000000)⟩, ⟨146, true, (47177/250000)⟩, ⟨36, true, (24983/200000)⟩, ⟨369, true, (145767/1000000)⟩] ++ kept76
theorem checked76 : replayWithCorners facts clauses kept76 steps76 = some state76 := by
  decide +kernel

def steps77 : List Step := [⟨.polynomial 33, [10, 88, 79], ⟨34, true, (370089/1000000)⟩⟩, ⟨.polynomial 39, [23, 81, 8], ⟨239, true, (204619/500000)⟩⟩, ⟨.polynomial 40, [84, 4, 20], ⟨245, true, (1096/3125)⟩⟩, ⟨.polynomial 41, [85, 16, 75], ⟨246, true, (166717/500000)⟩⟩, ⟨.polynomial 79, [83, 80, 22], ⟨345, true, (284031/1000000)⟩⟩, ⟨.polynomial 44, [84, 8, 22], ⟨349, true, (437639/1000000)⟩⟩, ⟨.polynomial 46, [77, 44], ⟨248, true, (33819/250000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 7, 4,5, false⟩, [73, 89, 95, 21, 38, 4], ⟨457, true, (98081/1000000)⟩⟩]
def state77 : List Endpoint := [⟨457, true, (98081/1000000)⟩, ⟨248, true, (33819/250000)⟩, ⟨349, true, (437639/1000000)⟩, ⟨345, true, (284031/1000000)⟩, ⟨246, true, (166717/500000)⟩, ⟨245, true, (1096/3125)⟩, ⟨239, true, (204619/500000)⟩, ⟨34, true, (370089/1000000)⟩] ++ state76
theorem checked77 : replayWithCorners facts clauses state76 steps77 = some state77 := by
  decide +kernel

def steps78 : List Step := [⟨.barycentric ⟨(0,2,5), 6, 3,7, false⟩, [73, 89, 95, 98, 18, 42, 84], ⟨367, true, (109493/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [73, 18, 96, 15, 94, 24, 78], ⟨169, true, (1512/15625)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,5, false⟩, [73, 85, 47, 16, 41, 5, 84], ⟨456, true, (95507/500000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 5,7, true⟩, [73, 18, 12, 17, 40, 87, 50], ⟨567, true, (141379/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,9, false⟩, [72, 87, 32, 34, 44, 6, 23], ⟨469, true, (128353/500000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 5,9, false⟩, [73, 88, 33, 35, 39, 25, 82], ⟨569, true, (29391/200000)⟩⟩, ⟨.barycentric ⟨(2,4,6), 7, 4,1, false⟩, [52, 86, 27, 96, 47, 19], ⟨147, true, (159301/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,6), 7, 4,9, false⟩, [53, 87, 28, 97, 47, 2], ⟨479, true, (90053/500000)⟩⟩]
def state78 : List Endpoint := [⟨479, true, (90053/500000)⟩, ⟨147, true, (159301/1000000)⟩, ⟨569, true, (29391/200000)⟩, ⟨469, true, (128353/500000)⟩, ⟨567, true, (141379/1000000)⟩, ⟨456, true, (95507/500000)⟩, ⟨169, true, (1512/15625)⟩, ⟨367, true, (109493/1000000)⟩] ++ state77
theorem checked78 : replayWithCorners facts clauses state77 steps78 = some state78 := by
  decide +kernel

def kept79 : List Endpoint := [⟨479, true, (90053/500000)⟩, ⟨147, true, (159301/1000000)⟩, ⟨569, true, (29391/200000)⟩, ⟨469, true, (128353/500000)⟩, ⟨567, true, (141379/1000000)⟩, ⟨456, true, (95507/500000)⟩, ⟨169, true, (1512/15625)⟩, ⟨367, true, (109493/1000000)⟩, ⟨457, true, (98081/1000000)⟩, ⟨248, true, (33819/250000)⟩, ⟨246, true, (166717/500000)⟩, ⟨239, true, (204619/500000)⟩, ⟨34, true, (370089/1000000)⟩, ⟨24, true, (192889/500000)⟩, ⟨257, true, (159689/1000000)⟩, ⟨156, true, (125277/1000000)⟩, ⟨146, true, (47177/250000)⟩, ⟨369, true, (145767/1000000)⟩, ⟨137, true, (7597/40000)⟩, ⟨149, true, (6679/62500)⟩, ⟨267, true, (73717/500000)⟩, ⟨129, true, (101373/1000000)⟩, ⟨235, true, (22743/100000)⟩, ⟨234, true, (72041/500000)⟩, ⟨259, true, (332843/1000000)⟩, ⟨17, true, (168917/500000)⟩, ⟨249, true, (763867/1000000)⟩, ⟨124, true, (356987/500000)⟩, ⟨679, true, (164017/1000000)⟩, ⟨279, true, (416997/1000000)⟩, ⟨246, false, (105397/200000)⟩, ⟨38, true, (58829/500000)⟩, ⟨358, true, (153987/500000)⟩, ⟨48, true, (308851/1000000)⟩, ⟨78, true, (122851/1000000)⟩, ⟨68, true, (67583/500000)⟩, ⟨568, false, (627687/1000000)⟩, ⟨138, false, (69/100)⟩, ⟨345, false, (141208199/251000000)⟩, ⟨289, false, (220/251)⟩, ⟨259, false, (189/251)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨39, false, (2908323117/3465055000)⟩, ⟨35, false, (220/251)⟩, ⟨24, false, (69/100)⟩, ⟨678, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨468, true, (279/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (109791801/251000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked79 : references state78 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 12, 14, 15, 16, 18, 20, 21, 23, 24, 27, 29, 32, 35, 37, 42, 44, 48, 49, 51, 52, 54, 61, 62, 63, 64, 65, 66, 67, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 80, 82, 83, 84, 85, 86, 87, 88, 89, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 107, 108] = some kept79 := by decide +kernel

def steps79 : List Step := [⟨.barycentric ⟨(2,4,6), 7, 5,9, false⟩, [30, 55, 20, 64, 24, 56, 2], ⟨579, true, (9053/62500)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 2,3, false⟩, [42, 4, 63, 11, 24, 12], ⟨236, true, (170969/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 2,4, true⟩, [43, 5, 64, 12, 43], ⟨246, false, (526789/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 2,1, true⟩, [44, 6, 65, 13, 30, 24], ⟨126, true, (114319/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 4,1, true⟩, [45, 7, 66, 14, 46, 23], ⟨146, false, (6397/15625)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 2,9, false⟩, [46, 5, 34, 69, 46], ⟨279, false, (603389/1000000)⟩⟩, ⟨.barycentric ⟨(2,7,9), 6, 0,1, true⟩, [0, 34, 68, 26, 78, 31, 73], ⟨16, true, (8171/62500)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,9, true⟩, [45, 15, 65, 68, 18, 33, 31], ⟨279, true, (417413/1000000)⟩⟩]
def state79 : List Endpoint := [⟨279, true, (417413/1000000)⟩, ⟨16, true, (8171/62500)⟩, ⟨279, false, (603389/1000000)⟩, ⟨146, false, (6397/15625)⟩, ⟨126, true, (114319/1000000)⟩, ⟨246, false, (526789/1000000)⟩, ⟨236, true, (170969/1000000)⟩, ⟨579, true, (9053/62500)⟩] ++ kept79
theorem checked79 : replayWithCorners facts clauses kept79 steps79 = some state79 := by
  decide +kernel

def steps80 : List Step := [⟨.barycentric ⟨(3,4,5), 7, 1,6, false⟩, [46, 16, 66, 69, 65, 24, 23], ⟨167, true, (114157/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 6,9, true⟩, [47, 17, 67, 70, 26, 12, 11], ⟨679, true, (82151/500000)⟩⟩, ⟨.barycentric ⟨(5,6,8), 7, 2,3, false⟩, [46, 60, 61, 14, 32, 8, 75], ⟨237, true, (124469/1000000)⟩⟩, ⟨.polynomial 47, [66, 2], ⟨124, true, (714007/1000000)⟩⟩, ⟨.polynomial 48, [67, 2], ⟨249, true, (95519/125000)⟩⟩, ⟨.polynomial 51, [84, 82, 18], ⟨45, true, (188507/500000)⟩⟩, ⟨.polynomial 52, [85, 7, 30], ⟨14, true, (103111/250000)⟩⟩, ⟨.polynomial 54, [84, 81, 19], ⟨57, true, (327379/1000000)⟩⟩]
def state80 : List Endpoint := [⟨57, true, (327379/1000000)⟩, ⟨14, true, (103111/250000)⟩, ⟨45, true, (188507/500000)⟩, ⟨249, true, (95519/125000)⟩, ⟨124, true, (714007/1000000)⟩, ⟨237, true, (124469/1000000)⟩, ⟨679, true, (82151/500000)⟩, ⟨167, true, (114157/1000000)⟩] ++ state79
theorem checked80 : replayWithCorners facts clauses state79 steps80 = some state80 := by
  decide +kernel

def steps81 : List Step := [⟨.polynomial 55, [9, 82, 7], ⟨17, true, (337893/1000000)⟩⟩, ⟨.polynomial 56, [15, 13, 74], ⟨123, true, (23643/62500)⟩⟩, ⟨.polynomial 57, [16, 80, 35], ⟨239, true, (51217/125000)⟩⟩, ⟨.polynomial 72, [83, 33, 27], ⟨245, true, (35077/100000)⟩⟩, ⟨.polynomial 73, [61, 84, 12], ⟨479, false, (183041/500000)⟩⟩, ⟨.polynomial 61, [84, 83, 23], ⟨259, true, (66591/200000)⟩⟩, ⟨.polynomial 81, [83, 40, 23], ⟨134, true, (221113/500000)⟩⟩, ⟨.polynomial 62, [84, 30, 78], ⟨346, true, (295493/1000000)⟩⟩]
def state81 : List Endpoint := [⟨346, true, (295493/1000000)⟩, ⟨134, true, (221113/500000)⟩, ⟨259, true, (66591/200000)⟩, ⟨479, false, (183041/500000)⟩, ⟨245, true, (35077/100000)⟩, ⟨239, true, (51217/125000)⟩, ⟨123, true, (23643/62500)⟩, ⟨17, true, (337893/1000000)⟩] ++ state80
theorem checked81 : replayWithCorners facts clauses state80 steps81 = some state81 := by
  decide +kernel

def steps82 : List Step := [⟨.polynomial 64, [37, 45, 96, 11, 66], ⟨29, true, (62849/500000)⟩⟩, ⟨.polynomial 80, [48, 87, 6, 35, 66], ⟨236, true, (85579/500000)⟩⟩, ⟨.polynomial 75, [91, 13, 7, 35, 65], ⟨234, true, (144317/1000000)⟩⟩, ⟨.polynomial 6, [15, 89, 37, 48, 68], ⟨126, true, (114323/1000000)⟩⟩, ⟨.polynomial 7, [10, 60, 93, 87, 65], ⟨235, true, (227801/1000000)⟩⟩, ⟨.polynomial 76, [15, 93, 99, 9, 78], ⟨457, true, (24523/250000)⟩⟩, ⟨.polynomial 65, [94, 33, 17, 85, 27], ⟨479, true, (180223/1000000)⟩⟩, ⟨.polynomial 10, [103, 50, 98, 19, 77], ⟨129, true, (12673/125000)⟩⟩]
def state82 : List Endpoint := [⟨129, true, (12673/125000)⟩, ⟨479, true, (180223/1000000)⟩, ⟨457, true, (24523/250000)⟩, ⟨235, true, (227801/1000000)⟩, ⟨126, true, (114323/1000000)⟩, ⟨234, true, (144317/1000000)⟩, ⟨236, true, (85579/500000)⟩, ⟨29, true, (62849/500000)⟩] ++ state81
theorem checked82 : replayWithCorners facts clauses state81 steps82 = some state82 := by
  decide +kernel

def kept83 : List Endpoint := [⟨129, true, (12673/125000)⟩, ⟨479, true, (180223/1000000)⟩, ⟨457, true, (24523/250000)⟩, ⟨235, true, (227801/1000000)⟩, ⟨126, true, (114323/1000000)⟩, ⟨234, true, (144317/1000000)⟩, ⟨236, true, (85579/500000)⟩, ⟨29, true, (62849/500000)⟩, ⟨346, true, (295493/1000000)⟩, ⟨134, true, (221113/500000)⟩, ⟨259, true, (66591/200000)⟩, ⟨479, false, (183041/500000)⟩, ⟨245, true, (35077/100000)⟩, ⟨239, true, (51217/125000)⟩, ⟨17, true, (337893/1000000)⟩, ⟨57, true, (327379/1000000)⟩, ⟨14, true, (103111/250000)⟩, ⟨249, true, (95519/125000)⟩, ⟨124, true, (714007/1000000)⟩, ⟨237, true, (124469/1000000)⟩, ⟨679, true, (82151/500000)⟩, ⟨279, true, (417413/1000000)⟩, ⟨16, true, (8171/62500)⟩, ⟨146, false, (6397/15625)⟩, ⟨246, false, (526789/1000000)⟩, ⟨579, true, (9053/62500)⟩, ⟨469, true, (128353/500000)⟩, ⟨169, true, (1512/15625)⟩, ⟨246, true, (166717/500000)⟩, ⟨34, true, (370089/1000000)⟩, ⟨24, true, (192889/500000)⟩, ⟨156, true, (125277/1000000)⟩, ⟨149, true, (6679/62500)⟩, ⟨38, true, (58829/500000)⟩, ⟨358, true, (153987/500000)⟩, ⟨48, true, (308851/1000000)⟩, ⟨78, true, (122851/1000000)⟩, ⟨68, true, (67583/500000)⟩, ⟨568, false, (627687/1000000)⟩, ⟨259, false, (189/251)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨39, false, (2908323117/3465055000)⟩, ⟨35, false, (220/251)⟩, ⟨678, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨468, true, (279/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (109791801/251000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked83 : references state82 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 16, 17, 19, 20, 21, 22, 24, 25, 27, 29, 31, 35, 38, 42, 44, 45, 47, 51, 63, 64, 65, 66, 67, 68, 72, 73, 74, 75, 76, 77, 79, 80, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 96, 97, 99, 100, 103, 104, 105] = some kept83 := by decide +kernel

def steps83 : List Step := [⟨.polynomial 66, [9, 27, 54, 32, 23], ⟨139, true, (128799/1000000)⟩⟩, ⟨.polynomial 82, [61, 21, 22, 53, 12], ⟨267, true, (147779/1000000)⟩⟩, ⟨.polynomial 16, [19, 51, 2, 55, 41], ⟨149, true, (1069/10000)⟩⟩, ⟨.polynomial 18, [59, 31, 34, 8, 57, 15, 44], ⟨356, true, (112123/500000)⟩⟩, ⟨.polynomial 20, [58, 21, 31, 9, 3, 32, 45], ⟨369, true, (14601/100000)⟩⟩, ⟨.polynomial 68, [34, 64, 13, 12, 69, 18, 45], ⟨36, true, (125119/1000000)⟩⟩, ⟨.polynomial 21, [15, 65, 60, 23, 14, 6, 49], ⟨146, true, (188783/1000000)⟩⟩, ⟨.polynomial 22, [63, 66, 61, 17, 3, 7, 50], ⟨156, true, (6267/50000)⟩⟩]
def state83 : List Endpoint := [⟨156, true, (6267/50000)⟩, ⟨146, true, (188783/1000000)⟩, ⟨36, true, (125119/1000000)⟩, ⟨369, true, (14601/100000)⟩, ⟨356, true, (112123/500000)⟩, ⟨149, true, (1069/10000)⟩, ⟨267, true, (147779/1000000)⟩, ⟨139, true, (128799/1000000)⟩] ++ kept83
theorem checked83 : replayWithCorners facts clauses kept83 steps83 = some state83 := by
  decide +kernel

def steps84 : List Step := [⟨.polynomial 29, [61, 27, 18, 66, 25, 63, 50], ⟨379, true, (164647/1000000)⟩⟩, ⟨.polynomial 31, [43, 31, 72, 63, 42, 1, 55], ⟨168, true, (68199/500000)⟩⟩, ⟨.polynomial 69, [40, 37, 26, 69, 75, 36, 51], ⟨69, true, (113591/1000000)⟩⟩, ⟨.polynomial 83, [5, 33, 65], ⟨13, true, (69771/200000)⟩⟩, ⟨.polynomial 35, [76, 34, 5], ⟨14, true, (412519/1000000)⟩⟩, ⟨.polynomial 84, [35, 50, 3], ⟨18, true, (4023/10000)⟩⟩, ⟨.polynomial 38, [20, 18, 68], ⟨123, true, (378481/1000000)⟩⟩, ⟨.polynomial 39, [21, 74, 10], ⟨239, true, (51271/125000)⟩⟩]
def state84 : List Endpoint := [⟨239, true, (51271/125000)⟩, ⟨123, true, (378481/1000000)⟩, ⟨18, true, (4023/10000)⟩, ⟨14, true, (412519/1000000)⟩, ⟨13, true, (69771/200000)⟩, ⟨69, true, (113591/1000000)⟩, ⟨168, true, (68199/500000)⟩, ⟨379, true, (164647/1000000)⟩] ++ state83
theorem checked84 : replayWithCorners facts clauses state83 steps84 = some state84 := by
  decide +kernel

def steps85 : List Step := [⟨.polynomial 41, [76, 14, 68], ⟨246, true, (333779/1000000)⟩⟩, ⟨.polynomial 79, [75, 72, 19], ⟨345, true, (71023/250000)⟩⟩, ⟨.polynomial 44, [76, 9, 19], ⟨349, true, (43787/100000)⟩⟩, ⟨.polynomial 85, [1], ⟨135, false, (178977/250000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 5,7, true⟩, [65, 15, 9, 14, 35, 75, 45], ⟨567, true, (141501/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,9, false⟩, [65, 75, 25, 27, 38, 2, 18], ⟨469, true, (64211/250000)⟩⟩, ⟨.barycentric ⟨(2,4,6), 7, 4,1, false⟩, [46, 74, 20, 82, 40, 15], ⟨147, true, (159379/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,6), 7, 4,9, false⟩, [47, 75, 21, 83, 40, 1], ⟨479, true, (180247/1000000)⟩⟩]
def state85 : List Endpoint := [⟨479, true, (180247/1000000)⟩, ⟨147, true, (159379/1000000)⟩, ⟨469, true, (64211/250000)⟩, ⟨567, true, (141501/1000000)⟩, ⟨135, false, (178977/250000)⟩, ⟨349, true, (43787/100000)⟩, ⟨345, true, (71023/250000)⟩, ⟨246, true, (333779/1000000)⟩] ++ state84
theorem checked85 : replayWithCorners facts clauses state84 steps85 = some state85 := by
  decide +kernel

def kept86 : List Endpoint := [⟨479, true, (180247/1000000)⟩, ⟨147, true, (159379/1000000)⟩, ⟨469, true, (64211/250000)⟩, ⟨567, true, (141501/1000000)⟩, ⟨135, false, (178977/250000)⟩, ⟨246, true, (333779/1000000)⟩, ⟨239, true, (51271/125000)⟩, ⟨123, true, (378481/1000000)⟩, ⟨18, true, (4023/10000)⟩, ⟨14, true, (412519/1000000)⟩, ⟨13, true, (69771/200000)⟩, ⟨267, true, (147779/1000000)⟩, ⟨235, true, (227801/1000000)⟩, ⟨234, true, (144317/1000000)⟩, ⟨259, true, (66591/200000)⟩, ⟨17, true, (337893/1000000)⟩, ⟨249, true, (95519/125000)⟩, ⟨124, true, (714007/1000000)⟩, ⟨679, true, (82151/500000)⟩, ⟨279, true, (417413/1000000)⟩, ⟨358, true, (153987/500000)⟩, ⟨48, true, (308851/1000000)⟩, ⟨78, true, (122851/1000000)⟩, ⟨68, true, (67583/500000)⟩, ⟨568, false, (627687/1000000)⟩, ⟨249, false, (220/251)⟩, ⟨678, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨468, true, (279/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked86 : references state85 [0, 1, 2, 3, 4, 7, 8, 9, 10, 11, 12, 22, 27, 29, 34, 38, 41, 42, 44, 45, 58, 59, 60, 61, 62, 64, 71, 72, 73, 74, 75, 76, 78, 79, 81, 83, 84, 85, 86, 87, 88, 89, 90] = some kept86 := by decide +kernel

def steps86 : List Step := [⟨.barycentric ⟨(2,4,9), 6, 2,3, false⟩, [25, 2, 35, 5, 13, 6], ⟨236, true, (171509/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 2,9, false⟩, [26, 1, 20, 37, 26], ⟨279, false, (37703/62500)⟩⟩, ⟨.barycentric ⟨(2,7,9), 6, 0,1, true⟩, [0, 20, 37, 13, 43, 17, 40], ⟨16, true, (65377/500000)⟩⟩, ⟨.barycentric ⟨(5,6,8), 7, 2,3, false⟩, [27, 29, 30, 6, 15, 2, 40], ⟨237, true, (31151/250000)⟩⟩]
def state86 : List Endpoint := [⟨237, true, (31151/250000)⟩, ⟨16, true, (65377/500000)⟩, ⟨279, false, (37703/62500)⟩, ⟨236, true, (171509/1000000)⟩] ++ kept86
theorem checked86 : replayWithCorners facts clauses kept86 steps86 = some state86 := by
  decide +kernel

def factor0 : Polynomial := [(1,[2, 5]), (-1,[0, 2]), ((-69771/200000),[])]
def factor1 : Polynomial := [(-1,[4, 11]), (1,[0, 4]), (1,[10]), (-1,[0, 10]), ((-347/500),[])]
def factor2 : Polynomial := [(1,[5, 10]), (-1,[0, 10]), ((-4023/10000),[])]
def factor3 : Polynomial := [(1,[5]), (-1,[0]), ((-412519/1000000),[])]
def factor4 : Polynomial := [(1,[2, 13]), (-1,[1, 13]), ((-51271/125000),[])]
def factor5 : Polynomial := [(1,[2, 5]), (-1,[1, 5]), ((-378481/1000000),[])]
def factor6 : Polynomial := [(1,[13]), (-1,[1, 13]), (-1,[3, 12]), (1,[1, 3]), ((-95519/125000),[])]
def factor7 : Polynomial := [(1,[5]), (-1,[1, 5]), (1,[1, 3]), ((-714007/1000000),[])]
def factor8 : Polynomial := [(1,[4, 13]), (-1,[1, 13]), (-1,[12]), (1,[1]), ((-66591/200000),[])]
def factor9 : Polynomial := [(-1,[4, 11]), (1,[2, 11]), (1,[10]), (-1,[2]), ((-153987/500000),[])]
def factor10 : Polynomial := [(-1,[4, 5]), (1,[2, 5]), (-1,[2]), ((178977/250000),[])]
def factor11 : Polynomial := [(1,[4, 13]), (1,[5, 12]), (-1,[4, 5]), (-1,[12]), ((-93/1000),[])]
def factor12 : Polynomial := [(1,[5, 6]), (-1,[0, 6]), ((-65377/500000),[])]
def factor13 : Polynomial := [(-1,[2, 7]), (-1,[5, 6]), (1,[2, 5]), ((-93/1000),[])]
def factor14 : Polynomial := [(-1,[6, 11]), (1,[0, 6]), (1,[7, 10]), (-1,[0, 10]), ((-67583/500000),[])]
def factor15 : Polynomial := [(1,[2, 9]), (-1,[1, 9]), ((-31151/250000),[])]
def factor16 : Polynomial := [(1,[5, 8]), (-1,[0, 8]), ((-337893/1000000),[])]
def factor17 : Polynomial := [(-1,[9]), (-1,[5, 8]), (1,[5]), (1,[3, 8]), ((-159379/1000000),[])]
def factor18 : Polynomial := [(-1,[8, 11]), (1,[0, 8]), (1,[9, 10]), (-1,[0, 10]), ((-122851/1000000),[])]
def factor19 : Polynomial := [(1,[7]), (-1,[0]), (-1,[3, 6]), (1,[0, 6]), ((-93/1000),[])]
def factor20 : Polynomial := [(1,[6, 13]), (-1,[1, 13]), (-1,[7, 12]), (1,[1, 7]), ((-93/1000),[])]
def factor21 : Polynomial := [(-1,[4, 9]), (1,[2, 9]), (1,[8]), (-1,[2]), ((-93/1000),[])]
def factor22 : Polynomial := [(1,[5]),(-1,[3])]
def factor23 : Polynomial := [(1,[3]), (-1,[11]), (-1,[2, 3]), (1,[2, 11]), ((-93/1000),[])]
def factor24 : Polynomial := [(1,[5, 12]), (-1,[0, 12]), ((-93/1000),[])]
def factor25 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor26 : Polynomial := [(1,[4]),(-1,[3])]
def factor27 : Polynomial := [(1,[3]),(-1,[3,1]),(-93/250,[])]
namespace CoordinateRelation28
def rel : Relation := Relation.quad (0,2,4,6) [7] false
end CoordinateRelation28
def factor28 : Polynomial := [(1,[1, 3]), (-1,[0, 1]), (1,[7]), (-1,[3, 6]), (1,[0, 6]), ((-449/1000),[])]
def factor29 : Polynomial := [(-1,[0, 1]), (1,[0, 2]), ((-93/1000),[])]
def factor30 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor31 : Polynomial := [(-1,[11]), (1,[0]), (1,[3, 10]), (-1,[0, 10]), ((-308851/1000000),[])]
def factor32 : Polynomial := [(1,[5, 12]), (-1,[0, 12]), ((-93/1000),[])]
def factor33 : Polynomial := [(1,[2, 11]), (-1,[1, 11]), ((-93/1000),[])]
def factor34 : Polynomial := [(-1,[11]), (1,[2, 11]), (1,[3, 10]), (-1,[2, 3]), ((-93/1000),[])]
def factor35 : Polynomial := [(1,[6, 11]), (-1,[3, 6]), (-1,[11]), (-1,[7, 10]), (1,[7]), (1,[3, 10]), ((-279/1000),[])]
def factor36 : Polynomial := [(1,[8, 11]), (-1,[3, 8]), (-1,[11]), (-1,[9, 10]), (1,[9]), (1,[3, 10]), ((-93/1000),[])]
def factor37 : Polynomial := [(1,[6, 9]), (-1,[3, 6]), (-1,[9]), (-1,[7, 8]), (1,[7]), (1,[3, 8]), ((-93/1000),[])]
def factor38 : Polynomial := [(1,[9]), (-1,[1, 9]), (-1,[3, 8]), (1,[1, 3]), ((-93/1000),[])]
def factor39 : Polynomial := [(1,[7]), (-1,[1, 7]), (-1,[3, 6]), (1,[1, 3]), ((-333779/1000000),[])]
def factor40 : Polynomial := [(1,[0, 2]), (-1,[0, 1]), ((-93/1000),[])]
def factor41 : Polynomial := [(1,[2, 11]), (-1,[1, 11]), ((-93/1000),[])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13, factor14, factor15, factor16, factor17, factor18, factor19, factor20, factor21, factor22, factor23, factor24, factor25, factor26, factor27, factor28, factor29, factor30, factor31, factor32, factor33, factor34, factor35, factor36, factor37, factor38, factor39, factor40, factor41]
theorem coordinateFactors_hold (p : MixedPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state86, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
  · have he := hb (⟨13, true, (69771/200000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,1) true hs (by decide) (by decide +kernel)
    change (((69771/200000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,1)) at he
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
  · have he := hb (⟨18, true, (4023/10000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,8) false hs (by decide) (by decide +kernel)
    change (((4023/10000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,8)) at he
    rw [← hsg] at he
    unfold factor2
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨14, true, (412519/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,1) true hs (by decide) (by decide +kernel)
    change (((412519/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,1)) at he
    rw [← hsg] at he
    unfold factor3
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨239, true, (51271/125000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,9) true hs (by decide) (by decide +kernel)
    change (((51271/125000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,9)) at he
    rw [← hsg] at he
    unfold factor4
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨123, true, (378481/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,1) true hs (by decide) (by decide +kernel)
    change (((378481/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,1)) at he
    rw [← hsg] at he
    unfold factor5
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨249, true, (95519/125000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,9) true hs (by decide) (by decide +kernel)
    change (((95519/125000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,9)) at he
    rw [← hsg] at he
    unfold factor6
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨124, true, (714007/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,1) true hs (by decide) (by decide +kernel)
    change (((714007/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,1)) at he
    rw [← hsg] at he
    unfold factor7
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨259, true, (66591/200000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,5,9) true hs (by decide) (by decide +kernel)
    change (((66591/200000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,5,9)) at he
    rw [← hsg] at he
    unfold factor8
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨358, true, (153987/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,5,8) false hs (by decide) (by decide +kernel)
    change (((153987/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,5,8)) at he
    rw [← hsg] at he
    unfold factor9
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨135, false, (178977/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,5,1) true hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (3,5,1)) ≤ (((178977/250000):ℚ):ℝ) at he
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
  · have he := hb (⟨16, true, (65377/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,6) false hs (by decide) (by decide +kernel)
    change (((65377/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,6)) at he
    rw [← hsg] at he
    unfold factor12
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨136, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,1,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,1,6)) at he
    rw [← hsg] at he
    unfold factor13
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨68, true, (67583/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,6,8) false hs (by decide) (by decide +kernel)
    change (((67583/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,6,8)) at he
    rw [← hsg] at he
    unfold factor14
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨237, true, (31151/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,7) true hs (by decide) (by decide +kernel)
    change (((31151/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,7)) at he
    rw [← hsg] at he
    unfold factor15
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨17, true, (337893/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,7) false hs (by decide) (by decide +kernel)
    change (((337893/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,7)) at he
    rw [← hsg] at he
    unfold factor16
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨147, true, (159379/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,7) true hs (by decide) (by decide +kernel)
    change (((159379/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,7)) at he
    rw [← hsg] at he
    unfold factor17
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨78, true, (122851/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,7,8) false hs (by decide) (by decide +kernel)
    change (((122851/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,7,8)) at he
    rw [← hsg] at he
    unfold factor18
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨46, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,6)) at he
    rw [← hsg] at he
    unfold factor19
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨269, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,6,9) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,6,9)) at he
    rw [← hsg] at he
    unfold factor20
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨357, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,5,7) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,5,7)) at he
    rw [← hsg] at he
    unfold factor21
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.1
    unfold factor22
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.projected_budgets.2.t4
    unfold factor23
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t8
    unfold factor24
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t1
    unfold factor25
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.contact_order
    unfold factor26
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.simple_cap_costs.1
    unfold factor27
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    nlinarith only [he]
  · have hr := quad_cost_clause p.domain hs (0,2,4,6) [7] false (by decide +kernel)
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
  · have he := hb (⟨48, true, (308851/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,8) false hs (by decide) (by decide +kernel)
    change (((308851/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,8)) at he
    rw [← hsg] at he
    unfold factor31
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨19, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,9)) at he
    rw [← hsg] at he
    unfold factor32
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨238, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,8) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,8)) at he
    rw [← hsg] at he
    unfold factor33
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨348, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,8) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,8)) at he
    rw [← hsg] at he
    unfold factor34
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨468, true, (279/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,6,8) true hs (by decide) (by decide +kernel)
    change (((279/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,6,8)) at he
    rw [← hsg] at he
    unfold factor35
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨478, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,7,8) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,7,8)) at he
    rw [← hsg] at he
    unfold factor36
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨467, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,6,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,6,7)) at he
    rw [← hsg] at he
    unfold factor37
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨247, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,7)) at he
    rw [← hsg] at he
    unfold factor38
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨246, true, (333779/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,6) true hs (by decide) (by decide +kernel)
    change (((333779/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,6)) at he
    rw [← hsg] at he
    unfold factor39
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.projected_budgets.2.t2
    unfold factor40
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t3
    unfold factor41
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]

def terminalBox : Box := [((25193/200000),(10963/25000)), ((63157/500000),(43019/100000)), ((281899/500000),(864017/1000000)), ((464459/1000000),(160173/200000)), ((464459/1000000),(160173/200000)), ((641633/1000000),(34489/40000)), ((43771/200000),(418211/1000000)), ((30637/100000),(134293/250000)), ((147307/250000),(864151/1000000)), ((289827/1000000),(643589/1000000)), ((41099/50000),1), ((25193/200000),(45313/100000)), ((63157/500000),(372157/1000000)), ((87417/100000),1)]

def box0 : Box := [((31/251),(57997/125000)), ((31/251),(466327/1000000)), ((533673/1000000),(220/251)), ((23343/55000),(220/251)), ((23343/55000),(220/251)), ((67003/125000),(220/251)), ((31/251),(6459/12500)), ((25367/100000),(161721/250000)), ((370523/1000000),(220/251)), ((9669/62500),(736399/1000000)), ((91767/125000),1), ((31/251),(553493/1000000)), ((31/251),(31657/55000)), ((702049/1000000),1)]
def cutGroup0 : List Cut := [⟨0,0,false,(478483/1000000)⟩, ⟨1,10,true,(91767/125000)⟩, ⟨1,11,false,(553493/1000000)⟩, ⟨2,0,false,(94839/200000)⟩, ⟨3,0,false,(57997/125000)⟩, ⟨3,5,true,(67003/125000)⟩, ⟨4,1,false,(466327/1000000)⟩, ⟨4,2,true,(533673/1000000)⟩]
theorem cutCheck0 : refineBox coordinateFactors BoundsRmpppm.Stage1.terminalBox cutGroup0 = some box0 := by
  decide +kernel

def box1 : Box := [((31/251),(57997/125000)), ((31/251),(222341/500000)), ((277659/500000),(220/251)), ((23343/55000),(220/251)), ((22823/50000),(51897/62500)), ((145973/250000),(220/251)), ((31/251),(6459/12500)), ((25367/100000),(161721/250000)), ((370523/1000000),(220/251)), ((9669/62500),(736399/1000000)), ((404287/500000),1), ((31/251),(553493/1000000)), ((31/251),(388203/1000000)), ((869129/1000000),1)]
def cutGroup1 : List Cut := [⟨5,1,false,(222341/500000)⟩, ⟨5,2,true,(277659/500000)⟩, ⟨6,12,false,(388203/1000000)⟩, ⟨6,13,true,(869129/1000000)⟩, ⟨7,5,true,(145973/250000)⟩, ⟨8,4,true,(22823/50000)⟩, ⟨9,10,true,(404287/500000)⟩, ⟨10,4,false,(51897/62500)⟩]
theorem cutCheck1 : refineBox coordinateFactors box0 cutGroup1 = some box1 := by
  decide +kernel

def box2 : Box := [((31/251),(57997/125000)), ((31/251),(222341/500000)), ((277659/500000),(220/251)), ((23343/55000),(220/251)), ((22823/50000),(51897/62500)), ((145973/250000),(86843/100000)), ((87763/500000),(513379/1000000)), ((258671/1000000),(117683/200000)), ((453593/1000000),(220/251)), ((165479/1000000),(17903/25000)), ((404287/500000),1), ((31/251),(553493/1000000)), ((31/251),(388203/1000000)), ((869129/1000000),1)]
def cutGroup2 : List Cut := [⟨11,5,false,(86843/100000)⟩, ⟨12,6,true,(87763/500000)⟩, ⟨13,6,false,(513379/1000000)⟩, ⟨13,7,false,(117683/200000)⟩, ⟨14,7,true,(258671/1000000)⟩, ⟨15,9,true,(165479/1000000)⟩, ⟨16,8,true,(453593/1000000)⟩, ⟨17,9,false,(17903/25000)⟩]
theorem cutCheck2 : refineBox coordinateFactors box1 cutGroup2 = some box2 := by
  decide +kernel

def box3 : Box := [((31/251),(57997/125000)), ((31211/250000),(222341/500000)), ((277659/500000),(218789/250000)), ((23343/55000),(86843/100000)), ((22823/50000),(51897/62500)), ((145973/250000),(86843/100000)), ((43301/200000),(513379/1000000)), ((269323/1000000),(117683/200000)), ((577523/1000000),(220/251)), ((61589/250000),(17903/25000)), ((404287/500000),1), ((31/251),(553493/1000000)), ((31211/250000),(388203/1000000)), ((869129/1000000),1)]
def cutGroup3 : List Cut := [⟨18,9,true,(61589/250000)⟩, ⟨19,7,true,(269323/1000000)⟩, ⟨20,6,true,(43301/200000)⟩, ⟨21,8,true,(577523/1000000)⟩, ⟨22,3,false,(86843/100000)⟩, ⟨23,2,false,(218789/250000)⟩, ⟨24,12,true,(31211/250000)⟩, ⟨25,1,true,(31211/250000)⟩]
theorem cutCheck3 : refineBox coordinateFactors box2 cutGroup3 = some box3 := by
  decide +kernel

def box4 : Box := [((30987/250000),(455911/1000000)), ((124919/1000000),(222341/500000)), ((277659/500000),(218789/250000)), ((425067/1000000),(51897/62500)), ((22823/50000),(51897/62500)), ((145973/250000),(86843/100000)), ((43301/200000),(513379/1000000)), ((287713/1000000),(117683/200000)), ((577523/1000000),(220/251)), ((61589/250000),(17903/25000)), ((404287/500000),1), ((31/251),(521501/1000000)), ((124919/1000000),(388203/1000000)), ((869129/1000000),1)]
def cutGroup4 : List Cut := [⟨26,3,false,(51897/62500)⟩, ⟨27,3,true,(425067/1000000)⟩, ⟨28,7,true,(287713/1000000)⟩, ⟨29,0,true,(30987/250000)⟩, ⟨30,1,true,(124919/1000000)⟩, ⟨31,11,false,(521501/1000000)⟩, ⟨3,0,false,(455911/1000000)⟩, ⟨32,12,true,(124919/1000000)⟩]
theorem cutCheck4 : refineBox coordinateFactors box3 cutGroup4 = some box4 := by
  decide +kernel

def box5 : Box := [((30987/250000),(455911/1000000)), ((124919/1000000),(219667/500000)), ((560741/1000000),(434173/500000)), ((425067/1000000),(51897/62500)), ((228937/500000),(51897/62500)), ((622839/1000000),(86843/100000)), ((43301/200000),(513379/1000000)), ((287713/1000000),(117683/200000)), ((577523/1000000),(220/251)), ((61589/250000),(17903/25000)), ((404287/500000),1), ((3099/25000),(521501/1000000)), ((124919/1000000),(12059/31250)), ((174647/200000),1)]
def cutGroup5 : List Cut := [⟨33,11,true,(3099/25000)⟩, ⟨5,1,false,(219667/500000)⟩, ⟨5,2,true,(560741/1000000)⟩, ⟨6,12,false,(12059/31250)⟩, ⟨6,13,true,(174647/200000)⟩, ⟨7,5,true,(622839/1000000)⟩, ⟨8,4,true,(228937/500000)⟩, ⟨34,2,false,(434173/500000)⟩]
theorem cutCheck5 : refineBox coordinateFactors box4 cutGroup5 = some box5 := by
  decide +kernel

def box6 : Box := [((30987/250000),(455911/1000000)), ((124919/1000000),(219667/500000)), ((560741/1000000),(434173/500000)), ((223289/500000),(51897/62500)), ((228937/500000),(80987/100000)), ((622839/1000000),(27007/31250)), ((43301/200000),(9433/20000)), ((287713/1000000),(541647/1000000)), ((577523/1000000),(434173/500000)), ((61589/250000),(17903/25000)), ((815069/1000000),1), ((3099/25000),(29641/62500)), ((124919/1000000),(12059/31250)), ((174647/200000),1)]
def cutGroup6 : List Cut := [⟨9,10,true,(815069/1000000)⟩, ⟨10,4,false,(80987/100000)⟩, ⟨11,5,false,(27007/31250)⟩, ⟨35,3,true,(223289/500000)⟩, ⟨35,11,false,(29641/62500)⟩, ⟨13,6,false,(9433/20000)⟩, ⟨13,7,false,(541647/1000000)⟩, ⟨36,8,false,(434173/500000)⟩]
theorem cutCheck6 : refineBox coordinateFactors box5 cutGroup6 = some box6 := by
  decide +kernel

def box7 : Box := [((30987/250000),(225247/500000)), ((124919/1000000),(219667/500000)), ((560741/1000000),(434173/500000)), ((223289/500000),(51897/62500)), ((228937/500000),(80987/100000)), ((622839/1000000),(27007/31250)), ((217919/1000000),(109719/250000)), ((287713/1000000),(541647/1000000)), ((23421/40000),(434173/500000)), ((275943/1000000),(663141/1000000)), ((815069/1000000),1), ((3099/25000),(29641/62500)), ((124919/1000000),(12059/31250)), ((174647/200000),1)]
def cutGroup7 : List Cut := [⟨17,9,false,(171321/250000)⟩, ⟨18,9,true,(49361/200000)⟩, ⟨37,9,false,(663141/1000000)⟩, ⟨19,0,false,(225247/500000)⟩, ⟨38,9,true,(275943/1000000)⟩, ⟨20,6,true,(217919/1000000)⟩, ⟨21,8,true,(23421/40000)⟩, ⟨39,6,false,(109719/250000)⟩]
theorem cutCheck7 : refineBox coordinateFactors box6 cutGroup7 = some box7 := by
  decide +kernel

def box8 : Box := [((31321/250000),(225247/500000)), ((125823/1000000),(219667/500000)), ((560741/1000000),(868133/1000000)), ((223289/500000),(80987/100000)), ((228937/500000),(80987/100000)), ((622839/1000000),(27007/31250)), ((217919/1000000),(109719/250000)), ((14869/50000),(541647/1000000)), ((23421/40000),(434173/500000)), ((275943/1000000),(663141/1000000)), ((815069/1000000),1), ((15637/125000),(29641/62500)), ((125823/1000000),(12059/31250)), ((174647/200000),1)]
def cutGroup8 : List Cut := [⟨40,0,true,(15637/125000)⟩, ⟨41,11,true,(15637/125000)⟩, ⟨23,2,false,(868133/1000000)⟩, ⟨24,12,true,(125823/1000000)⟩, ⟨25,1,true,(125823/1000000)⟩, ⟨26,3,false,(80987/100000)⟩, ⟨28,7,true,(14869/50000)⟩, ⟨29,0,true,(31321/250000)⟩]
theorem cutCheck8 : refineBox coordinateFactors box7 cutGroup8 = some box8 := by
  decide +kernel

def box9 : Box := [((31321/250000),(225247/500000)), ((25171/200000),(43019/100000)), ((281899/500000),(868133/1000000)), ((223289/500000),(80987/100000)), ((228937/500000),(80987/100000)), ((641633/1000000),(27007/31250)), ((217919/1000000),(109719/250000)), ((14869/50000),(541647/1000000)), ((23421/40000),(434173/500000)), ((275943/1000000),(663141/1000000)), ((815069/1000000),1), ((125289/1000000),(29641/62500)), ((25171/200000),(372157/1000000)), ((87417/100000),1)]
def cutGroup9 : List Cut := [⟨30,1,true,(25171/200000)⟩, ⟨32,12,true,(25171/200000)⟩, ⟨33,11,true,(125289/1000000)⟩, ⟨5,1,false,(43019/100000)⟩, ⟨5,2,true,(281899/500000)⟩, ⟨6,12,false,(372157/1000000)⟩, ⟨6,13,true,(87417/100000)⟩, ⟨7,5,true,(641633/1000000)⟩]
theorem cutCheck9 : refineBox coordinateFactors box8 cutGroup9 = some box9 := by
  decide +kernel

def box10 : Box := [((31321/250000),(225247/500000)), ((25171/200000),(43019/100000)), ((281899/500000),(864151/1000000)), ((464459/1000000),(80987/100000)), ((45881/100000),(160173/200000)), ((641633/1000000),(34489/40000)), ((217919/1000000),(109719/250000)), ((14869/50000),(134293/250000)), ((23421/40000),(434173/500000)), ((275943/1000000),(663141/1000000)), ((41099/50000),1), ((125289/1000000),(45313/100000)), ((25171/200000),(372157/1000000)), ((87417/100000),1)]
def cutGroup10 : List Cut := [⟨8,4,true,(45881/100000)⟩, ⟨34,2,false,(864151/1000000)⟩, ⟨9,10,true,(41099/50000)⟩, ⟨10,4,false,(160173/200000)⟩, ⟨11,5,false,(34489/40000)⟩, ⟨35,3,true,(464459/1000000)⟩, ⟨35,11,false,(45313/100000)⟩, ⟨13,7,false,(134293/250000)⟩]
theorem cutCheck10 : refineBox coordinateFactors box9 cutGroup10 = some box10 := by
  decide +kernel

def box11 : Box := [((25193/200000),(10963/25000)), ((25171/200000),(43019/100000)), ((281899/500000),(864151/1000000)), ((464459/1000000),(80987/100000)), ((45881/100000),(160173/200000)), ((641633/1000000),(34489/40000)), ((43771/200000),(418211/1000000)), ((14869/50000),(134293/250000)), ((147307/250000),(864151/1000000)), ((289827/1000000),(643589/1000000)), ((41099/50000),1), ((125289/1000000),(45313/100000)), ((25171/200000),(372157/1000000)), ((87417/100000),1)]
def cutGroup11 : List Cut := [⟨36,8,false,(864151/1000000)⟩, ⟨37,9,false,(643589/1000000)⟩, ⟨19,0,false,(10963/25000)⟩, ⟨38,9,true,(289827/1000000)⟩, ⟨20,6,true,(43771/200000)⟩, ⟨21,8,true,(147307/250000)⟩, ⟨39,6,false,(418211/1000000)⟩, ⟨40,0,true,(25193/200000)⟩]
theorem cutCheck11 : refineBox coordinateFactors box10 cutGroup11 = some box11 := by
  decide +kernel

def cutGroup12 : List Cut := [⟨41,11,true,(25193/200000)⟩, ⟨23,2,false,(864017/1000000)⟩, ⟨24,12,true,(63157/500000)⟩, ⟨25,1,true,(63157/500000)⟩, ⟨26,3,false,(160173/200000)⟩, ⟨26,4,true,(464459/1000000)⟩, ⟨28,7,true,(30637/100000)⟩]
theorem cutCheck12 : refineBox coordinateFactors box11 cutGroup12 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : MixedPlacement a h b c e f X) (hbox : BoundsRmpppm.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state86, e.Holds (areaVars W)) :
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

theorem phaseOne_box (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 7 3)
    (hbox : BoundsRmpppm.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAEP : OrientHolds true (Bracket.eval W (0,4,6)))
    (hBEQ : OrientHolds true (Bracket.eval W (2,4,7)))
    (hBFP : OrientHolds true (Bracket.eval W (2,5,6)))
    (hBHP : OrientHolds false (Bracket.eval W (2,1,6)))
    (hBPS : OrientHolds true (Bracket.eval W (2,6,9)))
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
  have hkept22 := retain_endpoints hstate21 retainChecked22
  have hstate22 := replayWithCorners_sound hs hx hr hkept22 checked22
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
  have hstate34 := replayWithCorners_sound hs hx hr hstate33 checked34
  have hkept35 := retain_endpoints hstate34 retainChecked35
  have hstate35 := replayWithCorners_sound hs hx hr hkept35 checked35
  have hstate36 := replayWithCorners_sound hs hx hr hstate35 checked36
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
  have hstate75 := replayWithCorners_sound hs hx hr hstate74 checked75
  have hkept76 := retain_endpoints hstate75 retainChecked76
  have hstate76 := replayWithCorners_sound hs hx hr hkept76 checked76
  have hstate77 := replayWithCorners_sound hs hx hr hstate76 checked77
  have hstate78 := replayWithCorners_sound hs hx hr hstate77 checked78
  have hkept79 := retain_endpoints hstate78 retainChecked79
  have hstate79 := replayWithCorners_sound hs hx hr hkept79 checked79
  have hstate80 := replayWithCorners_sound hs hx hr hstate79 checked80
  have hstate81 := replayWithCorners_sound hs hx hr hstate80 checked81
  have hstate82 := replayWithCorners_sound hs hx hr hstate81 checked82
  have hkept83 := retain_endpoints hstate82 retainChecked83
  have hstate83 := replayWithCorners_sound hs hx hr hkept83 checked83
  have hstate84 := replayWithCorners_sound hs hx hr hstate83 checked84
  have hstate85 := replayWithCorners_sound hs hx hr hstate84 checked85
  have hkept86 := retain_endpoints hstate85 retainChecked86
  have hstate86 := replayWithCorners_sound hs hx hr hkept86 checked86
  exact coordinate_bounds p hbox hs hstate86


end Stage0

namespace Stage1

def facts : List SFact := [Bracket.fact (0,4,7) false, Bracket.fact (7,9,4) false, Bracket.fact (6,9,3) false, Bracket.fact (7,9,3) true, Bracket.fact (6,8,1) true, Bracket.fact (2,7,8) false, Bracket.fact (6,8,9) true, Bracket.fact (5,6,8) true, Bracket.fact (4,6,9) false, Bracket.fact (3,5,6) true, Bracket.fact (2,7,9) true, Bracket.fact (2,6,8) false, Bracket.fact (2,1,7) false, Bracket.fact (2,5,7) false, Bracket.fact (2,4,6) true, Bracket.fact (0,7,9) true, Bracket.fact (0,6,9) true, Bracket.fact (0,5,7) false, Bracket.fact (0,3,7) true, Bracket.fact (0,5,6) false, Bracket.fact (0,4,6) true, Bracket.fact (2,4,7) true, Bracket.fact (2,5,6) true, Bracket.fact (2,1,6) false, Bracket.fact (2,6,9) true, Bracket.fact (3,5,7) false, Bracket.fact (5,7,8) true] ++ base

theorem signs_hold (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 7 3)
    (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAEP : OrientHolds true (Bracket.eval W (0,4,6)))
    (hBEQ : OrientHolds true (Bracket.eval W (2,4,7)))
    (hBFP : OrientHolds true (Bracket.eval W (2,5,6)))
    (hBHP : OrientHolds false (Bracket.eval W (2,1,6)))
    (hBPS : OrientHolds true (Bracket.eval W (2,6,9)))
    (hCFQ : OrientHolds false (Bracket.eval W (3,5,7)))
    (hFQR : OrientHolds true (Bracket.eval W (5,7,8))) : AllHold (SFact.Holds W) facts := by
  have hP := p.lower_in_radial_octagon
  have hQ := p.upper_in_radial_octagon
  let tb0 := Bracket.fact (0,5,6) false :: Bracket.fact (0,4,6) true :: Bracket.fact (2,4,7) true :: Bracket.fact (2,5,6) true :: Bracket.fact (2,1,6) false :: Bracket.fact (2,6,9) true :: Bracket.fact (3,5,7) false :: Bracket.fact (5,7,8) true :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) false hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,6) true hAEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,4,7) true hBEQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,5,6) true hBFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,1,6) false hBHP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,6,9) true hBPS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,5,7) false hCFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (5,7,8) true hFQR, base_holds p hc⟩⟩⟩⟩⟩⟩⟩⟩
  have hf0 : SFact.Holds W (Bracket.fact (0,3,7) true) := by
    apply Bracket.fact_intro (0,3,7) true
    have hl := p.domain.abs_clearance (a := 0) (b := 3) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 7 false
            [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((-129914982779/1000000000000))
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
            [(1,[4, 9]), (-1,[0, 4]), (-1,[8]), (1,[0, 8])] ((-5022947511/50000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb2 := (Bracket.fact (0,5,7) false) :: tb1
  have ht2 : AllHold (SFact.Holds W) tb2 :=
    List.forall_mem_cons.mpr ⟨hf1,ht1⟩
  have hf2 : SFact.Holds W (Bracket.fact (0,6,9) true) := by
    apply Bracket.fact_intro (0,6,9) true
    have hl := p.domain.abs_clearance (a := 0) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 6 9 false
            [(-1,[6, 13]), (1,[0, 6]), (1,[7, 12]), (-1,[0, 12])] ((-669677611/62500000000))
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
            [(-1,[8, 13]), (1,[0, 8]), (1,[9, 12]), (-1,[0, 12])] ((-180379314367/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb4 := (Bracket.fact (0,7,9) true) :: tb3
  have ht4 : AllHold (SFact.Holds W) tb4 :=
    List.forall_mem_cons.mpr ⟨hf3,ht3⟩
  have hf4 : SFact.Holds W (Bracket.fact (2,4,6) true) := by
    apply Bracket.fact_intro (2,4,6) true
    have hl := p.domain.abs_clearance (a := 2) (b := 4) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 6 false
            [(-1,[7]), (1,[1, 7]), (1,[3, 6]), (-1,[1, 3])] ((-6780217783/200000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb5 := (Bracket.fact (2,4,6) true) :: tb4
  have ht5 : AllHold (SFact.Holds W) tb5 :=
    List.forall_mem_cons.mpr ⟨hf4,ht4⟩
  have hf5 : SFact.Holds W (Bracket.fact (2,5,7) false) := by
    apply Bracket.fact_intro (2,5,7) false
    have hl := p.domain.abs_clearance (a := 2) (b := 5) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 5 7 true
            [(1,[4, 9]), (-1,[1, 9]), (-1,[8]), (1,[1])] ((3180974103/40000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb6 := (Bracket.fact (2,5,7) false) :: tb5
  have ht6 : AllHold (SFact.Holds W) tb6 :=
    List.forall_mem_cons.mpr ⟨hf5,ht5⟩
  have hf6 : SFact.Holds W (Bracket.fact (2,1,7) false) := by
    apply Bracket.fact_intro (2,1,7) false
    have hl := p.domain.abs_clearance (a := 2) (b := 1) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 1 7 true
            [(-1,[1, 9]), (-1,[5, 8]), (1,[1, 5])] ((-28340588273/125000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb7 := (Bracket.fact (2,1,7) false) :: tb6
  have ht7 : AllHold (SFact.Holds W) tb7 :=
    List.forall_mem_cons.mpr ⟨hf6,ht6⟩
  have hf7 : SFact.Holds W (Bracket.fact (2,6,8) false) := by
    apply Bracket.fact_intro (2,6,8) false
    have hl := p.domain.abs_clearance (a := 2) (b := 6) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 6 8 true
            [(1,[6, 11]), (-1,[1, 11]), (-1,[7, 10]), (1,[1, 7])] ((-8086390481/100000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb8 := (Bracket.fact (2,6,8) false) :: tb7
  have ht8 : AllHold (SFact.Holds W) tb8 :=
    List.forall_mem_cons.mpr ⟨hf7,ht7⟩
  have hf8 : SFact.Holds W (Bracket.fact (2,7,9) true) := by
    apply Bracket.fact_intro (2,7,9) true
    have hl := p.domain.abs_clearance (a := 2) (b := 7) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 7 9 false
            [(-1,[8, 13]), (1,[1, 13]), (1,[9, 12]), (-1,[1, 9])] ((-155845778751/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb9 := (Bracket.fact (2,7,9) true) :: tb8
  have ht9 : AllHold (SFact.Holds W) tb9 :=
    List.forall_mem_cons.mpr ⟨hf8,ht8⟩
  have hf9 : SFact.Holds W (Bracket.fact (3,5,6) true) := by
    apply Bracket.fact_intro (3,5,6) true
    have hl := p.domain.abs_clearance (a := 3) (b := 5) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 6 false
            [(-1,[4, 7]), (1,[2, 7]), (1,[6]), (-1,[2])] ((-23056217673/250000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb10 := (Bracket.fact (3,5,6) true) :: tb9
  have ht10 : AllHold (SFact.Holds W) tb10 :=
    List.forall_mem_cons.mpr ⟨hf9,ht9⟩
  have hf10 : SFact.Holds W (Bracket.fact (4,6,9) false) := by
    apply Bracket.fact_intro (4,6,9) false
    have hl := p.domain.abs_clearance (a := 4) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 6 9 true
            [(1,[6, 13]), (-1,[3, 6]), (-1,[13]), (-1,[7, 12]), (1,[7]), (1,[3, 12])] ((-174837022861/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb11 := (Bracket.fact (4,6,9) false) :: tb10
  have ht11 : AllHold (SFact.Holds W) tb11 :=
    List.forall_mem_cons.mpr ⟨hf10,ht10⟩
  have hf11 : SFact.Holds W (Bracket.fact (5,6,8) true) := by
    apply Bracket.fact_intro (5,6,8) true
    have hl := p.domain.abs_clearance (a := 5) (b := 6) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 6 8 false
            [(-1,[6, 11]), (1,[6]), (1,[4, 11]), (1,[7, 10]), (-1,[4, 7]), (-1,[10])] ((-47690593287/250000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb12 := (Bracket.fact (5,6,8) true) :: tb11
  have ht12 : AllHold (SFact.Holds W) tb12 :=
    List.forall_mem_cons.mpr ⟨hf11,ht11⟩
  have hf12 : SFact.Holds W (Bracket.fact (6,8,9) true) := by
    apply Bracket.fact_intro (6,8,9) true
    have hl := p.domain.abs_clearance (a := 6) (b := 8) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 6 8 9 false
            [(-1,[10, 13]), (1,[7, 10]), (1,[6, 13]), (1,[11, 12]), (-1,[6, 11]), (-1,[7, 12])] ((-16039255783/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb13 := (Bracket.fact (6,8,9) true) :: tb12
  have ht13 : AllHold (SFact.Holds W) tb13 :=
    List.forall_mem_cons.mpr ⟨hf12,ht12⟩
  let tb18 := (Bracket.fact (7,9,4) false) :: (Bracket.fact (6,9,3) false) :: (Bracket.fact (7,9,3) true) :: (Bracket.fact (6,8,1) true) :: (Bracket.fact (2,7,8) false) :: tb13
  have ht18 : AllHold (SFact.Holds W) tb18 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨3, .hull 6, .central true, .hull 5, false, false⟩, ⟨7, .hull 4, .central false, .hull 3, false, true⟩, ⟨2, .hull 4, .central true, .hull 3, false, true⟩, ⟨2, .central false, .hull 4, .hull 5, false, false⟩, ⟨4, .central true, .hull 2, .hull 3, false, false⟩]) ht13 (by rfl)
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

def seeds : List Endpoint := [⟨689, false, (28474102683/50000000000)⟩, ⟨568, false, (1617057801/2500000000)⟩, ⟨149, false, (212151772159/500000000000)⟩, ⟨138, false, (63157805719/100000000000)⟩, ⟨349, false, (39328381183/50000000000)⟩, ⟨346, false, (294866962603/500000000000)⟩, ⟨134, false, (5172689717/6250000000)⟩, ⟨345, false, (103151825647/200000000000)⟩, ⟨289, false, (436843/500000)⟩, ⟨129, false, (392954112111/1000000000000)⟩, ⟨128, false, (81055057417/100000000000)⟩, ⟨259, false, (674551/1000000)⟩, ⟨258, false, (33243662603/40000000000)⟩, ⟨125, false, (1199672403/1600000000)⟩, ⟨249, false, (436843/500000)⟩, ⟨246, false, (95067356419/200000000000)⟩, ⟨124, false, (5340464831/6250000000)⟩, ⟨245, false, (69/100)⟩, ⟨239, false, (737703/1000000)⟩, ⟨123, false, (25442638767/40000000000)⟩, ⟨18, false, (36813/50000)⟩, ⟨58, false, (174807/200000)⟩, ⟨15, false, (5896448649/10000000000)⟩, ⟨48, false, (6749/10000)⟩, ⟨14, false, (36813/50000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (8020598551/10000000000)⟩, ⟨13, false, (31807057821/50000000000)⟩, ⟨35, false, (10700775729/12500000000)⟩, ⟨34, false, (150318447973/200000000000)⟩, ⟨25, false, (592738401/1000000000)⟩, ⟨24, false, (11887943911/20000000000)⟩, ⟨678, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (22841043203/125000000000)⟩, ⟨478, true, (93/1000)⟩, ⟨469, true, (174837022861/1000000000000)⟩, ⟨468, true, (279/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨456, true, (16836505807/100000000000)⟩, ⟨145, true, (2078427553/12500000000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (279/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (19125817229/40000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨346, true, (279/1000)⟩, ⟨134, true, (244275826021/500000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (5520995469/50000000000)⟩, ⟨259, true, (279/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨125, true, (68655798157/200000000000)⟩, ⟨249, true, (347/500)⟩, ⟨247, true, (93/1000)⟩, ⟨246, true, (279/1000)⟩, ⟨124, true, (347/500)⟩, ⟨245, true, (279/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (279/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨48, true, (279/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨35, true, (13005896543/25000000000)⟩, ⟨34, true, (79201810053/250000000000)⟩, ⟨27, true, (11865021211/125000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : MixedPlacement a h b c e f X) (hbox : Stage0.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (6,8,9) true (28474102683/50000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 6 8 9 true
              [(1,[10, 13]), (-1,[7, 10]), (-1,[6, 13]), (-1,[11, 12]), (1,[6, 11]), (1,[7, 12])] ((28474102683/50000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (5,6,8) true (1617057801/2500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 6 8 true
              [(1,[6, 11]), (-1,[6]), (-1,[4, 11]), (-1,[7, 10]), (1,[4, 7]), (1,[10])] ((1617057801/2500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,1,9) false (212151772159/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 1 9 false
              [(1,[13]), (1,[5, 12]), (-1,[5]), (-1,[3, 12])] ((212151772159/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,1,8) false (63157805719/100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 1 8 false
              [(1,[2, 11]), (1,[5, 10]), (-1,[2, 5])] ((63157805719/100000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,9) true (39328381183/50000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 9 true
              [(1,[13]), (-1,[2, 13]), (-1,[3, 12]), (1,[2, 3])] ((39328381183/50000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,6) true (294866962603/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 6 true
              [(1,[7]), (-1,[2, 7]), (-1,[3, 6]), (1,[2, 3])] ((294866962603/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,1) true (5172689717/6250000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 1 true
              [(1,[5]), (-1,[2, 5]), (1,[2, 3])] ((5172689717/6250000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,5) true (103151825647/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 5 true
              [(1,[]), (-1,[2]), (-1,[3, 4]), (1,[2, 3])] ((103151825647/200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,8,9) true (436843/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 8 9 true
              [(1,[10, 13]), (-1,[1, 13]), (-1,[11, 12]), (1,[1, 11])] ((436843/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,1,9) false (392954112111/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 1 9 false
              [(1,[1, 13]), (1,[5, 12]), (-1,[1, 5])] ((392954112111/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,1,8) false (81055057417/100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 1 8 false
              [(1,[1, 11]), (1,[5, 10]), (-1,[1, 5])] ((81055057417/100000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,9) true (674551/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 5 9 true
              [(1,[4, 13]), (-1,[1, 13]), (-1,[12]), (1,[1])] ((674551/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,8) false (33243662603/40000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 5 8 false
              [(-1,[4, 11]), (1,[1, 11]), (1,[10]), (-1,[1])] ((33243662603/40000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,1) true (1199672403/1600000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 5 1 true
              [(1,[4, 5]), (-1,[1, 5]), (1,[1])] ((1199672403/1600000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,9) true (436843/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 9 true
              [(1,[13]), (-1,[1, 13]), (-1,[3, 12]), (1,[1, 3])] ((436843/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,6) true (95067356419/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 6 true
              [(1,[7]), (-1,[1, 7]), (-1,[3, 6]), (1,[1, 3])] ((95067356419/200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,1) true (5340464831/6250000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 1 true
              [(1,[5]), (-1,[1, 5]), (1,[1, 3])] ((5340464831/6250000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,5) true (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cap_seed hs (2,3,9) true (737703/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 3 9 true
              [(1,[2, 13]), (-1,[1, 13])] ((737703/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,1) true (25442638767/40000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 3 1 true
              [(1,[2, 5]), (-1,[1, 5])] ((25442638767/40000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,1,8) false (36813/50000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 1 8 false
              [(1,[5, 10]), (-1,[0, 10])] ((36813/50000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,8) false (174807/200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 5 8 false
              [(-1,[4, 11]), (1,[0, 4]), (1,[10]), (-1,[0, 10])] ((174807/200000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,1) true (5896448649/10000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 5 1 true
              [(1,[4, 5]), (-1,[0, 4])] ((5896448649/10000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,8) false (6749/10000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 4 8 false
              [(-1,[11]), (1,[0]), (1,[3, 10]), (-1,[0, 10])] ((6749/10000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,1) true (36813/50000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 4 1 true
              [(1,[5]), (-1,[0])] ((36813/50000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,5) true (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cap_seed hs (0,3,9) true (8020598551/10000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 9 true
              [(1,[2, 13]), (-1,[0, 2]), (1,[0, 12])] ((8020598551/10000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,1) true (31807057821/50000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 1 true
              [(1,[2, 5]), (-1,[0, 2])] ((31807057821/50000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,5) true (10700775729/12500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 5 true
              [(1,[2]), (-1,[0, 2]), (1,[0, 4])] ((10700775729/12500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,4) true (150318447973/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 4 true
              [(1,[2, 3]), (-1,[0, 2]), (1,[0])] ((150318447973/200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,5) true (592738401/1000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 5 true
              [(1,[1]), (-1,[0, 1]), (1,[0, 4])] ((592738401/1000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,4) true (11887943911/20000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 4 true
              [(1,[1, 3]), (-1,[0, 1]), (1,[0])] ((11887943911/20000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cost_seed p.domain hs (6,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (5,1,7) true (22841043203/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 1 7 false
              [(1,[4, 9]), (1,[5, 8]), (-1,[4, 5]), (-1,[8])] ((-22841043203/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (4,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (4,6,9) false (174837022861/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 6 9 true
              [(1,[6, 13]), (-1,[3, 6]), (-1,[13]), (-1,[7, 12]), (1,[7]), (1,[3, 12])] ((-174837022861/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (4,6,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (4,5,6) true (16836505807/100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 5 6 false
              [(-1,[4, 7]), (1,[3, 4]), (1,[7]), (1,[6]), (-1,[]), (-1,[3, 6])] ((-16836505807/100000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (4,5,1) true (2078427553/12500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 5 1 false
              [(-1,[4, 5]), (1,[3, 4]), (1,[5]), (-1,[])] ((-2078427553/12500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,1,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,5,1) true (19125817229/40000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 1 false
              [(-1,[4, 5]), (1,[2, 5]), (-1,[2])] ((-19125817229/40000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,6) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,4,1) true (244275826021/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 1 false
              [(-1,[5]), (1,[2, 5]), (-1,[2, 3])] ((-244275826021/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,6,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,1,9) false (5520995469/50000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 1 9 true
              [(-1,[1, 13]), (-1,[5, 12]), (1,[1, 5])] ((-5520995469/50000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,5,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,5,1) true (68655798157/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 5 1 false
              [(-1,[4, 5]), (1,[1, 5]), (-1,[1])] ((-68655798157/200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,4,9) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,6) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,1) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,1) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,8) false [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,7) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,1) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,3,5) true (13005896543/25000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 5 false
              [(-1,[2]), (1,[0, 2]), (-1,[0, 4])] ((-13005896543/25000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,3,4) true (79201810053/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 4 false
              [(-1,[2, 3]), (1,[0, 2]), (-1,[0])] ((-79201810053/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,2,7) true (11865021211/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 7 false
              [(-1,[1, 9]), (1,[0, 1]), (-1,[0, 8])] ((-11865021211/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,5) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def rel : Relation := Relation.fan (0,2,4) 7
def clause : Clause := [[(1,[24]), (-1,[27]), (-1,[247]), (-1,[47])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C0

namespace C1
def rel : Relation := Relation.fan (0,4,5) 6
def clause : Clause := [[(1,[45]), (-1,[46]), (-1,[456]), (-1,[56])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.fan (2,4,6) 7
def clause : Clause := [[(1,[246]), (-1,[247]), (-1,[467]), (-1,[267])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.fan (2,4,9) 6
def clause : Clause := [[(1,[249]), (-1,[246]), (-1,[469]), (-1,[269])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨0,2,3,5,8⟩
def clause : Clause := [[(-1,[23, 58]), (-1,[25, 38]), (1,[28, 35])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨0,3,4,5,6⟩
def clause : Clause := [[(-1,[34, 56]), (-1,[35, 46]), (1,[36, 45])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨0,4,5,6,8⟩
def clause : Clause := [[(1,[45, 68]), (-1,[46, 58]), (-1,[48, 56])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨2,4,1,6,9⟩
def clause : Clause := [[(-1,[124, 269]), (-1,[246, 129]), (1,[249, 126])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨3,2,4,1,8⟩
def clause : Clause := [[(1,[234, 138]), (-1,[123, 348]), (-1,[238, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨3,2,5,1,8⟩
def clause : Clause := [[(1,[235, 138]), (-1,[123, 358]), (-1,[238, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨4,0,2,5,7⟩
def clause : Clause := [[(1,[24, 457]), (-1,[45, 247]), (-1,[47, 245])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.plucker ⟨4,2,6,7,9⟩
def clause : Clause := [[(1,[246, 479]), (-1,[247, 469]), (-1,[249, 467])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.plucker ⟨1,0,3,5,9⟩
def clause : Clause := [[(-1,[13, 159]), (1,[15, 139]), (-1,[19, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.plucker ⟨1,2,3,5,6⟩
def clause : Clause := [[(1,[123, 156]), (-1,[125, 136]), (-1,[126, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.plucker ⟨8,0,2,3,5⟩
def clause : Clause := [[(-1,[28, 358]), (1,[38, 258]), (-1,[58, 238])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.plucker ⟨8,0,5,6,7⟩
def clause : Clause := [[(-1,[58, 678]), (-1,[68, 578]), (1,[78, 568])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.plucker ⟨9,2,4,5,1⟩
def clause : Clause := [[(-1,[249, 159]), (1,[259, 149]), (-1,[129, 459])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.six 0 4 2 3 1 6
def clause : Clause := [[(-1,[123, 46]), (-1,[136, 24]), (-1,[126, 34]), (1,[236, 14])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.six 2 4 0 3 5 7
def clause : Clause := [[(-1,[35, 247]), (-1,[357, 24]), (-1,[57, 234]), (1,[37, 245])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.six 2 4 3 5 1 6
def clause : Clause := [[(-1,[135, 246]), (-1,[156, 234]), (-1,[136, 245]), (1,[356, 124])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.six 2 4 3 5 1 7
def clause : Clause := [[(-1,[135, 247]), (-1,[157, 234]), (1,[137, 245]), (-1,[357, 124])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.six 2 9 3 4 1 6
def clause : Clause := [[(-1,[134, 269]), (1,[146, 239]), (-1,[136, 249]), (-1,[346, 129])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.six 3 5 0 2 4 7
def clause : Clause := [[(-1,[24, 357]), (-1,[247, 35]), (-1,[47, 235]), (1,[27, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.six 3 5 2 4 6 7
def clause : Clause := [[(-1,[246, 357]), (-1,[467, 235]), (1,[267, 345]), (-1,[247, 356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.six 3 1 0 4 5 6
def clause : Clause := [[(-1,[45, 136]), (1,[456, 13]), (-1,[56, 134]), (-1,[46, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.six 3 1 0 5 6 7
def clause : Clause := [[(-1,[56, 137]), (1,[567, 13]), (-1,[67, 135]), (-1,[57, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.six 3 1 2 4 6 9
def clause : Clause := [[(-1,[246, 139]), (1,[469, 123]), (-1,[269, 134]), (-1,[249, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.six 3 1 2 5 6 9
def clause : Clause := [[(-1,[256, 139]), (1,[569, 123]), (-1,[269, 135]), (-1,[259, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.six 3 6 2 4 1 9
def clause : Clause := [[(1,[124, 369]), (-1,[149, 236]), (-1,[129, 346]), (-1,[249, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.six 3 7 2 4 5 9
def clause : Clause := [[(1,[245, 379]), (-1,[459, 237]), (-1,[259, 347]), (-1,[249, 357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.six 5 7 2 3 4 1
def clause : Clause := [[(-1,[234, 157]), (1,[134, 257]), (-1,[124, 357]), (-1,[123, 457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.six 1 6 0 3 5 8
def clause : Clause := [[(1,[35, 168]), (-1,[358, 16]), (-1,[58, 136]), (-1,[38, 156])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.affine (0,2,4,7)
def clause : Clause := [[(1,[24]), (-1,[47]), (-1,[27]), (-1,[247])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.affine (0,3,4,7)
def clause : Clause := [[(1,[34]), (-1,[47]), (-1,[37]), (-1,[347])]]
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
def rel : Relation := Relation.affine (0,4,7,8)
def clause : Clause := [[(-1,[47]), (-1,[78]), (1,[48]), (-1,[478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.affine (0,5,6,7)
def clause : Clause := [[(-1,[56]), (-1,[67]), (1,[57]), (-1,[567])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C37

namespace C38
def rel : Relation := Relation.affine (2,3,1,6)
def clause : Clause := [[(1,[123]), (-1,[126]), (-1,[236]), (-1,[136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C38

namespace C39
def rel : Relation := Relation.affine (2,4,5,7)
def clause : Clause := [[(1,[245]), (-1,[257]), (-1,[247]), (-1,[457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C39

namespace C40
def rel : Relation := Relation.affine (2,4,6,7)
def clause : Clause := [[(1,[246]), (-1,[267]), (-1,[247]), (-1,[467])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C40

namespace C41
def rel : Relation := Relation.affine (2,5,6,9)
def clause : Clause := [[(-1,[256]), (-1,[269]), (1,[259]), (-1,[569])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C41

namespace C42
def rel : Relation := Relation.affine (3,4,5,7)
def clause : Clause := [[(1,[345]), (-1,[357]), (-1,[347]), (-1,[457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C42

namespace C43
def rel : Relation := Relation.affine (3,4,7,9)
def clause : Clause := [[(-1,[347]), (-1,[379]), (1,[349]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C43

namespace C44
def rel : Relation := Relation.supportPent (0,2,3,8,4) true
def clause : Clause := [(rel.index facts true).getD []]
end C44

namespace C45
def rel : Relation := Relation.supportPent (4,8,3,2,6) false
def clause : Clause := [(rel.index facts true).getD []]
end C45

namespace C46
def rel : Relation := Relation.supportPent (8,4,5,9,6) true
def clause : Clause := [(rel.index facts true).getD []]
end C46

namespace C47
def terms : SignedPoly := [((-10137/20000),[]), (1,[(2,4,1)]), (-1,[(4,6,7)]), (-1,[(1,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C47

namespace C48
def terms : SignedPoly := [((-10137/20000),[]), (1,[(2,4,9)]), (-1,[(4,6,7)]), (-1,[(9,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C48

namespace C49
def rel : Relation := Relation.fan (0,3,4) 7
def clause : Clause := [[(1,[34]), (-1,[37]), (-1,[347]), (-1,[47])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C49

namespace C50
def rel : Relation := Relation.fan (0,5,7) 6
def clause : Clause := [[(1,[57]), (-1,[56]), (-1,[567]), (-1,[67])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C50

namespace C51
def rel : Relation := Relation.fan (0,1,7) 6
def clause : Clause := [[(1,[17]), (-1,[16]), (-1,[167]), (-1,[67])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C51

namespace C52
def rel : Relation := Relation.fan (2,3,1) 6
def clause : Clause := [[(1,[123]), (-1,[236]), (-1,[136]), (-1,[126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C52

namespace C53
def rel : Relation := Relation.fan (2,3,9) 6
def clause : Clause := [[(1,[239]), (-1,[236]), (-1,[369]), (-1,[269])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C53

namespace C54
def rel : Relation := Relation.fan (2,4,5) 7
def clause : Clause := [[(1,[245]), (-1,[247]), (-1,[457]), (-1,[257])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C54

namespace C55
def rel : Relation := Relation.fan (2,5,9) 6
def clause : Clause := [[(1,[259]), (-1,[256]), (-1,[569]), (-1,[269])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C55

namespace C56
def rel : Relation := Relation.fan (3,4,6) 7
def clause : Clause := [[(1,[346]), (-1,[347]), (-1,[467]), (-1,[367])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C56

namespace C57
def rel : Relation := Relation.fan (3,5,8) 7
def clause : Clause := [[(1,[358]), (-1,[357]), (-1,[578]), (-1,[378])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C57

namespace C58
def rel : Relation := Relation.plucker ⟨2,0,4,1,9⟩
def clause : Clause := [[(-1,[24, 129]), (-1,[12, 249]), (1,[29, 124])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C58

namespace C59
def rel : Relation := Relation.plucker ⟨2,3,4,1,8⟩
def clause : Clause := [[(1,[234, 128]), (-1,[123, 248]), (-1,[238, 124])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C59

namespace C60
def rel : Relation := Relation.plucker ⟨1,2,4,5,9⟩
def clause : Clause := [[(-1,[124, 159]), (1,[125, 149]), (-1,[129, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C60

namespace C61
def rel : Relation := Relation.plucker ⟨1,3,4,6,9⟩
def clause : Clause := [[(-1,[134, 169]), (-1,[136, 149]), (1,[139, 146])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C61

namespace C62
def rel : Relation := Relation.plucker ⟨6,2,3,4,1⟩
def clause : Clause := [[(1,[236, 146]), (-1,[246, 136]), (-1,[126, 346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C62

namespace C63
def rel : Relation := Relation.plucker ⟨6,2,4,1,8⟩
def clause : Clause := [[(-1,[246, 168]), (-1,[126, 468]), (1,[268, 146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C63

namespace C64
def rel : Relation := Relation.six 2 4 3 1 6 9
def clause : Clause := [[(-1,[136, 249]), (-1,[169, 234]), (1,[369, 124]), (-1,[139, 246])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C64

namespace C65
def rel : Relation := Relation.six 2 9 0 3 4 6
def clause : Clause := [[(-1,[34, 269]), (-1,[346, 29]), (-1,[46, 239]), (1,[36, 249])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C65

namespace C66
def rel : Relation := Relation.six 5 7 0 2 3 8
def clause : Clause := [[(-1,[23, 578]), (-1,[238, 57]), (1,[38, 257]), (-1,[28, 357])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C66

namespace C67
def rel : Relation := Relation.six 5 7 2 3 4 9
def clause : Clause := [[(-1,[234, 579]), (1,[349, 257]), (-1,[249, 357]), (-1,[239, 457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C67

namespace C68
def rel : Relation := Relation.six 6 8 2 4 1 9
def clause : Clause := [[(1,[124, 689]), (-1,[149, 268]), (-1,[129, 468]), (-1,[249, 168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C68

namespace C69
def rel : Relation := Relation.affine (2,3,6,9)
def clause : Clause := [[(-1,[236]), (-1,[269]), (1,[239]), (-1,[369])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C69

namespace C70
def rel : Relation := Relation.affine (2,4,6,9)
def clause : Clause := [[(-1,[246]), (-1,[269]), (1,[249]), (-1,[469])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C70

namespace C71
def rel : Relation := Relation.affine (2,5,1,6)
def clause : Clause := [[(1,[125]), (-1,[126]), (-1,[256]), (-1,[156])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C71

namespace C72
def rel : Relation := Relation.affine (2,1,6,8)
def clause : Clause := [[(-1,[126]), (-1,[268]), (1,[128]), (-1,[168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C72

namespace C73
def rel : Relation := Relation.affine (2,6,7,9)
def clause : Clause := [[(-1,[267]), (1,[279]), (-1,[269]), (-1,[679])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C73

namespace C74
def rel : Relation := Relation.fan (0,4,1) 6
def clause : Clause := [[(1,[14]), (-1,[46]), (-1,[146]), (-1,[16])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C74

namespace C75
def rel : Relation := Relation.fan (2,4,1) 7
def clause : Clause := [[(1,[124]), (-1,[247]), (-1,[147]), (-1,[127])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C75

namespace C76
def rel : Relation := Relation.fan (2,4,9) 7
def clause : Clause := [[(1,[249]), (-1,[247]), (-1,[479]), (-1,[279])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C76

namespace C77
def rel : Relation := Relation.fan (2,5,1) 6
def clause : Clause := [[(1,[125]), (-1,[256]), (-1,[156]), (-1,[126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C77

namespace C78
def rel : Relation := Relation.fan (2,8,9) 6
def clause : Clause := [[(1,[289]), (-1,[268]), (-1,[689]), (-1,[269])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C78

namespace C79
def rel : Relation := Relation.fan (3,4,9) 7
def clause : Clause := [[(1,[349]), (-1,[347]), (-1,[479]), (-1,[379])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C79

namespace C80
def rel : Relation := Relation.plucker ⟨4,2,1,6,7⟩
def clause : Clause := [[(-1,[124, 467]), (1,[246, 147]), (-1,[247, 146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C80

namespace C81
def rel : Relation := Relation.plucker ⟨6,2,3,4,9⟩
def clause : Clause := [[(1,[236, 469]), (-1,[246, 369]), (-1,[269, 346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C81

namespace C82
def rel : Relation := Relation.plucker ⟨7,2,4,6,9⟩
def clause : Clause := [[(-1,[247, 679]), (1,[267, 479]), (-1,[279, 467])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C82

namespace C83
def rel : Relation := Relation.plucker ⟨9,2,3,4,5⟩
def clause : Clause := [[(-1,[239, 459]), (1,[249, 359]), (-1,[259, 349])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C83

namespace C84
def rel : Relation := Relation.six 2 4 3 5 7 9
def clause : Clause := [[(-1,[357, 249]), (-1,[579, 234]), (1,[379, 245]), (-1,[359, 247])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C84

namespace C85
def rel : Relation := Relation.six 2 9 3 5 1 6
def clause : Clause := [[(-1,[135, 269]), (1,[156, 239]), (-1,[136, 259]), (-1,[356, 129])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C85

namespace C86
def rel : Relation := Relation.six 2 9 4 1 6 7
def clause : Clause := [[(1,[146, 279]), (-1,[167, 249]), (-1,[467, 129]), (-1,[147, 269])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C86

namespace C87
def rel : Relation := Relation.six 4 7 0 2 1 6
def clause : Clause := [[(-1,[12, 467]), (-1,[126, 47]), (-1,[16, 247]), (1,[26, 147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C87

namespace C88
def rel : Relation := Relation.six 5 7 2 3 8 9
def clause : Clause := [[(-1,[238, 579]), (1,[389, 257]), (-1,[289, 357]), (-1,[239, 578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C88

namespace C89
def rel : Relation := Relation.six 6 9 0 2 4 1
def clause : Clause := [[(-1,[24, 169]), (1,[124, 69]), (-1,[14, 269]), (-1,[12, 469])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C89

namespace C90
def rel : Relation := Relation.six 6 9 0 3 5 8
def clause : Clause := [[(1,[35, 689]), (-1,[358, 69]), (-1,[58, 369]), (-1,[38, 569])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C90

namespace C91
def rel : Relation := Relation.affine (2,6,8,9)
def clause : Clause := [[(-1,[268]), (1,[289]), (-1,[269]), (-1,[689])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C91

namespace C92
def rel : Relation := Relation.supportPent (2,3,8,7,6) true
def clause : Clause := [(rel.index facts true).getD []]
end C92

namespace C93
def rel : Relation := Relation.supportPent (9,7,3,6,1) false
def clause : Clause := [(rel.index facts true).getD []]
end C93

namespace C94
def rel : Relation := Relation.fan (0,7,9) 6
def clause : Clause := [[(1,[79]), (-1,[67]), (-1,[679]), (-1,[69])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C94

namespace C95
def rel : Relation := Relation.plucker ⟨2,3,4,8,9⟩
def clause : Clause := [[(1,[234, 289]), (-1,[238, 249]), (-1,[239, 248])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C95

namespace C96
def rel : Relation := Relation.plucker ⟨6,2,4,1,9⟩
def clause : Clause := [[(-1,[246, 169]), (1,[126, 469]), (-1,[269, 146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C96

namespace C97
def rel : Relation := Relation.plucker ⟨7,0,2,4,9⟩
def clause : Clause := [[(1,[27, 479]), (-1,[47, 279]), (-1,[79, 247])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C97

namespace C98
def rel : Relation := Relation.plucker ⟨9,0,5,1,7⟩
def clause : Clause := [[(1,[59, 179]), (-1,[19, 579]), (-1,[79, 159])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C98

namespace C99
def rel : Relation := Relation.six 2 4 3 6 7 9
def clause : Clause := [[(1,[367, 249]), (-1,[679, 234]), (-1,[379, 246]), (-1,[369, 247])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C99

namespace C100
def rel : Relation := Relation.six 4 7 2 3 8 9
def clause : Clause := [[(-1,[238, 479]), (-1,[389, 247]), (1,[289, 347]), (-1,[239, 478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C100

namespace C101
def rel : Relation := Relation.six 6 7 0 5 1 9
def clause : Clause := [[(1,[15, 679]), (-1,[159, 67]), (-1,[19, 567]), (-1,[59, 167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C101

namespace C102
def rel : Relation := Relation.six 6 9 0 2 1 7
def clause : Clause := [[(-1,[12, 679]), (1,[127, 69]), (-1,[17, 269]), (-1,[27, 169])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C102

namespace C103
def rel : Relation := Relation.affine (3,4,6,7)
def clause : Clause := [[(1,[346]), (-1,[367]), (-1,[347]), (-1,[467])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C103

namespace C104
def rel : Relation := Relation.fan (0,3,1) 6
def clause : Clause := [[(1,[13]), (-1,[36]), (-1,[136]), (-1,[16])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C104

namespace C105
def rel : Relation := Relation.plucker ⟨6,5,1,7,9⟩
def clause : Clause := [[(1,[156, 679]), (-1,[567, 169]), (-1,[569, 167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C105

namespace C106
def rel : Relation := Relation.six 2 4 0 3 1 7
def clause : Clause := [[(-1,[13, 247]), (-1,[137, 24]), (-1,[17, 234]), (1,[37, 124])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C106

namespace C107
def rel : Relation := Relation.six 1 6 2 4 5 9
def clause : Clause := [[(-1,[245, 169]), (-1,[459, 126]), (-1,[259, 146]), (1,[249, 156])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C107

namespace C108
def rel : Relation := Relation.fan (2,1,8) 6
def clause : Clause := [[(1,[128]), (-1,[126]), (-1,[168]), (-1,[268])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C108

namespace C109
def rel : Relation := Relation.fan (2,7,9) 6
def clause : Clause := [[(1,[279]), (-1,[267]), (-1,[679]), (-1,[269])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C109

namespace C110
def rel : Relation := Relation.fan (3,4,1) 7
def clause : Clause := [[(1,[134]), (-1,[347]), (-1,[147]), (-1,[137])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C110

namespace C111
def rel : Relation := Relation.plucker ⟨7,2,4,1,6⟩
def clause : Clause := [[(-1,[247, 167]), (-1,[127, 467]), (1,[267, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C111

namespace C112
def rel : Relation := Relation.plucker ⟨9,2,4,6,7⟩
def clause : Clause := [[(-1,[249, 679]), (-1,[269, 479]), (1,[279, 469])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C112

namespace C113
def rel : Relation := Relation.six 2 1 0 3 4 6
def clause : Clause := [[(-1,[34, 126]), (-1,[346, 12]), (-1,[46, 123]), (1,[36, 124])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C113

namespace C114
def rel : Relation := Relation.six 5 7 2 3 1 8
def clause : Clause := [[(-1,[123, 578]), (1,[138, 257]), (-1,[128, 357]), (-1,[238, 157])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C114

namespace C115
def rel : Relation := Relation.six 6 7 2 3 8 9
def clause : Clause := [[(-1,[238, 679]), (-1,[389, 267]), (1,[289, 367]), (-1,[239, 678])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C115

namespace C116
def rel : Relation := Relation.affine (2,4,1,7)
def clause : Clause := [[(1,[124]), (-1,[127]), (-1,[247]), (-1,[147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C116

namespace C117
def rel : Relation := Relation.affine (2,4,7,9)
def clause : Clause := [[(-1,[247]), (-1,[279]), (1,[249]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C117

namespace C118
def rel : Relation := Relation.affine (4,6,8,9)
def clause : Clause := [[(-1,[468]), (1,[489]), (-1,[469]), (1,[689])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C118

namespace C119
def rel : Relation := Relation.fan (3,4,5) 7
def clause : Clause := [[(1,[345]), (-1,[347]), (-1,[457]), (-1,[357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C119

namespace C120
def rel : Relation := Relation.six 0 6 2 3 1 7
def clause : Clause := [[(-1,[123, 67]), (-1,[137, 26]), (1,[127, 36]), (-1,[237, 16])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C120

namespace C121
def rel : Relation := Relation.six 4 7 2 3 1 8
def clause : Clause := [[(-1,[123, 478]), (-1,[138, 247]), (1,[128, 347]), (-1,[238, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C121

namespace C122
def rel : Relation := Relation.six 6 9 2 3 4 5
def clause : Clause := [[(-1,[234, 569]), (-1,[345, 269]), (-1,[245, 369]), (1,[235, 469])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C122

namespace C123
def rel : Relation := Relation.affine (2,1,6,7)
def clause : Clause := [[(-1,[126]), (-1,[267]), (1,[127]), (-1,[167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C123

namespace C124
def rel : Relation := Relation.affine (3,4,1,7)
def clause : Clause := [[(1,[134]), (-1,[137]), (-1,[347]), (-1,[147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C124

namespace C125
def rel : Relation := Relation.plucker ⟨4,2,5,6,7⟩
def clause : Clause := [[(-1,[245, 467]), (1,[246, 457]), (-1,[247, 456])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C125

namespace C126
def rel : Relation := Relation.plucker ⟨6,2,4,1,7⟩
def clause : Clause := [[(-1,[246, 167]), (-1,[126, 467]), (1,[267, 146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C126

namespace C127
def rel : Relation := Relation.plucker ⟨6,2,4,7,9⟩
def clause : Clause := [[(-1,[246, 679]), (1,[267, 469]), (-1,[269, 467])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C127

namespace C128
def rel : Relation := Relation.plucker ⟨6,3,4,1,9⟩
def clause : Clause := [[(-1,[346, 169]), (-1,[136, 469]), (1,[369, 146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C128

namespace C129
def rel : Relation := Relation.plucker ⟨6,3,7,8,9⟩
def clause : Clause := [[(1,[367, 689]), (-1,[368, 679]), (-1,[369, 678])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C129

namespace C130
def rel : Relation := Relation.plucker ⟨7,2,3,4,6⟩
def clause : Clause := [[(-1,[237, 467]), (-1,[247, 367]), (1,[267, 347])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C130

namespace C131
def rel : Relation := Relation.plucker ⟨7,2,3,5,9⟩
def clause : Clause := [[(-1,[237, 579]), (1,[257, 379]), (-1,[279, 357])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C131

namespace C132
def rel : Relation := Relation.plucker ⟨9,3,5,6,7⟩
def clause : Clause := [[(1,[359, 679]), (-1,[369, 579]), (-1,[379, 569])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C132

namespace C133
def rel : Relation := Relation.six 4 7 2 3 6 9
def clause : Clause := [[(1,[236, 479]), (-1,[369, 247]), (-1,[269, 347]), (-1,[239, 467])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C133

namespace C134
def rel : Relation := Relation.affine (2,4,1,6)
def clause : Clause := [[(1,[124]), (-1,[126]), (-1,[246]), (-1,[146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C134

namespace C135
def rel : Relation := Relation.affine (1,6,7,9)
def clause : Clause := [[(1,[167]), (1,[179]), (-1,[169]), (-1,[679])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C135

namespace C136
def rel : Relation := Relation.supportPent (4,5,9,1,6) true
def clause : Clause := [(rel.index facts true).getD []]
end C136

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause, C63.clause, C64.clause, C65.clause, C66.clause, C67.clause, C68.clause, C69.clause, C70.clause, C71.clause, C72.clause, C73.clause, C74.clause, C75.clause, C76.clause, C77.clause, C78.clause, C79.clause, C80.clause, C81.clause, C82.clause, C83.clause, C84.clause, C85.clause, C86.clause, C87.clause, C88.clause, C89.clause, C90.clause, C91.clause, C92.clause, C93.clause, C94.clause, C95.clause, C96.clause, C97.clause, C98.clause, C99.clause, C100.clause, C101.clause, C102.clause, C103.clause, C104.clause, C105.clause, C106.clause, C107.clause, C108.clause, C109.clause, C110.clause, C111.clause, C112.clause, C113.clause, C114.clause, C115.clause, C116.clause, C117.clause, C118.clause, C119.clause, C120.clause, C121.clause, C122.clause, C123.clause, C124.clause, C125.clause, C126.clause, C127.clause, C128.clause, C129.clause, C130.clause, C131.clause, C132.clause, C133.clause, C134.clause, C135.clause, C136.clause]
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
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel false (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel true (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel true (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel true (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel true (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel false (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel false (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel true (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel false (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel true (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel false (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel false (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel false (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel false (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel true (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel true (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel true (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel false (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel false (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel true (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel true (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel false (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel true (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel true (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel true (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel true (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel true (by decide) (by decide +kernel)),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel true (by decide) (by decide +kernel)),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel true (by decide) (by decide +kernel)),
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel true (by decide) (by decide +kernel)),
    (by rw [← C37.index_eq]; exact equation_clause hs C37.rel true (by decide) (by decide +kernel)),
    (by rw [← C38.index_eq]; exact equation_clause hs C38.rel true (by decide) (by decide +kernel)),
    (by rw [← C39.index_eq]; exact equation_clause hs C39.rel true (by decide) (by decide +kernel)),
    (by rw [← C40.index_eq]; exact equation_clause hs C40.rel true (by decide) (by decide +kernel)),
    (by rw [← C41.index_eq]; exact equation_clause hs C41.rel false (by decide) (by decide +kernel)),
    (by rw [← C42.index_eq]; exact equation_clause hs C42.rel true (by decide) (by decide +kernel)),
    (by rw [← C43.index_eq]; exact equation_clause hs C43.rel false (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (0,2,3,8,4) true (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (4,8,3,2,6) false (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (8,4,5,9,6) true (by decide +kernel) (by decide +kernel),
    signed_clause hs C47.terms (by
      have hS := p.triangle_spread (i := 1) (j := 4) (k := 7) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 2) (b := 4) (c := 1) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 2) (b := 4) (c := 1) (x := 7) hs (by decide +kernel)) (Or.inr ⟨Bracket.read_sound (b := (6,7,2)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,4)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,1)) (sg := true) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 4)|+|sarea (W 6) (W 7) (W 1)| ≤ sarea (W 2) (W 4) (W 1) at hS
      have hb : 0 < sarea (W 6) (W 7) (W 4) := Bracket.read_sound (b := (6,7,4)) (sg := true) hs (by decide +kernel)
      have hc : 0 < sarea (W 6) (W 7) (W 1) := Bracket.read_sound (b := (6,7,1)) (sg := true) hs (by decide +kernel)
      rw [abs_of_pos hb,abs_of_pos hc] at hS
      norm_num [C47.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 4) (W 6) (W 7),sarea_cycle (W 1) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    signed_clause hs C48.terms (by
      have hS := p.triangle_spread (i := 1) (j := 4) (k := 6) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 2) (b := 4) (c := 9) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 2) (b := 4) (c := 9) (x := 7) hs (by decide +kernel)) (Or.inr ⟨Bracket.read_sound (b := (6,7,2)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,4)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,9)) (sg := true) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 4)|+|sarea (W 6) (W 7) (W 9)| ≤ sarea (W 2) (W 4) (W 9) at hS
      have hb : 0 < sarea (W 6) (W 7) (W 4) := Bracket.read_sound (b := (6,7,4)) (sg := true) hs (by decide +kernel)
      have hc : 0 < sarea (W 6) (W 7) (W 9) := Bracket.read_sound (b := (6,7,9)) (sg := true) hs (by decide +kernel)
      rw [abs_of_pos hb,abs_of_pos hc] at hS
      norm_num [C48.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 4) (W 6) (W 7),sarea_cycle (W 9) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    (by rw [← C49.index_eq]; exact equation_clause hs C49.rel true (by decide) (by decide +kernel)),
    (by rw [← C50.index_eq]; exact equation_clause hs C50.rel false (by decide) (by decide +kernel)),
    (by rw [← C51.index_eq]; exact equation_clause hs C51.rel false (by decide) (by decide +kernel)),
    (by rw [← C52.index_eq]; exact equation_clause hs C52.rel true (by decide) (by decide +kernel)),
    (by rw [← C53.index_eq]; exact equation_clause hs C53.rel true (by decide) (by decide +kernel)),
    (by rw [← C54.index_eq]; exact equation_clause hs C54.rel true (by decide) (by decide +kernel)),
    (by rw [← C55.index_eq]; exact equation_clause hs C55.rel true (by decide) (by decide +kernel)),
    (by rw [← C56.index_eq]; exact equation_clause hs C56.rel true (by decide) (by decide +kernel)),
    (by rw [← C57.index_eq]; exact equation_clause hs C57.rel false (by decide) (by decide +kernel)),
    (by rw [← C58.index_eq]; exact equation_clause hs C58.rel false (by decide) (by decide +kernel)),
    (by rw [← C59.index_eq]; exact equation_clause hs C59.rel false (by decide) (by decide +kernel)),
    (by rw [← C60.index_eq]; exact equation_clause hs C60.rel false (by decide) (by decide +kernel)),
    (by rw [← C61.index_eq]; exact equation_clause hs C61.rel false (by decide) (by decide +kernel)),
    (by rw [← C62.index_eq]; exact equation_clause hs C62.rel true (by decide) (by decide +kernel)),
    (by rw [← C63.index_eq]; exact equation_clause hs C63.rel true (by decide) (by decide +kernel)),
    (by rw [← C64.index_eq]; exact equation_clause hs C64.rel false (by decide) (by decide +kernel)),
    (by rw [← C65.index_eq]; exact equation_clause hs C65.rel true (by decide) (by decide +kernel)),
    (by rw [← C66.index_eq]; exact equation_clause hs C66.rel false (by decide) (by decide +kernel)),
    (by rw [← C67.index_eq]; exact equation_clause hs C67.rel true (by decide) (by decide +kernel)),
    (by rw [← C68.index_eq]; exact equation_clause hs C68.rel true (by decide) (by decide +kernel)),
    (by rw [← C69.index_eq]; exact equation_clause hs C69.rel false (by decide) (by decide +kernel)),
    (by rw [← C70.index_eq]; exact equation_clause hs C70.rel false (by decide) (by decide +kernel)),
    (by rw [← C71.index_eq]; exact equation_clause hs C71.rel true (by decide) (by decide +kernel)),
    (by rw [← C72.index_eq]; exact equation_clause hs C72.rel true (by decide) (by decide +kernel)),
    (by rw [← C73.index_eq]; exact equation_clause hs C73.rel true (by decide) (by decide +kernel)),
    (by rw [← C74.index_eq]; exact equation_clause hs C74.rel true (by decide) (by decide +kernel)),
    (by rw [← C75.index_eq]; exact equation_clause hs C75.rel true (by decide) (by decide +kernel)),
    (by rw [← C76.index_eq]; exact equation_clause hs C76.rel true (by decide) (by decide +kernel)),
    (by rw [← C77.index_eq]; exact equation_clause hs C77.rel true (by decide) (by decide +kernel)),
    (by rw [← C78.index_eq]; exact equation_clause hs C78.rel true (by decide) (by decide +kernel)),
    (by rw [← C79.index_eq]; exact equation_clause hs C79.rel true (by decide) (by decide +kernel)),
    (by rw [← C80.index_eq]; exact equation_clause hs C80.rel true (by decide) (by decide +kernel)),
    (by rw [← C81.index_eq]; exact equation_clause hs C81.rel true (by decide) (by decide +kernel)),
    (by rw [← C82.index_eq]; exact equation_clause hs C82.rel true (by decide) (by decide +kernel)),
    (by rw [← C83.index_eq]; exact equation_clause hs C83.rel false (by decide) (by decide +kernel)),
    (by rw [← C84.index_eq]; exact equation_clause hs C84.rel true (by decide) (by decide +kernel)),
    (by rw [← C85.index_eq]; exact equation_clause hs C85.rel true (by decide) (by decide +kernel)),
    (by rw [← C86.index_eq]; exact equation_clause hs C86.rel false (by decide) (by decide +kernel)),
    (by rw [← C87.index_eq]; exact equation_clause hs C87.rel true (by decide) (by decide +kernel)),
    (by rw [← C88.index_eq]; exact equation_clause hs C88.rel true (by decide) (by decide +kernel)),
    (by rw [← C89.index_eq]; exact equation_clause hs C89.rel false (by decide) (by decide +kernel)),
    (by rw [← C90.index_eq]; exact equation_clause hs C90.rel false (by decide) (by decide +kernel)),
    (by rw [← C91.index_eq]; exact equation_clause hs C91.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (2,3,8,7,6) true (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (9,7,3,6,1) false (by decide +kernel) (by decide +kernel),
    (by rw [← C94.index_eq]; exact equation_clause hs C94.rel true (by decide) (by decide +kernel)),
    (by rw [← C95.index_eq]; exact equation_clause hs C95.rel true (by decide) (by decide +kernel)),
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
    (by rw [← C106.index_eq]; exact equation_clause hs C106.rel false (by decide) (by decide +kernel)),
    (by rw [← C107.index_eq]; exact equation_clause hs C107.rel false (by decide) (by decide +kernel)),
    (by rw [← C108.index_eq]; exact equation_clause hs C108.rel false (by decide) (by decide +kernel)),
    (by rw [← C109.index_eq]; exact equation_clause hs C109.rel true (by decide) (by decide +kernel)),
    (by rw [← C110.index_eq]; exact equation_clause hs C110.rel true (by decide) (by decide +kernel)),
    (by rw [← C111.index_eq]; exact equation_clause hs C111.rel false (by decide) (by decide +kernel)),
    (by rw [← C112.index_eq]; exact equation_clause hs C112.rel false (by decide) (by decide +kernel)),
    (by rw [← C113.index_eq]; exact equation_clause hs C113.rel true (by decide) (by decide +kernel)),
    (by rw [← C114.index_eq]; exact equation_clause hs C114.rel false (by decide) (by decide +kernel)),
    (by rw [← C115.index_eq]; exact equation_clause hs C115.rel false (by decide) (by decide +kernel)),
    (by rw [← C116.index_eq]; exact equation_clause hs C116.rel true (by decide) (by decide +kernel)),
    (by rw [← C117.index_eq]; exact equation_clause hs C117.rel false (by decide) (by decide +kernel)),
    (by rw [← C118.index_eq]; exact equation_clause hs C118.rel false (by decide) (by decide +kernel)),
    (by rw [← C119.index_eq]; exact equation_clause hs C119.rel true (by decide) (by decide +kernel)),
    (by rw [← C120.index_eq]; exact equation_clause hs C120.rel true (by decide) (by decide +kernel)),
    (by rw [← C121.index_eq]; exact equation_clause hs C121.rel false (by decide) (by decide +kernel)),
    (by rw [← C122.index_eq]; exact equation_clause hs C122.rel true (by decide) (by decide +kernel)),
    (by rw [← C123.index_eq]; exact equation_clause hs C123.rel true (by decide) (by decide +kernel)),
    (by rw [← C124.index_eq]; exact equation_clause hs C124.rel true (by decide) (by decide +kernel)),
    (by rw [← C125.index_eq]; exact equation_clause hs C125.rel true (by decide) (by decide +kernel)),
    (by rw [← C126.index_eq]; exact equation_clause hs C126.rel true (by decide) (by decide +kernel)),
    (by rw [← C127.index_eq]; exact equation_clause hs C127.rel false (by decide) (by decide +kernel)),
    (by rw [← C128.index_eq]; exact equation_clause hs C128.rel true (by decide) (by decide +kernel)),
    (by rw [← C129.index_eq]; exact equation_clause hs C129.rel true (by decide) (by decide +kernel)),
    (by rw [← C130.index_eq]; exact equation_clause hs C130.rel false (by decide) (by decide +kernel)),
    (by rw [← C131.index_eq]; exact equation_clause hs C131.rel false (by decide) (by decide +kernel)),
    (by rw [← C132.index_eq]; exact equation_clause hs C132.rel true (by decide) (by decide +kernel)),
    (by rw [← C133.index_eq]; exact equation_clause hs C133.rel false (by decide) (by decide +kernel)),
    (by rw [← C134.index_eq]; exact equation_clause hs C134.rel true (by decide) (by decide +kernel)),
    (by rw [← C135.index_eq]; exact equation_clause hs C135.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (4,5,9,1,6) true (by decide +kernel) (by decide +kernel),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [78, 72, 58], ⟨24, true, (7023/25000)⟩⟩, ⟨.polynomial 1, [74, 71, 43], ⟨45, true, (70873/200000)⟩⟩, ⟨.polynomial 2, [17, 60, 41], ⟨267, false, (289337/1000000)⟩⟩, ⟨.polynomial 3, [17, 62, 55], ⟨469, false, (250843/500000)⟩⟩, ⟨.polynomial 4, [86, 72, 85, 78, 32], ⟨28, true, (105703/1000000)⟩⟩, ⟨.polynomial 5, [82, 75, 81, 78, 30], ⟨36, true, (56409/500000)⟩⟩, ⟨.polynomial 6, [79, 74, 77, 76, 31], ⟨68, true, (131143/1000000)⟩⟩, ⟨.polynomial 7, [67, 59, 66, 60, 21], ⟨126, true, (54567/500000)⟩⟩]
def state0 : List Endpoint := [⟨126, true, (54567/500000)⟩, ⟨68, true, (131143/1000000)⟩, ⟨36, true, (56409/500000)⟩, ⟨28, true, (105703/1000000)⟩, ⟨469, false, (250843/500000)⟩, ⟨267, false, (289337/1000000)⟩, ⟨45, true, (70873/200000)⟩, ⟨24, true, (7023/25000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [72, 56, 70, 59, 11], ⟨234, true, (56511/500000)⟩⟩, ⟨.polynomial 9, [73, 54, 71, 56, 12], ⟨235, true, (38731/200000)⟩⟩, ⟨.polynomial 10, [8, 68, 82, 71, 41], ⟨457, true, (12387/125000)⟩⟩, ⟨.polynomial 11, [69, 48, 68, 50, 26], ⟨479, true, (42497/250000)⟩⟩, ⟨.polynomial 12, [87, 46, 78, 59, 34], ⟨139, true, (59709/500000)⟩⟩, ⟨.polynomial 13, [69, 57, 5, 60, 32], ⟨156, true, (132229/1000000)⟩⟩, ⟨.polynomial 14, [9, 59, 82, 76, 26], ⟨38, true, (14143/125000)⟩⟩, ⟨.polynomial 15, [83, 47, 8, 48, 16], ⟨78, true, (59319/500000)⟩⟩]
def state1 : List Endpoint := [⟨78, true, (59319/500000)⟩, ⟨38, true, (14143/125000)⟩, ⟨156, true, (132229/1000000)⟩, ⟨139, true, (59709/500000)⟩, ⟨479, true, (42497/250000)⟩, ⟨457, true, (12387/125000)⟩, ⟨235, true, (38731/200000)⟩, ⟨234, true, (56511/500000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 16, [73, 50, 69, 56, 27], ⟨149, true, (13863/125000)⟩⟩, ⟨.polynomial 17, [81, 90, 61, 16, 9, 94, 41], ⟨236, true, (23537/200000)⟩⟩, ⟨.polynomial 18, [94, 76, 64, 17, 87, 9, 35], ⟨37, true, (76841/500000)⟩⟩, ⟨.polynomial 19, [66, 78, 5, 10, 63, 80, 35], ⟨356, true, (101989/500000)⟩⟩, ⟨.polynomial 20, [67, 78, 55, 11, 66, 80, 37], ⟨137, true, (37583/200000)⟩⟩, ⟨.polynomial 21, [72, 73, 65, 78, 71, 74, 39], ⟨146, true, (190841/1000000)⟩⟩, ⟨.polynomial 22, [21, 68, 80, 98, 94, 12, 29], ⟨27, true, (179381/1000000)⟩⟩, ⟨.polynomial 23, [82, 69, 62, 13, 81, 3, 30], ⟨267, true, (15251/125000)⟩⟩]
def state2 : List Endpoint := [⟨267, true, (15251/125000)⟩, ⟨27, true, (179381/1000000)⟩, ⟨146, true, (190841/1000000)⟩, ⟨137, true, (37583/200000)⟩, ⟨356, true, (101989/500000)⟩, ⟨37, true, (76841/500000)⟩, ⟨236, true, (23537/200000)⟩, ⟨149, true, (13863/125000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 24, [22, 68, 94, 75, 97, 71, 51], ⟨456, true, (193131/1000000)⟩⟩, ⟨.polynomial 25, [95, 4, 90, 72, 94, 69, 52], ⟨567, true, (69081/500000)⟩⟩, ⟨.polynomial 26, [85, 13, 78, 77, 83, 70, 22], ⟨123, true, (142813/500000)⟩⟩, ⟨.polynomial 27, [82, 14, 79, 74, 81, 71, 46], ⟨569, true, (128163/1000000)⟩⟩, ⟨.polynomial 28, [11, 10, 81, 78, 85, 72, 44], ⟨369, true, (63431/500000)⟩⟩, ⟨.polynomial 29, [69, 92, 83, 78, 86, 75, 46], ⟨379, true, (71839/500000)⟩⟩, ⟨.polynomial 30, [21, 65, 90, 76, 3, 19, 36], ⟨257, true, (8571/62500)⟩⟩, ⟨.polynomial 31, [76, 98, 99, 75, 16, 17, 59], ⟨168, true, (6159/50000)⟩⟩]
def state3 : List Endpoint := [⟨168, true, (6159/50000)⟩, ⟨257, true, (8571/62500)⟩, ⟨379, true, (71839/500000)⟩, ⟨369, true, (63431/500000)⟩, ⟨569, true, (128163/1000000)⟩, ⟨123, true, (142813/500000)⟩, ⟨567, true, (69081/500000)⟩, ⟨456, true, (193131/1000000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.polynomial 32, [9, 104, 90], ⟨24, true, (365381/1000000)⟩⟩, ⟨.polynomial 33, [14, 105, 82], ⟨34, true, (169841/500000)⟩⟩, ⟨.polynomial 34, [107, 104, 9], ⟨45, true, (379131/1000000)⟩⟩, ⟨.polynomial 35, [108, 102, 13], ⟨14, true, (376841/1000000)⟩⟩, ⟨.polynomial 36, [108, 20, 72], ⟨48, true, (152319/500000)⟩⟩, ⟨.polynomial 37, [107, 102, 11], ⟨57, true, (162081/500000)⟩⟩, ⟨.polynomial 38, [20, 30, 82], ⟨123, true, (319819/1000000)⟩⟩, ⟨.polynomial 39, [97, 8, 28], ⟨245, true, (20577/62500)⟩⟩]
def state4 : List Endpoint := [⟨245, true, (20577/62500)⟩, ⟨123, true, (319819/1000000)⟩, ⟨57, true, (162081/500000)⟩, ⟨48, true, (152319/500000)⟩, ⟨14, true, (376841/1000000)⟩, ⟨45, true, (379131/1000000)⟩, ⟨34, true, (169841/500000)⟩, ⟨24, true, (365381/1000000)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def steps5 : List Step := [⟨.polynomial 40, [98, 16, 79], ⟨246, true, (38501/125000)⟩⟩, ⟨.polynomial 41, [96, 93, 13], ⟨259, true, (314163/1000000)⟩⟩, ⟨.polynomial 42, [91, 88, 31], ⟨345, true, (35637/125000)⟩⟩, ⟨.polynomial 43, [92, 13, 31], ⟨349, true, (203333/500000)⟩⟩, ⟨.polynomial 44, [11, 67], ⟨28, true, (124329/1000000)⟩⟩, ⟨.polynomial 45, [83, 60], ⟨248, true, (74681/500000)⟩⟩, ⟨.polynomial 46, [84, 46], ⟨489, true, (61843/500000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 7, 2,1, false⟩, [78, 105, 119, 24, 127, 63], ⟨127, false, (28627/50000)⟩⟩]
def state5 : List Endpoint := [⟨127, false, (28627/50000)⟩, ⟨489, true, (61843/500000)⟩, ⟨248, true, (74681/500000)⟩, ⟨28, true, (124329/1000000)⟩, ⟨349, true, (203333/500000)⟩, ⟨345, true, (35637/125000)⟩, ⟨259, true, (314163/1000000)⟩, ⟨246, true, (38501/125000)⟩] ++ state4
theorem checked5 : replayWithCorners facts clauses state4 steps5 = some state5 := by
  decide +kernel

def kept6 : List Endpoint := [⟨127, false, (28627/50000)⟩, ⟨489, true, (61843/500000)⟩, ⟨248, true, (74681/500000)⟩, ⟨28, true, (124329/1000000)⟩, ⟨349, true, (203333/500000)⟩, ⟨345, true, (35637/125000)⟩, ⟨259, true, (314163/1000000)⟩, ⟨246, true, (38501/125000)⟩, ⟨245, true, (20577/62500)⟩, ⟨123, true, (319819/1000000)⟩, ⟨57, true, (162081/500000)⟩, ⟨48, true, (152319/500000)⟩, ⟨14, true, (376841/1000000)⟩, ⟨45, true, (379131/1000000)⟩, ⟨34, true, (169841/500000)⟩, ⟨24, true, (365381/1000000)⟩, ⟨168, true, (6159/50000)⟩, ⟨257, true, (8571/62500)⟩, ⟨369, true, (63431/500000)⟩, ⟨267, true, (15251/125000)⟩, ⟨27, true, (179381/1000000)⟩, ⟨146, true, (190841/1000000)⟩, ⟨137, true, (37583/200000)⟩, ⟨356, true, (101989/500000)⟩, ⟨149, true, (13863/125000)⟩, ⟨78, true, (59319/500000)⟩, ⟨38, true, (14143/125000)⟩, ⟨156, true, (132229/1000000)⟩, ⟨139, true, (59709/500000)⟩, ⟨235, true, (38731/200000)⟩, ⟨126, true, (54567/500000)⟩, ⟨36, true, (56409/500000)⟩, ⟨267, false, (289337/1000000)⟩, ⟨149, false, (212151772159/500000000000)⟩, ⟨138, false, (63157805719/100000000000)⟩, ⟨349, false, (39328381183/50000000000)⟩, ⟨346, false, (294866962603/500000000000)⟩, ⟨345, false, (103151825647/200000000000)⟩, ⟨289, false, (436843/500000)⟩, ⟨129, false, (392954112111/1000000000000)⟩, ⟨128, false, (81055057417/100000000000)⟩, ⟨259, false, (674551/1000000)⟩, ⟨125, false, (1199672403/1600000000)⟩, ⟨249, false, (436843/500000)⟩, ⟨246, false, (95067356419/200000000000)⟩, ⟨124, false, (5340464831/6250000000)⟩, ⟨245, false, (69/100)⟩, ⟨239, false, (737703/1000000)⟩, ⟨123, false, (25442638767/40000000000)⟩, ⟨18, false, (36813/50000)⟩, ⟨58, false, (174807/200000)⟩, ⟨48, false, (6749/10000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (8020598551/10000000000)⟩, ⟨13, false, (31807057821/50000000000)⟩, ⟨35, false, (10700775729/12500000000)⟩, ⟨34, false, (150318447973/200000000000)⟩, ⟨25, false, (592738401/1000000000)⟩, ⟨24, false, (11887943911/20000000000)⟩, ⟨678, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (22841043203/125000000000)⟩, ⟨478, true, (93/1000)⟩, ⟨468, true, (279/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (2078427553/12500000000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (279/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (19125817229/40000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (244275826021/500000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (5520995469/50000000000)⟩, ⟨256, true, (93/1000)⟩, ⟨125, true, (68655798157/200000000000)⟩, ⟨249, true, (347/500)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (13005896543/25000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked6 : references state5 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 19, 24, 25, 26, 27, 28, 31, 32, 33, 34, 35, 38, 40, 42, 45, 50, 51, 52, 53, 55, 56, 57, 58, 59, 61, 62, 63, 64, 65, 66, 67, 68, 69, 71, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 86, 87, 88, 89, 91, 92, 93, 94, 95, 96, 97, 99, 100, 101, 103, 104, 105, 106, 108, 110, 113, 114, 115, 116, 118, 120, 121, 124, 127, 128, 130] = some kept6 := by decide +kernel

def steps6 : List Step := [⟨.barycentric ⟨(0,2,4), 7, 4,5, false⟩, [58, 81, 89, 20, 13, 8], ⟨457, true, (110831/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [56, 24, 89, 32, 86, 29, 62], ⟨169, true, (95869/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,5, false⟩, [56, 71, 88, 33, 15, 7, 70], ⟨456, true, (214763/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 5,7, true⟩, [57, 72, 89, 34, 13, 74, 65], ⟨567, true, (142707/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 0,3, false⟩, [56, 1, 92, 94, 18, 95], ⟨36, true, (115901/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 0,8, false⟩, [57, 2, 93, 95, 16, 92], ⟨68, true, (134599/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 5,8, false⟩, [58, 3, 94, 96, 56, 73], ⟨568, false, (625891/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 2,3, false⟩, [57, 67, 32, 17, 101, 36, 90], ⟨237, true, (53331/500000)⟩⟩]
def state6 : List Endpoint := [⟨237, true, (53331/500000)⟩, ⟨568, false, (625891/1000000)⟩, ⟨68, true, (134599/1000000)⟩, ⟨36, true, (115901/1000000)⟩, ⟨567, true, (142707/1000000)⟩, ⟨456, true, (214763/1000000)⟩, ⟨169, true, (95869/1000000)⟩, ⟨457, true, (110831/1000000)⟩] ++ kept6
theorem checked6 : replayWithCorners facts clauses kept6 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.barycentric ⟨(0,8,1), 6, 2,3, false⟩, [57, 24, 2, 94, 102, 17, 91], ⟨236, true, (26893/200000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,9, false⟩, [57, 78, 39, 0, 89, 13, 33], ⟨469, true, (49381/200000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 3,8, false⟩, [56, 9, 27, 91, 93, 83, 80], ⟨378, true, (118069/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 5,9, false⟩, [56, 32, 41, 18, 17, 77, 72], ⟨569, true, (28479/200000)⟩⟩, ⟨.barycentric ⟨(2,4,6), 7, 2,5, false⟩, [56, 77, 31, 93, 58, 90], ⟨257, false, (401807/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,6), 7, 5,9, false⟩, [57, 78, 32, 94, 19, 79, 1], ⟨579, true, (72967/500000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 0,1, true⟩, [57, 4, 90, 21, 107, 26, 99], ⟨16, true, (123213/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 2,1, true⟩, [58, 5, 91, 22, 97, 92], ⟨126, true, (141/1250)⟩⟩]
def state7 : List Endpoint := [⟨126, true, (141/1250)⟩, ⟨16, true, (123213/1000000)⟩, ⟨579, true, (72967/500000)⟩, ⟨257, false, (401807/1000000)⟩, ⟨569, true, (28479/200000)⟩, ⟨378, true, (118069/1000000)⟩, ⟨469, true, (49381/200000)⟩, ⟨236, true, (26893/200000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.barycentric ⟨(2,4,9), 6, 4,1, true⟩, [59, 6, 92, 23, 61, 40], ⟨146, false, (423187/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 8,9, true⟩, [60, 7, 93, 24, 55, 18], ⟨689, false, (459513/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 6, 3,7, false⟩, [60, 45, 2, 96, 10, 89, 40], ⟨367, true, (53591/500000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,6, true⟩, [56, 18, 90, 93, 10, 26, 97], ⟨267, true, (140679/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 1,6, false⟩, [57, 19, 91, 94, 89, 41, 47], ⟨167, true, (29429/250000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 6,9, true⟩, [58, 20, 92, 95, 39, 11, 9], ⟨679, true, (37827/250000)⟩⟩, ⟨.barycentric ⟨(3,4,6), 7, 5,1, false⟩, [58, 87, 3, 96, 94, 90, 49], ⟨157, true, (192967/1000000)⟩⟩, ⟨.barycentric ⟨(5,6,8), 7, 0,3, false⟩, [16, 82, 83, 19, 114, 18, 49], ⟨37, true, (87021/500000)⟩⟩]
def state8 : List Endpoint := [⟨37, true, (87021/500000)⟩, ⟨157, true, (192967/1000000)⟩, ⟨679, true, (37827/250000)⟩, ⟨167, true, (29429/250000)⟩, ⟨267, true, (140679/1000000)⟩, ⟨367, true, (53591/500000)⟩, ⟨689, false, (459513/1000000)⟩, ⟨146, false, (423187/1000000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def kept9 : List Endpoint := [⟨37, true, (87021/500000)⟩, ⟨157, true, (192967/1000000)⟩, ⟨679, true, (37827/250000)⟩, ⟨167, true, (29429/250000)⟩, ⟨267, true, (140679/1000000)⟩, ⟨367, true, (53591/500000)⟩, ⟨689, false, (459513/1000000)⟩, ⟨146, false, (423187/1000000)⟩, ⟨126, true, (141/1250)⟩, ⟨16, true, (123213/1000000)⟩, ⟨579, true, (72967/500000)⟩, ⟨257, false, (401807/1000000)⟩, ⟨569, true, (28479/200000)⟩, ⟨378, true, (118069/1000000)⟩, ⟨469, true, (49381/200000)⟩, ⟨236, true, (26893/200000)⟩, ⟨568, false, (625891/1000000)⟩, ⟨567, true, (142707/1000000)⟩, ⟨456, true, (214763/1000000)⟩, ⟨169, true, (95869/1000000)⟩, ⟨457, true, (110831/1000000)⟩, ⟨127, false, (28627/50000)⟩, ⟨248, true, (74681/500000)⟩, ⟨28, true, (124329/1000000)⟩, ⟨24, true, (365381/1000000)⟩, ⟨168, true, (6159/50000)⟩, ⟨257, true, (8571/62500)⟩, ⟨369, true, (63431/500000)⟩, ⟨235, true, (38731/200000)⟩, ⟨267, false, (289337/1000000)⟩, ⟨149, false, (212151772159/500000000000)⟩, ⟨138, false, (63157805719/100000000000)⟩, ⟨349, false, (39328381183/50000000000)⟩, ⟨346, false, (294866962603/500000000000)⟩, ⟨345, false, (103151825647/200000000000)⟩, ⟨289, false, (436843/500000)⟩, ⟨129, false, (392954112111/1000000000000)⟩, ⟨128, false, (81055057417/100000000000)⟩, ⟨259, false, (674551/1000000)⟩, ⟨125, false, (1199672403/1600000000)⟩, ⟨249, false, (436843/500000)⟩, ⟨246, false, (95067356419/200000000000)⟩, ⟨124, false, (5340464831/6250000000)⟩, ⟨245, false, (69/100)⟩, ⟨239, false, (737703/1000000)⟩, ⟨123, false, (25442638767/40000000000)⟩, ⟨48, false, (6749/10000)⟩, ⟨39, false, (8020598551/10000000000)⟩, ⟨13, false, (31807057821/50000000000)⟩, ⟨35, false, (10700775729/12500000000)⟩, ⟨34, false, (150318447973/200000000000)⟩, ⟨25, false, (592738401/1000000000)⟩, ⟨24, false, (11887943911/20000000000)⟩, ⟨678, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨468, true, (279/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨145, true, (2078427553/12500000000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (19125817229/40000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (244275826021/500000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (5520995469/50000000000)⟩, ⟨256, true, (93/1000)⟩, ⟨125, true, (68655798157/200000000000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (13005896543/25000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked9 : references state8 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17, 20, 21, 22, 23, 24, 26, 27, 39, 40, 41, 42, 53, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 75, 77, 78, 79, 80, 81, 82, 83, 84, 85, 87, 88, 89, 90, 92, 93, 95, 96, 97, 98, 99, 100, 101, 102, 103, 105, 107, 108, 109, 111, 112, 113, 114, 115, 116, 117, 118] = some kept9 := by decide +kernel

def steps9 : List Step := [⟨.barycentric ⟨(5,6,8), 7, 2,3, false⟩, [16, 53, 54, 17, 28, 15, 72], ⟨237, true, (114117/1000000)⟩⟩, ⟨.polynomial 47, [59, 4], ⟨124, true, (358783/500000)⟩⟩, ⟨.polynomial 48, [60, 4], ⟨249, true, (375579/500000)⟩⟩, ⟨.polynomial 49, [3, 80, 68], ⟨34, true, (180021/500000)⟩⟩, ⟨.polynomial 1, [82, 80, 22], ⟨45, true, (400763/1000000)⟩⟩, ⟨.polynomial 50, [81, 78, 22], ⟨57, true, (328707/1000000)⟩⟩, ⟨.polynomial 51, [15, 79, 9], ⟨17, true, (333929/1000000)⟩⟩, ⟨.polynomial 52, [22, 15, 68], ⟨123, true, (68053/200000)⟩⟩]
def state9 : List Endpoint := [⟨123, true, (68053/200000)⟩, ⟨17, true, (333929/1000000)⟩, ⟨57, true, (328707/1000000)⟩, ⟨45, true, (400763/1000000)⟩, ⟨34, true, (180021/500000)⟩, ⟨249, true, (375579/500000)⟩, ⟨124, true, (358783/500000)⟩, ⟨237, true, (114117/1000000)⟩] ++ kept9
theorem checked9 : replayWithCorners facts clauses kept9 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.polynomial 53, [23, 75, 35], ⟨239, true, (354327/1000000)⟩⟩, ⟨.polynomial 54, [80, 35, 29], ⟨245, true, (340967/1000000)⟩⟩, ⟨.polynomial 2, [81, 14, 68], ⟨246, true, (326679/1000000)⟩⟩, ⟨.polynomial 55, [80, 78, 23], ⟨259, true, (65679/200000)⟩⟩, ⟨.polynomial 56, [77, 17, 70], ⟨346, true, (146591/500000)⟩⟩, ⟨.polynomial 57, [75, 26, 67], ⟨358, true, (304069/1000000)⟩⟩, ⟨.polynomial 58, [38, 82, 95, 11, 56], ⟨29, true, (128971/1000000)⟩⟩, ⟨.polynomial 59, [7, 37, 87, 13, 52], ⟨234, true, (18129/125000)⟩⟩]
def state10 : List Endpoint := [⟨234, true, (18129/125000)⟩, ⟨29, true, (128971/1000000)⟩, ⟨358, true, (304069/1000000)⟩, ⟨346, true, (146591/500000)⟩, ⟨259, true, (65679/200000)⟩, ⟨246, true, (326679/1000000)⟩, ⟨245, true, (340967/1000000)⟩, ⟨239, true, (354327/1000000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.polynomial 7, [14, 83, 5, 84, 56], ⟨126, true, (29417/250000)⟩⟩, ⟨.polynomial 9, [9, 3, 89, 80, 48], ⟨235, true, (9369/40000)⟩⟩, ⟨.polynomial 10, [13, 89, 95, 8, 70], ⟨457, true, (116051/1000000)⟩⟩, ⟨.polynomial 11, [90, 33, 16, 77, 60], ⟨479, true, (195271/1000000)⟩⟩, ⟨.polynomial 13, [90, 81, 3, 83, 65], ⟨156, true, (34661/250000)⟩⟩, ⟨.polynomial 60, [19, 76, 89, 81, 60], ⟨149, true, (113489/1000000)⟩⟩, ⟨.polynomial 61, [88, 41, 83, 0, 29], ⟨139, true, (135617/1000000)⟩⟩, ⟨.polynomial 62, [12, 84, 6, 10, 30], ⟨236, true, (153311/1000000)⟩⟩]
def state11 : List Endpoint := [⟨236, true, (153311/1000000)⟩, ⟨139, true, (135617/1000000)⟩, ⟨149, true, (113489/1000000)⟩, ⟨156, true, (34661/250000)⟩, ⟨479, true, (195271/1000000)⟩, ⟨457, true, (116051/1000000)⟩, ⟨235, true, (9369/40000)⟩, ⟨126, true, (29417/250000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.polynomial 63, [13, 49, 7, 81, 31], ⟨268, true, (34533/200000)⟩⟩, ⟨.polynomial 16, [22, 80, 93, 84, 63], ⟨149, true, (23757/200000)⟩⟩, ⟨.polynomial 18, [105, 97, 88, 50, 20, 10, 69], ⟨37, true, (188457/1000000)⟩⟩, ⟨.polynomial 19, [90, 16, 6, 11, 88, 17, 69], ⟨356, true, (48689/200000)⟩⟩, ⟨.polynomial 20, [91, 99, 29, 12, 90, 26, 71], ⟨137, true, (201721/1000000)⟩⟩, ⟨.polynomial 64, [90, 26, 48, 13, 6, 18, 71], ⟨369, true, (1199/8000)⟩⟩, ⟨.polynomial 65, [26, 97, 17, 15, 108, 21, 70], ⟨36, true, (2983/25000)⟩⟩, ⟨.polynomial 21, [97, 98, 92, 28, 18, 99, 75], ⟨146, true, (20017/100000)⟩⟩]
def state12 : List Endpoint := [⟨146, true, (20017/100000)⟩, ⟨36, true, (2983/25000)⟩, ⟨369, true, (1199/8000)⟩, ⟨137, true, (201721/1000000)⟩, ⟨356, true, (48689/200000)⟩, ⟨37, true, (188457/1000000)⟩, ⟨149, true, (23757/200000)⟩, ⟨268, true, (34533/200000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.polynomial 22, [56, 94, 103, 111, 109, 14, 66], ⟨27, true, (100963/500000)⟩⟩, ⟨.polynomial 23, [22, 95, 91, 15, 104, 5, 67], ⟨267, true, (145037/1000000)⟩⟩, ⟨.polynomial 25, [110, 5, 107, 97, 28, 95, 82], ⟨567, true, (147447/1000000)⟩⟩, ⟨.polynomial 29, [94, 34, 23, 100, 32, 97, 78], ⟨379, true, (32177/200000)⟩⟩, ⟨.polynomial 66, [118, 90, 108, 30, 59, 98, 47], ⟨38, true, (63191/500000)⟩⟩, ⟨.polynomial 67, [21, 47, 34, 99, 28, 18, 69], ⟨257, true, (167999/1000000)⟩⟩, ⟨.polynomial 31, [24, 47, 113, 99, 1, 17, 87], ⟨168, true, (69813/500000)⟩⟩, ⟨.polynomial 68, [13, 14, 107, 96, 36, 0, 81], ⟨689, true, (457/2500)⟩⟩]
def state13 : List Endpoint := [⟨689, true, (457/2500)⟩, ⟨168, true, (69813/500000)⟩, ⟨257, true, (167999/1000000)⟩, ⟨38, true, (63191/500000)⟩, ⟨379, true, (32177/200000)⟩, ⟨567, true, (147447/1000000)⟩, ⟨267, true, (145037/1000000)⟩, ⟨27, true, (100963/500000)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def kept14 : List Endpoint := [⟨689, true, (457/2500)⟩, ⟨168, true, (69813/500000)⟩, ⟨257, true, (167999/1000000)⟩, ⟨379, true, (32177/200000)⟩, ⟨567, true, (147447/1000000)⟩, ⟨267, true, (145037/1000000)⟩, ⟨27, true, (100963/500000)⟩, ⟨146, true, (20017/100000)⟩, ⟨36, true, (2983/25000)⟩, ⟨369, true, (1199/8000)⟩, ⟨356, true, (48689/200000)⟩, ⟨37, true, (188457/1000000)⟩, ⟨149, true, (23757/200000)⟩, ⟨268, true, (34533/200000)⟩, ⟨236, true, (153311/1000000)⟩, ⟨139, true, (135617/1000000)⟩, ⟨156, true, (34661/250000)⟩, ⟨479, true, (195271/1000000)⟩, ⟨457, true, (116051/1000000)⟩, ⟨126, true, (29417/250000)⟩, ⟨234, true, (18129/125000)⟩, ⟨29, true, (128971/1000000)⟩, ⟨358, true, (304069/1000000)⟩, ⟨259, true, (65679/200000)⟩, ⟨17, true, (333929/1000000)⟩, ⟨45, true, (400763/1000000)⟩, ⟨249, true, (375579/500000)⟩, ⟨124, true, (358783/500000)⟩, ⟨237, true, (114117/1000000)⟩, ⟨679, true, (37827/250000)⟩, ⟨167, true, (29429/250000)⟩, ⟨689, false, (459513/1000000)⟩, ⟨16, true, (123213/1000000)⟩, ⟨257, false, (401807/1000000)⟩, ⟨127, false, (28627/50000)⟩, ⟨248, true, (74681/500000)⟩, ⟨267, false, (289337/1000000)⟩, ⟨149, false, (212151772159/500000000000)⟩, ⟨138, false, (63157805719/100000000000)⟩, ⟨349, false, (39328381183/50000000000)⟩, ⟨346, false, (294866962603/500000000000)⟩, ⟨345, false, (103151825647/200000000000)⟩, ⟨289, false, (436843/500000)⟩, ⟨129, false, (392954112111/1000000000000)⟩, ⟨128, false, (81055057417/100000000000)⟩, ⟨259, false, (674551/1000000)⟩, ⟨249, false, (436843/500000)⟩, ⟨246, false, (95067356419/200000000000)⟩, ⟨124, false, (5340464831/6250000000)⟩, ⟨245, false, (69/100)⟩, ⟨239, false, (737703/1000000)⟩, ⟨123, false, (25442638767/40000000000)⟩, ⟨48, false, (6749/10000)⟩, ⟨39, false, (8020598551/10000000000)⟩, ⟨13, false, (31807057821/50000000000)⟩, ⟨35, false, (10700775729/12500000000)⟩, ⟨34, false, (150318447973/200000000000)⟩, ⟨25, false, (592738401/1000000000)⟩, ⟨24, false, (11887943911/20000000000)⟩, ⟨678, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨468, true, (279/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨145, true, (2078427553/12500000000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (19125817229/40000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (244275826021/500000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (5520995469/50000000000)⟩, ⟨256, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (13005896543/25000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked14 : references state13 [0, 1, 2, 4, 5, 6, 7, 8, 9, 10, 12, 13, 14, 15, 16, 17, 19, 20, 21, 23, 24, 25, 26, 28, 33, 35, 37, 38, 39, 42, 43, 46, 49, 51, 61, 62, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122] = some kept14 := by decide +kernel

def steps14 : List Step := [⟨.polynomial 32, [6, 82, 76], ⟨24, true, (193963/500000)⟩⟩, ⟨.polynomial 33, [12, 83, 72], ⟨34, true, (374457/1000000)⟩⟩, ⟨.polynomial 37, [83, 80, 6], ⟨57, true, (333447/1000000)⟩⟩, ⟨.polynomial 38, [17, 22, 70], ⟨123, true, (363979/1000000)⟩⟩, ⟨.polynomial 69, [18, 77, 13], ⟨239, true, (198093/500000)⟩⟩, ⟨.polynomial 39, [81, 7, 23], ⟨245, true, (7541/20000)⟩⟩, ⟨.polynomial 40, [82, 11, 70], ⟨246, true, (331037/1000000)⟩⟩, ⟨.polynomial 70, [0, 53, 80], ⟨469, false, (449649/1000000)⟩⟩]
def state14 : List Endpoint := [⟨469, false, (449649/1000000)⟩, ⟨246, true, (331037/1000000)⟩, ⟨245, true, (7541/20000)⟩, ⟨239, true, (198093/500000)⟩, ⟨123, true, (363979/1000000)⟩, ⟨57, true, (333447/1000000)⟩, ⟨34, true, (374457/1000000)⟩, ⟨24, true, (193963/500000)⟩] ++ kept14
theorem checked14 : replayWithCorners facts clauses kept14 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.polynomial 71, [83, 27, 24], ⟨125, true, (5458/15625)⟩⟩, ⟨.polynomial 72, [28, 22, 10], ⟨128, true, (429959/1000000)⟩⟩, ⟨.polynomial 73, [15, 83, 39], ⟨279, true, (77869/200000)⟩⟩, ⟨.polynomial 42, [82, 79, 29], ⟨345, true, (302051/1000000)⟩⟩, ⟨.polynomial 43, [83, 15, 29], ⟨349, true, (112289/250000)⟩⟩, ⟨.polynomial 44, [12, 65], ⟨28, true, (132001/1000000)⟩⟩, ⟨.polynomial 46, [77, 45], ⟨489, true, (76839/500000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 7, 2,9, false⟩, [73, 91, 97, 21, 36, 61], ⟨279, false, (36257/62500)⟩⟩]
def state15 : List Endpoint := [⟨279, false, (36257/62500)⟩, ⟨489, true, (76839/500000)⟩, ⟨28, true, (132001/1000000)⟩, ⟨349, true, (112289/250000)⟩, ⟨345, true, (302051/1000000)⟩, ⟨279, true, (77869/200000)⟩, ⟨128, true, (429959/1000000)⟩, ⟨125, true, (5458/15625)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.barycentric ⟨(0,2,4), 7, 4,5, false⟩, [74, 92, 98, 22, 41, 10], ⟨457, true, (121697/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 3,7, false⟩, [74, 92, 98, 102, 28, 45, 85], ⟨367, true, (11129/100000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 7, 1,9, true⟩, [74, 89, 100, 29, 97, 33, 30], ⟨179, true, (52369/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [74, 29, 100, 27, 98, 34, 80], ⟨169, true, (97629/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,5, false⟩, [74, 87, 52, 28, 45, 8, 86], ⟨456, true, (226853/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,9, false⟩, [72, 88, 40, 35, 47, 8, 33], ⟨469, true, (272361/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 5,1, false⟩, [73, 89, 41, 36, 13, 91], ⟨156, true, (139527/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,9, false⟩, [74, 90, 42, 37, 12, 26, 4], ⟨679, true, (156737/1000000)⟩⟩]
def state16 : List Endpoint := [⟨679, true, (156737/1000000)⟩, ⟨156, true, (139527/1000000)⟩, ⟨469, true, (272361/1000000)⟩, ⟨456, true, (226853/1000000)⟩, ⟨169, true, (97629/1000000)⟩, ⟨179, true, (52369/500000)⟩, ⟨367, true, (11129/100000)⟩, ⟨457, true, (121697/1000000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.barycentric ⟨(2,4,5), 7, 3,8, false⟩, [73, 7, 26, 100, 101, 94, 46], ⟨378, true, (15181/125000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 2,8, false⟩, [73, 32, 44, 18, 60, 15], ⟨268, true, (187141/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 5,9, false⟩, [74, 33, 45, 19, 49, 91, 87], ⟨569, true, (148143/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 1,9, false⟩, [75, 34, 46, 20, 70, 64], ⟨169, false, (126289/500000)⟩⟩, ⟨.barycentric ⟨(2,4,6), 7, 4,9, false⟩, [75, 92, 33, 104, 54, 6], ⟨479, true, (50063/250000)⟩⟩, ⟨.barycentric ⟨(2,4,6), 7, 5,9, false⟩, [76, 93, 34, 105, 52, 94, 2], ⟨579, true, (149843/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,6), 7, 6,9, false⟩, [77, 94, 35, 106, 103, 22], ⟨679, false, (127753/500000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 2,3, false⟩, [77, 9, 104, 24, 51, 26], ⟨236, true, (165551/1000000)⟩⟩]
def state17 : List Endpoint := [⟨236, true, (165551/1000000)⟩, ⟨679, false, (127753/500000)⟩, ⟨579, true, (149843/1000000)⟩, ⟨479, true, (50063/250000)⟩, ⟨169, false, (126289/500000)⟩, ⟨569, true, (148143/1000000)⟩, ⟨268, true, (187141/1000000)⟩, ⟨378, true, (15181/125000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def steps18 : List Step := [⟨.barycentric ⟨(2,4,9), 6, 2,1, true⟩, [78, 10, 105, 25, 59, 106], ⟨126, true, (118219/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 4,1, true⟩, [79, 11, 106, 26, 81, 45], ⟨146, false, (78951/200000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 8,9, true⟩, [80, 12, 107, 27, 76, 19], ⟨689, false, (433291/1000000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 5,9, false⟩, [69, 65, 40, 2, 58, 96, 5], ⟨569, true, (76567/500000)⟩⟩, ⟨.barycentric ⟨(2,7,9), 6, 0,1, true⟩, [20, 12, 109, 41, 122, 60, 115], ⟨16, true, (16453/125000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,1, true⟩, [78, 20, 105, 108, 33, 64, 28], ⟨127, true, (16767/40000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,6, true⟩, [79, 21, 106, 109, 6, 31, 113], ⟨267, true, (1913/12500)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,9, true⟩, [80, 22, 107, 110, 34, 65, 62], ⟨279, true, (210311/500000)⟩⟩]
def state18 : List Endpoint := [⟨279, true, (210311/500000)⟩, ⟨267, true, (1913/12500)⟩, ⟨127, true, (16767/40000)⟩, ⟨16, true, (16453/125000)⟩, ⟨569, true, (76567/500000)⟩, ⟨689, false, (433291/1000000)⟩, ⟨146, false, (78951/200000)⟩, ⟨126, true, (118219/1000000)⟩] ++ state17
theorem checked18 : replayWithCorners facts clauses state17 steps18 = some state18 := by
  decide +kernel

def kept19 : List Endpoint := [⟨279, true, (210311/500000)⟩, ⟨267, true, (1913/12500)⟩, ⟨127, true, (16767/40000)⟩, ⟨16, true, (16453/125000)⟩, ⟨569, true, (76567/500000)⟩, ⟨689, false, (433291/1000000)⟩, ⟨146, false, (78951/200000)⟩, ⟨126, true, (118219/1000000)⟩, ⟨236, true, (165551/1000000)⟩, ⟨679, false, (127753/500000)⟩, ⟨579, true, (149843/1000000)⟩, ⟨479, true, (50063/250000)⟩, ⟨169, false, (126289/500000)⟩, ⟨268, true, (187141/1000000)⟩, ⟨378, true, (15181/125000)⟩, ⟨156, true, (139527/1000000)⟩, ⟨469, true, (272361/1000000)⟩, ⟨456, true, (226853/1000000)⟩, ⟨169, true, (97629/1000000)⟩, ⟨367, true, (11129/100000)⟩, ⟨457, true, (121697/1000000)⟩, ⟨279, false, (36257/62500)⟩, ⟨28, true, (132001/1000000)⟩, ⟨57, true, (333447/1000000)⟩, ⟨34, true, (374457/1000000)⟩, ⟨24, true, (193963/500000)⟩, ⟨689, true, (457/2500)⟩, ⟨168, true, (69813/500000)⟩, ⟨257, true, (167999/1000000)⟩, ⟨379, true, (32177/200000)⟩, ⟨146, true, (20017/100000)⟩, ⟨369, true, (1199/8000)⟩, ⟨149, true, (23757/200000)⟩, ⟨257, false, (401807/1000000)⟩, ⟨127, false, (28627/50000)⟩, ⟨248, true, (74681/500000)⟩, ⟨267, false, (289337/1000000)⟩, ⟨138, false, (63157805719/100000000000)⟩, ⟨349, false, (39328381183/50000000000)⟩, ⟨346, false, (294866962603/500000000000)⟩, ⟨345, false, (103151825647/200000000000)⟩, ⟨289, false, (436843/500000)⟩, ⟨128, false, (81055057417/100000000000)⟩, ⟨259, false, (674551/1000000)⟩, ⟨249, false, (436843/500000)⟩, ⟨246, false, (95067356419/200000000000)⟩, ⟨124, false, (5340464831/6250000000)⟩, ⟨245, false, (69/100)⟩, ⟨239, false, (737703/1000000)⟩, ⟨123, false, (25442638767/40000000000)⟩, ⟨48, false, (6749/10000)⟩, ⟨39, false, (8020598551/10000000000)⟩, ⟨13, false, (31807057821/50000000000)⟩, ⟨35, false, (10700775729/12500000000)⟩, ⟨34, false, (150318447973/200000000000)⟩, ⟨25, false, (592738401/1000000000)⟩, ⟨24, false, (11887943911/20000000000)⟩, ⟨678, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨468, true, (279/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨145, true, (2078427553/12500000000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (19125817229/40000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (244275826021/500000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (5520995469/50000000000)⟩, ⟨256, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (13005896543/25000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked19 : references state18 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15, 17, 18, 19, 20, 22, 23, 24, 26, 37, 38, 39, 40, 41, 42, 43, 47, 49, 52, 73, 74, 75, 76, 78, 79, 80, 81, 82, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 126, 127] = some kept19 := by decide +kernel

def steps19 : List Step := [⟨.barycentric ⟨(3,4,5), 7, 1,6, false⟩, [40, 20, 66, 69, 65, 30, 15], ⟨167, true, (60357/500000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 6,9, true⟩, [41, 21, 67, 70, 32, 17, 5], ⟨679, true, (43137/250000)⟩⟩, ⟨.barycentric ⟨(3,4,6), 7, 5,1, false⟩, [41, 64, 21, 71, 69, 66, 17], ⟨157, true, (98987/500000)⟩⟩, ⟨.polynomial 47, [65, 2], ⟨124, true, (180141/250000)⟩⟩, ⟨.polynomial 48, [66, 2], ⟨249, true, (386199/500000)⟩⟩, ⟨.polynomial 1, [86, 84, 22], ⟨45, true, (412853/1000000)⟩⟩, ⟨.polynomial 74, [87, 9, 36], ⟨14, true, (212397/500000)⟩⟩, ⟨.polynomial 51, [10, 83, 6], ⟨17, true, (172669/500000)⟩⟩]
def state19 : List Endpoint := [⟨17, true, (172669/500000)⟩, ⟨14, true, (212397/500000)⟩, ⟨45, true, (412853/1000000)⟩, ⟨249, true, (386199/500000)⟩, ⟨124, true, (180141/250000)⟩, ⟨157, true, (98987/500000)⟩, ⟨679, true, (43137/250000)⟩, ⟨167, true, (60357/500000)⟩] ++ kept19
theorem checked19 : replayWithCorners facts clauses kept19 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.polynomial 52, [16, 15, 73], ⟨123, true, (37677/100000)⟩⟩, ⟨.polynomial 53, [17, 80, 40], ⟨239, true, (204213/500000)⟩⟩, ⟨.polynomial 54, [84, 38, 30], ⟨245, true, (47837/125000)⟩⟩, ⟨.polynomial 75, [57, 85, 13], ⟨147, false, (3423/10000)⟩⟩, ⟨.polynomial 2, [86, 13, 74], ⟨246, true, (2119/6250)⟩⟩, ⟨.polynomial 3, [57, 0, 84], ⟨469, false, (220823/500000)⟩⟩, ⟨.polynomial 76, [58, 88, 14], ⟨479, false, (5626/15625)⟩⟩, ⟨.polynomial 77, [88, 22, 30], ⟨125, true, (175373/500000)⟩⟩]
def state20 : List Endpoint := [⟨125, true, (175373/500000)⟩, ⟨479, false, (5626/15625)⟩, ⟨469, false, (220823/500000)⟩, ⟨246, true, (2119/6250)⟩, ⟨147, false, (3423/10000)⟩, ⟨245, true, (47837/125000)⟩, ⟨239, true, (204213/500000)⟩, ⟨123, true, (37677/100000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.polynomial 55, [89, 87, 20], ⟨259, true, (169567/500000)⟩⟩, ⟨.polynomial 78, [30, 88, 43], ⟨289, true, (462941/1000000)⟩⟩, ⟨.polynomial 56, [87, 37, 80], ⟨346, true, (29729/100000)⟩⟩, ⟨.polynomial 79, [88, 48, 30], ⟨349, true, (454137/1000000)⟩⟩, ⟨.polynomial 57, [86, 34, 78], ⟨358, true, (38431/125000)⟩⟩, ⟨.polynomial 58, [46, 93, 104, 16, 67], ⟨29, true, (33549/250000)⟩⟩, ⟨.polynomial 59, [13, 57, 97, 18, 64], ⟨234, true, (152103/1000000)⟩⟩, ⟨.polynomial 7, [19, 94, 10, 95, 67], ⟨126, true, (2391/20000)⟩⟩]
def state21 : List Endpoint := [⟨126, true, (2391/20000)⟩, ⟨234, true, (152103/1000000)⟩, ⟨29, true, (33549/250000)⟩, ⟨358, true, (38431/125000)⟩, ⟨349, true, (454137/1000000)⟩, ⟨346, true, (29729/100000)⟩, ⟨289, true, (462941/1000000)⟩, ⟨259, true, (169567/500000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def steps22 : List Step := [⟨.polynomial 9, [15, 3, 99, 91, 61], ⟨235, true, (31727/125000)⟩⟩, ⟨.polynomial 10, [19, 99, 105, 14, 81], ⟨457, true, (15559/125000)⟩⟩, ⟨.polynomial 80, [22, 88, 100, 56, 71], ⟨147, true, (90071/500000)⟩⟩, ⟨.polynomial 11, [101, 43, 22, 89, 72], ⟨479, true, (204407/1000000)⟩⟩, ⟨.polynomial 13, [12, 93, 4, 95, 77], ⟨156, true, (141151/1000000)⟩⟩, ⟨.polynomial 61, [99, 47, 94, 61, 35], ⟨139, true, (14881/100000)⟩⟩, ⟨.polynomial 81, [17, 61, 101, 11, 16], ⟨236, true, (177657/1000000)⟩⟩, ⟨.polynomial 63, [18, 58, 7, 92, 37], ⟨268, true, (204413/1000000)⟩⟩]
def state22 : List Endpoint := [⟨268, true, (204413/1000000)⟩, ⟨236, true, (177657/1000000)⟩, ⟨139, true, (14881/100000)⟩, ⟨156, true, (141151/1000000)⟩, ⟨479, true, (204407/1000000)⟩, ⟨147, true, (90071/500000)⟩, ⟨457, true, (15559/125000)⟩, ⟨235, true, (31727/125000)⟩] ++ state21
theorem checked22 : replayWithCorners facts clauses state21 steps22 = some state22 := by
  decide +kernel

def steps23 : List Step := [⟨.polynomial 82, [106, 30, 32, 94, 17], ⟨267, true, (19151/125000)⟩⟩, ⟨.polynomial 83, [23, 96, 16, 13, 77], ⟨359, true, (43951/200000)⟩⟩, ⟨.polynomial 16, [29, 93, 106, 97, 77], ⟨149, true, (121713/1000000)⟩⟩, ⟨.polynomial 18, [117, 109, 101, 60, 58, 12, 82], ⟨37, true, (195909/1000000)⟩⟩, ⟨.polynomial 19, [103, 23, 7, 13, 101, 25, 82], ⟨356, true, (256497/1000000)⟩⟩, ⟨.polynomial 20, [104, 111, 34, 14, 103, 33, 84], ⟨137, true, (102603/500000)⟩⟩, ⟨.polynomial 84, [104, 33, 48, 15, 4, 112, 85], ⟨379, true, (41689/250000)⟩⟩, ⟨.polynomial 64, [104, 34, 57, 16, 9, 26, 85], ⟨369, true, (16049/100000)⟩⟩]
def state23 : List Endpoint := [⟨369, true, (16049/100000)⟩, ⟨379, true, (41689/250000)⟩, ⟨137, true, (102603/500000)⟩, ⟨356, true, (256497/1000000)⟩, ⟨37, true, (195909/1000000)⟩, ⟨149, true, (121713/1000000)⟩, ⟨359, true, (43951/200000)⟩, ⟨267, true, (19151/125000)⟩] ++ state22
theorem checked23 : replayWithCorners facts clauses state22 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.polynomial 65, [64, 111, 21, 18, 121, 30, 84], ⟨36, true, (128997/1000000)⟩⟩, ⟨.polynomial 85, [108, 112, 106, 24, 4, 113, 89], ⟨156, true, (8839/62500)⟩⟩, ⟨.polynomial 86, [41, 37, 104, 114, 15, 113, 63], ⟨146, true, (207307/1000000)⟩⟩, ⟨.polynomial 22, [68, 109, 117, 125, 123, 18, 83], ⟨27, true, (52381/250000)⟩⟩, ⟨.polynomial 25, [123, 6, 120, 111, 67, 109, 96], ⟨567, true, (148649/1000000)⟩⟩, ⟨.polynomial 87, [128, 107, 21, 125, 48, 119, 33], ⟨26, true, (93509/1000000)⟩⟩, ⟨.polynomial 66, [130, 104, 121, 69, 68, 112, 79], ⟨38, true, (25851/200000)⟩⟩, ⟨.polynomial 67, [24, 57, 42, 113, 37, 21, 85], ⟨257, true, (46233/250000)⟩⟩]
def state24 : List Endpoint := [⟨257, true, (46233/250000)⟩, ⟨38, true, (25851/200000)⟩, ⟨26, true, (93509/1000000)⟩, ⟨567, true, (148649/1000000)⟩, ⟨27, true, (52381/250000)⟩, ⟨146, true, (207307/1000000)⟩, ⟨156, true, (8839/62500)⟩, ⟨36, true, (128997/1000000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def kept25 : List Endpoint := [⟨257, true, (46233/250000)⟩, ⟨38, true, (25851/200000)⟩, ⟨26, true, (93509/1000000)⟩, ⟨567, true, (148649/1000000)⟩, ⟨27, true, (52381/250000)⟩, ⟨146, true, (207307/1000000)⟩, ⟨156, true, (8839/62500)⟩, ⟨36, true, (128997/1000000)⟩, ⟨369, true, (16049/100000)⟩, ⟨379, true, (41689/250000)⟩, ⟨356, true, (256497/1000000)⟩, ⟨37, true, (195909/1000000)⟩, ⟨149, true, (121713/1000000)⟩, ⟨267, true, (19151/125000)⟩, ⟨268, true, (204413/1000000)⟩, ⟨236, true, (177657/1000000)⟩, ⟨139, true, (14881/100000)⟩, ⟨479, true, (204407/1000000)⟩, ⟨457, true, (15559/125000)⟩, ⟨126, true, (2391/20000)⟩, ⟨234, true, (152103/1000000)⟩, ⟨358, true, (38431/125000)⟩, ⟨289, true, (462941/1000000)⟩, ⟨259, true, (169567/500000)⟩, ⟨239, true, (204213/500000)⟩, ⟨17, true, (172669/500000)⟩, ⟨14, true, (212397/500000)⟩, ⟨45, true, (412853/1000000)⟩, ⟨249, true, (386199/500000)⟩, ⟨124, true, (180141/250000)⟩, ⟨679, true, (43137/250000)⟩, ⟨167, true, (60357/500000)⟩, ⟨279, true, (210311/500000)⟩, ⟨16, true, (16453/125000)⟩, ⟨569, true, (76567/500000)⟩, ⟨689, false, (433291/1000000)⟩, ⟨679, false, (127753/500000)⟩, ⟨579, true, (149843/1000000)⟩, ⟨169, false, (126289/500000)⟩, ⟨469, true, (272361/1000000)⟩, ⟨169, true, (97629/1000000)⟩, ⟨24, true, (193963/500000)⟩, ⟨257, false, (401807/1000000)⟩, ⟨127, false, (28627/50000)⟩, ⟨248, true, (74681/500000)⟩, ⟨267, false, (289337/1000000)⟩, ⟨349, false, (39328381183/50000000000)⟩, ⟨346, false, (294866962603/500000000000)⟩, ⟨345, false, (103151825647/200000000000)⟩, ⟨289, false, (436843/500000)⟩, ⟨128, false, (81055057417/100000000000)⟩, ⟨259, false, (674551/1000000)⟩, ⟨249, false, (436843/500000)⟩, ⟨246, false, (95067356419/200000000000)⟩, ⟨124, false, (5340464831/6250000000)⟩, ⟨245, false, (69/100)⟩, ⟨239, false, (737703/1000000)⟩, ⟨123, false, (25442638767/40000000000)⟩, ⟨48, false, (6749/10000)⟩, ⟨39, false, (8020598551/10000000000)⟩, ⟨13, false, (31807057821/50000000000)⟩, ⟨35, false, (10700775729/12500000000)⟩, ⟨34, false, (150318447973/200000000000)⟩, ⟨25, false, (592738401/1000000000)⟩, ⟨24, false, (11887943911/20000000000)⟩, ⟨678, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨468, true, (279/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨145, true, (2078427553/12500000000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (19125817229/40000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (244275826021/500000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (5520995469/50000000000)⟩, ⟨256, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (13005896543/25000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked25 : references state24 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 15, 16, 17, 18, 20, 22, 24, 25, 27, 30, 31, 38, 40, 41, 42, 43, 44, 46, 47, 48, 51, 52, 53, 57, 58, 60, 64, 66, 73, 81, 82, 83, 84, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132] = some kept25 := by decide +kernel

def steps25 : List Step := [⟨.polynomial 88, [83, 37, 22, 74, 24, 66, 42], ⟨389, true, (236363/1000000)⟩⟩, ⟨.polynomial 31, [22, 34, 87, 74, 2, 7, 62], ⟨168, true, (144019/1000000)⟩⟩, ⟨.polynomial 89, [43, 42, 28, 81, 93, 41, 56], ⟨69, true, (601/5000)⟩⟩, ⟨.polynomial 90, [24, 0, 89, 11, 4, 37, 64], ⟨689, true, (196397/1000000)⟩⟩, ⟨.polynomial 32, [8, 92, 86], ⟨24, true, (98881/250000)⟩⟩, ⟨.polynomial 33, [16, 93, 82], ⟨34, true, (381909/1000000)⟩⟩, ⟨.polynomial 37, [93, 90, 9], ⟨57, true, (334649/1000000)⟩⟩, ⟨.polynomial 69, [22, 86, 15], ⟨239, true, (431147/1000000)⟩⟩]
def state25 : List Endpoint := [⟨239, true, (431147/1000000)⟩, ⟨57, true, (334649/1000000)⟩, ⟨34, true, (381909/1000000)⟩, ⟨24, true, (98881/250000)⟩, ⟨689, true, (196397/1000000)⟩, ⟨69, true, (601/5000)⟩, ⟨168, true, (144019/1000000)⟩, ⟨389, true, (236363/1000000)⟩] ++ kept25
theorem checked25 : replayWithCorners facts clauses kept25 steps25 = some state25 := by
  decide +kernel

def steps26 : List Step := [⟨.polynomial 39, [90, 8, 26], ⟨245, true, (100601/250000)⟩⟩, ⟨.polynomial 40, [91, 22, 79], ⟨246, true, (42401/125000)⟩⟩, ⟨.polynomial 70, [0, 62, 89], ⟨469, false, (220739/500000)⟩⟩, ⟨.polynomial 71, [92, 30, 17], ⟨125, true, (176987/500000)⟩⟩, ⟨.polynomial 91, [26, 91, 8], ⟨289, true, (49381/100000)⟩⟩, ⟨.polynomial 42, [90, 87, 31], ⟨345, true, (38809/125000)⟩⟩, ⟨.polynomial 43, [91, 23, 31], ⟨349, true, (464163/1000000)⟩⟩, ⟨.polynomial 44, [10, 73], ⟨28, true, (67293/500000)⟩⟩]
def state26 : List Endpoint := [⟨28, true, (67293/500000)⟩, ⟨349, true, (464163/1000000)⟩, ⟨345, true, (38809/125000)⟩, ⟨289, true, (49381/100000)⟩, ⟨125, true, (176987/500000)⟩, ⟨469, false, (220739/500000)⟩, ⟨246, true, (42401/125000)⟩, ⟨245, true, (100601/250000)⟩] ++ state25
theorem checked26 : replayWithCorners facts clauses state25 steps26 = some state26 := by
  decide +kernel

def steps27 : List Step := [⟨.polynomial 92, [31, 61], ⟨237, true, (127409/1000000)⟩⟩, ⟨.polynomial 93, [53, 55], ⟨179, false, (339273/1000000)⟩⟩, ⟨.polynomial 46, [87, 53], ⟨489, true, (160829/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 7, 4,5, false⟩, [83, 101, 107, 23, 46, 10], ⟨457, true, (25511/200000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 3,7, false⟩, [83, 101, 107, 22, 31, 3, 94], ⟨367, true, (22909/200000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [82, 31, 108, 28, 106, 37, 88], ⟨169, true, (99063/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,5, false⟩, [82, 95, 55, 29, 49, 8, 94], ⟨456, true, (116079/500000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 5,7, true⟩, [82, 31, 20, 30, 16, 97, 60], ⟨567, true, (30099/200000)⟩⟩]
def state27 : List Endpoint := [⟨567, true, (30099/200000)⟩, ⟨456, true, (116079/500000)⟩, ⟨169, true, (99063/1000000)⟩, ⟨367, true, (22909/200000)⟩, ⟨457, true, (25511/200000)⟩, ⟨489, true, (160829/1000000)⟩, ⟨179, false, (339273/1000000)⟩, ⟨237, true, (127409/1000000)⟩] ++ state26
theorem checked27 : replayWithCorners facts clauses state26 steps27 = some state27 := by
  decide +kernel

def steps28 : List Step := [⟨.barycentric ⟨(2,3,1), 6, 4,9, false⟩, [81, 97, 43, 39, 52, 9, 36], ⟨469, true, (140607/500000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 5,1, false⟩, [82, 98, 44, 40, 13, 100], ⟨156, true, (141623/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 3,8, false⟩, [81, 6, 26, 108, 109, 102, 47], ⟨378, true, (121903/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,6), 7, 4,9, false⟩, [80, 97, 40, 109, 55, 2], ⟨479, true, (206139/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,6), 7, 5,9, false⟩, [81, 98, 41, 110, 51, 99, 62], ⟨579, true, (152921/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,6), 7, 6,9, false⟩, [82, 99, 42, 111, 108, 18], ⟨679, false, (62633/250000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 2,3, false⟩, [82, 5, 109, 20, 50, 22], ⟨236, true, (183583/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 2,1, true⟩, [83, 6, 110, 21, 60, 111], ⟨126, true, (119571/1000000)⟩⟩]
def state28 : List Endpoint := [⟨126, true, (119571/1000000)⟩, ⟨236, true, (183583/1000000)⟩, ⟨679, false, (62633/250000)⟩, ⟨579, true, (152921/1000000)⟩, ⟨479, true, (206139/1000000)⟩, ⟨378, true, (121903/1000000)⟩, ⟨156, true, (141623/1000000)⟩, ⟨469, true, (140607/500000)⟩] ++ state27
theorem checked28 : replayWithCorners facts clauses state27 steps28 = some state28 := by
  decide +kernel

def kept29 : List Endpoint := [⟨126, true, (119571/1000000)⟩, ⟨236, true, (183583/1000000)⟩, ⟨679, false, (62633/250000)⟩, ⟨579, true, (152921/1000000)⟩, ⟨479, true, (206139/1000000)⟩, ⟨378, true, (121903/1000000)⟩, ⟨156, true, (141623/1000000)⟩, ⟨469, true, (140607/500000)⟩, ⟨567, true, (30099/200000)⟩, ⟨456, true, (116079/500000)⟩, ⟨169, true, (99063/1000000)⟩, ⟨367, true, (22909/200000)⟩, ⟨457, true, (25511/200000)⟩, ⟨489, true, (160829/1000000)⟩, ⟨179, false, (339273/1000000)⟩, ⟨28, true, (67293/500000)⟩, ⟨289, true, (49381/100000)⟩, ⟨246, true, (42401/125000)⟩, ⟨239, true, (431147/1000000)⟩, ⟨34, true, (381909/1000000)⟩, ⟨24, true, (98881/250000)⟩, ⟨689, true, (196397/1000000)⟩, ⟨69, true, (601/5000)⟩, ⟨168, true, (144019/1000000)⟩, ⟨389, true, (236363/1000000)⟩, ⟨257, true, (46233/250000)⟩, ⟨146, true, (207307/1000000)⟩, ⟨369, true, (16049/100000)⟩, ⟨379, true, (41689/250000)⟩, ⟨149, true, (121713/1000000)⟩, ⟨267, true, (19151/125000)⟩, ⟨259, true, (169567/500000)⟩, ⟨17, true, (172669/500000)⟩, ⟨249, true, (386199/500000)⟩, ⟨679, true, (43137/250000)⟩, ⟨167, true, (60357/500000)⟩, ⟨279, true, (210311/500000)⟩, ⟨257, false, (401807/1000000)⟩, ⟨127, false, (28627/50000)⟩, ⟨248, true, (74681/500000)⟩, ⟨349, false, (39328381183/50000000000)⟩, ⟨346, false, (294866962603/500000000000)⟩, ⟨345, false, (103151825647/200000000000)⟩, ⟨289, false, (436843/500000)⟩, ⟨128, false, (81055057417/100000000000)⟩, ⟨259, false, (674551/1000000)⟩, ⟨249, false, (436843/500000)⟩, ⟨246, false, (95067356419/200000000000)⟩, ⟨124, false, (5340464831/6250000000)⟩, ⟨245, false, (69/100)⟩, ⟨239, false, (737703/1000000)⟩, ⟨123, false, (25442638767/40000000000)⟩, ⟨48, false, (6749/10000)⟩, ⟨39, false, (8020598551/10000000000)⟩, ⟨13, false, (31807057821/50000000000)⟩, ⟨35, false, (10700775729/12500000000)⟩, ⟨34, false, (150318447973/200000000000)⟩, ⟨24, false, (11887943911/20000000000)⟩, ⟨678, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨468, true, (279/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨145, true, (2078427553/12500000000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (19125817229/40000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (244275826021/500000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (5520995469/50000000000)⟩, ⟨256, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (13005896543/25000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked29 : references state28 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 19, 22, 24, 26, 27, 28, 29, 30, 31, 32, 37, 40, 41, 44, 45, 55, 57, 60, 62, 63, 64, 74, 75, 76, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124] = some kept29 := by decide +kernel

def steps29 : List Step := [⟨.barycentric ⟨(2,4,9), 6, 2,8, false⟩, [46, 7, 72, 17, 39, 16], ⟨268, true, (10381/50000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 4,1, true⟩, [47, 8, 73, 18, 49, 30], ⟨146, false, (96129/250000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 8,9, true⟩, [48, 9, 74, 19, 45, 15], ⟨689, false, (424359/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 2,9, false⟩, [49, 7, 39, 78, 49], ⟨279, false, (574547/1000000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 5,9, false⟩, [42, 39, 34, 4, 35, 64, 7], ⟨569, true, (4919/31250)⟩⟩, ⟨.barycentric ⟨(2,7,9), 6, 0,1, true⟩, [1, 39, 77, 35, 89, 37, 83], ⟨16, true, (26769/200000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,6, true⟩, [48, 18, 73, 76, 7, 23, 80], ⟨267, true, (159797/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,9, true⟩, [49, 19, 74, 77, 25, 40, 38], ⟨279, true, (220007/500000)⟩⟩]
def state29 : List Endpoint := [⟨279, true, (220007/500000)⟩, ⟨267, true, (159797/1000000)⟩, ⟨16, true, (26769/200000)⟩, ⟨569, true, (4919/31250)⟩, ⟨279, false, (574547/1000000)⟩, ⟨689, false, (424359/1000000)⟩, ⟨146, false, (96129/250000)⟩, ⟨268, true, (10381/50000)⟩] ++ kept29
theorem checked29 : replayWithCorners facts clauses kept29 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.barycentric ⟨(3,4,5), 7, 1,6, false⟩, [50, 20, 75, 78, 74, 34, 14], ⟨167, true, (122379/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 6,9, true⟩, [51, 21, 76, 79, 36, 16, 4], ⟨679, true, (90247/500000)⟩⟩, ⟨.barycentric ⟨(3,4,6), 7, 5,1, false⟩, [51, 73, 21, 80, 78, 75, 16], ⟨157, true, (4987/25000)⟩⟩, ⟨.polynomial 47, [74, 2], ⟨124, true, (722229/1000000)⟩⟩, ⟨.polynomial 48, [75, 2], ⟨249, true, (97543/125000)⟩⟩, ⟨.polynomial 1, [95, 93, 22], ⟨45, true, (209079/500000)⟩⟩, ⟨.polynomial 50, [94, 91, 22], ⟨57, true, (67299/200000)⟩⟩, ⟨.polynomial 51, [9, 92, 6], ⟨17, true, (43653/125000)⟩⟩]
def state30 : List Endpoint := [⟨17, true, (43653/125000)⟩, ⟨57, true, (67299/200000)⟩, ⟨45, true, (209079/500000)⟩, ⟨249, true, (97543/125000)⟩, ⟨124, true, (722229/1000000)⟩, ⟨157, true, (4987/25000)⟩, ⟨679, true, (90247/500000)⟩, ⟨167, true, (122379/1000000)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

def steps31 : List Step := [⟨.polynomial 94, [93, 38, 6], ⟨79, true, (196847/500000)⟩⟩, ⟨.polynomial 53, [18, 89, 44], ⟨239, true, (437073/1000000)⟩⟩, ⟨.polynomial 54, [93, 43, 30], ⟨245, true, (405487/1000000)⟩⟩, ⟨.polynomial 2, [94, 12, 82], ⟨246, true, (345797/1000000)⟩⟩, ⟨.polynomial 3, [66, 0, 92], ⟨469, false, (434889/1000000)⟩⟩, ⟨.polynomial 76, [67, 96, 13], ⟨479, false, (5323/15625)⟩⟩, ⟨.polynomial 77, [96, 22, 28], ⟨125, true, (177097/500000)⟩⟩, ⟨.polynomial 55, [97, 95, 18], ⟨259, true, (21463/62500)⟩⟩]
def state31 : List Endpoint := [⟨259, true, (21463/62500)⟩, ⟨125, true, (177097/500000)⟩, ⟨479, false, (5323/15625)⟩, ⟨469, false, (434889/1000000)⟩, ⟨246, true, (345797/1000000)⟩, ⟨245, true, (405487/1000000)⟩, ⟨239, true, (437073/1000000)⟩, ⟨79, true, (196847/500000)⟩] ++ state30
theorem checked31 : replayWithCorners facts clauses state30 steps31 = some state31 := by
  decide +kernel

def steps32 : List Step := [⟨.polynomial 78, [23, 96, 45], ⟨289, true, (497017/1000000)⟩⟩, ⟨.polynomial 56, [95, 36, 88], ⟨346, true, (60109/200000)⟩⟩, ⟨.polynomial 79, [96, 54, 30], ⟨349, true, (93179/200000)⟩⟩, ⟨.polynomial 57, [94, 32, 86], ⟨358, true, (307903/1000000)⟩⟩, ⟨.polynomial 58, [48, 101, 112, 15, 76], ⟨29, true, (136043/1000000)⟩⟩, ⟨.polynomial 95, [105, 16, 11, 68, 72], ⟨234, true, (19723/125000)⟩⟩, ⟨.polynomial 7, [18, 102, 10, 103, 76], ⟨126, true, (120581/1000000)⟩⟩, ⟨.polynomial 10, [17, 106, 112, 12, 88], ⟨457, true, (32217/250000)⟩⟩]
def state32 : List Endpoint := [⟨457, true, (32217/250000)⟩, ⟨126, true, (120581/1000000)⟩, ⟨234, true, (19723/125000)⟩, ⟨29, true, (136043/1000000)⟩, ⟨358, true, (307903/1000000)⟩, ⟨349, true, (93179/200000)⟩, ⟨346, true, (60109/200000)⟩, ⟨289, true, (497017/1000000)⟩] ++ state31
theorem checked32 : replayWithCorners facts clauses state31 steps32 = some state32 := by
  decide +kernel

def steps33 : List Step := [⟨.polynomial 80, [20, 95, 107, 58, 79], ⟨147, true, (22733/125000)⟩⟩, ⟨.polynomial 11, [108, 40, 20, 96, 80], ⟨479, true, (103847/500000)⟩⟩, ⟨.polynomial 13, [11, 100, 3, 102, 85], ⟨156, true, (14243/100000)⟩⟩, ⟨.polynomial 61, [106, 45, 101, 64, 33], ⟨139, true, (155303/1000000)⟩⟩, ⟨.polynomial 81, [16, 63, 108, 10, 15], ⟨236, true, (95941/500000)⟩⟩, ⟨.polynomial 63, [17, 60, 6, 99, 35], ⟨268, true, (217009/1000000)⟩⟩, ⟨.polynomial 96, [18, 48, 110, 64, 17], ⟨126, true, (1231/10000)⟩⟩, ⟨.polynomial 97, [120, 31, 22, 114, 17], ⟨27, true, (227593/1000000)⟩⟩]
def state33 : List Endpoint := [⟨27, true, (227593/1000000)⟩, ⟨126, true, (1231/10000)⟩, ⟨268, true, (217009/1000000)⟩, ⟨236, true, (95941/500000)⟩, ⟨139, true, (155303/1000000)⟩, ⟨156, true, (14243/100000)⟩, ⟨479, true, (103847/500000)⟩, ⟨147, true, (22733/125000)⟩] ++ state32
theorem checked33 : replayWithCorners facts clauses state32 steps33 = some state33 := by
  decide +kernel

def kept34 : List Endpoint := [⟨27, true, (227593/1000000)⟩, ⟨126, true, (1231/10000)⟩, ⟨268, true, (217009/1000000)⟩, ⟨236, true, (95941/500000)⟩, ⟨139, true, (155303/1000000)⟩, ⟨156, true, (14243/100000)⟩, ⟨479, true, (103847/500000)⟩, ⟨147, true, (22733/125000)⟩, ⟨457, true, (32217/250000)⟩, ⟨234, true, (19723/125000)⟩, ⟨29, true, (136043/1000000)⟩, ⟨358, true, (307903/1000000)⟩, ⟨349, true, (93179/200000)⟩, ⟨346, true, (60109/200000)⟩, ⟨289, true, (497017/1000000)⟩, ⟨259, true, (21463/62500)⟩, ⟨479, false, (5323/15625)⟩, ⟨246, true, (345797/1000000)⟩, ⟨245, true, (405487/1000000)⟩, ⟨239, true, (437073/1000000)⟩, ⟨79, true, (196847/500000)⟩, ⟨17, true, (43653/125000)⟩, ⟨57, true, (67299/200000)⟩, ⟨45, true, (209079/500000)⟩, ⟨249, true, (97543/125000)⟩, ⟨124, true, (722229/1000000)⟩, ⟨157, true, (4987/25000)⟩, ⟨679, true, (90247/500000)⟩, ⟨167, true, (122379/1000000)⟩, ⟨279, true, (220007/500000)⟩, ⟨16, true, (26769/200000)⟩, ⟨569, true, (4919/31250)⟩, ⟨279, false, (574547/1000000)⟩, ⟨689, false, (424359/1000000)⟩, ⟨679, false, (62633/250000)⟩, ⟨579, true, (152921/1000000)⟩, ⟨567, true, (30099/200000)⟩, ⟨169, true, (99063/1000000)⟩, ⟨179, false, (339273/1000000)⟩, ⟨28, true, (67293/500000)⟩, ⟨34, true, (381909/1000000)⟩, ⟨24, true, (98881/250000)⟩, ⟨389, true, (236363/1000000)⟩, ⟨257, false, (401807/1000000)⟩, ⟨127, false, (28627/50000)⟩, ⟨248, true, (74681/500000)⟩, ⟨349, false, (39328381183/50000000000)⟩, ⟨346, false, (294866962603/500000000000)⟩, ⟨345, false, (103151825647/200000000000)⟩, ⟨289, false, (436843/500000)⟩, ⟨128, false, (81055057417/100000000000)⟩, ⟨259, false, (674551/1000000)⟩, ⟨249, false, (436843/500000)⟩, ⟨246, false, (95067356419/200000000000)⟩, ⟨124, false, (5340464831/6250000000)⟩, ⟨245, false, (69/100)⟩, ⟨239, false, (737703/1000000)⟩, ⟨123, false, (25442638767/40000000000)⟩, ⟨48, false, (6749/10000)⟩, ⟨39, false, (8020598551/10000000000)⟩, ⟨13, false, (31807057821/50000000000)⟩, ⟨35, false, (10700775729/12500000000)⟩, ⟨34, false, (150318447973/200000000000)⟩, ⟨24, false, (11887943911/20000000000)⟩, ⟨678, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨468, true, (279/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨145, true, (2078427553/12500000000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (19125817229/40000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (244275826021/500000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (5520995469/50000000000)⟩, ⟨256, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (13005896543/25000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked34 : references state33 [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 12, 13, 14, 15, 16, 18, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 34, 35, 36, 37, 42, 43, 48, 50, 54, 55, 59, 60, 64, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125] = some kept34 := by decide +kernel

def steps34 : List Step := [⟨.polynomial 82, [80, 27, 29, 69, 16], ⟨267, true, (10587/62500)⟩⟩, ⟨.polynomial 98, [84, 36, 21, 67, 39], ⟨59, true, (29967/200000)⟩⟩, ⟨.polynomial 83, [21, 72, 17, 14, 54], ⟨359, true, (229647/1000000)⟩⟩, ⟨.polynomial 16, [27, 69, 81, 73, 54], ⟨149, true, (122809/1000000)⟩⟩, ⟨.polynomial 18, [92, 84, 77, 45, 26, 13, 59], ⟨37, true, (1603/8000)⟩⟩, ⟨.polynomial 19, [79, 22, 10, 14, 77, 23, 59], ⟨356, true, (263933/1000000)⟩⟩, ⟨.polynomial 20, [80, 86, 32, 15, 79, 31, 61], ⟨137, true, (41481/200000)⟩⟩, ⟨.polynomial 84, [80, 31, 42, 16, 4, 87, 62], ⟨379, true, (85549/500000)⟩⟩]
def state34 : List Endpoint := [⟨379, true, (85549/500000)⟩, ⟨137, true, (41481/200000)⟩, ⟨356, true, (263933/1000000)⟩, ⟨37, true, (1603/8000)⟩, ⟨149, true, (122809/1000000)⟩, ⟨359, true, (229647/1000000)⟩, ⟨59, true, (29967/200000)⟩, ⟨267, true, (10587/62500)⟩] ++ kept34
theorem checked34 : replayWithCorners facts clauses kept34 steps34 = some state34 := by
  decide +kernel

def steps35 : List Step := [⟨.polynomial 64, [80, 32, 45, 17, 12, 25, 62], ⟨369, true, (166073/1000000)⟩⟩, ⟨.polynomial 99, [36, 18, 1, 26, 0, 89, 61], ⟨367, true, (117993/1000000)⟩⟩, ⟨.polynomial 65, [50, 87, 23, 20, 97, 29, 62], ⟨36, true, (5359/40000)⟩⟩, ⟨.polynomial 85, [85, 88, 83, 26, 5, 89, 67], ⟨156, true, (35769/250000)⟩⟩, ⟨.polynomial 86, [40, 36, 81, 90, 19, 89, 44], ⟨146, true, (53381/250000)⟩⟩, ⟨.polynomial 100, [94, 19, 55, 93, 32, 80, 62], ⟨347, true, (2931/31250)⟩⟩, ⟨.polynomial 66, [104, 79, 95, 36, 53, 87, 57], ⟨38, true, (130559/1000000)⟩⟩, ⟨.polynomial 67, [24, 50, 39, 88, 34, 23, 61], ⟨257, true, (48637/250000)⟩⟩]
def state35 : List Endpoint := [⟨257, true, (48637/250000)⟩, ⟨38, true, (130559/1000000)⟩, ⟨347, true, (2931/31250)⟩, ⟨146, true, (53381/250000)⟩, ⟨156, true, (35769/250000)⟩, ⟨36, true, (5359/40000)⟩, ⟨367, true, (117993/1000000)⟩, ⟨369, true, (166073/1000000)⟩] ++ state34
theorem checked35 : replayWithCorners facts clauses state34 steps35 = some state35 := by
  decide +kernel

def steps36 : List Step := [⟨.polynomial 88, [97, 51, 30, 89, 35, 81, 59], ⟨389, true, (251593/1000000)⟩⟩, ⟨.polynomial 31, [28, 47, 101, 89, 2, 5, 78], ⟨168, true, (29071/200000)⟩⟩, ⟨.polynomial 101, [84, 100, 101, 54, 16, 46, 52], ⟨15, true, (81789/500000)⟩⟩, ⟨.polynomial 102, [108, 46, 40, 96, 19, 56, 63], ⟨69, true, (125423/1000000)⟩⟩, ⟨.polynomial 90, [31, 0, 104, 11, 5, 51, 81], ⟨689, true, (203751/1000000)⟩⟩, ⟨.polynomial 32, [21, 107, 101], ⟨24, true, (413593/1000000)⟩⟩, ⟨.polynomial 33, [17, 108, 8], ⟨34, true, (387167/1000000)⟩⟩, ⟨.polynomial 69, [26, 100, 14], ⟨239, true, (90191/200000)⟩⟩]
def state36 : List Endpoint := [⟨239, true, (90191/200000)⟩, ⟨34, true, (387167/1000000)⟩, ⟨24, true, (413593/1000000)⟩, ⟨689, true, (203751/1000000)⟩, ⟨69, true, (125423/1000000)⟩, ⟨15, true, (81789/500000)⟩, ⟨168, true, (29071/200000)⟩, ⟨389, true, (251593/1000000)⟩] ++ state35
theorem checked36 : replayWithCorners facts clauses state35 steps36 = some state36 := by
  decide +kernel

def steps37 : List Step := [⟨.polynomial 39, [104, 8, 32], ⟨245, true, (13013/31250)⟩⟩, ⟨.polynomial 40, [105, 24, 94], ⟨246, true, (5553/15625)⟩⟩, ⟨.polynomial 70, [0, 78, 103], ⟨469, false, (212647/500000)⟩⟩, ⟨.polynomial 71, [106, 28, 15], ⟨125, true, (44897/125000)⟩⟩, ⟨.polynomial 73, [27, 105, 55], ⟨279, true, (221443/500000)⟩⟩, ⟨.polynomial 91, [31, 106, 8], ⟨289, true, (3211/6250)⟩⟩, ⟨.polynomial 42, [16, 103, 38], ⟨345, true, (15783/50000)⟩⟩, ⟨.polynomial 103, [17, 21, 100], ⟨346, true, (60957/200000)⟩⟩]
def state37 : List Endpoint := [⟨346, true, (60957/200000)⟩, ⟨345, true, (15783/50000)⟩, ⟨289, true, (3211/6250)⟩, ⟨279, true, (221443/500000)⟩, ⟨125, true, (44897/125000)⟩, ⟨469, false, (212647/500000)⟩, ⟨246, true, (5553/15625)⟩, ⟨245, true, (13013/31250)⟩] ++ state36
theorem checked37 : replayWithCorners facts clauses state36 steps37 = some state37 := by
  decide +kernel

def kept38 : List Endpoint := [⟨346, true, (60957/200000)⟩, ⟨345, true, (15783/50000)⟩, ⟨289, true, (3211/6250)⟩, ⟨279, true, (221443/500000)⟩, ⟨125, true, (44897/125000)⟩, ⟨469, false, (212647/500000)⟩, ⟨246, true, (5553/15625)⟩, ⟨245, true, (13013/31250)⟩, ⟨239, true, (90191/200000)⟩, ⟨34, true, (387167/1000000)⟩, ⟨24, true, (413593/1000000)⟩, ⟨689, true, (203751/1000000)⟩, ⟨69, true, (125423/1000000)⟩, ⟨15, true, (81789/500000)⟩, ⟨168, true, (29071/200000)⟩, ⟨389, true, (251593/1000000)⟩, ⟨257, true, (48637/250000)⟩, ⟨347, true, (2931/31250)⟩, ⟨146, true, (53381/250000)⟩, ⟨36, true, (5359/40000)⟩, ⟨369, true, (166073/1000000)⟩, ⟨379, true, (85549/500000)⟩, ⟨137, true, (41481/200000)⟩, ⟨356, true, (263933/1000000)⟩, ⟨37, true, (1603/8000)⟩, ⟨149, true, (122809/1000000)⟩, ⟨267, true, (10587/62500)⟩, ⟨27, true, (227593/1000000)⟩, ⟨126, true, (1231/10000)⟩, ⟨236, true, (95941/500000)⟩, ⟨139, true, (155303/1000000)⟩, ⟨479, true, (103847/500000)⟩, ⟨234, true, (19723/125000)⟩, ⟨358, true, (307903/1000000)⟩, ⟨259, true, (21463/62500)⟩, ⟨17, true, (43653/125000)⟩, ⟨57, true, (67299/200000)⟩, ⟨45, true, (209079/500000)⟩, ⟨249, true, (97543/125000)⟩, ⟨679, true, (90247/500000)⟩, ⟨167, true, (122379/1000000)⟩, ⟨16, true, (26769/200000)⟩, ⟨569, true, (4919/31250)⟩, ⟨689, false, (424359/1000000)⟩, ⟨579, true, (152921/1000000)⟩, ⟨257, false, (401807/1000000)⟩, ⟨127, false, (28627/50000)⟩, ⟨248, true, (74681/500000)⟩, ⟨349, false, (39328381183/50000000000)⟩, ⟨346, false, (294866962603/500000000000)⟩, ⟨345, false, (103151825647/200000000000)⟩, ⟨289, false, (436843/500000)⟩, ⟨128, false, (81055057417/100000000000)⟩, ⟨259, false, (674551/1000000)⟩, ⟨249, false, (436843/500000)⟩, ⟨246, false, (95067356419/200000000000)⟩, ⟨124, false, (5340464831/6250000000)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (25442638767/40000000000)⟩, ⟨48, false, (6749/10000)⟩, ⟨39, false, (8020598551/10000000000)⟩, ⟨13, false, (31807057821/50000000000)⟩, ⟨35, false, (10700775729/12500000000)⟩, ⟨34, false, (150318447973/200000000000)⟩, ⟨24, false, (11887943911/20000000000)⟩, ⟨678, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨468, true, (279/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨145, true, (2078427553/12500000000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (19125817229/40000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (244275826021/500000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (5520995469/50000000000)⟩, ⟨256, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked38 : references state37 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 18, 19, 21, 23, 24, 25, 26, 27, 28, 31, 32, 33, 35, 36, 38, 41, 43, 47, 53, 54, 55, 56, 59, 60, 62, 63, 65, 67, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 121, 122] = some kept38 := by decide +kernel

def steps38 : List Step := [⟨.polynomial 43, [17, 21, 31], ⟨349, true, (59073/125000)⟩⟩, ⟨.polynomial 44, [11, 60], ⟨28, true, (70367/500000)⟩⟩, ⟨.polynomial 46, [71, 45], ⟨489, true, (32653/200000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 7, 4,5, false⟩, [67, 84, 90, 30, 40, 10], ⟨457, true, (65289/500000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 7, 5,1, false⟩, [67, 21, 91, 28, 17, 79, 76], ⟨157, true, (10161/50000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [67, 28, 91, 24, 89, 35, 72], ⟨169, true, (12471/125000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,5, false⟩, [67, 79, 47, 25, 43, 7, 78], ⟨456, true, (234529/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 5,7, true⟩, [67, 27, 19, 26, 43, 81, 51], ⟨567, true, (76713/500000)⟩⟩]
def state38 : List Endpoint := [⟨567, true, (76713/500000)⟩, ⟨456, true, (234529/1000000)⟩, ⟨169, true, (12471/125000)⟩, ⟨157, true, (10161/50000)⟩, ⟨457, true, (65289/500000)⟩, ⟨489, true, (32653/200000)⟩, ⟨28, true, (70367/500000)⟩, ⟨349, true, (59073/125000)⟩] ++ kept38
theorem checked38 : replayWithCorners facts clauses kept38 steps38 = some state38 := by
  decide +kernel

def steps39 : List Step := [⟨.barycentric ⟨(2,3,1), 6, 4,9, false⟩, [66, 81, 36, 37, 46, 7, 33], ⟨469, true, (286641/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 5,1, false⟩, [67, 82, 37, 38, 13, 84], ⟨156, true, (36263/250000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 3,8, false⟩, [67, 6, 26, 91, 92, 86, 43], ⟨378, true, (24393/200000)⟩⟩, ⟨.barycentric ⟨(2,4,6), 7, 4,9, false⟩, [66, 81, 37, 92, 49, 2], ⟨479, true, (52189/250000)⟩⟩, ⟨.barycentric ⟨(2,4,6), 7, 5,9, false⟩, [67, 82, 38, 93, 46, 83, 54], ⟨579, true, (154593/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,6), 7, 6,9, false⟩, [68, 83, 39, 94, 91, 18], ⟨679, false, (240681/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 2,3, false⟩, [68, 5, 92, 20, 46, 22], ⟨236, true, (200231/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 2,8, false⟩, [69, 6, 93, 21, 62, 17], ⟨268, true, (112441/500000)⟩⟩]
def state39 : List Endpoint := [⟨268, true, (112441/500000)⟩, ⟨236, true, (200231/1000000)⟩, ⟨679, false, (240681/1000000)⟩, ⟨579, true, (154593/1000000)⟩, ⟨479, true, (52189/250000)⟩, ⟨378, true, (24393/200000)⟩, ⟨156, true, (36263/250000)⟩, ⟨469, true, (286641/1000000)⟩] ++ state38
theorem checked39 : replayWithCorners facts clauses state38 steps39 = some state39 := by
  decide +kernel

def steps40 : List Step := [⟨.barycentric ⟨(2,4,9), 6, 4,1, true⟩, [70, 7, 94, 22, 72, 41], ⟨146, false, (365987/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 8,9, true⟩, [71, 8, 95, 23, 68, 14], ⟨689, false, (101979/250000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 2,9, false⟩, [72, 6, 21, 99, 72], ⟨279, false, (57193/100000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 5,9, false⟩, [65, 59, 45, 47, 53, 86, 6], ⟨569, true, (159767/1000000)⟩⟩, ⟨.barycentric ⟨(2,7,9), 6, 0,1, true⟩, [1, 59, 98, 46, 109, 55, 104], ⟨16, true, (134663/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,9, true⟩, [71, 17, 95, 38, 29, 59, 55], ⟨279, true, (449423/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 1,6, false⟩, [72, 18, 96, 39, 95, 40, 12], ⟨167, true, (62099/500000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 6,9, true⟩, [73, 19, 97, 40, 43, 14, 3], ⟨679, true, (184241/1000000)⟩⟩]
def state40 : List Endpoint := [⟨679, true, (184241/1000000)⟩, ⟨167, true, (62099/500000)⟩, ⟨279, true, (449423/1000000)⟩, ⟨16, true, (134663/1000000)⟩, ⟨569, true, (159767/1000000)⟩, ⟨279, false, (57193/100000)⟩, ⟨689, false, (101979/250000)⟩, ⟨146, false, (365987/1000000)⟩] ++ state39
theorem checked40 : replayWithCorners facts clauses state39 steps40 = some state40 := by
  decide +kernel

def steps41 : List Step := [⟨.polynomial 47, [94, 1], ⟨124, true, (45253/62500)⟩⟩, ⟨.polynomial 48, [95, 1], ⟨249, true, (784091/1000000)⟩⟩, ⟨.polynomial 104, [45, 5, 99], ⟨13, true, (180819/500000)⟩⟩, ⟨.polynomial 1, [115, 113, 20], ⟨45, true, (420529/1000000)⟩⟩, ⟨.polynomial 50, [114, 111, 20], ⟨57, true, (169713/500000)⟩⟩, ⟨.polynomial 51, [8, 112, 6], ⟨17, true, (351861/1000000)⟩⟩, ⟨.polynomial 94, [113, 42, 6], ⟨79, true, (50333/125000)⟩⟩, ⟨.polynomial 53, [16, 109, 51], ⟨239, true, (57413/125000)⟩⟩]
def state41 : List Endpoint := [⟨239, true, (57413/125000)⟩, ⟨79, true, (50333/125000)⟩, ⟨17, true, (351861/1000000)⟩, ⟨57, true, (169713/500000)⟩, ⟨45, true, (420529/1000000)⟩, ⟨13, true, (180819/500000)⟩, ⟨249, true, (784091/1000000)⟩, ⟨124, true, (45253/62500)⟩] ++ state40
theorem checked41 : replayWithCorners facts clauses state40 steps41 = some state41 := by
  decide +kernel

def kept42 : List Endpoint := [⟨239, true, (57413/125000)⟩, ⟨79, true, (50333/125000)⟩, ⟨17, true, (351861/1000000)⟩, ⟨57, true, (169713/500000)⟩, ⟨45, true, (420529/1000000)⟩, ⟨13, true, (180819/500000)⟩, ⟨249, true, (784091/1000000)⟩, ⟨124, true, (45253/62500)⟩, ⟨679, true, (184241/1000000)⟩, ⟨167, true, (62099/500000)⟩, ⟨279, true, (449423/1000000)⟩, ⟨16, true, (134663/1000000)⟩, ⟨569, true, (159767/1000000)⟩, ⟨279, false, (57193/100000)⟩, ⟨689, false, (101979/250000)⟩, ⟨146, false, (365987/1000000)⟩, ⟨268, true, (112441/500000)⟩, ⟨679, false, (240681/1000000)⟩, ⟨579, true, (154593/1000000)⟩, ⟨479, true, (52189/250000)⟩, ⟨378, true, (24393/200000)⟩, ⟨469, true, (286641/1000000)⟩, ⟨567, true, (76713/500000)⟩, ⟨169, true, (12471/125000)⟩, ⟨157, true, (10161/50000)⟩, ⟨457, true, (65289/500000)⟩, ⟨28, true, (70367/500000)⟩, ⟨346, true, (60957/200000)⟩, ⟨469, false, (212647/500000)⟩, ⟨246, true, (5553/15625)⟩, ⟨34, true, (387167/1000000)⟩, ⟨24, true, (413593/1000000)⟩, ⟨689, true, (203751/1000000)⟩, ⟨168, true, (29071/200000)⟩, ⟨389, true, (251593/1000000)⟩, ⟨257, true, (48637/250000)⟩, ⟨347, true, (2931/31250)⟩, ⟨146, true, (53381/250000)⟩, ⟨369, true, (166073/1000000)⟩, ⟨379, true, (85549/500000)⟩, ⟨137, true, (41481/200000)⟩, ⟨149, true, (122809/1000000)⟩, ⟨126, true, (1231/10000)⟩, ⟨257, false, (401807/1000000)⟩, ⟨127, false, (28627/50000)⟩, ⟨248, true, (74681/500000)⟩, ⟨349, false, (39328381183/50000000000)⟩, ⟨346, false, (294866962603/500000000000)⟩, ⟨345, false, (103151825647/200000000000)⟩, ⟨289, false, (436843/500000)⟩, ⟨128, false, (81055057417/100000000000)⟩, ⟨259, false, (674551/1000000)⟩, ⟨249, false, (436843/500000)⟩, ⟨246, false, (95067356419/200000000000)⟩, ⟨124, false, (5340464831/6250000000)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (25442638767/40000000000)⟩, ⟨48, false, (6749/10000)⟩, ⟨39, false, (8020598551/10000000000)⟩, ⟨13, false, (31807057821/50000000000)⟩, ⟨35, false, (10700775729/12500000000)⟩, ⟨24, false, (11887943911/20000000000)⟩, ⟨678, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨468, true, (279/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨145, true, (2078427553/12500000000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (19125817229/40000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (244275826021/500000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (5520995469/50000000000)⟩, ⟨256, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked42 : references state41 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 18, 19, 20, 21, 23, 24, 26, 27, 28, 30, 32, 37, 38, 41, 42, 43, 46, 47, 48, 49, 50, 52, 53, 54, 57, 60, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122] = some kept42 := by decide +kernel

def steps42 : List Step := [⟨.polynomial 54, [78, 35, 25], ⟨245, true, (209063/500000)⟩⟩, ⟨.polynomial 76, [53, 79, 11], ⟨479, false, (331263/1000000)⟩⟩, ⟨.polynomial 55, [79, 77, 14], ⟨259, true, (345767/1000000)⟩⟩, ⟨.polynomial 78, [19, 78, 35], ⟨289, true, (521633/1000000)⟩⟩, ⟨.polynomial 79, [40, 43, 23], ⟨349, true, (236823/500000)⟩⟩, ⟨.polynomial 57, [76, 25, 68], ⟨358, true, (61593/200000)⟩⟩, ⟨.polynomial 58, [37, 82, 92, 12, 60], ⟨29, true, (69393/500000)⟩⟩, ⟨.polynomial 95, [86, 13, 7, 52, 56], ⟨234, true, (161983/1000000)⟩⟩]
def state42 : List Endpoint := [⟨234, true, (161983/1000000)⟩, ⟨29, true, (69393/500000)⟩, ⟨358, true, (61593/200000)⟩, ⟨349, true, (236823/500000)⟩, ⟨289, true, (521633/1000000)⟩, ⟨259, true, (345767/1000000)⟩, ⟨479, false, (331263/1000000)⟩, ⟨245, true, (209063/500000)⟩] ++ kept42
theorem checked42 : replayWithCorners facts clauses kept42 steps42 = some state42 := by
  decide +kernel

def steps43 : List Step := [⟨.polynomial 10, [12, 86, 92, 7, 69], ⟨457, true, (8201/62500)⟩⟩, ⟨.polynomial 80, [16, 76, 87, 46, 62], ⟨147, true, (45859/250000)⟩⟩, ⟨.polynomial 11, [88, 31, 16, 77, 63], ⟨479, true, (209489/1000000)⟩⟩, ⟨.polynomial 61, [85, 34, 81, 52, 26], ⟨139, true, (32877/200000)⟩⟩, ⟨.polynomial 81, [41, 50, 87, 39, 40], ⟨236, true, (8217/40000)⟩⟩, ⟨.polynomial 63, [42, 46, 55, 79, 28], ⟨268, true, (58747/250000)⟩⟩, ⟨.polynomial 96, [43, 37, 89, 51, 42], ⟨126, true, (130061/1000000)⟩⟩, ⟨.polynomial 105, [37, 38, 27, 24, 32], ⟨156, true, (73021/500000)⟩⟩]
def state43 : List Endpoint := [⟨156, true, (73021/500000)⟩, ⟨126, true, (130061/1000000)⟩, ⟨268, true, (58747/250000)⟩, ⟨236, true, (8217/40000)⟩, ⟨139, true, (32877/200000)⟩, ⟨479, true, (209489/1000000)⟩, ⟨147, true, (45859/250000)⟩, ⟨457, true, (8201/62500)⟩] ++ state42
theorem checked43 : replayWithCorners facts clauses state42 steps43 = some state43 := by
  decide +kernel

def steps44 : List Step := [⟨.polynomial 97, [100, 26, 17, 94, 14], ⟨27, true, (119609/500000)⟩⟩, ⟨.polynomial 82, [95, 25, 27, 84, 15], ⟨267, true, (177897/1000000)⟩⟩, ⟨.polynomial 83, [18, 86, 15, 13, 70], ⟨359, true, (236339/1000000)⟩⟩, ⟨.polynomial 16, [25, 83, 95, 87, 70], ⟨149, true, (4933/40000)⟩⟩, ⟨.polynomial 106, [25, 98, 60, 51, 22, 12, 74], ⟨37, true, (206453/1000000)⟩⟩, ⟨.polynomial 19, [93, 50, 5, 13, 91, 20, 75], ⟨356, true, (272063/1000000)⟩⟩, ⟨.polynomial 20, [94, 100, 46, 14, 93, 29, 77], ⟨137, true, (104871/500000)⟩⟩, ⟨.polynomial 84, [94, 29, 41, 15, 4, 101, 78], ⟨379, true, (43457/250000)⟩⟩]
def state44 : List Endpoint := [⟨379, true, (43457/250000)⟩, ⟨137, true, (104871/500000)⟩, ⟨356, true, (272063/1000000)⟩, ⟨37, true, (206453/1000000)⟩, ⟨149, true, (4933/40000)⟩, ⟨359, true, (236339/1000000)⟩, ⟨267, true, (177897/1000000)⟩, ⟨27, true, (119609/500000)⟩] ++ state43
theorem checked44 : replayWithCorners facts clauses state43 steps44 = some state44 := by
  decide +kernel

def steps45 : List Step := [⟨.polynomial 64, [94, 30, 47, 16, 12, 53, 78], ⟨369, true, (172623/1000000)⟩⟩, ⟨.polynomial 99, [33, 17, 1, 54, 0, 103, 77], ⟨367, true, (61621/500000)⟩⟩, ⟨.polynomial 65, [56, 101, 53, 19, 111, 26, 78], ⟨36, true, (69259/500000)⟩⟩, ⟨.polynomial 86, [36, 33, 94, 103, 17, 102, 40], ⟨146, true, (218053/1000000)⟩⟩, ⟨.polynomial 100, [107, 17, 62, 106, 28, 93, 77], ⟨347, true, (97971/1000000)⟩⟩, ⟨.polynomial 66, [116, 92, 108, 32, 55, 100, 72], ⟨38, true, (6633/50000)⟩⟩, ⟨.polynomial 67, [22, 48, 36, 101, 30, 21, 76], ⟨257, true, (40233/200000)⟩⟩, ⟨.polynomial 88, [110, 49, 27, 102, 31, 94, 74], ⟨389, true, (262823/1000000)⟩⟩]
def state45 : List Endpoint := [⟨389, true, (262823/1000000)⟩, ⟨257, true, (40233/200000)⟩, ⟨38, true, (6633/50000)⟩, ⟨347, true, (97971/1000000)⟩, ⟨146, true, (218053/1000000)⟩, ⟨36, true, (69259/500000)⟩, ⟨367, true, (61621/500000)⟩, ⟨369, true, (172623/1000000)⟩] ++ state44
theorem checked45 : replayWithCorners facts clauses state44 steps45 = some state45 := by
  decide +kernel

def kept46 : List Endpoint := [⟨389, true, (262823/1000000)⟩, ⟨257, true, (40233/200000)⟩, ⟨38, true, (6633/50000)⟩, ⟨347, true, (97971/1000000)⟩, ⟨146, true, (218053/1000000)⟩, ⟨36, true, (69259/500000)⟩, ⟨367, true, (61621/500000)⟩, ⟨369, true, (172623/1000000)⟩, ⟨379, true, (43457/250000)⟩, ⟨137, true, (104871/500000)⟩, ⟨356, true, (272063/1000000)⟩, ⟨37, true, (206453/1000000)⟩, ⟨149, true, (4933/40000)⟩, ⟨267, true, (177897/1000000)⟩, ⟨27, true, (119609/500000)⟩, ⟨156, true, (73021/500000)⟩, ⟨126, true, (130061/1000000)⟩, ⟨268, true, (58747/250000)⟩, ⟨236, true, (8217/40000)⟩, ⟨139, true, (32877/200000)⟩, ⟨479, true, (209489/1000000)⟩, ⟨457, true, (8201/62500)⟩, ⟨234, true, (161983/1000000)⟩, ⟨358, true, (61593/200000)⟩, ⟨259, true, (345767/1000000)⟩, ⟨245, true, (209063/500000)⟩, ⟨17, true, (351861/1000000)⟩, ⟨57, true, (169713/500000)⟩, ⟨45, true, (420529/1000000)⟩, ⟨249, true, (784091/1000000)⟩, ⟨124, true, (45253/62500)⟩, ⟨679, true, (184241/1000000)⟩, ⟨167, true, (62099/500000)⟩, ⟨16, true, (134663/1000000)⟩, ⟨569, true, (159767/1000000)⟩, ⟨689, false, (101979/250000)⟩, ⟨579, true, (154593/1000000)⟩, ⟨169, true, (12471/125000)⟩, ⟨257, false, (401807/1000000)⟩, ⟨127, false, (28627/50000)⟩, ⟨248, true, (74681/500000)⟩, ⟨349, false, (39328381183/50000000000)⟩, ⟨346, false, (294866962603/500000000000)⟩, ⟨345, false, (103151825647/200000000000)⟩, ⟨289, false, (436843/500000)⟩, ⟨128, false, (81055057417/100000000000)⟩, ⟨259, false, (674551/1000000)⟩, ⟨249, false, (436843/500000)⟩, ⟨246, false, (95067356419/200000000000)⟩, ⟨124, false, (5340464831/6250000000)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (25442638767/40000000000)⟩, ⟨48, false, (6749/10000)⟩, ⟨39, false, (8020598551/10000000000)⟩, ⟨13, false, (31807057821/50000000000)⟩, ⟨35, false, (10700775729/12500000000)⟩, ⟨24, false, (11887943911/20000000000)⟩, ⟨678, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨468, true, (279/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨145, true, (2078427553/12500000000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (19125817229/40000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (5520995469/50000000000)⟩, ⟨256, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked46 : references state45 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15, 16, 17, 18, 19, 20, 21, 23, 24, 26, 29, 31, 34, 35, 36, 38, 39, 40, 41, 43, 44, 46, 50, 55, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119] = some kept46 := by decide +kernel

def steps46 : List Step := [⟨.polynomial 31, [23, 33, 76, 65, 2, 15, 55], ⟨168, true, (14647/100000)⟩⟩, ⟨.polynomial 107, [26, 38, 64, 17, 25, 5, 48], ⟨156, true, (73943/500000)⟩⟩, ⟨.polynomial 102, [82, 33, 28, 71, 16, 39, 41], ⟨69, true, (64383/500000)⟩⟩, ⟨.polynomial 90, [26, 0, 79, 10, 5, 37, 58], ⟨689, true, (13189/62500)⟩⟩, ⟨.polynomial 32, [18, 82, 76], ⟨24, true, (212609/500000)⟩⟩, ⟨.polynomial 33, [16, 83, 8], ⟨34, true, (24839/62500)⟩⟩, ⟨.polynomial 38, [24, 22, 71], ⟨123, true, (214243/500000)⟩⟩, ⟨.polynomial 69, [25, 76, 14], ⟨239, true, (58881/125000)⟩⟩]
def state46 : List Endpoint := [⟨239, true, (58881/125000)⟩, ⟨123, true, (214243/500000)⟩, ⟨34, true, (24839/62500)⟩, ⟨24, true, (212609/500000)⟩, ⟨689, true, (13189/62500)⟩, ⟨69, true, (64383/500000)⟩, ⟨156, true, (73943/500000)⟩, ⟨168, true, (14647/100000)⟩] ++ kept46
theorem checked46 : replayWithCorners facts clauses kept46 steps46 = some state46 := by
  decide +kernel

def steps47 : List Step := [⟨.polynomial 39, [80, 9, 29], ⟨245, true, (425381/1000000)⟩⟩, ⟨.polynomial 40, [81, 22, 71], ⟨246, true, (363897/1000000)⟩⟩, ⟨.polynomial 70, [0, 57, 79], ⟨469, false, (416789/1000000)⟩⟩, ⟨.polynomial 71, [82, 27, 9], ⟨125, true, (370947/1000000)⟩⟩, ⟨.polynomial 72, [28, 29, 11], ⟨128, true, (511519/1000000)⟩⟩, ⟨.polynomial 73, [26, 82, 44], ⟨279, true, (227569/500000)⟩⟩, ⟨.polynomial 42, [17, 80, 35], ⟨345, true, (322187/1000000)⟩⟩, ⟨.polynomial 103, [18, 21, 77], ⟨346, true, (314213/1000000)⟩⟩]
def state47 : List Endpoint := [⟨346, true, (314213/1000000)⟩, ⟨345, true, (322187/1000000)⟩, ⟨279, true, (227569/500000)⟩, ⟨128, true, (511519/1000000)⟩, ⟨125, true, (370947/1000000)⟩, ⟨469, false, (416789/1000000)⟩, ⟨246, true, (363897/1000000)⟩, ⟨245, true, (425381/1000000)⟩] ++ state46
theorem checked47 : replayWithCorners facts clauses state46 steps47 = some state47 := by
  decide +kernel

def steps48 : List Step := [⟨.polynomial 43, [19, 24, 36], ⟨349, true, (60161/125000)⟩⟩, ⟨.polynomial 44, [12, 69], ⟨28, true, (14469/100000)⟩⟩, ⟨.polynomial 46, [79, 53], ⟨489, true, (671/4000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 7, 4,5, false⟩, [75, 91, 97, 33, 47, 10], ⟨457, true, (132351/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [75, 30, 97, 25, 95, 39, 79], ⟨169, true, (20151/200000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,5, false⟩, [75, 86, 54, 26, 49, 6, 85], ⟨456, true, (236449/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 5,7, true⟩, [75, 29, 19, 27, 49, 88, 58], ⟨567, true, (78337/500000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,9, false⟩, [74, 88, 39, 41, 52, 6, 35], ⟨469, true, (293131/1000000)⟩⟩]
def state48 : List Endpoint := [⟨469, true, (293131/1000000)⟩, ⟨567, true, (78337/500000)⟩, ⟨456, true, (236449/1000000)⟩, ⟨169, true, (20151/200000)⟩, ⟨457, true, (132351/1000000)⟩, ⟨489, true, (671/4000)⟩, ⟨28, true, (14469/100000)⟩, ⟨349, true, (60161/125000)⟩] ++ state47
theorem checked48 : replayWithCorners facts clauses state47 steps48 = some state48 := by
  decide +kernel

def steps49 : List Step := [⟨.barycentric ⟨(2,3,1), 6, 5,1, false⟩, [75, 89, 40, 42, 12, 91], ⟨156, true, (76003/500000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 3,8, false⟩, [75, 5, 26, 97, 98, 93, 48], ⟨378, true, (121973/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 2,8, false⟩, [75, 30, 42, 16, 66, 13], ⟨268, true, (3759/15625)⟩⟩, ⟨.barycentric ⟨(2,4,6), 7, 4,1, false⟩, [75, 89, 40, 99, 57, 31], ⟨147, true, (92161/500000)⟩⟩, ⟨.barycentric ⟨(2,4,6), 7, 4,9, false⟩, [76, 90, 41, 100, 57, 4], ⟨479, true, (210759/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,6), 7, 5,9, false⟩, [77, 91, 42, 101, 53, 92, 63], ⟨579, true, (155517/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,6), 7, 6,9, false⟩, [78, 92, 43, 102, 99, 19], ⟨679, false, (14719/62500)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 2,3, false⟩, [78, 7, 100, 21, 53, 23], ⟨236, true, (213437/1000000)⟩⟩]
def state49 : List Endpoint := [⟨236, true, (213437/1000000)⟩, ⟨679, false, (14719/62500)⟩, ⟨579, true, (155517/1000000)⟩, ⟨479, true, (210759/1000000)⟩, ⟨147, true, (92161/500000)⟩, ⟨268, true, (3759/15625)⟩, ⟨378, true, (121973/1000000)⟩, ⟨156, true, (76003/500000)⟩] ++ state48
theorem checked49 : replayWithCorners facts clauses state48 steps49 = some state49 := by
  decide +kernel

def steps50 : List Step := [⟨.barycentric ⟨(2,4,9), 6, 4,1, true⟩, [79, 8, 101, 22, 81, 44], ⟨146, false, (356259/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 8,9, true⟩, [80, 9, 102, 23, 77, 14], ⟨689, false, (398933/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 2,9, false⟩, [81, 5, 20, 106, 81], ⟨279, false, (569927/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 4,1, true⟩, [82, 6, 21, 107, 84, 47], ⟨147, false, (305263/1000000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 5,9, false⟩, [75, 68, 49, 52, 60, 95, 6], ⟨569, true, (162033/1000000)⟩⟩, ⟨.barycentric ⟨(2,7,9), 6, 0,1, true⟩, [2, 68, 106, 50, 117, 63, 112], ⟨16, true, (3381/25000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,1, true⟩, [81, 18, 104, 41, 31, 68, 26], ⟨127, true, (224691/500000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,9, true⟩, [82, 19, 105, 42, 31, 68, 63], ⟨279, true, (456953/1000000)⟩⟩]
def state50 : List Endpoint := [⟨279, true, (456953/1000000)⟩, ⟨127, true, (224691/500000)⟩, ⟨16, true, (3381/25000)⟩, ⟨569, true, (162033/1000000)⟩, ⟨147, false, (305263/1000000)⟩, ⟨279, false, (569927/1000000)⟩, ⟨689, false, (398933/1000000)⟩, ⟨146, false, (356259/1000000)⟩] ++ state49
theorem checked50 : replayWithCorners facts clauses state49 steps50 = some state50 := by
  decide +kernel

def kept51 : List Endpoint := [⟨279, true, (456953/1000000)⟩, ⟨127, true, (224691/500000)⟩, ⟨16, true, (3381/25000)⟩, ⟨569, true, (162033/1000000)⟩, ⟨147, false, (305263/1000000)⟩, ⟨279, false, (569927/1000000)⟩, ⟨689, false, (398933/1000000)⟩, ⟨146, false, (356259/1000000)⟩, ⟨236, true, (213437/1000000)⟩, ⟨679, false, (14719/62500)⟩, ⟨579, true, (155517/1000000)⟩, ⟨479, true, (210759/1000000)⟩, ⟨147, true, (92161/500000)⟩, ⟨268, true, (3759/15625)⟩, ⟨378, true, (121973/1000000)⟩, ⟨156, true, (76003/500000)⟩, ⟨469, true, (293131/1000000)⟩, ⟨567, true, (78337/500000)⟩, ⟨456, true, (236449/1000000)⟩, ⟨169, true, (20151/200000)⟩, ⟨457, true, (132351/1000000)⟩, ⟨28, true, (14469/100000)⟩, ⟨346, true, (314213/1000000)⟩, ⟨469, false, (416789/1000000)⟩, ⟨246, true, (363897/1000000)⟩, ⟨34, true, (24839/62500)⟩, ⟨689, true, (13189/62500)⟩, ⟨69, true, (64383/500000)⟩, ⟨168, true, (14647/100000)⟩, ⟨389, true, (262823/1000000)⟩, ⟨257, true, (40233/200000)⟩, ⟨347, true, (97971/1000000)⟩, ⟨146, true, (218053/1000000)⟩, ⟨367, true, (61621/500000)⟩, ⟨369, true, (172623/1000000)⟩, ⟨379, true, (43457/250000)⟩, ⟨137, true, (104871/500000)⟩, ⟨149, true, (4933/40000)⟩, ⟨267, true, (177897/1000000)⟩, ⟨126, true, (130061/1000000)⟩, ⟨257, false, (401807/1000000)⟩, ⟨127, false, (28627/50000)⟩, ⟨248, true, (74681/500000)⟩, ⟨349, false, (39328381183/50000000000)⟩, ⟨346, false, (294866962603/500000000000)⟩, ⟨345, false, (103151825647/200000000000)⟩, ⟨289, false, (436843/500000)⟩, ⟨128, false, (81055057417/100000000000)⟩, ⟨259, false, (674551/1000000)⟩, ⟨249, false, (436843/500000)⟩, ⟨246, false, (95067356419/200000000000)⟩, ⟨124, false, (5340464831/6250000000)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (25442638767/40000000000)⟩, ⟨39, false, (8020598551/10000000000)⟩, ⟨35, false, (10700775729/12500000000)⟩, ⟨24, false, (11887943911/20000000000)⟩, ⟨678, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨468, true, (279/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨145, true, (2078427553/12500000000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (19125817229/40000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (5520995469/50000000000)⟩, ⟨256, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked51 : references state50 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 22, 24, 29, 30, 34, 36, 37, 39, 40, 41, 43, 44, 46, 47, 48, 49, 52, 53, 56, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 93, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121] = some kept51 := by decide +kernel

def steps51 : List Step := [⟨.barycentric ⟨(3,4,5), 7, 1,6, false⟩, [45, 20, 66, 31, 65, 32, 15], ⟨167, true, (126757/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 6,9, true⟩, [46, 21, 67, 32, 35, 17, 4], ⟨679, true, (188389/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,6), 7, 5,1, false⟩, [46, 64, 35, 33, 69, 66, 17], ⟨157, true, (206419/1000000)⟩⟩, ⟨.polynomial 48, [65, 1], ⟨249, true, (788239/1000000)⟩⟩, ⟨.polynomial 1, [83, 81, 22], ⟨45, true, (422449/1000000)⟩⟩, ⟨.polynomial 50, [82, 79, 22], ⟨57, true, (171337/500000)⟩⟩, ⟨.polynomial 51, [8, 80, 5], ⟨17, true, (354997/1000000)⟩⟩, ⟨.polynomial 94, [81, 34, 5], ⟨79, true, (82031/200000)⟩⟩]
def state51 : List Endpoint := [⟨79, true, (82031/200000)⟩, ⟨17, true, (354997/1000000)⟩, ⟨57, true, (171337/500000)⟩, ⟨45, true, (422449/1000000)⟩, ⟨249, true, (788239/1000000)⟩, ⟨157, true, (206419/1000000)⟩, ⟨679, true, (188389/1000000)⟩, ⟨167, true, (126757/1000000)⟩] ++ kept51
theorem checked51 : replayWithCorners facts clauses kept51 steps51 = some state51 := by
  decide +kernel

def steps52 : List Step := [⟨.polynomial 52, [16, 47, 73], ⟨123, true, (218249/500000)⟩⟩, ⟨.polynomial 53, [17, 78, 43], ⟨239, true, (23953/50000)⟩⟩, ⟨.polynomial 54, [82, 40, 30], ⟨245, true, (106629/250000)⟩⟩, ⟨.polynomial 75, [83, 12, 23], ⟨124, true, (45419/62500)⟩⟩, ⟨.polynomial 76, [61, 84, 12], ⟨479, false, (323733/1000000)⟩⟩, ⟨.polynomial 55, [84, 82, 16], ⟨259, true, (348033/1000000)⟩⟩, ⟨.polynomial 108, [53, 27, 42], ⟨128, true, (517107/1000000)⟩⟩, ⟨.polynomial 109, [53, 84, 13], ⟨279, true, (229643/500000)⟩⟩]
def state52 : List Endpoint := [⟨279, true, (229643/500000)⟩, ⟨128, true, (517107/1000000)⟩, ⟨259, true, (348033/1000000)⟩, ⟨479, false, (323733/1000000)⟩, ⟨124, true, (45419/62500)⟩, ⟨245, true, (106629/250000)⟩, ⟨239, true, (23953/50000)⟩, ⟨123, true, (218249/500000)⟩] ++ state51
theorem checked52 : replayWithCorners facts clauses state51 steps52 = some state52 := by
  decide +kernel

def steps53 : List Step := [⟨.polynomial 109, [21, 85, 14], ⟨267, false, (144269/500000)⟩⟩, ⟨.polynomial 78, [30, 86, 43], ⟨289, true, (2723/5000)⟩⟩, ⟨.polynomial 110, [49, 54, 30], ⟨134, true, (98407/200000)⟩⟩, ⟨.polynomial 79, [50, 54, 30], ⟨349, true, (241279/500000)⟩⟩, ⟨.polynomial 57, [86, 34, 78], ⟨358, true, (307973/1000000)⟩⟩, ⟨.polynomial 95, [94, 17, 11, 63, 67], ⟨234, true, (82901/500000)⟩⟩, ⟨.polynomial 10, [17, 94, 100, 11, 78], ⟨457, true, (132829/1000000)⟩⟩, ⟨.polynomial 11, [95, 39, 19, 85, 73], ⟨479, true, (21157/100000)⟩⟩]
def state53 : List Endpoint := [⟨479, true, (21157/100000)⟩, ⟨457, true, (132829/1000000)⟩, ⟨234, true, (82901/500000)⟩, ⟨358, true, (307973/1000000)⟩, ⟨349, true, (241279/500000)⟩, ⟨134, true, (98407/200000)⟩, ⟨289, true, (2723/5000)⟩, ⟨267, false, (144269/500000)⟩] ++ state52
theorem checked53 : replayWithCorners facts clauses state52 steps53 = some state53 := by
  decide +kernel

def steps54 : List Step := [⟨.polynomial 61, [5, 43, 89, 61, 31], ⟨139, true, (171347/1000000)⟩⟩, ⟨.polynomial 81, [49, 59, 94, 47, 48], ⟨236, true, (55207/250000)⟩⟩, ⟨.polynomial 63, [50, 54, 65, 87, 33], ⟨268, true, (50293/200000)⟩⟩, ⟨.polynomial 96, [51, 46, 96, 59, 50], ⟨126, true, (136623/1000000)⟩⟩, ⟨.polynomial 105, [45, 47, 31, 27, 37], ⟨156, true, (154241/1000000)⟩⟩, ⟨.polynomial 97, [107, 13, 21, 101, 16], ⟨27, true, (249767/1000000)⟩⟩, ⟨.polynomial 111, [102, 29, 31, 92, 13], ⟨147, true, (185697/1000000)⟩⟩, ⟨.polynomial 82, [103, 29, 15, 93, 18], ⟨267, true, (9303/50000)⟩⟩]
def state54 : List Endpoint := [⟨267, true, (9303/50000)⟩, ⟨147, true, (185697/1000000)⟩, ⟨27, true, (249767/1000000)⟩, ⟨156, true, (154241/1000000)⟩, ⟨126, true, (136623/1000000)⟩, ⟨268, true, (50293/200000)⟩, ⟨236, true, (55207/250000)⟩, ⟨139, true, (171347/1000000)⟩] ++ state53
theorem checked54 : replayWithCorners facts clauses state53 steps54 = some state54 := by
  decide +kernel

def kept55 : List Endpoint := [⟨267, true, (9303/50000)⟩, ⟨147, true, (185697/1000000)⟩, ⟨27, true, (249767/1000000)⟩, ⟨156, true, (154241/1000000)⟩, ⟨126, true, (136623/1000000)⟩, ⟨268, true, (50293/200000)⟩, ⟨236, true, (55207/250000)⟩, ⟨139, true, (171347/1000000)⟩, ⟨479, true, (21157/100000)⟩, ⟨457, true, (132829/1000000)⟩, ⟨234, true, (82901/500000)⟩, ⟨358, true, (307973/1000000)⟩, ⟨349, true, (241279/500000)⟩, ⟨289, true, (2723/5000)⟩, ⟨128, true, (517107/1000000)⟩, ⟨259, true, (348033/1000000)⟩, ⟨124, true, (45419/62500)⟩, ⟨245, true, (106629/250000)⟩, ⟨239, true, (23953/50000)⟩, ⟨123, true, (218249/500000)⟩, ⟨17, true, (354997/1000000)⟩, ⟨57, true, (171337/500000)⟩, ⟨45, true, (422449/1000000)⟩, ⟨249, true, (788239/1000000)⟩, ⟨157, true, (206419/1000000)⟩, ⟨679, true, (188389/1000000)⟩, ⟨167, true, (126757/1000000)⟩, ⟨127, true, (224691/500000)⟩, ⟨16, true, (3381/25000)⟩, ⟨569, true, (162033/1000000)⟩, ⟨147, false, (305263/1000000)⟩, ⟨279, false, (569927/1000000)⟩, ⟨689, false, (398933/1000000)⟩, ⟨579, true, (155517/1000000)⟩, ⟨169, true, (20151/200000)⟩, ⟨28, true, (14469/100000)⟩, ⟨346, true, (314213/1000000)⟩, ⟨246, true, (363897/1000000)⟩, ⟨34, true, (24839/62500)⟩, ⟨389, true, (262823/1000000)⟩, ⟨257, false, (401807/1000000)⟩, ⟨127, false, (28627/50000)⟩, ⟨248, true, (74681/500000)⟩, ⟨349, false, (39328381183/50000000000)⟩, ⟨346, false, (294866962603/500000000000)⟩, ⟨345, false, (103151825647/200000000000)⟩, ⟨289, false, (436843/500000)⟩, ⟨128, false, (81055057417/100000000000)⟩, ⟨259, false, (674551/1000000)⟩, ⟨249, false, (436843/500000)⟩, ⟨246, false, (95067356419/200000000000)⟩, ⟨124, false, (5340464831/6250000000)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (25442638767/40000000000)⟩, ⟨39, false, (8020598551/10000000000)⟩, ⟨35, false, (10700775729/12500000000)⟩, ⟨24, false, (11887943911/20000000000)⟩, ⟨678, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨468, true, (279/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨145, true, (2078427553/12500000000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (19125817229/40000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (5520995469/50000000000)⟩, ⟨256, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked55 : references state54 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 17, 18, 20, 21, 22, 23, 25, 26, 27, 28, 29, 30, 31, 33, 34, 35, 36, 37, 38, 42, 51, 53, 54, 56, 57, 61, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113] = some kept55 := by decide +kernel

def steps55 : List Step := [⟨.polynomial 83, [18, 63, 15, 12, 49], ⟨359, true, (12161/50000)⟩⟩, ⟨.polynomial 16, [24, 60, 71, 64, 49], ⟨149, true, (123897/1000000)⟩⟩, ⟨.polynomial 112, [25, 27, 71, 10, 33], ⟨469, true, (11803/40000)⟩⟩, ⟨.polynomial 19, [70, 40, 6, 13, 68, 20, 54], ⟨356, true, (279979/1000000)⟩⟩, ⟨.polynomial 20, [71, 76, 28, 14, 70, 20, 56], ⟨137, true, (211993/1000000)⟩⟩, ⟨.polynomial 84, [71, 28, 38, 15, 4, 77, 57], ⟨379, true, (22049/125000)⟩⟩, ⟨.polynomial 64, [71, 29, 40, 16, 13, 43, 57], ⟨369, true, (178313/1000000)⟩⟩, ⟨.polynomial 113, [45, 11, 43, 87, 86, 26, 58], ⟨36, true, (145251/1000000)⟩⟩]
def state55 : List Endpoint := [⟨36, true, (145251/1000000)⟩, ⟨369, true, (178313/1000000)⟩, ⟨379, true, (22049/125000)⟩, ⟨137, true, (211993/1000000)⟩, ⟨356, true, (279979/1000000)⟩, ⟨469, true, (11803/40000)⟩, ⟨149, true, (123897/1000000)⟩, ⟨359, true, (12161/50000)⟩] ++ kept55
theorem checked55 : replayWithCorners facts clauses kept55 steps55 = some state55 := by
  decide +kernel

def steps56 : List Step := [⟨.polynomial 86, [34, 31, 70, 78, 9, 77, 39], ⟨146, true, (223631/1000000)⟩⟩, ⟨.polynomial 87, [89, 71, 13, 87, 37, 81, 39], ⟨26, true, (111157/1000000)⟩⟩, ⟨.polynomial 100, [83, 18, 49, 82, 28, 70, 56], ⟨347, true, (10149/100000)⟩⟩, ⟨.polynomial 66, [92, 69, 84, 32, 46, 77, 51], ⟨38, true, (134327/1000000)⟩⟩, ⟨.polynomial 67, [22, 45, 35, 78, 30, 21, 55], ⟨257, true, (103439/500000)⟩⟩, ⟨.polynomial 114, [32, 71, 27, 79, 86, 37, 53], ⟨138, true, (67123/250000)⟩⟩, ⟨.polynomial 88, [87, 47, 27, 80, 32, 72, 54], ⟨389, true, (10917/40000)⟩⟩, ⟨.polynomial 31, [26, 43, 91, 80, 3, 18, 70], ⟨168, true, (148249/1000000)⟩⟩]
def state56 : List Endpoint := [⟨168, true, (148249/1000000)⟩, ⟨389, true, (10917/40000)⟩, ⟨138, true, (67123/250000)⟩, ⟨257, true, (103439/500000)⟩, ⟨38, true, (134327/1000000)⟩, ⟨347, true, (10149/100000)⟩, ⟨26, true, (111157/1000000)⟩, ⟨146, true, (223631/1000000)⟩] ++ state55
theorem checked56 : replayWithCorners facts clauses state55 steps56 = some state56 := by
  decide +kernel

def steps57 : List Step := [⟨.polynomial 115, [89, 41, 1, 16, 34, 73, 62], ⟨367, true, (129169/1000000)⟩⟩, ⟨.polynomial 102, [97, 42, 37, 86, 19, 51, 58], ⟨69, true, (66109/500000)⟩⟩, ⟨.polynomial 90, [29, 0, 94, 11, 6, 47, 73], ⟨689, true, (217547/1000000)⟩⟩, ⟨.polynomial 38, [25, 23, 84], ⟨123, true, (450451/1000000)⟩⟩, ⟨.polynomial 69, [26, 89, 13], ⟨239, true, (492141/1000000)⟩⟩, ⟨.polynomial 39, [93, 8, 30], ⟨245, true, (432707/1000000)⟩⟩, ⟨.polynomial 116, [94, 49, 23], ⟨124, true, (728079/1000000)⟩⟩, ⟨.polynomial 40, [95, 23, 85], ⟨246, true, (18603/50000)⟩⟩]
def state57 : List Endpoint := [⟨246, true, (18603/50000)⟩, ⟨124, true, (728079/1000000)⟩, ⟨245, true, (432707/1000000)⟩, ⟨239, true, (492141/1000000)⟩, ⟨123, true, (450451/1000000)⟩, ⟨689, true, (217547/1000000)⟩, ⟨69, true, (66109/500000)⟩, ⟨367, true, (129169/1000000)⟩] ++ state56
theorem checked57 : replayWithCorners facts clauses state56 steps57 = some state57 := by
  decide +kernel

def steps58 : List Step := [⟨.polynomial 70, [0, 73, 93], ⟨469, false, (204313/500000)⟩⟩, ⟨.polynomial 117, [97, 74, 33], ⟨279, false, (142279/250000)⟩⟩, ⟨.polynomial 71, [97, 30, 29], ⟨125, true, (47983/125000)⟩⟩, ⟨.polynomial 72, [31, 32, 11], ⟨128, true, (536337/1000000)⟩⟩, ⟨.polynomial 73, [97, 2, 53], ⟨267, false, (287727/1000000)⟩⟩, ⟨.polynomial 73, [29, 98, 54], ⟨279, true, (467449/1000000)⟩⟩, ⟨.polynomial 42, [19, 96, 39], ⟨345, true, (327319/1000000)⟩⟩, ⟨.polynomial 103, [20, 14, 93], ⟨346, true, (323659/1000000)⟩⟩]
def state58 : List Endpoint := [⟨346, true, (323659/1000000)⟩, ⟨345, true, (327319/1000000)⟩, ⟨279, true, (467449/1000000)⟩, ⟨267, false, (287727/1000000)⟩, ⟨128, true, (536337/1000000)⟩, ⟨125, true, (47983/125000)⟩, ⟨279, false, (142279/250000)⟩, ⟨469, false, (204313/500000)⟩] ++ state57
theorem checked58 : replayWithCorners facts clauses state57 steps58 = some state58 := by
  decide +kernel

def steps59 : List Step := [⟨.polynomial 43, [21, 26, 40], ⟨349, true, (122363/250000)⟩⟩, ⟨.polynomial 118, [94, 30, 65], ⟨489, true, (87571/500000)⟩⟩, ⟨.polynomial 92, [40, 5], ⟨237, true, (79359/500000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 7, 4,5, false⟩, [91, 107, 113, 37, 57, 13], ⟨457, true, (66899/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [91, 32, 113, 28, 111, 43, 95], ⟨169, true, (101511/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 5,7, true⟩, [91, 30, 19, 29, 58, 103, 70], ⟨567, true, (39957/250000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,5, false⟩, [91, 103, 42, 44, 16, 7, 102], ⟨456, true, (239821/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,9, false⟩, [92, 104, 43, 45, 62, 6, 37], ⟨469, true, (5991/20000)⟩⟩]
def state59 : List Endpoint := [⟨469, true, (5991/20000)⟩, ⟨456, true, (239821/1000000)⟩, ⟨567, true, (39957/250000)⟩, ⟨169, true, (101511/1000000)⟩, ⟨457, true, (66899/500000)⟩, ⟨237, true, (79359/500000)⟩, ⟨489, true, (87571/500000)⟩, ⟨349, true, (122363/250000)⟩] ++ state58
theorem checked59 : replayWithCorners facts clauses state58 steps59 = some state59 := by
  decide +kernel

def kept60 : List Endpoint := [⟨469, true, (5991/20000)⟩, ⟨456, true, (239821/1000000)⟩, ⟨567, true, (39957/250000)⟩, ⟨169, true, (101511/1000000)⟩, ⟨457, true, (66899/500000)⟩, ⟨237, true, (79359/500000)⟩, ⟨489, true, (87571/500000)⟩, ⟨346, true, (323659/1000000)⟩, ⟨279, true, (467449/1000000)⟩, ⟨128, true, (536337/1000000)⟩, ⟨125, true, (47983/125000)⟩, ⟨469, false, (204313/500000)⟩, ⟨246, true, (18603/50000)⟩, ⟨124, true, (728079/1000000)⟩, ⟨239, true, (492141/1000000)⟩, ⟨123, true, (450451/1000000)⟩, ⟨689, true, (217547/1000000)⟩, ⟨69, true, (66109/500000)⟩, ⟨367, true, (129169/1000000)⟩, ⟨168, true, (148249/1000000)⟩, ⟨138, true, (67123/250000)⟩, ⟨257, true, (103439/500000)⟩, ⟨347, true, (10149/100000)⟩, ⟨26, true, (111157/1000000)⟩, ⟨146, true, (223631/1000000)⟩, ⟨369, true, (178313/1000000)⟩, ⟨379, true, (22049/125000)⟩, ⟨137, true, (211993/1000000)⟩, ⟨149, true, (123897/1000000)⟩, ⟨359, true, (12161/50000)⟩, ⟨267, true, (9303/50000)⟩, ⟨126, true, (136623/1000000)⟩, ⟨236, true, (55207/250000)⟩, ⟨234, true, (82901/500000)⟩, ⟨259, true, (348033/1000000)⟩, ⟨17, true, (354997/1000000)⟩, ⟨249, true, (788239/1000000)⟩, ⟨679, true, (188389/1000000)⟩, ⟨167, true, (126757/1000000)⟩, ⟨257, false, (401807/1000000)⟩, ⟨248, true, (74681/500000)⟩, ⟨349, false, (39328381183/50000000000)⟩, ⟨346, false, (294866962603/500000000000)⟩, ⟨345, false, (103151825647/200000000000)⟩, ⟨289, false, (436843/500000)⟩, ⟨128, false, (81055057417/100000000000)⟩, ⟨259, false, (674551/1000000)⟩, ⟨249, false, (436843/500000)⟩, ⟨246, false, (95067356419/200000000000)⟩, ⟨124, false, (5340464831/6250000000)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (25442638767/40000000000)⟩, ⟨39, false, (8020598551/10000000000)⟩, ⟨35, false, (10700775729/12500000000)⟩, ⟨24, false, (11887943911/20000000000)⟩, ⟨678, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨468, true, (279/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨145, true, (2078427553/12500000000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (19125817229/40000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (5520995469/50000000000)⟩, ⟨256, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked60 : references state59 [0, 1, 2, 3, 4, 5, 6, 8, 10, 12, 13, 15, 16, 17, 19, 20, 21, 22, 23, 24, 26, 27, 29, 30, 31, 33, 34, 35, 38, 39, 40, 44, 46, 50, 55, 60, 63, 65, 66, 80, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 117, 118, 119, 120] = some kept60 := by decide +kernel

def steps60 : List Step := [⟨.barycentric ⟨(2,3,1), 6, 5,1, false⟩, [51, 63, 31, 32, 10, 65], ⟨156, true, (158827/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 5,9, false⟩, [52, 64, 32, 33, 35, 30, 58], ⟨569, true, (32511/200000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 2,1, false⟩, [51, 26, 33, 14, 51], ⟨126, false, (8087/31250)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 2,8, false⟩, [52, 27, 34, 15, 43, 12], ⟨268, true, (32177/125000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 4,1, true⟩, [53, 28, 35, 16, 53], ⟨146, false, (5403/15625)⟩⟩, ⟨.barycentric ⟨(2,4,6), 7, 2,1, false⟩, [53, 65, 35, 75, 54, 2], ⟨127, false, (570749/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,6), 7, 4,1, false⟩, [54, 66, 36, 76, 19, 30], ⟨147, true, (93101/500000)⟩⟩, ⟨.barycentric ⟨(2,4,6), 7, 4,9, false⟩, [55, 67, 37, 77, 43, 7], ⟨479, true, (106413/500000)⟩⟩]
def state60 : List Endpoint := [⟨479, true, (106413/500000)⟩, ⟨147, true, (93101/500000)⟩, ⟨127, false, (570749/1000000)⟩, ⟨146, false, (5403/15625)⟩, ⟨268, true, (32177/125000)⟩, ⟨126, false, (8087/31250)⟩, ⟨569, true, (32511/200000)⟩, ⟨156, true, (158827/1000000)⟩] ++ kept60
theorem checked60 : replayWithCorners facts clauses kept60 steps60 = some state60 := by
  decide +kernel

def steps61 : List Step := [⟨.barycentric ⟨(2,4,6), 7, 5,9, false⟩, [56, 68, 38, 78, 42, 69, 6], ⟨579, true, (31301/200000)⟩⟩, ⟨.barycentric ⟨(2,4,6), 7, 6,9, false⟩, [57, 69, 39, 79, 76, 20], ⟨679, false, (46107/200000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 2,3, false⟩, [57, 10, 77, 22, 43, 24], ⟨236, true, (227227/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 8,9, true⟩, [58, 11, 78, 23, 55, 17], ⟨689, false, (389983/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 2,4, true⟩, [59, 4, 20, 82, 59], ⟨247, false, (193411/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 2,9, false⟩, [60, 5, 21, 83, 60], ⟨279, false, (28393/50000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 4,9, true⟩, [61, 6, 22, 84, 61], ⟨479, false, (313237/1000000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 5,9, false⟩, [9, 53, 45, 46, 49, 72, 6], ⟨569, true, (164841/1000000)⟩⟩]
def state61 : List Endpoint := [⟨569, true, (164841/1000000)⟩, ⟨479, false, (313237/1000000)⟩, ⟨279, false, (28393/50000)⟩, ⟨247, false, (193411/1000000)⟩, ⟨689, false, (389983/1000000)⟩, ⟨236, true, (227227/1000000)⟩, ⟨679, false, (46107/200000)⟩, ⟨579, true, (31301/200000)⟩] ++ state60
theorem checked61 : replayWithCorners facts clauses state60 steps61 = some state61 := by
  decide +kernel

def steps62 : List Step := [⟨.barycentric ⟨(2,7,9), 6, 0,1, true⟩, [2, 53, 83, 46, 93, 51, 89], ⟨16, true, (135907/1000000)⟩⟩, ⟨.barycentric ⟨(2,7,9), 6, 2,4, true⟩, [3, 54, 84, 47, 4, 64], ⟨246, false, (118107/250000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,1, true⟩, [61, 22, 82, 40, 33, 31, 28], ⟨127, true, (92641/200000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 1,6, false⟩, [62, 23, 83, 41, 82, 43, 18], ⟨167, true, (32377/250000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 6,9, true⟩, [63, 24, 84, 42, 45, 20, 4], ⟨679, true, (96313/500000)⟩⟩, ⟨.barycentric ⟨(3,4,6), 7, 5,1, false⟩, [63, 81, 39, 43, 86, 83, 20], ⟨157, true, (105407/500000)⟩⟩, ⟨.polynomial 48, [82, 1], ⟨249, true, (198119/250000)⟩⟩, ⟨.polynomial 1, [99, 97, 24], ⟨45, true, (425821/1000000)⟩⟩]
def state62 : List Endpoint := [⟨45, true, (425821/1000000)⟩, ⟨249, true, (198119/250000)⟩, ⟨157, true, (105407/500000)⟩, ⟨679, true, (96313/500000)⟩, ⟨167, true, (32377/250000)⟩, ⟨127, true, (92641/200000)⟩, ⟨246, false, (118107/250000)⟩, ⟨16, true, (135907/1000000)⟩] ++ state61
theorem checked62 : replayWithCorners facts clauses state61 steps62 = some state62 := by
  decide +kernel

def steps63 : List Step := [⟨.polynomial 50, [98, 96, 26], ⟨57, true, (86457/250000)⟩⟩, ⟨.polynomial 51, [8, 97, 5], ⟨17, true, (71683/200000)⟩⟩, ⟨.polynomial 94, [98, 43, 5], ⟨79, true, (104461/250000)⟩⟩, ⟨.polynomial 52, [16, 58, 90], ⟨123, true, (9137/20000)⟩⟩, ⟨.polynomial 53, [17, 95, 53], ⟨239, true, (24927/50000)⟩⟩, ⟨.polynomial 54, [99, 50, 33], ⟨245, true, (108419/250000)⟩⟩, ⟨.polynomial 75, [100, 11, 23], ⟨124, true, (742407/1000000)⟩⟩, ⟨.polynomial 55, [100, 98, 15], ⟨259, true, (350841/1000000)⟩⟩]
def state63 : List Endpoint := [⟨259, true, (350841/1000000)⟩, ⟨124, true, (742407/1000000)⟩, ⟨245, true, (108419/250000)⟩, ⟨239, true, (24927/50000)⟩, ⟨123, true, (9137/20000)⟩, ⟨79, true, (104461/250000)⟩, ⟨17, true, (71683/200000)⟩, ⟨57, true, (86457/250000)⟩] ++ state62
theorem checked63 : replayWithCorners facts clauses state62 steps63 = some state63 := by
  decide +kernel

def steps64 : List Step := [⟨.polynomial 108, [63, 28, 51], ⟨128, true, (33893/62500)⟩⟩, ⟨.polynomial 109, [63, 100, 12], ⟨279, true, (235843/500000)⟩⟩, ⟨.polynomial 109, [20, 101, 13], ⟨267, false, (141117/500000)⟩⟩, ⟨.polynomial 78, [31, 102, 51], ⟨289, true, (567963/1000000)⟩⟩, ⟨.polynomial 119, [58, 100, 40], ⟨345, true, (10259/31250)⟩⟩, ⟨.polynomial 110, [59, 64, 30], ⟨134, true, (99937/200000)⟩⟩, ⟨.polynomial 79, [60, 64, 30], ⟨349, true, (122677/250000)⟩⟩, ⟨.polynomial 95, [110, 16, 10, 79, 83], ⟨234, true, (10599/62500)⟩⟩]
def state64 : List Endpoint := [⟨234, true, (10599/62500)⟩, ⟨349, true, (122677/250000)⟩, ⟨134, true, (99937/200000)⟩, ⟨345, true, (10259/31250)⟩, ⟨289, true, (567963/1000000)⟩, ⟨267, false, (141117/500000)⟩, ⟨279, true, (235843/500000)⟩, ⟨128, true, (33893/62500)⟩] ++ state63
theorem checked64 : replayWithCorners facts clauses state63 steps64 = some state64 := by
  decide +kernel

def kept65 : List Endpoint := [⟨234, true, (10599/62500)⟩, ⟨349, true, (122677/250000)⟩, ⟨134, true, (99937/200000)⟩, ⟨345, true, (10259/31250)⟩, ⟨289, true, (567963/1000000)⟩, ⟨267, false, (141117/500000)⟩, ⟨279, true, (235843/500000)⟩, ⟨128, true, (33893/62500)⟩, ⟨259, true, (350841/1000000)⟩, ⟨124, true, (742407/1000000)⟩, ⟨245, true, (108419/250000)⟩, ⟨239, true, (24927/50000)⟩, ⟨123, true, (9137/20000)⟩, ⟨79, true, (104461/250000)⟩, ⟨17, true, (71683/200000)⟩, ⟨57, true, (86457/250000)⟩, ⟨45, true, (425821/1000000)⟩, ⟨249, true, (198119/250000)⟩, ⟨157, true, (105407/500000)⟩, ⟨679, true, (96313/500000)⟩, ⟨167, true, (32377/250000)⟩, ⟨127, true, (92641/200000)⟩, ⟨246, false, (118107/250000)⟩, ⟨16, true, (135907/1000000)⟩, ⟨569, true, (164841/1000000)⟩, ⟨479, false, (313237/1000000)⟩, ⟨279, false, (28393/50000)⟩, ⟨689, false, (389983/1000000)⟩, ⟨679, false, (46107/200000)⟩, ⟨579, true, (31301/200000)⟩, ⟨127, false, (570749/1000000)⟩, ⟨146, false, (5403/15625)⟩, ⟨567, true, (39957/250000)⟩, ⟨169, true, (101511/1000000)⟩, ⟨237, true, (79359/500000)⟩, ⟨346, true, (323659/1000000)⟩, ⟨469, false, (204313/500000)⟩, ⟨246, true, (18603/50000)⟩, ⟨138, true, (67123/250000)⟩, ⟨347, true, (10149/100000)⟩, ⟨26, true, (111157/1000000)⟩, ⟨146, true, (223631/1000000)⟩, ⟨369, true, (178313/1000000)⟩, ⟨137, true, (211993/1000000)⟩, ⟨149, true, (123897/1000000)⟩, ⟨257, false, (401807/1000000)⟩, ⟨349, false, (39328381183/50000000000)⟩, ⟨346, false, (294866962603/500000000000)⟩, ⟨345, false, (103151825647/200000000000)⟩, ⟨289, false, (436843/500000)⟩, ⟨128, false, (81055057417/100000000000)⟩, ⟨259, false, (674551/1000000)⟩, ⟨249, false, (436843/500000)⟩, ⟨124, false, (5340464831/6250000000)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (25442638767/40000000000)⟩, ⟨39, false, (8020598551/10000000000)⟩, ⟨35, false, (10700775729/12500000000)⟩, ⟨24, false, (11887943911/20000000000)⟩, ⟨678, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨468, true, (279/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨145, true, (2078427553/12500000000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (19125817229/40000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (5520995469/50000000000)⟩, ⟨256, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked65 : references state64 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 28, 30, 31, 34, 35, 42, 43, 45, 47, 51, 52, 60, 62, 63, 64, 65, 67, 68, 79, 81, 82, 83, 84, 85, 86, 87, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 117] = some kept65 := by decide +kernel

def steps65 : List Step := [⟨.polynomial 10, [16, 74, 79, 10, 58], ⟨457, true, (134477/1000000)⟩⟩, ⟨.polynomial 61, [3, 34, 68, 45, 32], ⟨139, true, (180009/1000000)⟩⟩, ⟨.polynomial 81, [39, 44, 73, 37, 38], ⟨236, true, (118009/500000)⟩⟩, ⟨.polynomial 96, [40, 36, 74, 44, 39], ⟨126, true, (143323/1000000)⟩⟩, ⟨.polynomial 105, [36, 37, 28, 24, 32], ⟨156, true, (162979/1000000)⟩⟩, ⟨.polynomial 97, [84, 11, 18, 79, 30], ⟨27, true, (264101/1000000)⟩⟩, ⟨.polynomial 111, [80, 26, 27, 70, 11], ⟨147, true, (195307/1000000)⟩⟩, ⟨.polynomial 82, [81, 26, 13, 71, 32], ⟨267, true, (98617/500000)⟩⟩]
def state65 : List Endpoint := [⟨267, true, (98617/500000)⟩, ⟨147, true, (195307/1000000)⟩, ⟨27, true, (264101/1000000)⟩, ⟨156, true, (162979/1000000)⟩, ⟨126, true, (143323/1000000)⟩, ⟨236, true, (118009/500000)⟩, ⟨139, true, (180009/1000000)⟩, ⟨457, true, (134477/1000000)⟩] ++ kept65
theorem checked65 : replayWithCorners facts clauses kept65 steps65 = some state65 := by
  decide +kernel

def steps66 : List Step := [⟨.polynomial 82, [82, 27, 14, 72, 13], ⟨479, true, (218899/1000000)⟩⟩, ⟨.polynomial 83, [20, 74, 17, 10, 61], ⟨359, true, (125059/500000)⟩⟩, ⟨.polynomial 16, [27, 71, 82, 75, 61], ⟨149, true, (124481/1000000)⟩⟩, ⟨.polynomial 112, [28, 30, 82, 2, 37], ⟨469, true, (76167/250000)⟩⟩, ⟨.polynomial 120, [24, 88, 55, 52, 46, 35, 42], ⟨36, true, (153521/1000000)⟩⟩, ⟨.polynomial 19, [82, 50, 8, 13, 80, 23, 66], ⟨356, true, (287743/1000000)⟩⟩, ⟨.polynomial 20, [83, 88, 32, 14, 82, 23, 68], ⟨137, true, (216321/1000000)⟩⟩, ⟨.polynomial 64, [82, 32, 48, 15, 13, 52, 68], ⟨369, true, (184779/1000000)⟩⟩]
def state66 : List Endpoint := [⟨369, true, (184779/1000000)⟩, ⟨137, true, (216321/1000000)⟩, ⟨356, true, (287743/1000000)⟩, ⟨36, true, (153521/1000000)⟩, ⟨469, true, (76167/250000)⟩, ⟨149, true, (124481/1000000)⟩, ⟨359, true, (125059/500000)⟩, ⟨479, true, (218899/1000000)⟩] ++ state65
theorem checked66 : replayWithCorners facts clauses state65 steps66 = some state66 := by
  decide +kernel

def steps67 : List Step := [⟨.polynomial 86, [36, 33, 80, 88, 9, 87, 42], ⟨146, true, (57701/250000)⟩⟩, ⟨.polynomial 26, [54, 15, 88, 19, 34, 84, 53], ⟨123, true, (228993/500000)⟩⟩, ⟨.polynomial 29, [83, 52, 26, 57, 35, 86, 72], ⟨379, true, (5619/31250)⟩⟩, ⟨.polynomial 121, [1, 81, 57, 93, 94, 12, 69], ⟨347, true, (52881/500000)⟩⟩, ⟨.polynomial 67, [20, 49, 37, 88, 31, 19, 66], ⟨257, true, (106337/500000)⟩⟩, ⟨.polynomial 114, [3, 81, 28, 89, 96, 39, 66], ⟨138, true, (280311/1000000)⟩⟩, ⟨.polynomial 88, [97, 51, 26, 90, 33, 82, 67], ⟨389, true, (28307/100000)⟩⟩, ⟨.polynomial 115, [98, 42, 0, 15, 34, 82, 72], ⟨367, true, (68737/500000)⟩⟩]
def state67 : List Endpoint := [⟨367, true, (68737/500000)⟩, ⟨389, true, (28307/100000)⟩, ⟨138, true, (280311/1000000)⟩, ⟨257, true, (106337/500000)⟩, ⟨347, true, (52881/500000)⟩, ⟨379, true, (5619/31250)⟩, ⟨123, true, (228993/500000)⟩, ⟨146, true, (57701/250000)⟩] ++ state66
theorem checked67 : replayWithCorners facts clauses state66 steps67 = some state67 := by
  decide +kernel

def kept68 : List Endpoint := [⟨367, true, (68737/500000)⟩, ⟨138, true, (280311/1000000)⟩, ⟨257, true, (106337/500000)⟩, ⟨347, true, (52881/500000)⟩, ⟨379, true, (5619/31250)⟩, ⟨146, true, (57701/250000)⟩, ⟨369, true, (184779/1000000)⟩, ⟨137, true, (216321/1000000)⟩, ⟨356, true, (287743/1000000)⟩, ⟨36, true, (153521/1000000)⟩, ⟨469, true, (76167/250000)⟩, ⟨149, true, (124481/1000000)⟩, ⟨359, true, (125059/500000)⟩, ⟨479, true, (218899/1000000)⟩, ⟨267, true, (98617/500000)⟩, ⟨147, true, (195307/1000000)⟩, ⟨27, true, (264101/1000000)⟩, ⟨156, true, (162979/1000000)⟩, ⟨126, true, (143323/1000000)⟩, ⟨236, true, (118009/500000)⟩, ⟨139, true, (180009/1000000)⟩, ⟨457, true, (134477/1000000)⟩, ⟨234, true, (10599/62500)⟩, ⟨345, true, (10259/31250)⟩, ⟨259, true, (350841/1000000)⟩, ⟨245, true, (108419/250000)⟩, ⟨17, true, (71683/200000)⟩, ⟨57, true, (86457/250000)⟩, ⟨45, true, (425821/1000000)⟩, ⟨249, true, (198119/250000)⟩, ⟨679, true, (96313/500000)⟩, ⟨167, true, (32377/250000)⟩, ⟨127, true, (92641/200000)⟩, ⟨246, false, (118107/250000)⟩, ⟨569, true, (164841/1000000)⟩, ⟨689, false, (389983/1000000)⟩, ⟨579, true, (31301/200000)⟩, ⟨127, false, (570749/1000000)⟩, ⟨169, true, (101511/1000000)⟩, ⟨469, false, (204313/500000)⟩, ⟨349, false, (39328381183/50000000000)⟩, ⟨346, false, (294866962603/500000000000)⟩, ⟨345, false, (103151825647/200000000000)⟩, ⟨289, false, (436843/500000)⟩, ⟨128, false, (81055057417/100000000000)⟩, ⟨249, false, (436843/500000)⟩, ⟨124, false, (5340464831/6250000000)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (25442638767/40000000000)⟩, ⟨39, false, (8020598551/10000000000)⟩, ⟨35, false, (10700775729/12500000000)⟩, ⟨24, false, (11887943911/20000000000)⟩, ⟨678, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨468, true, (279/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨145, true, (2078427553/12500000000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (19125817229/40000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked68 : references state67 [0, 2, 3, 4, 5, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 27, 32, 34, 38, 39, 40, 41, 43, 44, 45, 46, 48, 51, 53, 54, 57, 60, 70, 71, 72, 73, 74, 76, 77, 78, 79, 80, 81, 82, 83, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 97, 98, 99, 101, 102, 103, 104] = some kept68 := by decide +kernel

def steps68 : List Step := [⟨.polynomial 102, [70, 30, 26, 63, 16, 38, 37], ⟨69, true, (3419/25000)⟩⟩, ⟨.polynomial 122, [23, 35, 24, 64, 26, 7, 40], ⟨235, true, (10601/31250)⟩⟩, ⟨.polynomial 38, [21, 20, 61], ⟨123, true, (472341/1000000)⟩⟩, ⟨.polynomial 69, [22, 66, 9], ⟨239, true, (513797/1000000)⟩⟩, ⟨.polynomial 39, [69, 6, 25], ⟨245, true, (440151/1000000)⟩⟩, ⟨.polynomial 116, [70, 37, 20], ⟨124, true, (93939/125000)⟩⟩, ⟨.polynomial 116, [52, 71, 21], ⟨127, false, (70771/125000)⟩⟩, ⟨.polynomial 40, [72, 21, 63], ⟨246, true, (191617/500000)⟩⟩]
def state68 : List Endpoint := [⟨246, true, (191617/500000)⟩, ⟨127, false, (70771/125000)⟩, ⟨124, true, (93939/125000)⟩, ⟨245, true, (440151/1000000)⟩, ⟨239, true, (513797/1000000)⟩, ⟨123, true, (472341/1000000)⟩, ⟨235, true, (10601/31250)⟩, ⟨69, true, (3419/25000)⟩] ++ kept68
theorem checked68 : replayWithCorners facts clauses kept68 steps68 = some state68 := by
  decide +kernel

def steps69 : List Step := [⟨.polynomial 70, [0, 53, 71], ⟨469, false, (99363/250000)⟩⟩, ⟨.polynomial 117, [74, 54, 22], ⟨279, false, (561787/1000000)⟩⟩, ⟨.polynomial 71, [74, 28, 27], ⟨125, true, (199651/500000)⟩⟩, ⟨.polynomial 123, [4, 25, 42], ⟨126, false, (119713/500000)⟩⟩, ⟨.polynomial 73, [75, 2, 42], ⟨267, false, (276161/1000000)⟩⟩, ⟨.polynomial 73, [27, 76, 43], ⟨279, true, (24143/50000)⟩⟩, ⟨.polynomial 42, [17, 74, 35], ⟨345, true, (333239/1000000)⟩⟩, ⟨.polynomial 124, [18, 22, 30], ⟨134, true, (51739/100000)⟩⟩]
def state69 : List Endpoint := [⟨134, true, (51739/100000)⟩, ⟨345, true, (333239/1000000)⟩, ⟨279, true, (24143/50000)⟩, ⟨267, false, (276161/1000000)⟩, ⟨126, false, (119713/500000)⟩, ⟨125, true, (199651/500000)⟩, ⟨279, false, (561787/1000000)⟩, ⟨469, false, (99363/250000)⟩] ++ state68
theorem checked69 : replayWithCorners facts clauses state68 steps69 = some state69 := by
  decide +kernel

def steps70 : List Step := [⟨.polynomial 103, [19, 16, 72], ⟨346, true, (84059/250000)⟩⟩, ⟨.polynomial 43, [20, 21, 30], ⟨349, true, (504469/1000000)⟩⟩, ⟨.polynomial 118, [73, 28, 53], ⟨489, true, (38737/200000)⟩⟩, ⟨.polynomial 45, [74, 52], ⟨248, true, (37539/250000)⟩⟩, ⟨.polynomial 92, [39, 7], ⟨237, true, (10769/62500)⟩⟩, ⟨.barycentric ⟨(0,2,4), 7, 4,5, false⟩, [72, 86, 90, 37, 49, 16], ⟨457, true, (13549/100000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [72, 30, 90, 31, 89, 42, 75], ⟨169, true, (25613/250000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 5,7, true⟩, [72, 29, 22, 32, 50, 83, 59], ⟨567, true, (81701/500000)⟩⟩]
def state70 : List Endpoint := [⟨567, true, (81701/500000)⟩, ⟨169, true, (25613/250000)⟩, ⟨457, true, (13549/100000)⟩, ⟨237, true, (10769/62500)⟩, ⟨248, true, (37539/250000)⟩, ⟨489, true, (38737/200000)⟩, ⟨349, true, (504469/1000000)⟩, ⟨346, true, (84059/250000)⟩] ++ state69
theorem checked70 : replayWithCorners facts clauses state69 steps70 = some state70 := by
  decide +kernel

def kept71 : List Endpoint := [⟨567, true, (81701/500000)⟩, ⟨169, true, (25613/250000)⟩, ⟨457, true, (13549/100000)⟩, ⟨237, true, (10769/62500)⟩, ⟨248, true, (37539/250000)⟩, ⟨489, true, (38737/200000)⟩, ⟨349, true, (504469/1000000)⟩, ⟨346, true, (84059/250000)⟩, ⟨134, true, (51739/100000)⟩, ⟨345, true, (333239/1000000)⟩, ⟨279, true, (24143/50000)⟩, ⟨126, false, (119713/500000)⟩, ⟨125, true, (199651/500000)⟩, ⟨279, false, (561787/1000000)⟩, ⟨469, false, (99363/250000)⟩, ⟨246, true, (191617/500000)⟩, ⟨124, true, (93939/125000)⟩, ⟨245, true, (440151/1000000)⟩, ⟨239, true, (513797/1000000)⟩, ⟨123, true, (472341/1000000)⟩, ⟨235, true, (10601/31250)⟩, ⟨367, true, (68737/500000)⟩, ⟨138, true, (280311/1000000)⟩, ⟨257, true, (106337/500000)⟩, ⟨347, true, (52881/500000)⟩, ⟨146, true, (57701/250000)⟩, ⟨369, true, (184779/1000000)⟩, ⟨149, true, (124481/1000000)⟩, ⟨359, true, (125059/500000)⟩, ⟨479, true, (218899/1000000)⟩, ⟨267, true, (98617/500000)⟩, ⟨147, true, (195307/1000000)⟩, ⟨126, true, (143323/1000000)⟩, ⟨236, true, (118009/500000)⟩, ⟨234, true, (10599/62500)⟩, ⟨259, true, (350841/1000000)⟩, ⟨249, true, (198119/250000)⟩, ⟨679, true, (96313/500000)⟩, ⟨167, true, (32377/250000)⟩, ⟨246, false, (118107/250000)⟩, ⟨349, false, (39328381183/50000000000)⟩, ⟨346, false, (294866962603/500000000000)⟩, ⟨345, false, (103151825647/200000000000)⟩, ⟨289, false, (436843/500000)⟩, ⟨128, false, (81055057417/100000000000)⟩, ⟨249, false, (436843/500000)⟩, ⟨124, false, (5340464831/6250000000)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (25442638767/40000000000)⟩, ⟨678, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨145, true, (2078427553/12500000000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (19125817229/40000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩]
theorem retainChecked71 : references state70 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 14, 15, 16, 18, 19, 20, 21, 22, 24, 25, 26, 27, 29, 30, 35, 36, 37, 38, 39, 42, 43, 46, 48, 53, 54, 55, 57, 64, 65, 66, 67, 68, 69, 70, 71, 72, 76, 77, 78, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90] = some kept71 := by decide +kernel

def steps71 : List Step := [⟨.barycentric ⟨(2,3,1), 6, 4,5, false⟩, [48, 55, 32, 33, 17, 9, 54], ⟨456, true, (243939/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,9, false⟩, [49, 56, 33, 34, 37, 7, 28], ⟨469, true, (307771/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 5,1, false⟩, [50, 57, 34, 35, 14, 59], ⟨156, true, (166121/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 5,9, false⟩, [51, 58, 35, 36, 38, 31, 53], ⟨569, true, (83051/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [50, 29, 36, 19, 66, 62, 26], ⟨368, true, (177009/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 4,1, true⟩, [51, 30, 37, 20, 51], ⟨146, false, (163959/500000)⟩⟩, ⟨.barycentric ⟨(2,4,6), 7, 2,5, false⟩, [45, 58, 36, 67, 53, 66], ⟨257, false, (400033/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,6), 7, 2,1, false⟩, [46, 59, 37, 68, 53, 18], ⟨127, false, (565191/1000000)⟩⟩]
def state71 : List Endpoint := [⟨127, false, (565191/1000000)⟩, ⟨257, false, (400033/1000000)⟩, ⟨146, false, (163959/500000)⟩, ⟨368, true, (177009/1000000)⟩, ⟨569, true, (83051/500000)⟩, ⟨156, true, (166121/1000000)⟩, ⟨469, true, (307771/1000000)⟩, ⟨456, true, (243939/1000000)⟩] ++ kept71
theorem checked71 : replayWithCorners facts clauses kept71 steps71 = some state71 := by
  decide +kernel

def steps72 : List Step := [⟨.barycentric ⟨(2,4,6), 7, 5,9, false⟩, [47, 60, 38, 69, 43, 61, 4], ⟨579, true, (158147/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,6), 7, 1,6, true⟩, [48, 61, 39, 70, 41, 3], ⟨167, false, (853/5000)⟩⟩, ⟨.barycentric ⟨(2,4,6), 7, 6,9, false⟩, [49, 62, 40, 71, 69, 24], ⟨679, false, (27833/125000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 2,3, false⟩, [56, 9, 70, 26, 45, 29], ⟨236, true, (243423/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 8,9, true⟩, [57, 10, 71, 27, 55, 17], ⟨689, false, (94209/250000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 2,4, true⟩, [58, 42, 23, 74, 58], ⟨247, false, (171927/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 4,9, true⟩, [59, 43, 24, 75, 59], ⟨479, false, (148913/500000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 5,9, false⟩, [7, 53, 45, 47, 50, 65, 6], ⟨569, true, (168601/1000000)⟩⟩]
def state72 : List Endpoint := [⟨569, true, (168601/1000000)⟩, ⟨479, false, (148913/500000)⟩, ⟨247, false, (171927/1000000)⟩, ⟨689, false, (94209/250000)⟩, ⟨236, true, (243423/1000000)⟩, ⟨679, false, (27833/125000)⟩, ⟨167, false, (853/5000)⟩, ⟨579, true, (158147/1000000)⟩] ++ state71
theorem checked72 : replayWithCorners facts clauses state71 steps72 = some state72 := by
  decide +kernel

def steps73 : List Step := [⟨.barycentric ⟨(2,7,9), 6, 2,4, true⟩, [29, 53, 75, 46, 2, 61], ⟨246, false, (91589/200000)⟩⟩, ⟨.barycentric ⟨(2,7,9), 6, 4,9, false⟩, [30, 54, 76, 47, 53, 46], ⟨469, true, (153981/500000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,1, true⟩, [60, 20, 74, 42, 37, 34, 30], ⟨127, true, (240999/500000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 1,6, false⟩, [61, 21, 75, 43, 74, 44, 16], ⟨167, true, (66421/500000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 6,9, true⟩, [62, 22, 76, 44, 46, 2, 4], ⟨679, true, (9899/50000)⟩⟩, ⟨.barycentric ⟨(3,4,6), 7, 5,1, false⟩, [62, 73, 42, 45, 78, 75, 18], ⟨157, true, (107681/500000)⟩⟩, ⟨.polynomial 48, [74, 1], ⟨249, true, (79783/100000)⟩⟩, ⟨.polynomial 52, [11, 55, 78], ⟨123, true, (239873/500000)⟩⟩]
def state73 : List Endpoint := [⟨123, true, (239873/500000)⟩, ⟨249, true, (79783/100000)⟩, ⟨157, true, (107681/500000)⟩, ⟨679, true, (9899/50000)⟩, ⟨167, true, (66421/500000)⟩, ⟨127, true, (240999/500000)⟩, ⟨469, true, (153981/500000)⟩, ⟨246, false, (91589/200000)⟩] ++ state72
theorem checked73 : replayWithCorners facts clauses state72 steps73 = some state73 := by
  decide +kernel

def kept74 : List Endpoint := [⟨123, true, (239873/500000)⟩, ⟨249, true, (79783/100000)⟩, ⟨157, true, (107681/500000)⟩, ⟨679, true, (9899/50000)⟩, ⟨167, true, (66421/500000)⟩, ⟨127, true, (240999/500000)⟩, ⟨246, false, (91589/200000)⟩, ⟨569, true, (168601/1000000)⟩, ⟨479, false, (148913/500000)⟩, ⟨689, false, (94209/250000)⟩, ⟨236, true, (243423/1000000)⟩, ⟨679, false, (27833/125000)⟩, ⟨167, false, (853/5000)⟩, ⟨579, true, (158147/1000000)⟩, ⟨257, false, (400033/1000000)⟩, ⟨146, false, (163959/500000)⟩, ⟨368, true, (177009/1000000)⟩, ⟨456, true, (243939/1000000)⟩, ⟨567, true, (81701/500000)⟩, ⟨169, true, (25613/250000)⟩, ⟨457, true, (13549/100000)⟩, ⟨237, true, (10769/62500)⟩, ⟨248, true, (37539/250000)⟩, ⟨346, true, (84059/250000)⟩, ⟨134, true, (51739/100000)⟩, ⟨279, false, (561787/1000000)⟩, ⟨469, false, (99363/250000)⟩, ⟨246, true, (191617/500000)⟩, ⟨235, true, (10601/31250)⟩, ⟨138, true, (280311/1000000)⟩, ⟨257, true, (106337/500000)⟩, ⟨369, true, (184779/1000000)⟩, ⟨149, true, (124481/1000000)⟩, ⟨267, true, (98617/500000)⟩, ⟨147, true, (195307/1000000)⟩, ⟨126, true, (143323/1000000)⟩, ⟨349, false, (39328381183/50000000000)⟩, ⟨345, false, (103151825647/200000000000)⟩, ⟨128, false, (81055057417/100000000000)⟩, ⟨249, false, (436843/500000)⟩, ⟨124, false, (5340464831/6250000000)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (25442638767/40000000000)⟩, ⟨678, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (19125817229/40000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩]
theorem retainChecked74 : references state73 [0, 1, 2, 3, 4, 5, 7, 8, 9, 11, 12, 13, 14, 15, 17, 18, 19, 23, 24, 25, 26, 27, 28, 31, 32, 37, 38, 39, 44, 46, 47, 50, 51, 54, 55, 56, 64, 66, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 79, 80, 81, 83, 84, 85, 86] = some kept74 := by decide +kernel

def steps74 : List Step := [⟨.polynomial 53, [10, 51, 31], ⟨239, true, (260601/500000)⟩⟩, ⟨.polynomial 54, [54, 31, 21], ⟨245, true, (110291/250000)⟩⟩, ⟨.polynomial 75, [55, 7, 36], ⟨124, true, (154061/200000)⟩⟩, ⟨.polynomial 55, [55, 54, 10], ⟨259, true, (354601/1000000)⟩⟩, ⟨.polynomial 109, [37, 55, 7], ⟨279, true, (244107/500000)⟩⟩, ⟨.polynomial 109, [30, 56, 8], ⟨267, false, (270807/1000000)⟩⟩, ⟨.polynomial 59, [6, 28, 60, 3, 44], ⟨234, true, (22157/125000)⟩⟩, ⟨.polynomial 125, [5, 53, 60, 24, 13], ⟨457, true, (139131/1000000)⟩⟩]
def state74 : List Endpoint := [⟨457, true, (139131/1000000)⟩, ⟨234, true, (22157/125000)⟩, ⟨267, false, (270807/1000000)⟩, ⟨279, true, (244107/500000)⟩, ⟨259, true, (354601/1000000)⟩, ⟨124, true, (154061/200000)⟩, ⟨245, true, (110291/250000)⟩, ⟨239, true, (260601/500000)⟩] ++ kept74
theorem checked74 : replayWithCorners facts clauses kept74 steps74 = some state74 := by
  decide +kernel

def steps75 : List Step := [⟨.polynomial 61, [32, 27, 56, 40, 23], ⟨139, true, (24619/125000)⟩⟩, ⟨.polynomial 126, [36, 13, 44, 55, 3], ⟨146, true, (237211/1000000)⟩⟩, ⟨.polynomial 96, [37, 29, 61, 0, 36], ⟨126, true, (38573/250000)⟩⟩, ⟨.polynomial 127, [38, 14, 62, 57, 5], ⟨469, true, (31211/100000)⟩⟩, ⟨.polynomial 128, [35, 31, 60, 0, 27], ⟨369, true, (193567/1000000)⟩⟩, ⟨.polynomial 129, [29, 16, 0, 56, 22], ⟨367, true, (70383/500000)⟩⟩, ⟨.polynomial 105, [32, 33, 21, 18, 25], ⟨156, true, (43943/250000)⟩⟩, ⟨.polynomial 130, [36, 61, 68, 1, 9], ⟨347, true, (107513/1000000)⟩⟩]
def state75 : List Endpoint := [⟨347, true, (107513/1000000)⟩, ⟨156, true, (43943/250000)⟩, ⟨367, true, (70383/500000)⟩, ⟨369, true, (193567/1000000)⟩, ⟨469, true, (31211/100000)⟩, ⟨126, true, (38573/250000)⟩, ⟨146, true, (237211/1000000)⟩, ⟨139, true, (24619/125000)⟩] ++ state74
theorem checked75 : replayWithCorners facts clauses state74 steps75 = some state75 := by
  decide +kernel

def steps76 : List Step := [⟨.polynomial 131, [37, 29, 11, 65, 30], ⟨379, true, (90809/500000)⟩⟩, ⟨.polynomial 111, [70, 21, 22, 63, 11], ⟨147, true, (211147/1000000)⟩⟩, ⟨.polynomial 82, [71, 21, 13, 64, 26], ⟨267, true, (3348/15625)⟩⟩, ⟨.polynomial 82, [72, 22, 14, 65, 13], ⟨479, true, (235651/1000000)⟩⟩, ⟨.polynomial 132, [7, 33, 3, 27, 31], ⟨359, true, (275001/1000000)⟩⟩, ⟨.polynomial 19, [71, 48, 6, 14, 69, 19, 61], ⟨356, true, (18683/62500)⟩⟩, ⟨.polynomial 20, [72, 75, 24, 15, 71, 19, 63], ⟨137, true, (111797/500000)⟩⟩, ⟨.polynomial 64, [71, 24, 42, 16, 14, 50, 63], ⟨369, true, (196421/1000000)⟩⟩]
def state76 : List Endpoint := [⟨369, true, (196421/1000000)⟩, ⟨137, true, (111797/500000)⟩, ⟨356, true, (18683/62500)⟩, ⟨359, true, (275001/1000000)⟩, ⟨479, true, (235651/1000000)⟩, ⟨267, true, (3348/15625)⟩, ⟨147, true, (211147/1000000)⟩, ⟨379, true, (90809/500000)⟩] ++ state75
theorem checked76 : replayWithCorners facts clauses state75 steps76 = some state76 := by
  decide +kernel

def kept77 : List Endpoint := [⟨369, true, (196421/1000000)⟩, ⟨137, true, (111797/500000)⟩, ⟨356, true, (18683/62500)⟩, ⟨359, true, (275001/1000000)⟩, ⟨479, true, (235651/1000000)⟩, ⟨267, true, (3348/15625)⟩, ⟨147, true, (211147/1000000)⟩, ⟨347, true, (107513/1000000)⟩, ⟨126, true, (38573/250000)⟩, ⟨139, true, (24619/125000)⟩, ⟨457, true, (139131/1000000)⟩, ⟨234, true, (22157/125000)⟩, ⟨267, false, (270807/1000000)⟩, ⟨279, true, (244107/500000)⟩, ⟨259, true, (354601/1000000)⟩, ⟨239, true, (260601/500000)⟩, ⟨249, true, (79783/100000)⟩, ⟨679, true, (9899/50000)⟩, ⟨167, true, (66421/500000)⟩, ⟨127, true, (240999/500000)⟩, ⟨479, false, (148913/500000)⟩, ⟨167, false, (853/5000)⟩, ⟨579, true, (158147/1000000)⟩, ⟨456, true, (243939/1000000)⟩, ⟨169, true, (25613/250000)⟩, ⟨237, true, (10769/62500)⟩, ⟨134, true, (51739/100000)⟩, ⟨469, false, (99363/250000)⟩, ⟨246, true, (191617/500000)⟩, ⟨235, true, (10601/31250)⟩, ⟨138, true, (280311/1000000)⟩, ⟨349, false, (39328381183/50000000000)⟩, ⟨345, false, (103151825647/200000000000)⟩, ⟨128, false, (81055057417/100000000000)⟩, ⟨249, false, (436843/500000)⟩, ⟨124, false, (5340464831/6250000000)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (25442638767/40000000000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩]
theorem retainChecked77 : references state76 [0, 1, 2, 3, 4, 5, 6, 8, 13, 15, 16, 17, 18, 19, 20, 23, 25, 27, 28, 29, 32, 36, 37, 41, 43, 45, 48, 50, 51, 52, 53, 60, 61, 62, 63, 64, 65, 66, 68, 69, 70, 71, 72, 73, 75, 77, 78] = some kept77 := by decide +kernel

def steps77 : List Step := [⟨.polynomial 23, [28, 43, 40, 29, 45, 2, 12], ⟨345, true, (70153/200000)⟩⟩, ⟨.polynomial 26, [29, 10, 45, 27, 17, 43, 28], ⟨123, true, (99531/200000)⟩⟩, ⟨.polynomial 29, [43, 27, 16, 9, 18, 45, 38], ⟨379, true, (186009/1000000)⟩⟩, ⟨.polynomial 121, [1, 42, 33, 48, 49, 9, 36], ⟨347, true, (113487/1000000)⟩⟩, ⟨.polynomial 133, [4, 49, 48, 0, 19, 44, 24], ⟨236, true, (64881/250000)⟩⟩, ⟨.polynomial 67, [16, 27, 21, 48, 20, 15, 36], ⟨257, true, (111081/500000)⟩⟩, ⟨.polynomial 39, [51, 0, 16], ⟨245, true, (454293/1000000)⟩⟩, ⟨.polynomial 134, [42, 35, 15], ⟨146, false, (316949/1000000)⟩⟩]
def state77 : List Endpoint := [⟨146, false, (316949/1000000)⟩, ⟨245, true, (454293/1000000)⟩, ⟨257, true, (111081/500000)⟩, ⟨236, true, (64881/250000)⟩, ⟨347, true, (113487/1000000)⟩, ⟨379, true, (186009/1000000)⟩, ⟨123, true, (99531/200000)⟩, ⟨345, true, (70153/200000)⟩] ++ kept77
theorem checked77 : replayWithCorners facts clauses kept77 steps77 = some state77 := by
  decide +kernel

def steps78 : List Step := [⟨.polynomial 116, [53, 27, 14], ⟨124, true, (157229/200000)⟩⟩, ⟨.polynomial 116, [44, 54, 15], ⟨127, false, (68791/125000)⟩⟩, ⟨.polynomial 40, [55, 15, 50], ⟨246, true, (25017/62500)⟩⟩, ⟨.polynomial 70, [0, 45, 55], ⟨469, false, (190207/500000)⟩⟩, ⟨.polynomial 117, [57, 46, 16], ⟨279, false, (109007/200000)⟩⟩, ⟨.polynomial 117, [58, 26, 17], ⟨249, true, (163373/200000)⟩⟩, ⟨.polynomial 123, [4, 19, 32], ⟨126, false, (101607/500000)⟩⟩, ⟨.polynomial 73, [20, 59, 32], ⟨279, true, (126313/250000)⟩⟩]
def state78 : List Endpoint := [⟨279, true, (126313/250000)⟩, ⟨126, false, (101607/500000)⟩, ⟨249, true, (163373/200000)⟩, ⟨279, false, (109007/200000)⟩, ⟨469, false, (190207/500000)⟩, ⟨246, true, (25017/62500)⟩, ⟨127, false, (68791/125000)⟩, ⟨124, true, (157229/200000)⟩] ++ state77
theorem checked78 : replayWithCorners facts clauses state77 steps78 = some state78 := by
  decide +kernel

def steps79 : List Step := [⟨.polynomial 73, [21, 3, 33], ⟨269, false, (132783/1000000)⟩⟩, ⟨.polynomial 124, [13, 18, 23], ⟨134, true, (137057/250000)⟩⟩, ⟨.polynomial 135, [39, 42, 35], ⟨179, true, (16229/125000)⟩⟩, ⟨.polynomial 136, [42, 11], ⟨145, true, (168361/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,5, false⟩, [57, 62, 28, 15, 13, 19, 0], ⟨456, true, (254413/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,1, false⟩, [58, 63, 29, 16, 12, 3], ⟨146, true, (30991/125000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 5,9, false⟩, [59, 64, 30, 17, 36, 25, 60], ⟨569, true, (175397/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,9, false⟩, [60, 65, 31, 18, 7, 20, 4], ⟨679, true, (198349/1000000)⟩⟩]
def state79 : List Endpoint := [⟨679, true, (198349/1000000)⟩, ⟨569, true, (175397/1000000)⟩, ⟨146, true, (30991/125000)⟩, ⟨456, true, (254413/1000000)⟩, ⟨145, true, (168361/1000000)⟩, ⟨179, true, (16229/125000)⟩, ⟨134, true, (137057/250000)⟩, ⟨269, false, (132783/1000000)⟩] ++ state78
theorem checked79 : replayWithCorners facts clauses state78 steps79 = some state79 := by
  decide +kernel

def kept80 : List Endpoint := [⟨679, true, (198349/1000000)⟩, ⟨569, true, (175397/1000000)⟩, ⟨146, true, (30991/125000)⟩, ⟨456, true, (254413/1000000)⟩, ⟨269, false, (132783/1000000)⟩, ⟨126, false, (101607/500000)⟩, ⟨249, true, (163373/200000)⟩, ⟨469, false, (190207/500000)⟩, ⟨246, true, (25017/62500)⟩, ⟨245, true, (454293/1000000)⟩, ⟨347, true, (113487/1000000)⟩, ⟨369, true, (196421/1000000)⟩, ⟨479, true, (235651/1000000)⟩, ⟨267, true, (3348/15625)⟩, ⟨126, true, (38573/250000)⟩, ⟨259, true, (354601/1000000)⟩, ⟨167, true, (66421/500000)⟩, ⟨345, false, (103151825647/200000000000)⟩, ⟨249, false, (436843/500000)⟩, ⟨124, false, (5340464831/6250000000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩]
theorem retainChecked80 : references state79 [0, 1, 2, 3, 7, 9, 10, 12, 13, 17, 20, 24, 28, 29, 32, 38, 42, 56, 58, 59, 62, 64, 65, 67, 68, 69] = some kept80 := by decide +kernel

def steps80 : List Step := [⟨.barycentric ⟨(2,4,1), 6, 2,4, true⟩, [19, 2, 14, 8, 19], ⟨246, false, (90451/200000)⟩⟩, ⟨.barycentric ⟨(2,4,6), 7, 2,1, false⟩, [0, 22, 14, 26, 20, 6], ⟨127, false, (544841/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,6), 7, 2,9, false⟩, [1, 23, 15, 27, 20, 6], ⟨279, false, (541669/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,6), 7, 4,5, false⟩, [2, 24, 16, 28, 12, 6], ⟨457, true, (29147/200000)⟩⟩, ⟨.barycentric ⟨(2,4,6), 7, 5,9, false⟩, [3, 25, 17, 29, 19, 26, 5], ⟨579, true, (81869/500000)⟩⟩, ⟨.barycentric ⟨(2,4,6), 7, 6,9, false⟩, [4, 26, 18, 30, 29, 12], ⟨679, false, (204837/1000000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 5,9, false⟩, [4, 22, 19, 20, 21, 26, 1], ⟨569, true, (35363/200000)⟩⟩, ⟨.barycentric ⟨(2,7,9), 6, 4,9, false⟩, [4, 7, 31, 20, 13, 19], ⟨469, true, (339579/1000000)⟩⟩]
def state80 : List Endpoint := [⟨469, true, (339579/1000000)⟩, ⟨569, true, (35363/200000)⟩, ⟨679, false, (204837/1000000)⟩, ⟨579, true, (81869/500000)⟩, ⟨457, true, (29147/200000)⟩, ⟨279, false, (541669/1000000)⟩, ⟨127, false, (544841/1000000)⟩, ⟨246, false, (90451/200000)⟩] ++ kept80
theorem checked80 : replayWithCorners facts clauses kept80 steps80 = some state80 := by
  decide +kernel

def steps81 : List Step := [⟨.barycentric ⟨(3,4,5), 7, 6,9, true⟩, [25, 4, 31, 18, 19, 0, 1], ⟨679, true, (26463/125000)⟩⟩]
def state81 : List Endpoint := [⟨679, true, (26463/125000)⟩] ++ state80
theorem checked81 : replayWithCorners facts clauses state80 steps81 = some state81 := by
  decide +kernel

theorem excluded (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 7 3)
    (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAEP : OrientHolds true (Bracket.eval W (0,4,6)))
    (hBEQ : OrientHolds true (Bracket.eval W (2,4,7)))
    (hBFP : OrientHolds true (Bracket.eval W (2,5,6)))
    (hBHP : OrientHolds false (Bracket.eval W (2,1,6)))
    (hBPS : OrientHolds true (Bracket.eval W (2,6,9)))
    (hCFQ : OrientHolds false (Bracket.eval W (3,5,7)))
    (hFQR : OrientHolds true (Bracket.eval W (5,7,8))) : False := by
  have hs := signs_hold p hc hbox hAFP hAEP hBEQ hBFP hBHP hBPS hCFQ hFQR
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
  have hkept14 := retain_endpoints hstate13 retainChecked14
  have hstate14 := replayWithCorners_sound hs hx hr hkept14 checked14
  have hstate15 := replayWithCorners_sound hs hx hr hstate14 checked15
  have hstate16 := replayWithCorners_sound hs hx hr hstate15 checked16
  have hstate17 := replayWithCorners_sound hs hx hr hstate16 checked17
  have hstate18 := replayWithCorners_sound hs hx hr hstate17 checked18
  have hkept19 := retain_endpoints hstate18 retainChecked19
  have hstate19 := replayWithCorners_sound hs hx hr hkept19 checked19
  have hstate20 := replayWithCorners_sound hs hx hr hstate19 checked20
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
  have hstate64 := replayWithCorners_sound hs hx hr hstate63 checked64
  have hkept65 := retain_endpoints hstate64 retainChecked65
  have hstate65 := replayWithCorners_sound hs hx hr hkept65 checked65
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
  have hstate76 := replayWithCorners_sound hs hx hr hstate75 checked76
  have hkept77 := retain_endpoints hstate76 retainChecked77
  have hstate77 := replayWithCorners_sound hs hx hr hkept77 checked77
  have hstate78 := replayWithCorners_sound hs hx hr hstate77 checked78
  have hstate79 := replayWithCorners_sound hs hx hr hstate78 checked79
  have hkept80 := retain_endpoints hstate79 retainChecked80
  have hstate80 := replayWithCorners_sound hs hx hr hkept80 checked80
  have hstate81 := replayWithCorners_sound hs hx hr hstate80 checked81
  exact false_of_endpoints (index := areaIndex (6,7,9))
    (l := 0) (u := 3) (low := (26463/125000)) (high := (204837/1000000))
    hstate81 (by decide +kernel) (by decide +kernel) (by norm_num)


end Stage1

theorem excluded (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 7 3)
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAEP : OrientHolds true (Bracket.eval W (0,4,6)))
    (hBEQ : OrientHolds true (Bracket.eval W (2,4,7)))
    (hBFP : OrientHolds true (Bracket.eval W (2,5,6)))
    (hBHP : OrientHolds false (Bracket.eval W (2,1,6)))
    (hBPS : OrientHolds true (Bracket.eval W (2,6,9)))
    (hCFQ : OrientHolds false (Bracket.eval W (3,5,7)))
    (hFQR : OrientHolds true (Bracket.eval W (5,7,8))) : False := by
  have hbox := BoundsRmpppm.bounds_hold p hc  hAFP hAEP hBEQ hBFP hBHP
  have hbox := Stage0.phaseOne_box p hc hbox hAFP hAEP hBEQ hBFP hBHP hBPS hCFQ hFQR
  exact Stage1.excluded p hc hbox hAFP hAEP hBEQ hBFP hBHP hBPS hCFQ hFQR

end Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.RE_HA.Rmpppmpmp
