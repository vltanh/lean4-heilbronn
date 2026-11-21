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

/-! The scalar contradiction of the HA/RE route Rmpppmmmm. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.RE_HA.Rmpppmmmm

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

def facts : List SFact := [Bracket.fact (0,4,7) false, Bracket.fact (7,9,4) false, Bracket.fact (7,9,8) true, Bracket.fact (7,9,3) true, Bracket.fact (7,9,2) true, Bracket.fact (7,9,0) true, Bracket.fact (6,9,0) true, Bracket.fact (1,7,8) false, Bracket.fact (6,8,1) true, Bracket.fact (6,8,9) true, Bracket.fact (7,2,5) false, Bracket.fact (3,6,9) false, Bracket.fact (0,7,5) true, Bracket.fact (7,0,3) true, Bracket.fact (2,7,8) false, Bracket.fact (2,6,4) false, Bracket.fact (5,6,8) true, Bracket.fact (4,6,9) false, Bracket.fact (3,5,6) true, Bracket.fact (2,6,8) false, Bracket.fact (2,1,7) false, Bracket.fact (0,5,6) false, Bracket.fact (0,4,6) true, Bracket.fact (2,4,7) true, Bracket.fact (2,5,6) true, Bracket.fact (2,1,6) false, Bracket.fact (2,6,9) false, Bracket.fact (3,5,7) false, Bracket.fact (5,7,8) false] ++ base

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
    (hFQR : OrientHolds false (Bracket.eval W (5,7,8))) : AllHold (SFact.Holds W) facts := by
  have hP := p.lower_in_radial_octagon
  have hQ := p.upper_in_radial_octagon
  let tb0 := Bracket.fact (0,5,6) false :: Bracket.fact (0,4,6) true :: Bracket.fact (2,4,7) true :: Bracket.fact (2,5,6) true :: Bracket.fact (2,1,6) false :: Bracket.fact (2,6,9) false :: Bracket.fact (3,5,7) false :: Bracket.fact (5,7,8) false :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) false hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,6) true hAEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,4,7) true hBEQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,5,6) true hBFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,1,6) false hBHP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,6,9) false hBPS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,5,7) false hCFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (5,7,8) false hFQR, base_holds p hc⟩⟩⟩⟩⟩⟩⟩⟩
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
  let tb13 := (Bracket.fact (6,8,1) true) :: (Bracket.fact (6,8,9) true) :: (Bracket.fact (7,2,5) false) :: (Bracket.fact (3,6,9) false) :: (Bracket.fact (0,7,5) true) :: (Bracket.fact (7,0,3) true) :: (Bracket.fact (2,7,8) false) :: (Bracket.fact (2,6,4) false) :: tb5
  have ht13 : AllHold (SFact.Holds W) tb13 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨4, .hull 5, .central false, .hull 4, false, false⟩, ⟨3, .hull 6, .central true, .hull 5, false, false⟩, ⟨2, .hull 6, .central true, .hull 5, false, true⟩, ⟨5, .central true, .hull 3, .hull 6, false, true⟩, ⟨6, .hull 4, .central false, .hull 3, false, false⟩, ⟨5, .central true, .hull 4, .hull 5, false, false⟩, ⟨6, .hull 5, .central false, .hull 3, false, true⟩, ⟨7, .hull 4, .central false, .hull 3, false, true⟩]) ht5 (by rfl)
  let tb20 := (Bracket.fact (7,9,4) false) :: (Bracket.fact (7,9,8) true) :: (Bracket.fact (7,9,3) true) :: (Bracket.fact (7,9,2) true) :: (Bracket.fact (7,9,0) true) :: (Bracket.fact (6,9,0) true) :: (Bracket.fact (1,7,8) false) :: tb13
  have ht20 : AllHold (SFact.Holds W) tb20 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨3, .hull 4, .central true, .hull 2, false, false⟩, ⟨0, .hull 6, .central false, .hull 5, false, true⟩, ⟨0, .hull 6, .central true, .hull 5, false, true⟩, ⟨1, .hull 5, .central true, .hull 4, false, true⟩, ⟨2, .hull 4, .central true, .hull 3, false, true⟩, ⟨3, .hull 3, .central true, .hull 2, false, true⟩, ⟨4, .central true, .hull 2, .hull 3, false, false⟩]) ht13 (by rfl)
  have hf20 : SFact.Holds W (Bracket.fact (0,4,7) false) := by
    have hp : InTriangle (W 6) (W 0) (W 4) (W 5) := ⟨Bracket.read_sound (b := (0,4,6)) (sg := true) ht20 (by decide), Bracket.read_sound (b := (4,5,6)) (sg := true) ht20 (by decide), Bracket.read_sound (b := (5,0,6)) (sg := true) ht20 (by decide)⟩
    have hout : ¬ InTriangle (W 7) (W 0) (W 4) (W 5) := by
      intro hq
      have hc := p.two_triangle_cost (i := 0) (j := 4) (k := 5) (by decide) (by decide) (by decide) hp hq
      have hcap := p.long_triangle_caps.1
      exact (hcap.trans (by norm_num : (69/100:ℝ) < 347/500)).not_ge hc
    have h := negative_of_triangle_outside hout
      (p.actual_noncollinear 0 4 7 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (4,5,7)) (sg := true) ht20 (by decide)) (Bracket.read_sound (b := (5,0,7)) (sg := true) ht20 (by decide))
    apply Bracket.fact_intro (0,4,7) false
    exact h
  let tb21 := (Bracket.fact (0,4,7) false) :: tb20
  have ht21 : AllHold (SFact.Holds W) tb21 :=
    List.forall_mem_cons.mpr ⟨hf20,ht20⟩
  exact ht21

def seeds : List Endpoint := [⟨148, false, (189/251)⟩, ⟨458, false, (1298235891/2761000000)⟩, ⟨145, false, (141208199/251000000)⟩, ⟨134, false, (220/251)⟩, ⟨345, false, (141208199/251000000)⟩, ⟨129, false, (142668919/251000000)⟩, ⟨128, false, (52743206361/63001000000)⟩, ⟨125, false, (52426270669/63001000000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (41580/63001)⟩, ⟨234, false, (41580/63001)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨13, false, (41580/63001)⟩, ⟨34, false, (26266112273/31500500000)⟩, ⟨29, false, (3015767497713/5500000000000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨468, true, (279/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨148, true, (279/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (279/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨389, true, (93/1000)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (109791801/251000000)⟩, ⟨349, true, (279/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨346, true, (279/1000)⟩, ⟨134, true, (109791801/251000000)⟩, ⟨345, true, (279/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (279/1000)⟩, ⟨128, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨125, true, (3905302593403/13805000000000)⟩, ⟨248, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨246, true, (279/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨48, true, (279/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨14, true, (279/1000)⟩, ⟨45, true, (279/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨35, true, (2605761437727/5500000000000)⟩, ⟨34, true, (3905302593403/13805000000000)⟩, ⟨28, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (279/1000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : MixedPlacement a h b c e f X) (hbox : BoundsRmpppm.Stage1.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (4,1,8) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpppm.Stage1.terminalBox 4 1 8 true
              [(-1,[11]), (-1,[5, 10]), (1,[5]), (1,[3, 10])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,5,8) true (1298235891/2761000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpppm.Stage1.terminalBox 4 5 8 true
              [(1,[4, 11]), (-1,[3, 4]), (-1,[11]), (-1,[10]), (1,[]), (1,[3, 10])] ((1298235891/2761000000))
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
    cap_seed hs (2,3,4) true (41580/63001) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpppm.Stage1.terminalBox 2 3 4 true
              [(1,[2, 3]), (-1,[1, 3])] ((41580/63001))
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
    cap_seed hs (0,3,1) true (41580/63001) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpppm.Stage1.terminalBox 0 3 1 true
              [(1,[2, 5]), (-1,[0, 2])] ((41580/63001))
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
    cost_seed p.domain hs (1,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (4,5,1) true (31/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpppm.Stage1.terminalBox 4 5 1 false
              [(-1,[4, 5]), (1,[3, 4]), (1,[5]), (-1,[])] ((-31/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,5,1) true (109791801/251000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpppm.Stage1.terminalBox 3 5 1 false
              [(-1,[4, 5]), (1,[2, 5]), (-1,[2])] ((-109791801/251000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,4,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    cost_seed p.domain hs (2,6,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,9) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,5,1) true (3905302593403/13805000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpppm.Stage1.terminalBox 2 5 1 false
              [(-1,[4, 5]), (1,[1, 5]), (-1,[1])] ((-3905302593403/13805000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,6) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,1) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,1) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,1) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    cost_seed p.domain hs (0,2,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,5) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def terms : SignedPoly := [((-10137/20000),[]), (1,[(2,4,1)]), (-1,[(4,6,7)]), (-1,[(1,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C0

namespace C1
def rel : Relation := Relation.plucker ⟨0,3,4,5,6⟩
def clause : Clause := [[(-1,[34, 56]), (-1,[35, 46]), (1,[36, 45])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.plucker ⟨2,3,4,1,8⟩
def clause : Clause := [[(1,[234, 128]), (-1,[123, 248]), (-1,[238, 124])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.plucker ⟨3,2,4,5,1⟩
def clause : Clause := [[(-1,[234, 135]), (1,[235, 134]), (-1,[123, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨3,2,4,1,8⟩
def clause : Clause := [[(1,[234, 138]), (-1,[123, 348]), (-1,[238, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨4,0,2,1,7⟩
def clause : Clause := [[(1,[24, 147]), (-1,[14, 247]), (-1,[47, 124])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨4,2,3,1,8⟩
def clause : Clause := [[(-1,[234, 148]), (-1,[124, 348]), (1,[248, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨5,3,4,1,8⟩
def clause : Clause := [[(1,[345, 158]), (-1,[135, 458]), (-1,[358, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨5,3,4,1,9⟩
def clause : Clause := [[(-1,[345, 159]), (-1,[135, 459]), (1,[359, 145])]]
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
def rel : Relation := Relation.six 0 3 4 5 7 8
def clause : Clause := [[(-1,[457, 38]), (-1,[578, 34]), (-1,[478, 35]), (1,[458, 37])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.six 0 4 2 3 1 6
def clause : Clause := [[(-1,[123, 46]), (-1,[136, 24]), (-1,[126, 34]), (1,[236, 14])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.six 0 4 2 1 6 8
def clause : Clause := [[(-1,[126, 48]), (-1,[168, 24]), (1,[268, 14]), (-1,[128, 46])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.six 2 4 5 1 7 8
def clause : Clause := [[(-1,[157, 248]), (1,[178, 245]), (-1,[578, 124]), (-1,[158, 247])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.six 3 5 0 2 4 7
def clause : Clause := [[(-1,[24, 357]), (-1,[247, 35]), (-1,[47, 235]), (1,[27, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.six 3 1 0 4 5 6
def clause : Clause := [[(-1,[45, 136]), (1,[456, 13]), (-1,[56, 134]), (-1,[46, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.six 3 1 4 5 6 8
def clause : Clause := [[(-1,[456, 138]), (1,[568, 134]), (-1,[468, 135]), (-1,[458, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.six 3 1 4 5 7 8
def clause : Clause := [[(-1,[457, 138]), (-1,[578, 134]), (-1,[478, 135]), (1,[458, 137])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.six 3 9 4 5 7 8
def clause : Clause := [[(-1,[457, 389]), (-1,[578, 349]), (-1,[478, 359]), (1,[458, 379])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.six 5 7 2 4 1 8
def clause : Clause := [[(-1,[124, 578]), (1,[148, 257]), (-1,[128, 457]), (-1,[248, 157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.six 5 8 2 3 4 1
def clause : Clause := [[(-1,[234, 158]), (1,[134, 258]), (-1,[124, 358]), (-1,[123, 458])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.six 5 8 2 4 6 7
def clause : Clause := [[(-1,[246, 578]), (-1,[467, 258]), (1,[267, 458]), (-1,[247, 568])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.six 5 8 3 4 6 7
def clause : Clause := [[(-1,[346, 578]), (-1,[467, 358]), (1,[367, 458]), (-1,[347, 568])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.six 7 8 0 3 4 5
def clause : Clause := [[(-1,[34, 578]), (1,[345, 78]), (-1,[45, 378]), (-1,[35, 478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.six 7 8 2 3 4 1
def clause : Clause := [[(-1,[234, 178]), (1,[134, 278]), (-1,[124, 378]), (-1,[123, 478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.six 7 8 3 4 5 1
def clause : Clause := [[(1,[345, 178]), (-1,[145, 378]), (-1,[135, 478]), (-1,[134, 578])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.affine (0,2,4,7)
def clause : Clause := [[(1,[24]), (-1,[47]), (-1,[27]), (-1,[247])]]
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
def rel : Relation := Relation.affine (0,5,6,8)
def clause : Clause := [[(-1,[56]), (-1,[68]), (1,[58]), (-1,[568])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.affine (2,3,1,6)
def clause : Clause := [[(1,[123]), (-1,[126]), (-1,[236]), (-1,[136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.affine (2,4,5,7)
def clause : Clause := [[(1,[245]), (-1,[257]), (-1,[247]), (-1,[457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.affine (2,4,1,7)
def clause : Clause := [[(1,[124]), (-1,[127]), (-1,[247]), (-1,[147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.affine (2,4,6,7)
def clause : Clause := [[(1,[246]), (-1,[267]), (-1,[247]), (-1,[467])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.affine (2,5,1,6)
def clause : Clause := [[(1,[125]), (-1,[126]), (-1,[256]), (-1,[156])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C37

namespace C38
def rel : Relation := Relation.affine (2,1,6,7)
def clause : Clause := [[(-1,[126]), (-1,[267]), (1,[127]), (-1,[167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C38

namespace C39
def rel : Relation := Relation.affine (2,1,6,8)
def clause : Clause := [[(-1,[126]), (-1,[268]), (1,[128]), (-1,[168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C39

namespace C40
def rel : Relation := Relation.affine (3,4,6,7)
def clause : Clause := [[(1,[346]), (-1,[367]), (-1,[347]), (-1,[467])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C40

namespace C41
def rel : Relation := Relation.affine (4,1,7,8)
def clause : Clause := [[(-1,[147]), (-1,[478]), (1,[148]), (-1,[178])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C41

namespace C42
def rel : Relation := Relation.supportPent (2,3,8,7,1) true
def clause : Clause := [(rel.index facts true).getD []]
end C42

namespace C43
def rel : Relation := Relation.supportPent (2,6,9,5,4) false
def clause : Clause := [(rel.index facts true).getD []]
end C43

namespace C44
def rel : Relation := Relation.supportPent (7,8,3,6,1) false
def clause : Clause := [(rel.index facts true).getD []]
end C44

namespace C45
def terms : SignedPoly := [((249/1000),[]), (-1,[(0,2,3)])]
def clause : Clause := [(terms.index facts).getD []]
end C45

namespace C46
def terms : SignedPoly := [((249/1000),[]), (-1,[(4,5,9)])]
def clause : Clause := [(terms.index facts).getD []]
end C46

namespace C47
def terms : SignedPoly := [((249/1000),[]), (-1,[(1,0,2)])]
def clause : Clause := [(terms.index facts).getD []]
end C47

namespace C48
def terms : SignedPoly := earSupportTerms (4,8,3,2,1) false (20164/15625)
def clause : Clause := [(terms.index facts).getD []]
end C48

namespace C49
def terms : SignedPoly := earSupportTerms (2,1,9,5,4) false (20164/15625)
def clause : Clause := [(terms.index facts).getD []]
end C49

namespace C50
def rel : Relation := Relation.fan (0,2,4) 7
def clause : Clause := [[(1,[24]), (-1,[27]), (-1,[247]), (-1,[47])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C50

namespace C51
def rel : Relation := Relation.fan (0,2,5) 6
def clause : Clause := [[(1,[25]), (-1,[26]), (-1,[256]), (-1,[56])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C51

namespace C52
def rel : Relation := Relation.fan (0,3,4) 7
def clause : Clause := [[(1,[34]), (-1,[37]), (-1,[347]), (-1,[47])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C52

namespace C53
def rel : Relation := Relation.fan (0,4,5) 6
def clause : Clause := [[(1,[45]), (-1,[46]), (-1,[456]), (-1,[56])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C53

namespace C54
def rel : Relation := Relation.fan (0,5,8) 6
def clause : Clause := [[(1,[58]), (-1,[56]), (-1,[568]), (-1,[68])]]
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
def rel : Relation := Relation.fan (2,4,6) 7
def clause : Clause := [[(1,[246]), (-1,[247]), (-1,[467]), (-1,[267])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C57

namespace C58
def rel : Relation := Relation.fan (2,1,8) 6
def clause : Clause := [[(1,[128]), (-1,[126]), (-1,[168]), (-1,[268])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C58

namespace C59
def rel : Relation := Relation.fan (2,1,9) 6
def clause : Clause := [[(1,[129]), (-1,[126]), (-1,[169]), (-1,[269])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C59

namespace C60
def rel : Relation := Relation.fan (3,4,1) 7
def clause : Clause := [[(1,[134]), (-1,[347]), (-1,[147]), (-1,[137])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C60

namespace C61
def rel : Relation := Relation.fan (3,4,6) 7
def clause : Clause := [[(1,[346]), (-1,[347]), (-1,[467]), (-1,[367])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C61

namespace C62
def rel : Relation := Relation.fan (4,1,8) 7
def clause : Clause := [[(1,[148]), (-1,[147]), (-1,[178]), (-1,[478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C62

namespace C63
def rel : Relation := Relation.fan (4,6,8) 7
def clause : Clause := [[(1,[468]), (-1,[467]), (-1,[678]), (-1,[478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C63

namespace C64
def rel : Relation := Relation.plucker ⟨2,4,1,6,8⟩
def clause : Clause := [[(1,[124, 268]), (-1,[246, 128]), (-1,[248, 126])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C64

namespace C65
def rel : Relation := Relation.plucker ⟨3,5,1,7,8⟩
def clause : Clause := [[(-1,[135, 378]), (-1,[357, 138]), (1,[358, 137])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C65

namespace C66
def rel : Relation := Relation.plucker ⟨1,2,4,5,9⟩
def clause : Clause := [[(-1,[124, 159]), (1,[125, 149]), (-1,[129, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C66

namespace C67
def rel : Relation := Relation.plucker ⟨6,0,2,4,5⟩
def clause : Clause := [[(1,[26, 456]), (-1,[46, 256]), (-1,[56, 246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C67

namespace C68
def rel : Relation := Relation.plucker ⟨6,2,3,4,1⟩
def clause : Clause := [[(1,[236, 146]), (-1,[246, 136]), (-1,[126, 346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C68

namespace C69
def rel : Relation := Relation.six 0 4 3 5 7 8
def clause : Clause := [[(1,[357, 48]), (-1,[578, 34]), (-1,[378, 45]), (-1,[358, 47])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C69

namespace C70
def rel : Relation := Relation.six 2 4 3 5 1 6
def clause : Clause := [[(-1,[135, 246]), (-1,[156, 234]), (-1,[136, 245]), (1,[356, 124])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C70

namespace C71
def rel : Relation := Relation.six 2 1 0 4 6 8
def clause : Clause := [[(-1,[46, 128]), (-1,[468, 12]), (1,[68, 124]), (-1,[48, 126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C71

namespace C72
def rel : Relation := Relation.six 3 1 2 4 5 8
def clause : Clause := [[(-1,[245, 138]), (-1,[458, 123]), (1,[258, 134]), (-1,[248, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C72

namespace C73
def rel : Relation := Relation.six 5 8 0 2 4 7
def clause : Clause := [[(-1,[24, 578]), (-1,[247, 58]), (-1,[47, 258]), (1,[27, 458])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C73

namespace C74
def rel : Relation := Relation.affine (2,4,1,6)
def clause : Clause := [[(1,[124]), (-1,[126]), (-1,[246]), (-1,[146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C74

namespace C75
def rel : Relation := Relation.affine (3,4,1,7)
def clause : Clause := [[(1,[134]), (-1,[137]), (-1,[347]), (-1,[147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C75

namespace C76
def rel : Relation := Relation.supportPent (0,2,3,8,4) true
def clause : Clause := [(rel.index facts true).getD []]
end C76

namespace C77
def rel : Relation := Relation.supportPent (0,1,9,5,7) false
def clause : Clause := [(rel.index facts true).getD []]
end C77

namespace C78
def rel : Relation := Relation.fan (0,4,1) 6
def clause : Clause := [[(1,[14]), (-1,[46]), (-1,[146]), (-1,[16])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C78

namespace C79
def rel : Relation := Relation.fan (2,4,5) 7
def clause : Clause := [[(1,[245]), (-1,[247]), (-1,[457]), (-1,[257])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C79

namespace C80
def rel : Relation := Relation.fan (4,5,8) 7
def clause : Clause := [[(1,[458]), (-1,[457]), (-1,[578]), (-1,[478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C80

namespace C81
def rel : Relation := Relation.plucker ⟨4,0,2,5,7⟩
def clause : Clause := [[(1,[24, 457]), (-1,[45, 247]), (-1,[47, 245])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C81

namespace C82
def rel : Relation := Relation.plucker ⟨4,2,5,1,9⟩
def clause : Clause := [[(-1,[245, 149]), (-1,[124, 459]), (1,[249, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C82

namespace C83
def rel : Relation := Relation.six 7 8 3 4 5 6
def clause : Clause := [[(1,[345, 678]), (-1,[456, 378]), (-1,[356, 478]), (-1,[346, 578])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C83

namespace C84
def rel : Relation := Relation.affine (4,6,7,8)
def clause : Clause := [[(-1,[467]), (-1,[478]), (1,[468]), (-1,[678])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C84

namespace C85
def terms : SignedPoly := [(1,[]),(-1,[(1,3,4)]),(-1,[(1,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C85

namespace C86
def rel : Relation := Relation.six 1 7 2 3 4 8
def clause : Clause := [[(-1,[234, 178]), (-1,[348, 127]), (1,[248, 137]), (-1,[238, 147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C86

namespace C87
def rel : Relation := Relation.plucker ⟨0,2,4,5,6⟩
def clause : Clause := [[(-1,[24, 56]), (-1,[25, 46]), (1,[26, 45])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C87

namespace C88
def rel : Relation := Relation.affine (0,2,5,6)
def clause : Clause := [[(1,[25]), (-1,[56]), (-1,[26]), (-1,[256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C88

namespace C89
def rel : Relation := Relation.affine (0,3,1,6)
def clause : Clause := [[(1,[13]), (-1,[16]), (-1,[36]), (-1,[136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C89

namespace C90
def rel : Relation := Relation.affine (0,2,6,9)
def clause : Clause := [[(-1,[26]), (-1,[69]), (1,[29]), (-1,[269])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C90

namespace C91
def rel : Relation := Relation.affine (3,4,5,7)
def clause : Clause := [[(1,[345]), (-1,[357]), (-1,[347]), (-1,[457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C91

namespace C92
def rel : Relation := Relation.affine (4,5,7,8)
def clause : Clause := [[(-1,[457]), (-1,[478]), (1,[458]), (-1,[578])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C92

namespace C93
def terms : SignedPoly := [(1,[]),(-1,[(1,3,5)]),(-1,[(3,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C93

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause, C63.clause, C64.clause, C65.clause, C66.clause, C67.clause, C68.clause, C69.clause, C70.clause, C71.clause, C72.clause, C73.clause, C74.clause, C75.clause, C76.clause, C77.clause, C78.clause, C79.clause, C80.clause, C81.clause, C82.clause, C83.clause, C84.clause, C85.clause, C86.clause, C87.clause, C88.clause, C89.clause, C90.clause, C91.clause, C92.clause, C93.clause]
theorem clauses_hold (p : MixedPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨signed_clause hs C0.terms (by
      have hS := p.triangle_spread (i := 1) (j := 4) (k := 7) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 2) (b := 4) (c := 1) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 2) (b := 4) (c := 1) (x := 7) hs (by decide +kernel)) (Or.inr ⟨Bracket.read_sound (b := (6,7,2)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,4)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,1)) (sg := true) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 4)|+|sarea (W 6) (W 7) (W 1)| ≤ sarea (W 2) (W 4) (W 1) at hS
      have hb : 0 < sarea (W 6) (W 7) (W 4) := Bracket.read_sound (b := (6,7,4)) (sg := true) hs (by decide +kernel)
      have hc : 0 < sarea (W 6) (W 7) (W 1) := Bracket.read_sound (b := (6,7,1)) (sg := true) hs (by decide +kernel)
      rw [abs_of_pos hb,abs_of_pos hc] at hS
      norm_num [C0.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 4) (W 6) (W 7),sarea_cycle (W 1) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel true (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel false (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel true (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel true (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel true (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel false (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel true (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel true (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel false (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel false (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel false (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel false (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel false (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel true (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel true (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel false (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel true (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel true (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel true (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel true (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel true (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel false (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel false (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel true (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel true (by decide) (by decide +kernel)),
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
    (by rw [← C39.index_eq]; exact equation_clause hs C39.rel true (by decide) (by decide +kernel)),
    (by rw [← C40.index_eq]; exact equation_clause hs C40.rel true (by decide) (by decide +kernel)),
    (by rw [← C41.index_eq]; exact equation_clause hs C41.rel false (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (2,3,8,7,1) true (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (2,6,9,5,4) false (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (7,8,3,6,1) false (by decide +kernel) (by decide +kernel),
    signed_clause hs C45.terms (by
      have hO := p.occupied_ear 3 1 (by decide) (triangleTests_sound (a := 8) (b := 4) (c := 5) (x := 7) hs (by decide +kernel))
      have hcap := p.other_ear_area_lt (p.interior 2).2.1 (p.interior 3).2.2.2 (i := 3) (j := 0) (by decide) hO
      change sarea (W 0) (W 2) (W 3) < 249/1000 at hcap
      norm_num [C45.terms,SignedPoly.evaluate,Bracket.eval]
      linarith only [hcap]) (by decide +kernel),
    signed_clause hs C46.terms (by
      have hO := p.occupied_ear 3 1 (by decide) (triangleTests_sound (a := 8) (b := 4) (c := 5) (x := 7) hs (by decide +kernel))
      have hcap := p.other_ear_area_lt (p.interior 2).2.1 (p.interior 3).2.2.2 (i := 3) (j := 4) (by decide) hO
      change sarea (W 4) (W 5) (W 9) < 249/1000 at hcap
      norm_num [C46.terms,SignedPoly.evaluate,Bracket.eval]
      linarith only [hcap]) (by decide +kernel),
    signed_clause hs C47.terms (by
      have hO := p.occupied_ear 3 1 (by decide) (triangleTests_sound (a := 8) (b := 4) (c := 5) (x := 7) hs (by decide +kernel))
      have hcap := p.other_ear_area_lt (p.interior 2).2.1 (p.interior 3).2.2.2 (i := 3) (j := 7) (by decide) hO
      change sarea (W 1) (W 0) (W 2) < 249/1000 at hcap
      norm_num [C47.terms,SignedPoly.evaluate,Bracket.eval]
      linarith only [hcap]) (by decide +kernel),
    ear_support_clause hs 4 8 3 2 1 false (38/125) (38/125) (66/125) (20164/15625) (by decide +kernel) (by norm_num)
      (square_floor hs (4,8,3) false (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (4,8,3) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (8,3,2) false (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (8,3,2) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (3,2,1) false (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (3,2,1) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]))) (by decide +kernel),
    ear_support_clause hs 2 1 9 5 4 false (66/125) (38/125) (38/125) (20164/15625) (by decide +kernel) (by norm_num)
      (square_floor hs (2,1,9) false (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (2,1,9) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (1,9,5) false (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (1,9,5) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (9,5,4) false (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (9,5,4) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]))) (by decide +kernel),
    (by rw [← C50.index_eq]; exact equation_clause hs C50.rel true (by decide) (by decide +kernel)),
    (by rw [← C51.index_eq]; exact equation_clause hs C51.rel true (by decide) (by decide +kernel)),
    (by rw [← C52.index_eq]; exact equation_clause hs C52.rel true (by decide) (by decide +kernel)),
    (by rw [← C53.index_eq]; exact equation_clause hs C53.rel true (by decide) (by decide +kernel)),
    (by rw [← C54.index_eq]; exact equation_clause hs C54.rel false (by decide) (by decide +kernel)),
    (by rw [← C55.index_eq]; exact equation_clause hs C55.rel false (by decide) (by decide +kernel)),
    (by rw [← C56.index_eq]; exact equation_clause hs C56.rel true (by decide) (by decide +kernel)),
    (by rw [← C57.index_eq]; exact equation_clause hs C57.rel true (by decide) (by decide +kernel)),
    (by rw [← C58.index_eq]; exact equation_clause hs C58.rel false (by decide) (by decide +kernel)),
    (by rw [← C59.index_eq]; exact equation_clause hs C59.rel false (by decide) (by decide +kernel)),
    (by rw [← C60.index_eq]; exact equation_clause hs C60.rel true (by decide) (by decide +kernel)),
    (by rw [← C61.index_eq]; exact equation_clause hs C61.rel true (by decide) (by decide +kernel)),
    (by rw [← C62.index_eq]; exact equation_clause hs C62.rel true (by decide) (by decide +kernel)),
    (by rw [← C63.index_eq]; exact equation_clause hs C63.rel true (by decide) (by decide +kernel)),
    (by rw [← C64.index_eq]; exact equation_clause hs C64.rel false (by decide) (by decide +kernel)),
    (by rw [← C65.index_eq]; exact equation_clause hs C65.rel true (by decide) (by decide +kernel)),
    (by rw [← C66.index_eq]; exact equation_clause hs C66.rel false (by decide) (by decide +kernel)),
    (by rw [← C67.index_eq]; exact equation_clause hs C67.rel true (by decide) (by decide +kernel)),
    (by rw [← C68.index_eq]; exact equation_clause hs C68.rel true (by decide) (by decide +kernel)),
    (by rw [← C69.index_eq]; exact equation_clause hs C69.rel true (by decide) (by decide +kernel)),
    (by rw [← C70.index_eq]; exact equation_clause hs C70.rel false (by decide) (by decide +kernel)),
    (by rw [← C71.index_eq]; exact equation_clause hs C71.rel true (by decide) (by decide +kernel)),
    (by rw [← C72.index_eq]; exact equation_clause hs C72.rel true (by decide) (by decide +kernel)),
    (by rw [← C73.index_eq]; exact equation_clause hs C73.rel false (by decide) (by decide +kernel)),
    (by rw [← C74.index_eq]; exact equation_clause hs C74.rel true (by decide) (by decide +kernel)),
    (by rw [← C75.index_eq]; exact equation_clause hs C75.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (0,2,3,8,4) true (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (0,1,9,5,7) false (by decide +kernel) (by decide +kernel),
    (by rw [← C78.index_eq]; exact equation_clause hs C78.rel true (by decide) (by decide +kernel)),
    (by rw [← C79.index_eq]; exact equation_clause hs C79.rel true (by decide) (by decide +kernel)),
    (by rw [← C80.index_eq]; exact equation_clause hs C80.rel true (by decide) (by decide +kernel)),
    (by rw [← C81.index_eq]; exact equation_clause hs C81.rel true (by decide) (by decide +kernel)),
    (by rw [← C82.index_eq]; exact equation_clause hs C82.rel false (by decide) (by decide +kernel)),
    (by rw [← C83.index_eq]; exact equation_clause hs C83.rel false (by decide) (by decide +kernel)),
    (by rw [← C84.index_eq]; exact equation_clause hs C84.rel false (by decide) (by decide +kernel)),
    signed_clause hs C85.terms (by
      have h := p.upper_area.1
      norm_num [C85.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    (by rw [← C86.index_eq]; exact equation_clause hs C86.rel true (by decide) (by decide +kernel)),
    (by rw [← C87.index_eq]; exact equation_clause hs C87.rel true (by decide) (by decide +kernel)),
    (by rw [← C88.index_eq]; exact equation_clause hs C88.rel true (by decide) (by decide +kernel)),
    (by rw [← C89.index_eq]; exact equation_clause hs C89.rel true (by decide) (by decide +kernel)),
    (by rw [← C90.index_eq]; exact equation_clause hs C90.rel false (by decide) (by decide +kernel)),
    (by rw [← C91.index_eq]; exact equation_clause hs C91.rel true (by decide) (by decide +kernel)),
    (by rw [← C92.index_eq]; exact equation_clause hs C92.rel false (by decide) (by decide +kernel)),
    signed_clause hs C93.terms (by
      have h := p.upper_area.2
      norm_num [C93.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [9, 28], ⟨167, false, (55329/200000)⟩⟩, ⟨.polynomial 1, [72, 64, 71, 67, 16], ⟨36, true, (20397/200000)⟩⟩, ⟨.polynomial 2, [59, 54, 58, 57, 8], ⟨234, true, (108087/1000000)⟩⟩, ⟨.polynomial 3, [0, 42, 60, 48, 6], ⟨235, true, (571/4000)⟩⟩, ⟨.polynomial 4, [61, 45, 60, 48, 16], ⟨138, true, (100951/1000000)⟩⟩, ⟨.polynomial 5, [72, 58, 70, 60, 25], ⟨147, true, (131143/1000000)⟩⟩, ⟨.polynomial 6, [3, 35, 61, 47, 9], ⟨248, true, (54021/500000)⟩⟩, ⟨.polynomial 7, [46, 38, 44, 40, 11], ⟨158, true, (237343/1000000)⟩⟩]
def state0 : List Endpoint := [⟨158, true, (237343/1000000)⟩, ⟨248, true, (54021/500000)⟩, ⟨147, true, (131143/1000000)⟩, ⟨138, true, (100951/1000000)⟩, ⟨235, true, (571/4000)⟩, ⟨234, true, (108087/1000000)⟩, ⟨36, true, (20397/200000)⟩, ⟨167, false, (55329/200000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [53, 32, 47, 38, 10], ⟨359, true, (11843/100000)⟩⟩, ⟨.polynomial 9, [64, 45, 58, 53, 20], ⟨146, true, (159429/1000000)⟩⟩, ⟨.polynomial 10, [61, 46, 59, 49, 21], ⟨156, true, (101499/1000000)⟩⟩, ⟨.polynomial 11, [43, 80, 34, 82, 37, 81, 12], ⟨37, true, (168051/1000000)⟩⟩, ⟨.polynomial 12, [69, 78, 48, 88, 61, 83, 26], ⟨236, true, (6491/62500)⟩⟩, ⟨.polynomial 13, [62, 77, 34, 89, 61, 79, 27], ⟨268, true, (6461/62500)⟩⟩, ⟨.polynomial 14, [39, 7, 37, 69, 6, 67, 24], ⟨178, true, (140091/1000000)⟩⟩, ⟨.polynomial 15, [91, 53, 68, 85, 80, 11, 19], ⟨27, true, (74019/500000)⟩⟩]
def state1 : List Endpoint := [⟨27, true, (74019/500000)⟩, ⟨178, true, (140091/1000000)⟩, ⟨268, true, (6461/62500)⟩, ⟨236, true, (6491/62500)⟩, ⟨37, true, (168051/1000000)⟩, ⟨156, true, (101499/1000000)⟩, ⟨146, true, (159429/1000000)⟩, ⟨359, true, (11843/100000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 16, [84, 52, 79, 60, 82, 55, 32], ⟨456, true, (40647/250000)⟩⟩, ⟨.polynomial 17, [0, 12, 44, 56, 48, 53, 20], ⟨568, true, (37513/200000)⟩⟩, ⟨.polynomial 18, [50, 13, 41, 62, 44, 57, 19], ⟨137, true, (48249/250000)⟩⟩, ⟨.polynomial 19, [51, 53, 42, 59, 45, 10, 20], ⟨379, true, (97/1000)⟩⟩, ⟨.polynomial 20, [75, 43, 68, 52, 13, 45, 20], ⟨257, true, (133517/1000000)⟩⟩, ⟨.polynomial 21, [18, 13, 76, 58, 78, 52, 24], ⟨258, true, (95857/500000)⟩⟩, ⟨.polynomial 22, [76, 45, 50, 0, 75, 4, 23], ⟨267, true, (65099/500000)⟩⟩, ⟨.polynomial 23, [66, 46, 51, 60, 65, 5, 24], ⟨367, true, (55337/500000)⟩⟩]
def state2 : List Endpoint := [⟨367, true, (55337/500000)⟩, ⟨267, true, (65099/500000)⟩, ⟨258, true, (95857/500000)⟩, ⟨257, true, (133517/1000000)⟩, ⟨379, true, (97/1000)⟩, ⟨137, true, (48249/250000)⟩, ⟨568, true, (37513/200000)⟩, ⟨456, true, (40647/250000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 24, [95, 47, 92, 59, 94, 50, 28], ⟨78, true, (42801/250000)⟩⟩, ⟨.polynomial 25, [22, 10, 80, 60, 82, 51, 28], ⟨278, true, (24103/200000)⟩⟩, ⟨.polynomial 26, [59, 61, 65, 52, 70, 49, 30], ⟨178, true, (82517/500000)⟩⟩, ⟨.polynomial 27, [11, 92, 80], ⟨24, true, (167019/500000)⟩⟩, ⟨.polynomial 28, [16, 93, 70], ⟨34, true, (354051/1000000)⟩⟩, ⟨.polynomial 29, [95, 92, 12], ⟨45, true, (87147/250000)⟩⟩, ⟨.polynomial 30, [96, 92, 20], ⟨14, true, (345429/1000000)⟩⟩, ⟨.polynomial 31, [96, 6, 57], ⟨48, true, (89301/250000)⟩⟩]
def state3 : List Endpoint := [⟨48, true, (89301/250000)⟩, ⟨14, true, (345429/1000000)⟩, ⟨45, true, (87147/250000)⟩, ⟨34, true, (354051/1000000)⟩, ⟨24, true, (167019/500000)⟩, ⟨178, true, (82517/500000)⟩, ⟨278, true, (24103/200000)⟩, ⟨78, true, (42801/250000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.polynomial 32, [95, 91, 14], ⟨58, true, (74713/200000)⟩⟩, ⟨.polynomial 33, [20, 82, 69], ⟨123, true, (4529/15625)⟩⟩, ⟨.polynomial 34, [87, 13, 66], ⟨245, true, (319517/1000000)⟩⟩, ⟨.polynomial 35, [44, 88, 29], ⟨127, false, (10193/15625)⟩⟩, ⟨.polynomial 36, [89, 13, 64], ⟨246, true, (158099/500000)⟩⟩, ⟨.polynomial 37, [87, 86, 26], ⟨125, true, (287499/1000000)⟩⟩, ⟨.polynomial 38, [87, 15, 60], ⟨127, true, (158099/500000)⟩⟩, ⟨.polynomial 39, [88, 25, 60], ⟨128, true, (9043/31250)⟩⟩]
def state4 : List Endpoint := [⟨128, true, (9043/31250)⟩, ⟨127, true, (158099/500000)⟩, ⟨125, true, (287499/1000000)⟩, ⟨246, true, (158099/500000)⟩, ⟨127, false, (10193/15625)⟩, ⟨245, true, (319517/1000000)⟩, ⟨123, true, (4529/15625)⟩, ⟨58, true, (74713/200000)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def kept5 : List Endpoint := [⟨128, true, (9043/31250)⟩, ⟨127, true, (158099/500000)⟩, ⟨125, true, (287499/1000000)⟩, ⟨246, true, (158099/500000)⟩, ⟨127, false, (10193/15625)⟩, ⟨245, true, (319517/1000000)⟩, ⟨123, true, (4529/15625)⟩, ⟨58, true, (74713/200000)⟩, ⟨48, true, (89301/250000)⟩, ⟨14, true, (345429/1000000)⟩, ⟨45, true, (87147/250000)⟩, ⟨34, true, (354051/1000000)⟩, ⟨24, true, (167019/500000)⟩, ⟨178, true, (82517/500000)⟩, ⟨278, true, (24103/200000)⟩, ⟨367, true, (55337/500000)⟩, ⟨267, true, (65099/500000)⟩, ⟨379, true, (97/1000)⟩, ⟨137, true, (48249/250000)⟩, ⟨568, true, (37513/200000)⟩, ⟨27, true, (74019/500000)⟩, ⟨146, true, (159429/1000000)⟩, ⟨359, true, (11843/100000)⟩, ⟨147, true, (131143/1000000)⟩, ⟨138, true, (100951/1000000)⟩, ⟨235, true, (571/4000)⟩, ⟨36, true, (20397/200000)⟩, ⟨167, false, (55329/200000)⟩, ⟨148, false, (189/251)⟩, ⟨458, false, (1298235891/2761000000)⟩, ⟨134, false, (220/251)⟩, ⟨345, false, (141208199/251000000)⟩, ⟨129, false, (142668919/251000000)⟩, ⟨128, false, (52743206361/63001000000)⟩, ⟨125, false, (52426270669/63001000000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (41580/63001)⟩, ⟨234, false, (41580/63001)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨13, false, (41580/63001)⟩, ⟨34, false, (26266112273/31500500000)⟩, ⟨29, false, (3015767497713/5500000000000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (279/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (109791801/251000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (109791801/251000000)⟩, ⟨345, true, (279/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨35, true, (2605761437727/5500000000000)⟩, ⟨28, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked5 : references state4 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 17, 20, 21, 22, 24, 30, 31, 34, 35, 36, 38, 39, 40, 41, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 66, 68, 70, 71, 72, 73, 76, 78, 79, 81, 82, 84, 85, 86, 87, 89, 93, 95, 96, 98, 100, 101, 102, 103, 105, 106, 109, 110, 112, 113, 114, 115, 117] = some kept5 := by decide +kernel

def steps5 : List Step := [⟨.polynomial 40, [62, 15, 53], ⟨346, true, (148337/500000)⟩⟩, ⟨.polynomial 41, [24, 53, 14], ⟨148, true, (389177/1000000)⟩⟩, ⟨.polynomial 42, [8, 6], ⟨237, true, (105019/1000000)⟩⟩, ⟨.polynomial 43, [6, 40], ⟨256, true, (51463/500000)⟩⟩, ⟨.polynomial 44, [17, 31], ⟨678, true, (30101/250000)⟩⟩, ⟨.polynomial 45, [], ⟨23, false, (249/1000)⟩⟩, ⟨.polynomial 46, [], ⟨459, false, (249/1000)⟩⟩, ⟨.polynomial 47, [], ⟨12, false, (249/1000)⟩⟩]
def state5 : List Endpoint := [⟨12, false, (249/1000)⟩, ⟨459, false, (249/1000)⟩, ⟨23, false, (249/1000)⟩, ⟨678, true, (30101/250000)⟩, ⟨256, true, (51463/500000)⟩, ⟨237, true, (105019/1000000)⟩, ⟨148, true, (389177/1000000)⟩, ⟨346, true, (148337/500000)⟩] ++ kept5
theorem checked5 : replayWithCorners facts clauses kept5 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.barycentric ⟨(0,2,4), 7, 0,5, false⟩, [55, 76, 84, 28, 54, 50], ⟨57, false, (597/1000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 7, 0,1, false⟩, [56, 77, 85, 29, 1, 50], ⟨17, false, (58357/100000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 7, 4,1, false⟩, [57, 78, 86, 30, 19, 79], ⟨147, true, (2189/15625)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 2,4, true⟩, [57, 7, 86, 92, 58, 48], ⟨246, false, (597/1000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 1,9, true⟩, [58, 8, 87, 93, 85, 78, 63], ⟨169, true, (118069/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,5, false⟩, [58, 78, 84, 94, 92, 38, 35], ⟨356, true, (22853/125000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 0,2, true⟩, [57, 72, 88, 40, 8, 6], ⟨26, false, (106957/500000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,5, false⟩, [58, 73, 89, 41, 25, 79, 72], ⟨456, true, (177133/1000000)⟩⟩]
def state6 : List Endpoint := [⟨456, true, (177133/1000000)⟩, ⟨26, false, (106957/500000)⟩, ⟨356, true, (22853/125000)⟩, ⟨169, true, (118069/1000000)⟩, ⟨246, false, (597/1000)⟩, ⟨147, true, (2189/15625)⟩, ⟨17, false, (58357/100000)⟩, ⟨57, false, (597/1000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.barycentric ⟨(0,4,5), 6, 0,8, false⟩, [58, 0, 91, 93, 24, 23], ⟨68, true, (49247/500000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 3,4, true⟩, [59, 1, 92, 94, 61, 48], ⟨346, false, (342443/500000)⟩⟩, ⟨.barycentric ⟨(0,7,1), 6, 2,3, false⟩, [8, 67, 90, 92, 102, 24, 15], ⟨236, true, (126287/1000000)⟩⟩, ⟨.barycentric ⟨(0,7,1), 6, 2,8, false⟩, [9, 68, 91, 93, 99, 19, 33], ⟨268, true, (3217/25000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 5,1, false⟩, [58, 78, 87, 1, 22, 80], ⟨156, true, (25537/250000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [57, 42, 88, 24, 91, 82, 45], ⟨368, true, (23967/250000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 4,1, true⟩, [58, 43, 89, 25, 58], ⟨146, false, (467297/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,8, false⟩, [59, 12, 24, 91, 93, 84, 47], ⟨378, true, (93843/1000000)⟩⟩]
def state7 : List Endpoint := [⟨378, true, (93843/1000000)⟩, ⟨146, false, (467297/1000000)⟩, ⟨368, true, (23967/250000)⟩, ⟨156, true, (25537/250000)⟩, ⟨268, true, (3217/25000)⟩, ⟨236, true, (126287/1000000)⟩, ⟨346, false, (342443/500000)⟩, ⟨68, true, (49247/500000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.barycentric ⟨(2,4,6), 7, 3,1, false⟩, [12, 77, 40, 92, 30, 54, 82], ⟨137, false, (21751/40000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 3,7, false⟩, [57, 12, 90, 92, 22, 43, 42], ⟨367, true, (28593/250000)⟩⟩, ⟨.barycentric ⟨(3,4,6), 7, 5,1, false⟩, [8, 79, 0, 88, 86, 83, 5], ⟨157, true, (3781/25000)⟩⟩, ⟨.barycentric ⟨(4,5,8), 7, 0,2, false⟩, [56, 77, 79, 83, 39, 110, 107], ⟨27, true, (88731/500000)⟩⟩, ⟨.barycentric ⟨(4,5,8), 7, 0,3, false⟩, [57, 78, 80, 84, 39, 107, 106], ⟨37, true, (27493/125000)⟩⟩, ⟨.barycentric ⟨(4,5,8), 7, 2,1, true⟩, [58, 79, 81, 85, 98, 31, 29], ⟨127, true, (36827/100000)⟩⟩, ⟨.barycentric ⟨(4,5,8), 7, 2,6, true⟩, [59, 80, 82, 86, 33, 26, 10], ⟨267, true, (75101/500000)⟩⟩, ⟨.barycentric ⟨(4,5,8), 7, 3,1, true⟩, [60, 81, 83, 87, 94, 91, 55], ⟨137, true, (234047/1000000)⟩⟩]
def state8 : List Endpoint := [⟨137, true, (234047/1000000)⟩, ⟨267, true, (75101/500000)⟩, ⟨127, true, (36827/100000)⟩, ⟨37, true, (27493/125000)⟩, ⟨27, true, (88731/500000)⟩, ⟨157, true, (3781/25000)⟩, ⟨367, true, (28593/250000)⟩, ⟨137, false, (21751/40000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def kept9 : List Endpoint := [⟨137, true, (234047/1000000)⟩, ⟨267, true, (75101/500000)⟩, ⟨127, true, (36827/100000)⟩, ⟨37, true, (27493/125000)⟩, ⟨27, true, (88731/500000)⟩, ⟨157, true, (3781/25000)⟩, ⟨137, false, (21751/40000)⟩, ⟨378, true, (93843/1000000)⟩, ⟨146, false, (467297/1000000)⟩, ⟨368, true, (23967/250000)⟩, ⟨156, true, (25537/250000)⟩, ⟨268, true, (3217/25000)⟩, ⟨236, true, (126287/1000000)⟩, ⟨68, true, (49247/500000)⟩, ⟨456, true, (177133/1000000)⟩, ⟨26, false, (106957/500000)⟩, ⟨356, true, (22853/125000)⟩, ⟨169, true, (118069/1000000)⟩, ⟨246, false, (597/1000)⟩, ⟨147, true, (2189/15625)⟩, ⟨17, false, (58357/100000)⟩, ⟨57, false, (597/1000)⟩, ⟨459, false, (249/1000)⟩, ⟨678, true, (30101/250000)⟩, ⟨256, true, (51463/500000)⟩, ⟨148, true, (389177/1000000)⟩, ⟨346, true, (148337/500000)⟩, ⟨245, true, (319517/1000000)⟩, ⟨48, true, (89301/250000)⟩, ⟨14, true, (345429/1000000)⟩, ⟨178, true, (82517/500000)⟩, ⟨568, true, (37513/200000)⟩, ⟨146, true, (159429/1000000)⟩, ⟨167, false, (55329/200000)⟩, ⟨148, false, (189/251)⟩, ⟨458, false, (1298235891/2761000000)⟩, ⟨134, false, (220/251)⟩, ⟨345, false, (141208199/251000000)⟩, ⟨128, false, (52743206361/63001000000)⟩, ⟨125, false, (52426270669/63001000000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (41580/63001)⟩, ⟨234, false, (41580/63001)⟩, ⟨48, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨34, false, (26266112273/31500500000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨168, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (279/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (109791801/251000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨35, true, (2605761437727/5500000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked9 : references state8 [0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 11, 12, 13, 15, 16, 17, 18, 19, 20, 21, 22, 23, 25, 27, 28, 30, 31, 37, 40, 41, 45, 51, 53, 59, 60, 61, 62, 63, 65, 66, 67, 68, 69, 70, 71, 72, 74, 76, 78, 79, 80, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 97, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 113, 114, 116] = some kept9 := by decide +kernel

def steps9 : List Step := [⟨.barycentric ⟨(4,5,8), 7, 3,6, true⟩, [35, 51, 53, 57, 26, 16, 9], ⟨367, true, (152783/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,8), 7, 1,6, false⟩, [36, 52, 54, 58, 33, 11, 51], ⟨167, true, (26987/250000)⟩⟩, ⟨.polynomial 48, [27, 43], ⟨248, true, (124851/1000000)⟩⟩, ⟨.polynomial 49, [70, 45], ⟨125, true, (322933/1000000)⟩⟩, ⟨.polynomial 0, [58, 2], ⟨124, true, (353899/500000)⟩⟩, ⟨.polynomial 50, [9, 79, 71], ⟨24, true, (181731/500000)⟩⟩, ⟨.polynomial 51, [84, 79, 30], ⟨25, true, (144463/500000)⟩⟩, ⟨.polynomial 52, [10, 81, 70], ⟨34, true, (50743/125000)⟩⟩]
def state9 : List Endpoint := [⟨34, true, (50743/125000)⟩, ⟨25, true, (144463/500000)⟩, ⟨24, true, (181731/500000)⟩, ⟨124, true, (353899/500000)⟩, ⟨125, true, (322933/1000000)⟩, ⟨248, true, (124851/1000000)⟩, ⟨167, true, (26987/250000)⟩, ⟨367, true, (152783/1000000)⟩] ++ kept9
theorem checked9 : replayWithCorners facts clauses kept9 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.polynomial 53, [83, 81, 22], ⟨45, true, (363133/1000000)⟩⟩, ⟨.polynomial 54, [82, 22, 40], ⟨58, true, (379059/1000000)⟩⟩, ⟨.polynomial 55, [82, 80, 8], ⟨17, true, (73487/250000)⟩⟩, ⟨.polynomial 56, [23, 76, 70], ⟨123, true, (312287/1000000)⟩⟩, ⟨.polynomial 57, [78, 13, 66], ⟨246, true, (168101/500000)⟩⟩, ⟨.polynomial 58, [78, 24, 63], ⟨128, true, (7867/25000)⟩⟩, ⟨.polynomial 59, [79, 78, 31], ⟨129, true, (304069/1000000)⟩⟩, ⟨.polynomial 60, [78, 15, 34], ⟨134, true, (467143/1000000)⟩⟩]
def state10 : List Endpoint := [⟨134, true, (467143/1000000)⟩, ⟨129, true, (304069/1000000)⟩, ⟨128, true, (7867/25000)⟩, ⟨246, true, (168101/500000)⟩, ⟨123, true, (312287/1000000)⟩, ⟨17, true, (73487/250000)⟩, ⟨58, true, (379059/1000000)⟩, ⟨45, true, (363133/1000000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.polynomial 61, [79, 15, 70], ⟨346, true, (338783/1000000)⟩⟩, ⟨.polynomial 62, [36, 70, 47], ⟨148, true, (39813/100000)⟩⟩, ⟨.polynomial 63, [72, 71, 41], ⟨468, true, (76601/250000)⟩⟩, ⟨.polynomial 2, [7, 16, 87, 14, 57], ⟨234, true, (125199/1000000)⟩⟩, ⟨.polynomial 64, [7, 6, 17, 85, 61], ⟨268, true, (2679/20000)⟩⟩, ⟨.polynomial 4, [9, 83, 89, 5, 65], ⟨138, true, (10983/100000)⟩⟩, ⟨.polynomial 65, [83, 29, 82, 0, 28], ⟨358, true, (1473/15625)⟩⟩, ⟨.polynomial 5, [52, 89, 97, 18, 72], ⟨147, true, (35489/250000)⟩⟩]
def state11 : List Endpoint := [⟨147, true, (35489/250000)⟩, ⟨358, true, (1473/15625)⟩, ⟨138, true, (10983/100000)⟩, ⟨268, true, (2679/20000)⟩, ⟨234, true, (125199/1000000)⟩, ⟨468, true, (76601/250000)⟩, ⟨148, true, (39813/100000)⟩, ⟨346, true, (338783/1000000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.polynomial 6, [4, 6, 19, 86, 60], ⟨248, true, (131969/1000000)⟩⟩, ⟨.polynomial 9, [20, 84, 90, 9, 68], ⟨146, true, (82781/500000)⟩⟩, ⟨.polynomial 10, [22, 85, 91, 87, 69], ⟨156, true, (53571/500000)⟩⟩, ⟨.polynomial 66, [22, 79, 12, 85, 66], ⟨149, true, (124231/1000000)⟩⟩, ⟨.polynomial 67, [103, 52, 101, 15, 43], ⟨456, true, (2983/15625)⟩⟩, ⟨.polynomial 68, [16, 88, 94, 12, 37], ⟨236, true, (134333/1000000)⟩⟩, ⟨.polynomial 69, [81, 22, 37, 21, 7, 104, 75], ⟨357, true, (26759/250000)⟩⟩, ⟨.polynomial 70, [92, 18, 4, 11, 90, 58, 72], ⟨356, true, (216989/1000000)⟩⟩]
def state12 : List Endpoint := [⟨356, true, (216989/1000000)⟩, ⟨357, true, (26759/250000)⟩, ⟨236, true, (134333/1000000)⟩, ⟨456, true, (2983/15625)⟩, ⟨149, true, (124231/1000000)⟩, ⟨156, true, (53571/500000)⟩, ⟨146, true, (82781/500000)⟩, ⟨248, true, (131969/1000000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.polynomial 71, [107, 18, 13, 111, 60, 97, 73], ⟨68, true, (519/5000)⟩⟩, ⟨.polynomial 72, [60, 11, 89, 21, 8, 94, 69], ⟨258, true, (102651/500000)⟩⟩, ⟨.polynomial 17, [5, 12, 15, 95, 90, 93, 70], ⟨568, true, (206437/1000000)⟩⟩, ⟨.polynomial 20, [30, 86, 21, 92, 10, 40, 69], ⟨257, true, (15279/100000)⟩⟩, ⟨.polynomial 73, [30, 87, 102, 26, 110, 2, 71], ⟨27, true, (93733/500000)⟩⟩, ⟨.polynomial 24, [29, 88, 28, 44, 114, 90, 74], ⟨78, true, (102999/500000)⟩⟩, ⟨.polynomial 25, [18, 68, 33, 45, 26, 91, 74], ⟨278, true, (132489/1000000)⟩⟩, ⟨.polynomial 26, [97, 46, 100, 92, 23, 90, 76], ⟨178, true, (170133/1000000)⟩⟩]
def state13 : List Endpoint := [⟨178, true, (170133/1000000)⟩, ⟨278, true, (132489/1000000)⟩, ⟨78, true, (102999/500000)⟩, ⟨27, true, (93733/500000)⟩, ⟨257, true, (15279/100000)⟩, ⟨568, true, (206437/1000000)⟩, ⟨258, true, (102651/500000)⟩, ⟨68, true, (519/5000)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def kept14 : List Endpoint := [⟨178, true, (170133/1000000)⟩, ⟨278, true, (132489/1000000)⟩, ⟨78, true, (102999/500000)⟩, ⟨27, true, (93733/500000)⟩, ⟨257, true, (15279/100000)⟩, ⟨568, true, (206437/1000000)⟩, ⟨68, true, (519/5000)⟩, ⟨356, true, (216989/1000000)⟩, ⟨357, true, (26759/250000)⟩, ⟨236, true, (134333/1000000)⟩, ⟨456, true, (2983/15625)⟩, ⟨149, true, (124231/1000000)⟩, ⟨156, true, (53571/500000)⟩, ⟨146, true, (82781/500000)⟩, ⟨248, true, (131969/1000000)⟩, ⟨147, true, (35489/250000)⟩, ⟨138, true, (10983/100000)⟩, ⟨268, true, (2679/20000)⟩, ⟨234, true, (125199/1000000)⟩, ⟨346, true, (338783/1000000)⟩, ⟨129, true, (304069/1000000)⟩, ⟨246, true, (168101/500000)⟩, ⟨17, true, (73487/250000)⟩, ⟨34, true, (50743/125000)⟩, ⟨25, true, (144463/500000)⟩, ⟨124, true, (353899/500000)⟩, ⟨125, true, (322933/1000000)⟩, ⟨167, true, (26987/250000)⟩, ⟨137, true, (234047/1000000)⟩, ⟨267, true, (75101/500000)⟩, ⟨127, true, (36827/100000)⟩, ⟨37, true, (27493/125000)⟩, ⟨26, false, (106957/500000)⟩, ⟨246, false, (597/1000)⟩, ⟨17, false, (58357/100000)⟩, ⟨57, false, (597/1000)⟩, ⟨459, false, (249/1000)⟩, ⟨167, false, (55329/200000)⟩, ⟨148, false, (189/251)⟩, ⟨458, false, (1298235891/2761000000)⟩, ⟨134, false, (220/251)⟩, ⟨345, false, (141208199/251000000)⟩, ⟨128, false, (52743206361/63001000000)⟩, ⟨125, false, (52426270669/63001000000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (41580/63001)⟩, ⟨234, false, (41580/63001)⟩, ⟨48, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨34, false, (26266112273/31500500000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨168, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (109791801/251000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨35, true, (2605761437727/5500000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked14 : references state13 [0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 18, 19, 20, 23, 25, 27, 29, 32, 33, 35, 36, 38, 40, 41, 42, 43, 55, 58, 60, 61, 62, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 97, 98, 99, 101, 102, 103, 104, 105, 106, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120] = some kept14 := by decide +kernel

def steps14 : List Step := [⟨.polynomial 27, [3, 75, 68], ⟨24, true, (186733/500000)⟩⟩, ⟨.polynomial 29, [77, 75, 11], ⟨45, true, (23557/62500)⟩⟩, ⟨.polynomial 30, [78, 75, 15], ⟨14, true, (175781/500000)⟩⟩, ⟨.polynomial 31, [78, 5, 60], ⟨48, true, (195999/500000)⟩⟩, ⟨.polynomial 32, [78, 10, 9], ⟨58, true, (403237/1000000)⟩⟩, ⟨.polynomial 33, [14, 72, 67], ⟨123, true, (320333/1000000)⟩⟩, ⟨.polynomial 34, [74, 10, 66], ⟨245, true, (33879/100000)⟩⟩, ⟨.polynomial 74, [52, 28, 74], ⟨146, false, (447293/1000000)⟩⟩]
def state14 : List Endpoint := [⟨146, false, (447293/1000000)⟩, ⟨245, true, (33879/100000)⟩, ⟨123, true, (320333/1000000)⟩, ⟨58, true, (403237/1000000)⟩, ⟨48, true, (195999/500000)⟩, ⟨14, true, (175781/500000)⟩, ⟨45, true, (23557/62500)⟩, ⟨24, true, (186733/500000)⟩] ++ kept14
theorem checked14 : replayWithCorners facts clauses kept14 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.polynomial 39, [75, 25, 62], ⟨128, true, (6399/20000)⟩⟩, ⟨.polynomial 75, [74, 37, 24], ⟨134, true, (469003/1000000)⟩⟩, ⟨.polynomial 76, [9, 59], ⟨28, true, (98573/1000000)⟩⟩, ⟨.polynomial 77, [33, 46], ⟨15, true, (61203/500000)⟩⟩, ⟨.polynomial 43, [33, 58], ⟨256, true, (54719/500000)⟩⟩, ⟨.polynomial 44, [13, 50], ⟨678, true, (31031/250000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 7, 4,5, false⟩, [67, 82, 89, 17, 12, 7], ⟨457, true, (6029/62500)⟩⟩, ⟨.barycentric ⟨(0,2,4), 7, 4,1, false⟩, [68, 83, 90, 18, 12, 40], ⟨147, true, (142783/1000000)⟩⟩]
def state15 : List Endpoint := [⟨147, true, (142783/1000000)⟩, ⟨457, true, (6029/62500)⟩, ⟨678, true, (31031/250000)⟩, ⟨256, true, (54719/500000)⟩, ⟨15, true, (61203/500000)⟩, ⟨28, true, (98573/1000000)⟩, ⟨134, true, (469003/1000000)⟩, ⟨128, true, (6399/20000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.barycentric ⟨(0,2,5), 6, 1,9, true⟩, [68, 3, 90, 95, 88, 36, 72], ⟨169, true, (15181/125000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 7, 5,1, false⟩, [68, 82, 92, 48, 5, 80, 78], ⟨157, true, (15783/100000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 0,8, false⟩, [68, 28, 92, 94, 14, 13], ⟨68, true, (107183/1000000)⟩⟩, ⟨.barycentric ⟨(0,7,1), 6, 2,8, false⟩, [53, 46, 90, 92, 8, 10, 20], ⟨268, true, (139257/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,1, false⟩, [67, 82, 87, 29, 45, 10], ⟨146, true, (2591/15625)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 2,3, false⟩, [66, 0, 88, 42, 39, 15], ⟨236, true, (34039/250000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [67, 1, 89, 43, 91, 86, 38], ⟨368, true, (19891/200000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,8, false⟩, [68, 7, 53, 91, 92, 87, 39], ⟨378, true, (18957/200000)⟩⟩]
def state16 : List Endpoint := [⟨378, true, (18957/200000)⟩, ⟨368, true, (19891/200000)⟩, ⟨236, true, (34039/250000)⟩, ⟨146, true, (2591/15625)⟩, ⟨268, true, (139257/1000000)⟩, ⟨68, true, (107183/1000000)⟩, ⟨157, true, (15783/100000)⟩, ⟨169, true, (15181/125000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.barycentric ⟨(2,4,6), 7, 3,1, false⟩, [57, 82, 53, 92, 18, 64, 86], ⟨137, false, (539027/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,8), 7, 0,2, false⟩, [64, 80, 82, 10, 24, 49, 14], ⟨27, true, (2978/15625)⟩⟩, ⟨.barycentric ⟨(4,5,8), 7, 0,3, false⟩, [65, 81, 83, 11, 49, 104, 103], ⟨37, true, (230207/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,8), 7, 2,1, true⟩, [66, 82, 84, 12, 52, 53, 18], ⟨127, true, (1589/4000)⟩⟩, ⟨.barycentric ⟨(4,5,8), 7, 2,6, true⟩, [67, 83, 85, 13, 49, 15, 8], ⟨267, true, (80203/500000)⟩⟩, ⟨.barycentric ⟨(4,5,8), 7, 3,1, true⟩, [68, 84, 86, 14, 19, 92, 45], ⟨137, true, (245661/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,8), 7, 3,6, true⟩, [69, 85, 87, 15, 49, 37, 7], ⟨367, true, (170037/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,8), 7, 1,6, false⟩, [70, 86, 88, 16, 10, 43, 85], ⟨167, true, (551/5000)⟩⟩]
def state17 : List Endpoint := [⟨167, true, (551/5000)⟩, ⟨367, true, (170037/1000000)⟩, ⟨137, true, (245661/1000000)⟩, ⟨267, true, (80203/500000)⟩, ⟨127, true, (1589/4000)⟩, ⟨37, true, (230207/1000000)⟩, ⟨27, true, (2978/15625)⟩, ⟨137, false, (539027/1000000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def kept18 : List Endpoint := [⟨167, true, (551/5000)⟩, ⟨367, true, (170037/1000000)⟩, ⟨137, true, (245661/1000000)⟩, ⟨267, true, (80203/500000)⟩, ⟨127, true, (1589/4000)⟩, ⟨37, true, (230207/1000000)⟩, ⟨27, true, (2978/15625)⟩, ⟨137, false, (539027/1000000)⟩, ⟨378, true, (18957/200000)⟩, ⟨236, true, (34039/250000)⟩, ⟨146, true, (2591/15625)⟩, ⟨268, true, (139257/1000000)⟩, ⟨68, true, (107183/1000000)⟩, ⟨157, true, (15783/100000)⟩, ⟨169, true, (15181/125000)⟩, ⟨147, true, (142783/1000000)⟩, ⟨457, true, (6029/62500)⟩, ⟨678, true, (31031/250000)⟩, ⟨256, true, (54719/500000)⟩, ⟨146, false, (447293/1000000)⟩, ⟨48, true, (195999/500000)⟩, ⟨45, true, (23557/62500)⟩, ⟨178, true, (170133/1000000)⟩, ⟨257, true, (15279/100000)⟩, ⟨568, true, (206437/1000000)⟩, ⟨357, true, (26759/250000)⟩, ⟨149, true, (124231/1000000)⟩, ⟨248, true, (131969/1000000)⟩, ⟨124, true, (353899/500000)⟩, ⟨26, false, (106957/500000)⟩, ⟨246, false, (597/1000)⟩, ⟨57, false, (597/1000)⟩, ⟨459, false, (249/1000)⟩, ⟨148, false, (189/251)⟩, ⟨458, false, (1298235891/2761000000)⟩, ⟨134, false, (220/251)⟩, ⟨345, false, (141208199/251000000)⟩, ⟨128, false, (52743206361/63001000000)⟩, ⟨125, false, (52426270669/63001000000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (41580/63001)⟩, ⟨234, false, (41580/63001)⟩, ⟨48, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨34, false, (26266112273/31500500000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨168, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (109791801/251000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨35, true, (2605761437727/5500000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked18 : references state17 [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 24, 28, 30, 32, 36, 37, 40, 43, 46, 57, 64, 65, 67, 68, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113] = some kept18 := by decide +kernel

def steps18 : List Step := [⟨.polynomial 49, [28, 41], ⟨125, true, (329353/1000000)⟩⟩, ⟨.polynomial 0, [54, 1], ⟨124, true, (14201/20000)⟩⟩, ⟨.polynomial 50, [8, 70, 63], ⟨24, true, (23537/62500)⟩⟩, ⟨.polynomial 52, [8, 71, 61], ⟨34, true, (416207/1000000)⟩⟩, ⟨.polynomial 78, [73, 70, 14], ⟨14, true, (21989/62500)⟩⟩, ⟨.polynomial 54, [72, 17, 29], ⟨58, true, (20331/50000)⟩⟩, ⟨.polynomial 55, [72, 70, 6], ⟨17, true, (1481/5000)⟩⟩, ⟨.polynomial 56, [16, 67, 62], ⟨123, true, (80539/250000)⟩⟩]
def state18 : List Endpoint := [⟨123, true, (80539/250000)⟩, ⟨17, true, (1481/5000)⟩, ⟨58, true, (20331/50000)⟩, ⟨14, true, (21989/62500)⟩, ⟨34, true, (416207/1000000)⟩, ⟨24, true, (23537/62500)⟩, ⟨124, true, (14201/20000)⟩, ⟨125, true, (329353/1000000)⟩] ++ kept18
theorem checked18 : replayWithCorners facts clauses kept18 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.polynomial 79, [69, 31, 24], ⟨245, true, (171127/500000)⟩⟩, ⟨.polynomial 57, [70, 12, 62], ⟨246, true, (173203/500000)⟩⟩, ⟨.polynomial 58, [70, 21, 59], ⟨128, true, (325257/1000000)⟩⟩, ⟨.polynomial 59, [71, 70, 25], ⟨129, true, (38431/125000)⟩⟩, ⟨.polynomial 60, [70, 14, 27], ⟨134, true, (120361/250000)⟩⟩, ⟨.polynomial 61, [71, 14, 66], ⟨346, true, (356037/1000000)⟩⟩, ⟨.polynomial 80, [30, 66, 64], ⟨458, true, (8827/31250)⟩⟩, ⟨.polynomial 62, [30, 67, 37], ⟨148, true, (101479/250000)⟩⟩]
def state19 : List Endpoint := [⟨148, true, (101479/250000)⟩, ⟨458, true, (8827/31250)⟩, ⟨346, true, (356037/1000000)⟩, ⟨134, true, (120361/250000)⟩, ⟨129, true, (38431/125000)⟩, ⟨128, true, (325257/1000000)⟩, ⟨246, true, (173203/500000)⟩, ⟨245, true, (171127/500000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.polynomial 63, [69, 68, 33], ⟨468, true, (77531/250000)⟩⟩, ⟨.polynomial 2, [9, 44, 79, 15, 54], ⟨234, true, (6483/50000)⟩⟩, ⟨.polynomial 64, [8, 7, 45, 78, 58], ⟨268, true, (142549/1000000)⟩⟩, ⟨.polynomial 4, [11, 76, 81, 6, 62], ⟨138, true, (28309/250000)⟩⟩, ⟨.polynomial 65, [76, 28, 45, 0, 27], ⟨358, true, (99403/1000000)⟩⟩, ⟨.polynomial 81, [42, 82, 89, 12, 69], ⟨457, true, (96931/1000000)⟩⟩, ⟨.polynomial 5, [17, 83, 90, 20, 70], ⟨147, true, (71561/500000)⟩⟩, ⟨.polynomial 6, [5, 7, 21, 80, 58], ⟨248, true, (67693/500000)⟩⟩]
def state20 : List Endpoint := [⟨248, true, (67693/500000)⟩, ⟨147, true, (71561/500000)⟩, ⟨457, true, (96931/1000000)⟩, ⟨358, true, (99403/1000000)⟩, ⟨138, true, (28309/250000)⟩, ⟨268, true, (142549/1000000)⟩, ⟨234, true, (6483/50000)⟩, ⟨468, true, (77531/250000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.polynomial 82, [15, 50, 22, 78, 63], ⟨145, true, (123849/1000000)⟩⟩, ⟨.polynomial 9, [23, 80, 85, 12, 67], ⟨146, true, (33579/200000)⟩⟩, ⟨.polynomial 10, [25, 81, 86, 82, 68], ⟨156, true, (54023/500000)⟩⟩, ⟨.polynomial 66, [25, 78, 15, 2, 65], ⟨149, true, (125111/1000000)⟩⟩, ⟨.polynomial 67, [97, 46, 95, 18, 57], ⟨456, true, (9909/50000)⟩⟩, ⟨.polynomial 68, [19, 84, 89, 15, 48], ⟨236, true, (2921/20000)⟩⟩, ⟨.polynomial 69, [80, 26, 38, 51, 9, 98, 74], ⟨357, true, (111127/1000000)⟩⟩, ⟨.polynomial 70, [87, 21, 4, 13, 86, 22, 71], ⟨356, true, (225173/1000000)⟩⟩]
def state21 : List Endpoint := [⟨356, true, (225173/1000000)⟩, ⟨357, true, (111127/1000000)⟩, ⟨236, true, (2921/20000)⟩, ⟨456, true, (9909/50000)⟩, ⟨149, true, (125111/1000000)⟩, ⟨156, true, (54023/500000)⟩, ⟨146, true, (33579/200000)⟩, ⟨145, true, (123849/1000000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def steps22 : List Step := [⟨.polynomial 71, [101, 21, 15, 105, 52, 92, 72], ⟨68, true, (109009/1000000)⟩⟩, ⟨.polynomial 72, [24, 13, 18, 25, 9, 89, 68], ⟨258, true, (215601/1000000)⟩⟩, ⟨.polynomial 17, [5, 14, 17, 90, 19, 89, 69], ⟨568, true, (105171/500000)⟩⟩, ⟨.polynomial 20, [33, 85, 24, 13, 11, 48, 68], ⟨257, true, (19743/125000)⟩⟩, ⟨.polynomial 73, [33, 86, 97, 30, 104, 2, 70], ⟨27, true, (197551/1000000)⟩⟩, ⟨.polynomial 24, [33, 87, 58, 45, 108, 89, 73], ⟨78, true, (3291/15625)⟩⟩, ⟨.polynomial 26, [13, 46, 94, 90, 25, 88, 74], ⟨178, true, (86381/500000)⟩⟩, ⟨.polynomial 83, [10, 47, 7, 91, 25, 89, 75], ⟨678, true, (129469/1000000)⟩⟩]
def state22 : List Endpoint := [⟨678, true, (129469/1000000)⟩, ⟨178, true, (86381/500000)⟩, ⟨78, true, (3291/15625)⟩, ⟨27, true, (197551/1000000)⟩, ⟨257, true, (19743/125000)⟩, ⟨568, true, (105171/500000)⟩, ⟨258, true, (215601/1000000)⟩, ⟨68, true, (109009/1000000)⟩] ++ state21
theorem checked22 : replayWithCorners facts clauses state21 steps22 = some state22 := by
  decide +kernel

def kept23 : List Endpoint := [⟨678, true, (129469/1000000)⟩, ⟨178, true, (86381/500000)⟩, ⟨78, true, (3291/15625)⟩, ⟨27, true, (197551/1000000)⟩, ⟨257, true, (19743/125000)⟩, ⟨568, true, (105171/500000)⟩, ⟨68, true, (109009/1000000)⟩, ⟨356, true, (225173/1000000)⟩, ⟨357, true, (111127/1000000)⟩, ⟨236, true, (2921/20000)⟩, ⟨456, true, (9909/50000)⟩, ⟨149, true, (125111/1000000)⟩, ⟨156, true, (54023/500000)⟩, ⟨146, true, (33579/200000)⟩, ⟨145, true, (123849/1000000)⟩, ⟨248, true, (67693/500000)⟩, ⟨147, true, (71561/500000)⟩, ⟨457, true, (96931/1000000)⟩, ⟨138, true, (28309/250000)⟩, ⟨268, true, (142549/1000000)⟩, ⟨346, true, (356037/1000000)⟩, ⟨129, true, (38431/125000)⟩, ⟨246, true, (173203/500000)⟩, ⟨17, true, (1481/5000)⟩, ⟨34, true, (416207/1000000)⟩, ⟨124, true, (14201/20000)⟩, ⟨125, true, (329353/1000000)⟩, ⟨137, true, (245661/1000000)⟩, ⟨267, true, (80203/500000)⟩, ⟨127, true, (1589/4000)⟩, ⟨37, true, (230207/1000000)⟩, ⟨26, false, (106957/500000)⟩, ⟨246, false, (597/1000)⟩, ⟨57, false, (597/1000)⟩, ⟨459, false, (249/1000)⟩, ⟨148, false, (189/251)⟩, ⟨458, false, (1298235891/2761000000)⟩, ⟨345, false, (141208199/251000000)⟩, ⟨128, false, (52743206361/63001000000)⟩, ⟨125, false, (52426270669/63001000000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (41580/63001)⟩, ⟨234, false, (41580/63001)⟩, ⟨48, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨34, false, (26266112273/31500500000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨168, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (109791801/251000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨35, true, (2605761437727/5500000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked23 : references state22 [0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 20, 21, 26, 28, 30, 33, 36, 38, 39, 42, 43, 44, 45, 69, 70, 71, 72, 73, 74, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114] = some kept23 := by decide +kernel

def steps23 : List Step := [⟨.polynomial 27, [3, 69, 62], ⟨24, true, (383551/1000000)⟩⟩, ⟨.polynomial 29, [71, 69, 11], ⟨45, true, (19209/50000)⟩⟩, ⟨.polynomial 30, [72, 69, 15], ⟨14, true, (70779/200000)⟩⟩, ⟨.polynomial 31, [72, 5, 56], ⟨48, true, (24789/62500)⟩⟩, ⟨.polynomial 32, [72, 10, 9], ⟨58, true, (412351/1000000)⟩⟩, ⟨.polynomial 33, [14, 66, 61], ⟨123, true, (6641/20000)⟩⟩, ⟨.polynomial 34, [68, 10, 23], ⟨245, true, (2783/8000)⟩⟩, ⟨.polynomial 74, [48, 29, 68], ⟨146, false, (437089/1000000)⟩⟩]
def state23 : List Endpoint := [⟨146, false, (437089/1000000)⟩, ⟨245, true, (2783/8000)⟩, ⟨123, true, (6641/20000)⟩, ⟨58, true, (412351/1000000)⟩, ⟨48, true, (24789/62500)⟩, ⟨14, true, (70779/200000)⟩, ⟨45, true, (19209/50000)⟩, ⟨24, true, (383551/1000000)⟩] ++ kept23
theorem checked23 : replayWithCorners facts clauses kept23 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.polynomial 39, [69, 27, 58], ⟨128, true, (328549/1000000)⟩⟩, ⟨.polynomial 75, [68, 36, 25], ⟨134, true, (481783/1000000)⟩⟩, ⟨.polynomial 84, [64, 63, 10], ⟨468, true, (315469/1000000)⟩⟩, ⟨.polynomial 77, [34, 44], ⟨15, true, (7709/62500)⟩⟩, ⟨.polynomial 43, [34, 54], ⟨256, true, (112759/1000000)⟩⟩, ⟨.polynomial 85, [27], ⟨134, false, (876151/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 7, 4,5, false⟩, [63, 76, 83, 17, 12, 7], ⟨457, true, (24667/250000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 7, 4,1, false⟩, [64, 77, 84, 18, 12, 40], ⟨147, true, (143401/1000000)⟩⟩]
def state24 : List Endpoint := [⟨147, true, (143401/1000000)⟩, ⟨457, true, (24667/250000)⟩, ⟨134, false, (876151/1000000)⟩, ⟨256, true, (112759/1000000)⟩, ⟨15, true, (7709/62500)⟩, ⟨468, true, (315469/1000000)⟩, ⟨134, true, (481783/1000000)⟩, ⟨128, true, (328549/1000000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.barycentric ⟨(0,2,5), 6, 1,9, true⟩, [64, 3, 84, 89, 82, 37, 68], ⟨169, true, (121903/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 7, 5,1, false⟩, [64, 76, 86, 47, 5, 74, 31], ⟨157, true, (158513/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 0,8, false⟩, [64, 28, 86, 88, 14, 13], ⟨68, true, (21807/200000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,1, false⟩, [62, 75, 80, 28, 44, 9], ⟨146, true, (83971/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 2,8, false⟩, [61, 0, 81, 42, 35, 11], ⟨268, true, (144213/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [62, 1, 82, 43, 84, 79, 39], ⟨368, true, (100997/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,8, false⟩, [63, 6, 51, 84, 85, 80, 40], ⟨378, true, (95147/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,6), 7, 3,1, false⟩, [55, 77, 51, 85, 17, 9, 79], ⟨137, false, (268483/500000)⟩⟩]
def state25 : List Endpoint := [⟨137, false, (268483/500000)⟩, ⟨378, true, (95147/1000000)⟩, ⟨368, true, (100997/1000000)⟩, ⟨268, true, (144213/1000000)⟩, ⟨146, true, (83971/500000)⟩, ⟨68, true, (21807/200000)⟩, ⟨157, true, (158513/1000000)⟩, ⟨169, true, (121903/1000000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def steps26 : List Step := [⟨.barycentric ⟨(3,4,5), 7, 2,1, true⟩, [61, 9, 32, 83, 18, 49, 50], ⟨127, true, (16201/40000)⟩⟩, ⟨.barycentric ⟨(4,5,8), 7, 0,3, false⟩, [61, 76, 78, 10, 49, 97, 96], ⟨37, true, (232237/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,8), 7, 2,6, true⟩, [62, 77, 79, 11, 48, 13, 5], ⟨267, true, (165571/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,8), 7, 3,1, true⟩, [63, 78, 80, 12, 17, 84, 45], ⟨137, true, (31281/125000)⟩⟩, ⟨.barycentric ⟨(4,5,8), 7, 3,6, true⟩, [64, 79, 81, 13, 48, 35, 6], ⟨367, true, (22/125)⟩⟩, ⟨.barycentric ⟨(4,5,8), 7, 1,6, false⟩, [65, 80, 82, 14, 9, 41, 79], ⟨167, true, (55399/500000)⟩⟩, ⟨.polynomial 49, [55, 72], ⟨125, true, (330401/1000000)⟩⟩, ⟨.polynomial 0, [85, 1], ⟨124, true, (88831/125000)⟩⟩]
def state26 : List Endpoint := [⟨124, true, (88831/125000)⟩, ⟨125, true, (330401/1000000)⟩, ⟨167, true, (55399/500000)⟩, ⟨367, true, (22/125)⟩, ⟨137, true, (31281/125000)⟩, ⟨267, true, (165571/1000000)⟩, ⟨37, true, (232237/1000000)⟩, ⟨127, true, (16201/40000)⟩] ++ state25
theorem checked26 : replayWithCorners facts clauses state25 steps26 = some state26 := by
  decide +kernel

def kept27 : List Endpoint := [⟨124, true, (88831/125000)⟩, ⟨125, true, (330401/1000000)⟩, ⟨167, true, (55399/500000)⟩, ⟨367, true, (22/125)⟩, ⟨137, true, (31281/125000)⟩, ⟨267, true, (165571/1000000)⟩, ⟨37, true, (232237/1000000)⟩, ⟨127, true, (16201/40000)⟩, ⟨137, false, (268483/500000)⟩, ⟨378, true, (95147/1000000)⟩, ⟨268, true, (144213/1000000)⟩, ⟨146, true, (83971/500000)⟩, ⟨68, true, (21807/200000)⟩, ⟨157, true, (158513/1000000)⟩, ⟨169, true, (121903/1000000)⟩, ⟨147, true, (143401/1000000)⟩, ⟨457, true, (24667/250000)⟩, ⟨134, false, (876151/1000000)⟩, ⟨256, true, (112759/1000000)⟩, ⟨468, true, (315469/1000000)⟩, ⟨146, false, (437089/1000000)⟩, ⟨123, true, (6641/20000)⟩, ⟨48, true, (24789/62500)⟩, ⟨45, true, (19209/50000)⟩, ⟨24, true, (383551/1000000)⟩, ⟨178, true, (86381/500000)⟩, ⟨257, true, (19743/125000)⟩, ⟨568, true, (105171/500000)⟩, ⟨357, true, (111127/1000000)⟩, ⟨149, true, (125111/1000000)⟩, ⟨248, true, (67693/500000)⟩, ⟨26, false, (106957/500000)⟩, ⟨246, false, (597/1000)⟩, ⟨57, false, (597/1000)⟩, ⟨459, false, (249/1000)⟩, ⟨148, false, (189/251)⟩, ⟨458, false, (1298235891/2761000000)⟩, ⟨345, false, (141208199/251000000)⟩, ⟨128, false, (52743206361/63001000000)⟩, ⟨125, false, (52426270669/63001000000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (41580/63001)⟩, ⟨234, false, (41580/63001)⟩, ⟨48, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨34, false, (26266112273/31500500000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨168, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (109791801/251000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨35, true, (2605761437727/5500000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked27 : references state26 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 14, 15, 16, 17, 18, 19, 21, 24, 26, 28, 30, 31, 33, 36, 37, 40, 43, 47, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107] = some kept27 := by decide +kernel

def steps27 : List Step := [⟨.polynomial 52, [6, 69, 59], ⟨34, true, (418237/1000000)⟩⟩, ⟨.polynomial 78, [71, 68, 12], ⟨14, true, (176971/500000)⟩⟩, ⟨.polynomial 54, [70, 14, 29], ⟨58, true, (412377/1000000)⟩⟩, ⟨.polynomial 55, [70, 68, 5], ⟨17, true, (148399/500000)⟩⟩, ⟨.polynomial 79, [66, 30, 20], ⟨245, true, (87403/250000)⟩⟩, ⟨.polynomial 57, [67, 10, 59], ⟨246, true, (351571/1000000)⟩⟩, ⟨.polynomial 58, [67, 16, 56], ⟨128, true, (330213/1000000)⟩⟩, ⟨.polynomial 59, [68, 67, 21], ⟨129, true, (307903/1000000)⟩⟩]
def state27 : List Endpoint := [⟨129, true, (307903/1000000)⟩, ⟨128, true, (330213/1000000)⟩, ⟨246, true, (351571/1000000)⟩, ⟨245, true, (87403/250000)⟩, ⟨17, true, (148399/500000)⟩, ⟨58, true, (412377/1000000)⟩, ⟨14, true, (176971/500000)⟩, ⟨34, true, (418237/1000000)⟩] ++ kept27
theorem checked27 : replayWithCorners facts clauses kept27 steps27 = some state27 := by
  decide +kernel

def steps28 : List Step := [⟨.polynomial 60, [67, 12, 23], ⟨134, true, (486649/1000000)⟩⟩, ⟨.polynomial 61, [68, 12, 63], ⟨346, true, (181/500)⟩⟩, ⟨.polynomial 80, [26, 63, 61], ⟨458, true, (71167/250000)⟩⟩, ⟨.polynomial 62, [26, 64, 36], ⟨148, true, (409163/1000000)⟩⟩, ⟨.polynomial 2, [33, 42, 75, 12, 50], ⟨234, true, (132641/1000000)⟩⟩, ⟨.polynomial 64, [7, 6, 43, 74, 54], ⟨268, true, (2294/15625)⟩⟩, ⟨.polynomial 4, [35, 72, 77, 5, 58], ⟨138, true, (115363/1000000)⟩⟩, ⟨.polynomial 65, [72, 24, 43, 0, 23], ⟨358, true, (50691/500000)⟩⟩]
def state28 : List Endpoint := [⟨358, true, (50691/500000)⟩, ⟨138, true, (115363/1000000)⟩, ⟨268, true, (2294/15625)⟩, ⟨234, true, (132641/1000000)⟩, ⟨148, true, (409163/1000000)⟩, ⟨458, true, (71167/250000)⟩, ⟨346, true, (181/500)⟩, ⟨134, true, (486649/1000000)⟩] ++ state27
theorem checked28 : replayWithCorners facts clauses state27 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.polynomial 81, [39, 78, 85, 11, 65], ⟨457, true, (49451/500000)⟩⟩, ⟨.polynomial 5, [15, 79, 86, 17, 66], ⟨147, true, (2242/15625)⟩⟩, ⟨.polynomial 6, [5, 6, 18, 76, 35], ⟨248, true, (1099/8000)⟩⟩, ⟨.polynomial 82, [14, 48, 19, 74, 59], ⟨145, true, (62653/500000)⟩⟩, ⟨.polynomial 7, [77, 9, 4, 0, 57], ⟨158, true, (48783/200000)⟩⟩, ⟨.polynomial 9, [21, 77, 82, 12, 64], ⟨146, true, (21089/125000)⟩⟩, ⟨.polynomial 10, [23, 78, 83, 79, 65], ⟨156, true, (54097/500000)⟩⟩, ⟨.polynomial 66, [23, 75, 15, 3, 62], ⟨149, true, (25157/200000)⟩⟩]
def state29 : List Endpoint := [⟨149, true, (25157/200000)⟩, ⟨156, true, (54097/500000)⟩, ⟨146, true, (21089/125000)⟩, ⟨158, true, (48783/200000)⟩, ⟨145, true, (62653/500000)⟩, ⟨248, true, (1099/8000)⟩, ⟨147, true, (2242/15625)⟩, ⟨457, true, (49451/500000)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.polynomial 67, [94, 42, 92, 18, 55], ⟨456, true, (201869/1000000)⟩⟩, ⟨.polynomial 68, [19, 81, 86, 15, 45], ⟨236, true, (151827/1000000)⟩⟩, ⟨.polynomial 69, [77, 25, 35, 49, 10, 95, 71], ⟨357, true, (112721/1000000)⟩⟩, ⟨.polynomial 70, [84, 21, 4, 14, 83, 22, 68], ⟨356, true, (228921/1000000)⟩⟩, ⟨.polynomial 71, [98, 21, 47, 102, 50, 89, 69], ⟨68, true, (110593/1000000)⟩⟩, ⟨.polynomial 72, [24, 14, 18, 50, 10, 86, 46], ⟨258, true, (222503/1000000)⟩⟩, ⟨.polynomial 17, [5, 15, 49, 87, 19, 86, 47], ⟨568, true, (107147/500000)⟩⟩, ⟨.polynomial 20, [31, 82, 24, 14, 12, 44, 66], ⟨257, true, (160061/1000000)⟩⟩]
def state30 : List Endpoint := [⟨257, true, (160061/1000000)⟩, ⟨568, true, (107147/500000)⟩, ⟨258, true, (222503/1000000)⟩, ⟨68, true, (110593/1000000)⟩, ⟨356, true, (228921/1000000)⟩, ⟨357, true, (112721/1000000)⟩, ⟨236, true, (151827/1000000)⟩, ⟨456, true, (201869/1000000)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

def steps31 : List Step := [⟨.polynomial 73, [56, 83, 94, 29, 101, 2, 68], ⟨27, true, (201431/1000000)⟩⟩, ⟨.polynomial 21, [20, 12, 33, 17, 54, 22, 50], ⟨258, true, (227043/1000000)⟩⟩, ⟨.polynomial 86, [21, 59, 92, 41, 97, 16, 42], ⟨248, true, (5507/40000)⟩⟩, ⟨.polynomial 24, [34, 86, 58, 44, 107, 88, 72], ⟨78, true, (13277/62500)⟩⟩, ⟨.polynomial 26, [16, 45, 93, 89, 27, 87, 73], ⟨178, true, (173949/1000000)⟩⟩, ⟨.polynomial 83, [12, 46, 9, 90, 27, 88, 74], ⟨678, true, (5273/40000)⟩⟩, ⟨.polynomial 27, [5, 107, 100], ⟨24, true, (387431/1000000)⟩⟩, ⟨.polynomial 29, [109, 107, 14], ⟨45, true, (387869/1000000)⟩⟩]
def state31 : List Endpoint := [⟨45, true, (387869/1000000)⟩, ⟨24, true, (387431/1000000)⟩, ⟨678, true, (5273/40000)⟩, ⟨178, true, (173949/1000000)⟩, ⟨78, true, (13277/62500)⟩, ⟨248, true, (5507/40000)⟩, ⟨258, true, (227043/1000000)⟩, ⟨27, true, (201431/1000000)⟩] ++ state30
theorem checked31 : replayWithCorners facts clauses state30 steps31 = some state31 := by
  decide +kernel

def kept32 : List Endpoint := [⟨45, true, (387869/1000000)⟩, ⟨24, true, (387431/1000000)⟩, ⟨678, true, (5273/40000)⟩, ⟨178, true, (173949/1000000)⟩, ⟨78, true, (13277/62500)⟩, ⟨248, true, (5507/40000)⟩, ⟨258, true, (227043/1000000)⟩, ⟨27, true, (201431/1000000)⟩, ⟨257, true, (160061/1000000)⟩, ⟨568, true, (107147/500000)⟩, ⟨68, true, (110593/1000000)⟩, ⟨356, true, (228921/1000000)⟩, ⟨357, true, (112721/1000000)⟩, ⟨236, true, (151827/1000000)⟩, ⟨149, true, (25157/200000)⟩, ⟨156, true, (54097/500000)⟩, ⟨146, true, (21089/125000)⟩, ⟨145, true, (62653/500000)⟩, ⟨147, true, (2242/15625)⟩, ⟨457, true, (49451/500000)⟩, ⟨138, true, (115363/1000000)⟩, ⟨268, true, (2294/15625)⟩, ⟨346, true, (181/500)⟩, ⟨129, true, (307903/1000000)⟩, ⟨246, true, (351571/1000000)⟩, ⟨17, true, (148399/500000)⟩, ⟨34, true, (418237/1000000)⟩, ⟨124, true, (88831/125000)⟩, ⟨125, true, (330401/1000000)⟩, ⟨137, true, (31281/125000)⟩, ⟨267, true, (165571/1000000)⟩, ⟨37, true, (232237/1000000)⟩, ⟨127, true, (16201/40000)⟩, ⟨26, false, (106957/500000)⟩, ⟨246, false, (597/1000)⟩, ⟨57, false, (597/1000)⟩, ⟨459, false, (249/1000)⟩, ⟨148, false, (189/251)⟩, ⟨458, false, (1298235891/2761000000)⟩, ⟨345, false, (141208199/251000000)⟩, ⟨128, false, (52743206361/63001000000)⟩, ⟨125, false, (52426270669/63001000000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (41580/63001)⟩, ⟨234, false, (41580/63001)⟩, ⟨48, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨34, false, (26266112273/31500500000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨168, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (109791801/251000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨35, true, (2605761437727/5500000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked32 : references state31 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 14, 16, 17, 18, 20, 22, 23, 25, 26, 30, 32, 34, 36, 39, 40, 41, 44, 45, 46, 47, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115] = some kept32 := by decide +kernel

def steps32 : List Step := [⟨.polynomial 30, [72, 69, 16], ⟨14, true, (44339/125000)⟩⟩, ⟨.polynomial 31, [72, 5, 56], ⟨48, true, (12451/31250)⟩⟩, ⟨.polynomial 32, [72, 12, 11], ⟨58, true, (417887/1000000)⟩⟩, ⟨.polynomial 33, [16, 66, 61], ⟨123, true, (337827/1000000)⟩⟩, ⟨.polynomial 34, [68, 12, 23], ⟨245, true, (351963/1000000)⟩⟩, ⟨.polynomial 74, [48, 29, 68], ⟨146, false, (107981/250000)⟩⟩, ⟨.polynomial 39, [69, 27, 58], ⟨128, true, (20801/62500)⟩⟩, ⟨.polynomial 75, [68, 36, 25], ⟨134, true, (30421/62500)⟩⟩]
def state32 : List Endpoint := [⟨134, true, (30421/62500)⟩, ⟨128, true, (20801/62500)⟩, ⟨146, false, (107981/250000)⟩, ⟨245, true, (351963/1000000)⟩, ⟨123, true, (337827/1000000)⟩, ⟨58, true, (417887/1000000)⟩, ⟨48, true, (12451/31250)⟩, ⟨14, true, (44339/125000)⟩] ++ kept32
theorem checked32 : replayWithCorners facts clauses kept32 steps32 = some state32 := by
  decide +kernel

def steps33 : List Step := [⟨.polynomial 84, [64, 63, 10], ⟨468, true, (12713/40000)⟩⟩, ⟨.polynomial 77, [34, 44], ⟨15, true, (123593/1000000)⟩⟩, ⟨.polynomial 43, [34, 54], ⟨256, true, (114441/1000000)⟩⟩, ⟨.polynomial 85, [28], ⟨134, false, (437347/500000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 7, 4,5, false⟩, [63, 76, 83, 19, 12, 7], ⟨457, true, (24929/250000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 7, 4,1, false⟩, [64, 77, 84, 20, 12, 40], ⟨147, true, (17949/125000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 1,9, true⟩, [64, 3, 84, 89, 82, 37, 68], ⟨169, true, (24393/200000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 7, 5,1, false⟩, [64, 76, 86, 46, 5, 74, 32], ⟨157, true, (159071/1000000)⟩⟩]
def state33 : List Endpoint := [⟨157, true, (159071/1000000)⟩, ⟨169, true, (24393/200000)⟩, ⟨147, true, (17949/125000)⟩, ⟨457, true, (24929/250000)⟩, ⟨134, false, (437347/500000)⟩, ⟨256, true, (114441/1000000)⟩, ⟨15, true, (123593/1000000)⟩, ⟨468, true, (12713/40000)⟩] ++ state32
theorem checked33 : replayWithCorners facts clauses state32 steps33 = some state33 := by
  decide +kernel

def steps34 : List Step := [⟨.barycentric ⟨(2,3,1), 6, 4,1, false⟩, [61, 74, 79, 29, 43, 8], ⟨146, true, (42181/250000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 2,8, false⟩, [60, 0, 80, 41, 22, 10], ⟨268, true, (148103/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [61, 1, 81, 42, 83, 78, 38], ⟨368, true, (10197/100000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,8, false⟩, [62, 5, 51, 83, 84, 79, 39], ⟨378, true, (23843/250000)⟩⟩, ⟨.barycentric ⟨(2,4,6), 7, 3,1, false⟩, [54, 76, 50, 84, 16, 8, 78], ⟨137, false, (535063/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,1, true⟩, [60, 8, 33, 82, 17, 48, 49], ⟨127, true, (12747/31250)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,6, true⟩, [61, 9, 34, 83, 35, 46, 11], ⟨267, true, (168579/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,8), 7, 0,3, false⟩, [61, 76, 78, 10, 49, 97, 96], ⟨37, true, (232639/1000000)⟩⟩]
def state34 : List Endpoint := [⟨37, true, (232639/1000000)⟩, ⟨267, true, (168579/1000000)⟩, ⟨127, true, (12747/31250)⟩, ⟨137, false, (535063/1000000)⟩, ⟨378, true, (23843/250000)⟩, ⟨368, true, (10197/100000)⟩, ⟨268, true, (148103/1000000)⟩, ⟨146, true, (42181/250000)⟩] ++ state33
theorem checked34 : replayWithCorners facts clauses state33 steps34 = some state34 := by
  decide +kernel

def steps35 : List Step := [⟨.barycentric ⟨(4,5,8), 7, 3,1, true⟩, [62, 77, 79, 11, 16, 83, 44], ⟨137, true, (252513/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,8), 7, 3,6, true⟩, [63, 78, 80, 12, 47, 36, 6], ⟨367, true, (178509/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,8), 7, 1,6, false⟩, [64, 79, 81, 13, 9, 41, 78], ⟨167, true, (55491/500000)⟩⟩, ⟨.polynomial 49, [54, 71], ⟨125, true, (8267/25000)⟩⟩, ⟨.polynomial 0, [84, 1], ⟨124, true, (44427/62500)⟩⟩, ⟨.polynomial 51, [104, 99, 18], ⟨25, true, (300441/1000000)⟩⟩, ⟨.polynomial 52, [6, 101, 91], ⟨34, true, (418639/1000000)⟩⟩, ⟨.polynomial 78, [103, 100, 14], ⟨14, true, (88681/250000)⟩⟩]
def state35 : List Endpoint := [⟨14, true, (88681/250000)⟩, ⟨34, true, (418639/1000000)⟩, ⟨25, true, (300441/1000000)⟩, ⟨124, true, (44427/62500)⟩, ⟨125, true, (8267/25000)⟩, ⟨167, true, (55491/500000)⟩, ⟨367, true, (178509/1000000)⟩, ⟨137, true, (252513/1000000)⟩] ++ state34
theorem checked35 : replayWithCorners facts clauses state34 steps35 = some state35 := by
  decide +kernel

def kept36 : List Endpoint := [⟨14, true, (88681/250000)⟩, ⟨34, true, (418639/1000000)⟩, ⟨25, true, (300441/1000000)⟩, ⟨124, true, (44427/62500)⟩, ⟨125, true, (8267/25000)⟩, ⟨167, true, (55491/500000)⟩, ⟨367, true, (178509/1000000)⟩, ⟨137, true, (252513/1000000)⟩, ⟨37, true, (232639/1000000)⟩, ⟨267, true, (168579/1000000)⟩, ⟨127, true, (12747/31250)⟩, ⟨137, false, (535063/1000000)⟩, ⟨378, true, (23843/250000)⟩, ⟨268, true, (148103/1000000)⟩, ⟨157, true, (159071/1000000)⟩, ⟨169, true, (24393/200000)⟩, ⟨147, true, (17949/125000)⟩, ⟨457, true, (24929/250000)⟩, ⟨134, false, (437347/500000)⟩, ⟨256, true, (114441/1000000)⟩, ⟨468, true, (12713/40000)⟩, ⟨146, false, (107981/250000)⟩, ⟨123, true, (337827/1000000)⟩, ⟨58, true, (417887/1000000)⟩, ⟨48, true, (12451/31250)⟩, ⟨45, true, (387869/1000000)⟩, ⟨24, true, (387431/1000000)⟩, ⟨178, true, (173949/1000000)⟩, ⟨248, true, (5507/40000)⟩, ⟨258, true, (227043/1000000)⟩, ⟨257, true, (160061/1000000)⟩, ⟨357, true, (112721/1000000)⟩, ⟨149, true, (25157/200000)⟩, ⟨26, false, (106957/500000)⟩, ⟨246, false, (597/1000)⟩, ⟨57, false, (597/1000)⟩, ⟨459, false, (249/1000)⟩, ⟨148, false, (189/251)⟩, ⟨458, false, (1298235891/2761000000)⟩, ⟨345, false, (141208199/251000000)⟩, ⟨128, false, (52743206361/63001000000)⟩, ⟨125, false, (52426270669/63001000000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (41580/63001)⟩, ⟨234, false, (41580/63001)⟩, ⟨48, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨34, false, (26266112273/31500500000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨168, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (109791801/251000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨35, true, (2605761437727/5500000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked36 : references state35 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 16, 17, 18, 19, 20, 21, 23, 26, 28, 29, 30, 32, 33, 35, 37, 38, 40, 44, 46, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109] = some kept36 := by decide +kernel

def steps36 : List Step := [⟨.polynomial 55, [69, 67, 5], ⟨17, true, (148491/500000)⟩⟩, ⟨.polynomial 79, [65, 31, 18], ⟨245, true, (352777/1000000)⟩⟩, ⟨.polynomial 57, [66, 11, 58], ⟨246, true, (354579/1000000)⟩⟩, ⟨.polynomial 58, [66, 16, 55], ⟨128, true, (334103/1000000)⟩⟩, ⟨.polynomial 59, [67, 66, 19], ⟨129, true, (61593/200000)⟩⟩, ⟨.polynomial 60, [66, 12, 21], ⟨134, true, (97821/200000)⟩⟩, ⟨.polynomial 61, [67, 12, 62], ⟨346, true, (364509/1000000)⟩⟩, ⟨.polynomial 80, [24, 62, 60], ⟨458, true, (71429/250000)⟩⟩]
def state36 : List Endpoint := [⟨458, true, (71429/250000)⟩, ⟨346, true, (364509/1000000)⟩, ⟨134, true, (97821/200000)⟩, ⟨129, true, (61593/200000)⟩, ⟨128, true, (334103/1000000)⟩, ⟨246, true, (354579/1000000)⟩, ⟨245, true, (352777/1000000)⟩, ⟨17, true, (148491/500000)⟩] ++ kept36
theorem checked36 : replayWithCorners facts clauses kept36 steps36 = some state36 := by
  decide +kernel

def steps37 : List Step := [⟨.polynomial 62, [24, 63, 35], ⟨148, true, (410541/1000000)⟩⟩, ⟨.polynomial 2, [31, 37, 74, 12, 49], ⟨234, true, (3363/25000)⟩⟩, ⟨.polynomial 64, [7, 6, 38, 73, 53], ⟨268, true, (74883/500000)⟩⟩, ⟨.polynomial 4, [33, 71, 76, 5, 57], ⟨138, true, (29131/250000)⟩⟩, ⟨.polynomial 65, [71, 24, 43, 0, 23], ⟨358, true, (20503/200000)⟩⟩, ⟨.polynomial 81, [38, 77, 84, 11, 64], ⟨457, true, (49913/500000)⟩⟩, ⟨.polynomial 5, [14, 78, 85, 17, 65], ⟨147, true, (71809/500000)⟩⟩, ⟨.polynomial 6, [5, 6, 18, 75, 33], ⟨248, true, (27743/200000)⟩⟩]
def state37 : List Endpoint := [⟨248, true, (27743/200000)⟩, ⟨147, true, (71809/500000)⟩, ⟨457, true, (49913/500000)⟩, ⟨358, true, (20503/200000)⟩, ⟨138, true, (29131/250000)⟩, ⟨268, true, (74883/500000)⟩, ⟨234, true, (3363/25000)⟩, ⟨148, true, (410541/1000000)⟩] ++ state36
theorem checked37 : replayWithCorners facts clauses state36 steps37 = some state37 := by
  decide +kernel

def steps38 : List Step := [⟨.polynomial 82, [14, 48, 19, 73, 58], ⟨145, true, (126049/1000000)⟩⟩, ⟨.polynomial 7, [76, 9, 4, 0, 56], ⟨158, true, (122559/500000)⟩⟩, ⟨.polynomial 9, [21, 76, 81, 12, 63], ⟨146, true, (42271/250000)⟩⟩, ⟨.polynomial 10, [23, 77, 82, 78, 64], ⟨156, true, (108233/1000000)⟩⟩, ⟨.polynomial 66, [23, 74, 15, 3, 61], ⟨149, true, (12609/100000)⟩⟩, ⟨.polynomial 67, [93, 40, 91, 18, 54], ⟨456, true, (50977/250000)⟩⟩, ⟨.polynomial 68, [19, 80, 85, 15, 43], ⟨236, true, (15483/100000)⟩⟩, ⟨.polynomial 69, [76, 24, 35, 48, 10, 94, 70], ⟨357, true, (113493/1000000)⟩⟩]
def state38 : List Endpoint := [⟨357, true, (113493/1000000)⟩, ⟨236, true, (15483/100000)⟩, ⟨456, true, (50977/250000)⟩, ⟨149, true, (12609/100000)⟩, ⟨156, true, (108233/1000000)⟩, ⟨146, true, (42271/250000)⟩, ⟨158, true, (122559/500000)⟩, ⟨145, true, (126049/1000000)⟩] ++ state37
theorem checked38 : replayWithCorners facts clauses state37 steps38 = some state38 := by
  decide +kernel

def steps39 : List Step := [⟨.polynomial 70, [83, 21, 4, 14, 82, 22, 67], ⟨356, true, (57749/250000)⟩⟩, ⟨.polynomial 71, [97, 21, 45, 101, 49, 88, 68], ⟨68, true, (111447/1000000)⟩⟩, ⟨.polynomial 17, [4, 14, 46, 85, 18, 84, 44], ⟨568, true, (1353/6250)⟩⟩, ⟨.polynomial 20, [30, 80, 23, 13, 11, 41, 64], ⟨257, true, (16139/100000)⟩⟩, ⟨.polynomial 73, [54, 81, 92, 51, 99, 57, 66], ⟨27, true, (102093/500000)⟩⟩, ⟨.polynomial 21, [19, 11, 32, 16, 51, 21, 47], ⟨258, true, (231357/1000000)⟩⟩, ⟨.polynomial 86, [20, 57, 90, 40, 95, 15, 41], ⟨248, true, (139593/1000000)⟩⟩, ⟨.polynomial 24, [32, 84, 56, 43, 105, 86, 70], ⟨78, true, (213277/1000000)⟩⟩]
def state39 : List Endpoint := [⟨78, true, (213277/1000000)⟩, ⟨248, true, (139593/1000000)⟩, ⟨258, true, (231357/1000000)⟩, ⟨27, true, (102093/500000)⟩, ⟨257, true, (16139/100000)⟩, ⟨568, true, (1353/6250)⟩, ⟨68, true, (111447/1000000)⟩, ⟨356, true, (57749/250000)⟩] ++ state38
theorem checked39 : replayWithCorners facts clauses state38 steps39 = some state39 := by
  decide +kernel

def kept40 : List Endpoint := [⟨78, true, (213277/1000000)⟩, ⟨248, true, (139593/1000000)⟩, ⟨258, true, (231357/1000000)⟩, ⟨27, true, (102093/500000)⟩, ⟨257, true, (16139/100000)⟩, ⟨568, true, (1353/6250)⟩, ⟨68, true, (111447/1000000)⟩, ⟨356, true, (57749/250000)⟩, ⟨357, true, (113493/1000000)⟩, ⟨236, true, (15483/100000)⟩, ⟨456, true, (50977/250000)⟩, ⟨149, true, (12609/100000)⟩, ⟨156, true, (108233/1000000)⟩, ⟨146, true, (42271/250000)⟩, ⟨145, true, (126049/1000000)⟩, ⟨147, true, (71809/500000)⟩, ⟨457, true, (49913/500000)⟩, ⟨138, true, (29131/250000)⟩, ⟨268, true, (74883/500000)⟩, ⟨346, true, (364509/1000000)⟩, ⟨134, true, (97821/200000)⟩, ⟨129, true, (61593/200000)⟩, ⟨246, true, (354579/1000000)⟩, ⟨17, true, (148491/500000)⟩, ⟨34, true, (418639/1000000)⟩, ⟨25, true, (300441/1000000)⟩, ⟨124, true, (44427/62500)⟩, ⟨125, true, (8267/25000)⟩, ⟨137, true, (252513/1000000)⟩, ⟨37, true, (232639/1000000)⟩, ⟨267, true, (168579/1000000)⟩, ⟨127, true, (12747/31250)⟩, ⟨378, true, (23843/250000)⟩, ⟨26, false, (106957/500000)⟩, ⟨246, false, (597/1000)⟩, ⟨57, false, (597/1000)⟩, ⟨459, false, (249/1000)⟩, ⟨148, false, (189/251)⟩, ⟨458, false, (1298235891/2761000000)⟩, ⟨345, false, (141208199/251000000)⟩, ⟨128, false, (52743206361/63001000000)⟩, ⟨125, false, (52426270669/63001000000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (41580/63001)⟩, ⟨234, false, (41580/63001)⟩, ⟨48, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨34, false, (26266112273/31500500000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨168, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (109791801/251000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨35, true, (2605761437727/5500000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked40 : references state39 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 17, 18, 20, 21, 25, 26, 27, 29, 31, 33, 34, 35, 36, 39, 40, 41, 42, 44, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109] = some kept40 := by decide +kernel

def steps40 : List Step := [⟨.polynomial 26, [14, 32, 59, 55, 20, 53, 39], ⟨178, true, (174531/1000000)⟩⟩, ⟨.polynomial 83, [11, 33, 8, 56, 20, 54, 40], ⟨678, true, (133009/1000000)⟩⟩, ⟨.polynomial 27, [5, 73, 66], ⟨24, true, (195093/500000)⟩⟩, ⟨.polynomial 29, [75, 73, 13], ⟨45, true, (97477/250000)⟩⟩, ⟨.polynomial 30, [76, 73, 17], ⟨14, true, (88771/250000)⟩⟩, ⟨.polynomial 31, [76, 5, 60], ⟨48, true, (399277/1000000)⟩⟩, ⟨.polynomial 32, [76, 12, 11], ⟨58, true, (420927/1000000)⟩⟩, ⟨.polynomial 33, [16, 70, 65], ⟨123, true, (34083/100000)⟩⟩]
def state40 : List Endpoint := [⟨123, true, (34083/100000)⟩, ⟨58, true, (420927/1000000)⟩, ⟨48, true, (399277/1000000)⟩, ⟨14, true, (88771/250000)⟩, ⟨45, true, (97477/250000)⟩, ⟨24, true, (195093/500000)⟩, ⟨678, true, (133009/1000000)⟩, ⟨178, true, (174531/1000000)⟩] ++ kept40
theorem checked40 : replayWithCorners facts clauses kept40 steps40 = some state40 := by
  decide +kernel

def steps41 : List Step := [⟨.polynomial 34, [72, 12, 24], ⟨245, true, (44277/125000)⟩⟩, ⟨.polynomial 74, [52, 31, 72], ⟨146, false, (107229/250000)⟩⟩, ⟨.polynomial 39, [73, 28, 62], ⟨128, true, (167883/500000)⟩⟩, ⟨.polynomial 75, [72, 39, 26], ⟨134, true, (489131/1000000)⟩⟩, ⟨.polynomial 84, [68, 67, 10], ⟨468, true, (319009/1000000)⟩⟩, ⟨.polynomial 77, [36, 48], ⟨15, true, (123669/1000000)⟩⟩, ⟨.polynomial 43, [36, 58], ⟨256, true, (5771/50000)⟩⟩, ⟨.polynomial 85, [29], ⟨134, false, (873951/1000000)⟩⟩]
def state41 : List Endpoint := [⟨134, false, (873951/1000000)⟩, ⟨256, true, (5771/50000)⟩, ⟨15, true, (123669/1000000)⟩, ⟨468, true, (319009/1000000)⟩, ⟨134, true, (489131/1000000)⟩, ⟨128, true, (167883/500000)⟩, ⟨146, false, (107229/250000)⟩, ⟨245, true, (44277/125000)⟩] ++ state40
theorem checked41 : replayWithCorners facts clauses state40 steps41 = some state41 := by
  decide +kernel

def steps42 : List Step := [⟨.barycentric ⟨(0,2,4), 7, 4,5, false⟩, [67, 80, 87, 19, 12, 7], ⟨457, true, (50147/500000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 7, 4,1, false⟩, [68, 81, 88, 20, 12, 43], ⟨147, true, (71833/500000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 1,9, true⟩, [68, 3, 88, 93, 86, 39, 72], ⟨169, true, (121973/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 7, 5,1, false⟩, [68, 80, 90, 48, 5, 78, 33], ⟨157, true, (79663/500000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 0,2, false⟩, [68, 30, 90, 92, 17, 45], ⟨26, true, (23271/250000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,1, false⟩, [66, 79, 84, 30, 47, 9], ⟨146, true, (2642/15625)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 2,8, false⟩, [65, 0, 85, 44, 23, 11], ⟨268, true, (150643/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [66, 1, 86, 45, 88, 83, 40], ⟨368, true, (25629/250000)⟩⟩]
def state42 : List Endpoint := [⟨368, true, (25629/250000)⟩, ⟨268, true, (150643/1000000)⟩, ⟨146, true, (2642/15625)⟩, ⟨26, true, (23271/250000)⟩, ⟨157, true, (79663/500000)⟩, ⟨169, true, (121973/1000000)⟩, ⟨147, true, (71833/500000)⟩, ⟨457, true, (50147/500000)⟩] ++ state41
theorem checked42 : replayWithCorners facts clauses state41 steps42 = some state42 := by
  decide +kernel

def steps43 : List Step := [⟨.barycentric ⟨(2,4,1), 7, 3,8, false⟩, [67, 6, 55, 88, 89, 84, 41], ⟨378, true, (11937/125000)⟩⟩, ⟨.barycentric ⟨(2,4,6), 7, 3,1, false⟩, [59, 81, 55, 89, 17, 9, 83], ⟨137, false, (133521/250000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,1, true⟩, [65, 9, 34, 87, 18, 52, 53], ⟨127, true, (409179/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,6, true⟩, [66, 10, 35, 88, 36, 49, 12], ⟨267, true, (42673/250000)⟩⟩, ⟨.barycentric ⟨(4,5,8), 7, 0,3, false⟩, [66, 81, 83, 11, 52, 102, 101], ⟨37, true, (116359/500000)⟩⟩, ⟨.barycentric ⟨(4,5,8), 7, 3,1, true⟩, [67, 82, 84, 12, 17, 88, 46], ⟨137, true, (31711/125000)⟩⟩, ⟨.barycentric ⟨(4,5,8), 7, 3,6, true⟩, [68, 83, 85, 13, 49, 37, 6], ⟨367, true, (89873/500000)⟩⟩, ⟨.barycentric ⟨(4,5,8), 7, 1,6, false⟩, [69, 84, 86, 14, 9, 43, 83], ⟨167, true, (55531/500000)⟩⟩]
def state43 : List Endpoint := [⟨167, true, (55531/500000)⟩, ⟨367, true, (89873/500000)⟩, ⟨137, true, (31711/125000)⟩, ⟨37, true, (116359/500000)⟩, ⟨267, true, (42673/250000)⟩, ⟨127, true, (409179/1000000)⟩, ⟨137, false, (133521/250000)⟩, ⟨378, true, (11937/125000)⟩] ++ state42
theorem checked43 : replayWithCorners facts clauses state42 steps43 = some state43 := by
  decide +kernel

def kept44 : List Endpoint := [⟨167, true, (55531/500000)⟩, ⟨367, true, (89873/500000)⟩, ⟨137, true, (31711/125000)⟩, ⟨37, true, (116359/500000)⟩, ⟨267, true, (42673/250000)⟩, ⟨127, true, (409179/1000000)⟩, ⟨137, false, (133521/250000)⟩, ⟨378, true, (11937/125000)⟩, ⟨268, true, (150643/1000000)⟩, ⟨146, true, (2642/15625)⟩, ⟨26, true, (23271/250000)⟩, ⟨157, true, (79663/500000)⟩, ⟨169, true, (121973/1000000)⟩, ⟨147, true, (71833/500000)⟩, ⟨457, true, (50147/500000)⟩, ⟨134, false, (873951/1000000)⟩, ⟨256, true, (5771/50000)⟩, ⟨468, true, (319009/1000000)⟩, ⟨146, false, (107229/250000)⟩, ⟨123, true, (34083/100000)⟩, ⟨58, true, (420927/1000000)⟩, ⟨48, true, (399277/1000000)⟩, ⟨45, true, (97477/250000)⟩, ⟨24, true, (195093/500000)⟩, ⟨178, true, (174531/1000000)⟩, ⟨248, true, (139593/1000000)⟩, ⟨258, true, (231357/1000000)⟩, ⟨257, true, (16139/100000)⟩, ⟨357, true, (113493/1000000)⟩, ⟨149, true, (12609/100000)⟩, ⟨124, true, (44427/62500)⟩, ⟨26, false, (106957/500000)⟩, ⟨246, false, (597/1000)⟩, ⟨57, false, (597/1000)⟩, ⟨459, false, (249/1000)⟩, ⟨148, false, (189/251)⟩, ⟨458, false, (1298235891/2761000000)⟩, ⟨345, false, (141208199/251000000)⟩, ⟨128, false, (52743206361/63001000000)⟩, ⟨125, false, (52426270669/63001000000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (41580/63001)⟩, ⟨234, false, (41580/63001)⟩, ⟨48, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨34, false, (26266112273/31500500000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨168, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (109791801/251000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨35, true, (2605761437727/5500000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked44 : references state43 [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 12, 13, 14, 15, 16, 17, 19, 22, 24, 25, 26, 28, 29, 31, 33, 34, 36, 40, 43, 58, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 108, 109] = some kept44 := by decide +kernel

def steps44 : List Step := [⟨.polynomial 49, [30, 42], ⟨125, true, (66153/200000)⟩⟩, ⟨.polynomial 0, [55, 1], ⟨124, true, (11108/15625)⟩⟩, ⟨.polynomial 51, [12, 70, 18], ⟨25, true, (4711/15625)⟩⟩, ⟨.polynomial 52, [6, 72, 62], ⟨34, true, (209359/500000)⟩⟩, ⟨.polynomial 78, [74, 71, 13], ⟨14, true, (22193/62500)⟩⟩, ⟨.polynomial 55, [72, 70, 5], ⟨17, true, (148531/500000)⟩⟩, ⟨.polynomial 79, [68, 33, 20], ⟨245, true, (88671/250000)⟩⟩, ⟨.polynomial 57, [69, 11, 61], ⟨246, true, (89173/250000)⟩⟩]
def state44 : List Endpoint := [⟨246, true, (89173/250000)⟩, ⟨245, true, (88671/250000)⟩, ⟨17, true, (148531/500000)⟩, ⟨14, true, (22193/62500)⟩, ⟨34, true, (209359/500000)⟩, ⟨25, true, (4711/15625)⟩, ⟨124, true, (11108/15625)⟩, ⟨125, true, (66153/200000)⟩] ++ kept44
theorem checked44 : replayWithCorners facts clauses kept44 steps44 = some state44 := by
  decide +kernel

def steps45 : List Step := [⟨.polynomial 58, [69, 16, 58], ⟨128, true, (336643/1000000)⟩⟩, ⟨.polynomial 59, [70, 69, 21], ⟨129, true, (307973/1000000)⟩⟩, ⟨.polynomial 60, [69, 12, 23], ⟨134, true, (245177/500000)⟩⟩, ⟨.polynomial 61, [70, 12, 65], ⟨346, true, (182873/500000)⟩⟩, ⟨.polynomial 80, [26, 65, 63], ⟨458, true, (143147/500000)⟩⟩, ⟨.polynomial 87, [36, 81, 10, 83, 59], ⟨26, true, (93227/1000000)⟩⟩, ⟨.polynomial 2, [33, 39, 77, 12, 52], ⟨234, true, (135803/1000000)⟩⟩, ⟨.polynomial 64, [7, 6, 40, 76, 56], ⟨268, true, (151809/1000000)⟩⟩]
def state45 : List Endpoint := [⟨268, true, (151809/1000000)⟩, ⟨234, true, (135803/1000000)⟩, ⟨26, true, (93227/1000000)⟩, ⟨458, true, (143147/500000)⟩, ⟨346, true, (182873/500000)⟩, ⟨134, true, (245177/500000)⟩, ⟨129, true, (307973/1000000)⟩, ⟨128, true, (336643/1000000)⟩] ++ state44
theorem checked45 : replayWithCorners facts clauses state44 steps45 = some state45 := by
  decide +kernel

def steps46 : List Step := [⟨.polynomial 4, [35, 74, 79, 5, 60], ⟨138, true, (117123/1000000)⟩⟩, ⟨.polynomial 65, [74, 24, 45, 0, 23], ⟨358, true, (1031/10000)⟩⟩, ⟨.polynomial 81, [40, 80, 87, 11, 67], ⟨457, true, (50179/500000)⟩⟩, ⟨.polynomial 5, [14, 81, 88, 17, 68], ⟨147, true, (71839/500000)⟩⟩, ⟨.polynomial 82, [13, 49, 18, 75, 60], ⟨145, true, (63227/500000)⟩⟩, ⟨.polynomial 7, [78, 8, 3, 0, 58], ⟨158, true, (61443/250000)⟩⟩, ⟨.polynomial 9, [20, 78, 83, 11, 65], ⟨146, true, (169271/1000000)⟩⟩, ⟨.polynomial 10, [22, 79, 84, 80, 66], ⟨156, true, (21649/200000)⟩⟩]
def state46 : List Endpoint := [⟨156, true, (21649/200000)⟩, ⟨146, true, (169271/1000000)⟩, ⟨158, true, (61443/250000)⟩, ⟨145, true, (63227/500000)⟩, ⟨147, true, (71839/500000)⟩, ⟨457, true, (50179/500000)⟩, ⟨358, true, (1031/10000)⟩, ⟨138, true, (117123/1000000)⟩] ++ state45
theorem checked46 : replayWithCorners facts clauses state45 steps46 = some state46 := by
  decide +kernel

def steps47 : List Step := [⟨.polynomial 66, [22, 76, 14, 3, 63], ⟨149, true, (101/800)⟩⟩, ⟨.polynomial 67, [95, 41, 93, 17, 56], ⟨456, true, (51313/250000)⟩⟩, ⟨.polynomial 68, [18, 82, 87, 14, 44], ⟨236, true, (156643/1000000)⟩⟩, ⟨.polynomial 69, [78, 23, 34, 49, 9, 96, 72], ⟨357, true, (113897/1000000)⟩⟩, ⟨.polynomial 70, [85, 20, 4, 13, 84, 21, 69], ⟨356, true, (232413/1000000)⟩⟩, ⟨.polynomial 71, [99, 20, 46, 102, 50, 90, 70], ⟨68, true, (27983/250000)⟩⟩, ⟨.polynomial 17, [4, 13, 47, 87, 17, 86, 45], ⟨568, true, (108819/500000)⟩⟩, ⟨.polynomial 20, [29, 82, 22, 12, 56, 42, 66], ⟨257, true, (162207/1000000)⟩⟩]
def state47 : List Endpoint := [⟨257, true, (162207/1000000)⟩, ⟨568, true, (108819/500000)⟩, ⟨68, true, (27983/250000)⟩, ⟨356, true, (232413/1000000)⟩, ⟨357, true, (113897/1000000)⟩, ⟨236, true, (156643/1000000)⟩, ⟨456, true, (51313/250000)⟩, ⟨149, true, (101/800)⟩] ++ state46
theorem checked47 : replayWithCorners facts clauses state46 steps47 = some state47 := by
  decide +kernel

def steps48 : List Step := [⟨.polynomial 73, [55, 83, 94, 52, 101, 58, 68], ⟨27, true, (103093/500000)⟩⟩, ⟨.polynomial 21, [18, 11, 31, 15, 52, 20, 48], ⟨258, true, (233707/1000000)⟩⟩, ⟨.polynomial 86, [19, 58, 92, 39, 97, 14, 40], ⟨248, true, (140647/1000000)⟩⟩, ⟨.polynomial 24, [31, 86, 57, 42, 107, 88, 72], ⟨78, true, (106861/500000)⟩⟩, ⟨.polynomial 26, [15, 43, 93, 89, 25, 87, 73], ⟨178, true, (87417/500000)⟩⟩, ⟨.polynomial 83, [11, 44, 8, 90, 25, 88, 74], ⟨678, true, (133721/1000000)⟩⟩, ⟨.polynomial 27, [5, 107, 100], ⟨24, true, (196093/500000)⟩⟩, ⟨.polynomial 88, [25, 107, 55], ⟨25, true, (301647/1000000)⟩⟩]
def state48 : List Endpoint := [⟨25, true, (301647/1000000)⟩, ⟨24, true, (196093/500000)⟩, ⟨678, true, (133721/1000000)⟩, ⟨178, true, (87417/500000)⟩, ⟨78, true, (106861/500000)⟩, ⟨248, true, (140647/1000000)⟩, ⟨258, true, (233707/1000000)⟩, ⟨27, true, (103093/500000)⟩] ++ state47
theorem checked48 : replayWithCorners facts clauses state47 steps48 = some state48 := by
  decide +kernel

def kept49 : List Endpoint := [⟨25, true, (301647/1000000)⟩, ⟨24, true, (196093/500000)⟩, ⟨678, true, (133721/1000000)⟩, ⟨178, true, (87417/500000)⟩, ⟨78, true, (106861/500000)⟩, ⟨248, true, (140647/1000000)⟩, ⟨258, true, (233707/1000000)⟩, ⟨27, true, (103093/500000)⟩, ⟨257, true, (162207/1000000)⟩, ⟨568, true, (108819/500000)⟩, ⟨68, true, (27983/250000)⟩, ⟨356, true, (232413/1000000)⟩, ⟨357, true, (113897/1000000)⟩, ⟨236, true, (156643/1000000)⟩, ⟨456, true, (51313/250000)⟩, ⟨149, true, (101/800)⟩, ⟨156, true, (21649/200000)⟩, ⟨146, true, (169271/1000000)⟩, ⟨145, true, (63227/500000)⟩, ⟨147, true, (71839/500000)⟩, ⟨457, true, (50179/500000)⟩, ⟨138, true, (117123/1000000)⟩, ⟨268, true, (151809/1000000)⟩, ⟨26, true, (93227/1000000)⟩, ⟨346, true, (182873/500000)⟩, ⟨129, true, (307973/1000000)⟩, ⟨246, true, (89173/250000)⟩, ⟨17, true, (148531/500000)⟩, ⟨34, true, (209359/500000)⟩, ⟨124, true, (11108/15625)⟩, ⟨125, true, (66153/200000)⟩, ⟨137, true, (31711/125000)⟩, ⟨37, true, (116359/500000)⟩, ⟨267, true, (42673/250000)⟩, ⟨127, true, (409179/1000000)⟩, ⟨26, false, (106957/500000)⟩, ⟨246, false, (597/1000)⟩, ⟨57, false, (597/1000)⟩, ⟨459, false, (249/1000)⟩, ⟨148, false, (189/251)⟩, ⟨458, false, (1298235891/2761000000)⟩, ⟨345, false, (141208199/251000000)⟩, ⟨128, false, (52743206361/63001000000)⟩, ⟨125, false, (52426270669/63001000000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (41580/63001)⟩, ⟨234, false, (41580/63001)⟩, ⟨48, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨34, false, (26266112273/31500500000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨168, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (109791801/251000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨35, true, (2605761437727/5500000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked49 : references state48 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 19, 20, 21, 23, 24, 26, 28, 30, 32, 34, 36, 38, 39, 42, 43, 44, 45, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114] = some kept49 := by decide +kernel

def steps49 : List Step := [⟨.polynomial 29, [74, 72, 14], ⟨45, true, (97813/250000)⟩⟩, ⟨.polynomial 30, [75, 72, 18], ⟨14, true, (355271/1000000)⟩⟩, ⟨.polynomial 31, [75, 6, 59], ⟨48, true, (199861/500000)⟩⟩, ⟨.polynomial 32, [75, 13, 12], ⟨58, true, (42257/100000)⟩⟩, ⟨.polynomial 33, [17, 69, 64], ⟨123, true, (342643/1000000)⟩⟩, ⟨.polynomial 34, [71, 13, 25], ⟨245, true, (71113/200000)⟩⟩, ⟨.polynomial 74, [51, 32, 71], ⟨146, false, (426803/1000000)⟩⟩, ⟨.polynomial 39, [72, 29, 61], ⟨128, true, (337809/1000000)⟩⟩]
def state49 : List Endpoint := [⟨128, true, (337809/1000000)⟩, ⟨146, false, (426803/1000000)⟩, ⟨245, true, (71113/200000)⟩, ⟨123, true, (342643/1000000)⟩, ⟨58, true, (42257/100000)⟩, ⟨48, true, (199861/500000)⟩, ⟨14, true, (355271/1000000)⟩, ⟨45, true, (97813/250000)⟩] ++ kept49
theorem checked49 : replayWithCorners facts clauses kept49 steps49 = some state49 := by
  decide +kernel

def steps50 : List Step := [⟨.polynomial 75, [71, 39, 27], ⟨134, true, (245183/500000)⟩⟩, ⟨.polynomial 84, [67, 66, 11], ⟨468, true, (319721/1000000)⟩⟩, ⟨.polynomial 77, [37, 47], ⟨15, true, (123703/1000000)⟩⟩, ⟨.polynomial 43, [37, 57], ⟨256, true, (116107/1000000)⟩⟩, ⟨.polynomial 85, [30], ⟨134, false, (436773/500000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 7, 4,5, false⟩, [66, 79, 86, 20, 12, 7], ⟨457, true, (100657/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 7, 4,1, false⟩, [67, 80, 87, 21, 12, 43], ⟨147, true, (71851/500000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 1,9, true⟩, [67, 3, 87, 38, 85, 40, 71], ⟨169, true, (60987/500000)⟩⟩]
def state50 : List Endpoint := [⟨169, true, (60987/500000)⟩, ⟨147, true, (71851/500000)⟩, ⟨457, true, (100657/1000000)⟩, ⟨134, false, (436773/500000)⟩, ⟨256, true, (116107/1000000)⟩, ⟨15, true, (123703/1000000)⟩, ⟨468, true, (319721/1000000)⟩, ⟨134, true, (245183/500000)⟩] ++ state49
theorem checked50 : replayWithCorners facts clauses state49 steps50 = some state50 := by
  decide +kernel

def steps51 : List Step := [⟨.barycentric ⟨(0,3,4), 7, 5,1, false⟩, [67, 79, 89, 48, 5, 77, 34], ⟨157, true, (7973/50000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 0,2, false⟩, [67, 31, 89, 91, 18, 17], ⟨26, true, (23379/250000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,1, false⟩, [65, 78, 83, 31, 47, 9], ⟨146, true, (169273/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 2,8, false⟩, [64, 0, 84, 45, 24, 11], ⟨268, true, (30479/200000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [65, 1, 85, 46, 87, 82, 41], ⟨368, true, (3213/31250)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,8, false⟩, [66, 6, 55, 87, 88, 83, 42], ⟨378, true, (95559/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,6), 7, 3,1, false⟩, [58, 80, 55, 88, 17, 9, 82], ⟨137, false, (266761/500000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,1, true⟩, [64, 9, 35, 86, 18, 52, 53], ⟨127, true, (102463/250000)⟩⟩]
def state51 : List Endpoint := [⟨127, true, (102463/250000)⟩, ⟨137, false, (266761/500000)⟩, ⟨378, true, (95559/1000000)⟩, ⟨368, true, (3213/31250)⟩, ⟨268, true, (30479/200000)⟩, ⟨146, true, (169273/1000000)⟩, ⟨26, true, (23379/250000)⟩, ⟨157, true, (7973/50000)⟩] ++ state50
theorem checked51 : replayWithCorners facts clauses state50 steps51 = some state51 := by
  decide +kernel

def steps52 : List Step := [⟨.barycentric ⟨(3,4,5), 7, 2,6, true⟩, [65, 10, 36, 87, 37, 50, 12], ⟨267, true, (172067/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,8), 7, 0,3, false⟩, [65, 80, 82, 11, 53, 101, 100], ⟨37, true, (116367/500000)⟩⟩, ⟨.barycentric ⟨(4,5,8), 7, 3,1, true⟩, [66, 81, 83, 12, 17, 87, 47], ⟨137, true, (50859/200000)⟩⟩, ⟨.barycentric ⟨(4,5,8), 7, 3,6, true⟩, [67, 82, 84, 13, 51, 38, 6], ⟨367, true, (45113/250000)⟩⟩, ⟨.barycentric ⟨(4,5,8), 7, 1,6, false⟩, [68, 83, 85, 14, 9, 44, 82], ⟨167, true, (1111/10000)⟩⟩, ⟨.polynomial 49, [58, 75], ⟨125, true, (165401/500000)⟩⟩, ⟨.polynomial 0, [88, 1], ⟨124, true, (14219/20000)⟩⟩, ⟨.polynomial 51, [13, 103, 19], ⟨25, true, (302623/1000000)⟩⟩]
def state52 : List Endpoint := [⟨25, true, (302623/1000000)⟩, ⟨124, true, (14219/20000)⟩, ⟨125, true, (165401/500000)⟩, ⟨167, true, (1111/10000)⟩, ⟨367, true, (45113/250000)⟩, ⟨137, true, (50859/200000)⟩, ⟨37, true, (116367/500000)⟩, ⟨267, true, (172067/1000000)⟩] ++ state51
theorem checked52 : replayWithCorners facts clauses state51 steps52 = some state52 := by
  decide +kernel

def kept53 : List Endpoint := [⟨25, true, (302623/1000000)⟩, ⟨124, true, (14219/20000)⟩, ⟨125, true, (165401/500000)⟩, ⟨167, true, (1111/10000)⟩, ⟨367, true, (45113/250000)⟩, ⟨137, true, (50859/200000)⟩, ⟨37, true, (116367/500000)⟩, ⟨267, true, (172067/1000000)⟩, ⟨127, true, (102463/250000)⟩, ⟨137, false, (266761/500000)⟩, ⟨378, true, (95559/1000000)⟩, ⟨268, true, (30479/200000)⟩, ⟨146, true, (169273/1000000)⟩, ⟨157, true, (7973/50000)⟩, ⟨169, true, (60987/500000)⟩, ⟨147, true, (71851/500000)⟩, ⟨457, true, (100657/1000000)⟩, ⟨134, false, (436773/500000)⟩, ⟨256, true, (116107/1000000)⟩, ⟨468, true, (319721/1000000)⟩, ⟨146, false, (426803/1000000)⟩, ⟨123, true, (342643/1000000)⟩, ⟨58, true, (42257/100000)⟩, ⟨48, true, (199861/500000)⟩, ⟨45, true, (97813/250000)⟩, ⟨24, true, (196093/500000)⟩, ⟨178, true, (87417/500000)⟩, ⟨248, true, (140647/1000000)⟩, ⟨258, true, (233707/1000000)⟩, ⟨257, true, (162207/1000000)⟩, ⟨357, true, (113897/1000000)⟩, ⟨149, true, (101/800)⟩, ⟨26, false, (106957/500000)⟩, ⟨246, false, (597/1000)⟩, ⟨57, false, (597/1000)⟩, ⟨459, false, (249/1000)⟩, ⟨148, false, (189/251)⟩, ⟨458, false, (1298235891/2761000000)⟩, ⟨345, false, (141208199/251000000)⟩, ⟨128, false, (52743206361/63001000000)⟩, ⟨125, false, (52426270669/63001000000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (41580/63001)⟩, ⟨234, false, (41580/63001)⟩, ⟨48, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨34, false, (26266112273/31500500000)⟩, ⟨24, false, (69/100)⟩, ⟨168, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (109791801/251000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨35, true, (2605761437727/5500000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked53 : references state52 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 15, 16, 17, 18, 19, 20, 22, 25, 27, 28, 29, 31, 33, 35, 37, 38, 40, 44, 47, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 103, 104, 105, 106, 107, 108, 109, 110] = some kept53 := by decide +kernel

def steps53 : List Step := [⟨.polynomial 52, [6, 68, 59], ⟨34, true, (209367/500000)⟩⟩, ⟨.polynomial 78, [70, 67, 13], ⟨14, true, (355273/1000000)⟩⟩, ⟨.polynomial 55, [68, 67, 5], ⟨17, true, (2971/10000)⟩⟩, ⟨.polynomial 79, [65, 32, 19], ⟨245, true, (44483/125000)⟩⟩, ⟨.polynomial 57, [66, 11, 58], ⟨246, true, (358067/1000000)⟩⟩, ⟨.polynomial 58, [66, 16, 55], ⟨128, true, (67679/200000)⟩⟩, ⟨.polynomial 59, [67, 66, 20], ⟨129, true, (153987/500000)⟩⟩, ⟨.polynomial 60, [66, 12, 22], ⟨134, true, (490997/1000000)⟩⟩]
def state53 : List Endpoint := [⟨134, true, (490997/1000000)⟩, ⟨129, true, (153987/500000)⟩, ⟨128, true, (67679/200000)⟩, ⟨246, true, (358067/1000000)⟩, ⟨245, true, (44483/125000)⟩, ⟨17, true, (2971/10000)⟩, ⟨14, true, (355273/1000000)⟩, ⟨34, true, (209367/500000)⟩] ++ kept53
theorem checked53 : replayWithCorners facts clauses kept53 steps53 = some state53 := by
  decide +kernel

def steps54 : List Step := [⟨.polynomial 61, [67, 12, 62], ⟨346, true, (91613/250000)⟩⟩, ⟨.polynomial 80, [25, 62, 60], ⟨458, true, (286657/1000000)⟩⟩, ⟨.polynomial 87, [35, 77, 10, 79, 57], ⟨26, true, (5853/62500)⟩⟩, ⟨.polynomial 2, [32, 38, 74, 12, 50], ⟨234, true, (136541/1000000)⟩⟩, ⟨.polynomial 64, [7, 6, 39, 73, 54], ⟨268, true, (30633/200000)⟩⟩, ⟨.polynomial 4, [34, 71, 76, 5, 58], ⟨138, true, (117469/1000000)⟩⟩, ⟨.polynomial 65, [71, 24, 44, 0, 23], ⟨358, true, (103423/1000000)⟩⟩, ⟨.polynomial 81, [39, 77, 83, 11, 64], ⟨457, true, (50349/500000)⟩⟩]
def state54 : List Endpoint := [⟨457, true, (50349/500000)⟩, ⟨358, true, (103423/1000000)⟩, ⟨138, true, (117469/1000000)⟩, ⟨268, true, (30633/200000)⟩, ⟨234, true, (136541/1000000)⟩, ⟨26, true, (5853/62500)⟩, ⟨458, true, (286657/1000000)⟩, ⟨346, true, (91613/250000)⟩] ++ state53
theorem checked54 : replayWithCorners facts clauses state53 steps54 = some state54 := by
  decide +kernel

def steps55 : List Step := [⟨.polynomial 5, [14, 78, 84, 17, 65], ⟨147, true, (35927/250000)⟩⟩, ⟨.polynomial 82, [13, 48, 18, 72, 58], ⟨145, true, (126693/1000000)⟩⟩, ⟨.polynomial 7, [75, 8, 3, 0, 56], ⟨158, true, (246171/1000000)⟩⟩, ⟨.polynomial 9, [20, 75, 80, 11, 63], ⟨146, true, (169367/1000000)⟩⟩, ⟨.polynomial 10, [22, 76, 81, 77, 64], ⟨156, true, (433/4000)⟩⟩, ⟨.polynomial 66, [22, 73, 14, 3, 61], ⟨149, true, (126343/1000000)⟩⟩, ⟨.polynomial 67, [91, 40, 89, 17, 54], ⟨456, true, (206149/1000000)⟩⟩, ⟨.polynomial 68, [18, 79, 84, 14, 43], ⟨236, true, (9867/62500)⟩⟩]
def state55 : List Endpoint := [⟨236, true, (9867/62500)⟩, ⟨456, true, (206149/1000000)⟩, ⟨149, true, (126343/1000000)⟩, ⟨156, true, (433/4000)⟩, ⟨146, true, (169367/1000000)⟩, ⟨158, true, (246171/1000000)⟩, ⟨145, true, (126693/1000000)⟩, ⟨147, true, (35927/250000)⟩] ++ state54
theorem checked55 : replayWithCorners facts clauses state54 steps55 = some state55 := by
  decide +kernel

def steps56 : List Step := [⟨.polynomial 69, [75, 23, 34, 48, 9, 92, 70], ⟨357, true, (57071/500000)⟩⟩, ⟨.polynomial 70, [82, 20, 4, 13, 81, 21, 67], ⟨356, true, (58329/250000)⟩⟩, ⟨.polynomial 71, [95, 20, 45, 98, 49, 87, 68], ⟨68, true, (112241/1000000)⟩⟩, ⟨.polynomial 17, [4, 13, 46, 84, 17, 83, 44], ⟨568, true, (6823/31250)⟩⟩, ⟨.polynomial 20, [29, 79, 22, 12, 55, 41, 64], ⟨257, true, (81423/500000)⟩⟩, ⟨.polynomial 73, [54, 80, 91, 51, 97, 57, 66], ⟨27, true, (207371/1000000)⟩⟩, ⟨.polynomial 21, [18, 11, 31, 15, 51, 20, 47], ⟨258, true, (23509/100000)⟩⟩, ⟨.polynomial 86, [19, 57, 89, 39, 94, 14, 40], ⟨248, true, (141237/1000000)⟩⟩]
def state56 : List Endpoint := [⟨248, true, (141237/1000000)⟩, ⟨258, true, (23509/100000)⟩, ⟨27, true, (207371/1000000)⟩, ⟨257, true, (81423/500000)⟩, ⟨568, true, (6823/31250)⟩, ⟨68, true, (112241/1000000)⟩, ⟨356, true, (58329/250000)⟩, ⟨357, true, (57071/500000)⟩] ++ state55
theorem checked56 : replayWithCorners facts clauses state55 steps56 = some state56 := by
  decide +kernel

def steps57 : List Step := [⟨.polynomial 24, [31, 83, 56, 42, 103, 85, 70], ⟨78, true, (213997/1000000)⟩⟩, ⟨.polynomial 26, [15, 43, 90, 86, 25, 84, 71], ⟨178, true, (34999/200000)⟩⟩, ⟨.polynomial 83, [11, 44, 8, 87, 25, 85, 72], ⟨678, true, (134163/1000000)⟩⟩, ⟨.polynomial 27, [5, 103, 97], ⟨24, true, (393371/1000000)⟩⟩, ⟨.polynomial 88, [25, 103, 54], ⟨25, true, (60551/200000)⟩⟩, ⟨.polynomial 29, [106, 104, 14], ⟨45, true, (392149/1000000)⟩⟩, ⟨.polynomial 30, [107, 104, 18], ⟨14, true, (355367/1000000)⟩⟩, ⟨.polynomial 31, [107, 6, 92], ⟨48, true, (399997/1000000)⟩⟩]
def state57 : List Endpoint := [⟨48, true, (399997/1000000)⟩, ⟨14, true, (355367/1000000)⟩, ⟨45, true, (392149/1000000)⟩, ⟨25, true, (60551/200000)⟩, ⟨24, true, (393371/1000000)⟩, ⟨678, true, (134163/1000000)⟩, ⟨178, true, (34999/200000)⟩, ⟨78, true, (213997/1000000)⟩] ++ state56
theorem checked57 : replayWithCorners facts clauses state56 steps57 = some state57 := by
  decide +kernel

def kept58 : List Endpoint := [⟨48, true, (399997/1000000)⟩, ⟨14, true, (355367/1000000)⟩, ⟨45, true, (392149/1000000)⟩, ⟨25, true, (60551/200000)⟩, ⟨24, true, (393371/1000000)⟩, ⟨678, true, (134163/1000000)⟩, ⟨178, true, (34999/200000)⟩, ⟨248, true, (141237/1000000)⟩, ⟨258, true, (23509/100000)⟩, ⟨27, true, (207371/1000000)⟩, ⟨257, true, (81423/500000)⟩, ⟨568, true, (6823/31250)⟩, ⟨68, true, (112241/1000000)⟩, ⟨356, true, (58329/250000)⟩, ⟨357, true, (57071/500000)⟩, ⟨236, true, (9867/62500)⟩, ⟨456, true, (206149/1000000)⟩, ⟨149, true, (126343/1000000)⟩, ⟨156, true, (433/4000)⟩, ⟨145, true, (126693/1000000)⟩, ⟨147, true, (35927/250000)⟩, ⟨457, true, (50349/500000)⟩, ⟨138, true, (117469/1000000)⟩, ⟨268, true, (30633/200000)⟩, ⟨346, true, (91613/250000)⟩, ⟨129, true, (153987/500000)⟩, ⟨246, true, (358067/1000000)⟩, ⟨17, true, (2971/10000)⟩, ⟨34, true, (209367/500000)⟩, ⟨124, true, (14219/20000)⟩, ⟨125, true, (165401/500000)⟩, ⟨137, true, (50859/200000)⟩, ⟨37, true, (116367/500000)⟩, ⟨267, true, (172067/1000000)⟩, ⟨127, true, (102463/250000)⟩, ⟨26, false, (106957/500000)⟩, ⟨246, false, (597/1000)⟩, ⟨57, false, (597/1000)⟩, ⟨459, false, (249/1000)⟩, ⟨148, false, (189/251)⟩, ⟨458, false, (1298235891/2761000000)⟩, ⟨345, false, (141208199/251000000)⟩, ⟨128, false, (52743206361/63001000000)⟩, ⟨125, false, (52426270669/63001000000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (41580/63001)⟩, ⟨234, false, (41580/63001)⟩, ⟨48, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨34, false, (26266112273/31500500000)⟩, ⟨24, false, (69/100)⟩, ⟨168, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (109791801/251000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨35, true, (2605761437727/5500000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked58 : references state57 [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 22, 23, 24, 26, 27, 31, 33, 35, 37, 39, 41, 42, 45, 46, 47, 48, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113] = some kept58 := by decide +kernel

def steps58 : List Step := [⟨.polynomial 32, [70, 12, 11], ⟨58, true, (423577/1000000)⟩⟩, ⟨.polynomial 33, [16, 65, 60], ⟨123, true, (5373/15625)⟩⟩, ⟨.polynomial 34, [67, 12, 23], ⟨245, true, (5571/15625)⟩⟩, ⟨.polynomial 74, [48, 29, 67], ⟨146, false, (106357/250000)⟩⟩, ⟨.polynomial 39, [68, 27, 57], ⟨128, true, (67833/200000)⟩⟩, ⟨.polynomial 75, [67, 36, 25], ⟨134, true, (491003/1000000)⟩⟩, ⟨.polynomial 84, [63, 62, 11], ⟨468, true, (320163/1000000)⟩⟩, ⟨.polynomial 77, [34, 44], ⟨15, true, (123719/1000000)⟩⟩]
def state58 : List Endpoint := [⟨15, true, (123719/1000000)⟩, ⟨468, true, (320163/1000000)⟩, ⟨134, true, (491003/1000000)⟩, ⟨128, true, (67833/200000)⟩, ⟨146, false, (106357/250000)⟩, ⟨245, true, (5571/15625)⟩, ⟨123, true, (5373/15625)⟩, ⟨58, true, (423577/1000000)⟩] ++ kept58
theorem checked58 : replayWithCorners facts clauses kept58 steps58 = some state58 := by
  decide +kernel

def steps59 : List Step := [⟨.polynomial 43, [34, 54], ⟨256, true, (23311/200000)⟩⟩, ⟨.polynomial 85, [28], ⟨134, false, (873307/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 7, 4,5, false⟩, [62, 75, 81, 19, 12, 7], ⟨457, true, (10091/100000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 7, 4,1, false⟩, [63, 76, 82, 20, 12, 40], ⟨147, true, (3593/25000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 7, 5,1, false⟩, [63, 74, 83, 44, 4, 72, 31], ⟨157, true, (9971/62500)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 0,2, false⟩, [63, 29, 83, 85, 17, 16], ⟨26, true, (3753/40000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,1, false⟩, [61, 73, 78, 29, 43, 8], ⟨146, true, (21171/125000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 2,8, false⟩, [60, 0, 79, 41, 22, 10], ⟨268, true, (76771/500000)⟩⟩]
def state59 : List Endpoint := [⟨268, true, (76771/500000)⟩, ⟨146, true, (21171/125000)⟩, ⟨26, true, (3753/40000)⟩, ⟨157, true, (9971/62500)⟩, ⟨147, true, (3593/25000)⟩, ⟨457, true, (10091/100000)⟩, ⟨134, false, (873307/1000000)⟩, ⟨256, true, (23311/200000)⟩] ++ state58
theorem checked59 : replayWithCorners facts clauses state58 steps59 = some state59 := by
  decide +kernel

def steps60 : List Step := [⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [61, 1, 80, 42, 82, 77, 38], ⟨368, true, (25749/250000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,8, false⟩, [62, 5, 51, 82, 83, 78, 39], ⟨378, true, (23899/250000)⟩⟩, ⟨.barycentric ⟨(2,4,6), 7, 3,1, false⟩, [54, 75, 51, 83, 16, 8, 77], ⟨137, false, (266583/500000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,1, true⟩, [60, 8, 33, 81, 17, 48, 49], ⟨127, true, (205137/500000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,6, true⟩, [61, 9, 34, 82, 35, 46, 11], ⟨267, true, (86483/500000)⟩⟩, ⟨.barycentric ⟨(4,5,8), 7, 0,3, false⟩, [61, 75, 77, 10, 49, 95, 94], ⟨37, true, (232737/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,8), 7, 3,1, true⟩, [62, 76, 78, 11, 16, 82, 44], ⟨137, true, (25463/100000)⟩⟩, ⟨.barycentric ⟨(4,5,8), 7, 3,6, true⟩, [63, 77, 79, 12, 47, 36, 6], ⟨367, true, (180879/1000000)⟩⟩]
def state60 : List Endpoint := [⟨367, true, (180879/1000000)⟩, ⟨137, true, (25463/100000)⟩, ⟨37, true, (232737/1000000)⟩, ⟨267, true, (86483/500000)⟩, ⟨127, true, (205137/500000)⟩, ⟨137, false, (266583/500000)⟩, ⟨378, true, (23899/250000)⟩, ⟨368, true, (25749/250000)⟩] ++ state59
theorem checked60 : replayWithCorners facts clauses state59 steps60 = some state60 := by
  decide +kernel

def steps61 : List Step := [⟨.barycentric ⟨(4,5,8), 7, 1,6, false⟩, [64, 78, 80, 13, 9, 42, 77], ⟨167, true, (1389/12500)⟩⟩, ⟨.polynomial 49, [54, 71], ⟨125, true, (16541/50000)⟩⟩, ⟨.polynomial 0, [83, 1], ⟨124, true, (71097/100000)⟩⟩, ⟨.polynomial 51, [13, 97, 18], ⟨25, true, (15169/50000)⟩⟩, ⟨.polynomial 52, [6, 99, 90], ⟨34, true, (418737/1000000)⟩⟩, ⟨.polynomial 78, [101, 98, 14], ⟨14, true, (44421/125000)⟩⟩, ⟨.polynomial 55, [99, 98, 5], ⟨17, true, (1857/6250)⟩⟩, ⟨.polynomial 79, [96, 41, 20], ⟨245, true, (89189/250000)⟩⟩]
def state61 : List Endpoint := [⟨245, true, (89189/250000)⟩, ⟨17, true, (1857/6250)⟩, ⟨14, true, (44421/125000)⟩, ⟨34, true, (418737/1000000)⟩, ⟨25, true, (15169/50000)⟩, ⟨124, true, (71097/100000)⟩, ⟨125, true, (16541/50000)⟩, ⟨167, true, (1389/12500)⟩] ++ state60
theorem checked61 : replayWithCorners facts clauses state60 steps61 = some state61 := by
  decide +kernel

def kept62 : List Endpoint := [⟨245, true, (89189/250000)⟩, ⟨17, true, (1857/6250)⟩, ⟨14, true, (44421/125000)⟩, ⟨34, true, (418737/1000000)⟩, ⟨25, true, (15169/50000)⟩, ⟨124, true, (71097/100000)⟩, ⟨125, true, (16541/50000)⟩, ⟨367, true, (180879/1000000)⟩, ⟨137, true, (25463/100000)⟩, ⟨37, true, (232737/1000000)⟩, ⟨267, true, (86483/500000)⟩, ⟨127, true, (205137/500000)⟩, ⟨137, false, (266583/500000)⟩, ⟨378, true, (23899/250000)⟩, ⟨268, true, (76771/500000)⟩, ⟨157, true, (9971/62500)⟩, ⟨147, true, (3593/25000)⟩, ⟨457, true, (10091/100000)⟩, ⟨134, false, (873307/1000000)⟩, ⟨256, true, (23311/200000)⟩, ⟨468, true, (320163/1000000)⟩, ⟨146, false, (106357/250000)⟩, ⟨123, true, (5373/15625)⟩, ⟨58, true, (423577/1000000)⟩, ⟨48, true, (399997/1000000)⟩, ⟨45, true, (392149/1000000)⟩, ⟨24, true, (393371/1000000)⟩, ⟨178, true, (34999/200000)⟩, ⟨248, true, (141237/1000000)⟩, ⟨258, true, (23509/100000)⟩, ⟨357, true, (57071/500000)⟩, ⟨149, true, (126343/1000000)⟩, ⟨129, true, (153987/500000)⟩, ⟨26, false, (106957/500000)⟩, ⟨246, false, (597/1000)⟩, ⟨57, false, (597/1000)⟩, ⟨459, false, (249/1000)⟩, ⟨148, false, (189/251)⟩, ⟨458, false, (1298235891/2761000000)⟩, ⟨345, false, (141208199/251000000)⟩, ⟨128, false, (52743206361/63001000000)⟩, ⟨125, false, (52426270669/63001000000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (41580/63001)⟩, ⟨234, false, (41580/63001)⟩, ⟨48, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨34, false, (26266112273/31500500000)⟩, ⟨24, false, (69/100)⟩, ⟨168, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (109791801/251000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨35, true, (2605761437727/5500000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked62 : references state61 [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 12, 13, 14, 16, 19, 20, 21, 22, 23, 25, 28, 30, 31, 32, 34, 36, 38, 39, 40, 46, 49, 57, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108] = some kept62 := by decide +kernel

def steps62 : List Step := [⟨.polynomial 57, [63, 10, 55], ⟨246, true, (179483/500000)⟩⟩, ⟨.polynomial 58, [63, 15, 52], ⟨128, true, (169771/500000)⟩⟩, ⟨.polynomial 60, [62, 10, 18], ⟨134, true, (9827/20000)⟩⟩, ⟨.polynomial 61, [63, 10, 58], ⟨346, true, (366879/1000000)⟩⟩, ⟨.polynomial 80, [21, 58, 56], ⟨458, true, (28691/100000)⟩⟩, ⟨.polynomial 87, [31, 73, 9, 75, 53], ⟨26, true, (93909/1000000)⟩⟩, ⟨.polynomial 1, [9, 74, 78, 76, 54], ⟨36, true, (24059/200000)⟩⟩, ⟨.polynomial 2, [29, 35, 71, 12, 47], ⟨234, true, (4281/31250)⟩⟩]
def state62 : List Endpoint := [⟨234, true, (4281/31250)⟩, ⟨36, true, (24059/200000)⟩, ⟨26, true, (93909/1000000)⟩, ⟨458, true, (28691/100000)⟩, ⟨346, true, (366879/1000000)⟩, ⟨134, true, (9827/20000)⟩, ⟨128, true, (169771/500000)⟩, ⟨246, true, (179483/500000)⟩] ++ kept62
theorem checked62 : replayWithCorners facts clauses kept62 steps62 = some state62 := by
  decide +kernel

def steps63 : List Step := [⟨.polynomial 64, [7, 6, 36, 70, 51], ⟨268, true, (38511/250000)⟩⟩, ⟨.polynomial 4, [31, 68, 73, 6, 55], ⟨138, true, (29423/250000)⟩⟩, ⟨.polynomial 65, [68, 23, 40, 0, 22], ⟨358, true, (12953/125000)⟩⟩, ⟨.polynomial 81, [36, 74, 80, 11, 61], ⟨457, true, (100939/1000000)⟩⟩, ⟨.polynomial 5, [14, 75, 81, 17, 62], ⟨147, true, (143723/1000000)⟩⟩, ⟨.polynomial 82, [13, 44, 18, 69, 55], ⟨145, true, (63431/500000)⟩⟩, ⟨.polynomial 7, [72, 9, 3, 0, 53], ⟨158, true, (61611/250000)⟩⟩, ⟨.polynomial 9, [20, 72, 77, 12, 60], ⟨146, true, (8471/50000)⟩⟩]
def state63 : List Endpoint := [⟨146, true, (8471/50000)⟩, ⟨158, true, (61611/250000)⟩, ⟨145, true, (63431/500000)⟩, ⟨147, true, (143723/1000000)⟩, ⟨457, true, (100939/1000000)⟩, ⟨358, true, (12953/125000)⟩, ⟨138, true, (29423/250000)⟩, ⟨268, true, (38511/250000)⟩] ++ state62
theorem checked63 : replayWithCorners facts clauses state62 steps63 = some state63 := by
  decide +kernel

def steps64 : List Step := [⟨.polynomial 10, [22, 73, 78, 74, 61], ⟨156, true, (108253/1000000)⟩⟩, ⟨.polynomial 66, [22, 70, 49, 3, 58], ⟨149, true, (15801/125000)⟩⟩, ⟨.polynomial 67, [88, 37, 86, 17, 51], ⟨456, true, (103367/500000)⟩⟩, ⟨.polynomial 68, [18, 76, 81, 15, 40], ⟨236, true, (9917/62500)⟩⟩, ⟨.polynomial 69, [72, 23, 33, 45, 9, 89, 67], ⟨357, true, (114301/1000000)⟩⟩, ⟨.polynomial 70, [79, 20, 4, 13, 78, 21, 64], ⟨356, true, (58479/250000)⟩⟩, ⟨.polynomial 71, [92, 20, 42, 95, 46, 84, 65], ⟨68, true, (112439/1000000)⟩⟩, ⟨.polynomial 17, [4, 13, 43, 81, 18, 80, 41], ⟨568, true, (8751/40000)⟩⟩]
def state64 : List Endpoint := [⟨568, true, (8751/40000)⟩, ⟨68, true, (112439/1000000)⟩, ⟨356, true, (58479/250000)⟩, ⟨357, true, (114301/1000000)⟩, ⟨236, true, (9917/62500)⟩, ⟨456, true, (103367/500000)⟩, ⟨149, true, (15801/125000)⟩, ⟨156, true, (108253/1000000)⟩] ++ state63
theorem checked64 : replayWithCorners facts clauses state63 steps64 = some state64 := by
  decide +kernel

def steps65 : List Step := [⟨.polynomial 20, [29, 76, 22, 12, 52, 39, 61], ⟨257, true, (653/4000)⟩⟩, ⟨.polynomial 73, [51, 77, 88, 48, 94, 54, 63], ⟨27, true, (104039/500000)⟩⟩, ⟨.polynomial 21, [18, 11, 31, 15, 48, 21, 44], ⟨258, true, (235993/1000000)⟩⟩, ⟨.polynomial 86, [19, 54, 86, 38, 91, 14, 39], ⟨248, true, (35399/250000)⟩⟩, ⟨.polynomial 24, [31, 80, 53, 41, 100, 82, 67], ⟨78, true, (8567/40000)⟩⟩, ⟨.polynomial 26, [15, 42, 87, 83, 26, 81, 68], ⟨178, true, (17509/100000)⟩⟩, ⟨.polynomial 83, [11, 43, 8, 84, 26, 82, 69], ⟨678, true, (26889/200000)⟩⟩, ⟨.polynomial 27, [5, 100, 94], ⟨24, true, (197039/500000)⟩⟩]
def state65 : List Endpoint := [⟨24, true, (197039/500000)⟩, ⟨678, true, (26889/200000)⟩, ⟨178, true, (17509/100000)⟩, ⟨78, true, (8567/40000)⟩, ⟨248, true, (35399/250000)⟩, ⟨258, true, (235993/1000000)⟩, ⟨27, true, (104039/500000)⟩, ⟨257, true, (653/4000)⟩] ++ state64
theorem checked65 : replayWithCorners facts clauses state64 steps65 = some state65 := by
  decide +kernel

def steps66 : List Step := [⟨.polynomial 88, [26, 100, 51], ⟨25, true, (37933/125000)⟩⟩, ⟨.polynomial 89, [26, 100, 90], ⟨13, true, (61259/200000)⟩⟩, ⟨.polynomial 29, [104, 102, 15], ⟨45, true, (196367/500000)⟩⟩, ⟨.polynomial 30, [105, 102, 19], ⟨14, true, (17771/50000)⟩⟩, ⟨.polynomial 31, [105, 7, 90], ⟨48, true, (16007/40000)⟩⟩, ⟨.polynomial 32, [105, 14, 13], ⟨58, true, (212107/500000)⟩⟩, ⟨.polynomial 33, [18, 100, 95], ⟨123, true, (10771/31250)⟩⟩, ⟨.polynomial 34, [102, 14, 27], ⟨245, true, (357189/1000000)⟩⟩]
def state66 : List Endpoint := [⟨245, true, (357189/1000000)⟩, ⟨123, true, (10771/31250)⟩, ⟨58, true, (212107/500000)⟩, ⟨48, true, (16007/40000)⟩, ⟨14, true, (17771/50000)⟩, ⟨45, true, (196367/500000)⟩, ⟨13, true, (61259/200000)⟩, ⟨25, true, (37933/125000)⟩] ++ state65
theorem checked66 : replayWithCorners facts clauses state65 steps66 = some state66 := by
  decide +kernel

def kept67 : List Endpoint := [⟨245, true, (357189/1000000)⟩, ⟨123, true, (10771/31250)⟩, ⟨58, true, (212107/500000)⟩, ⟨48, true, (16007/40000)⟩, ⟨14, true, (17771/50000)⟩, ⟨45, true, (196367/500000)⟩, ⟨13, true, (61259/200000)⟩, ⟨25, true, (37933/125000)⟩, ⟨24, true, (197039/500000)⟩, ⟨678, true, (26889/200000)⟩, ⟨178, true, (17509/100000)⟩, ⟨248, true, (35399/250000)⟩, ⟨258, true, (235993/1000000)⟩, ⟨27, true, (104039/500000)⟩, ⟨257, true, (653/4000)⟩, ⟨356, true, (58479/250000)⟩, ⟨357, true, (114301/1000000)⟩, ⟨236, true, (9917/62500)⟩, ⟨456, true, (103367/500000)⟩, ⟨149, true, (15801/125000)⟩, ⟨156, true, (108253/1000000)⟩, ⟨146, true, (8471/50000)⟩, ⟨145, true, (63431/500000)⟩, ⟨147, true, (143723/1000000)⟩, ⟨138, true, (29423/250000)⟩, ⟨268, true, (38511/250000)⟩, ⟨346, true, (366879/1000000)⟩, ⟨246, true, (179483/500000)⟩, ⟨17, true, (1857/6250)⟩, ⟨34, true, (418737/1000000)⟩, ⟨124, true, (71097/100000)⟩, ⟨125, true, (16541/50000)⟩, ⟨137, true, (25463/100000)⟩, ⟨37, true, (232737/1000000)⟩, ⟨267, true, (86483/500000)⟩, ⟨127, true, (205137/500000)⟩, ⟨129, true, (153987/500000)⟩, ⟨26, false, (106957/500000)⟩, ⟨246, false, (597/1000)⟩, ⟨57, false, (597/1000)⟩, ⟨459, false, (249/1000)⟩, ⟨148, false, (189/251)⟩, ⟨458, false, (1298235891/2761000000)⟩, ⟨345, false, (141208199/251000000)⟩, ⟨128, false, (52743206361/63001000000)⟩, ⟨125, false, (52426270669/63001000000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (41580/63001)⟩, ⟨234, false, (41580/63001)⟩, ⟨48, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨34, false, (26266112273/31500500000)⟩, ⟨24, false, (69/100)⟩, ⟨168, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (109791801/251000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨35, true, (2605761437727/5500000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked67 : references state66 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 14, 15, 18, 19, 20, 21, 22, 23, 24, 26, 27, 30, 31, 36, 39, 41, 43, 45, 46, 48, 49, 50, 51, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114] = some kept67 := by decide +kernel

def steps67 : List Step := [⟨.polynomial 74, [47, 27, 66], ⟨146, false, (424529/1000000)⟩⟩, ⟨.polynomial 39, [67, 26, 56], ⟨128, true, (85011/250000)⟩⟩, ⟨.polynomial 75, [66, 34, 25], ⟨134, true, (491353/1000000)⟩⟩, ⟨.polynomial 84, [62, 61, 12], ⟨468, true, (64089/200000)⟩⟩, ⟨.polynomial 77, [32, 43], ⟨15, true, (123727/1000000)⟩⟩, ⟨.polynomial 43, [32, 53], ⟨256, true, (7303/62500)⟩⟩, ⟨.polynomial 85, [28], ⟨134, false, (436569/500000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 7, 4,5, false⟩, [61, 74, 80, 20, 12, 7], ⟨457, true, (25269/250000)⟩⟩]
def state67 : List Endpoint := [⟨457, true, (25269/250000)⟩, ⟨134, false, (436569/500000)⟩, ⟨256, true, (7303/62500)⟩, ⟨15, true, (123727/1000000)⟩, ⟨468, true, (64089/200000)⟩, ⟨134, true, (491353/1000000)⟩, ⟨128, true, (85011/250000)⟩, ⟨146, false, (424529/1000000)⟩] ++ kept67
theorem checked67 : replayWithCorners facts clauses kept67 steps67 = some state67 := by
  decide +kernel

def steps68 : List Step := [⟨.barycentric ⟨(0,2,4), 7, 4,1, false⟩, [62, 75, 81, 21, 12, 38], ⟨147, true, (14373/100000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 7, 5,1, false⟩, [62, 73, 82, 42, 4, 71, 31], ⟨157, true, (39897/250000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 0,2, false⟩, [62, 28, 82, 84, 18, 17], ⟨26, true, (1469/15625)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 2,8, false⟩, [58, 32, 77, 38, 22, 9], ⟨268, true, (9643/62500)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [59, 33, 78, 39, 80, 75, 36], ⟨368, true, (12889/125000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,8, false⟩, [60, 4, 48, 80, 81, 76, 37], ⟨378, true, (95619/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,6), 7, 3,1, false⟩, [52, 73, 48, 81, 15, 7, 75], ⟨137, false, (21317/40000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,1, true⟩, [58, 7, 31, 79, 16, 45, 46], ⟨127, true, (25659/62500)⟩⟩]
def state68 : List Endpoint := [⟨127, true, (25659/62500)⟩, ⟨137, false, (21317/40000)⟩, ⟨378, true, (95619/1000000)⟩, ⟨368, true, (12889/125000)⟩, ⟨268, true, (9643/62500)⟩, ⟨26, true, (1469/15625)⟩, ⟨157, true, (39897/250000)⟩, ⟨147, true, (14373/100000)⟩] ++ state67
theorem checked68 : replayWithCorners facts clauses state67 steps68 = some state68 := by
  decide +kernel

def steps69 : List Step := [⟨.barycentric ⟨(3,4,5), 7, 2,6, true⟩, [59, 8, 32, 80, 33, 43, 10], ⟨267, true, (173553/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,8), 7, 0,3, false⟩, [59, 73, 75, 9, 46, 93, 92], ⟨37, true, (116369/500000)⟩⟩, ⟨.barycentric ⟨(4,5,8), 7, 3,1, true⟩, [60, 74, 76, 10, 15, 80, 42], ⟨137, true, (127417/500000)⟩⟩, ⟨.barycentric ⟨(4,5,8), 7, 3,6, true⟩, [61, 75, 77, 11, 45, 34, 6], ⟨367, true, (5661/31250)⟩⟩, ⟨.barycentric ⟨(4,5,8), 7, 1,6, false⟩, [62, 76, 78, 12, 41, 40, 75], ⟨167, true, (111131/1000000)⟩⟩, ⟨.polynomial 49, [51, 69], ⟨125, true, (330829/1000000)⟩⟩, ⟨.polynomial 0, [81, 1], ⟨124, true, (710981/1000000)⟩⟩, ⟨.polynomial 51, [12, 95, 17], ⟨25, true, (37983/125000)⟩⟩]
def state69 : List Endpoint := [⟨25, true, (37983/125000)⟩, ⟨124, true, (710981/1000000)⟩, ⟨125, true, (330829/1000000)⟩, ⟨167, true, (111131/1000000)⟩, ⟨367, true, (5661/31250)⟩, ⟨137, true, (127417/500000)⟩, ⟨37, true, (116369/500000)⟩, ⟨267, true, (173553/1000000)⟩] ++ state68
theorem checked69 : replayWithCorners facts clauses state68 steps69 = some state69 := by
  decide +kernel

def steps70 : List Step := [⟨.polynomial 52, [6, 97, 88], ⟨34, true, (209369/500000)⟩⟩, ⟨.polynomial 79, [92, 39, 17], ⟨245, true, (178663/500000)⟩⟩, ⟨.polynomial 57, [93, 9, 85], ⟨246, true, (359553/1000000)⟩⟩, ⟨.polynomial 58, [93, 15, 82], ⟨128, true, (5317/15625)⟩⟩, ⟨.polynomial 60, [92, 9, 19], ⟨134, true, (122891/250000)⟩⟩, ⟨.polynomial 61, [93, 9, 88], ⟨346, true, (22947/62500)⟩⟩, ⟨.polynomial 80, [22, 88, 86], ⟨458, true, (71769/250000)⟩⟩, ⟨.polynomial 87, [39, 103, 7, 105, 83], ⟨26, true, (9407/100000)⟩⟩]
def state70 : List Endpoint := [⟨26, true, (9407/100000)⟩, ⟨458, true, (71769/250000)⟩, ⟨346, true, (22947/62500)⟩, ⟨134, true, (122891/250000)⟩, ⟨128, true, (5317/15625)⟩, ⟨246, true, (359553/1000000)⟩, ⟨245, true, (178663/500000)⟩, ⟨34, true, (209369/500000)⟩] ++ state69
theorem checked70 : replayWithCorners facts clauses state69 steps70 = some state70 := by
  decide +kernel

def kept71 : List Endpoint := [⟨26, true, (9407/100000)⟩, ⟨458, true, (71769/250000)⟩, ⟨346, true, (22947/62500)⟩, ⟨134, true, (122891/250000)⟩, ⟨128, true, (5317/15625)⟩, ⟨246, true, (359553/1000000)⟩, ⟨245, true, (178663/500000)⟩, ⟨34, true, (209369/500000)⟩, ⟨124, true, (710981/1000000)⟩, ⟨125, true, (330829/1000000)⟩, ⟨137, true, (127417/500000)⟩, ⟨267, true, (173553/1000000)⟩, ⟨127, true, (25659/62500)⟩, ⟨137, false, (21317/40000)⟩, ⟨378, true, (95619/1000000)⟩, ⟨157, true, (39897/250000)⟩, ⟨134, false, (436569/500000)⟩, ⟨256, true, (7303/62500)⟩, ⟨468, true, (64089/200000)⟩, ⟨146, false, (424529/1000000)⟩, ⟨123, true, (10771/31250)⟩, ⟨58, true, (212107/500000)⟩, ⟨48, true, (16007/40000)⟩, ⟨14, true, (17771/50000)⟩, ⟨45, true, (196367/500000)⟩, ⟨13, true, (61259/200000)⟩, ⟨24, true, (197039/500000)⟩, ⟨178, true, (17509/100000)⟩, ⟨248, true, (35399/250000)⟩, ⟨258, true, (235993/1000000)⟩, ⟨357, true, (114301/1000000)⟩, ⟨149, true, (15801/125000)⟩, ⟨129, true, (153987/500000)⟩, ⟨26, false, (106957/500000)⟩, ⟨246, false, (597/1000)⟩, ⟨57, false, (597/1000)⟩, ⟨459, false, (249/1000)⟩, ⟨148, false, (189/251)⟩, ⟨458, false, (1298235891/2761000000)⟩, ⟨345, false, (141208199/251000000)⟩, ⟨128, false, (52743206361/63001000000)⟩, ⟨125, false, (52426270669/63001000000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (41580/63001)⟩, ⟨234, false, (41580/63001)⟩, ⟨48, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨168, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (109791801/251000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (2605761437727/5500000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked71 : references state70 [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 13, 15, 16, 17, 18, 22, 25, 26, 28, 31, 33, 34, 35, 36, 37, 38, 40, 42, 43, 44, 48, 51, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 108, 109, 110] = some kept71 := by decide +kernel

def steps71 : List Step := [⟨.polynomial 2, [20, 28, 63, 8, 40], ⟨234, true, (34319/250000)⟩⟩, ⟨.polynomial 4, [21, 59, 64, 4, 47], ⟨138, true, (23567/200000)⟩⟩, ⟨.polynomial 65, [59, 16, 32, 0, 15], ⟨358, true, (20751/200000)⟩⟩, ⟨.polynomial 81, [27, 65, 71, 9, 52], ⟨457, true, (20219/200000)⟩⟩, ⟨.polynomial 5, [27, 66, 72, 12, 53], ⟨147, true, (35933/250000)⟩⟩, ⟨.polynomial 82, [11, 36, 13, 60, 47], ⟨145, true, (126971/1000000)⟩⟩, ⟨.polynomial 7, [63, 7, 3, 0, 45], ⟨158, true, (246623/1000000)⟩⟩, ⟨.polynomial 9, [15, 63, 68, 10, 52], ⟨146, true, (42363/250000)⟩⟩]
def state71 : List Endpoint := [⟨146, true, (42363/250000)⟩, ⟨158, true, (246623/1000000)⟩, ⟨145, true, (126971/1000000)⟩, ⟨147, true, (35933/250000)⟩, ⟨457, true, (20219/200000)⟩, ⟨358, true, (20751/200000)⟩, ⟨138, true, (23567/200000)⟩, ⟨234, true, (34319/250000)⟩] ++ kept71
theorem checked71 : replayWithCorners facts clauses kept71 steps71 = some state71 := by
  decide +kernel

def steps72 : List Step := [⟨.polynomial 10, [17, 64, 69, 65, 53], ⟨156, true, (54127/500000)⟩⟩, ⟨.polynomial 66, [17, 61, 41, 3, 50], ⟨149, true, (126449/1000000)⟩⟩, ⟨.polynomial 67, [79, 27, 77, 15, 43], ⟨456, true, (207117/1000000)⟩⟩, ⟨.polynomial 68, [16, 67, 72, 13, 30], ⟨236, true, (39799/250000)⟩⟩, ⟨.polynomial 69, [63, 19, 26, 36, 9, 80, 59], ⟨357, true, (114403/1000000)⟩⟩, ⟨.polynomial 70, [70, 18, 4, 12, 69, 19, 56], ⟨356, true, (3661/15625)⟩⟩, ⟨.polynomial 71, [83, 18, 32, 85, 36, 75, 57], ⟨68, true, (112567/1000000)⟩⟩, ⟨.polynomial 17, [4, 13, 33, 72, 16, 71, 31], ⟨568, true, (109531/500000)⟩⟩]
def state72 : List Endpoint := [⟨568, true, (109531/500000)⟩, ⟨68, true, (112567/1000000)⟩, ⟨356, true, (3661/15625)⟩, ⟨357, true, (114403/1000000)⟩, ⟨236, true, (39799/250000)⟩, ⟨456, true, (207117/1000000)⟩, ⟨149, true, (126449/1000000)⟩, ⟨156, true, (54127/500000)⟩] ++ state71
theorem checked72 : replayWithCorners facts clauses state71 steps72 = some state72 := by
  decide +kernel

def steps73 : List Step := [⟨.polynomial 20, [24, 67, 20, 12, 44, 31, 53], ⟨257, true, (40877/250000)⟩⟩, ⟨.polynomial 73, [43, 68, 79, 38, 85, 46, 55], ⟨27, true, (104261/500000)⟩⟩, ⟨.polynomial 21, [17, 11, 26, 15, 38, 19, 34], ⟨258, true, (236583/1000000)⟩⟩, ⟨.polynomial 86, [18, 46, 77, 31, 82, 14, 32], ⟨248, true, (141827/1000000)⟩⟩, ⟨.polynomial 27, [2, 88, 82], ⟨24, true, (197261/500000)⟩⟩, ⟨.polynomial 88, [21, 88, 38], ⟨25, true, (151959/500000)⟩⟩, ⟨.polynomial 29, [91, 89, 11], ⟨45, true, (393117/1000000)⟩⟩, ⟨.polynomial 30, [92, 89, 15], ⟨14, true, (88863/250000)⟩⟩]
def state73 : List Endpoint := [⟨14, true, (88863/250000)⟩, ⟨45, true, (393117/1000000)⟩, ⟨25, true, (151959/500000)⟩, ⟨24, true, (197261/500000)⟩, ⟨248, true, (141827/1000000)⟩, ⟨258, true, (236583/1000000)⟩, ⟨27, true, (104261/500000)⟩, ⟨257, true, (40877/250000)⟩] ++ state72
theorem checked73 : replayWithCorners facts clauses state72 steps73 = some state73 := by
  decide +kernel

def steps74 : List Step := [⟨.polynomial 32, [91, 9, 8], ⟨58, true, (424629/1000000)⟩⟩, ⟨.polynomial 33, [13, 86, 81], ⟨123, true, (86299/250000)⟩⟩, ⟨.polynomial 34, [88, 9, 22], ⟨245, true, (357603/1000000)⟩⟩, ⟨.polynomial 74, [70, 32, 88], ⟨146, false, (211971/500000)⟩⟩, ⟨.polynomial 75, [87, 38, 23], ⟨134, true, (245783/500000)⟩⟩, ⟨.polynomial 43, [34, 73], ⟨256, true, (117039/1000000)⟩⟩, ⟨.polynomial 85, [24], ⟨134, false, (873029/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 7, 4,5, false⟩, [80, 93, 99, 13, 8, 4], ⟨457, true, (1581/15625)⟩⟩]
def state74 : List Endpoint := [⟨457, true, (1581/15625)⟩, ⟨134, false, (873029/1000000)⟩, ⟨256, true, (117039/1000000)⟩, ⟨134, true, (245783/500000)⟩, ⟨146, false, (211971/500000)⟩, ⟨245, true, (357603/1000000)⟩, ⟨123, true, (86299/250000)⟩, ⟨58, true, (424629/1000000)⟩] ++ state73
theorem checked74 : replayWithCorners facts clauses state73 steps74 = some state74 := by
  decide +kernel

def kept75 : List Endpoint := [⟨457, true, (1581/15625)⟩, ⟨134, false, (873029/1000000)⟩, ⟨256, true, (117039/1000000)⟩, ⟨134, true, (245783/500000)⟩, ⟨146, false, (211971/500000)⟩, ⟨123, true, (86299/250000)⟩, ⟨58, true, (424629/1000000)⟩, ⟨14, true, (88863/250000)⟩, ⟨45, true, (393117/1000000)⟩, ⟨25, true, (151959/500000)⟩, ⟨24, true, (197261/500000)⟩, ⟨248, true, (141827/1000000)⟩, ⟨258, true, (236583/1000000)⟩, ⟨27, true, (104261/500000)⟩, ⟨257, true, (40877/250000)⟩, ⟨356, true, (3661/15625)⟩, ⟨357, true, (114403/1000000)⟩, ⟨236, true, (39799/250000)⟩, ⟨456, true, (207117/1000000)⟩, ⟨149, true, (126449/1000000)⟩, ⟨156, true, (54127/500000)⟩, ⟨146, true, (42363/250000)⟩, ⟨138, true, (23567/200000)⟩, ⟨346, true, (22947/62500)⟩, ⟨246, true, (359553/1000000)⟩, ⟨34, true, (209369/500000)⟩, ⟨124, true, (710981/1000000)⟩, ⟨267, true, (173553/1000000)⟩, ⟨127, true, (25659/62500)⟩, ⟨13, true, (61259/200000)⟩, ⟨129, true, (153987/500000)⟩, ⟨246, false, (597/1000)⟩, ⟨57, false, (597/1000)⟩, ⟨459, false, (249/1000)⟩, ⟨148, false, (189/251)⟩, ⟨458, false, (1298235891/2761000000)⟩, ⟨345, false, (141208199/251000000)⟩, ⟨128, false, (52743206361/63001000000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (41580/63001)⟩, ⟨234, false, (41580/63001)⟩, ⟨48, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨168, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (109791801/251000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (2605761437727/5500000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked75 : references state74 [0, 1, 2, 3, 4, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 18, 19, 20, 21, 22, 23, 24, 30, 34, 37, 39, 40, 43, 44, 57, 64, 66, 67, 68, 69, 70, 71, 72, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104] = some kept75 := by decide +kernel

def steps75 : List Step := [⟨.barycentric ⟨(0,2,4), 7, 4,1, false⟩, [45, 58, 64, 13, 7, 26], ⟨147, true, (17967/125000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 0,2, false⟩, [45, 19, 64, 66, 11, 10], ⟨26, true, (94137/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [41, 23, 59, 26, 61, 56, 24], ⟨368, true, (103187/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,8, false⟩, [42, 2, 31, 61, 62, 57, 25], ⟨378, true, (19127/200000)⟩⟩, ⟨.barycentric ⟨(2,4,6), 7, 3,1, false⟩, [35, 54, 31, 62, 9, 5, 56], ⟨137, false, (532769/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,6, true⟩, [41, 5, 21, 60, 22, 29, 7], ⟨267, true, (173937/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,8), 7, 3,1, true⟩, [41, 53, 55, 6, 9, 59, 28], ⟨137, true, (127481/500000)⟩⟩, ⟨.barycentric ⟨(4,5,8), 7, 3,6, true⟩, [42, 54, 56, 7, 30, 22, 4], ⟨367, true, (11333/62500)⟩⟩]
def state75 : List Endpoint := [⟨367, true, (11333/62500)⟩, ⟨137, true, (127481/500000)⟩, ⟨267, true, (173937/1000000)⟩, ⟨137, false, (532769/1000000)⟩, ⟨378, true, (19127/200000)⟩, ⟨368, true, (103187/1000000)⟩, ⟨26, true, (94137/1000000)⟩, ⟨147, true, (17967/125000)⟩] ++ kept75
theorem checked75 : replayWithCorners facts clauses kept75 steps75 = some state75 := by
  decide +kernel

def steps76 : List Step := [⟨.barycentric ⟨(4,5,8), 7, 1,6, false⟩, [43, 55, 57, 8, 29, 28, 54], ⟨167, true, (55569/500000)⟩⟩, ⟨.polynomial 0, [59, 0], ⟨124, true, (177747/250000)⟩⟩, ⟨.polynomial 51, [8, 73, 12], ⟨25, true, (19011/62500)⟩⟩, ⟨.polynomial 55, [73, 72, 2], ⟨17, true, (148569/500000)⟩⟩, ⟨.polynomial 79, [70, 26, 12], ⟨245, true, (89423/250000)⟩⟩, ⟨.polynomial 57, [71, 7, 63], ⟨246, true, (359937/1000000)⟩⟩, ⟨.polynomial 60, [69, 7, 13], ⟨134, true, (245849/500000)⟩⟩, ⟨.polynomial 61, [70, 7, 65], ⟨346, true, (11479/31250)⟩⟩]
def state76 : List Endpoint := [⟨346, true, (11479/31250)⟩, ⟨134, true, (245849/500000)⟩, ⟨246, true, (359937/1000000)⟩, ⟨245, true, (89423/250000)⟩, ⟨17, true, (148569/500000)⟩, ⟨25, true, (19011/62500)⟩, ⟨124, true, (177747/250000)⟩, ⟨167, true, (55569/500000)⟩] ++ state75
theorem checked76 : replayWithCorners facts clauses state75 steps76 = some state76 := by
  decide +kernel

def steps77 : List Step := [⟨.polynomial 87, [26, 79, 5, 81, 60], ⟨26, true, (23543/250000)⟩⟩, ⟨.polynomial 2, [22, 28, 76, 7, 54], ⟨234, true, (137461/1000000)⟩⟩, ⟨.polynomial 4, [23, 72, 77, 3, 60], ⟨138, true, (117927/1000000)⟩⟩, ⟨.polynomial 65, [72, 15, 35, 0, 14], ⟨358, true, (103841/1000000)⟩⟩, ⟨.polynomial 81, [28, 78, 84, 7, 65], ⟨457, true, (20239/200000)⟩⟩, ⟨.polynomial 5, [28, 79, 85, 11, 66], ⟨147, true, (143737/1000000)⟩⟩, ⟨.polynomial 82, [9, 41, 12, 73, 60], ⟨145, true, (63521/500000)⟩⟩, ⟨.polynomial 9, [13, 75, 80, 8, 64], ⟨146, true, (2648/15625)⟩⟩]
def state77 : List Endpoint := [⟨146, true, (2648/15625)⟩, ⟨145, true, (63521/500000)⟩, ⟨147, true, (143737/1000000)⟩, ⟨457, true, (20239/200000)⟩, ⟨358, true, (103841/1000000)⟩, ⟨138, true, (117927/1000000)⟩, ⟨234, true, (137461/1000000)⟩, ⟨26, true, (23543/250000)⟩] ++ state76
theorem checked77 : replayWithCorners facts clauses state76 steps77 = some state77 := by
  decide +kernel

def kept78 : List Endpoint := [⟨146, true, (2648/15625)⟩, ⟨145, true, (63521/500000)⟩, ⟨147, true, (143737/1000000)⟩, ⟨457, true, (20239/200000)⟩, ⟨358, true, (103841/1000000)⟩, ⟨234, true, (137461/1000000)⟩, ⟨26, true, (23543/250000)⟩, ⟨346, true, (11479/31250)⟩, ⟨134, true, (245849/500000)⟩, ⟨246, true, (359937/1000000)⟩, ⟨17, true, (148569/500000)⟩, ⟨124, true, (177747/250000)⟩, ⟨137, true, (127481/500000)⟩, ⟨378, true, (19127/200000)⟩, ⟨146, false, (211971/500000)⟩, ⟨58, true, (424629/1000000)⟩, ⟨45, true, (393117/1000000)⟩, ⟨24, true, (197261/500000)⟩, ⟨258, true, (236583/1000000)⟩, ⟨34, true, (209369/500000)⟩, ⟨13, true, (61259/200000)⟩, ⟨129, true, (153987/500000)⟩, ⟨57, false, (597/1000)⟩, ⟨459, false, (249/1000)⟩, ⟨148, false, (189/251)⟩, ⟨458, false, (1298235891/2761000000)⟩, ⟨345, false, (141208199/251000000)⟩, ⟨245, false, (69/100)⟩, ⟨48, false, (189/251)⟩, ⟨24, false, (69/100)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (109791801/251000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (2605761437727/5500000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked78 : references state77 [0, 1, 2, 3, 4, 6, 7, 8, 9, 10, 12, 14, 17, 20, 28, 30, 32, 34, 36, 49, 53, 54, 56, 57, 58, 59, 60, 64, 67, 69, 71, 72, 73, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 88, 89, 90, 91, 92] = some kept78 := by decide +kernel

def steps78 : List Step := [⟨.polynomial 68, [9, 33, 38, 7, 14], ⟨236, true, (159539/1000000)⟩⟩, ⟨.polynomial 69, [31, 20, 14, 17, 5, 45, 29], ⟨357, true, (114471/1000000)⟩⟩, ⟨.polynomial 73, [19, 32, 41, 17, 46, 20, 27], ⟨27, true, (208809/1000000)⟩⟩, ⟨.polynomial 24, [22, 33, 19, 16, 49, 35, 29], ⟨78, true, (214367/1000000)⟩⟩, ⟨.polynomial 26, [5, 17, 38, 36, 12, 34, 30], ⟨178, true, (175187/1000000)⟩⟩, ⟨.polynomial 27, [2, 49, 44], ⟨24, true, (394809/1000000)⟩⟩, ⟨.polynomial 90, [12, 47, 43], ⟨29, true, (70043/250000)⟩⟩, ⟨.polynomial 30, [52, 50, 7], ⟨14, true, (22217/62500)⟩⟩]
def state78 : List Endpoint := [⟨14, true, (22217/62500)⟩, ⟨29, true, (70043/250000)⟩, ⟨24, true, (394809/1000000)⟩, ⟨178, true, (175187/1000000)⟩, ⟨78, true, (214367/1000000)⟩, ⟨27, true, (208809/1000000)⟩, ⟨357, true, (114471/1000000)⟩, ⟨236, true, (159539/1000000)⟩] ++ kept78
theorem checked78 : replayWithCorners facts clauses kept78 steps78 = some state78 := by
  decide +kernel

def steps79 : List Step := [⟨.polynomial 31, [52, 4, 40], ⟨48, true, (400367/1000000)⟩⟩, ⟨.polynomial 33, [8, 47, 42], ⟨123, true, (345539/1000000)⟩⟩, ⟨.polynomial 91, [46, 8, 13], ⟨345, true, (154333/500000)⟩⟩, ⟨.polynomial 75, [47, 23, 13], ⟨134, true, (491699/1000000)⟩⟩, ⟨.polynomial 92, [15, 44, 42], ⟨458, true, (57439/200000)⟩⟩, ⟨.polynomial 77, [23, 35], ⟨15, true, (61867/500000)⟩⟩, ⟨.polynomial 43, [23, 41], ⟨256, true, (29291/250000)⟩⟩, ⟨.polynomial 85, [3], ⟨145, false, (508301/1000000)⟩⟩]
def state79 : List Endpoint := [⟨145, false, (508301/1000000)⟩, ⟨256, true, (29291/250000)⟩, ⟨15, true, (61867/500000)⟩, ⟨458, true, (57439/200000)⟩, ⟨134, true, (491699/1000000)⟩, ⟨345, true, (154333/500000)⟩, ⟨123, true, (345539/1000000)⟩, ⟨48, true, (400367/1000000)⟩] ++ state78
theorem checked79 : replayWithCorners facts clauses state78 steps79 = some state79 := by
  decide +kernel

def steps80 : List Step := [⟨.polynomial 93, [5], ⟨135, false, (345667/500000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 7, 4,1, false⟩, [46, 56, 61, 14, 9, 28], ⟨147, true, (7187/50000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 2,3, false⟩, [42, 13, 50, 0, 23, 8, 58], ⟨237, true, (67267/500000)⟩⟩]
def state80 : List Endpoint := [⟨237, true, (67267/500000)⟩, ⟨147, true, (7187/50000)⟩, ⟨135, false, (345667/500000)⟩] ++ state79
theorem checked80 : replayWithCorners facts clauses state79 steps80 = some state80 := by
  decide +kernel

def factor0 : Polynomial := [(1,[2, 5]), (-1,[0, 2]), ((-61259/200000),[])]
def factor1 : Polynomial := [(-1,[11]), (1,[0]), (1,[3, 10]), (-1,[0, 10]), ((-400367/1000000),[])]
def factor2 : Polynomial := [(1,[5]), (-1,[0]), ((-22217/62500),[])]
def factor3 : Polynomial := [(1,[2, 5]), (-1,[1, 5]), ((-345539/1000000),[])]
def factor4 : Polynomial := [(1,[5]), (-1,[1, 5]), (1,[1, 3]), ((-177747/250000),[])]
def factor5 : Polynomial := [(1,[1, 13]), (1,[5, 12]), (-1,[1, 5]), ((-153987/500000),[])]
def factor6 : Polynomial := [((345667/500000),[]), (-1,[2]), (-1,[3, 4]), (1,[2, 3])]
def factor7 : Polynomial := [(-1,[4, 5]), (1,[2, 5]), (-1,[2]), ((345667/500000),[])]
def factor8 : Polynomial := [(1,[4, 11]), (-1,[3, 4]), (-1,[11]), (-1,[10]), ((142561/200000),[]), (1,[3, 10])]
def factor9 : Polynomial := [(1,[4, 13]), (1,[5, 12]), (-1,[4, 5]), (-1,[12]), ((-93/1000),[])]
def factor10 : Polynomial := [(1,[5, 6]), (-1,[0, 6]), ((-93/1000),[])]
def factor11 : Polynomial := [(-1,[2, 7]), (-1,[5, 6]), (1,[2, 5]), ((-93/1000),[])]
def factor12 : Polynomial := [(1,[2, 9]), (-1,[1, 9]), ((-67267/500000),[])]
def factor13 : Polynomial := [(1,[5, 8]), (-1,[0, 8]), ((-148569/500000),[])]
def factor14 : Polynomial := [(-1,[9]), (-1,[5, 8]), (1,[5]), (1,[3, 8]), ((-7187/50000),[])]
def factor15 : Polynomial := [(-1,[8, 11]), (1,[0, 8]), (1,[9, 10]), (-1,[0, 10]), ((-214367/1000000),[])]
def factor16 : Polynomial := [(-1,[6, 9]), (1,[0, 6]), (1,[7, 8]), (-1,[0, 8]), ((-93/1000),[])]
def factor17 : Polynomial := [(1,[7]), (-1,[0]), (-1,[3, 6]), (1,[0, 6]), ((-93/1000),[])]
def factor18 : Polynomial := [(1,[4, 7]), (-1,[1, 7]), (-1,[6]), (1,[1]), ((-29291/250000),[])]
def factor19 : Polynomial := [(1,[1, 7]), (1,[5, 6]), (-1,[1, 5]), ((-93/1000),[])]
def factor20 : Polynomial := [(-1,[6, 13]), (1,[1, 13]), (1,[7, 12]), (-1,[1, 7]), ((-93/1000),[])]
def factor21 : Polynomial := [(-1,[4, 9]), (1,[2, 9]), (1,[8]), (-1,[2]), ((-114471/1000000),[])]
def factor22 : Polynomial := [(-1,[8, 11]), (1,[8]), (1,[4, 11]), (1,[9, 10]), (-1,[4, 9]), (-1,[10]), ((-93/1000),[])]
def factor23 : Polynomial := [(1,[5]),(-1,[3])]
def factor24 : Polynomial := [(1,[4, 13]), (-1,[0, 4]), ((-93/250),[])]
def factor25 : Polynomial := [(1,[13]), ((-211/250),[])]
def factor26 : Polynomial := [(1,[3]), (-1,[11]), (-1,[2, 3]), (1,[2, 11]), ((-93/1000),[])]
def factor27 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor28 : Polynomial := [(1,[4]),(-1,[3])]
def factor29 : Polynomial := [(1,[3]),(-1,[3,1]),(-93/250,[])]
namespace CoordinateRelation30
def rel : Relation := Relation.quad (0,2,3,1) [6] false
end CoordinateRelation30
def factor30 : Polynomial := [(-1,[0, 1]), (1,[2, 5]), ((-449/1000),[])]
namespace CoordinateRelation31
def rel : Relation := Relation.quad (0,2,4,6) [7] false
end CoordinateRelation31
def factor31 : Polynomial := [(1,[1, 3]), (-1,[0, 1]), (1,[7]), (-1,[3, 6]), (1,[0, 6]), ((-449/1000),[])]
namespace CoordinateRelation32
def rel : Relation := Relation.quad (3,8,4,5) [7] false
end CoordinateRelation32
def factor32 : Polynomial := [((551/1000),[]), (-1,[2]), (-1,[3, 4]), (-1,[11]), (1,[2, 11]), (1,[3, 10])]
namespace CoordinateRelation33
def terms : SignedPoly := earSupportTerms (5,1,0,7,4) true (144408289/100000000)
end CoordinateRelation33
def factor33 : Polynomial := [((-93578189/100000000),[4, 9]), ((93578189/100000000),[3, 4]), ((-508301/1000000),[9]), ((93578189/100000000),[8]), ((-93578189/100000000),[]), ((508301/1000000),[3, 8]), ((144408289/100000000),[5]), ((-144408289/100000000),[5, 8])]
def factor34 : Polynomial := [(-1,[0, 1]), (1,[0, 2]), ((-93/1000),[])]
def factor35 : Polynomial := [(1,[1, 3]), (-1,[0, 1]), (1,[0]), ((-394809/1000000),[])]
def factor36 : Polynomial := [(1,[1, 13]), (-1,[0, 1]), (1,[0, 12]), ((-70043/250000),[])]
def factor37 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor38 : Polynomial := [(1,[2, 11]), (-1,[1, 11]), ((-93/1000),[])]
def factor39 : Polynomial := [(-1,[11]), (1,[2, 11]), (1,[3, 10]), (-1,[2, 3]), ((-93/1000),[])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13, factor14, factor15, factor16, factor17, factor18, factor19, factor20, factor21, factor22, factor23, factor24, factor25, factor26, factor27, factor28, factor29, factor30, factor31, factor32, factor33, factor34, factor35, factor36, factor37, factor38, factor39]
theorem coordinateFactors_hold (p : MixedPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state80, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
  · have he := hb (⟨13, true, (61259/200000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,1) true hs (by decide) (by decide +kernel)
    change (((61259/200000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,1)) at he
    rw [← hsg] at he
    unfold factor0
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨48, true, (400367/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,8) false hs (by decide) (by decide +kernel)
    change (((400367/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,8)) at he
    rw [← hsg] at he
    unfold factor1
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨14, true, (22217/62500)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,1) true hs (by decide) (by decide +kernel)
    change (((22217/62500):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,1)) at he
    rw [← hsg] at he
    unfold factor2
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨123, true, (345539/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,1) true hs (by decide) (by decide +kernel)
    change (((345539/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,1)) at he
    rw [← hsg] at he
    unfold factor3
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨124, true, (177747/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,1) true hs (by decide) (by decide +kernel)
    change (((177747/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,1)) at he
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
  · have he := hb (⟨345, true, (154333/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,5) true hs (by decide) (by decide +kernel)
    change (((154333/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,5)) at he
    rw [← hsg] at he
    unfold factor6
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨135, false, (345667/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,5,1) true hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (3,5,1)) ≤ (((345667/500000):ℚ):ℝ) at he
    rw [← hsg] at he
    unfold factor7
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨458, true, (57439/200000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,5,8) true hs (by decide) (by decide +kernel)
    change (((57439/200000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,5,8)) at he
    rw [← hsg] at he
    unfold factor8
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨159, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,1,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,1,9)) at he
    rw [← hsg] at he
    unfold factor9
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨16, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,6) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,6)) at he
    rw [← hsg] at he
    unfold factor10
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨136, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,1,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,1,6)) at he
    rw [← hsg] at he
    unfold factor11
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨237, true, (67267/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,7) true hs (by decide) (by decide +kernel)
    change (((67267/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,7)) at he
    rw [← hsg] at he
    unfold factor12
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨17, true, (148569/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,7) false hs (by decide) (by decide +kernel)
    change (((148569/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,7)) at he
    rw [← hsg] at he
    unfold factor13
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨147, true, (7187/50000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,7) true hs (by decide) (by decide +kernel)
    change (((7187/50000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,7)) at he
    rw [← hsg] at he
    unfold factor14
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨78, true, (214367/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,7,8) false hs (by decide) (by decide +kernel)
    change (((214367/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,7,8)) at he
    rw [← hsg] at he
    unfold factor15
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨67, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,6,7) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,6,7)) at he
    rw [← hsg] at he
    unfold factor16
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨46, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,6)) at he
    rw [← hsg] at he
    unfold factor17
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨256, true, (29291/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,5,6) true hs (by decide) (by decide +kernel)
    change (((29291/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,5,6)) at he
    rw [← hsg] at he
    unfold factor18
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨126, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,1,6) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,1,6)) at he
    rw [← hsg] at he
    unfold factor19
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨269, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,6,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,6,9)) at he
    rw [← hsg] at he
    unfold factor20
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨357, true, (114471/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,5,7) false hs (by decide) (by decide +kernel)
    change (((114471/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,5,7)) at he
    rw [← hsg] at he
    unfold factor21
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨578, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,7,8) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,7,8)) at he
    rw [← hsg] at he
    unfold factor22
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.1
    unfold factor23
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.depth_factors.2
    have hExtra := mul_nonneg (sub_nonneg.mpr (p.square 3).2.2.2) (p.square 3).1
    change 0 ≤ (1-(X 3).2)*(X 3).1 at hExtra
    unfold factor24
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical] at he ⊢
    nlinarith only [he,hExtra]
  · have he := p.radial_depth.2
    have hu := hb (⟨459, false, (249/1000)⟩) (by decide +kernel)
    change areaVars W (areaIndex (4,5,9)) ≤ (((249/1000):ℚ):ℝ) at hu
    rw [← signed_areaVars_index (4,5,9) true hs (by decide) (by decide +kernel)] at hu
    have hl := hb (⟨159, true, (93/1000)⟩) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,9,1)) at hl
    rw [← signed_areaVars_index (5,9,1) true hs (by decide) (by decide +kernel)] at hl
    unfold factor25
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he hu hl ⊢
    nlinarith only [he,hu,hl]
  · have he := p.projected_budgets.2.t4
    unfold factor26
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t1
    unfold factor27
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.contact_order
    unfold factor28
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.simple_cap_costs.1
    unfold factor29
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    nlinarith only [he]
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
  · have hr := quad_cost_clause p.domain hs (0,2,4,6) [7] false (by decide +kernel)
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
  · have hr := quad_cost_clause p.domain hs (3,8,4,5) [7] false (by decide +kernel)
    change Clause.Holds (areaVars W) [(CoordinateRelation32.rel.index facts true).getD []] at hr
    have hel : (CoordinateRelation32.rel.index facts true).getD [] = (CoordinateRelation32.rel.terms.index facts).getD [] := by decide +kernel
    rw [hel] at hr
    have hrel := nonneg_of_index_clause (p := CoordinateRelation32.rel.terms) hs (by decide +kernel) hr
    unfold factor32
    norm_num [CoordinateRelation32.rel,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]
  · have hr := ear_support_clause hs 5 1 0 7 4 true (3517/10000) (5451/10000) (3049/10000) (144408289/100000000)
      (by decide +kernel) (by norm_num)
      (square_floor hs (5,1,0) true (3517/10000) (61867/500000) (by decide) (by decide +kernel) (by norm_num) (hb (⟨15, true, (61867/500000)⟩) (by decide +kernel)))
      (square_floor hs (1,0,7) true (5451/10000) (148569/500000) (by decide) (by decide +kernel) (by norm_num) (hb (⟨17, true, (148569/500000)⟩) (by decide +kernel)))
      (square_floor hs (0,7,4) true (3049/10000) (93/1000) (by decide) (by decide +kernel) (by norm_num) (hb (⟨47, true, (93/1000)⟩) (by decide +kernel))) (by decide +kernel)
    have hrel := nonneg_of_index_clause (p := CoordinateRelation33.terms) hs (by decide +kernel) hr
    have hU := hb (⟨145, false, (508301/1000000)⟩) (by decide +kernel)
    have hX := signed_areaVars_index (4,5,1) true hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (4,5,1)) ≤ (((508301/1000000):ℚ):ℝ) at hU
    rw [← hX] at hU
    have hY : OrientHolds true (Bracket.eval W (4,5,7)) :=
      Bracket.read_sound (b := (4,5,7)) (sg := true) hs (by decide +kernel)
    have hy : 0 ≤ sgArea true (Bracket.eval W (4,5,7)) := by
      rw [sgArea_eq_abs hY]; exact abs_nonneg _
    have hM := mul_le_mul_of_nonneg_right hU hy
    unfold factor33
    norm_num [CoordinateRelation33.terms,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel hM ⊢
    nlinarith only [hrel,hM]
  · have he := hb (⟨23, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,3) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,3)) at he
    rw [← hsg] at he
    unfold factor34
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨24, true, (394809/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,4) true hs (by decide) (by decide +kernel)
    change (((394809/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,4)) at he
    rw [← hsg] at he
    unfold factor35
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨29, true, (70043/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,9) true hs (by decide) (by decide +kernel)
    change (((70043/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,9)) at he
    rw [← hsg] at he
    unfold factor36
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨12, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,1) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,1)) at he
    rw [← hsg] at he
    unfold factor37
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨238, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,8) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,8)) at he
    rw [← hsg] at he
    unfold factor38
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨348, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,8) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,8)) at he
    rw [← hsg] at he
    unfold factor39
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]

def terminalBox : Box := [((713/4000),(442667/1000000)), ((146437/1000000),(106623/250000)), ((572521/1000000),(826341/1000000)), ((133791/250000),(83433/125000)), ((16329/31250),(23607/40000)), ((359227/500000),(813333/1000000)), ((1451/10000),(95651/250000)), ((8973/31250),(36383/62500)), ((617643/1000000),(220/251)), ((21117/62500),(131301/200000)), ((796351/1000000),(226323/250000)), ((131933/1000000),(41561/200000)), ((261529/1000000),(457617/1000000)), ((211/250),1)]

def box0 : Box := [((31/251),(521023/1000000)), ((31/251),(241133/500000)), ((529671/1000000),(220/251)), ((16329/31250),(220/251)), ((23343/55000),(419529/500000)), ((27841/50000),(220/251)), ((31/251),(6459/12500)), ((25367/100000),(161721/250000)), ((370523/1000000),(220/251)), ((9669/62500),(736399/1000000)), ((702049/1000000),1), ((31/251),(14879/31250)), ((42313/250000),(31657/55000)), ((702049/1000000),1)]
def cutGroup0 : List Cut := [⟨0,0,false,(1647/3125)⟩, ⟨1,3,true,(16329/31250)⟩, ⟨1,11,false,(14879/31250)⟩, ⟨2,0,false,(521023/1000000)⟩, ⟨3,1,false,(241133/500000)⟩, ⟨4,5,true,(27841/50000)⟩, ⟨5,12,true,(42313/250000)⟩, ⟨6,4,false,(419529/500000)⟩]
theorem cutCheck0 : refineBox coordinateFactors BoundsRmpppm.Stage1.terminalBox cutGroup0 = some box0 := by
  decide +kernel

def box1 : Box := [((31/251),(521023/1000000)), ((31/251),(241133/500000)), ((529671/1000000),(220/251)), ((16329/31250),(220/251)), ((23343/55000),(83433/125000)), ((27841/50000),(813333/1000000)), ((4213/31250),(488781/1000000)), ((25367/100000),(161721/250000)), ((370523/1000000),(220/251)), ((9669/62500),(736399/1000000)), ((702049/1000000),1), ((31/251),(441463/1000000)), ((42313/250000),(457617/1000000)), ((202133/250000),1)]
def cutGroup1 : List Cut := [⟨7,4,false,(205001/250000)⟩, ⟨8,4,false,(83433/125000)⟩, ⟨8,11,false,(441463/1000000)⟩, ⟨9,5,false,(813333/1000000)⟩, ⟨9,12,false,(457617/1000000)⟩, ⟨9,13,true,(202133/250000)⟩, ⟨10,6,true,(4213/31250)⟩, ⟨11,6,false,(488781/1000000)⟩]
theorem cutCheck1 : refineBox coordinateFactors box0 cutGroup1 = some box1 := by
  decide +kernel

def box2 : Box := [((31/251),(237163/500000)), ((31/251),(241133/500000)), ((529671/1000000),(220/251)), ((16329/31250),(220/251)), ((23343/55000),(83433/125000)), ((27841/50000),(813333/1000000)), ((4213/31250),(488781/1000000)), ((2703/10000),(36383/62500)), ((215371/500000),(220/251)), ((21117/62500),(362477/500000)), ((702049/1000000),1), ((31/251),(441463/1000000)), ((42313/250000),(457617/1000000)), ((202133/250000),1)]
def cutGroup2 : List Cut := [⟨11,7,false,(36383/62500)⟩, ⟨12,9,true,(89333/500000)⟩, ⟨13,0,false,(237163/500000)⟩, ⟨13,8,true,(215371/500000)⟩, ⟨14,9,false,(362477/500000)⟩, ⟨15,9,true,(21117/62500)⟩, ⟨16,7,true,(131291/500000)⟩, ⟨17,7,true,(2703/10000)⟩]
theorem cutCheck2 : refineBox coordinateFactors box1 cutGroup2 = some box2 := by
  decide +kernel

def box3 : Box := [((31/251),(442667/1000000)), ((31/251),(241133/500000)), ((529671/1000000),(220/251)), ((16329/31250),(813333/1000000)), ((23343/55000),(83433/125000)), ((27841/50000),(813333/1000000)), ((1451/10000),(95651/250000)), ((2703/10000),(36383/62500)), ((617643/1000000),(220/251)), ((21117/62500),(362477/500000)), ((702049/1000000),1), ((31/251),(441463/1000000)), ((42313/250000),(457617/1000000)), ((211/250),1)]
def cutGroup3 : List Cut := [⟨18,6,false,(472911/1000000)⟩, ⟨19,6,true,(1451/10000)⟩, ⟨20,6,false,(95651/250000)⟩, ⟨21,8,true,(283919/500000)⟩, ⟨22,8,true,(617643/1000000)⟩, ⟨23,3,false,(813333/1000000)⟩, ⟨24,0,false,(442667/1000000)⟩, ⟨25,13,true,(211/250)⟩]
theorem cutCheck3 : refineBox coordinateFactors box2 cutGroup3 = some box3 := by
  decide +kernel

def box4 : Box := [((31/251),(442667/1000000)), ((4213/31250),(442667/1000000)), ((572521/1000000),(170267/200000)), ((16329/31250),(83433/125000)), ((16329/31250),(83433/125000)), ((27841/50000),(813333/1000000)), ((1451/10000),(95651/250000)), ((8973/31250),(36383/62500)), ((617643/1000000),(220/251)), ((21117/62500),(362477/500000)), ((702049/1000000),1), ((31/251),(441463/1000000)), ((42313/250000),(457617/1000000)), ((211/250),1)]
def cutGroup4 : List Cut := [⟨26,2,false,(27037/31250)⟩, ⟨27,1,true,(4213/31250)⟩, ⟨28,3,false,(83433/125000)⟩, ⟨28,4,true,(16329/31250)⟩, ⟨29,1,false,(442667/1000000)⟩, ⟨30,2,true,(572521/1000000)⟩, ⟨31,7,true,(8973/31250)⟩, ⟨32,2,false,(170267/200000)⟩]
theorem cutCheck4 : refineBox coordinateFactors box3 cutGroup4 = some box4 := by
  decide +kernel

def box5 : Box := [((713/4000),(442667/1000000)), ((146437/1000000),(442667/1000000)), ((572521/1000000),(170267/200000)), ((16371/31250),(83433/125000)), ((16329/31250),(83433/125000)), ((27841/50000),(813333/1000000)), ((1451/10000),(95651/250000)), ((8973/31250),(36383/62500)), ((617643/1000000),(220/251)), ((21117/62500),(131301/200000)), ((702049/1000000),1), ((131933/1000000),(267097/1000000)), ((42313/250000),(457617/1000000)), ((211/250),1)]
def cutGroup5 : List Cut := [⟨33,9,false,(131301/200000)⟩, ⟨34,0,true,(64897/500000)⟩, ⟨35,0,true,(713/4000)⟩, ⟨36,1,true,(69617/500000)⟩, ⟨37,1,true,(146437/1000000)⟩, ⟨1,3,true,(16371/31250)⟩, ⟨1,11,false,(267097/1000000)⟩, ⟨38,11,true,(131933/1000000)⟩]
theorem cutCheck5 : refineBox coordinateFactors box4 cutGroup5 = some box5 := by
  decide +kernel

def box6 : Box := [((713/4000),(442667/1000000)), ((146437/1000000),(106623/250000)), ((572521/1000000),(826341/1000000)), ((133791/250000),(83433/125000)), ((16329/31250),(23607/40000)), ((359227/500000),(813333/1000000)), ((1451/10000),(95651/250000)), ((8973/31250),(36383/62500)), ((617643/1000000),(220/251)), ((21117/62500),(131301/200000)), ((796351/1000000),(226323/250000)), ((131933/1000000),(267097/1000000)), ((261529/1000000),(457617/1000000)), ((211/250),1)]
def cutGroup6 : List Cut := [⟨3,1,false,(106623/250000)⟩, ⟨4,5,true,(359227/500000)⟩, ⟨5,12,true,(261529/1000000)⟩, ⟨39,2,false,(826341/1000000)⟩, ⟨39,10,true,(796351/1000000)⟩, ⟨8,3,true,(133791/250000)⟩, ⟨8,4,false,(23607/40000)⟩, ⟨8,10,false,(226323/250000)⟩]
theorem cutCheck6 : refineBox coordinateFactors box5 cutGroup6 = some box6 := by
  decide +kernel

def cutGroup7 : List Cut := [⟨8,11,false,(41561/200000)⟩]
theorem cutCheck7 : refineBox coordinateFactors box6 cutGroup7 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : MixedPlacement a h b c e f X) (hbox : BoundsRmpppm.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state80, e.Holds (areaVars W)) :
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
  exact hbox

theorem coordinate_false (p : MixedPlacement a h b c e f X) (hbox : BoundsRmpppm.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state80, e.Holds (areaVars W)) : False := by
  have hf := coordinateFactors_hold p hs hb
  have hbox := coordinate_bounds p hbox hs hb
  exact factor9.false_of_corners (by decide +kernel) terminalBox.lower terminalBox.upper
    (coords a h b c e f X) (fun i _ => hbox i)
    (hf factor9 (by simp [coordinateFactors])) (by decide +kernel)

theorem excluded (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 7 3)
    (hbox : BoundsRmpppm.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAEP : OrientHolds true (Bracket.eval W (0,4,6)))
    (hBEQ : OrientHolds true (Bracket.eval W (2,4,7)))
    (hBFP : OrientHolds true (Bracket.eval W (2,5,6)))
    (hBHP : OrientHolds false (Bracket.eval W (2,1,6)))
    (hBPS : OrientHolds false (Bracket.eval W (2,6,9)))
    (hCFQ : OrientHolds false (Bracket.eval W (3,5,7)))
    (hFQR : OrientHolds false (Bracket.eval W (5,7,8))) : False := by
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
  have hkept75 := retain_endpoints hstate74 retainChecked75
  have hstate75 := replayWithCorners_sound hs hx hr hkept75 checked75
  have hstate76 := replayWithCorners_sound hs hx hr hstate75 checked76
  have hstate77 := replayWithCorners_sound hs hx hr hstate76 checked77
  have hkept78 := retain_endpoints hstate77 retainChecked78
  have hstate78 := replayWithCorners_sound hs hx hr hkept78 checked78
  have hstate79 := replayWithCorners_sound hs hx hr hstate78 checked79
  have hstate80 := replayWithCorners_sound hs hx hr hstate79 checked80
  exact coordinate_false p hbox hs hstate80


end Stage0

theorem excluded (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 7 3)
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAEP : OrientHolds true (Bracket.eval W (0,4,6)))
    (hBEQ : OrientHolds true (Bracket.eval W (2,4,7)))
    (hBFP : OrientHolds true (Bracket.eval W (2,5,6)))
    (hBHP : OrientHolds false (Bracket.eval W (2,1,6)))
    (hBPS : OrientHolds false (Bracket.eval W (2,6,9)))
    (hCFQ : OrientHolds false (Bracket.eval W (3,5,7)))
    (hFQR : OrientHolds false (Bracket.eval W (5,7,8))) : False := by
  have hbox := BoundsRmpppm.bounds_hold p hc  hAFP hAEP hBEQ hBFP hBHP
  exact Stage0.excluded p hc hbox hAFP hAEP hBEQ hBFP hBHP hBPS hCFQ hFQR

end Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.RE_HA.Rmpppmmmm
