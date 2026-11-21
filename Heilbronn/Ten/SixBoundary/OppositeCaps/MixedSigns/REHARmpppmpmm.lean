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

/-! The scalar contradiction of the HA/RE route Rmpppmpmm. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.RE_HA.Rmpppmpmm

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

def facts : List SFact := [Bracket.fact (0,4,7) false, Bracket.fact (7,9,4) false, Bracket.fact (6,9,8) false, Bracket.fact (6,9,3) false, Bracket.fact (7,9,8) true, Bracket.fact (7,9,3) true, Bracket.fact (7,9,2) true, Bracket.fact (7,9,0) true, Bracket.fact (1,7,8) false, Bracket.fact (6,8,1) true, Bracket.fact (7,2,5) false, Bracket.fact (0,7,5) true, Bracket.fact (7,0,3) true, Bracket.fact (2,7,8) false, Bracket.fact (6,0,9) false, Bracket.fact (2,6,4) false, Bracket.fact (5,6,8) true, Bracket.fact (4,6,9) false, Bracket.fact (3,5,6) true, Bracket.fact (2,6,8) false, Bracket.fact (2,1,7) false, Bracket.fact (0,5,6) false, Bracket.fact (0,4,6) true, Bracket.fact (2,4,7) true, Bracket.fact (2,5,6) true, Bracket.fact (2,1,6) false, Bracket.fact (2,6,9) true, Bracket.fact (3,5,7) false, Bracket.fact (5,7,8) false] ++ base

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
    (hFQR : OrientHolds false (Bracket.eval W (5,7,8))) : AllHold (SFact.Holds W) facts := by
  have hP := p.lower_in_radial_octagon
  have hQ := p.upper_in_radial_octagon
  let tb0 := Bracket.fact (0,5,6) false :: Bracket.fact (0,4,6) true :: Bracket.fact (2,4,7) true :: Bracket.fact (2,5,6) true :: Bracket.fact (2,1,6) false :: Bracket.fact (2,6,9) true :: Bracket.fact (3,5,7) false :: Bracket.fact (5,7,8) false :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) false hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,6) true hAEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,4,7) true hBEQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,5,6) true hBFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,1,6) false hBHP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,6,9) true hBPS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,5,7) false hCFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (5,7,8) false hFQR, base_holds p hc⟩⟩⟩⟩⟩⟩⟩⟩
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
  let tb13 := (Bracket.fact (1,7,8) false) :: (Bracket.fact (6,8,1) true) :: (Bracket.fact (7,2,5) false) :: (Bracket.fact (0,7,5) true) :: (Bracket.fact (7,0,3) true) :: (Bracket.fact (2,7,8) false) :: (Bracket.fact (6,0,9) false) :: (Bracket.fact (2,6,4) false) :: tb5
  have ht13 : AllHold (SFact.Holds W) tb13 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨4, .hull 5, .central false, .hull 4, false, false⟩, ⟨6, .central false, .hull 2, .hull 3, false, false⟩, ⟨3, .hull 6, .central true, .hull 5, false, false⟩, ⟨2, .hull 6, .central true, .hull 5, false, true⟩, ⟨5, .central true, .hull 3, .hull 6, false, true⟩, ⟨5, .central true, .hull 4, .hull 5, false, false⟩, ⟨7, .hull 4, .central false, .hull 3, false, true⟩, ⟨3, .hull 4, .central true, .hull 2, false, false⟩]) ht5 (by rfl)
  let tb20 := (Bracket.fact (7,9,4) false) :: (Bracket.fact (6,9,8) false) :: (Bracket.fact (6,9,3) false) :: (Bracket.fact (7,9,8) true) :: (Bracket.fact (7,9,3) true) :: (Bracket.fact (7,9,2) true) :: (Bracket.fact (7,9,0) true) :: tb13
  have ht20 : AllHold (SFact.Holds W) tb20 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨0, .hull 6, .central true, .hull 5, false, true⟩, ⟨1, .hull 5, .central true, .hull 4, false, true⟩, ⟨2, .hull 4, .central true, .hull 3, false, true⟩, ⟨3, .hull 3, .central true, .hull 2, false, true⟩, ⟨2, .central false, .hull 4, .hull 5, false, false⟩, ⟨3, .central false, .hull 3, .hull 4, false, false⟩, ⟨4, .central true, .hull 2, .hull 3, false, false⟩]) ht13 (by rfl)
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

def seeds : List Endpoint := [⟨489, false, (43898356731/63001000000)⟩, ⟨458, false, (1298235891/2761000000)⟩, ⟨349, false, (52059629949/63001000000)⟩, ⟨134, false, (220/251)⟩, ⟨345, false, (141208199/251000000)⟩, ⟨289, false, (220/251)⟩, ⟨128, false, (52743206361/63001000000)⟩, ⟨259, false, (189/251)⟩, ⟨249, false, (220/251)⟩, ⟨248, false, (41580/63001)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨234, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (2908323117/3465055000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (26266112273/31500500000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨189, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨489, true, (279/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨468, true, (279/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (279/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨389, true, (93/1000)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (109791801/251000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨346, true, (279/1000)⟩, ⟨134, true, (109791801/251000000)⟩, ⟨345, true, (279/1000)⟩, ⟨289, true, (279/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨259, true, (279/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨125, true, (3905302593403/13805000000000)⟩, ⟨249, true, (347/500)⟩, ⟨248, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨246, true, (279/1000)⟩, ⟨124, true, (347/500)⟩, ⟨239, true, (279/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨57, true, (279/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨49, true, (279/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨45, true, (279/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨35, true, (2605761437727/5500000000000)⟩, ⟨34, true, (3905302593403/13805000000000)⟩, ⟨28, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (279/1000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : MixedPlacement a h b c e f X) (hbox : BoundsRmpppm.Stage1.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (4,8,9) false (43898356731/63001000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpppm.Stage1.terminalBox 4 8 9 false
              [(-1,[10, 13]), (1,[3, 10]), (1,[13]), (1,[11, 12]), (-1,[11]), (-1,[3, 12])] ((43898356731/63001000000))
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
    cap_seed hs (2,4,9) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpppm.Stage1.terminalBox 2 4 9 true
              [(1,[13]), (-1,[1, 13]), (-1,[3, 12]), (1,[1, 3])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,8) false (41580/63001) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpppm.Stage1.terminalBox 2 4 8 false
              [(-1,[11]), (1,[1, 11]), (1,[3, 10]), (-1,[1, 3])] ((41580/63001))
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
    cap_seed hs (2,3,4) true (41580/63001) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpppm.Stage1.terminalBox 2 3 4 true
              [(1,[2, 3]), (-1,[1, 3])] ((41580/63001))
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
    cap_seed hs (0,2,5) true (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.2.2.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cap_seed hs (0,2,4) true (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.2.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cost_seed p.domain hs (1,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,8,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    cost_seed p.domain hs (2,8,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    cost_seed p.domain hs (2,3,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,1) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,7) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    cost_seed p.domain hs (0,2,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
def rel : Relation := Relation.fan (2,4,1) 6
def clause : Clause := [[(1,[124]), (-1,[246]), (-1,[146]), (-1,[126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.plucker ⟨0,3,4,5,6⟩
def clause : Clause := [[(-1,[34, 56]), (-1,[35, 46]), (1,[36, 45])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.plucker ⟨2,3,4,1,8⟩
def clause : Clause := [[(1,[234, 128]), (-1,[123, 248]), (-1,[238, 124])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨2,4,1,6,9⟩
def clause : Clause := [[(-1,[124, 269]), (-1,[246, 129]), (1,[249, 126])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨3,2,4,5,1⟩
def clause : Clause := [[(-1,[234, 135]), (1,[235, 134]), (-1,[123, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨3,2,4,1,8⟩
def clause : Clause := [[(1,[234, 138]), (-1,[123, 348]), (-1,[238, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨4,0,2,7,9⟩
def clause : Clause := [[(1,[24, 479]), (-1,[47, 249]), (-1,[49, 247])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨4,2,3,8,9⟩
def clause : Clause := [[(-1,[234, 489]), (1,[248, 349]), (-1,[249, 348])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨4,2,5,8,9⟩
def clause : Clause := [[(1,[245, 489]), (-1,[248, 459]), (-1,[249, 458])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨5,2,3,4,8⟩
def clause : Clause := [[(-1,[235, 458]), (-1,[245, 358]), (1,[258, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.plucker ⟨5,2,3,4,9⟩
def clause : Clause := [[(-1,[235, 459]), (1,[245, 359]), (-1,[259, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.plucker ⟨5,2,4,8,9⟩
def clause : Clause := [[(1,[245, 589]), (-1,[258, 459]), (-1,[259, 458])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.plucker ⟨5,3,4,1,8⟩
def clause : Clause := [[(1,[345, 158]), (-1,[135, 458]), (-1,[358, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.plucker ⟨1,0,2,4,9⟩
def clause : Clause := [[(-1,[12, 149]), (1,[14, 129]), (-1,[19, 124])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.plucker ⟨1,0,3,5,9⟩
def clause : Clause := [[(-1,[13, 159]), (1,[15, 139]), (-1,[19, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.plucker ⟨1,2,3,5,6⟩
def clause : Clause := [[(1,[123, 156]), (-1,[125, 136]), (-1,[126, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.plucker ⟨6,2,3,4,1⟩
def clause : Clause := [[(1,[236, 146]), (-1,[246, 136]), (-1,[126, 346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.plucker ⟨6,2,4,1,8⟩
def clause : Clause := [[(-1,[246, 168]), (-1,[126, 468]), (1,[268, 146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.plucker ⟨9,2,4,5,1⟩
def clause : Clause := [[(-1,[249, 159]), (1,[259, 149]), (-1,[129, 459])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.six 0 3 4 5 7 8
def clause : Clause := [[(-1,[457, 38]), (-1,[578, 34]), (-1,[478, 35]), (1,[458, 37])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.six 2 4 3 5 1 6
def clause : Clause := [[(-1,[135, 246]), (-1,[156, 234]), (-1,[136, 245]), (1,[356, 124])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.six 2 4 3 5 1 7
def clause : Clause := [[(-1,[135, 247]), (-1,[157, 234]), (1,[137, 245]), (-1,[357, 124])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.six 2 4 3 1 6 9
def clause : Clause := [[(-1,[136, 249]), (-1,[169, 234]), (1,[369, 124]), (-1,[139, 246])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.six 2 4 5 7 8 9
def clause : Clause := [[(-1,[578, 249]), (1,[789, 245]), (-1,[589, 247]), (-1,[579, 248])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.six 2 9 3 4 1 6
def clause : Clause := [[(-1,[134, 269]), (1,[146, 239]), (-1,[136, 249]), (-1,[346, 129])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.six 2 9 3 5 1 6
def clause : Clause := [[(-1,[135, 269]), (1,[156, 239]), (-1,[136, 259]), (-1,[356, 129])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.six 3 5 0 2 4 7
def clause : Clause := [[(-1,[24, 357]), (-1,[247, 35]), (-1,[47, 235]), (1,[27, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.six 3 1 0 4 5 6
def clause : Clause := [[(-1,[45, 136]), (1,[456, 13]), (-1,[56, 134]), (-1,[46, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.six 3 1 0 5 6 7
def clause : Clause := [[(-1,[56, 137]), (1,[567, 13]), (-1,[67, 135]), (-1,[57, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.six 3 1 2 4 6 9
def clause : Clause := [[(-1,[246, 139]), (1,[469, 123]), (-1,[269, 134]), (-1,[249, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.six 3 1 2 5 6 9
def clause : Clause := [[(-1,[256, 139]), (1,[569, 123]), (-1,[269, 135]), (-1,[259, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.six 3 1 4 5 6 8
def clause : Clause := [[(-1,[456, 138]), (1,[568, 134]), (-1,[468, 135]), (-1,[458, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.six 3 7 2 4 5 9
def clause : Clause := [[(1,[245, 379]), (-1,[459, 237]), (-1,[259, 347]), (-1,[249, 357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.six 5 7 2 4 8 9
def clause : Clause := [[(-1,[248, 579]), (1,[489, 257]), (-1,[289, 457]), (-1,[249, 578])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.six 5 8 2 3 4 1
def clause : Clause := [[(-1,[234, 158]), (1,[134, 258]), (-1,[124, 358]), (-1,[123, 458])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.six 5 8 2 4 6 7
def clause : Clause := [[(-1,[246, 578]), (-1,[467, 258]), (1,[267, 458]), (-1,[247, 568])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.six 5 8 3 4 6 7
def clause : Clause := [[(-1,[346, 578]), (-1,[467, 358]), (1,[367, 458]), (-1,[347, 568])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C37

namespace C38
def rel : Relation := Relation.six 6 8 2 4 1 9
def clause : Clause := [[(1,[124, 689]), (-1,[149, 268]), (-1,[129, 468]), (-1,[249, 168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C38

namespace C39
def rel : Relation := Relation.six 7 8 0 3 4 5
def clause : Clause := [[(-1,[34, 578]), (1,[345, 78]), (-1,[45, 378]), (-1,[35, 478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C39

namespace C40
def rel : Relation := Relation.six 7 8 2 3 4 9
def clause : Clause := [[(-1,[234, 789]), (1,[349, 278]), (-1,[249, 378]), (-1,[239, 478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C40

namespace C41
def rel : Relation := Relation.six 7 8 2 4 5 9
def clause : Clause := [[(1,[245, 789]), (-1,[459, 278]), (-1,[259, 478]), (-1,[249, 578])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C41

namespace C42
def rel : Relation := Relation.six 7 8 3 4 5 1
def clause : Clause := [[(1,[345, 178]), (-1,[145, 378]), (-1,[135, 478]), (-1,[134, 578])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C42

namespace C43
def rel : Relation := Relation.six 7 8 3 4 5 6
def clause : Clause := [[(1,[345, 678]), (-1,[456, 378]), (-1,[356, 478]), (-1,[346, 578])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C43

namespace C44
def rel : Relation := Relation.affine (0,2,4,7)
def clause : Clause := [[(1,[24]), (-1,[47]), (-1,[27]), (-1,[247])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C44

namespace C45
def rel : Relation := Relation.affine (0,3,4,7)
def clause : Clause := [[(1,[34]), (-1,[47]), (-1,[37]), (-1,[347])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C45

namespace C46
def rel : Relation := Relation.affine (0,4,5,6)
def clause : Clause := [[(1,[45]), (-1,[56]), (-1,[46]), (-1,[456])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C46

namespace C47
def rel : Relation := Relation.affine (0,4,1,6)
def clause : Clause := [[(1,[14]), (-1,[16]), (-1,[46]), (-1,[146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C47

namespace C48
def rel : Relation := Relation.affine (0,4,7,8)
def clause : Clause := [[(-1,[47]), (-1,[78]), (1,[48]), (-1,[478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C48

namespace C49
def rel : Relation := Relation.affine (0,5,6,7)
def clause : Clause := [[(-1,[56]), (-1,[67]), (1,[57]), (-1,[567])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C49

namespace C50
def rel : Relation := Relation.affine (0,5,6,8)
def clause : Clause := [[(-1,[56]), (-1,[68]), (1,[58]), (-1,[568])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C50

namespace C51
def rel : Relation := Relation.affine (2,3,1,6)
def clause : Clause := [[(1,[123]), (-1,[126]), (-1,[236]), (-1,[136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C51

namespace C52
def rel : Relation := Relation.affine (2,3,6,9)
def clause : Clause := [[(-1,[236]), (-1,[269]), (1,[239]), (-1,[369])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C52

namespace C53
def rel : Relation := Relation.affine (2,4,5,7)
def clause : Clause := [[(1,[245]), (-1,[257]), (-1,[247]), (-1,[457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C53

namespace C54
def rel : Relation := Relation.affine (2,4,6,7)
def clause : Clause := [[(1,[246]), (-1,[267]), (-1,[247]), (-1,[467])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C54

namespace C55
def rel : Relation := Relation.affine (2,4,6,9)
def clause : Clause := [[(-1,[246]), (-1,[269]), (1,[249]), (-1,[469])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C55

namespace C56
def rel : Relation := Relation.affine (2,4,7,9)
def clause : Clause := [[(-1,[247]), (-1,[279]), (1,[249]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C56

namespace C57
def rel : Relation := Relation.affine (2,5,1,6)
def clause : Clause := [[(1,[125]), (-1,[126]), (-1,[256]), (-1,[156])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C57

namespace C58
def rel : Relation := Relation.affine (2,5,6,9)
def clause : Clause := [[(-1,[256]), (-1,[269]), (1,[259]), (-1,[569])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C58

namespace C59
def rel : Relation := Relation.affine (2,1,6,7)
def clause : Clause := [[(-1,[126]), (-1,[267]), (1,[127]), (-1,[167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C59

namespace C60
def rel : Relation := Relation.affine (2,1,6,8)
def clause : Clause := [[(-1,[126]), (-1,[268]), (1,[128]), (-1,[168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C60

namespace C61
def rel : Relation := Relation.affine (2,6,8,9)
def clause : Clause := [[(-1,[268]), (1,[289]), (-1,[269]), (-1,[689])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C61

namespace C62
def rel : Relation := Relation.affine (3,4,6,7)
def clause : Clause := [[(1,[346]), (-1,[367]), (-1,[347]), (-1,[467])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C62

namespace C63
def rel : Relation := Relation.affine (3,4,7,9)
def clause : Clause := [[(-1,[347]), (-1,[379]), (1,[349]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C63

namespace C64
def rel : Relation := Relation.affine (4,6,7,8)
def clause : Clause := [[(-1,[467]), (-1,[478]), (1,[468]), (-1,[678])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C64

namespace C65
def rel : Relation := Relation.supportPent (0,1,9,5,4) false
def clause : Clause := [(rel.index facts true).getD []]
end C65

namespace C66
def rel : Relation := Relation.supportPent (4,8,3,2,6) false
def clause : Clause := [(rel.index facts true).getD []]
end C66

namespace C67
def rel : Relation := Relation.supportPent (2,3,8,7,9) true
def clause : Clause := [(rel.index facts true).getD []]
end C67

namespace C68
def rel : Relation := Relation.supportPent (7,8,3,6,1) false
def clause : Clause := [(rel.index facts true).getD []]
end C68

namespace C69
def terms : SignedPoly := [((249/1000),[]), (-1,[(0,2,3)])]
def clause : Clause := [(terms.index facts).getD []]
end C69

namespace C70
def terms : SignedPoly := [((249/1000),[]), (-1,[(4,5,9)])]
def clause : Clause := [(terms.index facts).getD []]
end C70

namespace C71
def terms : SignedPoly := [((249/1000),[]), (-1,[(1,0,2)])]
def clause : Clause := [(terms.index facts).getD []]
end C71

namespace C72
def terms : SignedPoly := [((-10137/20000),[]), (1,[(2,4,9)]), (-1,[(4,6,7)]), (-1,[(9,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C72

namespace C73
def rel : Relation := Relation.fan (0,2,4) 7
def clause : Clause := [[(1,[24]), (-1,[27]), (-1,[247]), (-1,[47])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C73

namespace C74
def rel : Relation := Relation.fan (0,3,4) 7
def clause : Clause := [[(1,[34]), (-1,[37]), (-1,[347]), (-1,[47])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C74

namespace C75
def rel : Relation := Relation.fan (0,4,5) 6
def clause : Clause := [[(1,[45]), (-1,[46]), (-1,[456]), (-1,[56])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C75

namespace C76
def rel : Relation := Relation.fan (0,4,1) 6
def clause : Clause := [[(1,[14]), (-1,[46]), (-1,[146]), (-1,[16])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C76

namespace C77
def rel : Relation := Relation.fan (0,5,7) 6
def clause : Clause := [[(1,[57]), (-1,[56]), (-1,[567]), (-1,[67])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C77

namespace C78
def rel : Relation := Relation.fan (0,5,8) 6
def clause : Clause := [[(1,[58]), (-1,[56]), (-1,[568]), (-1,[68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C78

namespace C79
def rel : Relation := Relation.fan (0,1,7) 6
def clause : Clause := [[(1,[17]), (-1,[16]), (-1,[167]), (-1,[67])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C79

namespace C80
def rel : Relation := Relation.fan (2,3,1) 6
def clause : Clause := [[(1,[123]), (-1,[236]), (-1,[136]), (-1,[126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C80

namespace C81
def rel : Relation := Relation.fan (2,3,9) 6
def clause : Clause := [[(1,[239]), (-1,[236]), (-1,[369]), (-1,[269])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C81

namespace C82
def rel : Relation := Relation.fan (2,4,6) 7
def clause : Clause := [[(1,[246]), (-1,[247]), (-1,[467]), (-1,[267])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C82

namespace C83
def rel : Relation := Relation.fan (2,4,9) 6
def clause : Clause := [[(1,[249]), (-1,[246]), (-1,[469]), (-1,[269])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C83

namespace C84
def rel : Relation := Relation.fan (2,5,1) 6
def clause : Clause := [[(1,[125]), (-1,[256]), (-1,[156]), (-1,[126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C84

namespace C85
def rel : Relation := Relation.fan (2,5,9) 6
def clause : Clause := [[(1,[259]), (-1,[256]), (-1,[569]), (-1,[269])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C85

namespace C86
def rel : Relation := Relation.fan (2,7,9) 6
def clause : Clause := [[(1,[279]), (-1,[267]), (-1,[679]), (-1,[269])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C86

namespace C87
def rel : Relation := Relation.fan (2,8,9) 6
def clause : Clause := [[(1,[289]), (-1,[268]), (-1,[689]), (-1,[269])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C87

namespace C88
def rel : Relation := Relation.fan (3,4,1) 7
def clause : Clause := [[(1,[134]), (-1,[347]), (-1,[147]), (-1,[137])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C88

namespace C89
def rel : Relation := Relation.fan (3,4,6) 7
def clause : Clause := [[(1,[346]), (-1,[347]), (-1,[467]), (-1,[367])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C89

namespace C90
def rel : Relation := Relation.fan (3,4,9) 7
def clause : Clause := [[(1,[349]), (-1,[347]), (-1,[479]), (-1,[379])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C90

namespace C91
def rel : Relation := Relation.fan (4,6,8) 7
def clause : Clause := [[(1,[468]), (-1,[467]), (-1,[678]), (-1,[478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C91

namespace C92
def rel : Relation := Relation.fan (4,8,9) 7
def clause : Clause := [[(1,[489]), (-1,[478]), (-1,[789]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C92

namespace C93
def rel : Relation := Relation.plucker ⟨2,0,4,1,9⟩
def clause : Clause := [[(-1,[24, 129]), (-1,[12, 249]), (1,[29, 124])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C93

namespace C94
def rel : Relation := Relation.plucker ⟨3,5,1,7,8⟩
def clause : Clause := [[(-1,[135, 378]), (-1,[357, 138]), (1,[358, 137])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C94

namespace C95
def rel : Relation := Relation.plucker ⟨4,0,2,5,7⟩
def clause : Clause := [[(1,[24, 457]), (-1,[45, 247]), (-1,[47, 245])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C95

namespace C96
def rel : Relation := Relation.plucker ⟨4,0,2,1,7⟩
def clause : Clause := [[(1,[24, 147]), (-1,[14, 247]), (-1,[47, 124])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C96

namespace C97
def rel : Relation := Relation.plucker ⟨4,2,6,7,9⟩
def clause : Clause := [[(1,[246, 479]), (-1,[247, 469]), (-1,[249, 467])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C97

namespace C98
def rel : Relation := Relation.plucker ⟨1,3,4,6,9⟩
def clause : Clause := [[(-1,[134, 169]), (-1,[136, 149]), (1,[139, 146])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C98

namespace C99
def rel : Relation := Relation.plucker ⟨6,0,2,4,5⟩
def clause : Clause := [[(1,[26, 456]), (-1,[46, 256]), (-1,[56, 246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C99

namespace C100
def rel : Relation := Relation.plucker ⟨6,2,4,8,9⟩
def clause : Clause := [[(-1,[246, 689]), (1,[268, 469]), (-1,[269, 468])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C100

namespace C101
def rel : Relation := Relation.plucker ⟨8,2,3,4,9⟩
def clause : Clause := [[(-1,[238, 489]), (1,[248, 389]), (-1,[289, 348])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C101

namespace C102
def rel : Relation := Relation.plucker ⟨9,2,3,4,5⟩
def clause : Clause := [[(-1,[239, 459]), (1,[249, 359]), (-1,[259, 349])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C102

namespace C103
def rel : Relation := Relation.plucker ⟨9,2,4,5,8⟩
def clause : Clause := [[(1,[249, 589]), (-1,[259, 489]), (-1,[289, 459])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C103

namespace C104
def rel : Relation := Relation.plucker ⟨9,4,1,6,8⟩
def clause : Clause := [[(-1,[149, 689]), (1,[469, 189]), (-1,[489, 169])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C104

namespace C105
def rel : Relation := Relation.six 0 4 3 5 7 8
def clause : Clause := [[(1,[357, 48]), (-1,[578, 34]), (-1,[378, 45]), (-1,[358, 47])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C105

namespace C106
def rel : Relation := Relation.six 2 4 1 6 8 9
def clause : Clause := [[(-1,[168, 249]), (1,[689, 124]), (-1,[189, 246]), (-1,[169, 248])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C106

namespace C107
def rel : Relation := Relation.six 2 9 0 3 4 6
def clause : Clause := [[(-1,[34, 269]), (-1,[346, 29]), (-1,[46, 239]), (1,[36, 249])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C107

namespace C108
def rel : Relation := Relation.six 2 9 0 4 6 8
def clause : Clause := [[(-1,[46, 289]), (-1,[468, 29]), (1,[68, 249]), (-1,[48, 269])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C108

namespace C109
def rel : Relation := Relation.six 3 1 2 4 5 8
def clause : Clause := [[(-1,[245, 138]), (-1,[458, 123]), (1,[258, 134]), (-1,[248, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C109

namespace C110
def rel : Relation := Relation.six 5 8 0 2 4 7
def clause : Clause := [[(-1,[24, 578]), (-1,[247, 58]), (-1,[47, 258]), (1,[27, 458])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C110

namespace C111
def rel : Relation := Relation.six 5 8 2 3 4 9
def clause : Clause := [[(-1,[234, 589]), (1,[349, 258]), (-1,[249, 358]), (-1,[239, 458])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C111

namespace C112
def rel : Relation := Relation.six 7 9 2 3 4 8
def clause : Clause := [[(-1,[234, 789]), (-1,[348, 279]), (1,[248, 379]), (-1,[238, 479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C112

namespace C113
def rel : Relation := Relation.affine (0,2,4,6)
def clause : Clause := [[(-1,[24]), (-1,[46]), (1,[26]), (1,[246])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C113

namespace C114
def rel : Relation := Relation.affine (2,6,7,9)
def clause : Clause := [[(-1,[267]), (1,[279]), (-1,[269]), (-1,[679])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C114

namespace C115
def rel : Relation := Relation.affine (3,4,5,7)
def clause : Clause := [[(1,[345]), (-1,[357]), (-1,[347]), (-1,[457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C115

namespace C116
def rel : Relation := Relation.affine (3,4,1,7)
def clause : Clause := [[(1,[134]), (-1,[137]), (-1,[347]), (-1,[147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C116

namespace C117
def rel : Relation := Relation.supportPent (0,1,9,5,7) false
def clause : Clause := [(rel.index facts true).getD []]
end C117

namespace C118
def rel : Relation := Relation.fan (2,4,5) 7
def clause : Clause := [[(1,[245]), (-1,[247]), (-1,[457]), (-1,[257])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C118

namespace C119
def rel : Relation := Relation.fan (4,5,8) 7
def clause : Clause := [[(1,[458]), (-1,[457]), (-1,[578]), (-1,[478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C119

namespace C120
def rel : Relation := Relation.plucker ⟨2,3,4,8,9⟩
def clause : Clause := [[(1,[234, 289]), (-1,[238, 249]), (-1,[239, 248])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C120

namespace C121
def rel : Relation := Relation.plucker ⟨3,2,4,8,9⟩
def clause : Clause := [[(1,[234, 389]), (-1,[238, 349]), (-1,[239, 348])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C121

namespace C122
def rel : Relation := Relation.plucker ⟨4,2,1,6,7⟩
def clause : Clause := [[(-1,[124, 467]), (1,[246, 147]), (-1,[247, 146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C122

namespace C123
def rel : Relation := Relation.plucker ⟨6,2,3,4,9⟩
def clause : Clause := [[(1,[236, 469]), (-1,[246, 369]), (-1,[269, 346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C123

namespace C124
def rel : Relation := Relation.plucker ⟨6,2,4,1,9⟩
def clause : Clause := [[(-1,[246, 169]), (1,[126, 469]), (-1,[269, 146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C124

namespace C125
def rel : Relation := Relation.six 1 6 2 4 5 9
def clause : Clause := [[(-1,[245, 169]), (-1,[459, 126]), (-1,[259, 146]), (1,[249, 156])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C125

namespace C126
def rel : Relation := Relation.six 6 9 0 2 4 1
def clause : Clause := [[(-1,[24, 169]), (1,[124, 69]), (-1,[14, 269]), (-1,[12, 469])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C126

namespace C127
def rel : Relation := Relation.affine (0,2,4,1)
def clause : Clause := [[(-1,[24]), (-1,[14]), (1,[12]), (1,[124])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C127

namespace C128
def rel : Relation := Relation.affine (2,4,5,9)
def clause : Clause := [[(-1,[245]), (-1,[259]), (1,[249]), (1,[459])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C128

namespace C129
def rel : Relation := Relation.fan (0,7,9) 6
def clause : Clause := [[(1,[79]), (-1,[67]), (-1,[679]), (-1,[69])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C129

namespace C130
def rel : Relation := Relation.fan (2,4,9) 7
def clause : Clause := [[(1,[249]), (-1,[247]), (-1,[479]), (-1,[279])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C130

namespace C131
def rel : Relation := Relation.plucker ⟨4,2,5,1,9⟩
def clause : Clause := [[(-1,[245, 149]), (-1,[124, 459]), (1,[249, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C131

namespace C132
def rel : Relation := Relation.plucker ⟨6,0,3,4,1⟩
def clause : Clause := [[(1,[36, 146]), (-1,[46, 136]), (-1,[16, 346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C132

namespace C133
def rel : Relation := Relation.plucker ⟨7,0,2,4,9⟩
def clause : Clause := [[(1,[27, 479]), (-1,[47, 279]), (-1,[79, 247])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C133

namespace C134
def rel : Relation := Relation.plucker ⟨7,2,3,4,6⟩
def clause : Clause := [[(-1,[237, 467]), (-1,[247, 367]), (1,[267, 347])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C134

namespace C135
def rel : Relation := Relation.affine (0,3,5,6)
def clause : Clause := [[(1,[35]), (-1,[56]), (-1,[36]), (-1,[356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C135

namespace C136
def terms : SignedPoly := [(1,[]),(-1,[(1,3,4)]),(-1,[(1,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C136

namespace C137
def rel : Relation := Relation.fan (0,3,1) 6
def clause : Clause := [[(1,[13]), (-1,[36]), (-1,[136]), (-1,[16])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C137

namespace C138
def rel : Relation := Relation.plucker ⟨4,2,6,7,8⟩
def clause : Clause := [[(1,[246, 478]), (-1,[247, 468]), (-1,[248, 467])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C138

namespace C139
def rel : Relation := Relation.plucker ⟨6,5,1,7,9⟩
def clause : Clause := [[(1,[156, 679]), (-1,[567, 169]), (-1,[569, 167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C139

namespace C140
def rel : Relation := Relation.six 2 4 0 3 1 7
def clause : Clause := [[(-1,[13, 247]), (-1,[137, 24]), (-1,[17, 234]), (1,[37, 124])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C140

namespace C141
def rel : Relation := Relation.six 2 4 1 7 8 9
def clause : Clause := [[(1,[178, 249]), (-1,[789, 124]), (-1,[189, 247]), (-1,[179, 248])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C141

namespace C142
def rel : Relation := Relation.six 5 8 2 3 7 9
def clause : Clause := [[(-1,[237, 589]), (1,[379, 258]), (-1,[279, 358]), (-1,[239, 578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C142

namespace C143
def rel : Relation := Relation.six 1 6 2 3 8 9
def clause : Clause := [[(-1,[238, 169]), (-1,[389, 126]), (-1,[289, 136]), (1,[239, 168])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C143

namespace C144
def rel : Relation := Relation.affine (4,7,8,9)
def clause : Clause := [[(-1,[478]), (1,[489]), (-1,[479]), (-1,[789])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C144

namespace C145
def rel : Relation := Relation.plucker ⟨6,3,4,1,9⟩
def clause : Clause := [[(-1,[346, 169]), (-1,[136, 469]), (1,[369, 146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C145

namespace C146
def rel : Relation := Relation.plucker ⟨7,2,3,8,9⟩
def clause : Clause := [[(-1,[237, 789]), (1,[278, 379]), (-1,[279, 378])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C146

namespace C147
def rel : Relation := Relation.plucker ⟨7,2,4,1,6⟩
def clause : Clause := [[(-1,[247, 167]), (-1,[127, 467]), (1,[267, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C147

namespace C148
def rel : Relation := Relation.plucker ⟨7,2,4,6,8⟩
def clause : Clause := [[(-1,[247, 678]), (1,[267, 478]), (-1,[278, 467])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C148

namespace C149
def rel : Relation := Relation.plucker ⟨7,2,4,6,9⟩
def clause : Clause := [[(-1,[247, 679]), (1,[267, 479]), (-1,[279, 467])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C149

namespace C150
def rel : Relation := Relation.plucker ⟨9,3,4,1,6⟩
def clause : Clause := [[(-1,[349, 169]), (1,[139, 469]), (-1,[369, 149])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C150

namespace C151
def rel : Relation := Relation.six 3 6 2 4 5 9
def clause : Clause := [[(-1,[245, 369]), (-1,[459, 236]), (-1,[259, 346]), (1,[249, 356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C151

namespace C152
def rel : Relation := Relation.six 1 6 2 3 4 9
def clause : Clause := [[(-1,[234, 169]), (-1,[349, 126]), (-1,[249, 136]), (1,[239, 146])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C152

namespace C153
def rel : Relation := Relation.six 1 7 2 3 4 8
def clause : Clause := [[(-1,[234, 178]), (-1,[348, 127]), (1,[248, 137]), (-1,[238, 147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C153

namespace C154
def rel : Relation := Relation.six 6 9 0 2 1 7
def clause : Clause := [[(-1,[12, 679]), (1,[127, 69]), (-1,[17, 269]), (-1,[27, 169])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C154

namespace C155
def rel : Relation := Relation.six 6 9 2 3 4 8
def clause : Clause := [[(1,[234, 689]), (-1,[348, 269]), (-1,[248, 369]), (-1,[238, 469])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C155

namespace C156
def rel : Relation := Relation.affine (2,4,1,7)
def clause : Clause := [[(1,[124]), (-1,[127]), (-1,[247]), (-1,[147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C156

namespace C157
def rel : Relation := Relation.supportPent (4,5,9,1,6) true
def clause : Clause := [(rel.index facts true).getD []]
end C157

namespace C158
def terms : SignedPoly := [(1,[]),(-1,[(1,3,5)]),(-1,[(3,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C158

namespace C159
def rel : Relation := Relation.fan (2,4,1) 7
def clause : Clause := [[(1,[124]), (-1,[247]), (-1,[147]), (-1,[127])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C159

namespace C160
def rel : Relation := Relation.plucker ⟨3,2,1,7,8⟩
def clause : Clause := [[(-1,[123, 378]), (1,[237, 138]), (-1,[238, 137])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C160

namespace C161
def rel : Relation := Relation.plucker ⟨1,3,4,5,9⟩
def clause : Clause := [[(-1,[134, 159]), (1,[135, 149]), (-1,[139, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C161

namespace C162
def rel : Relation := Relation.plucker ⟨6,2,4,1,7⟩
def clause : Clause := [[(-1,[246, 167]), (-1,[126, 467]), (1,[267, 146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C162

namespace C163
def rel : Relation := Relation.plucker ⟨6,2,4,7,9⟩
def clause : Clause := [[(-1,[246, 679]), (1,[267, 469]), (-1,[269, 467])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C163

namespace C164
def rel : Relation := Relation.plucker ⟨6,3,5,7,9⟩
def clause : Clause := [[(1,[356, 679]), (-1,[367, 569]), (-1,[369, 567])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C164

namespace C165
def rel : Relation := Relation.plucker ⟨6,3,1,7,9⟩
def clause : Clause := [[(-1,[136, 679]), (-1,[367, 169]), (1,[369, 167])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C165

namespace C166
def rel : Relation := Relation.plucker ⟨6,3,1,8,9⟩
def clause : Clause := [[(-1,[136, 689]), (-1,[368, 169]), (1,[369, 168])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C166

namespace C167
def rel : Relation := Relation.plucker ⟨6,4,1,8,9⟩
def clause : Clause := [[(1,[146, 689]), (-1,[468, 169]), (-1,[469, 168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C167

namespace C168
def rel : Relation := Relation.plucker ⟨7,2,5,8,9⟩
def clause : Clause := [[(1,[257, 789]), (-1,[278, 579]), (-1,[279, 578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C168

namespace C169
def rel : Relation := Relation.plucker ⟨7,3,4,8,9⟩
def clause : Clause := [[(-1,[347, 789]), (-1,[378, 479]), (1,[379, 478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C169

namespace C170
def rel : Relation := Relation.plucker ⟨7,3,1,6,9⟩
def clause : Clause := [[(1,[137, 679]), (-1,[367, 179]), (-1,[379, 167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C170

namespace C171
def rel : Relation := Relation.plucker ⟨7,3,6,8,9⟩
def clause : Clause := [[(-1,[367, 789]), (-1,[378, 679]), (1,[379, 678])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C171

namespace C172
def rel : Relation := Relation.plucker ⟨7,4,5,8,9⟩
def clause : Clause := [[(1,[457, 789]), (-1,[478, 579]), (-1,[479, 578])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C172

namespace C173
def rel : Relation := Relation.plucker ⟨8,2,3,7,9⟩
def clause : Clause := [[(-1,[238, 789]), (1,[278, 389]), (-1,[289, 378])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C173

namespace C174
def rel : Relation := Relation.plucker ⟨9,0,5,1,7⟩
def clause : Clause := [[(1,[59, 179]), (-1,[19, 579]), (-1,[79, 159])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C174

namespace C175
def rel : Relation := Relation.plucker ⟨9,2,3,4,6⟩
def clause : Clause := [[(1,[239, 469]), (-1,[249, 369]), (-1,[269, 349])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C175

namespace C176
def rel : Relation := Relation.plucker ⟨9,3,5,6,7⟩
def clause : Clause := [[(1,[359, 679]), (-1,[369, 579]), (-1,[379, 569])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C176

namespace C177
def rel : Relation := Relation.plucker ⟨9,3,1,6,7⟩
def clause : Clause := [[(1,[139, 679]), (-1,[369, 179]), (-1,[379, 169])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C177

namespace C178
def rel : Relation := Relation.plucker ⟨9,4,1,6,7⟩
def clause : Clause := [[(-1,[149, 679]), (1,[469, 179]), (-1,[479, 169])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C178

namespace C179
def rel : Relation := Relation.plucker ⟨9,5,6,7,8⟩
def clause : Clause := [[(-1,[569, 789]), (-1,[579, 689]), (1,[589, 679])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C179

namespace C180
def rel : Relation := Relation.plucker ⟨9,1,6,7,8⟩
def clause : Clause := [[(-1,[169, 789]), (-1,[179, 689]), (1,[189, 679])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C180

namespace C181
def rel : Relation := Relation.six 0 4 2 3 6 7
def clause : Clause := [[(-1,[236, 47]), (-1,[367, 24]), (1,[267, 34]), (-1,[237, 46])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C181

namespace C182
def rel : Relation := Relation.six 0 5 6 7 8 9
def clause : Clause := [[(-1,[678, 59]), (-1,[789, 56]), (-1,[689, 57]), (1,[679, 58])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C182

namespace C183
def rel : Relation := Relation.six 2 7 5 6 8 9
def clause : Clause := [[(1,[568, 279]), (-1,[689, 257]), (-1,[589, 267]), (-1,[569, 278])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C183

namespace C184
def rel : Relation := Relation.six 3 4 5 6 7 8
def clause : Clause := [[(-1,[567, 348]), (1,[678, 345]), (-1,[578, 346]), (-1,[568, 347])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C184

namespace C185
def rel : Relation := Relation.six 3 5 1 6 7 9
def clause : Clause := [[(-1,[167, 359]), (1,[679, 135]), (-1,[179, 356]), (-1,[169, 357])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C185

namespace C186
def rel : Relation := Relation.six 3 1 2 4 6 7
def clause : Clause := [[(-1,[246, 137]), (-1,[467, 123]), (1,[267, 134]), (-1,[247, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C186

namespace C187
def rel : Relation := Relation.six 3 1 2 5 7 8
def clause : Clause := [[(-1,[257, 138]), (-1,[578, 123]), (-1,[278, 135]), (1,[258, 137])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C187

namespace C188
def rel : Relation := Relation.six 3 1 4 5 7 8
def clause : Clause := [[(-1,[457, 138]), (-1,[578, 134]), (-1,[478, 135]), (1,[458, 137])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C188

namespace C189
def rel : Relation := Relation.six 3 6 4 5 7 8
def clause : Clause := [[(-1,[457, 368]), (-1,[578, 346]), (-1,[478, 356]), (1,[458, 367])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C189

namespace C190
def rel : Relation := Relation.six 3 7 4 5 1 9
def clause : Clause := [[(1,[145, 379]), (-1,[159, 347]), (-1,[149, 357]), (-1,[459, 137])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C190

namespace C191
def rel : Relation := Relation.six 3 9 2 4 6 7
def clause : Clause := [[(-1,[246, 379]), (-1,[467, 239]), (1,[267, 349]), (-1,[247, 369])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C191

namespace C192
def rel : Relation := Relation.six 3 9 4 5 7 8
def clause : Clause := [[(-1,[457, 389]), (-1,[578, 349]), (-1,[478, 359]), (1,[458, 379])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C192

namespace C193
def rel : Relation := Relation.six 4 1 3 6 7 9
def clause : Clause := [[(-1,[367, 149]), (1,[679, 134]), (-1,[379, 146]), (-1,[369, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C193

namespace C194
def rel : Relation := Relation.six 4 7 2 3 6 9
def clause : Clause := [[(1,[236, 479]), (-1,[369, 247]), (-1,[269, 347]), (-1,[239, 467])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C194

namespace C195
def rel : Relation := Relation.six 4 9 2 5 7 8
def clause : Clause := [[(1,[257, 489]), (-1,[578, 249]), (-1,[278, 459]), (-1,[258, 479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C195

namespace C196
def rel : Relation := Relation.six 4 9 3 5 7 8
def clause : Clause := [[(1,[357, 489]), (-1,[578, 349]), (-1,[378, 459]), (-1,[358, 479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C196

namespace C197
def rel : Relation := Relation.six 5 1 4 6 7 9
def clause : Clause := [[(-1,[467, 159]), (-1,[679, 145]), (-1,[479, 156]), (1,[469, 157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C197

namespace C198
def rel : Relation := Relation.six 5 1 6 7 8 9
def clause : Clause := [[(-1,[678, 159]), (-1,[789, 156]), (-1,[689, 157]), (1,[679, 158])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C198

namespace C199
def rel : Relation := Relation.six 5 8 0 3 4 7
def clause : Clause := [[(-1,[34, 578]), (-1,[347, 58]), (-1,[47, 358]), (1,[37, 458])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C199

namespace C200
def rel : Relation := Relation.six 5 8 3 4 1 7
def clause : Clause := [[(-1,[134, 578]), (-1,[147, 358]), (1,[137, 458]), (-1,[347, 158])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C200

namespace C201
def rel : Relation := Relation.six 5 9 2 3 1 6
def clause : Clause := [[(1,[123, 569]), (-1,[136, 259]), (-1,[126, 359]), (-1,[236, 159])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C201

namespace C202
def rel : Relation := Relation.six 6 9 0 3 5 7
def clause : Clause := [[(1,[35, 679]), (-1,[357, 69]), (-1,[57, 369]), (-1,[37, 569])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C202

namespace C203
def rel : Relation := Relation.six 6 9 2 3 5 7
def clause : Clause := [[(1,[235, 679]), (-1,[357, 269]), (-1,[257, 369]), (-1,[237, 569])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C203

namespace C204
def rel : Relation := Relation.six 6 9 3 5 1 7
def clause : Clause := [[(1,[135, 679]), (-1,[157, 369]), (-1,[137, 569]), (-1,[357, 169])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C204

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause, C63.clause, C64.clause, C65.clause, C66.clause, C67.clause, C68.clause, C69.clause, C70.clause, C71.clause, C72.clause, C73.clause, C74.clause, C75.clause, C76.clause, C77.clause, C78.clause, C79.clause, C80.clause, C81.clause, C82.clause, C83.clause, C84.clause, C85.clause, C86.clause, C87.clause, C88.clause, C89.clause, C90.clause, C91.clause, C92.clause, C93.clause, C94.clause, C95.clause, C96.clause, C97.clause, C98.clause, C99.clause, C100.clause, C101.clause, C102.clause, C103.clause, C104.clause, C105.clause, C106.clause, C107.clause, C108.clause, C109.clause, C110.clause, C111.clause, C112.clause, C113.clause, C114.clause, C115.clause, C116.clause, C117.clause, C118.clause, C119.clause, C120.clause, C121.clause, C122.clause, C123.clause, C124.clause, C125.clause, C126.clause, C127.clause, C128.clause, C129.clause, C130.clause, C131.clause, C132.clause, C133.clause, C134.clause, C135.clause, C136.clause, C137.clause, C138.clause, C139.clause, C140.clause, C141.clause, C142.clause, C143.clause, C144.clause, C145.clause, C146.clause, C147.clause, C148.clause, C149.clause, C150.clause, C151.clause, C152.clause, C153.clause, C154.clause, C155.clause, C156.clause, C157.clause, C158.clause, C159.clause, C160.clause, C161.clause, C162.clause, C163.clause, C164.clause, C165.clause, C166.clause, C167.clause, C168.clause, C169.clause, C170.clause, C171.clause, C172.clause, C173.clause, C174.clause, C175.clause, C176.clause, C177.clause, C178.clause, C179.clause, C180.clause, C181.clause, C182.clause, C183.clause, C184.clause, C185.clause, C186.clause, C187.clause, C188.clause, C189.clause, C190.clause, C191.clause, C192.clause, C193.clause, C194.clause, C195.clause, C196.clause, C197.clause, C198.clause, C199.clause, C200.clause, C201.clause, C202.clause, C203.clause, C204.clause]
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
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel true (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel false (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel false (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel true (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel true (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel false (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel true (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel true (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel true (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel true (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel false (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel true (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel false (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel false (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel false (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel true (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel true (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel true (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel false (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel false (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel false (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel false (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel true (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel true (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel true (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel true (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel false (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel false (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel true (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel true (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel true (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel true (by decide) (by decide +kernel)),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel false (by decide) (by decide +kernel)),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel true (by decide) (by decide +kernel)),
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel false (by decide) (by decide +kernel)),
    (by rw [← C37.index_eq]; exact equation_clause hs C37.rel false (by decide) (by decide +kernel)),
    (by rw [← C38.index_eq]; exact equation_clause hs C38.rel true (by decide) (by decide +kernel)),
    (by rw [← C39.index_eq]; exact equation_clause hs C39.rel true (by decide) (by decide +kernel)),
    (by rw [← C40.index_eq]; exact equation_clause hs C40.rel true (by decide) (by decide +kernel)),
    (by rw [← C41.index_eq]; exact equation_clause hs C41.rel false (by decide) (by decide +kernel)),
    (by rw [← C42.index_eq]; exact equation_clause hs C42.rel false (by decide) (by decide +kernel)),
    (by rw [← C43.index_eq]; exact equation_clause hs C43.rel false (by decide) (by decide +kernel)),
    (by rw [← C44.index_eq]; exact equation_clause hs C44.rel true (by decide) (by decide +kernel)),
    (by rw [← C45.index_eq]; exact equation_clause hs C45.rel true (by decide) (by decide +kernel)),
    (by rw [← C46.index_eq]; exact equation_clause hs C46.rel true (by decide) (by decide +kernel)),
    (by rw [← C47.index_eq]; exact equation_clause hs C47.rel true (by decide) (by decide +kernel)),
    (by rw [← C48.index_eq]; exact equation_clause hs C48.rel true (by decide) (by decide +kernel)),
    (by rw [← C49.index_eq]; exact equation_clause hs C49.rel true (by decide) (by decide +kernel)),
    (by rw [← C50.index_eq]; exact equation_clause hs C50.rel true (by decide) (by decide +kernel)),
    (by rw [← C51.index_eq]; exact equation_clause hs C51.rel true (by decide) (by decide +kernel)),
    (by rw [← C52.index_eq]; exact equation_clause hs C52.rel false (by decide) (by decide +kernel)),
    (by rw [← C53.index_eq]; exact equation_clause hs C53.rel true (by decide) (by decide +kernel)),
    (by rw [← C54.index_eq]; exact equation_clause hs C54.rel true (by decide) (by decide +kernel)),
    (by rw [← C55.index_eq]; exact equation_clause hs C55.rel false (by decide) (by decide +kernel)),
    (by rw [← C56.index_eq]; exact equation_clause hs C56.rel false (by decide) (by decide +kernel)),
    (by rw [← C57.index_eq]; exact equation_clause hs C57.rel true (by decide) (by decide +kernel)),
    (by rw [← C58.index_eq]; exact equation_clause hs C58.rel false (by decide) (by decide +kernel)),
    (by rw [← C59.index_eq]; exact equation_clause hs C59.rel true (by decide) (by decide +kernel)),
    (by rw [← C60.index_eq]; exact equation_clause hs C60.rel true (by decide) (by decide +kernel)),
    (by rw [← C61.index_eq]; exact equation_clause hs C61.rel true (by decide) (by decide +kernel)),
    (by rw [← C62.index_eq]; exact equation_clause hs C62.rel true (by decide) (by decide +kernel)),
    (by rw [← C63.index_eq]; exact equation_clause hs C63.rel false (by decide) (by decide +kernel)),
    (by rw [← C64.index_eq]; exact equation_clause hs C64.rel false (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (0,1,9,5,4) false (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (4,8,3,2,6) false (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (2,3,8,7,9) true (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (7,8,3,6,1) false (by decide +kernel) (by decide +kernel),
    signed_clause hs C69.terms (by
      have hO := p.occupied_ear 3 1 (by decide) (triangleTests_sound (a := 8) (b := 4) (c := 5) (x := 7) hs (by decide +kernel))
      have hcap := p.other_ear_area_lt (p.interior 2).2.1 (p.interior 3).2.2.2 (i := 3) (j := 0) (by decide) hO
      change sarea (W 0) (W 2) (W 3) < 249/1000 at hcap
      norm_num [C69.terms,SignedPoly.evaluate,Bracket.eval]
      linarith only [hcap]) (by decide +kernel),
    signed_clause hs C70.terms (by
      have hO := p.occupied_ear 3 1 (by decide) (triangleTests_sound (a := 8) (b := 4) (c := 5) (x := 7) hs (by decide +kernel))
      have hcap := p.other_ear_area_lt (p.interior 2).2.1 (p.interior 3).2.2.2 (i := 3) (j := 4) (by decide) hO
      change sarea (W 4) (W 5) (W 9) < 249/1000 at hcap
      norm_num [C70.terms,SignedPoly.evaluate,Bracket.eval]
      linarith only [hcap]) (by decide +kernel),
    signed_clause hs C71.terms (by
      have hO := p.occupied_ear 3 1 (by decide) (triangleTests_sound (a := 8) (b := 4) (c := 5) (x := 7) hs (by decide +kernel))
      have hcap := p.other_ear_area_lt (p.interior 2).2.1 (p.interior 3).2.2.2 (i := 3) (j := 7) (by decide) hO
      change sarea (W 1) (W 0) (W 2) < 249/1000 at hcap
      norm_num [C71.terms,SignedPoly.evaluate,Bracket.eval]
      linarith only [hcap]) (by decide +kernel),
    signed_clause hs C72.terms (by
      have hS := p.triangle_spread (i := 1) (j := 4) (k := 6) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 2) (b := 4) (c := 9) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 2) (b := 4) (c := 9) (x := 7) hs (by decide +kernel)) (Or.inr ⟨Bracket.read_sound (b := (6,7,2)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,4)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,9)) (sg := true) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 4)|+|sarea (W 6) (W 7) (W 9)| ≤ sarea (W 2) (W 4) (W 9) at hS
      have hb : 0 < sarea (W 6) (W 7) (W 4) := Bracket.read_sound (b := (6,7,4)) (sg := true) hs (by decide +kernel)
      have hc : 0 < sarea (W 6) (W 7) (W 9) := Bracket.read_sound (b := (6,7,9)) (sg := true) hs (by decide +kernel)
      rw [abs_of_pos hb,abs_of_pos hc] at hS
      norm_num [C72.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 4) (W 6) (W 7),sarea_cycle (W 9) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    (by rw [← C73.index_eq]; exact equation_clause hs C73.rel true (by decide) (by decide +kernel)),
    (by rw [← C74.index_eq]; exact equation_clause hs C74.rel true (by decide) (by decide +kernel)),
    (by rw [← C75.index_eq]; exact equation_clause hs C75.rel true (by decide) (by decide +kernel)),
    (by rw [← C76.index_eq]; exact equation_clause hs C76.rel true (by decide) (by decide +kernel)),
    (by rw [← C77.index_eq]; exact equation_clause hs C77.rel false (by decide) (by decide +kernel)),
    (by rw [← C78.index_eq]; exact equation_clause hs C78.rel false (by decide) (by decide +kernel)),
    (by rw [← C79.index_eq]; exact equation_clause hs C79.rel false (by decide) (by decide +kernel)),
    (by rw [← C80.index_eq]; exact equation_clause hs C80.rel true (by decide) (by decide +kernel)),
    (by rw [← C81.index_eq]; exact equation_clause hs C81.rel true (by decide) (by decide +kernel)),
    (by rw [← C82.index_eq]; exact equation_clause hs C82.rel true (by decide) (by decide +kernel)),
    (by rw [← C83.index_eq]; exact equation_clause hs C83.rel true (by decide) (by decide +kernel)),
    (by rw [← C84.index_eq]; exact equation_clause hs C84.rel true (by decide) (by decide +kernel)),
    (by rw [← C85.index_eq]; exact equation_clause hs C85.rel true (by decide) (by decide +kernel)),
    (by rw [← C86.index_eq]; exact equation_clause hs C86.rel true (by decide) (by decide +kernel)),
    (by rw [← C87.index_eq]; exact equation_clause hs C87.rel true (by decide) (by decide +kernel)),
    (by rw [← C88.index_eq]; exact equation_clause hs C88.rel true (by decide) (by decide +kernel)),
    (by rw [← C89.index_eq]; exact equation_clause hs C89.rel true (by decide) (by decide +kernel)),
    (by rw [← C90.index_eq]; exact equation_clause hs C90.rel true (by decide) (by decide +kernel)),
    (by rw [← C91.index_eq]; exact equation_clause hs C91.rel true (by decide) (by decide +kernel)),
    (by rw [← C92.index_eq]; exact equation_clause hs C92.rel false (by decide) (by decide +kernel)),
    (by rw [← C93.index_eq]; exact equation_clause hs C93.rel false (by decide) (by decide +kernel)),
    (by rw [← C94.index_eq]; exact equation_clause hs C94.rel true (by decide) (by decide +kernel)),
    (by rw [← C95.index_eq]; exact equation_clause hs C95.rel true (by decide) (by decide +kernel)),
    (by rw [← C96.index_eq]; exact equation_clause hs C96.rel true (by decide) (by decide +kernel)),
    (by rw [← C97.index_eq]; exact equation_clause hs C97.rel true (by decide) (by decide +kernel)),
    (by rw [← C98.index_eq]; exact equation_clause hs C98.rel false (by decide) (by decide +kernel)),
    (by rw [← C99.index_eq]; exact equation_clause hs C99.rel true (by decide) (by decide +kernel)),
    (by rw [← C100.index_eq]; exact equation_clause hs C100.rel false (by decide) (by decide +kernel)),
    (by rw [← C101.index_eq]; exact equation_clause hs C101.rel false (by decide) (by decide +kernel)),
    (by rw [← C102.index_eq]; exact equation_clause hs C102.rel false (by decide) (by decide +kernel)),
    (by rw [← C103.index_eq]; exact equation_clause hs C103.rel false (by decide) (by decide +kernel)),
    (by rw [← C104.index_eq]; exact equation_clause hs C104.rel true (by decide) (by decide +kernel)),
    (by rw [← C105.index_eq]; exact equation_clause hs C105.rel true (by decide) (by decide +kernel)),
    (by rw [← C106.index_eq]; exact equation_clause hs C106.rel false (by decide) (by decide +kernel)),
    (by rw [← C107.index_eq]; exact equation_clause hs C107.rel true (by decide) (by decide +kernel)),
    (by rw [← C108.index_eq]; exact equation_clause hs C108.rel true (by decide) (by decide +kernel)),
    (by rw [← C109.index_eq]; exact equation_clause hs C109.rel true (by decide) (by decide +kernel)),
    (by rw [← C110.index_eq]; exact equation_clause hs C110.rel false (by decide) (by decide +kernel)),
    (by rw [← C111.index_eq]; exact equation_clause hs C111.rel true (by decide) (by decide +kernel)),
    (by rw [← C112.index_eq]; exact equation_clause hs C112.rel false (by decide) (by decide +kernel)),
    (by rw [← C113.index_eq]; exact equation_clause hs C113.rel false (by decide) (by decide +kernel)),
    (by rw [← C114.index_eq]; exact equation_clause hs C114.rel true (by decide) (by decide +kernel)),
    (by rw [← C115.index_eq]; exact equation_clause hs C115.rel true (by decide) (by decide +kernel)),
    (by rw [← C116.index_eq]; exact equation_clause hs C116.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (0,1,9,5,7) false (by decide +kernel) (by decide +kernel),
    (by rw [← C118.index_eq]; exact equation_clause hs C118.rel true (by decide) (by decide +kernel)),
    (by rw [← C119.index_eq]; exact equation_clause hs C119.rel true (by decide) (by decide +kernel)),
    (by rw [← C120.index_eq]; exact equation_clause hs C120.rel true (by decide) (by decide +kernel)),
    (by rw [← C121.index_eq]; exact equation_clause hs C121.rel false (by decide) (by decide +kernel)),
    (by rw [← C122.index_eq]; exact equation_clause hs C122.rel true (by decide) (by decide +kernel)),
    (by rw [← C123.index_eq]; exact equation_clause hs C123.rel true (by decide) (by decide +kernel)),
    (by rw [← C124.index_eq]; exact equation_clause hs C124.rel true (by decide) (by decide +kernel)),
    (by rw [← C125.index_eq]; exact equation_clause hs C125.rel false (by decide) (by decide +kernel)),
    (by rw [← C126.index_eq]; exact equation_clause hs C126.rel false (by decide) (by decide +kernel)),
    (by rw [← C127.index_eq]; exact equation_clause hs C127.rel false (by decide) (by decide +kernel)),
    (by rw [← C128.index_eq]; exact equation_clause hs C128.rel false (by decide) (by decide +kernel)),
    (by rw [← C129.index_eq]; exact equation_clause hs C129.rel true (by decide) (by decide +kernel)),
    (by rw [← C130.index_eq]; exact equation_clause hs C130.rel true (by decide) (by decide +kernel)),
    (by rw [← C131.index_eq]; exact equation_clause hs C131.rel false (by decide) (by decide +kernel)),
    (by rw [← C132.index_eq]; exact equation_clause hs C132.rel true (by decide) (by decide +kernel)),
    (by rw [← C133.index_eq]; exact equation_clause hs C133.rel true (by decide) (by decide +kernel)),
    (by rw [← C134.index_eq]; exact equation_clause hs C134.rel false (by decide) (by decide +kernel)),
    (by rw [← C135.index_eq]; exact equation_clause hs C135.rel true (by decide) (by decide +kernel)),
    signed_clause hs C136.terms (by
      have h := p.upper_area.1
      norm_num [C136.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    (by rw [← C137.index_eq]; exact equation_clause hs C137.rel true (by decide) (by decide +kernel)),
    (by rw [← C138.index_eq]; exact equation_clause hs C138.rel false (by decide) (by decide +kernel)),
    (by rw [← C139.index_eq]; exact equation_clause hs C139.rel true (by decide) (by decide +kernel)),
    (by rw [← C140.index_eq]; exact equation_clause hs C140.rel false (by decide) (by decide +kernel)),
    (by rw [← C141.index_eq]; exact equation_clause hs C141.rel false (by decide) (by decide +kernel)),
    (by rw [← C142.index_eq]; exact equation_clause hs C142.rel true (by decide) (by decide +kernel)),
    (by rw [← C143.index_eq]; exact equation_clause hs C143.rel false (by decide) (by decide +kernel)),
    (by rw [← C144.index_eq]; exact equation_clause hs C144.rel false (by decide) (by decide +kernel)),
    (by rw [← C145.index_eq]; exact equation_clause hs C145.rel true (by decide) (by decide +kernel)),
    (by rw [← C146.index_eq]; exact equation_clause hs C146.rel true (by decide) (by decide +kernel)),
    (by rw [← C147.index_eq]; exact equation_clause hs C147.rel false (by decide) (by decide +kernel)),
    (by rw [← C148.index_eq]; exact equation_clause hs C148.rel false (by decide) (by decide +kernel)),
    (by rw [← C149.index_eq]; exact equation_clause hs C149.rel true (by decide) (by decide +kernel)),
    (by rw [← C150.index_eq]; exact equation_clause hs C150.rel false (by decide) (by decide +kernel)),
    (by rw [← C151.index_eq]; exact equation_clause hs C151.rel true (by decide) (by decide +kernel)),
    (by rw [← C152.index_eq]; exact equation_clause hs C152.rel false (by decide) (by decide +kernel)),
    (by rw [← C153.index_eq]; exact equation_clause hs C153.rel true (by decide) (by decide +kernel)),
    (by rw [← C154.index_eq]; exact equation_clause hs C154.rel true (by decide) (by decide +kernel)),
    (by rw [← C155.index_eq]; exact equation_clause hs C155.rel false (by decide) (by decide +kernel)),
    (by rw [← C156.index_eq]; exact equation_clause hs C156.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (4,5,9,1,6) true (by decide +kernel) (by decide +kernel),
    signed_clause hs C158.terms (by
      have h := p.upper_area.2
      norm_num [C158.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    (by rw [← C159.index_eq]; exact equation_clause hs C159.rel true (by decide) (by decide +kernel)),
    (by rw [← C160.index_eq]; exact equation_clause hs C160.rel false (by decide) (by decide +kernel)),
    (by rw [← C161.index_eq]; exact equation_clause hs C161.rel false (by decide) (by decide +kernel)),
    (by rw [← C162.index_eq]; exact equation_clause hs C162.rel true (by decide) (by decide +kernel)),
    (by rw [← C163.index_eq]; exact equation_clause hs C163.rel false (by decide) (by decide +kernel)),
    (by rw [← C164.index_eq]; exact equation_clause hs C164.rel true (by decide) (by decide +kernel)),
    (by rw [← C165.index_eq]; exact equation_clause hs C165.rel false (by decide) (by decide +kernel)),
    (by rw [← C166.index_eq]; exact equation_clause hs C166.rel false (by decide) (by decide +kernel)),
    (by rw [← C167.index_eq]; exact equation_clause hs C167.rel true (by decide) (by decide +kernel)),
    (by rw [← C168.index_eq]; exact equation_clause hs C168.rel true (by decide) (by decide +kernel)),
    (by rw [← C169.index_eq]; exact equation_clause hs C169.rel true (by decide) (by decide +kernel)),
    (by rw [← C170.index_eq]; exact equation_clause hs C170.rel true (by decide) (by decide +kernel)),
    (by rw [← C171.index_eq]; exact equation_clause hs C171.rel false (by decide) (by decide +kernel)),
    (by rw [← C172.index_eq]; exact equation_clause hs C172.rel false (by decide) (by decide +kernel)),
    (by rw [← C173.index_eq]; exact equation_clause hs C173.rel false (by decide) (by decide +kernel)),
    (by rw [← C174.index_eq]; exact equation_clause hs C174.rel true (by decide) (by decide +kernel)),
    (by rw [← C175.index_eq]; exact equation_clause hs C175.rel false (by decide) (by decide +kernel)),
    (by rw [← C176.index_eq]; exact equation_clause hs C176.rel true (by decide) (by decide +kernel)),
    (by rw [← C177.index_eq]; exact equation_clause hs C177.rel false (by decide) (by decide +kernel)),
    (by rw [← C178.index_eq]; exact equation_clause hs C178.rel true (by decide) (by decide +kernel)),
    (by rw [← C179.index_eq]; exact equation_clause hs C179.rel false (by decide) (by decide +kernel)),
    (by rw [← C180.index_eq]; exact equation_clause hs C180.rel true (by decide) (by decide +kernel)),
    (by rw [← C181.index_eq]; exact equation_clause hs C181.rel true (by decide) (by decide +kernel)),
    (by rw [← C182.index_eq]; exact equation_clause hs C182.rel true (by decide) (by decide +kernel)),
    (by rw [← C183.index_eq]; exact equation_clause hs C183.rel true (by decide) (by decide +kernel)),
    (by rw [← C184.index_eq]; exact equation_clause hs C184.rel true (by decide) (by decide +kernel)),
    (by rw [← C185.index_eq]; exact equation_clause hs C185.rel false (by decide) (by decide +kernel)),
    (by rw [← C186.index_eq]; exact equation_clause hs C186.rel true (by decide) (by decide +kernel)),
    (by rw [← C187.index_eq]; exact equation_clause hs C187.rel false (by decide) (by decide +kernel)),
    (by rw [← C188.index_eq]; exact equation_clause hs C188.rel true (by decide) (by decide +kernel)),
    (by rw [← C189.index_eq]; exact equation_clause hs C189.rel true (by decide) (by decide +kernel)),
    (by rw [← C190.index_eq]; exact equation_clause hs C190.rel true (by decide) (by decide +kernel)),
    (by rw [← C191.index_eq]; exact equation_clause hs C191.rel true (by decide) (by decide +kernel)),
    (by rw [← C192.index_eq]; exact equation_clause hs C192.rel true (by decide) (by decide +kernel)),
    (by rw [← C193.index_eq]; exact equation_clause hs C193.rel false (by decide) (by decide +kernel)),
    (by rw [← C194.index_eq]; exact equation_clause hs C194.rel false (by decide) (by decide +kernel)),
    (by rw [← C195.index_eq]; exact equation_clause hs C195.rel false (by decide) (by decide +kernel)),
    (by rw [← C196.index_eq]; exact equation_clause hs C196.rel false (by decide) (by decide +kernel)),
    (by rw [← C197.index_eq]; exact equation_clause hs C197.rel true (by decide) (by decide +kernel)),
    (by rw [← C198.index_eq]; exact equation_clause hs C198.rel false (by decide) (by decide +kernel)),
    (by rw [← C199.index_eq]; exact equation_clause hs C199.rel false (by decide) (by decide +kernel)),
    (by rw [← C200.index_eq]; exact equation_clause hs C200.rel false (by decide) (by decide +kernel)),
    (by rw [← C201.index_eq]; exact equation_clause hs C201.rel true (by decide) (by decide +kernel)),
    (by rw [← C202.index_eq]; exact equation_clause hs C202.rel false (by decide) (by decide +kernel)),
    (by rw [← C203.index_eq]; exact equation_clause hs C203.rel false (by decide) (by decide +kernel)),
    (by rw [← C204.index_eq]; exact equation_clause hs C204.rel false (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [10, 36], ⟨167, false, (55329/200000)⟩⟩, ⟨.polynomial 1, [11, 64, 57], ⟨146, false, (100899/200000)⟩⟩, ⟨.polynomial 2, [84, 76, 83, 79, 20], ⟨36, true, (20397/200000)⟩⟩, ⟨.polynomial 3, [71, 64, 69, 67, 9], ⟨234, true, (108087/1000000)⟩⟩, ⟨.polynomial 4, [68, 58, 67, 59, 12], ⟨126, true, (103239/1000000)⟩⟩, ⟨.polynomial 5, [1, 52, 73, 57, 8], ⟨235, true, (571/4000)⟩⟩, ⟨.polynomial 6, [74, 54, 72, 57, 20], ⟨138, true, (100951/1000000)⟩⟩, ⟨.polynomial 7, [83, 67, 82, 69, 31], ⟨479, true, (131143/1000000)⟩⟩]
def state0 : List Endpoint := [⟨479, true, (131143/1000000)⟩, ⟨138, true, (100951/1000000)⟩, ⟨235, true, (571/4000)⟩, ⟨126, true, (103239/1000000)⟩, ⟨234, true, (108087/1000000)⟩, ⟨36, true, (20397/200000)⟩, ⟨146, false, (100899/200000)⟩, ⟨167, false, (55329/200000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [4, 41, 68, 56, 10], ⟨248, true, (114601/1000000)⟩⟩, ⟨.polynomial 9, [0, 47, 69, 48, 9], ⟨245, true, (293179/1000000)⟩⟩, ⟨.polynomial 10, [4, 49, 0, 55, 14], ⟨258, true, (59629/500000)⟩⟩, ⟨.polynomial 11, [5, 49, 68, 63, 22], ⟨359, true, (132053/1000000)⟩⟩, ⟨.polynomial 12, [1, 50, 69, 51, 23], ⟨589, true, (64443/500000)⟩⟩, ⟨.polynomial 13, [60, 52, 58, 54, 17], ⟨158, true, (237343/1000000)⟩⟩, ⟨.polynomial 14, [98, 51, 85, 78, 31], ⟨129, true, (243/2500)⟩⟩, ⟨.polynomial 15, [95, 46, 86, 62, 30], ⟨139, true, (100951/1000000)⟩⟩]
def state1 : List Endpoint := [⟨139, true, (100951/1000000)⟩, ⟨129, true, (243/2500)⟩, ⟨158, true, (237343/1000000)⟩, ⟨589, true, (64443/500000)⟩, ⟨359, true, (132053/1000000)⟩, ⟨258, true, (59629/500000)⟩, ⟨245, true, (293179/1000000)⟩, ⟨248, true, (114601/1000000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 16, [75, 60, 11, 63, 29], ⟨156, true, (21657/200000)⟩⟩, ⟨.polynomial 17, [80, 61, 12, 67, 15], ⟨236, true, (4341/40000)⟩⟩, ⟨.polynomial 18, [81, 45, 13, 53, 16], ⟨268, true, (4341/40000)⟩⟩, ⟨.polynomial 19, [79, 50, 4, 57, 26], ⟨149, true, (97719/1000000)⟩⟩, ⟨.polynomial 20, [60, 99, 50, 102, 54, 101, 21], ⟨37, true, (168051/1000000)⟩⟩, ⟨.polynomial 21, [68, 84, 4, 17, 65, 11, 31], ⟨356, true, (183697/1000000)⟩⟩, ⟨.polynomial 22, [69, 84, 54, 18, 68, 86, 33], ⟨137, true, (167063/1000000)⟩⟩, ⟨.polynomial 23, [67, 83, 49, 19, 7, 86, 33], ⟨369, true, (117239/1000000)⟩⟩]
def state2 : List Endpoint := [⟨369, true, (117239/1000000)⟩, ⟨137, true, (167063/1000000)⟩, ⟨356, true, (183697/1000000)⟩, ⟨37, true, (168051/1000000)⟩, ⟨149, true, (97719/1000000)⟩, ⟨268, true, (4341/40000)⟩, ⟨236, true, (4341/40000)⟩, ⟨156, true, (21657/200000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 24, [54, 84, 11, 86, 53, 15, 35], ⟨789, true, (31589/250000)⟩⟩, ⟨.polynomial 25, [76, 79, 69, 85, 75, 10, 37], ⟨146, true, (175753/1000000)⟩⟩, ⟨.polynomial 26, [73, 80, 70, 83, 4, 11, 38], ⟨156, true, (22439/200000)⟩⟩, ⟨.polynomial 27, [113, 73, 89, 108, 103, 21, 31], ⟨27, true, (74019/500000)⟩⟩, ⟨.polynomial 28, [106, 72, 102, 79, 105, 75, 48], ⟨456, true, (40647/250000)⟩⟩, ⟨.polynomial 29, [103, 6, 99, 76, 102, 73, 49], ⟨567, true, (31123/250000)⟩⟩, ⟨.polynomial 30, [93, 14, 84, 81, 90, 74, 43], ⟨469, true, (25263/125000)⟩⟩, ⟨.polynomial 31, [89, 15, 85, 78, 88, 75, 44], ⟨569, true, (14397/125000)⟩⟩]
def state3 : List Endpoint := [⟨569, true, (14397/125000)⟩, ⟨469, true, (25263/125000)⟩, ⟨567, true, (31123/250000)⟩, ⟨456, true, (40647/250000)⟩, ⟨27, true, (74019/500000)⟩, ⟨156, true, (22439/200000)⟩, ⟨146, true, (175753/1000000)⟩, ⟨789, true, (31589/250000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.polynomial 32, [3, 25, 67, 79, 71, 76, 35], ⟨568, true, (37513/200000)⟩⟩, ⟨.polynomial 33, [71, 100, 90, 82, 93, 79, 44], ⟨379, true, (71839/500000)⟩⟩, ⟨.polynomial 34, [25, 63, 87, 74, 94, 64, 34], ⟨257, true, (145161/1000000)⟩⟩, ⟨.polynomial 35, [31, 21, 99, 80, 103, 74, 38], ⟨258, true, (95857/500000)⟩⟩, ⟨.polynomial 36, [99, 66, 72, 0, 98, 3, 37], ⟨267, true, (65099/500000)⟩⟩, ⟨.polynomial 37, [87, 67, 73, 82, 86, 4, 38], ⟨367, true, (55337/500000)⟩⟩, ⟨.polynomial 38, [18, 19, 23, 73, 98, 65, 48], ⟨689, true, (4667/40000)⟩⟩, ⟨.polynomial 39, [121, 69, 117, 82, 120, 73, 43], ⟨78, true, (42801/250000)⟩⟩]
def state4 : List Endpoint := [⟨78, true, (42801/250000)⟩, ⟨689, true, (4667/40000)⟩, ⟨367, true, (55337/500000)⟩, ⟨267, true, (65099/500000)⟩, ⟨258, true, (95857/500000)⟩, ⟨257, true, (145161/1000000)⟩, ⟨379, true, (71839/500000)⟩, ⟨568, true, (37513/200000)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def kept5 : List Endpoint := [⟨78, true, (42801/250000)⟩, ⟨689, true, (4667/40000)⟩, ⟨367, true, (55337/500000)⟩, ⟨267, true, (65099/500000)⟩, ⟨257, true, (145161/1000000)⟩, ⟨379, true, (71839/500000)⟩, ⟨568, true, (37513/200000)⟩, ⟨569, true, (14397/125000)⟩, ⟨469, true, (25263/125000)⟩, ⟨567, true, (31123/250000)⟩, ⟨456, true, (40647/250000)⟩, ⟨27, true, (74019/500000)⟩, ⟨156, true, (22439/200000)⟩, ⟨146, true, (175753/1000000)⟩, ⟨789, true, (31589/250000)⟩, ⟨369, true, (117239/1000000)⟩, ⟨356, true, (183697/1000000)⟩, ⟨37, true, (168051/1000000)⟩, ⟨149, true, (97719/1000000)⟩, ⟨268, true, (4341/40000)⟩, ⟨236, true, (4341/40000)⟩, ⟨139, true, (100951/1000000)⟩, ⟨129, true, (243/2500)⟩, ⟨359, true, (132053/1000000)⟩, ⟨479, true, (131143/1000000)⟩, ⟨138, true, (100951/1000000)⟩, ⟨126, true, (103239/1000000)⟩, ⟨234, true, (108087/1000000)⟩, ⟨36, true, (20397/200000)⟩, ⟨167, false, (55329/200000)⟩, ⟨489, false, (43898356731/63001000000)⟩, ⟨458, false, (1298235891/2761000000)⟩, ⟨349, false, (52059629949/63001000000)⟩, ⟨134, false, (220/251)⟩, ⟨345, false, (141208199/251000000)⟩, ⟨289, false, (220/251)⟩, ⟨128, false, (52743206361/63001000000)⟩, ⟨259, false, (189/251)⟩, ⟨249, false, (220/251)⟩, ⟨248, false, (41580/63001)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨234, false, (41580/63001)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (2908323117/3465055000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (26266112273/31500500000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨189, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (279/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨389, true, (93/1000)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (109791801/251000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨346, true, (279/1000)⟩, ⟨134, true, (109791801/251000000)⟩, ⟨345, true, (279/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨259, true, (279/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨239, true, (279/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨35, true, (2605761437727/5500000000000)⟩, ⟨28, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked5 : references state4 [0, 1, 2, 3, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 18, 19, 20, 21, 22, 24, 25, 28, 32, 33, 35, 36, 37, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 67, 68, 70, 71, 74, 76, 78, 79, 80, 81, 82, 83, 84, 86, 87, 88, 89, 90, 91, 92, 94, 97, 98, 100, 102, 104, 105, 106, 109, 110, 111, 112, 114, 116, 117, 119, 121, 123, 124, 125, 127] = some kept5 := by decide +kernel

def steps5 : List Step := [⟨.polynomial 40, [27, 14, 78, 66, 81, 59, 32], ⟨278, true, (63017/500000)⟩⟩, ⟨.polynomial 41, [62, 0, 77, 60, 79, 58, 42], ⟨789, true, (14813/100000)⟩⟩, ⟨.polynomial 42, [66, 68, 71, 61, 75, 59, 36], ⟨178, true, (82517/500000)⟩⟩, ⟨.polynomial 43, [13, 69, 19, 62, 75, 60, 37], ⟨678, true, (20673/200000)⟩⟩, ⟨.polynomial 44, [15, 92, 83], ⟨24, true, (167019/500000)⟩⟩, ⟨.polynomial 45, [22, 93, 76], ⟨34, true, (354051/1000000)⟩⟩, ⟨.polynomial 46, [95, 93, 16], ⟨45, true, (87147/250000)⟩⟩, ⟨.polynomial 47, [96, 93, 20], ⟨14, true, (361753/1000000)⟩⟩]
def state5 : List Endpoint := [⟨14, true, (361753/1000000)⟩, ⟨45, true, (87147/250000)⟩, ⟨34, true, (354051/1000000)⟩, ⟨24, true, (167019/500000)⟩, ⟨678, true, (20673/200000)⟩, ⟨178, true, (82517/500000)⟩, ⟨789, true, (14813/100000)⟩, ⟨278, true, (63017/500000)⟩] ++ kept5
theorem checked5 : replayWithCorners facts clauses kept5 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.polynomial 48, [96, 8, 67], ⟨48, true, (89301/250000)⟩⟩, ⟨.polynomial 49, [96, 93, 18], ⟨57, true, (77623/250000)⟩⟩, ⟨.polynomial 50, [97, 93, 16], ⟨58, true, (74713/200000)⟩⟩, ⟨.polynomial 51, [31, 37, 78], ⟨123, true, (76191/250000)⟩⟩, ⟨.polynomial 52, [32, 87, 27], ⟨239, true, (79691/250000)⟩⟩, ⟨.polynomial 53, [92, 17, 76], ⟨245, true, (331161/1000000)⟩⟩, ⟨.polynomial 54, [93, 17, 74], ⟨246, true, (158099/500000)⟩⟩, ⟨.polynomial 55, [53, 90, 23], ⟨246, false, (581391/1000000)⟩⟩]
def state6 : List Endpoint := [⟨246, false, (581391/1000000)⟩, ⟨246, true, (158099/500000)⟩, ⟨245, true, (331161/1000000)⟩, ⟨239, true, (79691/250000)⟩, ⟨123, true, (76191/250000)⟩, ⟨58, true, (74713/200000)⟩, ⟨57, true, (77623/250000)⟩, ⟨48, true, (89301/250000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.polynomial 56, [95, 54, 40], ⟨279, false, (10193/15625)⟩⟩, ⟨.polynomial 57, [94, 43, 29], ⟨125, true, (154217/500000)⟩⟩, ⟨.polynomial 58, [95, 93, 25], ⟨259, true, (37647/125000)⟩⟩, ⟨.polynomial 59, [45, 22, 75], ⟨127, true, (326437/1000000)⟩⟩, ⟨.polynomial 60, [46, 39, 75], ⟨128, true, (76191/250000)⟩⟩, ⟨.polynomial 61, [40, 96, 22], ⟨289, true, (1591/5000)⟩⟩, ⟨.polynomial 62, [93, 24, 82], ⟨346, true, (148337/500000)⟩⟩, ⟨.polynomial 63, [94, 28, 47], ⟨349, true, (367821/1000000)⟩⟩]
def state7 : List Endpoint := [⟨349, true, (367821/1000000)⟩, ⟨346, true, (148337/500000)⟩, ⟨289, true, (1591/5000)⟩, ⟨128, true, (76191/250000)⟩, ⟨127, true, (326437/1000000)⟩, ⟨259, true, (37647/125000)⟩, ⟨125, true, (154217/500000)⟩, ⟨279, false, (10193/15625)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.polynomial 64, [84, 83, 20], ⟨468, true, (57873/200000)⟩⟩, ⟨.polynomial 65, [17, 72], ⟨15, true, (23551/200000)⟩⟩, ⟨.polynomial 66, [1, 10], ⟨248, true, (124913/1000000)⟩⟩, ⟨.polynomial 67, [14, 10], ⟨237, true, (28873/250000)⟩⟩, ⟨.polynomial 68, [25, 57], ⟨678, true, (30101/250000)⟩⟩, ⟨.polynomial 69, [], ⟨23, false, (249/1000)⟩⟩, ⟨.polynomial 70, [], ⟨459, false, (249/1000)⟩⟩, ⟨.polynomial 71, [], ⟨12, false, (249/1000)⟩⟩]
def state8 : List Endpoint := [⟨12, false, (249/1000)⟩, ⟨459, false, (249/1000)⟩, ⟨23, false, (249/1000)⟩, ⟨678, true, (30101/250000)⟩, ⟨237, true, (28873/250000)⟩, ⟨248, true, (124913/1000000)⟩, ⟨15, true, (23551/200000)⟩, ⟨468, true, (57873/200000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def steps9 : List Step := [⟨.barycentric ⟨(0,2,4), 7, 0,5, false⟩, [85, 111, 120, 43, 84, 79], ⟨57, false, (597/1000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 7, 0,1, false⟩, [86, 112, 121, 44, 1, 79], ⟨17, false, (58357/100000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 7, 4,1, false⟩, [87, 113, 122, 45, 26, 114], ⟨147, true, (142297/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 7, 5,1, false⟩, [86, 106, 123, 52, 9, 104, 99], ⟨157, true, (154567/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [86, 52, 123, 64, 121, 57, 94], ⟨169, true, (93843/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 0,2, true⟩, [86, 104, 123, 65, 7, 5], ⟨26, false, (106957/500000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,5, false⟩, [87, 105, 124, 66, 31, 112, 102], ⟨456, true, (177133/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 5,7, true⟩, [88, 106, 125, 67, 29, 107, 3], ⟨567, true, (3329/25000)⟩⟩]
def state9 : List Endpoint := [⟨567, true, (3329/25000)⟩, ⟨456, true, (177133/1000000)⟩, ⟨26, false, (106957/500000)⟩, ⟨169, true, (93843/1000000)⟩, ⟨157, true, (154567/1000000)⟩, ⟨147, true, (142297/1000000)⟩, ⟨17, false, (58357/100000)⟩, ⟨57, false, (597/1000)⟩] ++ state8
theorem checked9 : replayWithCorners facts clauses state8 steps9 = some state9 := by
  decide +kernel

def kept10 : List Endpoint := [⟨567, true, (3329/25000)⟩, ⟨456, true, (177133/1000000)⟩, ⟨26, false, (106957/500000)⟩, ⟨169, true, (93843/1000000)⟩, ⟨147, true, (142297/1000000)⟩, ⟨17, false, (58357/100000)⟩, ⟨57, false, (597/1000)⟩, ⟨12, false, (249/1000)⟩, ⟨459, false, (249/1000)⟩, ⟨678, true, (30101/250000)⟩, ⟨237, true, (28873/250000)⟩, ⟨248, true, (124913/1000000)⟩, ⟨349, true, (367821/1000000)⟩, ⟨346, true, (148337/500000)⟩, ⟨289, true, (1591/5000)⟩, ⟨128, true, (76191/250000)⟩, ⟨127, true, (326437/1000000)⟩, ⟨259, true, (37647/125000)⟩, ⟨125, true, (154217/500000)⟩, ⟨246, false, (581391/1000000)⟩, ⟨246, true, (158099/500000)⟩, ⟨245, true, (331161/1000000)⟩, ⟨239, true, (79691/250000)⟩, ⟨123, true, (76191/250000)⟩, ⟨58, true, (74713/200000)⟩, ⟨48, true, (89301/250000)⟩, ⟨14, true, (361753/1000000)⟩, ⟨34, true, (354051/1000000)⟩, ⟨24, true, (167019/500000)⟩, ⟨789, true, (14813/100000)⟩, ⟨278, true, (63017/500000)⟩, ⟨267, true, (65099/500000)⟩, ⟨568, true, (37513/200000)⟩, ⟨156, true, (22439/200000)⟩, ⟨146, true, (175753/1000000)⟩, ⟨369, true, (117239/1000000)⟩, ⟨356, true, (183697/1000000)⟩, ⟨149, true, (97719/1000000)⟩, ⟨129, true, (243/2500)⟩, ⟨359, true, (132053/1000000)⟩, ⟨138, true, (100951/1000000)⟩, ⟨126, true, (103239/1000000)⟩, ⟨234, true, (108087/1000000)⟩, ⟨167, false, (55329/200000)⟩, ⟨489, false, (43898356731/63001000000)⟩, ⟨458, false, (1298235891/2761000000)⟩, ⟨349, false, (52059629949/63001000000)⟩, ⟨134, false, (220/251)⟩, ⟨345, false, (141208199/251000000)⟩, ⟨289, false, (220/251)⟩, ⟨128, false, (52743206361/63001000000)⟩, ⟨259, false, (189/251)⟩, ⟨249, false, (220/251)⟩, ⟨248, false, (41580/63001)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨234, false, (41580/63001)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (2908323117/3465055000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (26266112273/31500500000)⟩, ⟨24, false, (69/100)⟩, ⟨189, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (279/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨389, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (109791801/251000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (109791801/251000000)⟩, ⟨269, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨35, true, (2605761437727/5500000000000)⟩, ⟨28, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked10 : references state9 [0, 1, 2, 3, 5, 6, 7, 8, 9, 11, 12, 13, 16, 17, 18, 19, 20, 21, 22, 24, 25, 26, 27, 28, 29, 31, 32, 34, 35, 38, 39, 43, 46, 52, 53, 55, 56, 58, 62, 63, 65, 66, 67, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 107, 108, 109, 110, 111, 113, 115, 117, 118, 119, 120, 122, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134, 135] = some kept10 := by decide +kernel

def steps10 : List Step := [⟨.barycentric ⟨(0,4,5), 6, 0,8, false⟩, [61, 1, 94, 96, 25, 24], ⟨68, true, (49247/500000)⟩⟩, ⟨.barycentric ⟨(0,7,1), 6, 2,3, false⟩, [6, 70, 92, 94, 103, 24, 11], ⟨236, true, (130331/1000000)⟩⟩, ⟨.barycentric ⟨(0,7,1), 6, 2,8, false⟩, [7, 71, 93, 95, 101, 17, 32], ⟨268, true, (132011/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,9, false⟩, [60, 82, 44, 1, 90, 15, 40], ⟨469, true, (27999/125000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 8,9, false⟩, [61, 83, 45, 2, 18, 82, 71], ⟨689, true, (124733/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [59, 39, 46, 25, 95, 87, 45], ⟨368, true, (23967/250000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 5,9, false⟩, [60, 40, 47, 26, 23, 80, 77], ⟨569, true, (134743/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,8, false⟩, [61, 11, 23, 95, 97, 89, 47], ⟨378, true, (93843/1000000)⟩⟩]
def state10 : List Endpoint := [⟨378, true, (93843/1000000)⟩, ⟨569, true, (134743/1000000)⟩, ⟨368, true, (23967/250000)⟩, ⟨689, true, (124733/1000000)⟩, ⟨469, true, (27999/125000)⟩, ⟨268, true, (132011/1000000)⟩, ⟨236, true, (130331/1000000)⟩, ⟨68, true, (49247/500000)⟩] ++ kept10
theorem checked10 : replayWithCorners facts clauses kept10 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.barycentric ⟨(2,4,6), 7, 3,1, false⟩, [27, 81, 39, 96, 31, 55, 87], ⟨137, false, (266229/500000)⟩⟩, ⟨.barycentric ⟨(2,4,6), 7, 3,9, false⟩, [28, 82, 40, 97, 31, 55, 44], ⟨379, false, (246113/500000)⟩⟩, ⟨.barycentric ⟨(2,4,6), 7, 4,9, false⟩, [29, 83, 41, 98, 97, 6], ⟨479, true, (146843/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,6), 7, 5,9, false⟩, [30, 84, 42, 99, 28, 85, 4], ⟨579, true, (132977/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 0,1, true⟩, [64, 8, 97, 32, 112, 38, 104], ⟨16, true, (24303/200000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 2,4, true⟩, [65, 9, 98, 33, 65], ⟨246, false, (559503/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 2,1, true⟩, [66, 10, 99, 34, 103, 52], ⟨126, true, (108701/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 4,1, true⟩, [67, 11, 100, 35, 69, 52], ⟨146, false, (108011/250000)⟩⟩]
def state11 : List Endpoint := [⟨146, false, (108011/250000)⟩, ⟨126, true, (108701/1000000)⟩, ⟨246, false, (559503/1000000)⟩, ⟨16, true, (24303/200000)⟩, ⟨579, true, (132977/1000000)⟩, ⟨479, true, (146843/1000000)⟩, ⟨379, false, (246113/500000)⟩, ⟨137, false, (266229/500000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.barycentric ⟨(4,5,8), 7, 0,2, false⟩, [61, 86, 88, 92, 44, 117, 115], ⟨27, true, (88731/500000)⟩⟩, ⟨.barycentric ⟨(4,5,8), 7, 0,3, false⟩, [62, 87, 89, 93, 44, 115, 114], ⟨37, true, (27493/125000)⟩⟩, ⟨.barycentric ⟨(4,5,8), 7, 2,1, true⟩, [63, 88, 90, 94, 107, 36, 33], ⟨127, true, (15299/40000)⟩⟩, ⟨.barycentric ⟨(4,5,8), 7, 2,6, true⟩, [64, 89, 91, 95, 39, 105, 16], ⟨267, true, (144861/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,8), 7, 3,1, true⟩, [65, 90, 92, 96, 104, 101, 60], ⟨137, true, (234047/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,8), 7, 3,6, true⟩, [66, 91, 93, 97, 34, 57, 15], ⟨367, true, (30591/200000)⟩⟩, ⟨.barycentric ⟨(4,5,8), 7, 3,9, true⟩, [67, 92, 94, 98, 34, 61, 100], ⟨379, true, (155079/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,8), 7, 1,6, false⟩, [68, 93, 95, 99, 57, 56, 91], ⟨167, true, (113163/1000000)⟩⟩]
def state12 : List Endpoint := [⟨167, true, (113163/1000000)⟩, ⟨379, true, (155079/1000000)⟩, ⟨367, true, (30591/200000)⟩, ⟨137, true, (234047/1000000)⟩, ⟨267, true, (144861/1000000)⟩, ⟨127, true, (15299/40000)⟩, ⟨37, true, (27493/125000)⟩, ⟨27, true, (88731/500000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def kept13 : List Endpoint := [⟨167, true, (113163/1000000)⟩, ⟨379, true, (155079/1000000)⟩, ⟨367, true, (30591/200000)⟩, ⟨137, true, (234047/1000000)⟩, ⟨267, true, (144861/1000000)⟩, ⟨127, true, (15299/40000)⟩, ⟨37, true, (27493/125000)⟩, ⟨27, true, (88731/500000)⟩, ⟨146, false, (108011/250000)⟩, ⟨126, true, (108701/1000000)⟩, ⟨246, false, (559503/1000000)⟩, ⟨16, true, (24303/200000)⟩, ⟨579, true, (132977/1000000)⟩, ⟨479, true, (146843/1000000)⟩, ⟨379, false, (246113/500000)⟩, ⟨137, false, (266229/500000)⟩, ⟨378, true, (93843/1000000)⟩, ⟨569, true, (134743/1000000)⟩, ⟨689, true, (124733/1000000)⟩, ⟨469, true, (27999/125000)⟩, ⟨268, true, (132011/1000000)⟩, ⟨236, true, (130331/1000000)⟩, ⟨68, true, (49247/500000)⟩, ⟨567, true, (3329/25000)⟩, ⟨456, true, (177133/1000000)⟩, ⟨26, false, (106957/500000)⟩, ⟨169, true, (93843/1000000)⟩, ⟨147, true, (142297/1000000)⟩, ⟨57, false, (597/1000)⟩, ⟨12, false, (249/1000)⟩, ⟨459, false, (249/1000)⟩, ⟨678, true, (30101/250000)⟩, ⟨248, true, (124913/1000000)⟩, ⟨245, true, (331161/1000000)⟩, ⟨239, true, (79691/250000)⟩, ⟨48, true, (89301/250000)⟩, ⟨789, true, (14813/100000)⟩, ⟨568, true, (37513/200000)⟩, ⟨156, true, (22439/200000)⟩, ⟨146, true, (175753/1000000)⟩, ⟨369, true, (117239/1000000)⟩, ⟨149, true, (97719/1000000)⟩, ⟨129, true, (243/2500)⟩, ⟨234, true, (108087/1000000)⟩, ⟨167, false, (55329/200000)⟩, ⟨489, false, (43898356731/63001000000)⟩, ⟨458, false, (1298235891/2761000000)⟩, ⟨349, false, (52059629949/63001000000)⟩, ⟨134, false, (220/251)⟩, ⟨345, false, (141208199/251000000)⟩, ⟨289, false, (220/251)⟩, ⟨128, false, (52743206361/63001000000)⟩, ⟨259, false, (189/251)⟩, ⟨249, false, (220/251)⟩, ⟨248, false, (41580/63001)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨234, false, (41580/63001)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨39, false, (2908323117/3465055000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (26266112273/31500500000)⟩, ⟨24, false, (69/100)⟩, ⟨168, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (279/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (109791801/251000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨35, true, (2605761437727/5500000000000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked13 : references state12 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 30, 31, 32, 33, 35, 45, 46, 49, 53, 56, 57, 58, 59, 61, 62, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 86, 87, 88, 89, 90, 92, 94, 95, 96, 97, 98, 99, 100, 101, 103, 104, 105, 106, 107, 109, 110, 112, 114, 115, 116, 118, 119, 120, 121, 122, 124] = some kept13 := by decide +kernel

def steps13 : List Step := [⟨.barycentric ⟨(4,5,8), 7, 6,9, true⟩, [46, 68, 70, 74, 19, 17, 18], ⟨679, true, (18293/125000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 2,3, false⟩, [46, 37, 14, 71, 44, 85, 35], ⟨237, true, (126339/1000000)⟩⟩, ⟨.polynomial 0, [73, 2], ⟨124, true, (713013/1000000)⟩⟩, ⟨.polynomial 72, [74, 2], ⟨249, true, (373097/500000)⟩⟩, ⟨.polynomial 73, [11, 92, 87], ⟨24, true, (181731/500000)⟩⟩, ⟨.polynomial 74, [11, 93, 85], ⟨34, true, (50743/125000)⟩⟩, ⟨.polynomial 75, [95, 93, 30], ⟨45, true, (363133/1000000)⟩⟩, ⟨.polynomial 76, [96, 18, 46], ⟨14, true, (97567/250000)⟩⟩]
def state13 : List Endpoint := [⟨14, true, (97567/250000)⟩, ⟨45, true, (363133/1000000)⟩, ⟨34, true, (50743/125000)⟩, ⟨24, true, (181731/500000)⟩, ⟨249, true, (373097/500000)⟩, ⟨124, true, (713013/1000000)⟩, ⟨237, true, (126339/1000000)⟩, ⟨679, true, (18293/125000)⟩] ++ kept13
theorem checked13 : replayWithCorners facts clauses kept13 steps13 = some state13 := by
  decide +kernel

def steps14 : List Step := [⟨.polynomial 77, [95, 93, 31], ⟨57, true, (7979/25000)⟩⟩, ⟨.polynomial 78, [96, 31, 46], ⟨58, true, (379059/1000000)⟩⟩, ⟨.polynomial 79, [21, 95, 10], ⟨17, true, (163839/500000)⟩⟩, ⟨.polynomial 80, [32, 20, 87], ⟨123, true, (5188/15625)⟩⟩, ⟨.polynomial 81, [33, 93, 52], ⟨239, true, (34057/100000)⟩⟩, ⟨.polynomial 82, [96, 17, 84], ⟨246, true, (330861/1000000)⟩⟩, ⟨.polynomial 83, [67, 0, 95], ⟨469, false, (226317/500000)⟩⟩, ⟨.polynomial 84, [97, 24, 53], ⟨125, true, (39237/125000)⟩⟩]
def state14 : List Endpoint := [⟨125, true, (39237/125000)⟩, ⟨469, false, (226317/500000)⟩, ⟨246, true, (330861/1000000)⟩, ⟨239, true, (34057/100000)⟩, ⟨123, true, (5188/15625)⟩, ⟨17, true, (163839/500000)⟩, ⟨58, true, (379059/1000000)⟩, ⟨57, true, (7979/25000)⟩] ++ state13
theorem checked14 : replayWithCorners facts clauses state13 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.polynomial 85, [98, 97, 33], ⟨259, true, (320743/1000000)⟩⟩, ⟨.polynomial 86, [21, 98, 16], ⟨279, true, (76841/200000)⟩⟩, ⟨.polynomial 87, [38, 99, 36], ⟨289, true, (21859/62500)⟩⟩, ⟨.polynomial 88, [99, 22, 46], ⟨134, true, (14667/31250)⟩⟩, ⟨.polynomial 89, [100, 22, 91], ⟨346, true, (67791/200000)⟩⟩, ⟨.polynomial 90, [101, 22, 34], ⟨349, true, (197461/500000)⟩⟩, ⟨.polynomial 91, [93, 92, 53], ⟨468, true, (76601/250000)⟩⟩, ⟨.polynomial 92, [93, 36, 59], ⟨489, true, (387973/1000000)⟩⟩]
def state15 : List Endpoint := [⟨489, true, (387973/1000000)⟩, ⟨468, true, (76601/250000)⟩, ⟨349, true, (197461/500000)⟩, ⟨346, true, (67791/200000)⟩, ⟨134, true, (14667/31250)⟩, ⟨289, true, (21859/62500)⟩, ⟨279, true, (76841/200000)⟩, ⟨259, true, (320743/1000000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.polynomial 93, [19, 66, 116, 20, 79], ⟨29, true, (119481/1000000)⟩⟩, ⟨.polynomial 3, [13, 57, 109, 22, 76], ⟨234, true, (32187/250000)⟩⟩, ⟨.polynomial 4, [23, 107, 12, 68, 79], ⟨126, true, (22469/200000)⟩⟩, ⟨.polynomial 6, [15, 106, 111, 7, 86], ⟨138, true, (56461/500000)⟩⟩, ⟨.polynomial 94, [106, 44, 105, 0, 43], ⟨358, true, (19363/200000)⟩⟩, ⟨.polynomial 95, [22, 112, 117, 62, 95], ⟨457, true, (46789/500000)⟩⟩, ⟨.polynomial 96, [22, 113, 118, 27, 96], ⟨147, true, (148703/1000000)⟩⟩, ⟨.polynomial 8, [5, 7, 27, 110, 78], ⟨248, true, (144429/1000000)⟩⟩]
def state16 : List Endpoint := [⟨248, true, (144429/1000000)⟩, ⟨147, true, (148703/1000000)⟩, ⟨457, true, (46789/500000)⟩, ⟨358, true, (19363/200000)⟩, ⟨138, true, (56461/500000)⟩, ⟨126, true, (22469/200000)⟩, ⟨234, true, (32187/250000)⟩, ⟨29, true, (119481/1000000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.polynomial 97, [115, 51, 28, 103, 42], ⟨479, true, (161263/1000000)⟩⟩, ⟨.polynomial 14, [125, 74, 119, 30, 94], ⟨129, true, (100131/1000000)⟩⟩, ⟨.polynomial 16, [18, 110, 7, 112, 92], ⟨156, true, (118689/1000000)⟩⟩, ⟨.polynomial 98, [15, 61, 111, 76, 43], ⟨139, true, (122979/1000000)⟩⟩, ⟨.polynomial 99, [125, 118, 123, 22, 61], ⟨456, true, (7371/40000)⟩⟩, ⟨.polynomial 17, [23, 113, 10, 16, 45], ⟨236, true, (79679/500000)⟩⟩, ⟨.polynomial 100, [24, 56, 119, 15, 23], ⟨268, true, (15413/100000)⟩⟩, ⟨.polynomial 101, [123, 15, 20, 118, 93], ⟨389, true, (6497/62500)⟩⟩]
def state17 : List Endpoint := [⟨389, true, (6497/62500)⟩, ⟨268, true, (15413/100000)⟩, ⟨236, true, (79679/500000)⟩, ⟨456, true, (7371/40000)⟩, ⟨139, true, (122979/1000000)⟩, ⟨156, true, (118689/1000000)⟩, ⟨129, true, (100131/1000000)⟩, ⟨479, true, (161263/1000000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def kept18 : List Endpoint := [⟨389, true, (6497/62500)⟩, ⟨268, true, (15413/100000)⟩, ⟨236, true, (79679/500000)⟩, ⟨456, true, (7371/40000)⟩, ⟨139, true, (122979/1000000)⟩, ⟨156, true, (118689/1000000)⟩, ⟨129, true, (100131/1000000)⟩, ⟨479, true, (161263/1000000)⟩, ⟨248, true, (144429/1000000)⟩, ⟨147, true, (148703/1000000)⟩, ⟨457, true, (46789/500000)⟩, ⟨358, true, (19363/200000)⟩, ⟨138, true, (56461/500000)⟩, ⟨126, true, (22469/200000)⟩, ⟨234, true, (32187/250000)⟩, ⟨29, true, (119481/1000000)⟩, ⟨489, true, (387973/1000000)⟩, ⟨468, true, (76601/250000)⟩, ⟨349, true, (197461/500000)⟩, ⟨346, true, (67791/200000)⟩, ⟨134, true, (14667/31250)⟩, ⟨289, true, (21859/62500)⟩, ⟨279, true, (76841/200000)⟩, ⟨259, true, (320743/1000000)⟩, ⟨469, false, (226317/500000)⟩, ⟨246, true, (330861/1000000)⟩, ⟨239, true, (34057/100000)⟩, ⟨123, true, (5188/15625)⟩, ⟨17, true, (163839/500000)⟩, ⟨58, true, (379059/1000000)⟩, ⟨57, true, (7979/25000)⟩, ⟨45, true, (363133/1000000)⟩, ⟨34, true, (50743/125000)⟩, ⟨24, true, (181731/500000)⟩, ⟨249, true, (373097/500000)⟩, ⟨124, true, (713013/1000000)⟩, ⟨237, true, (126339/1000000)⟩, ⟨679, true, (18293/125000)⟩, ⟨137, true, (234047/1000000)⟩, ⟨127, true, (15299/40000)⟩, ⟨37, true, (27493/125000)⟩, ⟨246, false, (559503/1000000)⟩, ⟨16, true, (24303/200000)⟩, ⟨579, true, (132977/1000000)⟩, ⟨379, false, (246113/500000)⟩, ⟨378, true, (93843/1000000)⟩, ⟨689, true, (124733/1000000)⟩, ⟨26, false, (106957/500000)⟩, ⟨169, true, (93843/1000000)⟩, ⟨57, false, (597/1000)⟩, ⟨12, false, (249/1000)⟩, ⟨459, false, (249/1000)⟩, ⟨245, true, (331161/1000000)⟩, ⟨48, true, (89301/250000)⟩, ⟨167, false, (55329/200000)⟩, ⟨489, false, (43898356731/63001000000)⟩, ⟨458, false, (1298235891/2761000000)⟩, ⟨349, false, (52059629949/63001000000)⟩, ⟨134, false, (220/251)⟩, ⟨345, false, (141208199/251000000)⟩, ⟨289, false, (220/251)⟩, ⟨259, false, (189/251)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨234, false, (41580/63001)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨39, false, (2908323117/3465055000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (26266112273/31500500000)⟩, ⟨168, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (279/1000)⟩, ⟨145, true, (31/251)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (109791801/251000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨35, true, (2605761437727/5500000000000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked18 : references state17 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 25, 26, 27, 28, 29, 30, 31, 33, 34, 35, 36, 37, 38, 39, 43, 45, 46, 50, 51, 52, 54, 56, 58, 65, 66, 68, 69, 70, 73, 75, 84, 85, 86, 87, 88, 89, 90, 92, 93, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 107, 108, 109, 110, 111, 112, 113, 115, 116, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132] = some kept18 := by decide +kernel

def steps18 : List Step := [⟨.polynomial 102, [26, 79, 23, 18, 62], ⟨359, true, (180653/1000000)⟩⟩, ⟨.polynomial 19, [35, 77, 7, 80, 62], ⟨149, true, (104527/1000000)⟩⟩, ⟨.polynomial 103, [25, 18, 23, 81, 64], ⟨589, true, (179083/1000000)⟩⟩, ⟨.polynomial 104, [1, 49, 19, 51, 27], ⟨189, true, (109241/1000000)⟩⟩, ⟨.polynomial 105, [79, 36, 49, 35, 15, 97, 72], ⟨357, true, (107351/1000000)⟩⟩, ⟨.polynomial 21, [88, 30, 10, 19, 87, 57, 68], ⟨356, true, (217689/1000000)⟩⟩, ⟨.polynomial 23, [88, 40, 54, 20, 10, 31, 69], ⟨369, true, (139381/1000000)⟩⟩, ⟨.polynomial 24, [82, 41, 4, 95, 50, 15, 71], ⟨789, true, (30509/200000)⟩⟩]
def state18 : List Endpoint := [⟨789, true, (30509/200000)⟩, ⟨369, true, (139381/1000000)⟩, ⟨356, true, (217689/1000000)⟩, ⟨357, true, (107351/1000000)⟩, ⟨189, true, (109241/1000000)⟩, ⟨589, true, (179083/1000000)⟩, ⟨149, true, (104527/1000000)⟩, ⟨359, true, (180653/1000000)⟩] ++ kept18
theorem checked18 : replayWithCorners facts clauses kept18 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.polynomial 106, [82, 42, 4, 33, 56, 16, 71], ⟨689, true, (67937/500000)⟩⟩, ⟨.polynomial 107, [41, 95, 28, 24, 103, 35, 71], ⟨36, true, (125413/1000000)⟩⟩, ⟨.polynomial 108, [104, 31, 27, 25, 63, 96, 72], ⟨68, true, (58389/500000)⟩⟩, ⟨.polynomial 25, [31, 97, 93, 45, 30, 17, 76], ⟨146, true, (97601/500000)⟩⟩, ⟨.polynomial 26, [95, 98, 94, 35, 6, 18, 77], ⟨156, true, (61293/500000)⟩⟩, ⟨.polynomial 29, [105, 51, 103, 96, 43, 95, 84], ⟨567, true, (13959/100000)⟩⟩, ⟨.polynomial 109, [66, 26, 94, 41, 22, 97, 72], ⟨258, true, (13777/62500)⟩⟩, ⟨.polynomial 30, [40, 19, 101, 35, 49, 97, 81], ⟨469, true, (232933/1000000)⟩⟩]
def state19 : List Endpoint := [⟨469, true, (232933/1000000)⟩, ⟨258, true, (13777/62500)⟩, ⟨567, true, (13959/100000)⟩, ⟨156, true, (61293/500000)⟩, ⟨146, true, (97601/500000)⟩, ⟨68, true, (58389/500000)⟩, ⟨36, true, (125413/1000000)⟩, ⟨689, true, (67937/500000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.polynomial 32, [19, 28, 33, 99, 96, 98, 74], ⟨568, true, (12891/62500)⟩⟩, ⟨.polynomial 33, [96, 53, 40, 102, 51, 12, 81], ⟨379, true, (5511/31250)⟩⟩, ⟨.polynomial 34, [26, 61, 39, 28, 52, 93, 73], ⟨257, true, (174127/1000000)⟩⟩, ⟨.polynomial 110, [52, 94, 107, 48, 112, 4, 75], ⟨27, true, (95229/500000)⟩⟩, ⟨.polynomial 111, [34, 17, 54, 31, 46, 100, 77], ⟨258, true, (230317/1000000)⟩⟩, ⟨.polynomial 36, [46, 96, 99, 0, 109, 4, 77], ⟨267, true, (151787/1000000)⟩⟩, ⟨.polynomial 40, [36, 14, 56, 67, 48, 99, 79], ⟨278, true, (146839/1000000)⟩⟩, ⟨.polynomial 41, [102, 0, 46, 100, 57, 98, 87], ⟨789, true, (32719/200000)⟩⟩]
def state20 : List Endpoint := [⟨789, true, (32719/200000)⟩, ⟨278, true, (146839/1000000)⟩, ⟨267, true, (151787/1000000)⟩, ⟨258, true, (230317/1000000)⟩, ⟨27, true, (95229/500000)⟩, ⟨257, true, (174127/1000000)⟩, ⟨379, true, (5511/31250)⟩, ⟨568, true, (12891/62500)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.polynomial 42, [105, 69, 107, 101, 44, 99, 83], ⟨178, true, (170497/1000000)⟩⟩, ⟨.polynomial 112, [39, 1, 109, 47, 114, 32, 69], ⟨248, true, (145849/1000000)⟩⟩, ⟨.polynomial 113, [73, 120, 67], ⟨24, false, (680417/1000000)⟩⟩, ⟨.polynomial 44, [7, 120, 115], ⟨24, true, (188229/500000)⟩⟩, ⟨.polynomial 46, [122, 120, 31], ⟨45, true, (14811/40000)⟩⟩, ⟨.polynomial 47, [123, 71, 17], ⟨14, true, (409717/1000000)⟩⟩, ⟨.polynomial 49, [122, 120, 16], ⟨57, true, (32559/100000)⟩⟩, ⟨.polynomial 50, [123, 20, 14], ⟨58, true, (208017/500000)⟩⟩]
def state21 : List Endpoint := [⟨58, true, (208017/500000)⟩, ⟨57, true, (32559/100000)⟩, ⟨14, true, (409717/1000000)⟩, ⟨45, true, (14811/40000)⟩, ⟨24, true, (188229/500000)⟩, ⟨24, false, (680417/1000000)⟩, ⟨248, true, (145849/1000000)⟩, ⟨178, true, (170497/1000000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def kept22 : List Endpoint := [⟨58, true, (208017/500000)⟩, ⟨57, true, (32559/100000)⟩, ⟨14, true, (409717/1000000)⟩, ⟨45, true, (14811/40000)⟩, ⟨24, true, (188229/500000)⟩, ⟨24, false, (680417/1000000)⟩, ⟨248, true, (145849/1000000)⟩, ⟨178, true, (170497/1000000)⟩, ⟨789, true, (32719/200000)⟩, ⟨267, true, (151787/1000000)⟩, ⟨27, true, (95229/500000)⟩, ⟨257, true, (174127/1000000)⟩, ⟨379, true, (5511/31250)⟩, ⟨469, true, (232933/1000000)⟩, ⟨156, true, (61293/500000)⟩, ⟨146, true, (97601/500000)⟩, ⟨36, true, (125413/1000000)⟩, ⟨689, true, (67937/500000)⟩, ⟨369, true, (139381/1000000)⟩, ⟨356, true, (217689/1000000)⟩, ⟨357, true, (107351/1000000)⟩, ⟨189, true, (109241/1000000)⟩, ⟨149, true, (104527/1000000)⟩, ⟨359, true, (180653/1000000)⟩, ⟨389, true, (6497/62500)⟩, ⟨268, true, (15413/100000)⟩, ⟨236, true, (79679/500000)⟩, ⟨139, true, (122979/1000000)⟩, ⟨129, true, (100131/1000000)⟩, ⟨479, true, (161263/1000000)⟩, ⟨147, true, (148703/1000000)⟩, ⟨457, true, (46789/500000)⟩, ⟨138, true, (56461/500000)⟩, ⟨126, true, (22469/200000)⟩, ⟨234, true, (32187/250000)⟩, ⟨346, true, (67791/200000)⟩, ⟨259, true, (320743/1000000)⟩, ⟨17, true, (163839/500000)⟩, ⟨34, true, (50743/125000)⟩, ⟨249, true, (373097/500000)⟩, ⟨124, true, (713013/1000000)⟩, ⟨679, true, (18293/125000)⟩, ⟨137, true, (234047/1000000)⟩, ⟨127, true, (15299/40000)⟩, ⟨37, true, (27493/125000)⟩, ⟨16, true, (24303/200000)⟩, ⟨26, false, (106957/500000)⟩, ⟨57, false, (597/1000)⟩, ⟨12, false, (249/1000)⟩, ⟨459, false, (249/1000)⟩, ⟨167, false, (55329/200000)⟩, ⟨489, false, (43898356731/63001000000)⟩, ⟨458, false, (1298235891/2761000000)⟩, ⟨349, false, (52059629949/63001000000)⟩, ⟨134, false, (220/251)⟩, ⟨345, false, (141208199/251000000)⟩, ⟨289, false, (220/251)⟩, ⟨259, false, (189/251)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨234, false, (41580/63001)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨39, false, (2908323117/3465055000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (26266112273/31500500000)⟩, ⟨168, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (109791801/251000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨35, true, (2605761437727/5500000000000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked22 : references state21 [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 12, 13, 14, 16, 19, 20, 22, 23, 25, 26, 27, 28, 30, 31, 32, 33, 34, 36, 38, 39, 41, 42, 44, 45, 46, 51, 55, 60, 64, 66, 67, 69, 70, 71, 72, 74, 79, 81, 82, 83, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129] = some kept22 := by decide +kernel

def steps22 : List Step := [⟨.polynomial 51, [26, 33, 77], ⟨123, true, (364703/1000000)⟩⟩, ⟨.polynomial 52, [27, 82, 19], ⟨239, true, (391739/1000000)⟩⟩, ⟨.polynomial 53, [85, 13, 33], ⟨245, true, (72141/200000)⟩⟩, ⟨.polynomial 54, [86, 12, 77], ⟨246, true, (337787/1000000)⟩⟩, ⟨.polynomial 55, [62, 85, 17], ⟨246, false, (275281/500000)⟩⟩, ⟨.polynomial 56, [88, 63, 34], ⟨279, false, (77779/125000)⟩⟩, ⟨.polynomial 57, [88, 39, 20], ⟨125, true, (327931/1000000)⟩⟩, ⟨.polynomial 60, [40, 32, 77], ⟨128, true, (14379/40000)⟩⟩]
def state22 : List Endpoint := [⟨128, true, (14379/40000)⟩, ⟨125, true, (327931/1000000)⟩, ⟨279, false, (77779/125000)⟩, ⟨246, false, (275281/500000)⟩, ⟨246, true, (337787/1000000)⟩, ⟨245, true, (72141/200000)⟩, ⟨239, true, (391739/1000000)⟩, ⟨123, true, (364703/1000000)⟩] ++ kept22
theorem checked22 : replayWithCorners facts clauses kept22 steps22 = some state22 := by
  decide +kernel

def steps23 : List Step := [⟨.polynomial 114, [17, 89, 49], ⟨279, true, (391131/1000000)⟩⟩, ⟨.polynomial 61, [34, 90, 26], ⟨289, true, (95751/250000)⟩⟩, ⟨.polynomial 115, [90, 30, 41], ⟨345, true, (293929/1000000)⟩⟩, ⟨.polynomial 116, [91, 53, 41], ⟨134, true, (1903/4000)⟩⟩, ⟨.polynomial 63, [92, 24, 41], ⟨349, true, (86123/200000)⟩⟩, ⟨.polynomial 117, [50, 60], ⟨15, true, (34113/250000)⟩⟩, ⟨.polynomial 67, [12, 8], ⟨237, true, (76733/500000)⟩⟩, ⟨.polynomial 68, [22, 65], ⟨678, true, (12439/100000)⟩⟩]
def state23 : List Endpoint := [⟨678, true, (12439/100000)⟩, ⟨237, true, (76733/500000)⟩, ⟨15, true, (34113/250000)⟩, ⟨349, true, (86123/200000)⟩, ⟨134, true, (1903/4000)⟩, ⟨345, true, (293929/1000000)⟩, ⟨289, true, (95751/250000)⟩, ⟨279, true, (391131/1000000)⟩] ++ state22
theorem checked23 : replayWithCorners facts clauses state22 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.barycentric ⟨(0,2,4), 7, 2,1, false⟩, [21, 99, 104, 26, 108, 75], ⟨127, false, (624183/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 7, 4,5, false⟩, [22, 100, 105, 27, 20, 14], ⟨457, true, (9991/100000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 7, 4,1, false⟩, [23, 101, 106, 28, 20, 58], ⟨147, true, (30691/200000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 7, 5,1, false⟩, [88, 99, 107, 63, 5, 97, 95], ⟨157, true, (159961/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 7, 1,9, true⟩, [89, 100, 108, 64, 106, 47, 42], ⟨179, true, (12423/125000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [89, 40, 108, 37, 107, 48, 93], ⟨169, true, (4809/50000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,5, false⟩, [89, 99, 67, 38, 25, 11, 98], ⟨456, true, (23707/125000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 5,7, true⟩, [90, 100, 68, 39, 24, 43, 3], ⟨567, true, (1481/10000)⟩⟩]
def state24 : List Endpoint := [⟨567, true, (1481/10000)⟩, ⟨456, true, (23707/125000)⟩, ⟨169, true, (4809/50000)⟩, ⟨179, true, (12423/125000)⟩, ⟨157, true, (159961/1000000)⟩, ⟨147, true, (30691/200000)⟩, ⟨457, true, (9991/100000)⟩, ⟨127, false, (624183/1000000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.barycentric ⟨(2,3,1), 6, 4,9, false⟩, [86, 101, 57, 50, 63, 11, 46], ⟨469, true, (62613/250000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,9, false⟩, [87, 102, 58, 51, 16, 37, 4], ⟨679, true, (38399/250000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 8,9, false⟩, [88, 103, 59, 52, 16, 50, 47], ⟨689, true, (2891/20000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [86, 42, 60, 23, 111, 106, 59], ⟨368, true, (100677/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 5,9, false⟩, [87, 43, 61, 24, 64, 103, 100], ⟨569, true, (3593/25000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,8, false⟩, [88, 10, 72, 112, 113, 108, 61], ⟨378, true, (95113/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,6), 7, 3,1, false⟩, [25, 104, 39, 113, 29, 84, 107], ⟨137, false, (125767/250000)⟩⟩, ⟨.barycentric ⟨(2,4,6), 7, 3,9, false⟩, [26, 105, 40, 114, 29, 84, 49], ⟨379, false, (9149/20000)⟩⟩]
def state25 : List Endpoint := [⟨379, false, (9149/20000)⟩, ⟨137, false, (125767/250000)⟩, ⟨378, true, (95113/1000000)⟩, ⟨569, true, (3593/25000)⟩, ⟨368, true, (100677/1000000)⟩, ⟨689, true, (2891/20000)⟩, ⟨679, true, (38399/250000)⟩, ⟨469, true, (62613/250000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def steps26 : List Step := [⟨.barycentric ⟨(2,4,6), 7, 4,9, false⟩, [27, 106, 41, 115, 71, 7], ⟨479, true, (168351/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,6), 7, 5,9, false⟩, [28, 107, 42, 116, 69, 108, 4], ⟨579, true, (140037/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 2,3, false⟩, [92, 9, 115, 30, 68, 32], ⟨236, true, (16463/100000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 2,4, true⟩, [93, 10, 116, 31, 93], ⟨246, false, (533043/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 2,1, true⟩, [94, 11, 117, 32, 76, 64], ⟨126, true, (57121/500000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 2,8, false⟩, [95, 12, 118, 33, 43, 27], ⟨268, true, (81539/500000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 4,1, true⟩, [96, 13, 119, 34, 97, 60], ⟨146, false, (25339/62500)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 1,7, false⟩, [97, 14, 120, 35, 22, 20, 18], ⟨167, false, (262821/1000000)⟩⟩]
def state26 : List Endpoint := [⟨167, false, (262821/1000000)⟩, ⟨146, false, (25339/62500)⟩, ⟨268, true, (81539/500000)⟩, ⟨126, true, (57121/500000)⟩, ⟨246, false, (533043/1000000)⟩, ⟨236, true, (16463/100000)⟩, ⟨579, true, (140037/1000000)⟩, ⟨479, true, (168351/1000000)⟩] ++ state25
theorem checked26 : replayWithCorners facts clauses state25 steps26 = some state26 := by
  decide +kernel

def kept27 : List Endpoint := [⟨167, false, (262821/1000000)⟩, ⟨146, false, (25339/62500)⟩, ⟨268, true, (81539/500000)⟩, ⟨126, true, (57121/500000)⟩, ⟨246, false, (533043/1000000)⟩, ⟨236, true, (16463/100000)⟩, ⟨579, true, (140037/1000000)⟩, ⟨479, true, (168351/1000000)⟩, ⟨379, false, (9149/20000)⟩, ⟨137, false, (125767/250000)⟩, ⟨378, true, (95113/1000000)⟩, ⟨569, true, (3593/25000)⟩, ⟨368, true, (100677/1000000)⟩, ⟨689, true, (2891/20000)⟩, ⟨679, true, (38399/250000)⟩, ⟨469, true, (62613/250000)⟩, ⟨567, true, (1481/10000)⟩, ⟨456, true, (23707/125000)⟩, ⟨169, true, (4809/50000)⟩, ⟨147, true, (30691/200000)⟩, ⟨457, true, (9991/100000)⟩, ⟨678, true, (12439/100000)⟩, ⟨237, true, (76733/500000)⟩, ⟨349, true, (86123/200000)⟩, ⟨134, true, (1903/4000)⟩, ⟨289, true, (95751/250000)⟩, ⟨279, true, (391131/1000000)⟩, ⟨128, true, (14379/40000)⟩, ⟨125, true, (327931/1000000)⟩, ⟨246, true, (337787/1000000)⟩, ⟨58, true, (208017/500000)⟩, ⟨24, true, (188229/500000)⟩, ⟨24, false, (680417/1000000)⟩, ⟨248, true, (145849/1000000)⟩, ⟨789, true, (32719/200000)⟩, ⟨267, true, (151787/1000000)⟩, ⟨257, true, (174127/1000000)⟩, ⟨156, true, (61293/500000)⟩, ⟨146, true, (97601/500000)⟩, ⟨369, true, (139381/1000000)⟩, ⟨356, true, (217689/1000000)⟩, ⟨357, true, (107351/1000000)⟩, ⟨149, true, (104527/1000000)⟩, ⟨359, true, (180653/1000000)⟩, ⟨389, true, (6497/62500)⟩, ⟨129, true, (100131/1000000)⟩, ⟨138, true, (56461/500000)⟩, ⟨346, true, (67791/200000)⟩, ⟨259, true, (320743/1000000)⟩, ⟨17, true, (163839/500000)⟩, ⟨34, true, (50743/125000)⟩, ⟨249, true, (373097/500000)⟩, ⟨124, true, (713013/1000000)⟩, ⟨26, false, (106957/500000)⟩, ⟨12, false, (249/1000)⟩, ⟨459, false, (249/1000)⟩, ⟨489, false, (43898356731/63001000000)⟩, ⟨458, false, (1298235891/2761000000)⟩, ⟨349, false, (52059629949/63001000000)⟩, ⟨134, false, (220/251)⟩, ⟨345, false, (141208199/251000000)⟩, ⟨289, false, (220/251)⟩, ⟨259, false, (189/251)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨234, false, (41580/63001)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨39, false, (2908323117/3465055000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨168, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (109791801/251000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨35, true, (2605761437727/5500000000000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked27 : references state26 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 21, 22, 24, 25, 27, 28, 30, 31, 32, 33, 36, 40, 44, 45, 46, 48, 49, 51, 54, 55, 58, 59, 60, 62, 63, 64, 68, 72, 75, 76, 77, 78, 79, 80, 86, 88, 89, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132] = some kept27 := by decide +kernel

def steps27 : List Step := [⟨.barycentric ⟨(2,4,9), 7, 2,9, false⟩, [63, 7, 26, 87, 63], ⟨279, false, (76893/125000)⟩⟩, ⟨.barycentric ⟨(2,7,9), 6, 0,1, true⟩, [0, 15, 86, 36, 97, 50, 91], ⟨16, true, (128479/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,8), 7, 0,3, false⟩, [59, 77, 79, 22, 52, 97, 96], ⟨37, true, (230207/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,8), 7, 2,1, true⟩, [60, 78, 80, 23, 55, 31, 30], ⟨127, true, (410797/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,8), 7, 2,6, true⟩, [61, 79, 81, 24, 33, 90, 6], ⟨267, true, (31261/200000)⟩⟩, ⟨.barycentric ⟨(4,5,8), 7, 2,9, true⟩, [62, 80, 82, 25, 56, 53, 30], ⟨279, true, (10453/25000)⟩⟩, ⟨.barycentric ⟨(4,5,8), 7, 3,1, true⟩, [63, 81, 83, 26, 30, 88, 52], ⟨137, true, (49773/200000)⟩⟩, ⟨.barycentric ⟨(4,5,8), 7, 3,6, true⟩, [64, 82, 84, 27, 54, 47, 19], ⟨367, true, (42737/250000)⟩⟩]
def state27 : List Endpoint := [⟨367, true, (42737/250000)⟩, ⟨137, true, (49773/200000)⟩, ⟨279, true, (10453/25000)⟩, ⟨267, true, (31261/200000)⟩, ⟨127, true, (410797/1000000)⟩, ⟨37, true, (230207/1000000)⟩, ⟨16, true, (128479/1000000)⟩, ⟨279, false, (76893/125000)⟩] ++ kept27
theorem checked27 : replayWithCorners facts clauses kept27 steps27 = some state27 := by
  decide +kernel

def steps28 : List Step := [⟨.barycentric ⟨(4,5,8), 7, 3,9, true⟩, [65, 83, 85, 28, 31, 51, 52], ⟨379, true, (183731/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,8), 7, 1,6, false⟩, [66, 84, 86, 29, 47, 46, 83], ⟨167, true, (23813/200000)⟩⟩, ⟨.barycentric ⟨(4,5,8), 7, 6,9, true⟩, [67, 85, 87, 30, 25, 21, 23], ⟨679, true, (82503/500000)⟩⟩, ⟨.polynomial 0, [89, 1], ⟨124, true, (143783/200000)⟩⟩, ⟨.polynomial 72, [90, 1], ⟨249, true, (95607/125000)⟩⟩, ⟨.polynomial 74, [10, 105, 97], ⟨34, true, (416207/1000000)⟩⟩, ⟨.polynomial 75, [107, 105, 31], ⟨45, true, (46957/125000)⟩⟩, ⟨.polynomial 76, [108, 13, 53], ⟨14, true, (416681/1000000)⟩⟩]
def state28 : List Endpoint := [⟨14, true, (416681/1000000)⟩, ⟨45, true, (46957/125000)⟩, ⟨34, true, (416207/1000000)⟩, ⟨249, true, (95607/125000)⟩, ⟨124, true, (143783/200000)⟩, ⟨679, true, (82503/500000)⟩, ⟨167, true, (23813/200000)⟩, ⟨379, true, (183731/1000000)⟩] ++ state27
theorem checked28 : replayWithCorners facts clauses state27 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.polynomial 77, [107, 105, 32], ⟨57, true, (3341/10000)⟩⟩, ⟨.polynomial 79, [15, 106, 7], ⟨17, true, (5321/15625)⟩⟩, ⟨.polynomial 80, [23, 21, 99], ⟨123, true, (11621/31250)⟩⟩, ⟨.polynomial 81, [24, 104, 58], ⟨239, true, (397011/1000000)⟩⟩, ⟨.polynomial 118, [107, 56, 40], ⟨245, true, (367037/1000000)⟩⟩, ⟨.polynomial 82, [108, 16, 99], ⟨246, true, (68461/200000)⟩⟩, ⟨.polynomial 83, [85, 0, 107], ⟨469, false, (44119/100000)⟩⟩, ⟨.polynomial 84, [109, 26, 60], ⟨125, true, (82457/250000)⟩⟩]
def state29 : List Endpoint := [⟨125, true, (82457/250000)⟩, ⟨469, false, (44119/100000)⟩, ⟨246, true, (68461/200000)⟩, ⟨245, true, (367037/1000000)⟩, ⟨239, true, (397011/1000000)⟩, ⟨123, true, (11621/31250)⟩, ⟨17, true, (5321/15625)⟩, ⟨57, true, (3341/10000)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.polynomial 85, [110, 109, 35], ⟨259, true, (8243/25000)⟩⟩, ⟨.polynomial 87, [27, 110, 38], ⟨289, true, (100157/250000)⟩⟩, ⟨.polynomial 88, [110, 19, 45], ⟨134, true, (12383/25000)⟩⟩, ⟨.polynomial 89, [111, 19, 105], ⟨346, true, (89237/250000)⟩⟩, ⟨.polynomial 90, [112, 19, 35], ⟨349, true, (222541/500000)⟩⟩, ⟨.polynomial 119, [49, 106, 104], ⟨458, true, (28591/100000)⟩⟩, ⟨.polynomial 91, [108, 107, 51], ⟨468, true, (31039/100000)⟩⟩, ⟨.polynomial 92, [108, 38, 65], ⟨489, true, (212473/500000)⟩⟩]
def state30 : List Endpoint := [⟨489, true, (212473/500000)⟩, ⟨468, true, (31039/100000)⟩, ⟨458, true, (28591/100000)⟩, ⟨349, true, (222541/500000)⟩, ⟨346, true, (89237/250000)⟩, ⟨134, true, (12383/25000)⟩, ⟨289, true, (100157/250000)⟩, ⟨259, true, (8243/25000)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

def kept31 : List Endpoint := [⟨489, true, (212473/500000)⟩, ⟨468, true, (31039/100000)⟩, ⟨458, true, (28591/100000)⟩, ⟨349, true, (222541/500000)⟩, ⟨346, true, (89237/250000)⟩, ⟨134, true, (12383/25000)⟩, ⟨289, true, (100157/250000)⟩, ⟨259, true, (8243/25000)⟩, ⟨125, true, (82457/250000)⟩, ⟨469, false, (44119/100000)⟩, ⟨246, true, (68461/200000)⟩, ⟨245, true, (367037/1000000)⟩, ⟨239, true, (397011/1000000)⟩, ⟨123, true, (11621/31250)⟩, ⟨17, true, (5321/15625)⟩, ⟨57, true, (3341/10000)⟩, ⟨14, true, (416681/1000000)⟩, ⟨45, true, (46957/125000)⟩, ⟨34, true, (416207/1000000)⟩, ⟨249, true, (95607/125000)⟩, ⟨124, true, (143783/200000)⟩, ⟨679, true, (82503/500000)⟩, ⟨167, true, (23813/200000)⟩, ⟨137, true, (49773/200000)⟩, ⟨279, true, (10453/25000)⟩, ⟨127, true, (410797/1000000)⟩, ⟨16, true, (128479/1000000)⟩, ⟨167, false, (262821/1000000)⟩, ⟨146, false, (25339/62500)⟩, ⟨246, false, (533043/1000000)⟩, ⟨579, true, (140037/1000000)⟩, ⟨379, false, (9149/20000)⟩, ⟨137, false, (125767/250000)⟩, ⟨378, true, (95113/1000000)⟩, ⟨689, true, (2891/20000)⟩, ⟨469, true, (62613/250000)⟩, ⟨456, true, (23707/125000)⟩, ⟨169, true, (4809/50000)⟩, ⟨237, true, (76733/500000)⟩, ⟨58, true, (208017/500000)⟩, ⟨24, true, (188229/500000)⟩, ⟨24, false, (680417/1000000)⟩, ⟨248, true, (145849/1000000)⟩, ⟨789, true, (32719/200000)⟩, ⟨146, true, (97601/500000)⟩, ⟨369, true, (139381/1000000)⟩, ⟨357, true, (107351/1000000)⟩, ⟨149, true, (104527/1000000)⟩, ⟨129, true, (100131/1000000)⟩, ⟨26, false, (106957/500000)⟩, ⟨12, false, (249/1000)⟩, ⟨459, false, (249/1000)⟩, ⟨489, false, (43898356731/63001000000)⟩, ⟨458, false, (1298235891/2761000000)⟩, ⟨349, false, (52059629949/63001000000)⟩, ⟨134, false, (220/251)⟩, ⟨345, false, (141208199/251000000)⟩, ⟨289, false, (220/251)⟩, ⟨259, false, (189/251)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨234, false, (41580/63001)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨39, false, (2908323117/3465055000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨168, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (109791801/251000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨35, true, (2605761437727/5500000000000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked31 : references state30 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 25, 26, 28, 30, 32, 33, 36, 38, 40, 41, 42, 45, 47, 49, 50, 54, 62, 63, 64, 65, 66, 70, 71, 73, 74, 77, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128] = some kept31 := by decide +kernel

def steps31 : List Step := [⟨.polynomial 93, [40, 48, 92, 19, 60], ⟨29, true, (124161/1000000)⟩⟩, ⟨.polynomial 120, [85, 20, 13, 43, 58], ⟨234, true, (147217/1000000)⟩⟩, ⟨.polynomial 4, [22, 83, 12, 50, 61], ⟨126, true, (23077/200000)⟩⟩, ⟨.polynomial 6, [16, 82, 87, 8, 67], ⟨138, true, (122197/1000000)⟩⟩, ⟨.polynomial 121, [88, 7, 16, 83, 68], ⟨389, true, (5933/50000)⟩⟩, ⟨.polynomial 94, [83, 38, 51, 1, 37], ⟨358, true, (13597/125000)⟩⟩, ⟨.polynomial 95, [23, 89, 94, 17, 47], ⟨457, true, (101511/1000000)⟩⟩, ⟨.polynomial 8, [5, 7, 26, 86, 61], ⟨248, true, (40447/250000)⟩⟩]
def state31 : List Endpoint := [⟨248, true, (40447/250000)⟩, ⟨457, true, (101511/1000000)⟩, ⟨358, true, (13597/125000)⟩, ⟨389, true, (5933/50000)⟩, ⟨138, true, (122197/1000000)⟩, ⟨126, true, (23077/200000)⟩, ⟨234, true, (147217/1000000)⟩, ⟨29, true, (124161/1000000)⟩] ++ kept31
theorem checked31 : replayWithCorners facts clauses kept31 steps31 = some state31 := by
  decide +kernel

def steps32 : List Step := [⟨.polynomial 122, [28, 82, 91, 52, 37], ⟨147, true, (31897/200000)⟩⟩, ⟨.polynomial 97, [92, 44, 28, 83, 38], ⟨479, true, (8857/50000)⟩⟩, ⟨.polynomial 14, [102, 57, 96, 30, 76], ⟨129, true, (101701/1000000)⟩⟩, ⟨.polynomial 16, [19, 88, 8, 89, 74], ⟨156, true, (122949/1000000)⟩⟩, ⟨.polynomial 98, [17, 49, 89, 59, 40], ⟨139, true, (141483/1000000)⟩⟩, ⟨.polynomial 123, [23, 58, 94, 17, 22], ⟨236, true, (183383/1000000)⟩⟩, ⟨.polynomial 124, [24, 51, 95, 58, 23], ⟨126, true, (11577/100000)⟩⟩, ⟨.polynomial 100, [25, 49, 96, 16, 24], ⟨268, true, (177579/1000000)⟩⟩]
def state32 : List Endpoint := [⟨268, true, (177579/1000000)⟩, ⟨126, true, (11577/100000)⟩, ⟨236, true, (183383/1000000)⟩, ⟨139, true, (141483/1000000)⟩, ⟨156, true, (122949/1000000)⟩, ⟨129, true, (101701/1000000)⟩, ⟨479, true, (8857/50000)⟩, ⟨147, true, (31897/200000)⟩] ++ state31
theorem checked32 : replayWithCorners facts clauses state31 steps32 = some state32 := by
  decide +kernel

def steps33 : List Step := [⟨.polynomial 102, [28, 91, 23, 19, 75], ⟨359, true, (41911/200000)⟩⟩, ⟨.polynomial 19, [36, 89, 6, 92, 75], ⟨149, true, (53513/500000)⟩⟩, ⟨.polynomial 103, [25, 18, 24, 93, 77], ⟨589, true, (50591/250000)⟩⟩, ⟨.polynomial 104, [1, 53, 19, 56, 28], ⟨189, true, (15963/125000)⟩⟩, ⟨.polynomial 105, [91, 38, 53, 37, 14, 108, 85], ⟨357, true, (11229/100000)⟩⟩, ⟨.polynomial 21, [99, 31, 9, 19, 98, 32, 81], ⟨356, true, (230423/1000000)⟩⟩, ⟨.polynomial 23, [99, 41, 59, 20, 9, 32, 82], ⟨369, true, (152563/1000000)⟩⟩, ⟨.polynomial 106, [93, 42, 3, 33, 60, 15, 83], ⟨689, true, (148781/1000000)⟩⟩]
def state33 : List Endpoint := [⟨689, true, (148781/1000000)⟩, ⟨369, true, (152563/1000000)⟩, ⟨356, true, (230423/1000000)⟩, ⟨357, true, (11229/100000)⟩, ⟨189, true, (15963/125000)⟩, ⟨589, true, (50591/250000)⟩, ⟨149, true, (53513/500000)⟩, ⟨359, true, (41911/200000)⟩] ++ state32
theorem checked33 : replayWithCorners facts clauses state32 steps33 = some state33 := by
  decide +kernel

def steps34 : List Step := [⟨.polynomial 107, [42, 105, 28, 23, 113, 36, 83], ⟨36, true, (2737/20000)⟩⟩, ⟨.polynomial 25, [30, 106, 102, 44, 29, 14, 87], ⟨146, true, (50963/250000)⟩⟩, ⟨.polynomial 109, [37, 22, 28, 39, 18, 104, 81], ⟨258, true, (50643/200000)⟩⟩, ⟨.polynomial 30, [37, 14, 108, 32, 46, 104, 90], ⟨469, true, (250953/1000000)⟩⟩, ⟨.polynomial 32, [64, 24, 29, 106, 30, 105, 83], ⟨568, true, (105839/500000)⟩⟩, ⟨.polynomial 33, [104, 67, 36, 109, 48, 8, 90], ⟨379, true, (189597/1000000)⟩⟩, ⟨.polynomial 34, [22, 60, 36, 23, 49, 101, 82], ⟨257, true, (38593/200000)⟩⟩, ⟨.polynomial 110, [71, 102, 114, 70, 119, 4, 84], ⟨27, true, (103413/500000)⟩⟩]
def state34 : List Endpoint := [⟨27, true, (103413/500000)⟩, ⟨257, true, (38593/200000)⟩, ⟨379, true, (189597/1000000)⟩, ⟨568, true, (105839/500000)⟩, ⟨469, true, (250953/1000000)⟩, ⟨258, true, (50643/200000)⟩, ⟨146, true, (50963/250000)⟩, ⟨36, true, (2737/20000)⟩] ++ state33
theorem checked34 : replayWithCorners facts clauses state33 steps34 = some state34 := by
  decide +kernel

def steps35 : List Step := [⟨.polynomial 111, [30, 13, 51, 26, 44, 34, 86], ⟨258, true, (137051/500000)⟩⟩, ⟨.polynomial 36, [43, 104, 107, 0, 116, 4, 86], ⟨267, true, (163783/1000000)⟩⟩, ⟨.polynomial 125, [45, 71, 109, 19, 41, 8, 93], ⟨156, true, (32311/250000)⟩⟩, ⟨.polynomial 126, [75, 72, 51, 116, 127, 7, 95], ⟨69, true, (28037/250000)⟩⟩, ⟨.polynomial 40, [34, 79, 55, 69, 48, 109, 90], ⟨278, true, (20233/125000)⟩⟩, ⟨.polynomial 41, [112, 0, 44, 110, 56, 108, 98], ⟨789, true, (84673/500000)⟩⟩, ⟨.polynomial 42, [114, 71, 116, 111, 43, 109, 94], ⟨178, true, (17507/100000)⟩⟩, ⟨.polynomial 112, [37, 1, 118, 63, 123, 29, 70], ⟨248, true, (35103/200000)⟩⟩]
def state35 : List Endpoint := [⟨248, true, (35103/200000)⟩, ⟨178, true, (17507/100000)⟩, ⟨789, true, (84673/500000)⟩, ⟨278, true, (20233/125000)⟩, ⟨69, true, (28037/250000)⟩, ⟨156, true, (32311/250000)⟩, ⟨267, true, (163783/1000000)⟩, ⟨258, true, (137051/500000)⟩] ++ state34
theorem checked35 : replayWithCorners facts clauses state34 steps35 = some state35 := by
  decide +kernel

def kept36 : List Endpoint := [⟨248, true, (35103/200000)⟩, ⟨178, true, (17507/100000)⟩, ⟨789, true, (84673/500000)⟩, ⟨69, true, (28037/250000)⟩, ⟨156, true, (32311/250000)⟩, ⟨267, true, (163783/1000000)⟩, ⟨27, true, (103413/500000)⟩, ⟨257, true, (38593/200000)⟩, ⟨379, true, (189597/1000000)⟩, ⟨469, true, (250953/1000000)⟩, ⟨146, true, (50963/250000)⟩, ⟨36, true, (2737/20000)⟩, ⟨689, true, (148781/1000000)⟩, ⟨369, true, (152563/1000000)⟩, ⟨356, true, (230423/1000000)⟩, ⟨357, true, (11229/100000)⟩, ⟨189, true, (15963/125000)⟩, ⟨149, true, (53513/500000)⟩, ⟨359, true, (41911/200000)⟩, ⟨268, true, (177579/1000000)⟩, ⟨126, true, (11577/100000)⟩, ⟨236, true, (183383/1000000)⟩, ⟨139, true, (141483/1000000)⟩, ⟨129, true, (101701/1000000)⟩, ⟨479, true, (8857/50000)⟩, ⟨147, true, (31897/200000)⟩, ⟨457, true, (101511/1000000)⟩, ⟨389, true, (5933/50000)⟩, ⟨138, true, (122197/1000000)⟩, ⟨234, true, (147217/1000000)⟩, ⟨346, true, (89237/250000)⟩, ⟨259, true, (8243/25000)⟩, ⟨17, true, (5321/15625)⟩, ⟨57, true, (3341/10000)⟩, ⟨45, true, (46957/125000)⟩, ⟨34, true, (416207/1000000)⟩, ⟨249, true, (95607/125000)⟩, ⟨124, true, (143783/200000)⟩, ⟨679, true, (82503/500000)⟩, ⟨167, true, (23813/200000)⟩, ⟨137, true, (49773/200000)⟩, ⟨127, true, (410797/1000000)⟩, ⟨16, true, (128479/1000000)⟩, ⟨167, false, (262821/1000000)⟩, ⟨146, false, (25339/62500)⟩, ⟨246, false, (533043/1000000)⟩, ⟨579, true, (140037/1000000)⟩, ⟨24, true, (188229/500000)⟩, ⟨26, false, (106957/500000)⟩, ⟨12, false, (249/1000)⟩, ⟨459, false, (249/1000)⟩, ⟨489, false, (43898356731/63001000000)⟩, ⟨458, false, (1298235891/2761000000)⟩, ⟨349, false, (52059629949/63001000000)⟩, ⟨134, false, (220/251)⟩, ⟨345, false, (141208199/251000000)⟩, ⟨289, false, (220/251)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨234, false, (41580/63001)⟩, ⟨48, false, (189/251)⟩, ⟨39, false, (2908323117/3465055000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨168, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (109791801/251000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨35, true, (2605761437727/5500000000000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked36 : references state35 [0, 1, 2, 4, 5, 6, 8, 9, 10, 12, 14, 15, 16, 17, 18, 19, 20, 22, 23, 24, 25, 26, 27, 29, 30, 31, 33, 35, 36, 38, 44, 47, 54, 55, 57, 58, 59, 60, 61, 62, 63, 65, 66, 67, 68, 69, 70, 80, 89, 90, 91, 92, 93, 94, 95, 96, 97, 99, 100, 101, 102, 103, 104, 105, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132] = some kept36 := by decide +kernel

def steps36 : List Step := [⟨.polynomial 127, [47, 49, 58], ⟨14, false, (749037/1000000)⟩⟩, ⟨.polynomial 113, [49, 87, 46], ⟨24, false, (653957/1000000)⟩⟩, ⟨.polynomial 44, [8, 87, 82], ⟨24, true, (196413/500000)⟩⟩, ⟨.polynomial 47, [89, 45, 13], ⟨14, true, (425331/1000000)⟩⟩, ⟨.polynomial 51, [25, 24, 78], ⟨123, true, (392153/1000000)⟩⟩, ⟨.polynomial 52, [26, 83, 18], ⟨239, true, (214473/500000)⟩⟩, ⟨.polynomial 53, [86, 13, 32], ⟨245, true, (96869/250000)⟩⟩, ⟨.polynomial 128, [0, 64, 57], ⟨259, false, (738019/1000000)⟩⟩]
def state36 : List Endpoint := [⟨259, false, (738019/1000000)⟩, ⟨245, true, (96869/250000)⟩, ⟨239, true, (214473/500000)⟩, ⟨123, true, (392153/1000000)⟩, ⟨14, true, (425331/1000000)⟩, ⟨24, true, (196413/500000)⟩, ⟨24, false, (653957/1000000)⟩, ⟨14, false, (749037/1000000)⟩] ++ kept36
theorem checked36 : replayWithCorners facts clauses kept36 steps36 = some state36 := by
  decide +kernel

def steps37 : List Step := [⟨.polynomial 54, [88, 13, 79], ⟨246, true, (349783/1000000)⟩⟩, ⟨.polynomial 55, [66, 87, 18], ⟨246, false, (266271/500000)⟩⟩, ⟨.polynomial 56, [90, 67, 34], ⟨279, false, (121271/200000)⟩⟩, ⟨.polynomial 57, [90, 31, 15], ⟨125, true, (169007/500000)⟩⟩, ⟨.polynomial 60, [32, 31, 79], ⟨128, true, (386349/1000000)⟩⟩, ⟨.polynomial 114, [18, 91, 51], ⟨279, true, (421789/1000000)⟩⟩, ⟨.polynomial 61, [33, 92, 26], ⟨289, true, (2621/6250)⟩⟩, ⟨.polynomial 115, [92, 30, 41], ⟨345, true, (306801/1000000)⟩⟩]
def state37 : List Endpoint := [⟨345, true, (306801/1000000)⟩, ⟨289, true, (2621/6250)⟩, ⟨279, true, (421789/1000000)⟩, ⟨128, true, (386349/1000000)⟩, ⟨125, true, (169007/500000)⟩, ⟨279, false, (121271/200000)⟩, ⟨246, false, (266271/500000)⟩, ⟨246, true, (349783/1000000)⟩] ++ state36
theorem checked37 : replayWithCorners facts clauses state36 steps37 = some state37 := by
  decide +kernel

def steps38 : List Step := [⟨.polynomial 116, [93, 56, 41], ⟨134, true, (10027/20000)⟩⟩, ⟨.polynomial 63, [94, 25, 41], ⟨349, true, (459737/1000000)⟩⟩, ⟨.polynomial 67, [12, 7], ⟨237, true, (1747/10000)⟩⟩, ⟨.polynomial 68, [20, 62], ⟨678, true, (32523/250000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 7, 2,1, false⟩, [18, 100, 105, 26, 109, 78], ⟨127, false, (306987/500000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 7, 4,5, false⟩, [19, 101, 106, 27, 55, 14], ⟨457, true, (4341/40000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 7, 4,1, false⟩, [20, 102, 107, 28, 18, 59], ⟨147, true, (40681/250000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [89, 37, 107, 34, 106, 45, 92], ⟨169, true, (3067/31250)⟩⟩]
def state38 : List Endpoint := [⟨169, true, (3067/31250)⟩, ⟨147, true, (40681/250000)⟩, ⟨457, true, (4341/40000)⟩, ⟨127, false, (306987/500000)⟩, ⟨678, true, (32523/250000)⟩, ⟨237, true, (1747/10000)⟩, ⟨349, true, (459737/1000000)⟩, ⟨134, true, (10027/20000)⟩] ++ state37
theorem checked38 : replayWithCorners facts clauses state37 steps38 = some state38 := by
  decide +kernel

def steps39 : List Step := [⟨.barycentric ⟨(0,3,1), 6, 4,5, false⟩, [89, 98, 66, 35, 58, 8, 97], ⟨456, true, (97359/500000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 5,7, true⟩, [89, 38, 28, 36, 58, 40, 71], ⟨567, true, (157131/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,9, false⟩, [87, 100, 46, 47, 62, 8, 43], ⟨469, true, (261591/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 8,9, false⟩, [88, 101, 47, 48, 12, 54, 43], ⟨689, true, (20443/125000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [86, 38, 48, 19, 109, 104, 56], ⟨368, true, (104651/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 5,9, false⟩, [87, 39, 49, 20, 60, 101, 98], ⟨569, true, (29611/200000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,8, false⟩, [88, 7, 71, 110, 111, 106, 58], ⟨378, true, (96097/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,6), 7, 3,1, false⟩, [21, 102, 36, 111, 26, 85, 105], ⟨137, false, (485639/1000000)⟩⟩]
def state39 : List Endpoint := [⟨137, false, (485639/1000000)⟩, ⟨378, true, (96097/1000000)⟩, ⟨569, true, (29611/200000)⟩, ⟨368, true, (104651/1000000)⟩, ⟨689, true, (20443/125000)⟩, ⟨469, true, (261591/1000000)⟩, ⟨567, true, (157131/1000000)⟩, ⟨456, true, (97359/500000)⟩] ++ state38
theorem checked39 : replayWithCorners facts clauses state38 steps39 = some state39 := by
  decide +kernel

def steps40 : List Step := [⟨.barycentric ⟨(2,4,6), 7, 3,9, false⟩, [22, 103, 37, 112, 26, 85, 45], ⟨379, false, (436169/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,6), 7, 4,9, false⟩, [23, 104, 38, 113, 69, 6], ⟨479, true, (44813/250000)⟩⟩, ⟨.barycentric ⟨(2,4,6), 7, 5,9, false⟩, [24, 105, 39, 114, 65, 106, 4], ⟨579, true, (143953/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,6), 7, 1,6, true⟩, [25, 106, 40, 115, 55, 79], ⟨167, false, (48721/200000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 2,3, false⟩, [93, 9, 114, 27, 65, 30], ⟨236, true, (467/2500)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 2,4, true⟩, [94, 10, 115, 28, 94], ⟨246, false, (32619/62500)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 2,1, true⟩, [95, 11, 116, 29, 75, 61], ⟨126, true, (58433/500000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 2,8, false⟩, [96, 12, 117, 30, 39, 24], ⟨268, true, (185977/1000000)⟩⟩]
def state40 : List Endpoint := [⟨268, true, (185977/1000000)⟩, ⟨126, true, (58433/500000)⟩, ⟨246, false, (32619/62500)⟩, ⟨236, true, (467/2500)⟩, ⟨167, false, (48721/200000)⟩, ⟨579, true, (143953/1000000)⟩, ⟨479, true, (44813/250000)⟩, ⟨379, false, (436169/1000000)⟩] ++ state39
theorem checked40 : replayWithCorners facts clauses state39 steps40 = some state40 := by
  decide +kernel

def kept41 : List Endpoint := [⟨268, true, (185977/1000000)⟩, ⟨126, true, (58433/500000)⟩, ⟨246, false, (32619/62500)⟩, ⟨236, true, (467/2500)⟩, ⟨167, false, (48721/200000)⟩, ⟨579, true, (143953/1000000)⟩, ⟨479, true, (44813/250000)⟩, ⟨379, false, (436169/1000000)⟩, ⟨137, false, (485639/1000000)⟩, ⟨378, true, (96097/1000000)⟩, ⟨368, true, (104651/1000000)⟩, ⟨689, true, (20443/125000)⟩, ⟨469, true, (261591/1000000)⟩, ⟨567, true, (157131/1000000)⟩, ⟨456, true, (97359/500000)⟩, ⟨169, true, (3067/31250)⟩, ⟨147, true, (40681/250000)⟩, ⟨457, true, (4341/40000)⟩, ⟨127, false, (306987/500000)⟩, ⟨678, true, (32523/250000)⟩, ⟨237, true, (1747/10000)⟩, ⟨349, true, (459737/1000000)⟩, ⟨134, true, (10027/20000)⟩, ⟨289, true, (2621/6250)⟩, ⟨279, true, (421789/1000000)⟩, ⟨128, true, (386349/1000000)⟩, ⟨125, true, (169007/500000)⟩, ⟨246, true, (349783/1000000)⟩, ⟨259, false, (738019/1000000)⟩, ⟨24, true, (196413/500000)⟩, ⟨24, false, (653957/1000000)⟩, ⟨14, false, (749037/1000000)⟩, ⟨248, true, (35103/200000)⟩, ⟨789, true, (84673/500000)⟩, ⟨69, true, (28037/250000)⟩, ⟨156, true, (32311/250000)⟩, ⟨267, true, (163783/1000000)⟩, ⟨257, true, (38593/200000)⟩, ⟨146, true, (50963/250000)⟩, ⟨369, true, (152563/1000000)⟩, ⟨356, true, (230423/1000000)⟩, ⟨357, true, (11229/100000)⟩, ⟨149, true, (53513/500000)⟩, ⟨359, true, (41911/200000)⟩, ⟨389, true, (5933/50000)⟩, ⟨138, true, (122197/1000000)⟩, ⟨346, true, (89237/250000)⟩, ⟨259, true, (8243/25000)⟩, ⟨17, true, (5321/15625)⟩, ⟨34, true, (416207/1000000)⟩, ⟨249, true, (95607/125000)⟩, ⟨124, true, (143783/200000)⟩, ⟨679, true, (82503/500000)⟩, ⟨167, true, (23813/200000)⟩, ⟨26, false, (106957/500000)⟩, ⟨12, false, (249/1000)⟩, ⟨459, false, (249/1000)⟩, ⟨489, false, (43898356731/63001000000)⟩, ⟨458, false, (1298235891/2761000000)⟩, ⟨349, false, (52059629949/63001000000)⟩, ⟨134, false, (220/251)⟩, ⟨345, false, (141208199/251000000)⟩, ⟨289, false, (220/251)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨234, false, (41580/63001)⟩, ⟨48, false, (189/251)⟩, ⟨39, false, (2908323117/3465055000)⟩, ⟨35, false, (220/251)⟩, ⟨168, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (109791801/251000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨35, true, (2605761437727/5500000000000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked41 : references state40 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 25, 26, 27, 28, 31, 32, 37, 38, 39, 40, 42, 43, 44, 45, 47, 50, 53, 54, 55, 57, 58, 67, 68, 70, 71, 72, 75, 76, 77, 78, 79, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 106, 107, 108, 109, 110, 111, 112, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129] = some kept41 := by decide +kernel

def steps41 : List Step := [⟨.barycentric ⟨(2,4,9), 6, 4,1, true⟩, [63, 12, 82, 27, 64, 42], ⟨146, false, (391001/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 2,9, false⟩, [64, 7, 25, 85, 64], ⟨279, false, (604243/1000000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 5,9, false⟩, [20, 55, 38, 3, 49, 76, 7], ⟨569, true, (37151/250000)⟩⟩, ⟨.barycentric ⟨(2,7,9), 6, 0,1, true⟩, [1, 55, 85, 39, 96, 51, 90], ⟨16, true, (131099/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,8), 7, 0,3, false⟩, [62, 77, 79, 21, 53, 96, 95], ⟨37, true, (232237/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,8), 7, 2,1, true⟩, [63, 78, 80, 22, 56, 31, 30], ⟨127, true, (212253/500000)⟩⟩, ⟨.barycentric ⟨(4,5,8), 7, 2,6, true⟩, [64, 79, 81, 23, 33, 89, 6], ⟨267, true, (165247/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,8), 7, 2,9, true⟩, [65, 80, 82, 24, 57, 54, 30], ⟨279, true, (436473/1000000)⟩⟩]
def state41 : List Endpoint := [⟨279, true, (436473/1000000)⟩, ⟨267, true, (165247/1000000)⟩, ⟨127, true, (212253/500000)⟩, ⟨37, true, (232237/1000000)⟩, ⟨16, true, (131099/1000000)⟩, ⟨569, true, (37151/250000)⟩, ⟨279, false, (604243/1000000)⟩, ⟨146, false, (391001/1000000)⟩] ++ kept41
theorem checked41 : replayWithCorners facts clauses kept41 steps41 = some state41 := by
  decide +kernel

def steps42 : List Step := [⟨.barycentric ⟨(4,5,8), 7, 3,1, true⟩, [66, 81, 83, 25, 30, 87, 53], ⟨137, true, (129767/500000)⟩⟩, ⟨.barycentric ⟨(4,5,8), 7, 3,6, true⟩, [67, 82, 84, 26, 55, 49, 19], ⟨367, true, (179427/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,8), 7, 3,9, true⟩, [68, 83, 85, 27, 31, 53, 54], ⟨379, true, (102049/500000)⟩⟩, ⟨.barycentric ⟨(4,5,8), 7, 1,6, false⟩, [69, 84, 86, 28, 49, 46, 83], ⟨167, true, (122093/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,8), 7, 6,9, true⟩, [70, 85, 87, 29, 24, 9, 23], ⟨679, true, (174399/1000000)⟩⟩, ⟨.polynomial 0, [89, 1], ⟨124, true, (721943/1000000)⟩⟩, ⟨.polynomial 72, [90, 1], ⟨249, true, (774249/1000000)⟩⟩, ⟨.polynomial 74, [10, 104, 96], ⟨34, true, (418237/1000000)⟩⟩]
def state42 : List Endpoint := [⟨34, true, (418237/1000000)⟩, ⟨249, true, (774249/1000000)⟩, ⟨124, true, (721943/1000000)⟩, ⟨679, true, (174399/1000000)⟩, ⟨167, true, (122093/1000000)⟩, ⟨379, true, (102049/500000)⟩, ⟨367, true, (179427/1000000)⟩, ⟨137, true, (129767/500000)⟩] ++ state41
theorem checked42 : replayWithCorners facts clauses state41 steps42 = some state42 := by
  decide +kernel

def steps43 : List Step := [⟨.polynomial 75, [106, 104, 30], ⟨45, true, (190359/500000)⟩⟩, ⟨.polynomial 76, [107, 13, 55], ⟨14, true, (427951/1000000)⟩⟩, ⟨.polynomial 77, [106, 104, 31], ⟨57, true, (343131/1000000)⟩⟩, ⟨.polynomial 79, [15, 105, 7], ⟨17, true, (21637/62500)⟩⟩, ⟨.polynomial 129, [106, 54, 7], ⟨79, true, (379547/1000000)⟩⟩, ⟨.polynomial 80, [24, 22, 99], ⟨123, true, (198333/500000)⟩⟩, ⟨.polynomial 81, [25, 104, 61], ⟨239, true, (432363/1000000)⟩⟩, ⟨.polynomial 118, [107, 60, 40], ⟨245, true, (39449/100000)⟩⟩]
def state43 : List Endpoint := [⟨245, true, (39449/100000)⟩, ⟨239, true, (432363/1000000)⟩, ⟨123, true, (198333/500000)⟩, ⟨79, true, (379547/1000000)⟩, ⟨17, true, (21637/62500)⟩, ⟨57, true, (343131/1000000)⟩, ⟨14, true, (427951/1000000)⟩, ⟨45, true, (190359/500000)⟩] ++ state42
theorem checked43 : replayWithCorners facts clauses state42 steps43 = some state43 := by
  decide +kernel

def steps44 : List Step := [⟨.polynomial 82, [108, 17, 100], ⟨246, true, (351247/1000000)⟩⟩, ⟨.polynomial 82, [27, 109, 101], ⟨267, false, (10497/31250)⟩⟩, ⟨.polynomial 83, [89, 1, 108], ⟨469, false, (54031/125000)⟩⟩, ⟨.polynomial 130, [90, 111, 19], ⟨479, false, (173511/500000)⟩⟩, ⟨.polynomial 85, [111, 110, 25], ⟨259, true, (83651/250000)⟩⟩, ⟨.polynomial 87, [29, 111, 40], ⟨289, true, (442521/1000000)⟩⟩, ⟨.polynomial 88, [111, 21, 46], ⟨134, true, (257629/500000)⟩⟩, ⟨.polynomial 89, [112, 21, 107], ⟨346, true, (365427/1000000)⟩⟩]
def state44 : List Endpoint := [⟨346, true, (365427/1000000)⟩, ⟨134, true, (257629/500000)⟩, ⟨289, true, (442521/1000000)⟩, ⟨259, true, (83651/250000)⟩, ⟨479, false, (173511/500000)⟩, ⟨469, false, (54031/125000)⟩, ⟨267, false, (10497/31250)⟩, ⟨246, true, (351247/1000000)⟩] ++ state43
theorem checked44 : replayWithCorners facts clauses state43 steps44 = some state44 := by
  decide +kernel

def kept45 : List Endpoint := [⟨346, true, (365427/1000000)⟩, ⟨134, true, (257629/500000)⟩, ⟨289, true, (442521/1000000)⟩, ⟨259, true, (83651/250000)⟩, ⟨479, false, (173511/500000)⟩, ⟨469, false, (54031/125000)⟩, ⟨267, false, (10497/31250)⟩, ⟨246, true, (351247/1000000)⟩, ⟨245, true, (39449/100000)⟩, ⟨239, true, (432363/1000000)⟩, ⟨123, true, (198333/500000)⟩, ⟨79, true, (379547/1000000)⟩, ⟨17, true, (21637/62500)⟩, ⟨57, true, (343131/1000000)⟩, ⟨14, true, (427951/1000000)⟩, ⟨45, true, (190359/500000)⟩, ⟨34, true, (418237/1000000)⟩, ⟨249, true, (774249/1000000)⟩, ⟨124, true, (721943/1000000)⟩, ⟨679, true, (174399/1000000)⟩, ⟨167, true, (122093/1000000)⟩, ⟨379, true, (102049/500000)⟩, ⟨367, true, (179427/1000000)⟩, ⟨137, true, (129767/500000)⟩, ⟨279, true, (436473/1000000)⟩, ⟨127, true, (212253/500000)⟩, ⟨37, true, (232237/1000000)⟩, ⟨16, true, (131099/1000000)⟩, ⟨146, false, (391001/1000000)⟩, ⟨246, false, (32619/62500)⟩, ⟨167, false, (48721/200000)⟩, ⟨579, true, (143953/1000000)⟩, ⟨479, true, (44813/250000)⟩, ⟨379, false, (436169/1000000)⟩, ⟨137, false, (485639/1000000)⟩, ⟨378, true, (96097/1000000)⟩, ⟨689, true, (20443/125000)⟩, ⟨469, true, (261591/1000000)⟩, ⟨456, true, (97359/500000)⟩, ⟨169, true, (3067/31250)⟩, ⟨457, true, (4341/40000)⟩, ⟨678, true, (32523/250000)⟩, ⟨237, true, (1747/10000)⟩, ⟨259, false, (738019/1000000)⟩, ⟨24, true, (196413/500000)⟩, ⟨24, false, (653957/1000000)⟩, ⟨14, false, (749037/1000000)⟩, ⟨248, true, (35103/200000)⟩, ⟨789, true, (84673/500000)⟩, ⟨156, true, (32311/250000)⟩, ⟨146, true, (50963/250000)⟩, ⟨369, true, (152563/1000000)⟩, ⟨357, true, (11229/100000)⟩, ⟨149, true, (53513/500000)⟩, ⟨26, false, (106957/500000)⟩, ⟨12, false, (249/1000)⟩, ⟨459, false, (249/1000)⟩, ⟨489, false, (43898356731/63001000000)⟩, ⟨458, false, (1298235891/2761000000)⟩, ⟨349, false, (52059629949/63001000000)⟩, ⟨134, false, (220/251)⟩, ⟨345, false, (141208199/251000000)⟩, ⟨289, false, (220/251)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨234, false, (41580/63001)⟩, ⟨48, false, (189/251)⟩, ⟨39, false, (2908323117/3465055000)⟩, ⟨35, false, (220/251)⟩, ⟨168, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (109791801/251000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked45 : references state44 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 26, 27, 28, 31, 34, 36, 37, 38, 39, 40, 41, 43, 44, 46, 47, 49, 51, 52, 60, 61, 62, 63, 64, 65, 67, 70, 71, 73, 74, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 125] = some kept45 := by decide +kernel

def steps45 : List Step := [⟨.polynomial 90, [81, 21, 32], ⟨349, true, (9527/20000)⟩⟩, ⟨.polynomial 119, [41, 76, 74], ⟨458, true, (11781/40000)⟩⟩, ⟨.polynomial 91, [78, 77, 43], ⟨468, true, (79023/250000)⟩⟩, ⟨.polynomial 92, [78, 35, 51], ⟨489, true, (220799/500000)⟩⟩, ⟨.polynomial 120, [89, 21, 13, 51, 66], ⟨234, true, (16873/100000)⟩⟩, ⟨.polynomial 6, [15, 85, 90, 6, 73], ⟨138, true, (257/2000)⟩⟩, ⟨.polynomial 121, [91, 5, 15, 86, 74], ⟨389, true, (128047/1000000)⟩⟩, ⟨.polynomial 94, [86, 42, 59, 1, 41], ⟨358, true, (58133/500000)⟩⟩]
def state45 : List Endpoint := [⟨358, true, (58133/500000)⟩, ⟨389, true, (128047/1000000)⟩, ⟨138, true, (257/2000)⟩, ⟨234, true, (16873/100000)⟩, ⟨489, true, (220799/500000)⟩, ⟨468, true, (79023/250000)⟩, ⟨458, true, (11781/40000)⟩, ⟨349, true, (9527/20000)⟩] ++ kept45
theorem checked45 : replayWithCorners facts clauses kept45 steps45 = some state45 := by
  decide +kernel

def steps46 : List Step := [⟨.polynomial 95, [23, 92, 97, 16, 53], ⟨457, true, (110243/1000000)⟩⟩, ⟨.polynomial 8, [4, 5, 26, 89, 68], ⟨248, true, (177309/1000000)⟩⟩, ⟨.polynomial 131, [18, 63, 28, 87, 73], ⟨145, true, (124771/1000000)⟩⟩, ⟨.polynomial 122, [29, 87, 95, 61, 40], ⟨147, true, (16497/100000)⟩⟩, ⟨.polynomial 97, [96, 49, 29, 88, 41], ⟨479, true, (9229/50000)⟩⟩, ⟨.polynomial 14, [105, 66, 100, 31, 59], ⟨129, true, (25731/250000)⟩⟩, ⟨.polynomial 98, [15, 53, 92, 67, 42], ⟨139, true, (154789/1000000)⟩⟩, ⟨.polynomial 132, [105, 93, 42, 15, 43], ⟨36, true, (36161/250000)⟩⟩]
def state46 : List Endpoint := [⟨36, true, (36161/250000)⟩, ⟨139, true, (154789/1000000)⟩, ⟨129, true, (25731/250000)⟩, ⟨479, true, (9229/50000)⟩, ⟨147, true, (16497/100000)⟩, ⟨145, true, (124771/1000000)⟩, ⟨248, true, (177309/1000000)⟩, ⟨457, true, (110243/1000000)⟩] ++ state45
theorem checked46 : replayWithCorners facts clauses state45 steps46 = some state46 := by
  decide +kernel

def steps47 : List Step := [⟨.polynomial 123, [23, 67, 98, 16, 21], ⟨236, true, (50649/250000)⟩⟩, ⟨.polynomial 124, [24, 56, 99, 67, 22], ⟨126, true, (123611/1000000)⟩⟩, ⟨.polynomial 100, [25, 54, 100, 15, 23], ⟨268, true, (40181/200000)⟩⟩, ⟨.polynomial 133, [108, 43, 30, 103, 23], ⟨27, true, (3417/15625)⟩⟩, ⟨.polynomial 134, [62, 96, 104, 42, 26], ⟨347, true, (19609/200000)⟩⟩, ⟨.polynomial 102, [30, 98, 24, 20, 84], ⟨359, true, (227723/1000000)⟩⟩, ⟨.polynomial 19, [39, 96, 8, 99, 65], ⟨149, true, (22107/200000)⟩⟩, ⟨.polynomial 103, [26, 19, 25, 100, 86], ⟨589, true, (107767/500000)⟩⟩]
def state47 : List Endpoint := [⟨589, true, (107767/500000)⟩, ⟨149, true, (22107/200000)⟩, ⟨359, true, (227723/1000000)⟩, ⟨347, true, (19609/200000)⟩, ⟨27, true, (3417/15625)⟩, ⟨268, true, (40181/200000)⟩, ⟨126, true, (123611/1000000)⟩, ⟨236, true, (50649/250000)⟩] ++ state46
theorem checked47 : replayWithCorners facts clauses state46 steps47 = some state47 := by
  decide +kernel

def steps48 : List Step := [⟨.polynomial 104, [1, 60, 20, 63, 29], ⟨189, true, (17761/125000)⟩⟩, ⟨.polynomial 105, [98, 41, 60, 40, 17, 114, 94], ⟨357, true, (57301/500000)⟩⟩, ⟨.polynomial 21, [105, 33, 75, 21, 104, 34, 90], ⟨356, true, (60507/250000)⟩⟩, ⟨.polynomial 23, [105, 44, 66, 22, 12, 34, 91], ⟨369, true, (81537/500000)⟩⟩, ⟨.polynomial 24, [101, 45, 4, 112, 59, 18, 93], ⟨789, true, (170397/1000000)⟩⟩, ⟨.polynomial 25, [30, 111, 107, 46, 29, 15, 95], ⟨146, true, (209213/1000000)⟩⟩, ⟨.polynomial 30, [37, 15, 112, 31, 47, 108, 97], ⟨469, true, (66021/250000)⟩⟩, ⟨.polynomial 32, [69, 25, 28, 110, 29, 109, 91], ⟨568, true, (27193/125000)⟩⟩]
def state48 : List Endpoint := [⟨568, true, (27193/125000)⟩, ⟨469, true, (66021/250000)⟩, ⟨146, true, (209213/1000000)⟩, ⟨789, true, (170397/1000000)⟩, ⟨369, true, (81537/500000)⟩, ⟨356, true, (60507/250000)⟩, ⟨357, true, (57301/500000)⟩, ⟨189, true, (17761/125000)⟩] ++ state47
theorem checked48 : replayWithCorners facts clauses state47 steps48 = some state48 := by
  decide +kernel

def steps49 : List Step := [⟨.polynomial 34, [22, 63, 34, 23, 49, 105, 89], ⟨257, true, (209983/1000000)⟩⟩, ⟨.polynomial 111, [28, 9, 50, 25, 42, 31, 92], ⟨258, true, (307053/1000000)⟩⟩, ⟨.polynomial 36, [41, 107, 110, 0, 118, 2, 92], ⟨267, true, (173229/1000000)⟩⟩, ⟨.polynomial 125, [43, 74, 112, 17, 38, 5, 98], ⟨156, true, (27431/200000)⟩⟩, ⟨.polynomial 126, [80, 75, 50, 118, 128, 5, 100], ⟨69, true, (58707/500000)⟩⟩, ⟨.polynomial 40, [32, 8, 54, 72, 46, 112, 96], ⟨278, true, (86747/500000)⟩⟩, ⟨.polynomial 41, [115, 0, 41, 113, 55, 111, 103], ⟨789, true, (86419/500000)⟩⟩, ⟨.polynomial 42, [28, 74, 118, 114, 40, 112, 100], ⟨178, true, (89399/500000)⟩⟩]
def state49 : List Endpoint := [⟨178, true, (89399/500000)⟩, ⟨789, true, (86419/500000)⟩, ⟨278, true, (86747/500000)⟩, ⟨69, true, (58707/500000)⟩, ⟨156, true, (27431/200000)⟩, ⟨267, true, (173229/1000000)⟩, ⟨258, true, (307053/1000000)⟩, ⟨257, true, (209983/1000000)⟩] ++ state48
theorem checked49 : replayWithCorners facts clauses state48 steps49 = some state49 := by
  decide +kernel

def kept50 : List Endpoint := [⟨178, true, (89399/500000)⟩, ⟨789, true, (86419/500000)⟩, ⟨69, true, (58707/500000)⟩, ⟨156, true, (27431/200000)⟩, ⟨267, true, (173229/1000000)⟩, ⟨257, true, (209983/1000000)⟩, ⟨469, true, (66021/250000)⟩, ⟨146, true, (209213/1000000)⟩, ⟨369, true, (81537/500000)⟩, ⟨356, true, (60507/250000)⟩, ⟨357, true, (57301/500000)⟩, ⟨189, true, (17761/125000)⟩, ⟨149, true, (22107/200000)⟩, ⟨359, true, (227723/1000000)⟩, ⟨347, true, (19609/200000)⟩, ⟨27, true, (3417/15625)⟩, ⟨268, true, (40181/200000)⟩, ⟨126, true, (123611/1000000)⟩, ⟨236, true, (50649/250000)⟩, ⟨36, true, (36161/250000)⟩, ⟨139, true, (154789/1000000)⟩, ⟨479, true, (9229/50000)⟩, ⟨147, true, (16497/100000)⟩, ⟨145, true, (124771/1000000)⟩, ⟨457, true, (110243/1000000)⟩, ⟨389, true, (128047/1000000)⟩, ⟨138, true, (257/2000)⟩, ⟨234, true, (16873/100000)⟩, ⟨259, true, (83651/250000)⟩, ⟨17, true, (21637/62500)⟩, ⟨57, true, (343131/1000000)⟩, ⟨45, true, (190359/500000)⟩, ⟨249, true, (774249/1000000)⟩, ⟨124, true, (721943/1000000)⟩, ⟨679, true, (174399/1000000)⟩, ⟨167, true, (122093/1000000)⟩, ⟨379, true, (102049/500000)⟩, ⟨367, true, (179427/1000000)⟩, ⟨137, true, (129767/500000)⟩, ⟨279, true, (436473/1000000)⟩, ⟨127, true, (212253/500000)⟩, ⟨37, true, (232237/1000000)⟩, ⟨16, true, (131099/1000000)⟩, ⟨146, false, (391001/1000000)⟩, ⟨246, false, (32619/62500)⟩, ⟨167, false, (48721/200000)⟩, ⟨579, true, (143953/1000000)⟩, ⟨379, false, (436169/1000000)⟩, ⟨689, true, (20443/125000)⟩, ⟨24, true, (196413/500000)⟩, ⟨26, false, (106957/500000)⟩, ⟨12, false, (249/1000)⟩, ⟨459, false, (249/1000)⟩, ⟨489, false, (43898356731/63001000000)⟩, ⟨458, false, (1298235891/2761000000)⟩, ⟨349, false, (52059629949/63001000000)⟩, ⟨345, false, (141208199/251000000)⟩, ⟨289, false, (220/251)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨234, false, (41580/63001)⟩, ⟨48, false, (189/251)⟩, ⟨39, false, (2908323117/3465055000)⟩, ⟨35, false, (220/251)⟩, ⟨168, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (109791801/251000000)⟩, ⟨348, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked50 : references state49 [0, 1, 3, 4, 5, 7, 9, 10, 12, 13, 14, 15, 17, 18, 19, 20, 21, 22, 23, 24, 25, 27, 28, 29, 31, 33, 34, 35, 43, 52, 53, 55, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 73, 76, 84, 94, 95, 96, 97, 98, 99, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132] = some kept50 := by decide +kernel

def steps50 : List Step := [⟨.polynomial 112, [27, 1, 75, 39, 79, 21, 47], ⟨248, true, (99641/500000)⟩⟩, ⟨.polynomial 127, [50, 52, 60], ⟨14, false, (732669/1000000)⟩⟩, ⟨.polynomial 113, [52, 86, 46], ⟨24, false, (321409/500000)⟩⟩, ⟨.polynomial 44, [18, 86, 81], ⟨24, true, (25293/62500)⟩⟩, ⟨.polynomial 45, [45, 87, 18], ⟨34, true, (211641/500000)⟩⟩, ⟨.polynomial 135, [24, 87, 14], ⟨35, true, (59959/125000)⟩⟩, ⟨.polynomial 47, [90, 48, 13], ⟨14, true, (13541/31250)⟩⟩, ⟨.polynomial 51, [25, 24, 80], ⟨123, true, (419207/1000000)⟩⟩]
def state50 : List Endpoint := [⟨123, true, (419207/1000000)⟩, ⟨14, true, (13541/31250)⟩, ⟨35, true, (59959/125000)⟩, ⟨34, true, (211641/500000)⟩, ⟨24, true, (25293/62500)⟩, ⟨24, false, (321409/500000)⟩, ⟨14, false, (732669/1000000)⟩, ⟨248, true, (99641/500000)⟩] ++ kept50
theorem checked50 : replayWithCorners facts clauses kept50 steps50 = some state50 := by
  decide +kernel

def steps51 : List Step := [⟨.polynomial 52, [26, 84, 16], ⟨239, true, (45867/100000)⟩⟩, ⟨.polynomial 53, [87, 14, 33], ⟨245, true, (206613/500000)⟩⟩, ⟨.polynomial 128, [0, 68, 62], ⟨259, false, (712269/1000000)⟩⟩, ⟨.polynomial 54, [89, 15, 82], ⟨246, true, (359229/1000000)⟩⟩, ⟨.polynomial 55, [70, 88, 18], ⟨246, false, (519411/1000000)⟩⟩, ⟨.polynomial 55, [1, 71, 89], ⟨469, false, (212133/500000)⟩⟩, ⟨.polynomial 56, [92, 72, 35], ⟨279, false, (119783/200000)⟩⟩, ⟨.polynomial 114, [19, 91, 49], ⟨279, true, (110157/250000)⟩⟩]
def state51 : List Endpoint := [⟨279, true, (110157/250000)⟩, ⟨279, false, (119783/200000)⟩, ⟨469, false, (212133/500000)⟩, ⟨246, false, (519411/1000000)⟩, ⟨246, true, (359229/1000000)⟩, ⟨259, false, (712269/1000000)⟩, ⟨245, true, (206613/500000)⟩, ⟨239, true, (45867/100000)⟩] ++ state50
theorem checked51 : replayWithCorners facts clauses state50 steps51 = some state51 := by
  decide +kernel

def steps52 : List Step := [⟨.polynomial 61, [32, 92, 64], ⟨289, true, (457449/1000000)⟩⟩, ⟨.polynomial 115, [31, 27, 41], ⟨345, true, (32289/100000)⟩⟩, ⟨.polynomial 116, [32, 56, 40], ⟨134, true, (522549/1000000)⟩⟩, ⟨.polynomial 62, [33, 56, 90], ⟨346, true, (46309/125000)⟩⟩, ⟨.polynomial 63, [34, 56, 41], ⟨349, true, (486723/1000000)⟩⟩, ⟨.polynomial 67, [12, 6], ⟨237, true, (190141/1000000)⟩⟩, ⟨.polynomial 68, [22, 67], ⟨678, true, (136221/1000000)⟩⟩, ⟨.polynomial 136, [46], ⟨134, false, (875229/1000000)⟩⟩]
def state52 : List Endpoint := [⟨134, false, (875229/1000000)⟩, ⟨678, true, (136221/1000000)⟩, ⟨237, true, (190141/1000000)⟩, ⟨349, true, (486723/1000000)⟩, ⟨346, true, (46309/125000)⟩, ⟨134, true, (522549/1000000)⟩, ⟨345, true, (32289/100000)⟩, ⟨289, true, (457449/1000000)⟩] ++ state51
theorem checked52 : replayWithCorners facts clauses state51 steps52 = some state52 := by
  decide +kernel

def steps53 : List Step := [⟨.barycentric ⟨(0,2,4), 7, 2,1, false⟩, [21, 102, 107, 39, 110, 83], ⟨127, false, (24377/40000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 7, 4,5, false⟩, [22, 103, 108, 40, 56, 15], ⟨457, true, (7179/62500)⟩⟩, ⟨.barycentric ⟨(0,2,4), 7, 4,1, false⟩, [23, 104, 109, 41, 19, 59], ⟨147, true, (167137/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [93, 36, 109, 46, 108, 47, 96], ⟨169, true, (24889/250000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 5,7, true⟩, [93, 36, 30, 47, 58, 38, 74], ⟨567, true, (164061/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 3,4, true⟩, [91, 102, 46, 47, 92, 5], ⟨346, false, (42561/62500)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,5, false⟩, [92, 103, 47, 48, 20, 12, 53], ⟨456, true, (202523/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,9, false⟩, [93, 104, 48, 49, 63, 10, 43], ⟨469, true, (68629/250000)⟩⟩]
def state53 : List Endpoint := [⟨469, true, (68629/250000)⟩, ⟨456, true, (202523/1000000)⟩, ⟨346, false, (42561/62500)⟩, ⟨567, true, (164061/1000000)⟩, ⟨169, true, (24889/250000)⟩, ⟨147, true, (167137/1000000)⟩, ⟨457, true, (7179/62500)⟩, ⟨127, false, (24377/40000)⟩] ++ state52
theorem checked53 : replayWithCorners facts clauses state52 steps53 = some state53 := by
  decide +kernel

def steps54 : List Step := [⟨.barycentric ⟨(2,3,1), 6, 5,9, false⟩, [94, 105, 49, 50, 60, 45, 101], ⟨569, true, (152277/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 8,9, false⟩, [95, 106, 50, 51, 16, 58, 44], ⟨689, true, (178773/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [93, 41, 51, 22, 113, 109, 60], ⟨368, true, (107549/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,8, false⟩, [94, 8, 75, 113, 114, 110, 61], ⟨378, true, (48383/500000)⟩⟩, ⟨.barycentric ⟨(2,4,6), 7, 3,1, false⟩, [23, 107, 40, 114, 28, 12, 109], ⟨137, false, (235051/500000)⟩⟩, ⟨.barycentric ⟨(2,4,6), 7, 3,9, false⟩, [24, 108, 41, 115, 28, 92, 45], ⟨379, false, (419101/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,6), 7, 4,9, false⟩, [25, 109, 42, 116, 70, 6], ⟨479, true, (9389/50000)⟩⟩, ⟨.barycentric ⟨(2,4,6), 7, 5,9, false⟩, [26, 110, 43, 117, 67, 111, 6], ⟨579, true, (18359/125000)⟩⟩]
def state54 : List Endpoint := [⟨579, true, (18359/125000)⟩, ⟨479, true, (9389/50000)⟩, ⟨379, false, (419101/1000000)⟩, ⟨137, false, (235051/500000)⟩, ⟨378, true, (48383/500000)⟩, ⟨368, true, (107549/1000000)⟩, ⟨689, true, (178773/1000000)⟩, ⟨569, true, (152277/1000000)⟩] ++ state53
theorem checked54 : replayWithCorners facts clauses state53 steps54 = some state54 := by
  decide +kernel

def steps55 : List Step := [⟨.barycentric ⟨(2,4,6), 7, 1,6, true⟩, [27, 111, 44, 118, 57, 83], ⟨167, false, (57213/250000)⟩⟩, ⟨.barycentric ⟨(2,4,6), 7, 6,9, false⟩, [28, 112, 45, 119, 117, 27], ⟨679, false, (127843/500000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 2,3, false⟩, [100, 10, 118, 30, 69, 33], ⟨236, true, (205887/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 2,4, true⟩, [101, 11, 119, 31, 101], ⟨246, false, (508979/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 2,8, false⟩, [102, 12, 120, 32, 43, 27], ⟨268, true, (208629/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 4,1, true⟩, [103, 13, 121, 33, 104, 57], ⟨146, false, (378963/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 2,9, false⟩, [104, 7, 30, 124, 104], ⟨279, false, (119143/200000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 5,9, false⟩, [22, 82, 51, 64, 75, 116, 7], ⟨569, true, (15233/100000)⟩⟩]
def state55 : List Endpoint := [⟨569, true, (15233/100000)⟩, ⟨279, false, (119143/200000)⟩, ⟨146, false, (378963/1000000)⟩, ⟨268, true, (208629/1000000)⟩, ⟨246, false, (508979/1000000)⟩, ⟨236, true, (205887/1000000)⟩, ⟨679, false, (127843/500000)⟩, ⟨167, false, (57213/250000)⟩] ++ state54
theorem checked55 : replayWithCorners facts clauses state54 steps55 = some state55 := by
  decide +kernel

def kept56 : List Endpoint := [⟨569, true, (15233/100000)⟩, ⟨279, false, (119143/200000)⟩, ⟨146, false, (378963/1000000)⟩, ⟨268, true, (208629/1000000)⟩, ⟨246, false, (508979/1000000)⟩, ⟨236, true, (205887/1000000)⟩, ⟨679, false, (127843/500000)⟩, ⟨167, false, (57213/250000)⟩, ⟨579, true, (18359/125000)⟩, ⟨479, true, (9389/50000)⟩, ⟨379, false, (419101/1000000)⟩, ⟨137, false, (235051/500000)⟩, ⟨378, true, (48383/500000)⟩, ⟨368, true, (107549/1000000)⟩, ⟨689, true, (178773/1000000)⟩, ⟨469, true, (68629/250000)⟩, ⟨456, true, (202523/1000000)⟩, ⟨346, false, (42561/62500)⟩, ⟨567, true, (164061/1000000)⟩, ⟨169, true, (24889/250000)⟩, ⟨147, true, (167137/1000000)⟩, ⟨457, true, (7179/62500)⟩, ⟨134, false, (875229/1000000)⟩, ⟨678, true, (136221/1000000)⟩, ⟨237, true, (190141/1000000)⟩, ⟨349, true, (486723/1000000)⟩, ⟨346, true, (46309/125000)⟩, ⟨134, true, (522549/1000000)⟩, ⟨289, true, (457449/1000000)⟩, ⟨246, true, (359229/1000000)⟩, ⟨259, false, (712269/1000000)⟩, ⟨35, true, (59959/125000)⟩, ⟨34, true, (211641/500000)⟩, ⟨24, true, (25293/62500)⟩, ⟨24, false, (321409/500000)⟩, ⟨14, false, (732669/1000000)⟩, ⟨248, true, (99641/500000)⟩, ⟨789, true, (86419/500000)⟩, ⟨69, true, (58707/500000)⟩, ⟨156, true, (27431/200000)⟩, ⟨267, true, (173229/1000000)⟩, ⟨257, true, (209983/1000000)⟩, ⟨146, true, (209213/1000000)⟩, ⟨369, true, (81537/500000)⟩, ⟨356, true, (60507/250000)⟩, ⟨357, true, (57301/500000)⟩, ⟨149, true, (22107/200000)⟩, ⟨359, true, (227723/1000000)⟩, ⟨347, true, (19609/200000)⟩, ⟨126, true, (123611/1000000)⟩, ⟨36, true, (36161/250000)⟩, ⟨139, true, (154789/1000000)⟩, ⟨389, true, (128047/1000000)⟩, ⟨138, true, (257/2000)⟩, ⟨259, true, (83651/250000)⟩, ⟨17, true, (21637/62500)⟩, ⟨249, true, (774249/1000000)⟩, ⟨679, true, (174399/1000000)⟩, ⟨367, true, (179427/1000000)⟩, ⟨26, false, (106957/500000)⟩, ⟨12, false, (249/1000)⟩, ⟨459, false, (249/1000)⟩, ⟨489, false, (43898356731/63001000000)⟩, ⟨458, false, (1298235891/2761000000)⟩, ⟨349, false, (52059629949/63001000000)⟩, ⟨345, false, (141208199/251000000)⟩, ⟨289, false, (220/251)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨234, false, (41580/63001)⟩, ⟨48, false, (189/251)⟩, ⟨39, false, (2908323117/3465055000)⟩, ⟨35, false, (220/251)⟩, ⟨168, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (109791801/251000000)⟩, ⟨348, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked56 : references state55 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 17, 18, 19, 20, 21, 22, 24, 25, 26, 27, 28, 29, 31, 36, 37, 42, 43, 44, 45, 46, 47, 49, 50, 51, 52, 53, 55, 56, 57, 58, 60, 61, 62, 65, 67, 68, 73, 74, 76, 77, 80, 82, 85, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134] = some kept56 := by decide +kernel

def steps56 : List Step := [⟨.barycentric ⟨(2,7,9), 6, 0,1, true⟩, [1, 57, 85, 40, 95, 55, 90], ⟨16, true, (132527/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,6), 7, 1,9, true⟩, [18, 81, 59, 49, 52, 47, 20], ⟨179, true, (109991/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,8), 7, 0,3, false⟩, [65, 79, 81, 23, 34, 33, 96], ⟨37, true, (234803/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,8), 7, 2,6, true⟩, [66, 80, 82, 24, 32, 89, 6], ⟨267, true, (86951/500000)⟩⟩, ⟨.barycentric ⟨(4,5,8), 7, 2,9, true⟩, [67, 81, 83, 25, 60, 58, 32], ⟨279, true, (28223/62500)⟩⟩, ⟨.barycentric ⟨(4,5,8), 7, 3,1, true⟩, [68, 82, 84, 26, 32, 88, 58], ⟨137, true, (267537/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,8), 7, 3,6, true⟩, [69, 83, 85, 27, 32, 50, 19], ⟨367, true, (186149/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,8), 7, 3,9, true⟩, [70, 84, 86, 28, 32, 54, 59], ⟨379, true, (109351/500000)⟩⟩]
def state56 : List Endpoint := [⟨379, true, (109351/500000)⟩, ⟨367, true, (186149/1000000)⟩, ⟨137, true, (267537/1000000)⟩, ⟨279, true, (28223/62500)⟩, ⟨267, true, (86951/500000)⟩, ⟨37, true, (234803/1000000)⟩, ⟨179, true, (109991/1000000)⟩, ⟨16, true, (132527/1000000)⟩] ++ kept56
theorem checked56 : replayWithCorners facts clauses kept56 steps56 = some state56 := by
  decide +kernel

def steps57 : List Step := [⟨.barycentric ⟨(4,5,8), 7, 1,6, false⟩, [71, 85, 87, 29, 50, 47, 84], ⟨167, true, (62359/500000)⟩⟩, ⟨.barycentric ⟨(4,5,8), 7, 6,9, true⟩, [72, 86, 88, 30, 24, 9, 23], ⟨679, true, (45739/250000)⟩⟩, ⟨.polynomial 0, [90, 1], ⟨124, true, (90571/125000)⟩⟩, ⟨.polynomial 72, [91, 1], ⟨249, true, (391403/500000)⟩⟩, ⟨.polynomial 74, [9, 104, 60], ⟨34, true, (53231/125000)⟩⟩, ⟨.polynomial 137, [63, 12, 95], ⟨13, true, (370171/1000000)⟩⟩, ⟨.polynomial 75, [107, 105, 30], ⟨45, true, (388523/1000000)⟩⟩, ⟨.polynomial 76, [108, 14, 57], ⟨14, true, (21737/50000)⟩⟩]
def state57 : List Endpoint := [⟨14, true, (21737/50000)⟩, ⟨45, true, (388523/1000000)⟩, ⟨13, true, (370171/1000000)⟩, ⟨34, true, (53231/125000)⟩, ⟨249, true, (391403/500000)⟩, ⟨124, true, (90571/125000)⟩, ⟨679, true, (45739/250000)⟩, ⟨167, true, (62359/500000)⟩] ++ state56
theorem checked57 : replayWithCorners facts clauses state56 steps57 = some state57 := by
  decide +kernel

def steps58 : List Step := [⟨.polynomial 77, [107, 105, 34], ⟨57, true, (350061/1000000)⟩⟩, ⟨.polynomial 79, [16, 106, 8], ⟨17, true, (70049/200000)⟩⟩, ⟨.polynomial 129, [107, 56, 8], ⟨79, true, (39337/100000)⟩⟩, ⟨.polynomial 80, [24, 68, 101], ⟨123, true, (211249/500000)⟩⟩, ⟨.polynomial 81, [25, 105, 63], ⟨239, true, (461961/1000000)⟩⟩, ⟨.polynomial 118, [108, 62, 42], ⟨245, true, (417847/1000000)⟩⟩, ⟨.polynomial 82, [109, 18, 102], ⟨246, true, (179951/500000)⟩⟩, ⟨.polynomial 83, [90, 0, 108], ⟨469, false, (423593/1000000)⟩⟩]
def state58 : List Endpoint := [⟨469, false, (423593/1000000)⟩, ⟨246, true, (179951/500000)⟩, ⟨245, true, (417847/1000000)⟩, ⟨239, true, (461961/1000000)⟩, ⟨123, true, (211249/500000)⟩, ⟨79, true, (39337/100000)⟩, ⟨17, true, (70049/200000)⟩, ⟨57, true, (350061/1000000)⟩] ++ state57
theorem checked58 : replayWithCorners facts clauses state57 steps58 = some state58 := by
  decide +kernel

def steps59 : List Step := [⟨.polynomial 130, [91, 111, 19], ⟨479, false, (331927/1000000)⟩⟩, ⟨.polynomial 85, [111, 110, 25], ⟨259, true, (33833/100000)⟩⟩, ⟨.polynomial 86, [27, 111, 16], ⟨267, false, (319759/1000000)⟩⟩, ⟨.polynomial 87, [30, 112, 41], ⟨289, true, (240201/500000)⟩⟩, ⟨.polynomial 88, [76, 22, 48], ⟨134, true, (532719/1000000)⟩⟩, ⟨.polynomial 89, [77, 22, 109], ⟨346, true, (188597/500000)⟩⟩, ⟨.polynomial 90, [78, 22, 39], ⟨349, true, (504527/1000000)⟩⟩, ⟨.polynomial 119, [52, 110, 108], ⟨458, true, (4701/15625)⟩⟩]
def state59 : List Endpoint := [⟨458, true, (4701/15625)⟩, ⟨349, true, (504527/1000000)⟩, ⟨346, true, (188597/500000)⟩, ⟨134, true, (532719/1000000)⟩, ⟨289, true, (240201/500000)⟩, ⟨267, false, (319759/1000000)⟩, ⟨259, true, (33833/100000)⟩, ⟨479, false, (331927/1000000)⟩] ++ state58
theorem checked59 : replayWithCorners facts clauses state58 steps59 = some state59 := by
  decide +kernel

def kept60 : List Endpoint := [⟨458, true, (4701/15625)⟩, ⟨349, true, (504527/1000000)⟩, ⟨346, true, (188597/500000)⟩, ⟨134, true, (532719/1000000)⟩, ⟨289, true, (240201/500000)⟩, ⟨267, false, (319759/1000000)⟩, ⟨259, true, (33833/100000)⟩, ⟨479, false, (331927/1000000)⟩, ⟨469, false, (423593/1000000)⟩, ⟨246, true, (179951/500000)⟩, ⟨245, true, (417847/1000000)⟩, ⟨239, true, (461961/1000000)⟩, ⟨123, true, (211249/500000)⟩, ⟨79, true, (39337/100000)⟩, ⟨17, true, (70049/200000)⟩, ⟨57, true, (350061/1000000)⟩, ⟨14, true, (21737/50000)⟩, ⟨45, true, (388523/1000000)⟩, ⟨13, true, (370171/1000000)⟩, ⟨34, true, (53231/125000)⟩, ⟨249, true, (391403/500000)⟩, ⟨124, true, (90571/125000)⟩, ⟨679, true, (45739/250000)⟩, ⟨167, true, (62359/500000)⟩, ⟨379, true, (109351/500000)⟩, ⟨367, true, (186149/1000000)⟩, ⟨137, true, (267537/1000000)⟩, ⟨279, true, (28223/62500)⟩, ⟨179, true, (109991/1000000)⟩, ⟨16, true, (132527/1000000)⟩, ⟨569, true, (15233/100000)⟩, ⟨146, false, (378963/1000000)⟩, ⟨246, false, (508979/1000000)⟩, ⟨679, false, (127843/500000)⟩, ⟨167, false, (57213/250000)⟩, ⟨579, true, (18359/125000)⟩, ⟨479, true, (9389/50000)⟩, ⟨379, false, (419101/1000000)⟩, ⟨137, false, (235051/500000)⟩, ⟨378, true, (48383/500000)⟩, ⟨689, true, (178773/1000000)⟩, ⟨469, true, (68629/250000)⟩, ⟨456, true, (202523/1000000)⟩, ⟨567, true, (164061/1000000)⟩, ⟨169, true, (24889/250000)⟩, ⟨134, false, (875229/1000000)⟩, ⟨678, true, (136221/1000000)⟩, ⟨237, true, (190141/1000000)⟩, ⟨259, false, (712269/1000000)⟩, ⟨24, true, (25293/62500)⟩, ⟨24, false, (321409/500000)⟩, ⟨14, false, (732669/1000000)⟩, ⟨248, true, (99641/500000)⟩, ⟨789, true, (86419/500000)⟩, ⟨146, true, (209213/1000000)⟩, ⟨369, true, (81537/500000)⟩, ⟨357, true, (57301/500000)⟩, ⟨149, true, (22107/200000)⟩, ⟨26, false, (106957/500000)⟩, ⟨12, false, (249/1000)⟩, ⟨459, false, (249/1000)⟩, ⟨489, false, (43898356731/63001000000)⟩, ⟨458, false, (1298235891/2761000000)⟩, ⟨349, false, (52059629949/63001000000)⟩, ⟨345, false, (141208199/251000000)⟩, ⟨289, false, (220/251)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨234, false, (41580/63001)⟩, ⟨48, false, (189/251)⟩, ⟨39, false, (2908323117/3465055000)⟩, ⟨35, false, (220/251)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (109791801/251000000)⟩, ⟨348, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked60 : references state59 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 30, 31, 32, 34, 36, 38, 39, 40, 41, 42, 43, 44, 46, 47, 48, 50, 51, 54, 55, 56, 62, 65, 66, 67, 68, 69, 74, 75, 77, 78, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127] = some kept60 := by decide +kernel

def steps60 : List Step := [⟨.polynomial 91, [78, 77, 46], ⟨468, true, (322221/1000000)⟩⟩, ⟨.polynomial 92, [78, 37, 54], ⟨489, true, (226809/500000)⟩⟩, ⟨.polynomial 120, [88, 22, 13, 54, 67], ⟨234, true, (188091/1000000)⟩⟩, ⟨.polynomial 6, [15, 85, 89, 6, 74], ⟨138, true, (673/5000)⟩⟩, ⟨.polynomial 121, [90, 5, 15, 86, 75], ⟨389, true, (136189/1000000)⟩⟩, ⟨.polynomial 94, [86, 44, 61, 1, 43], ⟨358, true, (122851/1000000)⟩⟩, ⟨.polynomial 95, [23, 91, 96, 16, 56], ⟨457, true, (116661/1000000)⟩⟩, ⟨.polynomial 131, [17, 64, 28, 86, 73], ⟨145, true, (64787/500000)⟩⟩]
def state60 : List Endpoint := [⟨145, true, (64787/500000)⟩, ⟨457, true, (116661/1000000)⟩, ⟨358, true, (122851/1000000)⟩, ⟨389, true, (136189/1000000)⟩, ⟨138, true, (673/5000)⟩, ⟨234, true, (188091/1000000)⟩, ⟨489, true, (226809/500000)⟩, ⟨468, true, (322221/1000000)⟩] ++ kept60
theorem checked60 : replayWithCorners facts clauses kept60 steps60 = some state60 := by
  decide +kernel

def steps61 : List Step := [⟨.polynomial 122, [29, 86, 93, 62, 40], ⟨147, true, (170619/1000000)⟩⟩, ⟨.polynomial 138, [94, 8, 61, 87, 41], ⟨478, true, (11911/125000)⟩⟩, ⟨.polynomial 97, [95, 51, 30, 88, 42], ⟨479, true, (24149/125000)⟩⟩, ⟨.polynomial 14, [104, 68, 99, 32, 62], ⟨129, true, (53001/500000)⟩⟩, ⟨.polynomial 98, [15, 56, 92, 69, 43], ⟨139, true, (83537/500000)⟩⟩, ⟨.polynomial 132, [104, 93, 42, 15, 44], ⟨36, true, (154731/1000000)⟩⟩, ⟨.polynomial 123, [23, 69, 97, 16, 22], ⟨236, true, (221367/1000000)⟩⟩, ⟨.polynomial 124, [24, 59, 98, 69, 23], ⟨126, true, (130519/1000000)⟩⟩]
def state61 : List Endpoint := [⟨126, true, (130519/1000000)⟩, ⟨236, true, (221367/1000000)⟩, ⟨36, true, (154731/1000000)⟩, ⟨139, true, (83537/500000)⟩, ⟨129, true, (53001/500000)⟩, ⟨479, true, (24149/125000)⟩, ⟨478, true, (11911/125000)⟩, ⟨147, true, (170619/1000000)⟩] ++ state60
theorem checked61 : replayWithCorners facts clauses state60 steps61 = some state61 := by
  decide +kernel

def steps62 : List Step := [⟨.polynomial 100, [25, 56, 99, 15, 24], ⟨268, true, (55659/250000)⟩⟩, ⟨.polynomial 139, [60, 61, 47, 40, 50], ⟨156, true, (138183/1000000)⟩⟩, ⟨.polynomial 133, [108, 45, 31, 103, 25], ⟨27, true, (3699/15625)⟩⟩, ⟨.polynomial 134, [66, 97, 104, 44, 24], ⟨347, true, (109441/1000000)⟩⟩, ⟨.polynomial 102, [31, 99, 26, 21, 86], ⟨359, true, (48753/200000)⟩⟩, ⟨.polynomial 19, [41, 97, 9, 100, 69], ⟨149, true, (2321/20000)⟩⟩, ⟨.polynomial 103, [28, 20, 26, 101, 88], ⟨589, true, (226071/1000000)⟩⟩, ⟨.polynomial 104, [1, 63, 21, 67, 31], ⟨189, true, (15559/100000)⟩⟩]
def state62 : List Endpoint := [⟨189, true, (15559/100000)⟩, ⟨589, true, (226071/1000000)⟩, ⟨149, true, (2321/20000)⟩, ⟨359, true, (48753/200000)⟩, ⟨347, true, (109441/1000000)⟩, ⟨27, true, (3699/15625)⟩, ⟨156, true, (138183/1000000)⟩, ⟨268, true, (55659/250000)⟩] ++ state61
theorem checked62 : replayWithCorners facts clauses state61 steps62 = some state62 := by
  decide +kernel

def steps63 : List Step := [⟨.polynomial 105, [99, 43, 63, 41, 18, 114, 96], ⟨357, true, (117697/1000000)⟩⟩, ⟨.polynomial 140, [43, 110, 51, 74, 39, 22, 92], ⟨37, true, (118981/500000)⟩⟩, ⟨.polynomial 21, [107, 35, 8, 23, 106, 36, 93], ⟨356, true, (253599/1000000)⟩⟩, ⟨.polynomial 23, [107, 47, 71, 24, 14, 36, 94], ⟨369, true, (86513/500000)⟩⟩, ⟨.polynomial 24, [103, 48, 5, 113, 63, 80, 96], ⟨789, true, (178397/1000000)⟩⟩, ⟨.polynomial 141, [0, 50, 5, 114, 57, 81, 95], ⟨178, true, (188991/1000000)⟩⟩, ⟨.polynomial 25, [33, 113, 110, 50, 32, 18, 99], ⟨146, true, (215577/1000000)⟩⟩, ⟨.polynomial 30, [40, 18, 114, 34, 51, 111, 101], ⟨469, true, (864/3125)⟩⟩]
def state63 : List Endpoint := [⟨469, true, (864/3125)⟩, ⟨146, true, (215577/1000000)⟩, ⟨178, true, (188991/1000000)⟩, ⟨789, true, (178397/1000000)⟩, ⟨369, true, (86513/500000)⟩, ⟨356, true, (253599/1000000)⟩, ⟨37, true, (118981/500000)⟩, ⟨357, true, (117697/1000000)⟩] ++ state62
theorem checked63 : replayWithCorners facts clauses state62 steps63 = some state63 := by
  decide +kernel

def steps64 : List Step := [⟨.polynomial 32, [74, 28, 31, 113, 32, 112, 77], ⟨568, true, (28019/125000)⟩⟩, ⟨.polynomial 34, [85, 68, 37, 26, 53, 108, 94], ⟨257, true, (113459/500000)⟩⟩, ⟨.polynomial 142, [81, 11, 61, 28, 45, 109, 71], ⟨258, true, (84361/250000)⟩⟩, ⟨.polynomial 36, [44, 110, 113, 0, 120, 2, 97], ⟨267, true, (182259/1000000)⟩⟩, ⟨.polynomial 143, [122, 80, 31, 20, 40, 116, 105], ⟨168, true, (19047/200000)⟩⟩, ⟨.polynomial 125, [47, 81, 116, 21, 43, 6, 103], ⟨156, true, (144523/1000000)⟩⟩, ⟨.polynomial 126, [87, 82, 54, 121, 131, 6, 105], ⟨69, true, (121429/1000000)⟩⟩, ⟨.polynomial 43, [81, 78, 12, 29, 41, 114, 103], ⟨678, true, (140141/1000000)⟩⟩]
def state64 : List Endpoint := [⟨678, true, (140141/1000000)⟩, ⟨69, true, (121429/1000000)⟩, ⟨156, true, (144523/1000000)⟩, ⟨168, true, (19047/200000)⟩, ⟨267, true, (182259/1000000)⟩, ⟨258, true, (84361/250000)⟩, ⟨257, true, (113459/500000)⟩, ⟨568, true, (28019/125000)⟩] ++ state63
theorem checked64 : replayWithCorners facts clauses state63 steps64 = some state64 := by
  decide +kernel

def kept65 : List Endpoint := [⟨678, true, (140141/1000000)⟩, ⟨69, true, (121429/1000000)⟩, ⟨156, true, (144523/1000000)⟩, ⟨168, true, (19047/200000)⟩, ⟨267, true, (182259/1000000)⟩, ⟨257, true, (113459/500000)⟩, ⟨469, true, (864/3125)⟩, ⟨146, true, (215577/1000000)⟩, ⟨178, true, (188991/1000000)⟩, ⟨789, true, (178397/1000000)⟩, ⟨369, true, (86513/500000)⟩, ⟨356, true, (253599/1000000)⟩, ⟨37, true, (118981/500000)⟩, ⟨357, true, (117697/1000000)⟩, ⟨189, true, (15559/100000)⟩, ⟨149, true, (2321/20000)⟩, ⟨359, true, (48753/200000)⟩, ⟨347, true, (109441/1000000)⟩, ⟨27, true, (3699/15625)⟩, ⟨268, true, (55659/250000)⟩, ⟨126, true, (130519/1000000)⟩, ⟨236, true, (221367/1000000)⟩, ⟨36, true, (154731/1000000)⟩, ⟨139, true, (83537/500000)⟩, ⟨129, true, (53001/500000)⟩, ⟨479, true, (24149/125000)⟩, ⟨478, true, (11911/125000)⟩, ⟨147, true, (170619/1000000)⟩, ⟨145, true, (64787/500000)⟩, ⟨457, true, (116661/1000000)⟩, ⟨389, true, (136189/1000000)⟩, ⟨138, true, (673/5000)⟩, ⟨234, true, (188091/1000000)⟩, ⟨259, true, (33833/100000)⟩, ⟨17, true, (70049/200000)⟩, ⟨57, true, (350061/1000000)⟩, ⟨45, true, (388523/1000000)⟩, ⟨249, true, (391403/500000)⟩, ⟨124, true, (90571/125000)⟩, ⟨679, true, (45739/250000)⟩, ⟨379, true, (109351/500000)⟩, ⟨367, true, (186149/1000000)⟩, ⟨137, true, (267537/1000000)⟩, ⟨279, true, (28223/62500)⟩, ⟨246, false, (508979/1000000)⟩, ⟨167, false, (57213/250000)⟩, ⟨579, true, (18359/125000)⟩, ⟨379, false, (419101/1000000)⟩, ⟨689, true, (178773/1000000)⟩, ⟨24, true, (25293/62500)⟩, ⟨26, false, (106957/500000)⟩, ⟨12, false, (249/1000)⟩, ⟨459, false, (249/1000)⟩, ⟨489, false, (43898356731/63001000000)⟩, ⟨458, false, (1298235891/2761000000)⟩, ⟨349, false, (52059629949/63001000000)⟩, ⟨345, false, (141208199/251000000)⟩, ⟨289, false, (220/251)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨234, false, (41580/63001)⟩, ⟨48, false, (189/251)⟩, ⟨39, false, (2908323117/3465055000)⟩, ⟨35, false, (220/251)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (109791801/251000000)⟩, ⟨348, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked65 : references state64 [0, 1, 2, 3, 4, 6, 8, 9, 10, 11, 12, 13, 14, 15, 16, 18, 19, 20, 21, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 35, 36, 37, 46, 54, 55, 57, 60, 61, 62, 64, 65, 66, 67, 72, 74, 75, 77, 80, 89, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133] = some kept65 := by decide +kernel

def steps65 : List Step := [⟨.polynomial 112, [32, 9, 73, 43, 77, 25, 47], ⟨248, true, (111569/500000)⟩⟩, ⟨.polynomial 127, [50, 52, 60], ⟨14, false, (720807/1000000)⟩⟩, ⟨.polynomial 113, [52, 84, 46], ⟨24, false, (629893/1000000)⟩⟩, ⟨.polynomial 44, [21, 84, 79], ⟨24, true, (26421/62500)⟩⟩, ⟨.polynomial 45, [16, 85, 21], ⟨34, true, (440403/1000000)⟩⟩, ⟨.polynomial 135, [27, 85, 16], ⟨35, true, (50133/100000)⟩⟩, ⟨.polynomial 51, [27, 26, 77], ⟨123, true, (222443/500000)⟩⟩, ⟨.polynomial 52, [28, 81, 17], ⟨239, true, (487393/1000000)⟩⟩]
def state65 : List Endpoint := [⟨239, true, (487393/1000000)⟩, ⟨123, true, (222443/500000)⟩, ⟨35, true, (50133/100000)⟩, ⟨34, true, (440403/1000000)⟩, ⟨24, true, (26421/62500)⟩, ⟨24, false, (629893/1000000)⟩, ⟨14, false, (720807/1000000)⟩, ⟨248, true, (111569/500000)⟩] ++ kept65
theorem checked65 : replayWithCorners facts clauses kept65 steps65 = some state65 := by
  decide +kernel

def steps66 : List Step := [⟨.polynomial 53, [84, 13, 37], ⟨245, true, (436579/1000000)⟩⟩, ⟨.polynomial 128, [0, 67, 61], ⟨259, false, (172229/250000)⟩⟩, ⟨.polynomial 54, [86, 14, 79], ⟨246, true, (368259/1000000)⟩⟩, ⟨.polynomial 55, [69, 85, 17], ⟨246, false, (101403/200000)⟩⟩, ⟨.polynomial 56, [88, 70, 37], ⟨279, false, (590303/1000000)⟩⟩, ⟨.polynomial 57, [88, 33, 15], ⟨125, true, (184021/500000)⟩⟩, ⟨.polynomial 60, [34, 33, 17], ⟨128, true, (44839/100000)⟩⟩, ⟨.polynomial 114, [19, 89, 54], ⟨279, true, (91643/200000)⟩⟩]
def state66 : List Endpoint := [⟨279, true, (91643/200000)⟩, ⟨128, true, (44839/100000)⟩, ⟨125, true, (184021/500000)⟩, ⟨279, false, (590303/1000000)⟩, ⟨246, false, (101403/200000)⟩, ⟨246, true, (368259/1000000)⟩, ⟨259, false, (172229/250000)⟩, ⟨245, true, (436579/1000000)⟩] ++ state65
theorem checked66 : replayWithCorners facts clauses state65 steps66 = some state66 := by
  decide +kernel

def steps67 : List Step := [⟨.polynomial 61, [35, 90, 64], ⟨289, true, (494409/1000000)⟩⟩, ⟨.polynomial 115, [34, 30, 46], ⟨345, true, (343799/1000000)⟩⟩, ⟨.polynomial 116, [35, 60, 45], ⟨134, true, (547597/1000000)⟩⟩, ⟨.polynomial 62, [36, 60, 88], ⟨346, true, (38859/100000)⟩⟩, ⟨.polynomial 63, [37, 60, 45], ⟨349, true, (104267/200000)⟩⟩, ⟨.polynomial 64, [90, 47, 21], ⟨468, true, (328429/1000000)⟩⟩, ⟨.polynomial 144, [48, 47, 31], ⟨489, true, (466877/1000000)⟩⟩, ⟨.polynomial 67, [15, 10], ⟨237, true, (206151/1000000)⟩⟩]
def state67 : List Endpoint := [⟨237, true, (206151/1000000)⟩, ⟨489, true, (466877/1000000)⟩, ⟨468, true, (328429/1000000)⟩, ⟨349, true, (104267/200000)⟩, ⟨346, true, (38859/100000)⟩, ⟨134, true, (547597/1000000)⟩, ⟨345, true, (343799/1000000)⟩, ⟨289, true, (494409/1000000)⟩] ++ state66
theorem checked67 : replayWithCorners facts clauses state66 steps67 = some state67 := by
  decide +kernel

def steps68 : List Step := [⟨.polynomial 68, [32, 69], ⟨678, true, (18339/125000)⟩⟩, ⟨.polynomial 136, [53], ⟨134, false, (435213/500000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 7, 2,1, false⟩, [23, 102, 107, 44, 110, 85], ⟨127, false, (120789/200000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 7, 4,5, false⟩, [24, 103, 108, 45, 63, 18], ⟨457, true, (121821/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [94, 39, 108, 50, 107, 51, 96], ⟨169, true, (100859/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 5,7, true⟩, [94, 39, 30, 51, 64, 42, 75], ⟨567, true, (5343/31250)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 3,4, true⟩, [92, 101, 50, 51, 93, 4], ⟨346, false, (668639/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,5, false⟩, [93, 102, 51, 52, 22, 13, 59], ⟨456, true, (215199/1000000)⟩⟩]
def state68 : List Endpoint := [⟨456, true, (215199/1000000)⟩, ⟨346, false, (668639/1000000)⟩, ⟨567, true, (5343/31250)⟩, ⟨169, true, (100859/1000000)⟩, ⟨457, true, (121821/1000000)⟩, ⟨127, false, (120789/200000)⟩, ⟨134, false, (435213/500000)⟩, ⟨678, true, (18339/125000)⟩] ++ state67
theorem checked68 : replayWithCorners facts clauses state67 steps68 = some state68 := by
  decide +kernel

def steps69 : List Step := [⟨.barycentric ⟨(2,3,1), 6, 4,9, false⟩, [94, 103, 52, 53, 69, 11, 47], ⟨469, true, (36269/125000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 5,9, false⟩, [95, 104, 53, 54, 66, 49, 101], ⟨569, true, (19673/125000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 8,9, false⟩, [96, 105, 54, 55, 17, 64, 48], ⟨689, true, (193173/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 4,1, true⟩, [94, 42, 55, 24, 94], ⟨146, false, (377717/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,6), 7, 3,1, false⟩, [24, 105, 40, 112, 29, 10, 107], ⟨137, false, (226223/500000)⟩⟩, ⟨.barycentric ⟨(2,4,6), 7, 3,9, false⟩, [25, 106, 41, 113, 29, 92, 47], ⟨379, false, (402051/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,6), 7, 4,1, false⟩, [26, 107, 42, 114, 76, 45], ⟨147, true, (172447/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,6), 7, 4,8, true⟩, [27, 108, 43, 115, 38, 17], ⟨478, true, (25293/250000)⟩⟩]
def state69 : List Endpoint := [⟨478, true, (25293/250000)⟩, ⟨147, true, (172447/1000000)⟩, ⟨379, false, (402051/1000000)⟩, ⟨137, false, (226223/500000)⟩, ⟨146, false, (377717/1000000)⟩, ⟨689, true, (193173/1000000)⟩, ⟨569, true, (19673/125000)⟩, ⟨469, true, (36269/125000)⟩] ++ state68
theorem checked69 : replayWithCorners facts clauses state68 steps69 = some state69 := by
  decide +kernel

def kept70 : List Endpoint := [⟨478, true, (25293/250000)⟩, ⟨147, true, (172447/1000000)⟩, ⟨379, false, (402051/1000000)⟩, ⟨137, false, (226223/500000)⟩, ⟨146, false, (377717/1000000)⟩, ⟨689, true, (193173/1000000)⟩, ⟨569, true, (19673/125000)⟩, ⟨469, true, (36269/125000)⟩, ⟨456, true, (215199/1000000)⟩, ⟨346, false, (668639/1000000)⟩, ⟨567, true, (5343/31250)⟩, ⟨169, true, (100859/1000000)⟩, ⟨457, true, (121821/1000000)⟩, ⟨127, false, (120789/200000)⟩, ⟨134, false, (435213/500000)⟩, ⟨678, true, (18339/125000)⟩, ⟨237, true, (206151/1000000)⟩, ⟨489, true, (466877/1000000)⟩, ⟨349, true, (104267/200000)⟩, ⟨346, true, (38859/100000)⟩, ⟨134, true, (547597/1000000)⟩, ⟨289, true, (494409/1000000)⟩, ⟨279, true, (91643/200000)⟩, ⟨128, true, (44839/100000)⟩, ⟨125, true, (184021/500000)⟩, ⟨246, false, (101403/200000)⟩, ⟨246, true, (368259/1000000)⟩, ⟨259, false, (172229/250000)⟩, ⟨239, true, (487393/1000000)⟩, ⟨35, true, (50133/100000)⟩, ⟨34, true, (440403/1000000)⟩, ⟨24, true, (26421/62500)⟩, ⟨24, false, (629893/1000000)⟩, ⟨14, false, (720807/1000000)⟩, ⟨248, true, (111569/500000)⟩, ⟨69, true, (121429/1000000)⟩, ⟨156, true, (144523/1000000)⟩, ⟨168, true, (19047/200000)⟩, ⟨267, true, (182259/1000000)⟩, ⟨257, true, (113459/500000)⟩, ⟨146, true, (215577/1000000)⟩, ⟨789, true, (178397/1000000)⟩, ⟨369, true, (86513/500000)⟩, ⟨356, true, (253599/1000000)⟩, ⟨357, true, (117697/1000000)⟩, ⟨149, true, (2321/20000)⟩, ⟨359, true, (48753/200000)⟩, ⟨347, true, (109441/1000000)⟩, ⟨126, true, (130519/1000000)⟩, ⟨139, true, (83537/500000)⟩, ⟨129, true, (53001/500000)⟩, ⟨389, true, (136189/1000000)⟩, ⟨138, true, (673/5000)⟩, ⟨234, true, (188091/1000000)⟩, ⟨259, true, (33833/100000)⟩, ⟨17, true, (70049/200000)⟩, ⟨249, true, (391403/500000)⟩, ⟨124, true, (90571/125000)⟩, ⟨679, true, (45739/250000)⟩, ⟨367, true, (186149/1000000)⟩, ⟨26, false, (106957/500000)⟩, ⟨489, false, (43898356731/63001000000)⟩, ⟨458, false, (1298235891/2761000000)⟩, ⟨349, false, (52059629949/63001000000)⟩, ⟨345, false, (141208199/251000000)⟩, ⟨289, false, (220/251)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨234, false, (41580/63001)⟩, ⟨48, false, (189/251)⟩, ⟨39, false, (2908323117/3465055000)⟩, ⟨35, false, (220/251)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (109791801/251000000)⟩, ⟨348, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked70 : references state69 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 19, 20, 21, 23, 24, 25, 26, 28, 29, 30, 32, 34, 35, 36, 37, 38, 39, 41, 42, 43, 44, 45, 47, 49, 50, 51, 53, 55, 56, 57, 60, 63, 64, 70, 71, 72, 73, 74, 77, 78, 79, 81, 90, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124] = some kept70 := by decide +kernel

def steps70 : List Step := [⟨.barycentric ⟨(2,4,6), 7, 4,9, false⟩, [25, 77, 38, 84, 56, 7], ⟨479, true, (24601/125000)⟩⟩, ⟨.barycentric ⟨(2,4,6), 7, 5,9, false⟩, [26, 78, 39, 85, 55, 79, 7], ⟨579, true, (149809/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,6), 7, 1,6, true⟩, [27, 79, 40, 86, 50, 6], ⟨167, false, (21521/100000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 2,3, false⟩, [69, 10, 85, 29, 56, 31], ⟨236, true, (44947/200000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 2,8, false⟩, [70, 11, 86, 30, 38, 25], ⟨268, true, (231401/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 3,8, false⟩, [71, 12, 87, 31, 90, 86, 56], ⟨368, true, (22229/200000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 4,1, true⟩, [72, 13, 88, 32, 73, 51], ⟨146, false, (366477/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 8,9, true⟩, [73, 14, 89, 33, 72, 24], ⟨689, false, (182849/500000)⟩⟩]
def state70 : List Endpoint := [⟨689, false, (182849/500000)⟩, ⟨146, false, (366477/1000000)⟩, ⟨368, true, (22229/200000)⟩, ⟨268, true, (231401/1000000)⟩, ⟨236, true, (44947/200000)⟩, ⟨167, false, (21521/100000)⟩, ⟨579, true, (149809/1000000)⟩, ⟨479, true, (24601/125000)⟩] ++ kept70
theorem checked70 : replayWithCorners facts clauses kept70 steps70 = some state70 := by
  decide +kernel

def steps71 : List Step := [⟨.barycentric ⟨(2,4,9), 7, 2,9, false⟩, [74, 7, 30, 92, 74], ⟨279, false, (586687/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 3,8, false⟩, [75, 8, 31, 93, 94, 90, 60], ⟨378, true, (48791/500000)⟩⟩, ⟨.barycentric ⟨(2,7,9), 6, 0,1, true⟩, [1, 68, 92, 48, 102, 65, 97], ⟨16, true, (133777/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,6), 7, 1,9, true⟩, [20, 88, 70, 58, 60, 56, 22], ⟨179, true, (114297/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,8), 7, 0,3, false⟩, [74, 87, 12, 24, 42, 41, 103], ⟨37, true, (24957/100000)⟩⟩, ⟨.barycentric ⟨(4,5,8), 7, 2,1, true⟩, [75, 88, 13, 25, 70, 37, 36], ⟨127, true, (229687/500000)⟩⟩, ⟨.barycentric ⟨(4,5,8), 7, 2,6, true⟩, [76, 89, 14, 26, 40, 97, 9], ⟨267, true, (183299/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,8), 7, 2,9, true⟩, [77, 90, 15, 27, 71, 69, 36], ⟨279, true, (233339/500000)⟩⟩]
def state71 : List Endpoint := [⟨279, true, (233339/500000)⟩, ⟨267, true, (183299/1000000)⟩, ⟨127, true, (229687/500000)⟩, ⟨37, true, (24957/100000)⟩, ⟨179, true, (114297/1000000)⟩, ⟨16, true, (133777/1000000)⟩, ⟨378, true, (48791/500000)⟩, ⟨279, false, (586687/1000000)⟩] ++ state70
theorem checked71 : replayWithCorners facts clauses state70 steps71 = some state71 := by
  decide +kernel

def steps72 : List Step := [⟨.barycentric ⟨(4,5,8), 7, 3,1, true⟩, [78, 91, 16, 28, 36, 96, 68], ⟨137, true, (281441/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,8), 7, 3,6, true⟩, [79, 92, 17, 29, 36, 60, 11], ⟨367, true, (19667/100000)⟩⟩, ⟨.barycentric ⟨(4,5,8), 7, 3,9, true⟩, [80, 93, 18, 30, 36, 64, 69], ⟨379, true, (29439/125000)⟩⟩, ⟨.barycentric ⟨(4,5,8), 7, 1,6, false⟩, [81, 94, 19, 31, 59, 55, 56], ⟨167, true, (64821/500000)⟩⟩, ⟨.barycentric ⟨(4,5,8), 7, 6,9, true⟩, [82, 95, 20, 32, 27, 26, 25], ⟨679, true, (38583/200000)⟩⟩, ⟨.polynomial 0, [98, 1], ⟨124, true, (182373/250000)⟩⟩, ⟨.polynomial 72, [99, 1], ⟨249, true, (158553/200000)⟩⟩, ⟨.polynomial 74, [10, 112, 70], ⟨34, true, (452011/1000000)⟩⟩]
def state72 : List Endpoint := [⟨34, true, (452011/1000000)⟩, ⟨249, true, (158553/200000)⟩, ⟨124, true, (182373/250000)⟩, ⟨679, true, (38583/200000)⟩, ⟨167, true, (64821/500000)⟩, ⟨379, true, (29439/125000)⟩, ⟨367, true, (19667/100000)⟩, ⟨137, true, (281441/1000000)⟩] ++ state71
theorem checked72 : replayWithCorners facts clauses state71 steps72 = some state72 := by
  decide +kernel

def kept73 : List Endpoint := [⟨34, true, (452011/1000000)⟩, ⟨249, true, (158553/200000)⟩, ⟨124, true, (182373/250000)⟩, ⟨679, true, (38583/200000)⟩, ⟨167, true, (64821/500000)⟩, ⟨379, true, (29439/125000)⟩, ⟨367, true, (19667/100000)⟩, ⟨137, true, (281441/1000000)⟩, ⟨279, true, (233339/500000)⟩, ⟨267, true, (183299/1000000)⟩, ⟨127, true, (229687/500000)⟩, ⟨179, true, (114297/1000000)⟩, ⟨16, true, (133777/1000000)⟩, ⟨378, true, (48791/500000)⟩, ⟨279, false, (586687/1000000)⟩, ⟨689, false, (182849/500000)⟩, ⟨146, false, (366477/1000000)⟩, ⟨268, true, (231401/1000000)⟩, ⟨236, true, (44947/200000)⟩, ⟨167, false, (21521/100000)⟩, ⟨579, true, (149809/1000000)⟩, ⟨479, true, (24601/125000)⟩, ⟨478, true, (25293/250000)⟩, ⟨147, true, (172447/1000000)⟩, ⟨379, false, (402051/1000000)⟩, ⟨137, false, (226223/500000)⟩, ⟨689, true, (193173/1000000)⟩, ⟨569, true, (19673/125000)⟩, ⟨469, true, (36269/125000)⟩, ⟨456, true, (215199/1000000)⟩, ⟨567, true, (5343/31250)⟩, ⟨169, true, (100859/1000000)⟩, ⟨457, true, (121821/1000000)⟩, ⟨127, false, (120789/200000)⟩, ⟨134, false, (435213/500000)⟩, ⟨678, true, (18339/125000)⟩, ⟨237, true, (206151/1000000)⟩, ⟨259, false, (172229/250000)⟩, ⟨24, true, (26421/62500)⟩, ⟨24, false, (629893/1000000)⟩, ⟨14, false, (720807/1000000)⟩, ⟨248, true, (111569/500000)⟩, ⟨69, true, (121429/1000000)⟩, ⟨257, true, (113459/500000)⟩, ⟨146, true, (215577/1000000)⟩, ⟨789, true, (178397/1000000)⟩, ⟨369, true, (86513/500000)⟩, ⟨357, true, (117697/1000000)⟩, ⟨149, true, (2321/20000)⟩, ⟨347, true, (109441/1000000)⟩, ⟨126, true, (130519/1000000)⟩, ⟨129, true, (53001/500000)⟩, ⟨26, false, (106957/500000)⟩, ⟨489, false, (43898356731/63001000000)⟩, ⟨458, false, (1298235891/2761000000)⟩, ⟨349, false, (52059629949/63001000000)⟩, ⟨345, false, (141208199/251000000)⟩, ⟨289, false, (220/251)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨234, false, (41580/63001)⟩, ⟨48, false, (189/251)⟩, ⟨39, false, (2908323117/3465055000)⟩, ⟨35, false, (220/251)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (109791801/251000000)⟩, ⟨348, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked73 : references state72 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 14, 15, 16, 17, 19, 20, 21, 22, 23, 24, 25, 26, 27, 29, 30, 31, 32, 34, 35, 36, 37, 38, 39, 40, 51, 55, 56, 57, 58, 59, 63, 64, 65, 66, 68, 69, 71, 72, 74, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 116] = some kept73 := by decide +kernel

def steps73 : List Step := [⟨.polynomial 75, [82, 80, 29], ⟨45, true, (401199/1000000)⟩⟩, ⟨.polynomial 77, [81, 79, 31], ⟨57, true, (22311/62500)⟩⟩, ⟨.polynomial 79, [14, 80, 6], ⟨17, true, (356419/1000000)⟩⟩, ⟨.polynomial 129, [81, 45, 6], ⟨79, true, (25459/62500)⟩⟩, ⟨.polynomial 80, [22, 54, 75], ⟨123, true, (224127/500000)⟩⟩, ⟨.polynomial 81, [23, 79, 51], ⟨239, true, (490761/1000000)⟩⟩, ⟨.polynomial 118, [82, 49, 38], ⟨245, true, (441739/1000000)⟩⟩, ⟨.polynomial 82, [83, 16, 76], ⟨246, true, (369299/1000000)⟩⟩]
def state73 : List Endpoint := [⟨246, true, (369299/1000000)⟩, ⟨245, true, (441739/1000000)⟩, ⟨239, true, (490761/1000000)⟩, ⟨123, true, (224127/500000)⟩, ⟨79, true, (25459/62500)⟩, ⟨17, true, (356419/1000000)⟩, ⟨57, true, (22311/62500)⟩, ⟨45, true, (401199/1000000)⟩] ++ kept73
theorem checked73 : replayWithCorners facts clauses kept73 steps73 = some state73 := by
  decide +kernel

def steps74 : List Step := [⟨.polynomial 83, [66, 0, 82], ⟨469, false, (103549/250000)⟩⟩, ⟨.polynomial 130, [67, 85, 17], ⟨479, false, (316817/1000000)⟩⟩, ⟨.polynomial 85, [85, 84, 37], ⟨259, true, (42923/125000)⟩⟩, ⟨.polynomial 86, [20, 85, 14], ⟨279, true, (234607/500000)⟩⟩, ⟨.polynomial 86, [26, 86, 15], ⟨267, false, (75193/250000)⟩⟩, ⟨.polynomial 87, [30, 87, 39], ⟨289, true, (258787/500000)⟩⟩, ⟨.polynomial 88, [63, 21, 37], ⟨134, true, (563329/1000000)⟩⟩, ⟨.polynomial 89, [64, 21, 84], ⟨346, true, (399111/1000000)⟩⟩]
def state74 : List Endpoint := [⟨346, true, (399111/1000000)⟩, ⟨134, true, (563329/1000000)⟩, ⟨289, true, (258787/500000)⟩, ⟨267, false, (75193/250000)⟩, ⟨279, true, (234607/500000)⟩, ⟨259, true, (42923/125000)⟩, ⟨479, false, (316817/1000000)⟩, ⟨469, false, (103549/250000)⟩] ++ state73
theorem checked74 : replayWithCorners facts clauses state73 steps74 = some state74 := by
  decide +kernel

def steps75 : List Step := [⟨.polynomial 90, [65, 21, 37], ⟨349, true, (541761/1000000)⟩⟩, ⟨.polynomial 119, [49, 39, 84], ⟨458, true, (315993/1000000)⟩⟩, ⟨.polynomial 91, [87, 40, 53], ⟨468, true, (85221/250000)⟩⟩, ⟨.polynomial 92, [41, 40, 64], ⟨489, true, (476377/1000000)⟩⟩, ⟨.polynomial 93, [58, 71, 103, 21, 79], ⟨29, true, (135241/1000000)⟩⟩, ⟨.polynomial 120, [98, 22, 15, 62, 78], ⟨234, true, (209053/1000000)⟩⟩, ⟨.polynomial 6, [17, 95, 99, 7, 85], ⟨138, true, (142543/1000000)⟩⟩, ⟨.polynomial 121, [100, 6, 17, 96, 86], ⟨389, true, (72747/500000)⟩⟩]
def state75 : List Endpoint := [⟨389, true, (72747/500000)⟩, ⟨138, true, (142543/1000000)⟩, ⟨234, true, (209053/1000000)⟩, ⟨29, true, (135241/1000000)⟩, ⟨489, true, (476377/1000000)⟩, ⟨468, true, (85221/250000)⟩, ⟨458, true, (315993/1000000)⟩, ⟨349, true, (541761/1000000)⟩] ++ state74
theorem checked75 : replayWithCorners facts clauses state74 steps75 = some state75 := by
  decide +kernel

def steps76 : List Step := [⟨.polynomial 94, [96, 37, 71, 1, 49], ⟨358, true, (131421/1000000)⟩⟩, ⟨.polynomial 95, [24, 101, 106, 18, 64], ⟨457, true, (62227/500000)⟩⟩, ⟨.polynomial 14, [109, 74, 105, 28, 66], ⟨129, true, (109093/1000000)⟩⟩, ⟨.polynomial 132, [109, 98, 39, 11, 43], ⟨36, true, (169289/1000000)⟩⟩, ⟨.polynomial 123, [20, 74, 102, 12, 19], ⟨236, true, (243883/1000000)⟩⟩, ⟨.polynomial 124, [21, 60, 103, 73, 20], ⟨126, true, (13833/100000)⟩⟩, ⟨.polynomial 100, [22, 56, 104, 11, 21], ⟨268, true, (248773/1000000)⟩⟩, ⟨.polynomial 145, [15, 62, 102, 59, 47], ⟨369, true, (183471/1000000)⟩⟩]
def state76 : List Endpoint := [⟨369, true, (183471/1000000)⟩, ⟨268, true, (248773/1000000)⟩, ⟨126, true, (13833/100000)⟩, ⟨236, true, (243883/1000000)⟩, ⟨36, true, (169289/1000000)⟩, ⟨129, true, (109093/1000000)⟩, ⟨457, true, (62227/500000)⟩, ⟨358, true, (131421/1000000)⟩] ++ state75
theorem checked76 : replayWithCorners facts clauses state75 steps76 = some state76 := by
  decide +kernel

def steps77 : List Step := [⟨.polynomial 133, [113, 20, 28, 108, 22], ⟨27, true, (257309/1000000)⟩⟩, ⟨.polynomial 134, [69, 102, 109, 39, 20], ⟨347, true, (124553/1000000)⟩⟩, ⟨.polynomial 146, [70, 79, 22, 47, 58], ⟨278, true, (41071/200000)⟩⟩, ⟨.polynomial 147, [111, 39, 45, 104, 22], ⟨147, true, (91063/500000)⟩⟩, ⟨.polynomial 148, [112, 71, 1, 105, 23], ⟨478, true, (5443/50000)⟩⟩, ⟨.polynomial 149, [113, 40, 25, 106, 24], ⟨479, true, (204733/1000000)⟩⟩, ⟨.polynomial 102, [32, 108, 27, 21, 96], ⟨359, true, (264317/1000000)⟩⟩, ⟨.polynomial 19, [40, 107, 12, 109, 76], ⟨149, true, (60873/500000)⟩⟩]
def state77 : List Endpoint := [⟨149, true, (60873/500000)⟩, ⟨359, true, (264317/1000000)⟩, ⟨479, true, (204733/1000000)⟩, ⟨478, true, (5443/50000)⟩, ⟨147, true, (91063/500000)⟩, ⟨278, true, (41071/200000)⟩, ⟨347, true, (124553/1000000)⟩, ⟨27, true, (257309/1000000)⟩] ++ state76
theorem checked77 : replayWithCorners facts clauses state76 steps77 = some state77 := by
  decide +kernel

def kept78 : List Endpoint := [⟨149, true, (60873/500000)⟩, ⟨359, true, (264317/1000000)⟩, ⟨479, true, (204733/1000000)⟩, ⟨478, true, (5443/50000)⟩, ⟨147, true, (91063/500000)⟩, ⟨347, true, (124553/1000000)⟩, ⟨27, true, (257309/1000000)⟩, ⟨369, true, (183471/1000000)⟩, ⟨268, true, (248773/1000000)⟩, ⟨126, true, (13833/100000)⟩, ⟨236, true, (243883/1000000)⟩, ⟨36, true, (169289/1000000)⟩, ⟨457, true, (62227/500000)⟩, ⟨358, true, (131421/1000000)⟩, ⟨389, true, (72747/500000)⟩, ⟨138, true, (142543/1000000)⟩, ⟨234, true, (209053/1000000)⟩, ⟨29, true, (135241/1000000)⟩, ⟨489, true, (476377/1000000)⟩, ⟨468, true, (85221/250000)⟩, ⟨458, true, (315993/1000000)⟩, ⟨349, true, (541761/1000000)⟩, ⟨346, true, (399111/1000000)⟩, ⟨134, true, (563329/1000000)⟩, ⟨289, true, (258787/500000)⟩, ⟨279, true, (234607/500000)⟩, ⟨259, true, (42923/125000)⟩, ⟨469, false, (103549/250000)⟩, ⟨246, true, (369299/1000000)⟩, ⟨245, true, (441739/1000000)⟩, ⟨239, true, (490761/1000000)⟩, ⟨17, true, (356419/1000000)⟩, ⟨57, true, (22311/62500)⟩, ⟨45, true, (401199/1000000)⟩, ⟨34, true, (452011/1000000)⟩, ⟨249, true, (158553/200000)⟩, ⟨124, true, (182373/250000)⟩, ⟨679, true, (38583/200000)⟩, ⟨379, true, (29439/125000)⟩, ⟨367, true, (19667/100000)⟩, ⟨137, true, (281441/1000000)⟩, ⟨127, true, (229687/500000)⟩, ⟨179, true, (114297/1000000)⟩, ⟨378, true, (48791/500000)⟩, ⟨689, false, (182849/500000)⟩, ⟨146, false, (366477/1000000)⟩, ⟨167, false, (21521/100000)⟩, ⟨579, true, (149809/1000000)⟩, ⟨379, false, (402051/1000000)⟩, ⟨137, false, (226223/500000)⟩, ⟨689, true, (193173/1000000)⟩, ⟨456, true, (215199/1000000)⟩, ⟨169, true, (100859/1000000)⟩, ⟨127, false, (120789/200000)⟩, ⟨134, false, (435213/500000)⟩, ⟨237, true, (206151/1000000)⟩, ⟨248, true, (111569/500000)⟩, ⟨26, false, (106957/500000)⟩, ⟨489, false, (43898356731/63001000000)⟩, ⟨458, false, (1298235891/2761000000)⟩, ⟨349, false, (52059629949/63001000000)⟩, ⟨345, false, (141208199/251000000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨234, false, (41580/63001)⟩, ⟨48, false, (189/251)⟩, ⟨39, false, (2908323117/3465055000)⟩, ⟨35, false, (220/251)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (109791801/251000000)⟩, ⟨348, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked78 : references state77 [0, 1, 2, 3, 4, 6, 7, 8, 9, 10, 11, 12, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 28, 29, 31, 32, 33, 34, 37, 38, 39, 40, 41, 42, 43, 45, 46, 47, 50, 51, 53, 55, 56, 59, 60, 64, 65, 66, 69, 71, 73, 74, 76, 81, 92, 93, 94, 95, 96, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123] = some kept78 := by decide +kernel

def steps78 : List Step := [⟨.polynomial 103, [26, 18, 24, 74, 62], ⟨589, true, (241547/1000000)⟩⟩, ⟨.polynomial 150, [22, 53, 8, 1, 28], ⟨139, true, (3717/20000)⟩⟩, ⟨.polynomial 104, [2, 52, 20, 54, 29], ⟨189, true, (8639/50000)⟩⟩, ⟨.polynomial 105, [74, 37, 46, 36, 16, 88, 71], ⟨357, true, (124051/1000000)⟩⟩, ⟨.polynomial 23, [79, 39, 56, 20, 2, 32, 67], ⟨369, true, (186477/1000000)⟩⟩, ⟨.polynomial 24, [76, 40, 4, 85, 52, 61, 69], ⟨789, true, (187853/1000000)⟩⟩, ⟨.polynomial 141, [0, 42, 3, 86, 48, 62, 68], ⟨178, true, (203777/1000000)⟩⟩, ⟨.polynomial 30, [35, 5, 85, 30, 42, 82, 73], ⟨469, true, (295081/1000000)⟩⟩]
def state78 : List Endpoint := [⟨469, true, (295081/1000000)⟩, ⟨178, true, (203777/1000000)⟩, ⟨789, true, (187853/1000000)⟩, ⟨369, true, (186477/1000000)⟩, ⟨357, true, (124051/1000000)⟩, ⟨189, true, (8639/50000)⟩, ⟨139, true, (3717/20000)⟩, ⟨589, true, (241547/1000000)⟩] ++ kept78
theorem checked78 : replayWithCorners facts clauses kept78 steps78 = some state78 := by
  decide +kernel

def steps79 : List Step := [⟨.polynomial 32, [59, 23, 27, 84, 28, 83, 62], ⟨568, true, (60077/250000)⟩⟩, ⟨.polynomial 151, [38, 4, 83, 19, 35, 31, 71], ⟨356, true, (138109/500000)⟩⟩, ⟨.polynomial 34, [66, 57, 34, 22, 45, 81, 68], ⟨257, true, (61557/250000)⟩⟩, ⟨.polynomial 142, [66, 10, 36, 24, 41, 82, 59], ⟨258, true, (390747/1000000)⟩⟩, ⟨.polynomial 36, [40, 83, 85, 0, 92, 3, 71], ⟨267, true, (6183/31250)⟩⟩, ⟨.polynomial 152, [29, 65, 34, 22, 48, 88, 78], ⟨146, true, (1409/6250)⟩⟩, ⟨.polynomial 143, [95, 66, 28, 23, 38, 89, 79], ⟨168, true, (103109/1000000)⟩⟩, ⟨.polynomial 125, [44, 67, 89, 24, 41, 1, 77], ⟨156, true, (153829/1000000)⟩⟩]
def state79 : List Endpoint := [⟨156, true, (153829/1000000)⟩, ⟨168, true, (103109/1000000)⟩, ⟨146, true, (1409/6250)⟩, ⟨267, true, (6183/31250)⟩, ⟨258, true, (390747/1000000)⟩, ⟨257, true, (61557/250000)⟩, ⟨356, true, (138109/500000)⟩, ⟨568, true, (60077/250000)⟩] ++ state78
theorem checked79 : replayWithCorners facts clauses state78 steps79 = some state79 := by
  decide +kernel

def steps80 : List Step := [⟨.polynomial 153, [32, 9, 93, 57, 97, 20, 65], ⟨248, true, (45203/200000)⟩⟩, ⟨.polynomial 154, [104, 54, 48, 95, 23, 69, 70], ⟨69, true, (127561/1000000)⟩⟩, ⟨.polynomial 155, [95, 96, 1, 13, 99, 10, 62], ⟨234, true, (213941/1000000)⟩⟩, ⟨.polynomial 40, [0, 13, 54, 62, 49, 22, 79], ⟨278, true, (103453/500000)⟩⟩, ⟨.polynomial 41, [94, 0, 46, 23, 55, 91, 84], ⟨789, true, (188913/1000000)⟩⟩, ⟨.polynomial 43, [72, 64, 11, 24, 43, 92, 82], ⟨678, true, (9797/62500)⟩⟩, ⟨.polynomial 112, [3, 1, 99, 47, 103, 24, 70], ⟨248, true, (128209/500000)⟩⟩, ⟨.polynomial 44, [29, 108, 103], ⟨24, true, (443309/1000000)⟩⟩]
def state80 : List Endpoint := [⟨24, true, (443309/1000000)⟩, ⟨248, true, (128209/500000)⟩, ⟨678, true, (9797/62500)⟩, ⟨789, true, (188913/1000000)⟩, ⟨278, true, (103453/500000)⟩, ⟨234, true, (213941/1000000)⟩, ⟨69, true, (127561/1000000)⟩, ⟨248, true, (45203/200000)⟩] ++ state79
theorem checked80 : replayWithCorners facts clauses state79 steps80 = some state80 := by
  decide +kernel

def kept81 : List Endpoint := [⟨24, true, (443309/1000000)⟩, ⟨248, true, (128209/500000)⟩, ⟨678, true, (9797/62500)⟩, ⟨789, true, (188913/1000000)⟩, ⟨234, true, (213941/1000000)⟩, ⟨69, true, (127561/1000000)⟩, ⟨156, true, (153829/1000000)⟩, ⟨168, true, (103109/1000000)⟩, ⟨267, true, (6183/31250)⟩, ⟨257, true, (61557/250000)⟩, ⟨356, true, (138109/500000)⟩, ⟨469, true, (295081/1000000)⟩, ⟨178, true, (203777/1000000)⟩, ⟨369, true, (186477/1000000)⟩, ⟨357, true, (124051/1000000)⟩, ⟨189, true, (8639/50000)⟩, ⟨139, true, (3717/20000)⟩, ⟨149, true, (60873/500000)⟩, ⟨359, true, (264317/1000000)⟩, ⟨479, true, (204733/1000000)⟩, ⟨478, true, (5443/50000)⟩, ⟨147, true, (91063/500000)⟩, ⟨347, true, (124553/1000000)⟩, ⟨268, true, (248773/1000000)⟩, ⟨126, true, (13833/100000)⟩, ⟨236, true, (243883/1000000)⟩, ⟨36, true, (169289/1000000)⟩, ⟨457, true, (62227/500000)⟩, ⟨389, true, (72747/500000)⟩, ⟨138, true, (142543/1000000)⟩, ⟨29, true, (135241/1000000)⟩, ⟨259, true, (42923/125000)⟩, ⟨17, true, (356419/1000000)⟩, ⟨57, true, (22311/62500)⟩, ⟨249, true, (158553/200000)⟩, ⟨679, true, (38583/200000)⟩, ⟨379, true, (29439/125000)⟩, ⟨367, true, (19667/100000)⟩, ⟨137, true, (281441/1000000)⟩, ⟨127, true, (229687/500000)⟩, ⟨146, false, (366477/1000000)⟩, ⟨167, false, (21521/100000)⟩, ⟨579, true, (149809/1000000)⟩, ⟨689, true, (193173/1000000)⟩, ⟨456, true, (215199/1000000)⟩, ⟨26, false, (106957/500000)⟩, ⟨489, false, (43898356731/63001000000)⟩, ⟨458, false, (1298235891/2761000000)⟩, ⟨349, false, (52059629949/63001000000)⟩, ⟨345, false, (141208199/251000000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨234, false, (41580/63001)⟩, ⟨48, false, (189/251)⟩, ⟨39, false, (2908323117/3465055000)⟩, ⟨35, false, (220/251)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (109791801/251000000)⟩, ⟨348, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked81 : references state80 [0, 1, 2, 3, 5, 6, 8, 9, 11, 13, 14, 16, 17, 19, 20, 21, 22, 24, 25, 26, 27, 28, 29, 32, 33, 34, 35, 36, 38, 39, 41, 50, 55, 56, 59, 61, 62, 63, 64, 65, 69, 70, 71, 74, 75, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111] = some kept81 := by decide +kernel

def steps81 : List Step := [⟨.polynomial 51, [25, 24, 63], ⟨123, true, (475213/1000000)⟩⟩, ⟨.polynomial 51, [55, 25, 64], ⟨236, false, (21433/50000)⟩⟩, ⟨.polynomial 52, [27, 68, 15], ⟨239, true, (3271/6250)⟩⟩, ⟨.polynomial 53, [71, 12, 30], ⟨245, true, (231841/500000)⟩⟩, ⟨.polynomial 156, [72, 43, 25], ⟨124, true, (1469/2000)⟩⟩, ⟨.polynomial 54, [73, 13, 66], ⟨246, true, (23991/62500)⟩⟩, ⟨.polynomial 55, [56, 72, 17], ⟨246, false, (244207/500000)⟩⟩, ⟨.polynomial 55, [1, 57, 73], ⟨469, false, (399639/1000000)⟩⟩]
def state81 : List Endpoint := [⟨469, false, (399639/1000000)⟩, ⟨246, false, (244207/500000)⟩, ⟨246, true, (23991/62500)⟩, ⟨124, true, (1469/2000)⟩, ⟨245, true, (231841/500000)⟩, ⟨239, true, (3271/6250)⟩, ⟨236, false, (21433/50000)⟩, ⟨123, true, (475213/1000000)⟩] ++ kept81
theorem checked81 : replayWithCorners facts clauses kept81 steps81 = some state81 := by
  decide +kernel

def steps82 : List Step := [⟨.polynomial 56, [76, 58, 27], ⟨279, false, (289381/500000)⟩⟩, ⟨.polynomial 57, [76, 33, 15], ⟨125, true, (385159/1000000)⟩⟩, ⟨.polynomial 60, [34, 33, 17], ⟨128, true, (122553/250000)⟩⟩, ⟨.polynomial 114, [19, 77, 46], ⟨279, true, (483771/1000000)⟩⟩, ⟨.polynomial 61, [35, 78, 55], ⟨289, true, (267473/500000)⟩⟩, ⟨.polynomial 115, [35, 27, 40], ⟨345, true, (186529/500000)⟩⟩, ⟨.polynomial 116, [36, 52, 35], ⟨134, true, (14703/25000)⟩⟩, ⟨.polynomial 62, [37, 52, 76], ⟨346, true, (414223/1000000)⟩⟩]
def state82 : List Endpoint := [⟨346, true, (414223/1000000)⟩, ⟨134, true, (14703/25000)⟩, ⟨345, true, (186529/500000)⟩, ⟨289, true, (267473/500000)⟩, ⟨279, true, (483771/1000000)⟩, ⟨128, true, (122553/250000)⟩, ⟨125, true, (385159/1000000)⟩, ⟨279, false, (289381/500000)⟩] ++ state81
theorem checked82 : replayWithCorners facts clauses state81 steps82 = some state82 := by
  decide +kernel

def steps83 : List Step := [⟨.polynomial 63, [38, 52, 35], ⟨349, true, (282399/500000)⟩⟩, ⟨.polynomial 64, [78, 37, 19], ⟨468, true, (89653/250000)⟩⟩, ⟨.polynomial 67, [15, 9], ⟨237, true, (227269/1000000)⟩⟩, ⟨.polynomial 68, [31, 60], ⟨678, true, (40227/250000)⟩⟩, ⟨.polynomial 157, [64, 60], ⟨145, true, (69053/500000)⟩⟩, ⟨.polynomial 136, [0], ⟨134, false, (430947/500000)⟩⟩, ⟨.polynomial 158, [8], ⟨135, false, (313471/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [81, 33, 95, 49, 94, 39, 83], ⟨169, true, (102851/1000000)⟩⟩]
def state83 : List Endpoint := [⟨169, true, (102851/1000000)⟩, ⟨135, false, (313471/500000)⟩, ⟨134, false, (430947/500000)⟩, ⟨145, true, (69053/500000)⟩, ⟨678, true, (40227/250000)⟩, ⟨237, true, (227269/1000000)⟩, ⟨468, true, (89653/250000)⟩, ⟨349, true, (282399/500000)⟩] ++ state82
theorem checked83 : replayWithCorners facts clauses state82 steps83 = some state83 := by
  decide +kernel

def steps84 : List Step := [⟨.barycentric ⟨(0,3,9), 6, 5,7, true⟩, [81, 37, 29, 50, 57, 38, 66], ⟨567, true, (45249/250000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,5, false⟩, [79, 88, 49, 50, 21, 11, 4], ⟨456, true, (233227/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,1, false⟩, [80, 89, 50, 51, 21, 11], ⟨146, true, (45353/200000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,9, false⟩, [81, 90, 51, 52, 61, 10, 44], ⟨469, true, (309161/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 5,9, false⟩, [82, 91, 52, 53, 59, 46, 88], ⟨569, true, (41047/250000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 8,9, false⟩, [83, 92, 53, 54, 16, 57, 44], ⟨689, true, (42091/200000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 2,1, false⟩, [81, 3, 54, 24, 81], ⟨126, false, (132937/500000)⟩⟩, ⟨.barycentric ⟨(2,4,6), 7, 2,3, true⟩, [24, 92, 39, 99, 86, 29], ⟨237, false, (15321/31250)⟩⟩]
def state84 : List Endpoint := [⟨237, false, (15321/31250)⟩, ⟨126, false, (132937/500000)⟩, ⟨689, true, (42091/200000)⟩, ⟨569, true, (41047/250000)⟩, ⟨469, true, (309161/1000000)⟩, ⟨146, true, (45353/200000)⟩, ⟨456, true, (233227/1000000)⟩, ⟨567, true, (45249/250000)⟩] ++ state83
theorem checked84 : replayWithCorners facts clauses state83 steps84 = some state84 := by
  decide +kernel

def steps85 : List Step := [⟨.barycentric ⟨(2,4,6), 7, 2,5, false⟩, [25, 93, 40, 100, 84, 99], ⟨257, false, (409523/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,6), 7, 2,1, false⟩, [26, 94, 41, 101, 84, 2], ⟨127, false, (59333/100000)⟩⟩, ⟨.barycentric ⟨(2,4,6), 7, 3,1, false⟩, [27, 95, 42, 102, 33, 12, 97], ⟨137, false, (425469/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,6), 7, 3,9, false⟩, [28, 96, 43, 103, 32, 83, 48], ⟨379, false, (188241/500000)⟩⟩, ⟨.barycentric ⟨(2,4,6), 7, 4,5, false⟩, [29, 97, 44, 104, 32, 10], ⟨457, true, (132699/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,6), 7, 4,1, false⟩, [30, 98, 45, 105, 32, 10], ⟨147, true, (45759/250000)⟩⟩, ⟨.barycentric ⟨(2,4,6), 7, 4,8, true⟩, [31, 99, 46, 106, 39, 20], ⟨478, true, (117109/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,6), 7, 4,9, false⟩, [32, 100, 47, 107, 73, 11], ⟨479, true, (10491/50000)⟩⟩]
def state85 : List Endpoint := [⟨479, true, (10491/50000)⟩, ⟨478, true, (117109/1000000)⟩, ⟨147, true, (45759/250000)⟩, ⟨457, true, (132699/1000000)⟩, ⟨379, false, (188241/500000)⟩, ⟨137, false, (425469/1000000)⟩, ⟨127, false, (59333/100000)⟩, ⟨257, false, (409523/1000000)⟩] ++ state84
theorem checked85 : replayWithCorners facts clauses state84 steps85 = some state85 := by
  decide +kernel

def kept86 : List Endpoint := [⟨479, true, (10491/50000)⟩, ⟨478, true, (117109/1000000)⟩, ⟨147, true, (45759/250000)⟩, ⟨457, true, (132699/1000000)⟩, ⟨379, false, (188241/500000)⟩, ⟨137, false, (425469/1000000)⟩, ⟨127, false, (59333/100000)⟩, ⟨257, false, (409523/1000000)⟩, ⟨237, false, (15321/31250)⟩, ⟨689, true, (42091/200000)⟩, ⟨569, true, (41047/250000)⟩, ⟨469, true, (309161/1000000)⟩, ⟨146, true, (45353/200000)⟩, ⟨456, true, (233227/1000000)⟩, ⟨567, true, (45249/250000)⟩, ⟨169, true, (102851/1000000)⟩, ⟨135, false, (313471/500000)⟩, ⟨678, true, (40227/250000)⟩, ⟨237, true, (227269/1000000)⟩, ⟨349, true, (282399/500000)⟩, ⟨346, true, (414223/1000000)⟩, ⟨134, true, (14703/25000)⟩, ⟨289, true, (267473/500000)⟩, ⟨279, true, (483771/1000000)⟩, ⟨128, true, (122553/250000)⟩, ⟨125, true, (385159/1000000)⟩, ⟨469, false, (399639/1000000)⟩, ⟨246, false, (244207/500000)⟩, ⟨246, true, (23991/62500)⟩, ⟨124, true, (1469/2000)⟩, ⟨239, true, (3271/6250)⟩, ⟨24, true, (443309/1000000)⟩, ⟨248, true, (128209/500000)⟩, ⟨789, true, (188913/1000000)⟩, ⟨234, true, (213941/1000000)⟩, ⟨69, true, (127561/1000000)⟩, ⟨156, true, (153829/1000000)⟩, ⟨168, true, (103109/1000000)⟩, ⟨267, true, (6183/31250)⟩, ⟨257, true, (61557/250000)⟩, ⟨356, true, (138109/500000)⟩, ⟨369, true, (186477/1000000)⟩, ⟨357, true, (124051/1000000)⟩, ⟨139, true, (3717/20000)⟩, ⟨149, true, (60873/500000)⟩, ⟨359, true, (264317/1000000)⟩, ⟨347, true, (124553/1000000)⟩, ⟨126, true, (13833/100000)⟩, ⟨389, true, (72747/500000)⟩, ⟨138, true, (142543/1000000)⟩, ⟨29, true, (135241/1000000)⟩, ⟨259, true, (42923/125000)⟩, ⟨17, true, (356419/1000000)⟩, ⟨249, true, (158553/200000)⟩, ⟨679, true, (38583/200000)⟩, ⟨26, false, (106957/500000)⟩, ⟨489, false, (43898356731/63001000000)⟩, ⟨458, false, (1298235891/2761000000)⟩, ⟨345, false, (141208199/251000000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨48, false, (189/251)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (109791801/251000000)⟩, ⟨348, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked86 : references state85 [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 12, 13, 14, 15, 16, 17, 20, 21, 23, 24, 25, 27, 28, 29, 30, 32, 33, 34, 35, 37, 40, 41, 43, 44, 45, 46, 47, 48, 49, 50, 53, 54, 56, 57, 58, 62, 64, 68, 69, 70, 71, 72, 74, 75, 85, 86, 87, 89, 90, 91, 92, 93, 94, 96, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115] = some kept86 := by decide +kernel

def steps86 : List Step := [⟨.barycentric ⟨(2,4,6), 7, 5,9, false⟩, [27, 67, 38, 74, 51, 68, 10], ⟨579, true, (154231/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,6), 7, 6,9, false⟩, [28, 68, 39, 75, 73, 27], ⟨679, false, (229739/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,6), 7, 8,9, false⟩, [29, 69, 40, 76, 24, 58, 11], ⟨789, false, (289501/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 2,3, false⟩, [62, 14, 75, 31, 37, 33], ⟨236, true, (125951/500000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 2,8, false⟩, [63, 15, 76, 32, 36, 26], ⟨268, true, (261483/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 3,8, false⟩, [64, 16, 77, 33, 80, 76, 53], ⟨368, true, (115989/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 3,9, true⟩, [65, 17, 78, 34, 68, 25], ⟨369, false, (141699/500000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 4,1, true⟩, [66, 18, 79, 35, 67, 51], ⟨146, false, (4329/12500)⟩⟩]
def state86 : List Endpoint := [⟨146, false, (4329/12500)⟩, ⟨369, false, (141699/500000)⟩, ⟨368, true, (115989/1000000)⟩, ⟨268, true, (261483/1000000)⟩, ⟨236, true, (125951/500000)⟩, ⟨789, false, (289501/1000000)⟩, ⟨679, false, (229739/1000000)⟩, ⟨579, true, (154231/1000000)⟩] ++ kept86
theorem checked86 : replayWithCorners facts clauses kept86 steps86 = some state86 := by
  decide +kernel

def steps87 : List Step := [⟨.barycentric ⟨(2,4,9), 7, 0,2, false⟩, [67, 8, 31, 82, 39, 58], ⟨27, true, (259029/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 2,4, true⟩, [68, 9, 32, 83, 68], ⟨247, false, (22863/125000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 2,9, false⟩, [69, 10, 33, 84, 69], ⟨279, false, (22947/40000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 3,8, false⟩, [70, 11, 34, 85, 86, 82, 59], ⟨378, true, (98569/1000000)⟩⟩, ⟨.barycentric ⟨(2,7,9), 6, 0,1, true⟩, [1, 66, 84, 50, 93, 64, 89], ⟨16, true, (135703/1000000)⟩⟩, ⟨.barycentric ⟨(2,7,9), 6, 2,4, true⟩, [2, 67, 85, 51, 3, 72], ⟨246, false, (117327/250000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 1,9, true⟩, [72, 17, 56, 60, 57, 58, 80], ⟨179, true, (121239/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,8), 7, 2,1, true⟩, [72, 80, 16, 18, 44, 40, 39], ⟨127, true, (483901/1000000)⟩⟩]
def state87 : List Endpoint := [⟨127, true, (483901/1000000)⟩, ⟨179, true, (121239/1000000)⟩, ⟨246, false, (117327/250000)⟩, ⟨16, true, (135703/1000000)⟩, ⟨378, true, (98569/1000000)⟩, ⟨279, false, (22947/40000)⟩, ⟨247, false, (22863/125000)⟩, ⟨27, true, (259029/1000000)⟩] ++ state86
theorem checked87 : replayWithCorners facts clauses state86 steps87 = some state87 := by
  decide +kernel

def steps88 : List Step := [⟨.barycentric ⟨(4,5,8), 7, 2,6, true⟩, [73, 81, 17, 19, 44, 89, 11], ⟨267, true, (7923/40000)⟩⟩, ⟨.barycentric ⟨(4,5,8), 7, 2,9, true⟩, [74, 82, 18, 20, 70, 68, 39], ⟨279, true, (486327/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,8), 7, 3,1, true⟩, [75, 83, 19, 21, 39, 88, 67], ⟨137, true, (304113/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,8), 7, 3,6, true⟩, [76, 84, 20, 22, 39, 59, 13], ⟨367, true, (107441/500000)⟩⟩, ⟨.barycentric ⟨(4,5,8), 7, 3,9, true⟩, [77, 85, 21, 23, 39, 65, 68], ⟨379, true, (12901/50000)⟩⟩, ⟨.barycentric ⟨(4,5,8), 7, 1,6, false⟩, [78, 86, 22, 24, 33, 57, 58], ⟨167, true, (70099/500000)⟩⟩, ⟨.barycentric ⟨(4,5,8), 7, 6,9, true⟩, [79, 87, 23, 25, 33, 32, 31], ⟨679, true, (102959/500000)⟩⟩, ⟨.polynomial 72, [90, 0], ⟨249, true, (100721/125000)⟩⟩]
def state88 : List Endpoint := [⟨249, true, (100721/125000)⟩, ⟨679, true, (102959/500000)⟩, ⟨167, true, (70099/500000)⟩, ⟨379, true, (12901/50000)⟩, ⟨367, true, (107441/500000)⟩, ⟨137, true, (304113/1000000)⟩, ⟨279, true, (486327/1000000)⟩, ⟨267, true, (7923/40000)⟩] ++ state87
theorem checked88 : replayWithCorners facts clauses state87 steps88 = some state88 := by
  decide +kernel

def steps89 : List Step := [⟨.polynomial 73, [15, 103, 98], ⟨24, true, (445029/1000000)⟩⟩, ⟨.polynomial 75, [105, 103, 38], ⟨45, true, (419227/1000000)⟩⟩, ⟨.polynomial 77, [104, 102, 40], ⟨57, true, (91749/250000)⟩⟩, ⟨.polynomial 79, [14, 103, 5], ⟨17, true, (368901/1000000)⟩⟩, ⟨.polynomial 129, [104, 63, 5], ⟨79, true, (426479/1000000)⟩⟩, ⟨.polynomial 80, [25, 76, 98], ⟨123, true, (15101/31250)⟩⟩, ⟨.polynomial 118, [104, 69, 33], ⟨245, true, (471927/1000000)⟩⟩, ⟨.polynomial 159, [105, 15, 33], ⟨124, true, (759937/1000000)⟩⟩]
def state89 : List Endpoint := [⟨124, true, (759937/1000000)⟩, ⟨245, true, (471927/1000000)⟩, ⟨123, true, (15101/31250)⟩, ⟨79, true, (426479/1000000)⟩, ⟨17, true, (368901/1000000)⟩, ⟨57, true, (91749/250000)⟩, ⟨45, true, (419227/1000000)⟩, ⟨24, true, (445029/1000000)⟩] ++ state88
theorem checked89 : replayWithCorners facts clauses state88 steps89 = some state89 := by
  decide +kernel

def kept90 : List Endpoint := [⟨124, true, (759937/1000000)⟩, ⟨245, true, (471927/1000000)⟩, ⟨123, true, (15101/31250)⟩, ⟨79, true, (426479/1000000)⟩, ⟨17, true, (368901/1000000)⟩, ⟨57, true, (91749/250000)⟩, ⟨45, true, (419227/1000000)⟩, ⟨24, true, (445029/1000000)⟩, ⟨249, true, (100721/125000)⟩, ⟨679, true, (102959/500000)⟩, ⟨167, true, (70099/500000)⟩, ⟨379, true, (12901/50000)⟩, ⟨367, true, (107441/500000)⟩, ⟨137, true, (304113/1000000)⟩, ⟨279, true, (486327/1000000)⟩, ⟨267, true, (7923/40000)⟩, ⟨127, true, (483901/1000000)⟩, ⟨179, true, (121239/1000000)⟩, ⟨246, false, (117327/250000)⟩, ⟨378, true, (98569/1000000)⟩, ⟨279, false, (22947/40000)⟩, ⟨146, false, (4329/12500)⟩, ⟨369, false, (141699/500000)⟩, ⟨368, true, (115989/1000000)⟩, ⟨268, true, (261483/1000000)⟩, ⟨789, false, (289501/1000000)⟩, ⟨679, false, (229739/1000000)⟩, ⟨579, true, (154231/1000000)⟩, ⟨479, true, (10491/50000)⟩, ⟨478, true, (117109/1000000)⟩, ⟨147, true, (45759/250000)⟩, ⟨379, false, (188241/500000)⟩, ⟨137, false, (425469/1000000)⟩, ⟨127, false, (59333/100000)⟩, ⟨257, false, (409523/1000000)⟩, ⟨237, false, (15321/31250)⟩, ⟨689, true, (42091/200000)⟩, ⟨569, true, (41047/250000)⟩, ⟨567, true, (45249/250000)⟩, ⟨169, true, (102851/1000000)⟩, ⟨135, false, (313471/500000)⟩, ⟨678, true, (40227/250000)⟩, ⟨237, true, (227269/1000000)⟩, ⟨248, true, (128209/500000)⟩, ⟨789, true, (188913/1000000)⟩, ⟨369, true, (186477/1000000)⟩, ⟨357, true, (124051/1000000)⟩, ⟨139, true, (3717/20000)⟩, ⟨149, true, (60873/500000)⟩, ⟨347, true, (124553/1000000)⟩, ⟨126, true, (13833/100000)⟩, ⟨26, false, (106957/500000)⟩, ⟨489, false, (43898356731/63001000000)⟩, ⟨458, false, (1298235891/2761000000)⟩, ⟨345, false, (141208199/251000000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (41580/63001)⟩, ⟨48, false, (189/251)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (109791801/251000000)⟩, ⟨348, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked90 : references state89 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 20, 21, 24, 25, 26, 27, 29, 30, 31, 32, 33, 34, 36, 37, 38, 39, 40, 41, 42, 46, 47, 48, 49, 50, 64, 65, 73, 74, 75, 76, 78, 79, 87, 88, 89, 90, 91, 92, 93, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 109, 110, 111, 112, 113] = some kept90 := by decide +kernel

def steps90 : List Step := [⟨.polynomial 82, [69, 15, 62], ⟨246, true, (15363/40000)⟩⟩, ⟨.polynomial 83, [56, 0, 68], ⟨469, false, (19971/50000)⟩⟩, ⟨.polynomial 130, [57, 71, 16], ⟨479, false, (18573/62500)⟩⟩, ⟨.polynomial 85, [71, 70, 40], ⟨259, true, (87547/250000)⟩⟩, ⟨.polynomial 86, [19, 71, 13], ⟨279, true, (496993/1000000)⟩⟩, ⟨.polynomial 86, [25, 72, 14], ⟨267, false, (274757/1000000)⟩⟩, ⟨.polynomial 87, [30, 73, 42], ⟨289, true, (282469/500000)⟩⟩, ⟨.polynomial 88, [56, 20, 37], ⟨134, true, (305851/500000)⟩⟩]
def state90 : List Endpoint := [⟨134, true, (305851/500000)⟩, ⟨289, true, (282469/500000)⟩, ⟨267, false, (274757/1000000)⟩, ⟨279, true, (496993/1000000)⟩, ⟨259, true, (87547/250000)⟩, ⟨479, false, (18573/62500)⟩, ⟨469, false, (19971/50000)⟩, ⟨246, true, (15363/40000)⟩] ++ kept90
theorem checked90 : replayWithCorners facts clauses kept90 steps90 = some state90 := by
  decide +kernel

def steps91 : List Step := [⟨.polynomial 89, [57, 20, 70], ⟨346, true, (86487/200000)⟩⟩, ⟨.polynomial 90, [58, 20, 37], ⟨349, true, (592393/1000000)⟩⟩, ⟨.polynomial 91, [72, 39, 51], ⟨468, true, (371017/1000000)⟩⟩, ⟨.polynomial 160, [13, 30, 81, 24, 46], ⟨138, true, (3871/25000)⟩⟩, ⟨.polynomial 94, [77, 31, 58, 0, 44], ⟨358, true, (73241/500000)⟩⟩, ⟨.polynomial 131, [14, 61, 13, 76, 68], ⟨145, true, (146183/1000000)⟩⟩, ⟨.polynomial 161, [6, 75, 61, 0, 54], ⟨149, true, (134073/1000000)⟩⟩, ⟨.polynomial 123, [14, 60, 82, 6, 13], ⟨236, true, (7/25)⟩⟩]
def state91 : List Endpoint := [⟨236, true, (7/25)⟩, ⟨149, true, (134073/1000000)⟩, ⟨145, true, (146183/1000000)⟩, ⟨358, true, (73241/500000)⟩, ⟨138, true, (3871/25000)⟩, ⟨468, true, (371017/1000000)⟩, ⟨349, true, (592393/1000000)⟩, ⟨346, true, (86487/200000)⟩] ++ state90
theorem checked91 : replayWithCorners facts clauses state90 steps91 = some state91 := by
  decide +kernel

def steps92 : List Step := [⟨.polynomial 162, [15, 26, 66, 78, 10], ⟨146, true, (607/2500)⟩⟩, ⟨.polynomial 124, [16, 56, 84, 0, 15], ⟨126, true, (19429/125000)⟩⟩, ⟨.polynomial 163, [17, 27, 85, 80, 12], ⟨469, true, (12773/40000)⟩⟩, ⟨.polynomial 145, [10, 58, 83, 0, 40], ⟨369, true, (6693/31250)⟩⟩, ⟨.polynomial 145, [11, 59, 84, 1, 42], ⟨146, true, (261729/1000000)⟩⟩, ⟨.polynomial 164, [33, 58, 1, 59, 47], ⟨356, true, (64461/200000)⟩⟩, ⟨.polynomial 165, [86, 31, 34, 61, 44], ⟨167, true, (145559/1000000)⟩⟩, ⟨.polynomial 166, [87, 59, 46, 62, 45], ⟨168, true, (111157/1000000)⟩⟩]
def state92 : List Endpoint := [⟨168, true, (111157/1000000)⟩, ⟨167, true, (145559/1000000)⟩, ⟨356, true, (64461/200000)⟩, ⟨146, true, (261729/1000000)⟩, ⟨369, true, (6693/31250)⟩, ⟨469, true, (12773/40000)⟩, ⟨126, true, (19429/125000)⟩, ⟨146, true, (607/2500)⟩] ++ state91
theorem checked92 : replayWithCorners facts clauses state91 steps92 = some state92 := by
  decide +kernel

def steps93 : List Step := [⟨.polynomial 167, [13, 63, 5, 0, 45], ⟨689, true, (106339/500000)⟩⟩, ⟨.polynomial 139, [63, 64, 62, 2, 51], ⟨156, true, (5783/31250)⟩⟩, ⟨.polynomial 134, [68, 88, 95, 38, 20], ⟨347, true, (149659/1000000)⟩⟩, ⟨.polynomial 146, [69, 71, 22, 46, 58], ⟨278, true, (763/3125)⟩⟩, ⟨.polynomial 147, [97, 5, 44, 90, 22], ⟨147, true, (10653/50000)⟩⟩, ⟨.polynomial 149, [98, 38, 24, 91, 26], ⟨267, true, (219979/1000000)⟩⟩, ⟨.polynomial 149, [99, 39, 25, 92, 24], ⟨479, true, (237921/1000000)⟩⟩, ⟨.polynomial 168, [3, 58, 26, 91, 56], ⟨257, true, (28973/100000)⟩⟩]
def state93 : List Endpoint := [⟨257, true, (28973/100000)⟩, ⟨479, true, (237921/1000000)⟩, ⟨267, true, (219979/1000000)⟩, ⟨147, true, (10653/50000)⟩, ⟨278, true, (763/3125)⟩, ⟨347, true, (149659/1000000)⟩, ⟨156, true, (5783/31250)⟩, ⟨689, true, (106339/500000)⟩] ++ state92
theorem checked93 : replayWithCorners facts clauses state92 steps93 = some state93 := by
  decide +kernel

def steps94 : List Step := [⟨.polynomial 168, [4, 59, 27, 92, 66], ⟨789, true, (204817/1000000)⟩⟩, ⟨.polynomial 168, [67, 58, 28, 93, 60], ⟨278, false, (234509/500000)⟩⟩, ⟨.polynomial 169, [7, 1, 53, 3, 65], ⟨478, true, (14371/100000)⟩⟩, ⟨.polynomial 170, [67, 61, 46, 12, 47], ⟨179, false, (140053/500000)⟩⟩, ⟨.polynomial 171, [48, 3, 55, 45, 67], ⟨678, true, (85407/500000)⟩⟩, ⟨.polynomial 172, [2, 64, 6, 97, 62], ⟨457, true, (152991/1000000)⟩⟩, ⟨.polynomial 173, [108, 5, 31, 57, 4], ⟨389, true, (7967/50000)⟩⟩, ⟨.polynomial 174, [110, 66, 42, 100, 3], ⟨59, true, (38561/200000)⟩⟩]
def state94 : List Endpoint := [⟨59, true, (38561/200000)⟩, ⟨389, true, (7967/50000)⟩, ⟨457, true, (152991/1000000)⟩, ⟨678, true, (85407/500000)⟩, ⟨179, false, (140053/500000)⟩, ⟨478, true, (14371/100000)⟩, ⟨278, false, (234509/500000)⟩, ⟨789, true, (204817/1000000)⟩] ++ state93
theorem checked94 : replayWithCorners facts clauses state93 steps94 = some state94 := by
  decide +kernel

def kept95 : List Endpoint := [⟨59, true, (38561/200000)⟩, ⟨389, true, (7967/50000)⟩, ⟨457, true, (152991/1000000)⟩, ⟨678, true, (85407/500000)⟩, ⟨478, true, (14371/100000)⟩, ⟨789, true, (204817/1000000)⟩, ⟨257, true, (28973/100000)⟩, ⟨479, true, (237921/1000000)⟩, ⟨267, true, (219979/1000000)⟩, ⟨147, true, (10653/50000)⟩, ⟨278, true, (763/3125)⟩, ⟨347, true, (149659/1000000)⟩, ⟨156, true, (5783/31250)⟩, ⟨689, true, (106339/500000)⟩, ⟨168, true, (111157/1000000)⟩, ⟨167, true, (145559/1000000)⟩, ⟨356, true, (64461/200000)⟩, ⟨146, true, (261729/1000000)⟩, ⟨369, true, (6693/31250)⟩, ⟨126, true, (19429/125000)⟩, ⟨236, true, (7/25)⟩, ⟨149, true, (134073/1000000)⟩, ⟨358, true, (73241/500000)⟩, ⟨138, true, (3871/25000)⟩, ⟨349, true, (592393/1000000)⟩, ⟨346, true, (86487/200000)⟩, ⟨267, false, (274757/1000000)⟩, ⟨259, true, (87547/250000)⟩, ⟨479, false, (18573/62500)⟩, ⟨469, false, (19971/50000)⟩, ⟨246, true, (15363/40000)⟩, ⟨123, true, (15101/31250)⟩, ⟨17, true, (368901/1000000)⟩, ⟨57, true, (91749/250000)⟩, ⟨45, true, (419227/1000000)⟩, ⟨24, true, (445029/1000000)⟩, ⟨249, true, (100721/125000)⟩, ⟨679, true, (102959/500000)⟩, ⟨379, true, (12901/50000)⟩, ⟨367, true, (107441/500000)⟩, ⟨137, true, (304113/1000000)⟩, ⟨179, true, (121239/1000000)⟩, ⟨246, false, (117327/250000)⟩, ⟨378, true, (98569/1000000)⟩, ⟨279, false, (22947/40000)⟩, ⟨368, true, (115989/1000000)⟩, ⟨679, false, (229739/1000000)⟩, ⟨579, true, (154231/1000000)⟩, ⟨379, false, (188241/500000)⟩, ⟨137, false, (425469/1000000)⟩, ⟨127, false, (59333/100000)⟩, ⟨569, true, (41047/250000)⟩, ⟨567, true, (45249/250000)⟩, ⟨169, true, (102851/1000000)⟩, ⟨237, true, (227269/1000000)⟩, ⟨248, true, (128209/500000)⟩, ⟨26, false, (106957/500000)⟩, ⟨489, false, (43898356731/63001000000)⟩, ⟨458, false, (1298235891/2761000000)⟩, ⟨345, false, (141208199/251000000)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (41580/63001)⟩, ⟨48, false, (189/251)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked95 : references state94 [0, 1, 2, 3, 5, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 22, 24, 25, 27, 28, 30, 31, 34, 36, 37, 38, 39, 42, 44, 45, 46, 47, 48, 49, 51, 52, 53, 57, 58, 59, 60, 63, 66, 67, 71, 72, 73, 77, 78, 79, 82, 83, 91, 92, 93, 94, 96, 97, 98, 99, 100, 101, 102, 103, 104, 106, 107, 109, 112, 113, 114, 115] = some kept95 := by decide +kernel

def steps95 : List Step := [⟨.polynomial 175, [36, 18, 70, 24, 29], ⟨239, true, (284999/500000)⟩⟩, ⟨.polynomial 176, [19, 48, 39, 52, 47], ⟨359, true, (164091/500000)⟩⟩, ⟨.polynomial 177, [20, 43, 40, 55, 48], ⟨139, true, (114269/500000)⟩⟩, ⟨.polynomial 178, [24, 40, 10, 56, 32], ⟨179, true, (26077/200000)⟩⟩, ⟨.polynomial 179, [55, 9, 51, 17, 50], ⟨589, true, (144577/500000)⟩⟩, ⟨.polynomial 180, [58, 10, 1, 18, 51], ⟨189, true, (53099/250000)⟩⟩, ⟨.polynomial 181, [26, 79, 45, 41, 60, 80, 32], ⟨34, true, (519749/1000000)⟩⟩, ⟨.polynomial 105, [71, 0, 50, 41, 29, 80, 70], ⟨357, true, (137163/1000000)⟩⟩]
def state95 : List Endpoint := [⟨357, true, (137163/1000000)⟩, ⟨34, true, (519749/1000000)⟩, ⟨189, true, (53099/250000)⟩, ⟨589, true, (144577/500000)⟩, ⟨179, true, (26077/200000)⟩, ⟨139, true, (114269/500000)⟩, ⟨359, true, (164091/500000)⟩, ⟨239, true, (284999/500000)⟩] ++ kept95
theorem checked95 : replayWithCorners facts clauses kept95 steps95 = some state95 := by
  decide +kernel

def steps96 : List Step := [⟨.polynomial 182, [11, 8, 13, 80, 21, 41, 54], ⟨58, true, (283003/500000)⟩⟩, ⟨.polynomial 24, [73, 45, 4, 80, 56, 64, 70], ⟨789, true, (204891/1000000)⟩⟩, ⟨.polynomial 106, [24, 46, 4, 40, 63, 65, 70], ⟨689, true, (225347/1000000)⟩⟩, ⟨.polynomial 183, [0, 17, 6, 19, 62, 21, 55], ⟨568, true, (294567/1000000)⟩⟩, ⟨.polynomial 184, [64, 81, 76, 37, 0, 23, 71], ⟨678, true, (89883/500000)⟩⟩, ⟨.polynomial 185, [28, 11, 9, 29, 66, 5, 59], ⟨135, true, (14133/31250)⟩⟩, ⟨.polynomial 186, [44, 54, 80, 45, 85, 82, 40], ⟨134, true, (310077/500000)⟩⟩, ⟨.polynomial 30, [45, 12, 85, 0, 51, 83, 44], ⟨123, true, (275883/500000)⟩⟩]
def state96 : List Endpoint := [⟨123, true, (275883/500000)⟩, ⟨134, true, (310077/500000)⟩, ⟨135, true, (14133/31250)⟩, ⟨678, true, (89883/500000)⟩, ⟨568, true, (294567/1000000)⟩, ⟨689, true, (225347/1000000)⟩, ⟨789, true, (204891/1000000)⟩, ⟨58, true, (283003/500000)⟩] ++ state95
theorem checked96 : replayWithCorners facts clauses state95 steps96 = some state96 := by
  decide +kernel

def steps97 : List Step := [⟨.polynomial 187, [22, 39, 80, 0, 26, 2, 65], ⟨258, true, (485579/1000000)⟩⟩, ⟨.polynomial 188, [19, 40, 81, 2, 21, 3, 75], ⟨137, true, (155631/500000)⟩⟩, ⟨.polynomial 189, [20, 63, 82, 43, 22, 34, 76], ⟨367, true, (13861/62500)⟩⟩, ⟨.polynomial 33, [86, 73, 46, 30, 55, 11, 80], ⟨379, true, (133381/500000)⟩⟩, ⟨.polynomial 190, [85, 31, 41, 12, 87, 2, 68], ⟨145, true, (32541/200000)⟩⟩, ⟨.polynomial 191, [51, 1, 87, 20, 92, 39, 47], ⟨349, true, (319163/500000)⟩⟩, ⟨.polynomial 192, [24, 23, 86, 0, 26, 20, 80], ⟨379, true, (278399/1000000)⟩⟩, ⟨.polynomial 193, [4, 44, 0, 40, 41, 32, 69], ⟨134, true, (645217/1000000)⟩⟩]
def state97 : List Endpoint := [⟨134, true, (645217/1000000)⟩, ⟨379, true, (278399/1000000)⟩, ⟨349, true, (319163/500000)⟩, ⟨145, true, (32541/200000)⟩, ⟨379, true, (133381/500000)⟩, ⟨367, true, (13861/62500)⟩, ⟨137, true, (155631/500000)⟩, ⟨258, true, (485579/1000000)⟩] ++ state96
theorem checked97 : replayWithCorners facts clauses state96 steps97 = some state97 := by
  decide +kernel

def kept98 : List Endpoint := [⟨134, true, (645217/1000000)⟩, ⟨349, true, (319163/500000)⟩, ⟨145, true, (32541/200000)⟩, ⟨258, true, (485579/1000000)⟩, ⟨678, true, (89883/500000)⟩, ⟨689, true, (225347/1000000)⟩, ⟨789, true, (204891/1000000)⟩, ⟨58, true, (283003/500000)⟩, ⟨34, true, (519749/1000000)⟩, ⟨359, true, (164091/500000)⟩, ⟨239, true, (284999/500000)⟩, ⟨479, true, (237921/1000000)⟩, ⟨147, true, (10653/50000)⟩, ⟨278, true, (763/3125)⟩, ⟨347, true, (149659/1000000)⟩, ⟨156, true, (5783/31250)⟩, ⟨369, true, (6693/31250)⟩, ⟨126, true, (19429/125000)⟩, ⟨358, true, (73241/500000)⟩, ⟨259, true, (87547/250000)⟩, ⟨479, false, (18573/62500)⟩, ⟨469, false, (19971/50000)⟩, ⟨17, true, (368901/1000000)⟩, ⟨57, true, (91749/250000)⟩, ⟨24, true, (445029/1000000)⟩, ⟨249, true, (100721/125000)⟩, ⟨679, true, (102959/500000)⟩, ⟨246, false, (117327/250000)⟩, ⟨378, true, (98569/1000000)⟩, ⟨679, false, (229739/1000000)⟩, ⟨127, false, (59333/100000)⟩, ⟨169, true, (102851/1000000)⟩, ⟨237, true, (227269/1000000)⟩, ⟨26, false, (106957/500000)⟩, ⟨489, false, (43898356731/63001000000)⟩, ⟨458, false, (1298235891/2761000000)⟩, ⟨123, false, (41580/63001)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked98 : references state97 [0, 2, 3, 7, 11, 13, 14, 15, 17, 22, 23, 31, 33, 34, 35, 36, 42, 43, 46, 51, 52, 53, 56, 57, 59, 60, 61, 66, 67, 70, 74, 77, 78, 80, 81, 82, 86, 88, 89, 90, 91, 92, 94, 95, 97, 98, 99] = some kept98 := by decide +kernel

def steps98 : List Step := [⟨.polynomial 194, [16, 43, 42, 14, 10, 39, 20], ⟨236, true, (292247/1000000)⟩⟩, ⟨.polynomial 195, [38, 26, 14, 41, 4, 12, 35], ⟨257, true, (19121/62500)⟩⟩, ⟨.polynomial 196, [39, 3, 30, 42, 20, 13, 36], ⟨357, true, (148369/1000000)⟩⟩, ⟨.polynomial 197, [42, 41, 29, 5, 14, 18, 24], ⟨157, true, (107883/500000)⟩⟩, ⟨.polynomial 198, [8, 42, 10, 19, 9, 0, 33], ⟨158, true, (112363/250000)⟩⟩, ⟨.polynomial 110, [29, 42, 48, 12, 49, 8, 40], ⟨27, true, (296009/1000000)⟩⟩, ⟨.polynomial 199, [14, 43, 20, 13, 50, 24, 41], ⟨37, true, (155961/500000)⟩⟩, ⟨.polynomial 200, [7, 44, 19, 25, 21, 2, 42], ⟨137, true, (168521/500000)⟩⟩]
def state98 : List Endpoint := [⟨137, true, (168521/500000)⟩, ⟨37, true, (155961/500000)⟩, ⟨27, true, (296009/1000000)⟩, ⟨158, true, (112363/250000)⟩, ⟨157, true, (107883/500000)⟩, ⟨357, true, (148369/1000000)⟩, ⟨257, true, (19121/62500)⟩, ⟨236, true, (292247/1000000)⟩] ++ kept98
theorem checked98 : replayWithCorners facts clauses kept98 steps98 = some state98 := by
  decide +kernel

def steps99 : List Step := [⟨.polynomial 201, [49, 27, 25, 17, 7, 46, 44], ⟨569, true, (33563/200000)⟩⟩, ⟨.polynomial 154, [55, 35, 31, 51, 3, 40, 39], ⟨69, true, (14141/100000)⟩⟩, ⟨.polynomial 202, [7, 0, 33, 26, 3, 1, 39], ⟨35, true, (330653/500000)⟩⟩, ⟨.polynomial 203, [8, 53, 9, 27, 43, 2, 40], ⟨235, true, (255641/500000)⟩⟩, ⟨.polynomial 204, [8, 28, 4, 3, 9, 43, 41], ⟨135, true, (513767/1000000)⟩⟩, ⟨.polynomial 113, [46, 58, 40], ⟨24, false, (295111/500000)⟩⟩, ⟨.polynomial 158, [1], ⟨345, false, (486233/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 7, 3,5, false⟩, [1, 58, 59, 9, 4, 3, 0], ⟨357, false, (74121/500000)⟩⟩]
def state99 : List Endpoint := [⟨357, false, (74121/500000)⟩, ⟨345, false, (486233/1000000)⟩, ⟨24, false, (295111/500000)⟩, ⟨135, true, (513767/1000000)⟩, ⟨235, true, (255641/500000)⟩, ⟨35, true, (330653/500000)⟩, ⟨69, true, (14141/100000)⟩, ⟨569, true, (33563/200000)⟩] ++ state98
theorem checked99 : replayWithCorners facts clauses state98 steps99 = some state99 := by
  decide +kernel

theorem excluded (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 7 3)
    (hbox : BoundsRmpppm.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAEP : OrientHolds true (Bracket.eval W (0,4,6)))
    (hBEQ : OrientHolds true (Bracket.eval W (2,4,7)))
    (hBFP : OrientHolds true (Bracket.eval W (2,5,6)))
    (hBHP : OrientHolds false (Bracket.eval W (2,1,6)))
    (hBPS : OrientHolds true (Bracket.eval W (2,6,9)))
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
  have hkept31 := retain_endpoints hstate30 retainChecked31
  have hstate31 := replayWithCorners_sound hs hx hr hkept31 checked31
  have hstate32 := replayWithCorners_sound hs hx hr hstate31 checked32
  have hstate33 := replayWithCorners_sound hs hx hr hstate32 checked33
  have hstate34 := replayWithCorners_sound hs hx hr hstate33 checked34
  have hstate35 := replayWithCorners_sound hs hx hr hstate34 checked35
  have hkept36 := retain_endpoints hstate35 retainChecked36
  have hstate36 := replayWithCorners_sound hs hx hr hkept36 checked36
  have hstate37 := replayWithCorners_sound hs hx hr hstate36 checked37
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
  have hstate63 := replayWithCorners_sound hs hx hr hstate62 checked63
  have hstate64 := replayWithCorners_sound hs hx hr hstate63 checked64
  have hkept65 := retain_endpoints hstate64 retainChecked65
  have hstate65 := replayWithCorners_sound hs hx hr hkept65 checked65
  have hstate66 := replayWithCorners_sound hs hx hr hstate65 checked66
  have hstate67 := replayWithCorners_sound hs hx hr hstate66 checked67
  have hstate68 := replayWithCorners_sound hs hx hr hstate67 checked68
  have hstate69 := replayWithCorners_sound hs hx hr hstate68 checked69
  have hkept70 := retain_endpoints hstate69 retainChecked70
  have hstate70 := replayWithCorners_sound hs hx hr hkept70 checked70
  have hstate71 := replayWithCorners_sound hs hx hr hstate70 checked71
  have hstate72 := replayWithCorners_sound hs hx hr hstate71 checked72
  have hkept73 := retain_endpoints hstate72 retainChecked73
  have hstate73 := replayWithCorners_sound hs hx hr hkept73 checked73
  have hstate74 := replayWithCorners_sound hs hx hr hstate73 checked74
  have hstate75 := replayWithCorners_sound hs hx hr hstate74 checked75
  have hstate76 := replayWithCorners_sound hs hx hr hstate75 checked76
  have hstate77 := replayWithCorners_sound hs hx hr hstate76 checked77
  have hkept78 := retain_endpoints hstate77 retainChecked78
  have hstate78 := replayWithCorners_sound hs hx hr hkept78 checked78
  have hstate79 := replayWithCorners_sound hs hx hr hstate78 checked79
  have hstate80 := replayWithCorners_sound hs hx hr hstate79 checked80
  have hkept81 := retain_endpoints hstate80 retainChecked81
  have hstate81 := replayWithCorners_sound hs hx hr hkept81 checked81
  have hstate82 := replayWithCorners_sound hs hx hr hstate81 checked82
  have hstate83 := replayWithCorners_sound hs hx hr hstate82 checked83
  have hstate84 := replayWithCorners_sound hs hx hr hstate83 checked84
  have hstate85 := replayWithCorners_sound hs hx hr hstate84 checked85
  have hkept86 := retain_endpoints hstate85 retainChecked86
  have hstate86 := replayWithCorners_sound hs hx hr hkept86 checked86
  have hstate87 := replayWithCorners_sound hs hx hr hstate86 checked87
  have hstate88 := replayWithCorners_sound hs hx hr hstate87 checked88
  have hstate89 := replayWithCorners_sound hs hx hr hstate88 checked89
  have hkept90 := retain_endpoints hstate89 retainChecked90
  have hstate90 := replayWithCorners_sound hs hx hr hkept90 checked90
  have hstate91 := replayWithCorners_sound hs hx hr hstate90 checked91
  have hstate92 := replayWithCorners_sound hs hx hr hstate91 checked92
  have hstate93 := replayWithCorners_sound hs hx hr hstate92 checked93
  have hstate94 := replayWithCorners_sound hs hx hr hstate93 checked94
  have hkept95 := retain_endpoints hstate94 retainChecked95
  have hstate95 := replayWithCorners_sound hs hx hr hkept95 checked95
  have hstate96 := replayWithCorners_sound hs hx hr hstate95 checked96
  have hstate97 := replayWithCorners_sound hs hx hr hstate96 checked97
  have hkept98 := retain_endpoints hstate97 retainChecked98
  have hstate98 := replayWithCorners_sound hs hx hr hkept98 checked98
  have hstate99 := replayWithCorners_sound hs hx hr hstate98 checked99
  exact false_of_endpoints (index := areaIndex (3,5,7))
    (l := 13) (u := 0) (low := (148369/1000000)) (high := (74121/500000))
    hstate99 (by decide +kernel) (by decide +kernel) (by norm_num)


end Stage0

theorem excluded (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 7 3)
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAEP : OrientHolds true (Bracket.eval W (0,4,6)))
    (hBEQ : OrientHolds true (Bracket.eval W (2,4,7)))
    (hBFP : OrientHolds true (Bracket.eval W (2,5,6)))
    (hBHP : OrientHolds false (Bracket.eval W (2,1,6)))
    (hBPS : OrientHolds true (Bracket.eval W (2,6,9)))
    (hCFQ : OrientHolds false (Bracket.eval W (3,5,7)))
    (hFQR : OrientHolds false (Bracket.eval W (5,7,8))) : False := by
  have hbox := BoundsRmpppm.bounds_hold p hc  hAFP hAEP hBEQ hBFP hBHP
  exact Stage0.excluded p hc hbox hAFP hAEP hBEQ hBFP hBHP hBPS hCFQ hFQR

end Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.RE_HA.Rmpppmpmm
