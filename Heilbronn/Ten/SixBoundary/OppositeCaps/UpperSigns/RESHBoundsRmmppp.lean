module

public import Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.RESH
public import Heilbronn.Ten.SixBoundary.OppositeCaps.SignGeometry
public import Heilbronn.Ten.SixBoundary.OppositeCaps.ExtremeSigns
public import Heilbronn.Ten.SixBoundary.OppositeCaps.LineOrder
public import Heilbronn.Ten.SixBoundary.OppositeCaps.ScalarModel
public import Heilbronn.Ten.SixBoundary.OppositeCaps.SpreadFactors
public import Heilbronn.Ten.SixBoundary.OppositeCaps.Separation
public import Heilbronn.Ten.SixBoundary.OppositeCaps.CaseTree
public import Heilbronn.Ten.OneCorner.CentralPairThreeCaps.PhysicalTerminal

/-! The scalar contradiction of the RE/SH route BoundsRmmppp. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.RE_SH.BoundsRmmppp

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

open UpperSigns.RE_SH (base)

namespace Stage0

def facts : List SFact := [Bracket.fact (6,3,9) false, Bracket.fact (6,2,9) false, Bracket.fact (4,1,6) true, Bracket.fact (8,9,6) false, Bracket.fact (8,9,7) true, Bracket.fact (6,9,0) true, Bracket.fact (7,2,4) true, Bracket.fact (7,2,8) true, Bracket.fact (6,2,8) true, Bracket.fact (7,2,1) false, Bracket.fact (3,7,5) false, Bracket.fact (6,2,1) false, Bracket.fact (7,8,5) true, Bracket.fact (7,0,4) true, Bracket.fact (7,0,8) true, Bracket.fact (7,0,3) true, Bracket.fact (6,0,8) true, Bracket.fact (6,0,3) true, Bracket.fact (2,7,5) false, Bracket.fact (2,6,4) false, Bracket.fact (4,1,7) false, Bracket.fact (0,5,6) false, Bracket.fact (0,5,7) true, Bracket.fact (0,4,6) true, Bracket.fact (0,7,9) true] ++ base

theorem signs_hold (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 3 6)
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds true (Bracket.eval W (0,5,7)))
    (hAEP : OrientHolds true (Bracket.eval W (0,4,6)))
    (hAQS : OrientHolds true (Bracket.eval W (0,7,9))) : AllHold (SFact.Holds W) facts := by
  have hP := p.upper_in_radial_octagon 0 p.upperP
  have hQ := p.upper_in_radial_octagon 1 p.upperQ
  let tb0 := Bracket.fact (4,1,7) false :: Bracket.fact (0,5,6) false :: Bracket.fact (0,5,7) true :: Bracket.fact (0,4,6) true :: Bracket.fact (0,7,9) true :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) false hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) false hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,7) true hAFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,6) true hAEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,7,9) true hAQS, base_holds p hc⟩⟩⟩⟩⟩
  let tb8 := (Bracket.fact (7,8,5) true) :: (Bracket.fact (7,0,4) true) :: (Bracket.fact (7,0,8) true) :: (Bracket.fact (7,0,3) true) :: (Bracket.fact (6,0,8) true) :: (Bracket.fact (6,0,3) true) :: (Bracket.fact (2,7,5) false) :: (Bracket.fact (2,6,4) false) :: tb0
  have ht8 : AllHold (SFact.Holds W) tb8 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨4, .hull 5, .central false, .hull 4, false, false⟩, ⟨5, .hull 4, .central true, .hull 3, false, false⟩, ⟨2, .hull 6, .central false, .hull 5, false, true⟩, ⟨3, .hull 5, .central false, .hull 4, false, true⟩, ⟨2, .hull 6, .central true, .hull 5, false, true⟩, ⟨3, .hull 5, .central true, .hull 4, false, true⟩, ⟨4, .hull 4, .central true, .hull 3, false, true⟩, ⟨5, .hull 6, .central true, .hull 3, false, true⟩]) ht0 (by rfl)
  let tb15 := (Bracket.fact (6,9,0) true) :: (Bracket.fact (7,2,4) true) :: (Bracket.fact (7,2,8) true) :: (Bracket.fact (6,2,8) true) :: (Bracket.fact (7,2,1) false) :: (Bracket.fact (3,7,5) false) :: (Bracket.fact (6,2,1) false) :: tb8
  have ht15 : AllHold (SFact.Holds W) tb15 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨7, .central false, .hull 2, .hull 3, false, false⟩, ⟨5, .hull 5, .central true, .hull 4, false, false⟩, ⟨7, .central true, .hull 2, .hull 3, false, false⟩, ⟨3, .hull 6, .central false, .hull 4, false, true⟩, ⟨3, .hull 6, .central true, .hull 4, false, true⟩, ⟨4, .hull 5, .central true, .hull 3, false, true⟩, ⟨0, .hull 6, .central false, .hull 5, false, true⟩]) ht8 (by rfl)
  have hf15 : SFact.Holds W (Bracket.fact (8,9,7) true) := by
    have hout : ¬ InTriangle (W 7) (V 6) (V 3) (V 4) := by
      intro hfar
      have hnear := hc.triangle_at_entry hP (by simp) (by change V 4 ∈ _; simp) hfar
      exact p.cap_triangle_not_two 3 hP hQ (p.interior 2).2.1
        (p.interior 3).2.2.2 (by decide) (by decide) (by decide) hnear hfar
    have h := negative_of_triangle_outside hout
      (p.actual_noncollinear 9 8 7 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (8,4,7)) (sg := true) ht15 (by decide)) (Bracket.read_sound (b := (4,9,7)) (sg := true) ht15 (by decide))
    apply Bracket.fact_intro (8,9,7) true
    change 0 < sarea (W 8) (W 9) (W 7)
    rw [sarea_swap₁₂]
    exact neg_pos.mpr h
  let tb16 := (Bracket.fact (8,9,7) true) :: tb15
  have ht16 : AllHold (SFact.Holds W) tb16 :=
    List.forall_mem_cons.mpr ⟨hf15,ht15⟩
  have hf16 : SFact.Holds W (Bracket.fact (8,9,6) false) := by
    have hout : ¬ InTriangle (W 6) (V 3) (V 6) (V 7) := by
      intro hfar
      have hnear := hc.triangle_at_exit hQ (by simp) (by change V 7 ∈ _; simp) hfar
      have hc := p.two_triangle_cost (i := 3) (j := 6) (k := 7) (by decide) (by decide) (by decide) hfar hnear
      have hcap := p.long_triangle_caps.2.2.2.2.2.2.2
      exact (hcap.trans (by norm_num : (69/100:ℝ) < 347/500)).not_ge hc
    have h := negative_of_triangle_outside hout
      (p.actual_noncollinear 8 9 6 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (9,1,6)) (sg := true) ht16 (by decide)) (Bracket.read_sound (b := (1,8,6)) (sg := true) ht16 (by decide))
    apply Bracket.fact_intro (8,9,6) false
    exact h
  let tb17 := (Bracket.fact (8,9,6) false) :: tb16
  have ht17 : AllHold (SFact.Holds W) tb17 :=
    List.forall_mem_cons.mpr ⟨hf16,ht16⟩
  have hf17 : SFact.Holds W (Bracket.fact (4,1,6) true) := by
    have hout : ¬ InTriangle (W 6) (V 7) (V 4) (V 6) := by
      intro hfar
      have hnear := hc.triangle_at_exit hQ (by simp) (by change V 7 ∈ _; simp) hfar
      exact p.cap_triangle_not_two 4 hP hQ (p.interior 2).2.1
        (p.interior 3).2.2.2 (by decide) (by decide) (by decide) hfar hnear
    have h := negative_of_triangle_outside hout
      (p.actual_noncollinear 1 4 6 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (4,9,6)) (sg := true) ht17 (by decide)) (Bracket.read_sound (b := (9,1,6)) (sg := true) ht17 (by decide))
    apply Bracket.fact_intro (4,1,6) true
    change 0 < sarea (W 4) (W 1) (W 6)
    rw [sarea_swap₁₂]
    exact neg_pos.mpr h
  let tb18 := (Bracket.fact (4,1,6) true) :: tb17
  have ht18 : AllHold (SFact.Holds W) tb18 :=
    List.forall_mem_cons.mpr ⟨hf17,ht17⟩
  let tb20 := (Bracket.fact (6,3,9) false) :: (Bracket.fact (6,2,9) false) :: tb18
  have ht20 : AllHold (SFact.Holds W) tb20 :=
    applyTrace_sound (steps := [(⟨6,0,2,8,9⟩, Bracket.fact (6,2,9) false), (⟨6,0,3,8,9⟩, Bracket.fact (6,3,9) false)]) ht18 (by decide +kernel)
  exact ht20

def seeds : List Endpoint := [⟨149, false, (31657/55000)⟩, ⟨145, false, (31657/55000)⟩, ⟨349, false, (2908323117/3465055000)⟩, ⟨345, false, (31657/55000)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨234, false, (41580/63001)⟩, ⟨19, false, (5983173/13805000)⟩, ⟨49, false, (2908323117/3465055000)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨38, false, (31657/55000)⟩, ⟨789, true, (93/1000)⟩, ⟨689, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨189, true, (279/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨169, true, (279/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨489, true, (279/1000)⟩, ⟨478, true, (279/1000)⟩, ⟨469, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨149, true, (279/1000)⟩, ⟨148, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨146, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨125, true, (279/1000)⟩, ⟨124, true, (23343/55000)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (279/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨69, true, (279/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨59, true, (279/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (279/1000)⟩, ⟨49, true, (347/500)⟩, ⟨46, true, (93/1000)⟩, ⟨14, true, (279/1000)⟩, ⟨45, true, (279/1000)⟩, ⟨35, true, (23343/55000)⟩, ⟨34, true, (190743992899/759275000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : UpperPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  have hbox := p.coarseBox_holds (p.upper_in_radial_octagon 0 p.upperP) (p.upper_in_radial_octagon 1 p.upperQ)
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (4,1,9) false (31657/55000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 4 1 9 false
              [(1,[13]), (1,[5, 12]), (-1,[5]), (-1,[3, 12])] ((31657/55000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,5,1) true (31657/55000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 4 5 1 true
              [(1,[4, 5]), (-1,[3, 4]), (-1,[5]), (1,[])] ((31657/55000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,9) true (2908323117/3465055000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 3 4 9 true
              [(1,[13]), (-1,[2, 13]), (-1,[3, 12]), (1,[2, 3])] ((2908323117/3465055000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,5) true (31657/55000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 3 4 5 true
              [(1,[]), (-1,[2]), (-1,[3, 4]), (1,[2, 3])] ((31657/55000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,1) true (2908323117/3465055000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 2 5 1 true
              [(1,[4, 5]), (-1,[1, 5]), (1,[1])] ((2908323117/3465055000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,4) true (41580/63001) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 2 3 4 true
              [(1,[2, 3]), (-1,[1, 3])] ((41580/63001))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,1,9) false (5983173/13805000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 0 1 9 false
              [(1,[5, 12]), (-1,[0, 12])] ((5983173/13805000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,9) true (2908323117/3465055000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 0 4 9 true
              [(1,[13]), (-1,[0]), (-1,[3, 12]), (1,[0, 12])] ((2908323117/3465055000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,1) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 0 4 1 true
              [(1,[5]), (-1,[0])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,5) true (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cap_seed hs (0,3,8) true (31657/55000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 0 3 8 true
              [(1,[2, 11]), (-1,[0, 2]), (1,[0, 10])] ((31657/55000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cost_seed p.domain hs (7,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (6,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (6,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,8,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,8,9) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,7,8) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,8) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,4,1) true (23343/55000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 2 4 1 false
              [(-1,[5]), (1,[1, 5]), (-1,[1, 3])] ((-23343/55000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,8,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,9) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,1) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,5) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,3,5) true (23343/55000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 0 3 5 false
              [(-1,[2]), (1,[0, 2]), (-1,[0, 4])] ((-23343/55000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,3,4) true (190743992899/759275000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 0 3 4 false
              [(-1,[2, 3]), (1,[0, 2]), (-1,[0])] ((-190743992899/759275000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def rel : Relation := Relation.fan (0,4,9) 6
def clause : Clause := [[(1,[49]), (-1,[46]), (-1,[469]), (-1,[69])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C0

namespace C1
def rel : Relation := Relation.plucker ⟨4,0,3,8,9⟩
def clause : Clause := [[(-1,[34, 489]), (1,[48, 349]), (-1,[49, 348])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.plucker ⟨4,0,1,6,9⟩
def clause : Clause := [[(1,[14, 469]), (-1,[46, 149]), (-1,[49, 146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.plucker ⟨1,2,4,5,7⟩
def clause : Clause := [[(-1,[124, 157]), (-1,[125, 147]), (1,[127, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨6,0,4,1,9⟩
def clause : Clause := [[(-1,[46, 169]), (1,[16, 469]), (-1,[69, 146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨9,0,4,6,7⟩
def clause : Clause := [[(-1,[49, 679]), (1,[69, 479]), (-1,[79, 469])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.six 0 4 1 6 8 9
def clause : Clause := [[(1,[168, 49]), (-1,[689, 14]), (-1,[189, 46]), (-1,[169, 48])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.six 4 1 0 6 7 9
def clause : Clause := [[(1,[67, 149]), (-1,[679, 14]), (-1,[79, 146]), (-1,[69, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.six 4 1 0 7 8 9
def clause : Clause := [[(1,[78, 149]), (-1,[789, 14]), (-1,[89, 147]), (-1,[79, 148])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.six 7 8 0 4 5 9
def clause : Clause := [[(-1,[45, 789]), (-1,[459, 78]), (-1,[59, 478]), (1,[49, 578])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.affine (0,4,1,6)
def clause : Clause := [[(1,[14]), (-1,[16]), (-1,[46]), (-1,[146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.affine (0,6,7,9)
def clause : Clause := [[(-1,[67]), (-1,[79]), (1,[69]), (-1,[679])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.affine (4,1,6,8)
def clause : Clause := [[(-1,[146]), (-1,[468]), (1,[148]), (-1,[168])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.affine (4,1,7,9)
def clause : Clause := [[(-1,[147]), (-1,[479]), (1,[149]), (-1,[179])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.affine (5,1,7,8)
def clause : Clause := [[(-1,[157]), (-1,[578]), (1,[158]), (-1,[178])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def terms : SignedPoly := [(1,[(0,3,1)]),(-1,[(0,5,1)])]
def clause : Clause := [(terms.index facts).getD []]
end C15

namespace C16
def terms : SignedPoly := [(1,[]),(-1,[(1,3,4)]),(-1,[(1,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C16

namespace C17
def terms : SignedPoly := earSupportTerms (0,1,4,8,3) false (1156/625)
def clause : Clause := [(terms.index facts).getD []]
end C17

namespace C18
def terms : SignedPoly := earSupportTerms (0,7,4,8,3) false (1156/625)
def clause : Clause := [(terms.index facts).getD []]
end C18

namespace C19
def rel : Relation := Relation.fan (0,4,1) 6
def clause : Clause := [[(1,[14]), (-1,[46]), (-1,[146]), (-1,[16])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.fan (0,5,1) 7
def clause : Clause := [[(1,[15]), (-1,[57]), (-1,[157]), (-1,[17])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.fan (0,8,9) 7
def clause : Clause := [[(1,[89]), (-1,[78]), (-1,[789]), (-1,[79])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.fan (4,5,1) 7
def clause : Clause := [[(1,[145]), (-1,[457]), (-1,[157]), (-1,[147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.fan (4,1,9) 7
def clause : Clause := [[(1,[149]), (-1,[147]), (-1,[179]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.fan (4,8,9) 6
def clause : Clause := [[(1,[489]), (-1,[468]), (-1,[689]), (-1,[469])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.fan (1,8,9) 7
def clause : Clause := [[(1,[189]), (-1,[178]), (-1,[789]), (-1,[179])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.plucker ⟨1,0,4,5,7⟩
def clause : Clause := [[(-1,[14, 157]), (-1,[15, 147]), (1,[17, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.affine (0,4,6,7)
def clause : Clause := [[(-1,[46]), (-1,[67]), (1,[47]), (-1,[467])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.affine (0,5,1,7)
def clause : Clause := [[(1,[15]), (-1,[17]), (-1,[57]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.plucker ⟨4,0,3,7,8⟩
def clause : Clause := [[(-1,[34, 478]), (-1,[47, 348]), (1,[48, 347])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.six 0 9 4 1 7 8
def clause : Clause := [[(-1,[147, 89]), (1,[178, 49]), (-1,[478, 19]), (-1,[148, 79])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.affine (1,7,8,9)
def clause : Clause := [[(-1,[178]), (1,[189]), (-1,[179]), (-1,[789])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.six 6 7 0 3 4 1
def clause : Clause := [[(-1,[34, 167]), (1,[134, 67]), (-1,[14, 367]), (-1,[13, 467])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C32

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause]
theorem clauses_hold (p : UpperPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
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
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel false (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel true (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel false (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel false (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel true (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel false (by decide) (by decide +kernel)),
    signed_clause hs C15.terms (by simpa [C15.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.2.2) (by decide +kernel),
    signed_clause hs C16.terms (by
      have h := p.upper_area.1
      norm_num [C16.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    ear_support_clause hs 0 1 4 8 3 false (66/125) (66/125) (38/125) (1156/625) (by decide +kernel) (by norm_num)
      (square_floor hs (0,1,4) false (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (0,1,4) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (1,4,8) false (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (1,4,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (4,8,3) false (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (4,8,3) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]))) (by decide +kernel),
    ear_support_clause hs 0 7 4 8 3 false (66/125) (66/125) (38/125) (1156/625) (by decide +kernel) (by norm_num)
      (square_floor hs (0,7,4) false (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (0,7,4) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (7,4,8) false (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (7,4,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (4,8,3) false (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (4,8,3) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]))) (by decide +kernel),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel true (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel true (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel true (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel true (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel false (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel false (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel true (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel true (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel false (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel true (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel false (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel false (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel true (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel false (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [7, 50, 24], ⟨69, false, (65333/100000)⟩⟩, ⟨.polynomial 0, [8, 51, 44], ⟨469, false, (46733/100000)⟩⟩, ⟨.polynomial 1, [56, 24, 51, 37, 4], ⟨48, true, (40101/250000)⟩⟩, ⟨.polynomial 2, [53, 30, 52, 33, 11], ⟨469, true, (120173/1000000)⟩⟩, ⟨.polynomial 3, [43, 25, 42, 33, 5], ⟨127, true, (22731/200000)⟩⟩, ⟨.polynomial 4, [55, 22, 48, 35, 3], ⟨16, true, (111043/1000000)⟩⟩, ⟨.polynomial 5, [55, 19, 48, 2, 5], ⟨479, true, (23179/200000)⟩⟩, ⟨.polynomial 6, [19, 58, 21, 57, 24, 4, 14], ⟨168, true, (115147/1000000)⟩⟩]
def state0 : List Endpoint := [⟨168, true, (115147/1000000)⟩, ⟨479, true, (23179/200000)⟩, ⟨16, true, (111043/1000000)⟩, ⟨127, true, (22731/200000)⟩, ⟨469, true, (120173/1000000)⟩, ⟨48, true, (40101/250000)⟩, ⟨469, false, (46733/100000)⟩, ⟨69, false, (65333/100000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 7, [21, 59, 50, 38, 51, 37, 8], ⟨67, true, (21037/200000)⟩⟩, ⟨.polynomial 8, [20, 60, 50, 38, 51, 37, 9], ⟨78, true, (67619/500000)⟩⟩, ⟨.polynomial 9, [62, 21, 41, 0, 56, 33, 17], ⟨578, true, (1733/12500)⟩⟩, ⟨.polynomial 10, [61, 5, 41], ⟨14, true, (297043/1000000)⟩⟩, ⟨.polynomial 11, [3, 54, 25], ⟨69, true, (58237/200000)⟩⟩, ⟨.polynomial 12, [43, 38, 5], ⟨148, true, (301147/1000000)⟩⟩, ⟨.polynomial 13, [43, 7, 29], ⟨149, true, (60379/200000)⟩⟩, ⟨.polynomial 14, [36, 4, 31], ⟨158, true, (2029/6250)⟩⟩]
def state1 : List Endpoint := [⟨158, true, (2029/6250)⟩, ⟨149, true, (60379/200000)⟩, ⟨148, true, (301147/1000000)⟩, ⟨69, true, (58237/200000)⟩, ⟨14, true, (297043/1000000)⟩, ⟨578, true, (1733/12500)⟩, ⟨78, true, (67619/500000)⟩, ⟨67, true, (21037/200000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 15, [64], ⟨13, true, (279/1000)⟩⟩, ⟨.polynomial 16, [50], ⟨134, false, (721/1000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 6, 0,9, false⟩, [26, 48, 12, 68, 25, 62], ⟨69, false, (155129/250000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 6, 4,9, false⟩, [27, 49, 13, 69, 68, 4], ⟨469, true, (123/1000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 6, 1,9, false⟩, [28, 50, 14, 70, 26, 20], ⟨169, false, (243467/500000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 4,5, false⟩, [2, 34, 63, 12, 73, 53, 52], ⟨457, true, (30219/250000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 4,9, false⟩, [3, 35, 64, 13, 71, 2], ⟨479, true, (7653/62500)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 3,4, true⟩, [27, 44, 18, 60, 28, 26, 5], ⟨347, false, (694549/1000000)⟩⟩]
def state2 : List Endpoint := [⟨347, false, (694549/1000000)⟩, ⟨479, true, (7653/62500)⟩, ⟨457, true, (30219/250000)⟩, ⟨169, false, (243467/500000)⟩, ⟨469, true, (123/1000)⟩, ⟨69, false, (155129/250000)⟩, ⟨134, false, (721/1000)⟩, ⟨13, true, (279/1000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.barycentric ⟨(3,4,7), 6, 0,1, true⟩, [0, 50, 58, 60, 7, 12, 69], ⟨16, true, (72613/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [26, 46, 54, 3, 79, 78, 8], ⟨37, true, (285037/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,4, true⟩, [27, 47, 55, 4, 35, 34], ⟨47, false, (621147/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,1, true⟩, [28, 48, 56, 5, 15, 75], ⟨17, true, (46537/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,4, true⟩, [29, 49, 57, 6, 31, 10], ⟨347, false, (36313/62500)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 1,8, false⟩, [30, 50, 58, 7, 15, 13], ⟨178, true, (101111/1000000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 4,5, false⟩, [9, 43, 45, 48, 63, 62, 61], ⟨457, true, (32131/250000)⟩⟩, ⟨.polynomial 17, [14, 41], ⟨18, true, (192177/1000000)⟩⟩]
def state3 : List Endpoint := [⟨18, true, (192177/1000000)⟩, ⟨457, true, (32131/250000)⟩, ⟨178, true, (101111/1000000)⟩, ⟨347, false, (36313/62500)⟩, ⟨17, true, (46537/500000)⟩, ⟨47, false, (621147/1000000)⟩, ⟨37, true, (285037/1000000)⟩, ⟨16, true, (72613/500000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def kept4 : List Endpoint := [⟨18, true, (192177/1000000)⟩, ⟨457, true, (32131/250000)⟩, ⟨178, true, (101111/1000000)⟩, ⟨347, false, (36313/62500)⟩, ⟨17, true, (46537/500000)⟩, ⟨47, false, (621147/1000000)⟩, ⟨37, true, (285037/1000000)⟩, ⟨16, true, (72613/500000)⟩, ⟨479, true, (7653/62500)⟩, ⟨169, false, (243467/500000)⟩, ⟨469, true, (123/1000)⟩, ⟨69, false, (155129/250000)⟩, ⟨69, true, (58237/200000)⟩, ⟨149, false, (31657/55000)⟩, ⟨145, false, (31657/55000)⟩, ⟨349, false, (2908323117/3465055000)⟩, ⟨345, false, (31657/55000)⟩, ⟨49, false, (2908323117/3465055000)⟩, ⟨14, false, (189/251)⟩, ⟨38, false, (31657/55000)⟩, ⟨789, true, (93/1000)⟩, ⟨689, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨169, true, (279/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨478, true, (279/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨146, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨59, true, (279/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨49, true, (347/500)⟩, ⟨46, true, (93/1000)⟩, ⟨34, true, (190743992899/759275000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked4 : references state3 [0, 1, 2, 3, 4, 5, 6, 7, 9, 11, 12, 13, 19, 32, 33, 34, 35, 39, 40, 42, 43, 44, 45, 47, 49, 50, 51, 52, 53, 55, 57, 58, 61, 62, 63, 64, 66, 67, 68, 72, 74, 76, 78, 79, 81, 82, 86, 87, 88] = some kept4 := by decide +kernel

def steps4 : List Step := [⟨.polynomial 18, [6, 19], ⟨78, true, (39267/200000)⟩⟩, ⟨.polynomial 19, [46, 8, 34], ⟨14, true, (165613/500000)⟩⟩, ⟨.polynomial 20, [45, 6, 30], ⟨15, true, (139537/500000)⟩⟩, ⟨.polynomial 21, [2, 43, 23], ⟨89, true, (76467/200000)⟩⟩, ⟨.polynomial 22, [5, 36, 32], ⟨145, true, (78631/250000)⟩⟩, ⟨.polynomial 23, [37, 13, 28], ⟨149, true, (9639/31250)⟩⟩, ⟨.polynomial 24, [36, 16, 27], ⟨489, true, (309/1000)⟩⟩, ⟨.polynomial 25, [9, 30, 27], ⟨189, true, (287111/1000000)⟩⟩]
def state4 : List Endpoint := [⟨189, true, (287111/1000000)⟩, ⟨489, true, (309/1000)⟩, ⟨149, true, (9639/31250)⟩, ⟨145, true, (78631/250000)⟩, ⟨89, true, (76467/200000)⟩, ⟨15, true, (139537/500000)⟩, ⟨14, true, (165613/500000)⟩, ⟨78, true, (39267/200000)⟩] ++ kept4
theorem checked4 : replayWithCorners facts clauses kept4 steps4 = some state4 := by
  decide +kernel

def steps5 : List Step := [⟨.polynomial 1, [54, 1, 52, 45, 23], ⟨48, true, (169383/1000000)⟩⟩, ⟨.polynomial 2, [54, 3, 53, 42, 27], ⟨469, true, (12381/100000)⟩⟩, ⟨.polynomial 26, [8, 38, 7, 42, 24], ⟨17, true, (98609/1000000)⟩⟩, ⟨.polynomial 5, [55, 33, 51, 1, 22], ⟨479, true, (122569/1000000)⟩⟩, ⟨.polynomial 6, [33, 10, 4, 57, 36, 3, 29], ⟨168, true, (124817/1000000)⟩⟩, ⟨.polynomial 7, [35, 11, 53, 46, 25, 45, 26], ⟨67, true, (14449/125000)⟩⟩, ⟨.polynomial 27, [59, 0, 45], ⟨47, true, (37699/125000)⟩⟩, ⟨.polynomial 28, [58, 4, 43], ⟨15, true, (284609/1000000)⟩⟩]
def state5 : List Endpoint := [⟨15, true, (284609/1000000)⟩, ⟨47, true, (37699/125000)⟩, ⟨67, true, (14449/125000)⟩, ⟨168, true, (124817/1000000)⟩, ⟨479, true, (122569/1000000)⟩, ⟨17, true, (98609/1000000)⟩, ⟨469, true, (12381/100000)⟩, ⟨48, true, (169383/1000000)⟩] ++ state4
theorem checked5 : replayWithCorners facts clauses state4 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.polynomial 11, [2, 56, 38], ⟨69, true, (37699/125000)⟩⟩, ⟨.polynomial 12, [50, 47, 4], ⟨148, true, (310817/1000000)⟩⟩, ⟨.polynomial 13, [50, 6, 41], ⟨149, true, (308569/1000000)⟩⟩, ⟨.polynomial 15, [3], ⟨13, true, (284609/1000000)⟩⟩, ⟨.polynomial 16, [15], ⟨134, false, (171369/250000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 6, 4,9, false⟩, [39, 54, 28, 66, 65, 2], ⟨469, true, (4953/40000)⟩⟩, ⟨.barycentric ⟨(0,4,7), 6, 5,9, false⟩, [27, 53, 8, 67, 64, 56, 48], ⟨569, true, (7553/62500)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 4,9, false⟩, [34, 45, 63, 9, 67, 1], ⟨479, true, (122571/1000000)⟩⟩]
def state6 : List Endpoint := [⟨479, true, (122571/1000000)⟩, ⟨569, true, (7553/62500)⟩, ⟨469, true, (4953/40000)⟩, ⟨134, false, (171369/250000)⟩, ⟨13, true, (284609/1000000)⟩, ⟨149, true, (308569/1000000)⟩, ⟨148, true, (310817/1000000)⟩, ⟨69, true, (37699/125000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.barycentric ⟨(3,4,7), 6, 0,1, true⟩, [27, 55, 60, 62, 4, 22, 13], ⟨16, true, (33123/200000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,1, true⟩, [39, 53, 57, 26, 23, 9], ⟨17, true, (99503/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,4, true⟩, [40, 54, 58, 27, 42, 5], ⟨347, false, (139241/250000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,8, false⟩, [40, 50, 3, 59, 18, 27, 23], ⟨78, true, (52161/250000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 4,5, false⟩, [37, 50, 51, 53, 23, 63, 62], ⟨457, true, (135309/1000000)⟩⟩, ⟨.polynomial 17, [9, 48], ⟨18, true, (4901/25000)⟩⟩, ⟨.polynomial 19, [75, 5, 63], ⟨14, true, (70323/200000)⟩⟩, ⟨.polynomial 20, [74, 5, 59], ⟨15, true, (285503/1000000)⟩⟩]
def state7 : List Endpoint := [⟨15, true, (285503/1000000)⟩, ⟨14, true, (70323/200000)⟩, ⟨18, true, (4901/25000)⟩, ⟨457, true, (135309/1000000)⟩, ⟨78, true, (52161/250000)⟩, ⟨347, false, (139241/250000)⟩, ⟨17, true, (99503/1000000)⟩, ⟨16, true, (33123/200000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def kept8 : List Endpoint := [⟨15, true, (285503/1000000)⟩, ⟨14, true, (70323/200000)⟩, ⟨18, true, (4901/25000)⟩, ⟨457, true, (135309/1000000)⟩, ⟨78, true, (52161/250000)⟩, ⟨347, false, (139241/250000)⟩, ⟨479, true, (122571/1000000)⟩, ⟨569, true, (7553/62500)⟩, ⟨148, true, (310817/1000000)⟩, ⟨69, true, (37699/125000)⟩, ⟨47, true, (37699/125000)⟩, ⟨169, false, (243467/500000)⟩, ⟨149, false, (31657/55000)⟩, ⟨145, false, (31657/55000)⟩, ⟨345, false, (31657/55000)⟩, ⟨49, false, (2908323117/3465055000)⟩, ⟨38, false, (31657/55000)⟩, ⟨789, true, (93/1000)⟩, ⟨689, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨169, true, (279/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨478, true, (279/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨146, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨59, true, (279/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨49, true, (347/500)⟩, ⟨46, true, (93/1000)⟩, ⟨34, true, (190743992899/759275000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked8 : references state7 [0, 1, 2, 3, 4, 5, 8, 9, 14, 15, 17, 41, 45, 46, 48, 49, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80] = some kept8 := by decide +kernel

def steps8 : List Step := [⟨.polynomial 21, [4, 37, 17], ⟨89, true, (98661/250000)⟩⟩, ⟨.polynomial 22, [4, 30, 26], ⟨145, true, (321309/1000000)⟩⟩, ⟨.polynomial 29, [45, 28, 12, 36, 7], ⟨48, true, (176201/1000000)⟩⟩, ⟨.polynomial 26, [4, 28, 3, 32, 16], ⟨17, true, (51471/500000)⟩⟩, ⟨.polynomial 30, [33, 3, 30, 42, 12, 41, 19], ⟨178, true, (2727/25000)⟩⟩, ⟨.polynomial 7, [24, 6, 42, 35, 14, 34, 17], ⟨67, true, (15071/125000)⟩⟩, ⟨.polynomial 27, [48, 0, 34], ⟨47, true, (38321/125000)⟩⟩, ⟨.polynomial 28, [47, 3, 32], ⟨15, true, (144471/500000)⟩⟩]
def state8 : List Endpoint := [⟨15, true, (144471/500000)⟩, ⟨47, true, (38321/125000)⟩, ⟨67, true, (15071/125000)⟩, ⟨178, true, (2727/25000)⟩, ⟨17, true, (51471/500000)⟩, ⟨48, true, (176201/1000000)⟩, ⟨145, true, (321309/1000000)⟩, ⟨89, true, (98661/250000)⟩] ++ kept8
theorem checked8 : replayWithCorners facts clauses kept8 steps8 = some state8 := by
  decide +kernel

def steps9 : List Step := [⟨.polynomial 31, [3, 28, 25], ⟨189, true, (7377/25000)⟩⟩, ⟨.polynomial 15, [1], ⟨13, true, (144471/500000)⟩⟩, ⟨.polynomial 16, [8], ⟨134, false, (678691/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 0,1, true⟩, [16, 39, 44, 46, 1, 12, 7], ⟨16, true, (87761/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,1, true⟩, [25, 37, 41, 15, 13, 4], ⟨17, true, (51749/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,4, true⟩, [26, 38, 42, 16, 27, 2], ⟨347, false, (138093/250000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,8, false⟩, [26, 34, 20, 43, 11, 16, 13], ⟨78, true, (5393/25000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 4,5, false⟩, [26, 34, 35, 37, 13, 47, 46], ⟨457, true, (34151/250000)⟩⟩]
def state9 : List Endpoint := [⟨457, true, (34151/250000)⟩, ⟨78, true, (5393/25000)⟩, ⟨347, false, (138093/250000)⟩, ⟨17, true, (51749/500000)⟩, ⟨16, true, (87761/500000)⟩, ⟨134, false, (678691/1000000)⟩, ⟨13, true, (144471/500000)⟩, ⟨189, true, (7377/25000)⟩] ++ state8
theorem checked9 : replayWithCorners facts clauses state8 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.polynomial 17, [6, 32], ⟨18, true, (7961/40000)⟩⟩, ⟨.polynomial 19, [59, 5, 47], ⟨14, true, (180761/500000)⟩⟩, ⟨.polynomial 20, [58, 5, 43], ⟨15, true, (144749/500000)⟩⟩, ⟨.polynomial 21, [4, 56, 36], ⟨89, true, (10043/25000)⟩⟩, ⟨.polynomial 22, [4, 49, 45], ⟨145, true, (80651/250000)⟩⟩, ⟨.polynomial 29, [64, 47, 14, 55, 7], ⟨48, true, (22313/125000)⟩⟩, ⟨.polynomial 26, [4, 47, 3, 51, 35], ⟨17, true, (26297/250000)⟩⟩, ⟨.polynomial 6, [41, 5, 14, 65, 44, 1, 38], ⟨168, true, (132089/1000000)⟩⟩]
def state10 : List Endpoint := [⟨168, true, (132089/1000000)⟩, ⟨17, true, (26297/250000)⟩, ⟨48, true, (22313/125000)⟩, ⟨145, true, (80651/250000)⟩, ⟨89, true, (10043/25000)⟩, ⟨15, true, (144749/500000)⟩, ⟨14, true, (180761/500000)⟩, ⟨18, true, (7961/40000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.polynomial 32, [67, 46, 6, 57, 14, 52, 13], ⟨67, true, (30889/250000)⟩⟩, ⟨.polynomial 27, [67, 0, 53], ⟨47, true, (77389/250000)⟩⟩, ⟨.polynomial 28, [66, 3, 51], ⟨15, true, (72797/250000)⟩⟩, ⟨.polynomial 12, [57, 54, 3], ⟨148, true, (318089/1000000)⟩⟩, ⟨.polynomial 15, [1], ⟨13, true, (72797/250000)⟩⟩, ⟨.polynomial 16, [8], ⟨134, false, (169349/250000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 0,1, true⟩, [16, 58, 63, 65, 1, 12, 7], ⟨16, true, (179661/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,1, true⟩, [44, 56, 60, 15, 13, 4], ⟨17, true, (52731/500000)⟩⟩]
def state11 : List Endpoint := [⟨17, true, (52731/500000)⟩, ⟨16, true, (179661/1000000)⟩, ⟨134, false, (169349/250000)⟩, ⟨13, true, (72797/250000)⟩, ⟨148, true, (318089/1000000)⟩, ⟨15, true, (72797/250000)⟩, ⟨47, true, (77389/250000)⟩, ⟨67, true, (30889/250000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.barycentric ⟨(4,5,1), 7, 3,4, true⟩, [45, 57, 61, 16, 46, 2], ⟨347, false, (110299/200000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,8, false⟩, [45, 53, 39, 62, 11, 16, 13], ⟨78, true, (10947/50000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 4,5, false⟩, [45, 53, 54, 56, 13, 66, 65], ⟨457, true, (34213/250000)⟩⟩, ⟨.polynomial 17, [6, 51], ⟨18, true, (50143/250000)⟩⟩, ⟨.polynomial 19, [78, 5, 66], ⟨14, true, (365661/1000000)⟩⟩, ⟨.polynomial 20, [77, 5, 62], ⟨15, true, (145731/500000)⟩⟩, ⟨.polynomial 21, [4, 75, 55], ⟨89, true, (20247/50000)⟩⟩, ⟨.polynomial 22, [4, 68, 64], ⟨145, true, (80713/250000)⟩⟩]
def state12 : List Endpoint := [⟨145, true, (80713/250000)⟩, ⟨89, true, (20247/50000)⟩, ⟨15, true, (145731/500000)⟩, ⟨14, true, (365661/1000000)⟩, ⟨18, true, (50143/250000)⟩, ⟨457, true, (34213/250000)⟩, ⟨78, true, (10947/50000)⟩, ⟨347, false, (110299/200000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def kept13 : List Endpoint := [⟨145, true, (80713/250000)⟩, ⟨89, true, (20247/50000)⟩, ⟨15, true, (145731/500000)⟩, ⟨14, true, (365661/1000000)⟩, ⟨18, true, (50143/250000)⟩, ⟨457, true, (34213/250000)⟩, ⟨347, false, (110299/200000)⟩, ⟨134, false, (169349/250000)⟩, ⟨13, true, (72797/250000)⟩, ⟨148, true, (318089/1000000)⟩, ⟨47, true, (77389/250000)⟩, ⟨479, true, (122571/1000000)⟩, ⟨569, true, (7553/62500)⟩, ⟨169, false, (243467/500000)⟩, ⟨149, false, (31657/55000)⟩, ⟨145, false, (31657/55000)⟩, ⟨345, false, (31657/55000)⟩, ⟨49, false, (2908323117/3465055000)⟩, ⟨38, false, (31657/55000)⟩, ⟨789, true, (93/1000)⟩, ⟨689, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨169, true, (279/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨478, true, (279/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨146, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨59, true, (279/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨49, true, (347/500)⟩, ⟨46, true, (93/1000)⟩, ⟨34, true, (190743992899/759275000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked13 : references state12 [0, 1, 2, 3, 4, 5, 7, 10, 11, 12, 14, 46, 47, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85] = some kept13 := by decide +kernel

def steps13 : List Step := [⟨.polynomial 29, [45, 28, 10, 36, 6], ⟨48, true, (44823/250000)⟩⟩, ⟨.polynomial 26, [4, 28, 3, 32, 16], ⟨17, true, (4247/40000)⟩⟩, ⟨.polynomial 30, [33, 3, 30, 42, 11, 41, 19], ⟨178, true, (111027/1000000)⟩⟩, ⟨.polynomial 32, [48, 27, 6, 38, 11, 33, 10], ⟨67, true, (124669/1000000)⟩⟩, ⟨.polynomial 27, [48, 0, 34], ⟨47, true, (310669/1000000)⟩⟩, ⟨.polynomial 28, [47, 3, 32], ⟨15, true, (11687/40000)⟩⟩, ⟨.polynomial 31, [3, 28, 25], ⟨189, true, (297027/1000000)⟩⟩, ⟨.polynomial 15, [1], ⟨13, true, (11687/40000)⟩⟩]
def state13 : List Endpoint := [⟨13, true, (11687/40000)⟩, ⟨189, true, (297027/1000000)⟩, ⟨15, true, (11687/40000)⟩, ⟨47, true, (310669/1000000)⟩, ⟨67, true, (124669/1000000)⟩, ⟨178, true, (111027/1000000)⟩, ⟨17, true, (4247/40000)⟩, ⟨48, true, (44823/250000)⟩] ++ kept13
theorem checked13 : replayWithCorners facts clauses kept13 steps13 = some state13 := by
  decide +kernel

def steps14 : List Step := [⟨.polynomial 16, [8], ⟨134, false, (169287/250000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 0,1, true⟩, [15, 39, 44, 46, 1, 12, 7], ⟨16, true, (90649/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,1, true⟩, [25, 37, 41, 15, 13, 4], ⟨17, true, (10629/100000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,4, true⟩, [26, 38, 42, 16, 27, 2], ⟨347, false, (551327/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,8, false⟩, [26, 34, 23, 43, 11, 16, 13], ⟨78, true, (110141/500000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 4,5, false⟩, [26, 34, 35, 37, 13, 47, 46], ⟨457, true, (136899/1000000)⟩⟩, ⟨.polynomial 17, [6, 32], ⟨18, true, (50313/250000)⟩⟩, ⟨.polynomial 19, [59, 5, 47], ⟨14, true, (183649/500000)⟩⟩]
def state14 : List Endpoint := [⟨14, true, (183649/500000)⟩, ⟨18, true, (50313/250000)⟩, ⟨457, true, (136899/1000000)⟩, ⟨78, true, (110141/500000)⟩, ⟨347, false, (551327/1000000)⟩, ⟨17, true, (10629/100000)⟩, ⟨16, true, (90649/500000)⟩, ⟨134, false, (169287/250000)⟩] ++ state13
theorem checked14 : replayWithCorners facts clauses state13 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.polynomial 20, [58, 5, 43], ⟨15, true, (29229/100000)⟩⟩, ⟨.polynomial 21, [4, 56, 36], ⟨89, true, (203141/500000)⟩⟩, ⟨.polynomial 22, [4, 49, 45], ⟨145, true, (322899/1000000)⟩⟩, ⟨.polynomial 29, [64, 47, 14, 55, 7], ⟨48, true, (89767/500000)⟩⟩, ⟨.polynomial 26, [4, 47, 3, 51, 35], ⟨17, true, (106573/1000000)⟩⟩, ⟨.polynomial 6, [41, 5, 14, 65, 44, 1, 38], ⟨168, true, (133287/1000000)⟩⟩, ⟨.polynomial 32, [67, 46, 6, 57, 14, 52, 13], ⟨67, true, (5003/40000)⟩⟩, ⟨.polynomial 27, [67, 0, 53], ⟨47, true, (12443/40000)⟩⟩]
def state15 : List Endpoint := [⟨47, true, (12443/40000)⟩, ⟨67, true, (5003/40000)⟩, ⟨168, true, (133287/1000000)⟩, ⟨17, true, (106573/1000000)⟩, ⟨48, true, (89767/500000)⟩, ⟨145, true, (322899/1000000)⟩, ⟨89, true, (203141/500000)⟩, ⟨15, true, (29229/100000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.polynomial 28, [66, 3, 51], ⟨15, true, (292573/1000000)⟩⟩, ⟨.polynomial 12, [57, 54, 3], ⟨148, true, (319287/1000000)⟩⟩, ⟨.polynomial 15, [1], ⟨13, true, (292573/1000000)⟩⟩, ⟨.polynomial 16, [8], ⟨134, false, (677101/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 0,1, true⟩, [16, 58, 63, 65, 1, 12, 7], ⟨16, true, (22741/125000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,1, true⟩, [44, 56, 60, 15, 13, 4], ⟨17, true, (106619/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,4, true⟩, [45, 57, 61, 16, 46, 2], ⟨347, false, (110259/200000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,8, false⟩, [45, 53, 42, 62, 11, 16, 13], ⟨78, true, (44159/200000)⟩⟩]
def state16 : List Endpoint := [⟨78, true, (44159/200000)⟩, ⟨347, false, (110259/200000)⟩, ⟨17, true, (106619/1000000)⟩, ⟨16, true, (22741/125000)⟩, ⟨134, false, (677101/1000000)⟩, ⟨13, true, (292573/1000000)⟩, ⟨148, true, (319287/1000000)⟩, ⟨15, true, (292573/1000000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def kept17 : List Endpoint := [⟨78, true, (44159/200000)⟩, ⟨347, false, (110259/200000)⟩, ⟨17, true, (106619/1000000)⟩, ⟨16, true, (22741/125000)⟩, ⟨134, false, (677101/1000000)⟩, ⟨13, true, (292573/1000000)⟩, ⟨148, true, (319287/1000000)⟩, ⟨47, true, (12443/40000)⟩, ⟨145, true, (322899/1000000)⟩, ⟨479, true, (122571/1000000)⟩, ⟨569, true, (7553/62500)⟩, ⟨169, false, (243467/500000)⟩, ⟨149, false, (31657/55000)⟩, ⟨145, false, (31657/55000)⟩, ⟨345, false, (31657/55000)⟩, ⟨49, false, (2908323117/3465055000)⟩, ⟨38, false, (31657/55000)⟩, ⟨789, true, (93/1000)⟩, ⟨689, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨169, true, (279/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨478, true, (279/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨146, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨59, true, (279/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨49, true, (347/500)⟩, ⟨46, true, (93/1000)⟩, ⟨34, true, (190743992899/759275000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked17 : references state16 [0, 1, 2, 3, 4, 5, 6, 8, 13, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79] = some kept17 := by decide +kernel

def steps17 : List Step := [⟨.barycentric ⟨(1,6,9), 7, 4,5, false⟩, [11, 19, 20, 22, 8, 32, 31], ⟨457, true, (34227/250000)⟩⟩, ⟨.polynomial 17, [6, 17], ⟨18, true, (100763/500000)⟩⟩, ⟨.polynomial 19, [44, 5, 32], ⟨14, true, (45991/125000)⟩⟩, ⟨.polynomial 20, [43, 5, 28], ⟨15, true, (292619/1000000)⟩⟩, ⟨.polynomial 21, [4, 41, 21], ⟨89, true, (81359/200000)⟩⟩, ⟨.polynomial 22, [4, 34, 30], ⟨145, true, (80727/250000)⟩⟩, ⟨.polynomial 29, [49, 32, 13, 40, 7], ⟨48, true, (179613/1000000)⟩⟩, ⟨.polynomial 26, [4, 32, 3, 36, 20], ⟨17, true, (13341/125000)⟩⟩]
def state17 : List Endpoint := [⟨17, true, (13341/125000)⟩, ⟨48, true, (179613/1000000)⟩, ⟨145, true, (80727/250000)⟩, ⟨89, true, (81359/200000)⟩, ⟨15, true, (292619/1000000)⟩, ⟨14, true, (45991/125000)⟩, ⟨18, true, (100763/500000)⟩, ⟨457, true, (34227/250000)⟩] ++ kept17
theorem checked17 : replayWithCorners facts clauses kept17 steps17 = some state17 := by
  decide +kernel

def steps18 : List Step := [⟨.polynomial 30, [37, 3, 34, 46, 14, 45, 23], ⟨178, true, (22273/200000)⟩⟩, ⟨.polynomial 32, [52, 31, 6, 42, 14, 37, 13], ⟨67, true, (15653/125000)⟩⟩, ⟨.polynomial 27, [52, 0, 38], ⟨47, true, (38903/125000)⟩⟩, ⟨.polynomial 28, [51, 3, 36], ⟨15, true, (36591/125000)⟩⟩, ⟨.polynomial 31, [3, 32, 29], ⟨189, true, (59473/200000)⟩⟩, ⟨.polynomial 15, [1], ⟨13, true, (36591/125000)⟩⟩, ⟨.polynomial 16, [8], ⟨134, false, (169273/250000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 0,1, true⟩, [16, 43, 48, 50, 1, 12, 7], ⟨16, true, (182167/1000000)⟩⟩]
def state18 : List Endpoint := [⟨16, true, (182167/1000000)⟩, ⟨134, false, (169273/250000)⟩, ⟨13, true, (36591/125000)⟩, ⟨189, true, (59473/200000)⟩, ⟨15, true, (36591/125000)⟩, ⟨47, true, (38903/125000)⟩, ⟨67, true, (15653/125000)⟩, ⟨178, true, (22273/200000)⟩] ++ state17
theorem checked18 : replayWithCorners facts clauses state17 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.barycentric ⟨(4,5,1), 7, 0,1, true⟩, [29, 41, 45, 15, 13, 4], ⟨17, true, (21349/200000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,4, true⟩, [30, 42, 46, 16, 31, 2], ⟨347, false, (551289/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,8, false⟩, [30, 38, 27, 47, 11, 16, 13], ⟨78, true, (110493/500000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 4,5, false⟩, [30, 38, 39, 41, 13, 51, 50], ⟨457, true, (13691/100000)⟩⟩, ⟨.polynomial 17, [6, 36], ⟨18, true, (201633/1000000)⟩⟩, ⟨.polynomial 19, [63, 5, 51], ⟨14, true, (368167/1000000)⟩⟩, ⟨.polynomial 20, [62, 5, 47], ⟨15, true, (58549/200000)⟩⟩, ⟨.polynomial 21, [4, 60, 40], ⟨89, true, (203493/500000)⟩⟩]
def state19 : List Endpoint := [⟨89, true, (203493/500000)⟩, ⟨15, true, (58549/200000)⟩, ⟨14, true, (368167/1000000)⟩, ⟨18, true, (201633/1000000)⟩, ⟨457, true, (13691/100000)⟩, ⟨78, true, (110493/500000)⟩, ⟨347, false, (551289/1000000)⟩, ⟨17, true, (21349/200000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.polynomial 22, [4, 53, 49], ⟨145, true, (32291/100000)⟩⟩, ⟨.polynomial 29, [68, 51, 14, 59, 7], ⟨48, true, (4491/25000)⟩⟩, ⟨.polynomial 26, [4, 51, 3, 55, 39], ⟨17, true, (106787/1000000)⟩⟩, ⟨.polynomial 6, [45, 5, 14, 69, 48, 1, 42], ⟨168, true, (8341/62500)⟩⟩, ⟨.polynomial 32, [71, 50, 6, 61, 14, 56, 13], ⟨67, true, (783/6250)⟩⟩, ⟨.polynomial 27, [71, 0, 57], ⟨47, true, (3891/12500)⟩⟩, ⟨.polynomial 28, [70, 3, 55], ⟨15, true, (292787/1000000)⟩⟩, ⟨.polynomial 12, [61, 58, 3], ⟨148, true, (9983/31250)⟩⟩]
def state20 : List Endpoint := [⟨148, true, (9983/31250)⟩, ⟨15, true, (292787/1000000)⟩, ⟨47, true, (3891/12500)⟩, ⟨67, true, (783/6250)⟩, ⟨168, true, (8341/62500)⟩, ⟨17, true, (106787/1000000)⟩, ⟨48, true, (4491/25000)⟩, ⟨145, true, (32291/100000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def kept21 : List Endpoint := [⟨148, true, (9983/31250)⟩, ⟨15, true, (292787/1000000)⟩, ⟨47, true, (3891/12500)⟩, ⟨17, true, (106787/1000000)⟩, ⟨48, true, (4491/25000)⟩, ⟨145, true, (32291/100000)⟩, ⟨89, true, (203493/500000)⟩, ⟨14, true, (368167/1000000)⟩, ⟨18, true, (201633/1000000)⟩, ⟨457, true, (13691/100000)⟩, ⟨347, false, (551289/1000000)⟩, ⟨479, true, (122571/1000000)⟩, ⟨569, true, (7553/62500)⟩, ⟨149, false, (31657/55000)⟩, ⟨145, false, (31657/55000)⟩, ⟨345, false, (31657/55000)⟩, ⟨49, false, (2908323117/3465055000)⟩, ⟨38, false, (31657/55000)⟩, ⟨789, true, (93/1000)⟩, ⟨689, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨169, true, (279/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨478, true, (279/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨146, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨59, true, (279/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨49, true, (347/500)⟩, ⟨46, true, (93/1000)⟩, ⟨34, true, (190743992899/759275000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked21 : references state20 [0, 1, 2, 5, 6, 7, 8, 10, 11, 12, 14, 41, 42, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77] = some kept21 := by decide +kernel

def steps21 : List Step := [⟨.polynomial 15, [1], ⟨13, true, (292787/1000000)⟩⟩, ⟨.polynomial 16, [6], ⟨134, false, (67709/100000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 0,1, true⟩, [12, 31, 34, 36, 1, 9, 5], ⟨16, true, (91129/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,1, true⟩, [17, 29, 33, 12, 10, 4], ⟨17, true, (53397/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,4, true⟩, [18, 30, 34, 13, 19, 2], ⟨347, false, (68911/125000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,8, false⟩, [18, 26, 16, 35, 9, 13, 11], ⟨78, true, (221057/1000000)⟩⟩, ⟨.polynomial 17, [5, 23], ⟨18, true, (201673/1000000)⟩⟩, ⟨.polynomial 19, [48, 4, 38], ⟨14, true, (184129/500000)⟩⟩]
def state21 : List Endpoint := [⟨14, true, (184129/500000)⟩, ⟨18, true, (201673/1000000)⟩, ⟨78, true, (221057/1000000)⟩, ⟨347, false, (68911/125000)⟩, ⟨17, true, (53397/500000)⟩, ⟨16, true, (91129/500000)⟩, ⟨134, false, (67709/100000)⟩, ⟨13, true, (292787/1000000)⟩] ++ kept21
theorem checked21 : replayWithCorners facts clauses kept21 steps21 = some state21 := by
  decide +kernel

def steps22 : List Step := [⟨.polynomial 20, [47, 4, 34], ⟨15, true, (146397/500000)⟩⟩, ⟨.polynomial 21, [3, 45, 27], ⟨89, true, (407057/1000000)⟩⟩, ⟨.polynomial 29, [52, 37, 12, 43, 5], ⟨48, true, (3593/20000)⟩⟩, ⟨.polynomial 26, [3, 37, 2, 41, 25], ⟨17, true, (106809/1000000)⟩⟩, ⟨.polynomial 30, [42, 2, 39, 49, 12, 48, 28], ⟨178, true, (111413/1000000)⟩⟩, ⟨.polynomial 32, [55, 36, 5, 45, 12, 42, 11], ⟨67, true, (125301/1000000)⟩⟩, ⟨.polynomial 27, [55, 0, 43], ⟨47, true, (311301/1000000)⟩⟩, ⟨.polynomial 28, [54, 3, 41], ⟨15, true, (292809/1000000)⟩⟩]
def state22 : List Endpoint := [⟨15, true, (292809/1000000)⟩, ⟨47, true, (311301/1000000)⟩, ⟨67, true, (125301/1000000)⟩, ⟨178, true, (111413/1000000)⟩, ⟨17, true, (106809/1000000)⟩, ⟨48, true, (3593/20000)⟩, ⟨89, true, (407057/1000000)⟩, ⟨15, true, (146397/500000)⟩] ++ state21
theorem checked22 : replayWithCorners facts clauses state21 steps22 = some state22 := by
  decide +kernel

def steps23 : List Step := [⟨.polynomial 31, [3, 37, 34], ⟨189, true, (297413/1000000)⟩⟩, ⟨.polynomial 15, [1], ⟨13, true, (292809/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 0,1, true⟩, [13, 47, 50, 52, 0, 10, 6], ⟨16, true, (182291/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,1, true⟩, [33, 45, 49, 28, 11, 3], ⟨17, true, (26703/250000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,8, false⟩, [33, 41, 31, 50, 9, 13, 10], ⟨78, true, (221083/1000000)⟩⟩, ⟨.polynomial 19, [62, 2, 52], ⟨14, true, (368291/1000000)⟩⟩, ⟨.polynomial 20, [61, 2, 48], ⟨15, true, (73203/250000)⟩⟩, ⟨.polynomial 21, [2, 59, 41], ⟨89, true, (407083/1000000)⟩⟩]
def state23 : List Endpoint := [⟨89, true, (407083/1000000)⟩, ⟨15, true, (73203/250000)⟩, ⟨14, true, (368291/1000000)⟩, ⟨78, true, (221083/1000000)⟩, ⟨17, true, (26703/250000)⟩, ⟨16, true, (182291/1000000)⟩, ⟨13, true, (292809/1000000)⟩, ⟨189, true, (297413/1000000)⟩] ++ state22
theorem checked23 : replayWithCorners facts clauses state22 steps23 = some state23 := by
  decide +kernel

def kept24 : List Endpoint := [⟨89, true, (407083/1000000)⟩, ⟨15, true, (73203/250000)⟩, ⟨14, true, (368291/1000000)⟩, ⟨13, true, (292809/1000000)⟩, ⟨189, true, (297413/1000000)⟩, ⟨47, true, (311301/1000000)⟩, ⟨347, false, (68911/125000)⟩, ⟨134, false, (67709/100000)⟩, ⟨457, true, (13691/100000)⟩, ⟨569, true, (7553/62500)⟩, ⟨145, false, (31657/55000)⟩, ⟨49, false, (2908323117/3465055000)⟩, ⟨689, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨169, true, (279/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨478, true, (279/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨146, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨59, true, (279/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨49, true, (347/500)⟩, ⟨46, true, (93/1000)⟩, ⟨34, true, (190743992899/759275000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked24 : references state23 [0, 1, 2, 6, 7, 9, 19, 22, 33, 36, 38, 40, 43, 44, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68] = some kept24 := by decide +kernel

def steps24 : List Step := [⟨.polynomial 29, [34, 19, 5, 25, 6], ⟨48, true, (179653/1000000)⟩⟩, ⟨.polynomial 26, [3, 19, 2, 23, 11], ⟨17, true, (53409/500000)⟩⟩, ⟨.polynomial 6, [14, 4, 6, 35, 16, 1, 13], ⟨168, true, (133479/1000000)⟩⟩, ⟨.polynomial 32, [37, 18, 5, 27, 6, 24, 10], ⟨67, true, (125309/1000000)⟩⟩, ⟨.polynomial 28, [35, 2, 22], ⟨15, true, (146409/500000)⟩⟩, ⟨.polynomial 11, [1, 33, 18], ⟨69, true, (311309/1000000)⟩⟩, ⟨.polynomial 12, [29, 26, 3], ⟨148, true, (319479/1000000)⟩⟩, ⟨.polynomial 15, [2], ⟨13, true, (146409/500000)⟩⟩]
def state24 : List Endpoint := [⟨13, true, (146409/500000)⟩, ⟨148, true, (319479/1000000)⟩, ⟨69, true, (311309/1000000)⟩, ⟨15, true, (146409/500000)⟩, ⟨67, true, (125309/1000000)⟩, ⟨168, true, (133479/1000000)⟩, ⟨17, true, (53409/500000)⟩, ⟨48, true, (179653/1000000)⟩] ++ kept24
theorem checked24 : replayWithCorners facts clauses kept24 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.barycentric ⟨(3,4,7), 6, 0,1, true⟩, [14, 29, 32, 34, 0, 10, 6], ⟨16, true, (5697/31250)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,1, true⟩, [19, 27, 31, 17, 11, 4], ⟨17, true, (106819/1000000)⟩⟩]
def state25 : List Endpoint := [⟨17, true, (106819/1000000)⟩, ⟨16, true, (5697/31250)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def factor0 : Polynomial := [(1,[2, 5]), (-1,[0, 2]), ((-146409/500000),[])]
def factor1 : Polynomial := [(1,[10, 13]), (-1,[0, 10]), (-1,[11, 12]), (1,[0, 12]), ((-407083/1000000),[])]
def factor2 : Polynomial := [(1,[13]), (-1,[0]), (-1,[3, 12]), (1,[0, 12]), ((-347/500),[])]
def factor3 : Polynomial := [(1,[5]), (-1,[0]), ((-368291/1000000),[])]
def factor4 : Polynomial := [(1,[4, 13]), (-1,[0, 4]), (-1,[12]), (1,[0, 12]), ((-279/1000),[])]
def factor5 : Polynomial := [(-1,[11]), (1,[2, 11]), (1,[3, 10]), (-1,[2, 3]), ((-93/1000),[])]
def factor6 : Polynomial := [(-1,[11]), (-1,[5, 10]), (1,[5]), (1,[3, 10]), ((-319479/1000000),[])]
def factor7 : Polynomial := [(-1,[6, 13]), (1,[6]), (1,[4, 13]), (1,[7, 12]), (-1,[4, 7]), (-1,[12]), ((-7553/62500),[])]
def factor8 : Polynomial := [(1,[5, 6]), (-1,[0, 6]), ((-5697/31250),[])]
def factor9 : Polynomial := [(1,[8, 11]), (-1,[3, 8]), (-1,[11]), (-1,[9, 10]), (1,[9]), (1,[3, 10]), ((-279/1000),[])]
def factor10 : Polynomial := [(1,[5, 8]), (-1,[0, 8]), ((-106819/1000000),[])]
def factor11 : Polynomial := [(1,[6, 9]), (-1,[0, 6]), (-1,[7, 8]), (1,[0, 8]), ((-125309/1000000),[])]
def factor12 : Polynomial := [(1,[9]), (1,[5, 8]), (-1,[5]), (-1,[3, 8]), ((-93/1000),[])]
def factor13 : Polynomial := [(1,[4, 9]), (-1,[0, 4]), (-1,[8]), (1,[0, 8]), ((-93/1000),[])]
def factor14 : Polynomial := [(1,[7]), (-1,[0]), (-1,[3, 6]), (1,[0, 6]), ((-93/1000),[])]
def factor15 : Polynomial := [(1,[8, 13]), (-1,[0, 8]), (-1,[9, 12]), (1,[0, 12]), ((-93/1000),[])]
def factor16 : Polynomial := [(1,[6, 13]), (-1,[0, 6]), (-1,[7, 12]), (1,[0, 12]), ((-311309/1000000),[])]
def factor17 : Polynomial := [(-1,[7]), (-1,[5, 6]), (1,[5]), (1,[3, 6]), ((-93/1000),[])]
def factor18 : Polynomial := [(1,[2]),(-1,[4])]
def factor19 : Polynomial := [(1,[0, 2]), (-1,[0, 1]), ((-93/1000),[])]
namespace CoordinateRelation20
def rel : Relation := Relation.quad (0,5,9,1) [7] false
end CoordinateRelation20
def factor20 : Polynomial := [(1,[4, 13]), (-1,[0, 4]), (-1,[12]), (1,[5, 12]), ((-449/1000),[])]
namespace CoordinateRelation21
def rel : Relation := Relation.quad (4,5,1,6) [7] false
end CoordinateRelation21
def factor21 : Polynomial := [(1,[4, 5]), (-1,[3, 4]), ((551/1000),[]), (-1,[7]), (-1,[5, 6]), (1,[3, 6])]
namespace CoordinateRelation22
def rel : Relation := Relation.quad (4,5,1,8) [6, 7] false
end CoordinateRelation22
def factor22 : Polynomial := [(1,[4, 5]), (-1,[3, 4]), ((32/125),[]), (-1,[11]), (-1,[5, 10]), (1,[3, 10])]
namespace CoordinateRelation23
def terms : SignedPoly := [(1,[(0,3,1)]),(-1,[(0,5,1)])]
end CoordinateRelation23
def factor23 : Polynomial := [(1,[2, 5]), (-1,[0, 2]), (-1,[4, 5]), (1,[0, 4])]
def factor24 : Polynomial := [(-1,[5]), (1,[2, 5]), (-1,[2, 3]), ((67709/100000),[])]
def factor25 : Polynomial := [(1,[3]), (-1,[11]), (-1,[2, 3]), (1,[2, 11]), ((-93/1000),[])]
def factor26 : Polynomial := [(1,[3]), (-1,[11]), (-1,[3, 4]), (1,[4, 11]), ((-93/1000),[])]
def factor27 : Polynomial := [(1,[4]), (-1,[12]), (-1,[4, 5]), (1,[5, 12]), ((-93/1000),[])]
def factor28 : Polynomial := [(1,[5, 12]), (-1,[0, 12]), ((-93/1000),[])]
def factor29 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor30 : Polynomial := [(1,[3]),(-1,[3,1]),(-93/250,[])]
def factor31 : Polynomial := [(-1,[0, 1]), (1,[0, 2]), ((-93/1000),[])]
def factor32 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor33 : Polynomial := [(1,[5, 12]), (-1,[0, 12]), ((-93/1000),[])]
def factor34 : Polynomial := [(1,[2, 11]), (-1,[1, 11]), ((-93/1000),[])]
def factor35 : Polynomial := [(1,[4, 13]), (1,[5, 12]), (-1,[4, 5]), (-1,[12]), ((-93/1000),[])]
def factor36 : Polynomial := [(-1,[8, 13]), (1,[8]), (1,[4, 13]), (1,[9, 12]), (-1,[4, 9]), (-1,[12]), ((-93/1000),[])]
def factor37 : Polynomial := [(1,[2, 11]), (-1,[1, 11]), ((-93/1000),[])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13, factor14, factor15, factor16, factor17, factor18, factor19, factor20, factor21, factor22, factor23, factor24, factor25, factor26, factor27, factor28, factor29, factor30, factor31, factor32, factor33, factor34, factor35, factor36, factor37]
theorem coordinateFactors_hold (p : UpperPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state25, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
  · have he := hb (⟨13, true, (146409/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,1) true hs (by decide) (by decide +kernel)
    change (((146409/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,1)) at he
    rw [← hsg] at he
    unfold factor0
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨89, true, (407083/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,8,9) true hs (by decide) (by decide +kernel)
    change (((407083/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,8,9)) at he
    rw [← hsg] at he
    unfold factor1
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨49, true, (347/500)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,9) true hs (by decide) (by decide +kernel)
    change (((347/500):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,9)) at he
    rw [← hsg] at he
    unfold factor2
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨14, true, (368291/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,1) true hs (by decide) (by decide +kernel)
    change (((368291/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,1)) at he
    rw [← hsg] at he
    unfold factor3
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨59, true, (279/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,5,9) true hs (by decide) (by decide +kernel)
    change (((279/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,5,9)) at he
    rw [← hsg] at he
    unfold factor4
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨348, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,8) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,8)) at he
    rw [← hsg] at he
    unfold factor5
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨148, true, (319479/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,8) true hs (by decide) (by decide +kernel)
    change (((319479/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,8)) at he
    rw [← hsg] at he
    unfold factor6
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨569, true, (7553/62500)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,6,9) false hs (by decide) (by decide +kernel)
    change (((7553/62500):ℚ):ℝ) ≤ areaVars W (areaIndex (5,6,9)) at he
    rw [← hsg] at he
    unfold factor7
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨16, true, (5697/31250)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,6) false hs (by decide) (by decide +kernel)
    change (((5697/31250):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,6)) at he
    rw [← hsg] at he
    unfold factor8
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨478, true, (279/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,7,8) true hs (by decide) (by decide +kernel)
    change (((279/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,7,8)) at he
    rw [← hsg] at he
    unfold factor9
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨17, true, (106819/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,7) false hs (by decide) (by decide +kernel)
    change (((106819/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,7)) at he
    rw [← hsg] at he
    unfold factor10
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨67, true, (125309/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,6,7) true hs (by decide) (by decide +kernel)
    change (((125309/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,6,7)) at he
    rw [← hsg] at he
    unfold factor11
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨147, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,7) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,7)) at he
    rw [← hsg] at he
    unfold factor12
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨57, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,5,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,5,7)) at he
    rw [← hsg] at he
    unfold factor13
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨46, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,6)) at he
    rw [← hsg] at he
    unfold factor14
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨79, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,7,9) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,7,9)) at he
    rw [← hsg] at he
    unfold factor15
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨69, true, (311309/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,6,9) true hs (by decide) (by decide +kernel)
    change (((311309/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,6,9)) at he
    rw [← hsg] at he
    unfold factor16
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨146, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,6)) at he
    rw [← hsg] at he
    unfold factor17
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.2.2
    unfold factor18
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.projected_budgets.2.t2
    unfold factor19
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have hr := quad_cost_clause p.domain hs (0,5,9,1) [7] false (by decide +kernel)
    change Clause.Holds (areaVars W) [(CoordinateRelation20.rel.index facts true).getD []] at hr
    have hel : (CoordinateRelation20.rel.index facts true).getD [] = (CoordinateRelation20.rel.terms.index facts).getD [] := by decide +kernel
    rw [hel] at hr
    have hrel := nonneg_of_index_clause (p := CoordinateRelation20.rel.terms) hs (by decide +kernel) hr
    unfold factor20
    norm_num [CoordinateRelation20.rel,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]
  · have hr := quad_cost_clause p.domain hs (4,5,1,6) [7] false (by decide +kernel)
    change Clause.Holds (areaVars W) [(CoordinateRelation21.rel.index facts true).getD []] at hr
    have hel : (CoordinateRelation21.rel.index facts true).getD [] = (CoordinateRelation21.rel.terms.index facts).getD [] := by decide +kernel
    rw [hel] at hr
    have hrel := nonneg_of_index_clause (p := CoordinateRelation21.rel.terms) hs (by decide +kernel) hr
    unfold factor21
    norm_num [CoordinateRelation21.rel,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]
  · have hr := quad_cost_clause p.domain hs (4,5,1,8) [6, 7] false (by decide +kernel)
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
  · have hr := signed_clause hs CoordinateRelation23.terms (by simpa [CoordinateRelation23.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.2.2) (by decide +kernel)
    have hrel := nonneg_of_index_clause (p := CoordinateRelation23.terms) hs (by decide +kernel) hr
    unfold factor23
    norm_num [CoordinateRelation23.terms,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]
  · have he := hb (⟨134, false, (67709/100000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,1) true hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (3,4,1)) ≤ (((67709/100000):ℚ):ℝ) at he
    rw [← hsg] at he
    unfold factor24
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.projected_budgets.2.t4
    unfold factor25
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t5
    unfold factor26
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t7
    unfold factor27
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t8
    unfold factor28
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t1
    unfold factor29
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.simple_cap_costs.1
    unfold factor30
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    nlinarith only [he]
  · have he := hb (⟨23, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,3) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,3)) at he
    rw [← hsg] at he
    unfold factor31
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨12, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,1) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,1)) at he
    rw [← hsg] at he
    unfold factor32
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨19, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,9)) at he
    rw [← hsg] at he
    unfold factor33
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨238, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,8) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,8)) at he
    rw [← hsg] at he
    unfold factor34
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨159, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,1,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,1,9)) at he
    rw [← hsg] at he
    unfold factor35
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨579, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,7,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,7,9)) at he
    rw [← hsg] at he
    unfold factor36
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.projected_budgets.2.t3
    unfold factor37
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]

def terminalBox : Box := [((62293/500000),(144639/500000)), ((30967/250000),(34301/62500)), ((530533/1000000),(870117/1000000)), ((424593/1000000),(84061/100000)), ((530533/1000000),(870117/1000000)), ((246409/500000),(437691/500000)), ((96263/250000),(220/251)), ((166407/500000),(96129/125000)), ((517/3125),(624903/1000000)), ((135781/250000),(175089/200000)), ((177479/250000),1), ((62293/500000),(419277/1000000)), ((30967/250000),(137953/250000)), ((106953/125000),1)]

def box0 : Box := [((31/251),(144657/500000)), ((31/251),(31657/55000)), ((23343/55000),(220/251)), ((23343/55000),(220/251)), ((441819/1000000),(220/251)), ((122949/250000),(220/251)), ((31/251),(220/251)), ((31/251),(220/251)), ((31/251),(220/251)), ((31/251),(220/251)), ((23343/44000),1), ((31/251),(31657/55000)), ((31/251),(558181/1000000)), ((85467/100000),1)]
def cutGroup0 : List Cut := [⟨0,0,false,(33901/62500)⟩, ⟨0,5,true,(28599/62500)⟩, ⟨1,13,true,(132647/250000)⟩, ⟨2,0,false,(144657/500000)⟩, ⟨2,13,true,(85467/100000)⟩, ⟨3,5,true,(122949/250000)⟩, ⟨4,4,true,(441819/1000000)⟩, ⟨4,12,false,(558181/1000000)⟩]
theorem cutCheck0 : refineBox coordinateFactors coarseBox cutGroup0 = some box0 := by
  decide +kernel

def box1 : Box := [((31/251),(144657/500000)), ((31/251),(31657/55000)), ((23343/55000),(220/251)), ((23343/55000),(220/251)), ((441819/1000000),(220/251)), ((122949/250000),(220/251)), ((242107/1000000),(220/251)), ((31/251),(839509/1000000)), ((7093/50000),(164073/250000)), ((16893/31250),(220/251)), ((611627/1000000),1), ((31/251),(69627/125000)), ((31/251),(558181/1000000)), ((85467/100000),1)]
def cutGroup1 : List Cut := [⟨5,10,true,(611627/1000000)⟩, ⟨6,11,false,(69627/125000)⟩, ⟨7,7,false,(839509/1000000)⟩, ⟨8,6,true,(242107/1000000)⟩, ⟨9,8,false,(164073/250000)⟩, ⟨10,8,true,(7093/50000)⟩, ⟨11,9,true,(33309/125000)⟩, ⟨12,9,true,(16893/31250)⟩]
theorem cutCheck1 : refineBox coordinateFactors box0 cutGroup1 = some box1 := by
  decide +kernel

def box2 : Box := [((31/251),(144657/500000)), ((31/251),(138761/250000)), ((111239/250000),(220/251)), ((23343/55000),(220/251)), ((441819/1000000),(220/251)), ((122949/250000),(220/251)), ((75709/200000),(220/251)), ((144679/500000),(156699/200000)), ((164873/1000000),(161721/250000)), ((16893/31250),(220/251)), ((611627/1000000),1), ((31/251),(69627/125000)), ((31/251),(558181/1000000)), ((85467/100000),1)]
def cutGroup2 : List Cut := [⟨13,8,false,(161721/250000)⟩, ⟨14,7,true,(144679/500000)⟩, ⟨15,8,true,(164873/1000000)⟩, ⟨16,6,true,(75709/200000)⟩, ⟨17,7,false,(156699/200000)⟩, ⟨18,2,true,(441819/1000000)⟩, ⟨19,1,false,(138761/250000)⟩, ⟨19,2,true,(111239/250000)⟩]
theorem cutCheck2 : refineBox coordinateFactors box1 cutGroup2 = some box2 := by
  decide +kernel

def box3 : Box := [((31/251),(144657/500000)), ((31/251),(138761/250000)), ((529671/1000000),(220/251)), ((23343/55000),(6733/8000)), ((529671/1000000),(220/251)), ((122949/250000),(220/251)), ((75709/200000),(220/251)), ((144679/500000),(776111/1000000)), ((164873/1000000),(625953/1000000)), ((27131/50000),(220/251)), ((702049/1000000),1), ((31/251),(87387/200000)), ((31/251),(558181/1000000)), ((85467/100000),1)]
def cutGroup3 : List Cut := [⟨20,4,true,(529671/1000000)⟩, ⟨21,7,false,(776111/1000000)⟩, ⟨22,11,false,(87387/200000)⟩, ⟨23,2,true,(529671/1000000)⟩, ⟨5,10,true,(702049/1000000)⟩, ⟨24,3,false,(6733/8000)⟩, ⟨9,8,false,(625953/1000000)⟩, ⟨12,9,true,(27131/50000)⟩]
theorem cutCheck3 : refineBox coordinateFactors box2 cutGroup3 = some box3 := by
  decide +kernel

def box4 : Box := [((31/251),(144657/500000)), ((31/251),(138761/250000)), ((529671/1000000),(27203/31250)), ((23343/55000),(6733/8000)), ((529671/1000000),(27203/31250)), ((122949/250000),(875501/1000000)), ((38433/100000),(220/251)), ((165207/500000),(770093/1000000)), ((165161/1000000),(625953/1000000)), ((27131/50000),(220/251)), ((702049/1000000),1), ((31/251),(87387/200000)), ((123671/1000000),(558181/1000000)), ((85467/100000),1)]
def cutGroup4 : List Cut := [⟨14,7,true,(165207/500000)⟩, ⟨15,8,true,(165161/1000000)⟩, ⟨16,6,true,(38433/100000)⟩, ⟨17,7,false,(770093/1000000)⟩, ⟨25,2,false,(27203/31250)⟩, ⟨26,4,false,(27203/31250)⟩, ⟨27,5,false,(875501/1000000)⟩, ⟨28,12,true,(123671/1000000)⟩]
theorem cutCheck4 : refineBox coordinateFactors box3 cutGroup4 = some box4 := by
  decide +kernel

def box5 : Box := [((124527/1000000),(144657/500000)), ((123839/1000000),(274523/500000)), ((264917/500000),(27203/31250)), ((212249/500000),(6733/8000)), ((264917/500000),(27203/31250)), ((122949/250000),(875501/1000000)), ((38433/100000),(220/251)), ((165207/500000),(770093/1000000)), ((165161/1000000),(625953/1000000)), ((27131/50000),(220/251)), ((702049/1000000),1), ((31/251),(210239/500000)), ((123671/1000000),(558181/1000000)), ((85467/100000),1)]
def cutGroup5 : List Cut := [⟨29,1,true,(123671/1000000)⟩, ⟨30,3,true,(212249/500000)⟩, ⟨20,4,true,(264917/500000)⟩, ⟨22,11,false,(210239/500000)⟩, ⟨23,2,true,(264917/500000)⟩, ⟨31,0,true,(124527/1000000)⟩, ⟨31,1,false,(274523/500000)⟩, ⟨32,1,true,(123839/1000000)⟩]
theorem cutCheck5 : refineBox coordinateFactors box4 cutGroup5 = some box5 := by
  decide +kernel

def box6 : Box := [((124527/1000000),(144639/500000)), ((123839/1000000),(274523/500000)), ((264917/500000),(435153/500000)), ((212249/500000),(6733/8000)), ((264917/500000),(27203/31250)), ((246409/500000),(875501/1000000)), ((38433/100000),(220/251)), ((165207/500000),(770093/1000000)), ((165161/1000000),(625953/1000000)), ((27131/50000),(220/251)), ((177479/250000),1), ((24911/200000),(210239/500000)), ((123839/1000000),(137953/250000)), ((106953/125000),1)]
def cutGroup6 : List Cut := [⟨2,0,false,(144639/500000)⟩, ⟨2,13,true,(106953/125000)⟩, ⟨3,5,true,(246409/500000)⟩, ⟨4,12,false,(137953/250000)⟩, ⟨33,12,true,(123839/1000000)⟩, ⟨34,11,true,(24911/200000)⟩, ⟨5,2,false,(435153/500000)⟩, ⟨5,10,true,(177479/250000)⟩]
theorem cutCheck6 : refineBox coordinateFactors box5 cutGroup6 = some box6 := by
  decide +kernel

def box7 : Box := [((124527/1000000),(144639/500000)), ((123839/1000000),(274523/500000)), ((264917/500000),(435153/500000)), ((212249/500000),(84061/100000)), ((264917/500000),(27203/31250)), ((246409/500000),(175089/200000)), ((96263/250000),(220/251)), ((166407/500000),(770093/1000000)), ((517/3125),(624903/1000000)), ((135781/250000),(175089/200000)), ((177479/250000),1), ((24911/200000),(210239/500000)), ((123839/1000000),(137953/250000)), ((106953/125000),1)]
def cutGroup7 : List Cut := [⟨24,3,false,(84061/100000)⟩, ⟨35,5,false,(175089/200000)⟩, ⟨9,8,false,(624903/1000000)⟩, ⟨36,9,false,(175089/200000)⟩, ⟨12,9,true,(135781/250000)⟩, ⟨14,7,true,(166407/500000)⟩, ⟨15,8,true,(517/3125)⟩, ⟨16,6,true,(96263/250000)⟩]
theorem cutCheck7 : refineBox coordinateFactors box6 cutGroup7 = some box7 := by
  decide +kernel

def box8 : Box := [((62293/500000),(144639/500000)), ((123839/1000000),(34301/62500)), ((264917/500000),(870117/1000000)), ((212249/500000),(84061/100000)), ((264917/500000),(870117/1000000)), ((246409/500000),(437691/500000)), ((96263/250000),(220/251)), ((166407/500000),(96129/125000)), ((517/3125),(624903/1000000)), ((135781/250000),(175089/200000)), ((177479/250000),1), ((62293/500000),(210239/500000)), ((123839/1000000),(137953/250000)), ((106953/125000),1)]
def cutGroup8 : List Cut := [⟨17,7,false,(96129/125000)⟩, ⟨18,4,false,(435153/500000)⟩, ⟨19,0,true,(62293/500000)⟩, ⟨19,1,false,(34301/62500)⟩, ⟨37,11,true,(62293/500000)⟩, ⟨25,2,false,(870117/1000000)⟩, ⟨26,4,false,(870117/1000000)⟩, ⟨27,5,false,(437691/500000)⟩]
theorem cutCheck8 : refineBox coordinateFactors box7 cutGroup8 = some box8 := by
  decide +kernel

def cutGroup9 : List Cut := [⟨28,12,true,(30967/250000)⟩, ⟨29,1,true,(30967/250000)⟩, ⟨30,3,true,(424593/1000000)⟩, ⟨20,4,true,(530533/1000000)⟩, ⟨22,11,false,(419277/1000000)⟩, ⟨23,2,true,(530533/1000000)⟩]
theorem cutCheck9 : refineBox coordinateFactors box8 cutGroup9 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : UpperPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state25, e.Holds (areaVars W)) :
    terminalBox.Holds (coords a h b c e f X) := by
  have hbox := p.coarseBox_holds (p.upper_in_radial_octagon 0 p.upperP) (p.upper_in_radial_octagon 1 p.upperQ)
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
  exact hbox

theorem phaseOne_box (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 3 6)
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds true (Bracket.eval W (0,5,7)))
    (hAEP : OrientHolds true (Bracket.eval W (0,4,6)))
    (hAQS : OrientHolds true (Bracket.eval W (0,7,9))) : terminalBox.Holds (coords a h b c e f X) := by
  have hs := signs_hold p hc hEHQ hAFP hAFQ hAEP hAQS
  have hx := p.domain.area_vars
  have hr := clauses_hold p hs
  have hb := seeds_hold p hs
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
  have hkept24 := retain_endpoints hstate23 retainChecked24
  have hstate24 := replayWithCorners_sound hs hx hr hkept24 checked24
  have hstate25 := replayWithCorners_sound hs hx hr hstate24 checked25
  exact coordinate_bounds p hs hstate25


end Stage0

namespace Stage1

def facts : List SFact := [Bracket.fact (6,3,9) false, Bracket.fact (6,2,9) false, Bracket.fact (4,1,6) true, Bracket.fact (8,9,6) false, Bracket.fact (8,9,7) true, Bracket.fact (6,2,8) true, Bracket.fact (6,0,8) true, Bracket.fact (3,7,5) false, Bracket.fact (2,7,5) false, Bracket.fact (2,6,4) false, Bracket.fact (5,7,8) true, Bracket.fact (2,7,8) false, Bracket.fact (2,1,7) false, Bracket.fact (2,1,6) false, Bracket.fact (2,4,7) true, Bracket.fact (0,7,8) false, Bracket.fact (0,6,9) true, Bracket.fact (0,4,7) true, Bracket.fact (0,3,7) true, Bracket.fact (0,3,6) true, Bracket.fact (4,1,7) false, Bracket.fact (0,5,6) false, Bracket.fact (0,5,7) true, Bracket.fact (0,4,6) true, Bracket.fact (0,7,9) true] ++ base

theorem signs_hold (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 3 6)
    (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds true (Bracket.eval W (0,5,7)))
    (hAEP : OrientHolds true (Bracket.eval W (0,4,6)))
    (hAQS : OrientHolds true (Bracket.eval W (0,7,9))) : AllHold (SFact.Holds W) facts := by
  have hP := p.upper_in_radial_octagon 0 p.upperP
  have hQ := p.upper_in_radial_octagon 1 p.upperQ
  let tb0 := Bracket.fact (4,1,7) false :: Bracket.fact (0,5,6) false :: Bracket.fact (0,5,7) true :: Bracket.fact (0,4,6) true :: Bracket.fact (0,7,9) true :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) false hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) false hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,7) true hAFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,6) true hAEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,7,9) true hAQS, base_holds p hc⟩⟩⟩⟩⟩
  have hf0 : SFact.Holds W (Bracket.fact (0,3,6) true) := by
    apply Bracket.fact_intro (0,3,6) true
    have hl := p.domain.abs_clearance (a := 0) (b := 3) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 6 false
            [(-1,[2, 7]), (1,[0, 2]), (-1,[0, 6])] ((-16810544643/125000000000))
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
            [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((-91265916119/500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb2 := (Bracket.fact (0,3,7) true) :: tb1
  have ht2 : AllHold (SFact.Holds W) tb2 :=
    List.forall_mem_cons.mpr ⟨hf1,ht1⟩
  have hf2 : SFact.Holds W (Bracket.fact (0,4,7) true) := by
    apply Bracket.fact_intro (0,4,7) true
    have hl := p.domain.abs_clearance (a := 0) (b := 4) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 4 7 false
            [(-1,[9]), (1,[0]), (1,[3, 8]), (-1,[0, 8])] ((22670755199/250000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb3 := (Bracket.fact (0,4,7) true) :: tb2
  have ht3 : AllHold (SFact.Holds W) tb3 :=
    List.forall_mem_cons.mpr ⟨hf2,ht2⟩
  have hf3 : SFact.Holds W (Bracket.fact (0,6,9) true) := by
    apply Bracket.fact_intro (0,6,9) true
    have hl := p.domain.abs_clearance (a := 0) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 6 9 false
            [(-1,[6, 13]), (1,[0, 6]), (1,[7, 12]), (-1,[0, 12])] ((4632837011/62500000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb4 := (Bracket.fact (0,6,9) true) :: tb3
  have ht4 : AllHold (SFact.Holds W) tb4 :=
    List.forall_mem_cons.mpr ⟨hf3,ht3⟩
  have hf4 : SFact.Holds W (Bracket.fact (0,7,8) false) := by
    apply Bracket.fact_intro (0,7,8) false
    have hl := p.domain.abs_clearance (a := 0) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 7 8 true
            [(1,[8, 11]), (-1,[0, 8]), (-1,[9, 10]), (1,[0, 10])] ((-98972571839/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb5 := (Bracket.fact (0,7,8) false) :: tb4
  have ht5 : AllHold (SFact.Holds W) tb5 :=
    List.forall_mem_cons.mpr ⟨hf4,ht4⟩
  have hf5 : SFact.Holds W (Bracket.fact (2,4,7) true) := by
    apply Bracket.fact_intro (2,4,7) true
    have hl := p.domain.abs_clearance (a := 2) (b := 4) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 7 false
            [(-1,[9]), (1,[1, 9]), (1,[3, 8]), (-1,[1, 3])] ((-27336642509/500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb6 := (Bracket.fact (2,4,7) true) :: tb5
  have ht6 : AllHold (SFact.Holds W) tb6 :=
    List.forall_mem_cons.mpr ⟨hf5,ht5⟩
  have hf6 : SFact.Holds W (Bracket.fact (2,1,6) false) := by
    apply Bracket.fact_intro (2,1,6) false
    have hl := p.domain.abs_clearance (a := 2) (b := 1) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 1 6 true
            [(-1,[1, 7]), (-1,[5, 6]), (1,[1, 5])] ((-4912198797/125000000000))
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
            [(-1,[1, 9]), (-1,[5, 8]), (1,[1, 5])] ((1172665889/31250000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb8 := (Bracket.fact (2,1,7) false) :: tb7
  have ht8 : AllHold (SFact.Holds W) tb8 :=
    List.forall_mem_cons.mpr ⟨hf7,ht7⟩
  have hf8 : SFact.Holds W (Bracket.fact (2,7,8) false) := by
    apply Bracket.fact_intro (2,7,8) false
    have hl := p.domain.abs_clearance (a := 2) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 7 8 true
            [(1,[8, 11]), (-1,[1, 11]), (-1,[9, 10]), (1,[1, 9])] ((-55595747301/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb9 := (Bracket.fact (2,7,8) false) :: tb8
  have ht9 : AllHold (SFact.Holds W) tb9 :=
    List.forall_mem_cons.mpr ⟨hf8,ht8⟩
  have hf9 : SFact.Holds W (Bracket.fact (5,7,8) true) := by
    apply Bracket.fact_intro (5,7,8) true
    have hl := p.domain.abs_clearance (a := 5) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 7 8 false
            [(-1,[8, 11]), (1,[8]), (1,[4, 11]), (1,[9, 10]), (-1,[4, 9]), (-1,[10])] ((12053953923/200000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb10 := (Bracket.fact (5,7,8) true) :: tb9
  have ht10 : AllHold (SFact.Holds W) tb10 :=
    List.forall_mem_cons.mpr ⟨hf9,ht9⟩
  let tb15 := (Bracket.fact (6,2,8) true) :: (Bracket.fact (6,0,8) true) :: (Bracket.fact (3,7,5) false) :: (Bracket.fact (2,7,5) false) :: (Bracket.fact (2,6,4) false) :: tb10
  have ht15 : AllHold (SFact.Holds W) tb15 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨4, .hull 5, .central false, .hull 4, false, false⟩, ⟨5, .hull 4, .central true, .hull 3, false, false⟩, ⟨5, .hull 5, .central true, .hull 3, false, false⟩, ⟨3, .hull 5, .central false, .hull 4, false, true⟩, ⟨3, .hull 6, .central false, .hull 4, false, true⟩]) ht10 (by rfl)
  have hf15 : SFact.Holds W (Bracket.fact (8,9,7) true) := by
    have hout : ¬ InTriangle (W 7) (V 6) (V 3) (V 4) := by
      intro hfar
      have hnear := hc.triangle_at_entry hP (by simp) (by change V 4 ∈ _; simp) hfar
      exact p.cap_triangle_not_two 3 hP hQ (p.interior 2).2.1
        (p.interior 3).2.2.2 (by decide) (by decide) (by decide) hnear hfar
    have h := negative_of_triangle_outside hout
      (p.actual_noncollinear 9 8 7 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (8,4,7)) (sg := true) ht15 (by decide)) (Bracket.read_sound (b := (4,9,7)) (sg := true) ht15 (by decide))
    apply Bracket.fact_intro (8,9,7) true
    change 0 < sarea (W 8) (W 9) (W 7)
    rw [sarea_swap₁₂]
    exact neg_pos.mpr h
  let tb16 := (Bracket.fact (8,9,7) true) :: tb15
  have ht16 : AllHold (SFact.Holds W) tb16 :=
    List.forall_mem_cons.mpr ⟨hf15,ht15⟩
  have hf16 : SFact.Holds W (Bracket.fact (8,9,6) false) := by
    have hout : ¬ InTriangle (W 6) (V 3) (V 6) (V 7) := by
      intro hfar
      have hnear := hc.triangle_at_exit hQ (by simp) (by change V 7 ∈ _; simp) hfar
      have hc := p.two_triangle_cost (i := 3) (j := 6) (k := 7) (by decide) (by decide) (by decide) hfar hnear
      have hcap := p.long_triangle_caps.2.2.2.2.2.2.2
      exact (hcap.trans (by norm_num : (69/100:ℝ) < 347/500)).not_ge hc
    have h := negative_of_triangle_outside hout
      (p.actual_noncollinear 8 9 6 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (9,1,6)) (sg := true) ht16 (by decide)) (Bracket.read_sound (b := (1,8,6)) (sg := true) ht16 (by decide))
    apply Bracket.fact_intro (8,9,6) false
    exact h
  let tb17 := (Bracket.fact (8,9,6) false) :: tb16
  have ht17 : AllHold (SFact.Holds W) tb17 :=
    List.forall_mem_cons.mpr ⟨hf16,ht16⟩
  have hf17 : SFact.Holds W (Bracket.fact (4,1,6) true) := by
    have hout : ¬ InTriangle (W 6) (V 7) (V 4) (V 6) := by
      intro hfar
      have hnear := hc.triangle_at_exit hQ (by simp) (by change V 7 ∈ _; simp) hfar
      exact p.cap_triangle_not_two 4 hP hQ (p.interior 2).2.1
        (p.interior 3).2.2.2 (by decide) (by decide) (by decide) hfar hnear
    have h := negative_of_triangle_outside hout
      (p.actual_noncollinear 1 4 6 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (4,9,6)) (sg := true) ht17 (by decide)) (Bracket.read_sound (b := (9,1,6)) (sg := true) ht17 (by decide))
    apply Bracket.fact_intro (4,1,6) true
    change 0 < sarea (W 4) (W 1) (W 6)
    rw [sarea_swap₁₂]
    exact neg_pos.mpr h
  let tb18 := (Bracket.fact (4,1,6) true) :: tb17
  have ht18 : AllHold (SFact.Holds W) tb18 :=
    List.forall_mem_cons.mpr ⟨hf17,ht17⟩
  let tb20 := (Bracket.fact (6,3,9) false) :: (Bracket.fact (6,2,9) false) :: tb18
  have ht20 : AllHold (SFact.Holds W) tb20 :=
    applyTrace_sound (steps := [(⟨6,0,2,8,9⟩, Bracket.fact (6,2,9) false), (⟨6,0,3,8,9⟩, Bracket.fact (6,3,9) false)]) ht18 (by decide +kernel)
  exact ht20

def seeds : List Endpoint := [⟨489, false, (84196003491/125000000000)⟩, ⟨149, false, (5448293737/10000000000)⟩, ⟨148, false, (45381925053/62500000000)⟩, ⟨145, false, (22661829293/40000000000)⟩, ⟨349, false, (16226273313/20000000000)⟩, ⟨345, false, (469467/1000000)⟩, ⟨19, false, (25893640147/62500000000)⟩, ⟨49, false, (209563183231/250000000000)⟩, ⟨14, false, (187699/250000)⟩, ⟨689, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨189, true, (279/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨169, true, (279/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨478, true, (279/1000)⟩, ⟨469, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨149, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨146, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨138, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (17338170707/40000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (82580769687/250000000000)⟩, ⟨79, true, (93/1000)⟩, ⟨69, true, (279/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨59, true, (279/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (279/1000)⟩, ⟨49, true, (347/500)⟩, ⟨46, true, (93/1000)⟩, ⟨14, true, (279/1000)⟩, ⟨45, true, (279/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : UpperPlacement a h b c e f X) (hbox : Stage0.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (4,8,9) false (84196003491/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 8 9 false
              [(-1,[10, 13]), (1,[3, 10]), (1,[13]), (1,[11, 12]), (-1,[11]), (-1,[3, 12])] ((84196003491/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,1,9) false (5448293737/10000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 1 9 false
              [(1,[13]), (1,[5, 12]), (-1,[5]), (-1,[3, 12])] ((5448293737/10000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,1,8) true (45381925053/62500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 1 8 true
              [(-1,[11]), (-1,[5, 10]), (1,[5]), (1,[3, 10])] ((45381925053/62500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,5,1) true (22661829293/40000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 5 1 true
              [(1,[4, 5]), (-1,[3, 4]), (-1,[5]), (1,[])] ((22661829293/40000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,9) true (16226273313/20000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 9 true
              [(1,[13]), (-1,[2, 13]), (-1,[3, 12]), (1,[2, 3])] ((16226273313/20000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,5) true (469467/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 5 true
              [(1,[]), (-1,[2]), (-1,[3, 4]), (1,[2, 3])] ((469467/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,1,9) false (25893640147/62500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 1 9 false
              [(1,[5, 12]), (-1,[0, 12])] ((25893640147/62500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,9) true (209563183231/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 4 9 true
              [(1,[13]), (-1,[0]), (-1,[3, 12]), (1,[0, 12])] ((209563183231/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,1) true (187699/250000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 4 1 true
              [(1,[5]), (-1,[0])] ((187699/250000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cost_seed p.domain hs (6,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (6,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,8,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,7,8) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,4,1) true (17338170707/40000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 1 false
              [(-1,[5]), (1,[2, 5]), (-1,[2, 3])] ((-17338170707/40000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,8,9) true (82580769687/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 8 9 false
              [(-1,[10, 13]), (1,[0, 10]), (1,[11, 12]), (-1,[0, 12])] ((-82580769687/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,9) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,1) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,5) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def rel : Relation := Relation.fan (0,4,9) 6
def clause : Clause := [[(1,[49]), (-1,[46]), (-1,[469]), (-1,[69])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C0

namespace C1
def rel : Relation := Relation.plucker ⟨4,0,1,6,9⟩
def clause : Clause := [[(1,[14, 469]), (-1,[46, 149]), (-1,[49, 146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.plucker ⟨9,0,4,6,7⟩
def clause : Clause := [[(-1,[49, 679]), (1,[69, 479]), (-1,[79, 469])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.six 4 1 0 6 7 9
def clause : Clause := [[(1,[67, 149]), (-1,[679, 14]), (-1,[79, 146]), (-1,[69, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.six 6 9 3 4 1 8
def clause : Clause := [[(-1,[134, 689]), (1,[148, 369]), (-1,[138, 469]), (-1,[348, 169])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.six 8 9 0 4 1 6
def clause : Clause := [[(-1,[14, 689]), (-1,[146, 89]), (1,[16, 489]), (-1,[46, 189])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.affine (0,4,1,6)
def clause : Clause := [[(1,[14]), (-1,[16]), (-1,[46]), (-1,[146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.affine (0,6,7,9)
def clause : Clause := [[(-1,[67]), (-1,[79]), (1,[69]), (-1,[679])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.affine (4,1,7,9)
def clause : Clause := [[(-1,[147]), (-1,[479]), (1,[149]), (-1,[179])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def terms : SignedPoly := [(1,[(0,3,1)]),(-1,[(0,5,1)])]
def clause : Clause := [(terms.index facts).getD []]
end C9

namespace C10
def terms : SignedPoly := [(1,[]),(-1,[(1,3,4)]),(-1,[(1,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C10

namespace C11
def rel : Relation := Relation.fan (0,4,1) 6
def clause : Clause := [[(1,[14]), (-1,[46]), (-1,[146]), (-1,[16])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.fan (0,5,1) 7
def clause : Clause := [[(1,[15]), (-1,[57]), (-1,[157]), (-1,[17])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.fan (4,5,1) 7
def clause : Clause := [[(1,[145]), (-1,[457]), (-1,[157]), (-1,[147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.plucker ⟨1,0,4,5,7⟩
def clause : Clause := [[(-1,[14, 157]), (-1,[15, 147]), (1,[17, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.affine (0,5,1,7)
def clause : Clause := [[(1,[15]), (-1,[17]), (-1,[57]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C15

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause]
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
    signed_clause hs C9.terms (by simpa [C9.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.2.2) (by decide +kernel),
    signed_clause hs C10.terms (by
      have h := p.upper_area.1
      norm_num [C10.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel true (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel true (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel true (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel true (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel true (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [7, 41, 19], ⟨69, false, (652253/1000000)⟩⟩, ⟨.polynomial 1, [42, 22, 41, 24, 9], ⟨469, true, (30131/250000)⟩⟩, ⟨.polynomial 2, [42, 12, 36, 0, 1], ⟨479, true, (116137/1000000)⟩⟩, ⟨.polynomial 3, [13, 45, 37, 26, 38, 25, 4], ⟨67, true, (55561/500000)⟩⟩, ⟨.polynomial 4, [35, 13, 32, 2, 33, 17, 6], ⟨369, true, (106687/1000000)⟩⟩, ⟨.polynomial 5, [47, 14, 28, 38, 46, 16, 5], ⟨16, true, (122651/1000000)⟩⟩, ⟨.polynomial 6, [47, 0, 29], ⟨14, true, (308651/1000000)⟩⟩, ⟨.polynomial 7, [3, 41, 17], ⟨69, true, (148561/500000)⟩⟩]
def state0 : List Endpoint := [⟨69, true, (148561/500000)⟩, ⟨14, true, (308651/1000000)⟩, ⟨16, true, (122651/1000000)⟩, ⟨369, true, (106687/1000000)⟩, ⟨67, true, (55561/500000)⟩, ⟨479, true, (116137/1000000)⟩, ⟨469, true, (30131/250000)⟩, ⟨69, false, (652253/1000000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [30, 5, 20], ⟨149, true, (302137/1000000)⟩⟩, ⟨.polynomial 9, [48], ⟨13, true, (279/1000)⟩⟩, ⟨.polynomial 10, [36], ⟨134, false, (721/1000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 6, 0,9, false⟩, [19, 34, 5, 52, 18, 47], ⟨69, false, (619067/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 6, 4,9, false⟩, [20, 35, 6, 53, 52, 3], ⟨469, true, (12339/100000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 6, 1,9, false⟩, [21, 36, 7, 54, 19, 14], ⟨169, false, (230587/500000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 4,5, false⟩, [2, 24, 48, 10, 57, 39, 38], ⟨457, true, (60471/500000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 6, 0,1, true⟩, [19, 2, 10, 45, 5, 8, 51], ⟨16, true, (74823/500000)⟩⟩]
def state1 : List Endpoint := [⟨16, true, (74823/500000)⟩, ⟨457, true, (60471/500000)⟩, ⟨169, false, (230587/500000)⟩, ⟨469, true, (12339/100000)⟩, ⟨69, false, (619067/1000000)⟩, ⟨134, false, (721/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨149, true, (302137/1000000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.barycentric ⟨(4,5,1), 7, 0,1, true⟩, [19, 33, 38, 1, 9, 55], ⟨17, true, (6029/62500)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,4, true⟩, [20, 34, 39, 2, 22, 6], ⟨347, false, (561357/1000000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 4,5, false⟩, [4, 28, 30, 32, 44, 43, 42], ⟨457, true, (32627/250000)⟩⟩, ⟨.polynomial 11, [60, 3, 42], ⟨14, true, (167823/500000)⟩⟩, ⟨.polynomial 12, [58, 3, 37], ⟨15, true, (8827/31250)⟩⟩, ⟨.polynomial 13, [2, 43, 38], ⟨145, true, (79127/250000)⟩⟩, ⟨.polynomial 14, [2, 39, 1, 44, 25], ⟨17, true, (12683/125000)⟩⟩, ⟨.polynomial 3, [33, 3, 57, 46, 15, 45, 24], ⟨67, true, (24777/200000)⟩⟩]
def state2 : List Endpoint := [⟨67, true, (24777/200000)⟩, ⟨17, true, (12683/125000)⟩, ⟨145, true, (79127/250000)⟩, ⟨15, true, (8827/31250)⟩, ⟨14, true, (167823/500000)⟩, ⟨457, true, (32627/250000)⟩, ⟨347, false, (561357/1000000)⟩, ⟨17, true, (6029/62500)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def kept3 : List Endpoint := [⟨67, true, (24777/200000)⟩, ⟨17, true, (12683/125000)⟩, ⟨145, true, (79127/250000)⟩, ⟨14, true, (167823/500000)⟩, ⟨457, true, (32627/250000)⟩, ⟨347, false, (561357/1000000)⟩, ⟨169, false, (230587/500000)⟩, ⟨149, false, (5448293737/10000000000)⟩, ⟨145, false, (22661829293/40000000000)⟩, ⟨345, false, (469467/1000000)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨478, true, (279/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨146, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨59, true, (279/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨49, true, (347/500)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked3 : references state2 [0, 1, 2, 4, 5, 6, 10, 25, 27, 29, 34, 36, 38, 39, 40, 41, 42, 44, 46, 47, 48, 49, 51, 53, 54, 56, 58, 60, 61, 62, 64, 65, 68, 69] = some kept3 := by decide +kernel

def steps3 : List Step := [⟨.polynomial 15, [29, 1, 15], ⟨15, true, (35933/125000)⟩⟩, ⟨.polynomial 7, [1, 27, 11], ⟨69, true, (61977/200000)⟩⟩, ⟨.polynomial 9, [1], ⟨13, true, (35933/125000)⟩⟩, ⟨.polynomial 10, [5], ⟨134, false, (170873/250000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 0,1, true⟩, [9, 21, 26, 28, 1, 7, 5], ⟨16, true, (6843/40000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,1, true⟩, [13, 20, 23, 9, 8, 4], ⟨17, true, (20457/200000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,4, true⟩, [14, 21, 24, 10, 15, 2], ⟨347, false, (536163/1000000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 4,5, false⟩, [13, 17, 18, 19, 9, 28, 27], ⟨457, true, (17259/125000)⟩⟩]
def state3 : List Endpoint := [⟨457, true, (17259/125000)⟩, ⟨347, false, (536163/1000000)⟩, ⟨17, true, (20457/200000)⟩, ⟨16, true, (6843/40000)⟩, ⟨134, false, (170873/250000)⟩, ⟨13, true, (35933/125000)⟩, ⟨69, true, (61977/200000)⟩, ⟨15, true, (35933/125000)⟩] ++ kept3
theorem checked3 : replayWithCorners facts clauses kept3 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.polynomial 11, [39, 3, 27], ⟨14, true, (14283/40000)⟩⟩, ⟨.polynomial 12, [38, 3, 24], ⟨15, true, (57657/200000)⟩⟩, ⟨.polynomial 13, [2, 28, 25], ⟨145, true, (40509/125000)⟩⟩, ⟨.polynomial 14, [2, 26, 1, 29, 19], ⟨17, true, (105937/1000000)⟩⟩, ⟨.polynomial 3, [22, 3, 38, 31, 10, 30, 19], ⟨67, true, (129721/1000000)⟩⟩, ⟨.polynomial 15, [42, 1, 28], ⟨15, true, (291937/1000000)⟩⟩, ⟨.polynomial 7, [1, 40, 24], ⟨69, true, (315721/1000000)⟩⟩, ⟨.polynomial 9, [1], ⟨13, true, (291937/1000000)⟩⟩]
def state4 : List Endpoint := [⟨13, true, (291937/1000000)⟩, ⟨69, true, (315721/1000000)⟩, ⟨15, true, (291937/1000000)⟩, ⟨67, true, (129721/1000000)⟩, ⟨17, true, (105937/1000000)⟩, ⟨145, true, (40509/125000)⟩, ⟨15, true, (57657/200000)⟩, ⟨14, true, (14283/40000)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def steps5 : List Step := [⟨.polynomial 10, [5], ⟨134, false, (84491/125000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 0,1, true⟩, [10, 34, 39, 41, 1, 8, 5], ⟨16, true, (568/3125)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,1, true⟩, [26, 33, 36, 10, 9, 4], ⟨17, true, (106537/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,4, true⟩, [27, 34, 37, 11, 28, 2], ⟨347, false, (265541/500000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 4,5, false⟩, [26, 30, 31, 32, 9, 41, 40], ⟨457, true, (139597/1000000)⟩⟩, ⟨.polynomial 11, [52, 3, 40], ⟨14, true, (4597/12500)⟩⟩, ⟨.polynomial 12, [51, 3, 37], ⟨15, true, (292537/1000000)⟩⟩, ⟨.polynomial 13, [2, 41, 38], ⟨145, true, (325597/1000000)⟩⟩]
def state5 : List Endpoint := [⟨145, true, (325597/1000000)⟩, ⟨15, true, (292537/1000000)⟩, ⟨14, true, (4597/12500)⟩, ⟨457, true, (139597/1000000)⟩, ⟨347, false, (265541/500000)⟩, ⟨17, true, (106537/1000000)⟩, ⟨16, true, (568/3125)⟩, ⟨134, false, (84491/125000)⟩] ++ state4
theorem checked5 : replayWithCorners facts clauses state4 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.polynomial 14, [2, 39, 1, 42, 32], ⟨17, true, (108389/1000000)⟩⟩, ⟨.polynomial 3, [35, 3, 51, 44, 10, 43, 32], ⟨67, true, (132541/1000000)⟩⟩, ⟨.polynomial 15, [55, 1, 41], ⟨15, true, (294389/1000000)⟩⟩, ⟨.polynomial 7, [1, 53, 37], ⟨69, true, (318541/1000000)⟩⟩, ⟨.polynomial 9, [1], ⟨13, true, (294389/1000000)⟩⟩, ⟨.polynomial 10, [5], ⟨134, false, (674403/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 0,1, true⟩, [10, 47, 52, 54, 1, 8, 5], ⟨16, true, (186379/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,1, true⟩, [39, 46, 49, 10, 9, 4], ⟨17, true, (108693/1000000)⟩⟩]
def state6 : List Endpoint := [⟨17, true, (108693/1000000)⟩, ⟨16, true, (186379/1000000)⟩, ⟨134, false, (674403/1000000)⟩, ⟨13, true, (294389/1000000)⟩, ⟨69, true, (318541/1000000)⟩, ⟨15, true, (294389/1000000)⟩, ⟨67, true, (132541/1000000)⟩, ⟨17, true, (108389/1000000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def kept7 : List Endpoint := [⟨17, true, (108693/1000000)⟩, ⟨16, true, (186379/1000000)⟩, ⟨134, false, (674403/1000000)⟩, ⟨69, true, (318541/1000000)⟩, ⟨145, true, (325597/1000000)⟩, ⟨457, true, (139597/1000000)⟩, ⟨169, false, (230587/500000)⟩, ⟨149, false, (5448293737/10000000000)⟩, ⟨145, false, (22661829293/40000000000)⟩, ⟨345, false, (469467/1000000)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨478, true, (279/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨146, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨59, true, (279/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨49, true, (347/500)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked7 : references state6 [0, 1, 2, 4, 8, 11, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65] = some kept7 := by decide +kernel

def steps7 : List Step := [⟨.barycentric ⟨(4,5,1), 7, 3,4, true⟩, [8, 15, 18, 5, 9, 2], ⟨347, false, (265029/500000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 4,5, false⟩, [7, 11, 12, 13, 5, 22, 21], ⟨457, true, (27981/200000)⟩⟩, ⟨.polynomial 11, [33, 3, 21], ⟨14, true, (372379/1000000)⟩⟩, ⟨.polynomial 12, [32, 3, 18], ⟨15, true, (294693/1000000)⟩⟩, ⟨.polynomial 13, [2, 22, 19], ⟨145, true, (65181/200000)⟩⟩, ⟨.polynomial 14, [2, 20, 1, 23, 13], ⟨17, true, (109501/1000000)⟩⟩, ⟨.polynomial 3, [16, 3, 32, 25, 9, 24, 13], ⟨67, true, (133811/1000000)⟩⟩, ⟨.polynomial 15, [36, 1, 22], ⟨15, true, (295501/1000000)⟩⟩]
def state7 : List Endpoint := [⟨15, true, (295501/1000000)⟩, ⟨67, true, (133811/1000000)⟩, ⟨17, true, (109501/1000000)⟩, ⟨145, true, (65181/200000)⟩, ⟨15, true, (294693/1000000)⟩, ⟨14, true, (372379/1000000)⟩, ⟨457, true, (27981/200000)⟩, ⟨347, false, (265029/500000)⟩] ++ kept7
theorem checked7 : replayWithCorners facts clauses kept7 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.polynomial 7, [1, 34, 18], ⟨69, true, (319811/1000000)⟩⟩, ⟨.polynomial 9, [1], ⟨13, true, (295501/1000000)⟩⟩, ⟨.polynomial 10, [5], ⟨134, false, (134819/200000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 0,1, true⟩, [10, 28, 33, 35, 1, 8, 5], ⟨16, true, (188257/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,1, true⟩, [20, 27, 30, 10, 9, 4], ⟨17, true, (54817/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,4, true⟩, [21, 28, 31, 11, 22, 2], ⟨347, false, (529851/1000000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 4,5, false⟩, [20, 24, 25, 26, 9, 35, 34], ⟨457, true, (139967/1000000)⟩⟩, ⟨.polynomial 11, [46, 3, 34], ⟨14, true, (374257/1000000)⟩⟩]
def state8 : List Endpoint := [⟨14, true, (374257/1000000)⟩, ⟨457, true, (139967/1000000)⟩, ⟨347, false, (529851/1000000)⟩, ⟨17, true, (54817/500000)⟩, ⟨16, true, (188257/1000000)⟩, ⟨134, false, (134819/200000)⟩, ⟨13, true, (295501/1000000)⟩, ⟨69, true, (319811/1000000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def steps9 : List Step := [⟨.polynomial 12, [45, 3, 31], ⟨15, true, (147817/500000)⟩⟩, ⟨.polynomial 13, [2, 35, 32], ⟨145, true, (325967/1000000)⟩⟩, ⟨.polynomial 14, [2, 33, 1, 36, 26], ⟨17, true, (27491/250000)⟩⟩, ⟨.polynomial 3, [29, 3, 45, 38, 10, 37, 26], ⟨67, true, (134349/1000000)⟩⟩, ⟨.polynomial 15, [49, 1, 35], ⟨15, true, (73991/250000)⟩⟩, ⟨.polynomial 7, [1, 47, 31], ⟨69, true, (320349/1000000)⟩⟩, ⟨.polynomial 9, [1], ⟨13, true, (73991/250000)⟩⟩, ⟨.polynomial 10, [5], ⟨134, false, (674033/1000000)⟩⟩]
def state9 : List Endpoint := [⟨134, false, (674033/1000000)⟩, ⟨13, true, (73991/250000)⟩, ⟨69, true, (320349/1000000)⟩, ⟨15, true, (73991/250000)⟩, ⟨67, true, (134349/1000000)⟩, ⟨17, true, (27491/250000)⟩, ⟨145, true, (325967/1000000)⟩, ⟨15, true, (147817/500000)⟩] ++ state8
theorem checked9 : replayWithCorners facts clauses state8 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.barycentric ⟨(3,4,7), 6, 0,1, true⟩, [10, 41, 46, 48, 1, 8, 5], ⟨16, true, (188999/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,1, true⟩, [33, 40, 43, 10, 9, 4], ⟨17, true, (55009/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,4, true⟩, [34, 41, 44, 11, 35, 2], ⟨347, false, (529809/1000000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 4,5, false⟩, [33, 37, 38, 39, 9, 48, 47], ⟨457, true, (139979/1000000)⟩⟩, ⟨.polynomial 11, [59, 3, 47], ⟨14, true, (374999/1000000)⟩⟩, ⟨.polynomial 12, [58, 3, 44], ⟨15, true, (148009/500000)⟩⟩, ⟨.polynomial 13, [2, 48, 45], ⟨145, true, (325979/1000000)⟩⟩, ⟨.polynomial 14, [2, 46, 1, 49, 39], ⟨17, true, (110149/1000000)⟩⟩]
def state10 : List Endpoint := [⟨17, true, (110149/1000000)⟩, ⟨145, true, (325979/1000000)⟩, ⟨15, true, (148009/500000)⟩, ⟨14, true, (374999/1000000)⟩, ⟨457, true, (139979/1000000)⟩, ⟨347, false, (529809/1000000)⟩, ⟨17, true, (55009/500000)⟩, ⟨16, true, (188999/1000000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def kept11 : List Endpoint := [⟨17, true, (110149/1000000)⟩, ⟨145, true, (325979/1000000)⟩, ⟨14, true, (374999/1000000)⟩, ⟨457, true, (139979/1000000)⟩, ⟨347, false, (529809/1000000)⟩, ⟨69, true, (320349/1000000)⟩, ⟨169, false, (230587/500000)⟩, ⟨149, false, (5448293737/10000000000)⟩, ⟨145, false, (22661829293/40000000000)⟩, ⟨345, false, (469467/1000000)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨478, true, (279/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨146, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨59, true, (279/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨49, true, (347/500)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked11 : references state10 [0, 1, 3, 4, 5, 10, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65] = some kept11 := by decide +kernel

def steps11 : List Step := [⟨.polynomial 3, [10, 2, 26, 19, 5, 18, 7], ⟨67, true, (134567/1000000)⟩⟩, ⟨.polynomial 15, [30, 1, 16], ⟨15, true, (296149/1000000)⟩⟩, ⟨.polynomial 7, [1, 28, 12], ⟨69, true, (320567/1000000)⟩⟩, ⟨.polynomial 9, [1], ⟨13, true, (296149/1000000)⟩⟩, ⟨.polynomial 10, [5], ⟨134, false, (674021/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 0,1, true⟩, [9, 22, 27, 29, 1, 7, 5], ⟨16, true, (23661/125000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,1, true⟩, [14, 21, 24, 9, 8, 4], ⟨17, true, (11017/100000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,4, true⟩, [15, 22, 25, 10, 16, 2], ⟨347, false, (529801/1000000)⟩⟩]
def state11 : List Endpoint := [⟨347, false, (529801/1000000)⟩, ⟨17, true, (11017/100000)⟩, ⟨16, true, (23661/125000)⟩, ⟨134, false, (674021/1000000)⟩, ⟨13, true, (296149/1000000)⟩, ⟨69, true, (320567/1000000)⟩, ⟨15, true, (296149/1000000)⟩, ⟨67, true, (134567/1000000)⟩] ++ kept11
theorem checked11 : replayWithCorners facts clauses kept11 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.barycentric ⟨(1,6,9), 7, 4,5, false⟩, [14, 18, 19, 20, 9, 29, 28], ⟨457, true, (69991/500000)⟩⟩, ⟨.polynomial 11, [40, 3, 28], ⟨14, true, (46911/125000)⟩⟩, ⟨.polynomial 12, [39, 3, 25], ⟨15, true, (29617/100000)⟩⟩, ⟨.polynomial 13, [2, 29, 26], ⟨145, true, (162991/500000)⟩⟩, ⟨.polynomial 14, [2, 27, 1, 30, 20], ⟨17, true, (110221/1000000)⟩⟩, ⟨.polynomial 3, [23, 3, 39, 32, 10, 31, 20], ⟨67, true, (67327/500000)⟩⟩, ⟨.polynomial 15, [43, 1, 29], ⟨15, true, (296221/1000000)⟩⟩, ⟨.polynomial 7, [1, 41, 25], ⟨69, true, (160327/500000)⟩⟩]
def state12 : List Endpoint := [⟨69, true, (160327/500000)⟩, ⟨15, true, (296221/1000000)⟩, ⟨67, true, (67327/500000)⟩, ⟨17, true, (110221/1000000)⟩, ⟨145, true, (162991/500000)⟩, ⟨15, true, (29617/100000)⟩, ⟨14, true, (46911/125000)⟩, ⟨457, true, (69991/500000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.polynomial 9, [1], ⟨13, true, (296221/1000000)⟩⟩, ⟨.polynomial 10, [5], ⟨134, false, (337009/500000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 0,1, true⟩, [10, 35, 40, 42, 1, 8, 5], ⟨16, true, (947/5000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,1, true⟩, [27, 34, 37, 10, 9, 4], ⟨17, true, (11023/100000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,4, true⟩, [28, 35, 38, 11, 29, 2], ⟨347, false, (529799/1000000)⟩⟩, ⟨.polynomial 11, [52, 2, 40], ⟨14, true, (1877/5000)⟩⟩, ⟨.polynomial 12, [51, 2, 37], ⟨15, true, (29623/100000)⟩⟩, ⟨.polynomial 14, [1, 38, 0, 41, 31], ⟨17, true, (110249/1000000)⟩⟩]
def state13 : List Endpoint := [⟨17, true, (110249/1000000)⟩, ⟨15, true, (29623/100000)⟩, ⟨14, true, (1877/5000)⟩, ⟨347, false, (529799/1000000)⟩, ⟨17, true, (11023/100000)⟩, ⟨16, true, (947/5000)⟩, ⟨134, false, (337009/500000)⟩, ⟨13, true, (296221/1000000)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def kept14 : List Endpoint := [⟨17, true, (110249/1000000)⟩, ⟨14, true, (1877/5000)⟩, ⟨347, false, (529799/1000000)⟩, ⟨134, false, (337009/500000)⟩, ⟨69, true, (160327/500000)⟩, ⟨149, false, (5448293737/10000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨478, true, (279/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨146, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨59, true, (279/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨49, true, (347/500)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked14 : references state13 [0, 2, 3, 6, 8, 31, 34, 37, 38, 39, 40, 41, 42, 43, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57] = some kept14 := by decide +kernel

def steps14 : List Step := [⟨.polynomial 3, [6, 1, 18, 13, 4, 12, 5], ⟨67, true, (4209/31250)⟩⟩, ⟨.polynomial 15, [22, 1, 10], ⟨15, true, (296249/1000000)⟩⟩, ⟨.polynomial 7, [1, 20, 8], ⟨69, true, (20043/62500)⟩⟩, ⟨.polynomial 9, [1], ⟨13, true, (296249/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 0,1, true⟩, [6, 15, 18, 20, 0, 5, 4], ⟨16, true, (189443/1000000)⟩⟩, ⟨.polynomial 11, [28, 0, 18], ⟨14, true, (375443/1000000)⟩⟩, ⟨.polynomial 3, [12, 0, 24, 19, 3, 18, 11], ⟨67, true, (134701/1000000)⟩⟩, ⟨.polynomial 7, [0, 25, 13], ⟨69, true, (320701/1000000)⟩⟩]
def state14 : List Endpoint := [⟨69, true, (320701/1000000)⟩, ⟨67, true, (134701/1000000)⟩, ⟨14, true, (375443/1000000)⟩, ⟨16, true, (189443/1000000)⟩, ⟨13, true, (296249/1000000)⟩, ⟨69, true, (20043/62500)⟩, ⟨15, true, (296249/1000000)⟩, ⟨67, true, (4209/31250)⟩] ++ kept14
theorem checked14 : replayWithCorners facts clauses kept14 steps14 = some state14 := by
  decide +kernel

def factor0 : Polynomial := [(-1,[0, 1]), (1,[0, 2]), ((-93/1000),[])]
def factor1 : Polynomial := [(1,[13]), (-1,[0]), (-1,[3, 12]), (1,[0, 12]), ((-347/500),[])]
def factor2 : Polynomial := [(1,[5]), (-1,[0]), ((-375443/1000000),[])]
def factor3 : Polynomial := [(1,[4, 13]), (-1,[0, 4]), (-1,[12]), (1,[0, 12]), ((-279/1000),[])]
def factor4 : Polynomial := [(1,[2, 11]), (-1,[1, 11]), ((-93/1000),[])]
def factor5 : Polynomial := [(-1,[11]), (1,[2, 11]), (1,[3, 10]), (-1,[2, 3]), ((-93/1000),[])]
def factor6 : Polynomial := [(-1,[5]), (1,[2, 5]), (-1,[2, 3]), ((337009/500000),[])]
def factor7 : Polynomial := [(1,[8, 11]), (-1,[3, 8]), (-1,[11]), (-1,[9, 10]), (1,[9]), (1,[3, 10]), ((-279/1000),[])]
def factor8 : Polynomial := [(-1,[8, 13]), (1,[8]), (1,[4, 13]), (1,[9, 12]), (-1,[4, 9]), (-1,[12]), ((-93/1000),[])]
def factor9 : Polynomial := [(1,[9]), (1,[5, 8]), (-1,[5]), (-1,[3, 8]), ((-93/1000),[])]
def factor10 : Polynomial := [(1,[7]), (-1,[0]), (-1,[3, 6]), (1,[0, 6]), ((-93/1000),[])]
def factor11 : Polynomial := [(1,[8, 13]), (-1,[0, 8]), (-1,[9, 12]), (1,[0, 12]), ((-93/1000),[])]
def factor12 : Polynomial := [(1,[6, 13]), (-1,[0, 6]), (-1,[7, 12]), (1,[0, 12]), ((-320701/1000000),[])]
def factor13 : Polynomial := [(-1,[7]), (-1,[5, 6]), (1,[5]), (1,[3, 6]), ((-93/1000),[])]
def factor14 : Polynomial := [(1,[0, 2]), (-1,[0, 1]), ((-93/1000),[])]
def factor15 : Polynomial := [(1,[3]), (-1,[11]), (-1,[2, 3]), (1,[2, 11]), ((-93/1000),[])]
def factor16 : Polynomial := [(1,[3]), (-1,[11]), (-1,[3, 4]), (1,[4, 11]), ((-93/1000),[])]
def factor17 : Polynomial := [(1,[4]), (-1,[12]), (-1,[4, 5]), (1,[5, 12]), ((-93/1000),[])]
def factor18 : Polynomial := [(1,[5, 12]), (-1,[0, 12]), ((-93/1000),[])]
def factor19 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor20 : Polynomial := [(1,[3]),(-1,[3,1]),(-93/250,[])]
namespace CoordinateRelation21
def rel : Relation := Relation.quad (0,5,9,1) [7] false
end CoordinateRelation21
def factor21 : Polynomial := [(1,[4, 13]), (-1,[0, 4]), (-1,[12]), (1,[5, 12]), ((-449/1000),[])]
namespace CoordinateRelation22
def rel : Relation := Relation.quad (4,5,1,6) [7] false
end CoordinateRelation22
def factor22 : Polynomial := [(1,[4, 5]), (-1,[3, 4]), ((551/1000),[]), (-1,[7]), (-1,[5, 6]), (1,[3, 6])]
namespace CoordinateRelation23
def rel : Relation := Relation.quad (4,5,1,8) [6, 7] false
end CoordinateRelation23
def factor23 : Polynomial := [(1,[4, 5]), (-1,[3, 4]), ((32/125),[]), (-1,[11]), (-1,[5, 10]), (1,[3, 10])]
namespace CoordinateRelation24
def terms : SignedPoly := [(1,[(0,3,1)]),(-1,[(0,5,1)])]
end CoordinateRelation24
def factor24 : Polynomial := [(1,[2, 5]), (-1,[0, 2]), (-1,[4, 5]), (1,[0, 4])]
def factor25 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor26 : Polynomial := [(1,[5, 12]), (-1,[0, 12]), ((-93/1000),[])]
def factor27 : Polynomial := [(1,[4, 13]), (1,[5, 12]), (-1,[4, 5]), (-1,[12]), ((-93/1000),[])]
def factor28 : Polynomial := [(1,[2]),(-1,[4])]
def factor29 : Polynomial := [(1,[2, 11]), (-1,[1, 11]), ((-93/1000),[])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13, factor14, factor15, factor16, factor17, factor18, factor19, factor20, factor21, factor22, factor23, factor24, factor25, factor26, factor27, factor28, factor29]
theorem coordinateFactors_hold (p : UpperPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state14, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
  · have he := hb (⟨23, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,3) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,3)) at he
    rw [← hsg] at he
    unfold factor0
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨49, true, (347/500)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,9) true hs (by decide) (by decide +kernel)
    change (((347/500):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,9)) at he
    rw [← hsg] at he
    unfold factor1
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨14, true, (375443/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,1) true hs (by decide) (by decide +kernel)
    change (((375443/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,1)) at he
    rw [← hsg] at he
    unfold factor2
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨59, true, (279/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,5,9) true hs (by decide) (by decide +kernel)
    change (((279/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,5,9)) at he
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
  · have he := hb (⟨348, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,8) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,8)) at he
    rw [← hsg] at he
    unfold factor5
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨134, false, (337009/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,1) true hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (3,4,1)) ≤ (((337009/500000):ℚ):ℝ) at he
    rw [← hsg] at he
    unfold factor6
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨478, true, (279/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,7,8) true hs (by decide) (by decide +kernel)
    change (((279/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,7,8)) at he
    rw [← hsg] at he
    unfold factor7
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨579, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,7,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,7,9)) at he
    rw [← hsg] at he
    unfold factor8
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨147, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,7) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,7)) at he
    rw [← hsg] at he
    unfold factor9
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨46, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,6)) at he
    rw [← hsg] at he
    unfold factor10
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨79, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,7,9) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,7,9)) at he
    rw [← hsg] at he
    unfold factor11
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨69, true, (320701/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,6,9) true hs (by decide) (by decide +kernel)
    change (((320701/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,6,9)) at he
    rw [← hsg] at he
    unfold factor12
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨146, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,6)) at he
    rw [← hsg] at he
    unfold factor13
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.projected_budgets.2.t2
    unfold factor14
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t4
    unfold factor15
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t5
    unfold factor16
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t7
    unfold factor17
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t8
    unfold factor18
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t1
    unfold factor19
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.simple_cap_costs.1
    unfold factor20
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    nlinarith only [he]
  · have hr := quad_cost_clause p.domain hs (0,5,9,1) [7] false (by decide +kernel)
    change Clause.Holds (areaVars W) [(CoordinateRelation21.rel.index facts true).getD []] at hr
    have hel : (CoordinateRelation21.rel.index facts true).getD [] = (CoordinateRelation21.rel.terms.index facts).getD [] := by decide +kernel
    rw [hel] at hr
    have hrel := nonneg_of_index_clause (p := CoordinateRelation21.rel.terms) hs (by decide +kernel) hr
    unfold factor21
    norm_num [CoordinateRelation21.rel,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]
  · have hr := quad_cost_clause p.domain hs (4,5,1,6) [7] false (by decide +kernel)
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
  · have hr := quad_cost_clause p.domain hs (4,5,1,8) [6, 7] false (by decide +kernel)
    change Clause.Holds (areaVars W) [(CoordinateRelation23.rel.index facts true).getD []] at hr
    have hel : (CoordinateRelation23.rel.index facts true).getD [] = (CoordinateRelation23.rel.terms.index facts).getD [] := by decide +kernel
    rw [hel] at hr
    have hrel := nonneg_of_index_clause (p := CoordinateRelation23.rel.terms) hs (by decide +kernel) hr
    unfold factor23
    norm_num [CoordinateRelation23.rel,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]
  · have hr := signed_clause hs CoordinateRelation24.terms (by simpa [CoordinateRelation24.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.2.2) (by decide +kernel)
    have hrel := nonneg_of_index_clause (p := CoordinateRelation24.terms) hs (by decide +kernel) hr
    unfold factor24
    norm_num [CoordinateRelation24.terms,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]
  · have he := hb (⟨12, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,1) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,1)) at he
    rw [← hsg] at he
    unfold factor25
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨19, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,9)) at he
    rw [← hsg] at he
    unfold factor26
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨159, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,1,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,1,9)) at he
    rw [← hsg] at he
    unfold factor27
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.2.2
    unfold factor28
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.projected_budgets.2.t3
    unfold factor29
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]

def terminalBox : Box := [((31267/250000),(723/2500)), ((124019/1000000),(546037/1000000)), ((53091/100000),(867571/1000000)), ((212333/500000),(12927/15625)), ((53091/100000),(867571/1000000)), ((500511/1000000),(437467/500000)), ((79313/200000),(220/251)), ((336863/1000000),(47691/62500)), ((83003/500000),(622099/1000000)), ((546327/1000000),(218733/250000)), ((357089/500000),1), ((31267/250000),(409307/1000000)), ((124019/1000000),(137183/250000)), ((856223/1000000),1)]

def box0 : Box := [((124623/1000000),(144617/500000)), ((30967/250000),(548627/1000000)), ((530533/1000000),(870117/1000000)), ((424593/1000000),(84061/100000)), ((530533/1000000),(870117/1000000)), ((250033/500000),(437691/500000)), ((96263/250000),(220/251)), ((166407/500000),(96129/125000)), ((517/3125),(624903/1000000)), ((135781/250000),(175089/200000)), ((355383/500000),1), ((124623/1000000),(419277/1000000)), ((30967/250000),(275699/500000)), ((855779/1000000),1)]
def cutGroup0 : List Cut := [⟨0,0,true,(124623/1000000)⟩, ⟨0,1,false,(548627/1000000)⟩, ⟨1,0,false,(144617/500000)⟩, ⟨1,13,true,(855779/1000000)⟩, ⟨2,5,true,(250033/500000)⟩, ⟨3,12,false,(275699/500000)⟩, ⟨4,11,true,(124623/1000000)⟩, ⟨5,10,true,(355383/500000)⟩]
theorem cutCheck0 : refineBox coordinateFactors Stage0.terminalBox cutGroup0 = some box0 := by
  decide +kernel

def box1 : Box := [((124623/1000000),(144617/500000)), ((30967/250000),(548627/1000000)), ((530533/1000000),(870117/1000000)), ((424593/1000000),(206987/250000)), ((530533/1000000),(870117/1000000)), ((250033/500000),(437691/500000)), ((395861/1000000),(220/251)), ((333127/1000000),(152721/200000)), ((165873/1000000),(311423/500000)), ((546057/1000000),(875377/1000000)), ((355383/500000),1), ((124623/1000000),(419277/1000000)), ((30967/250000),(275699/500000)), ((855779/1000000),1)]
def cutGroup1 : List Cut := [⟨6,3,false,(206987/250000)⟩, ⟨7,8,false,(311423/500000)⟩, ⟨8,9,false,(875377/1000000)⟩, ⟨9,9,true,(546057/1000000)⟩, ⟨10,7,true,(333127/1000000)⟩, ⟨11,8,true,(165873/1000000)⟩, ⟨12,6,true,(395861/1000000)⟩, ⟨13,7,false,(152721/200000)⟩]
theorem cutCheck1 : refineBox coordinateFactors box0 cutGroup1 = some box1 := by
  decide +kernel

def box2 : Box := [((124623/1000000),(144617/500000)), ((6197/50000),(548579/1000000)), ((530533/1000000),(867771/1000000)), ((106157/250000),(206987/250000)), ((265311/500000),(867771/1000000)), ((250033/500000),(109373/125000)), ((395861/1000000),(220/251)), ((333127/1000000),(152721/200000)), ((165873/1000000),(311423/500000)), ((546057/1000000),(875377/1000000)), ((355383/500000),1), ((124623/1000000),(419277/1000000)), ((6197/50000),(275699/500000)), ((855779/1000000),1)]
def cutGroup2 : List Cut := [⟨14,1,false,(548579/1000000)⟩, ⟨15,2,false,(867771/1000000)⟩, ⟨16,4,false,(867771/1000000)⟩, ⟨17,5,false,(109373/125000)⟩, ⟨18,12,true,(6197/50000)⟩, ⟨19,1,true,(6197/50000)⟩, ⟨20,3,true,(106157/250000)⟩, ⟨21,4,true,(265311/500000)⟩]
theorem cutCheck2 : refineBox coordinateFactors box1 cutGroup2 = some box2 := by
  decide +kernel

def box3 : Box := [((31257/250000),(144609/500000)), ((124007/1000000),(546233/1000000)), ((265311/500000),(867771/1000000)), ((106157/250000),(206987/250000)), ((265311/500000),(867771/1000000)), ((250033/500000),(109373/125000)), ((395861/1000000),(220/251)), ((333127/1000000),(95441/125000)), ((165873/1000000),(311423/500000)), ((546057/1000000),(875377/1000000)), ((355383/500000),1), ((124623/1000000),(409901/1000000)), ((6197/50000),(275699/500000)), ((5351/6250),1)]
def cutGroup3 : List Cut := [⟨22,7,false,(95441/125000)⟩, ⟨23,11,false,(409901/1000000)⟩, ⟨24,2,true,(265311/500000)⟩, ⟨0,0,true,(31257/250000)⟩, ⟨0,1,false,(546233/1000000)⟩, ⟨25,1,true,(124007/1000000)⟩, ⟨1,0,false,(144609/500000)⟩, ⟨1,13,true,(5351/6250)⟩]
theorem cutCheck3 : refineBox coordinateFactors box2 cutGroup3 = some box3 := by
  decide +kernel

def box4 : Box := [((31257/250000),(144609/500000)), ((124007/1000000),(546233/1000000)), ((265311/500000),(867693/1000000)), ((106157/250000),(165507/200000)), ((265311/500000),(867771/1000000)), ((500471/1000000),(874961/1000000)), ((395861/1000000),(220/251)), ((333127/1000000),(95441/125000)), ((165873/1000000),(311423/500000)), ((546057/1000000),(875377/1000000)), ((356917/500000),1), ((125039/1000000),(409901/1000000)), ((124007/1000000),(68613/125000)), ((5351/6250),1)]
def cutGroup4 : List Cut := [⟨2,5,true,(500471/1000000)⟩, ⟨3,12,false,(68613/125000)⟩, ⟨26,12,true,(124007/1000000)⟩, ⟨4,11,true,(125039/1000000)⟩, ⟨5,2,false,(867693/1000000)⟩, ⟨5,10,true,(356917/500000)⟩, ⟨6,3,false,(165507/200000)⟩, ⟨27,5,false,(874961/1000000)⟩]
theorem cutCheck4 : refineBox coordinateFactors box3 cutGroup4 = some box4 := by
  decide +kernel

def box5 : Box := [((31257/250000),(144609/500000)), ((124007/1000000),(546233/1000000)), ((265311/500000),(867693/1000000)), ((106157/250000),(165507/200000)), ((265311/500000),(867693/1000000)), ((500471/1000000),(874961/1000000)), ((99129/250000),(220/251)), ((336627/1000000),(190789/250000)), ((16599/100000),(311167/500000)), ((546271/1000000),(874961/1000000)), ((356917/500000),1), ((125039/1000000),(409901/1000000)), ((124007/1000000),(68613/125000)), ((5351/6250),1)]
def cutGroup5 : List Cut := [⟨7,8,false,(311167/500000)⟩, ⟨8,9,false,(874961/1000000)⟩, ⟨9,9,true,(546271/1000000)⟩, ⟨10,7,true,(336627/1000000)⟩, ⟨11,8,true,(16599/100000)⟩, ⟨12,6,true,(99129/250000)⟩, ⟨13,7,false,(190789/250000)⟩, ⟨28,4,false,(867693/1000000)⟩]
theorem cutCheck5 : refineBox coordinateFactors box4 cutGroup5 = some box5 := by
  decide +kernel

def box6 : Box := [((31263/250000),(144609/500000)), ((124019/1000000),(546137/1000000)), ((265311/500000),(867613/1000000)), ((106157/250000),(165507/200000)), ((265311/500000),(867613/1000000)), ((500471/1000000),(437467/500000)), ((99129/250000),(220/251)), ((336627/1000000),(190789/250000)), ((16599/100000),(311167/500000)), ((546271/1000000),(874961/1000000)), ((356917/500000),1), ((31263/250000),(409901/1000000)), ((124019/1000000),(68613/125000)), ((5351/6250),1)]
def cutGroup6 : List Cut := [⟨14,0,true,(31263/250000)⟩, ⟨14,1,false,(546137/1000000)⟩, ⟨29,11,true,(31263/250000)⟩, ⟨15,2,false,(867613/1000000)⟩, ⟨16,4,false,(867613/1000000)⟩, ⟨17,5,false,(437467/500000)⟩, ⟨18,12,true,(124019/1000000)⟩, ⟨19,1,true,(124019/1000000)⟩]
theorem cutCheck6 : refineBox coordinateFactors box5 cutGroup6 = some box6 := by
  decide +kernel

def box7 : Box := [((31267/250000),(723/2500)), ((124019/1000000),(546057/1000000)), ((5309/10000),(867613/1000000)), ((212333/500000),(165507/200000)), ((5309/10000),(867613/1000000)), ((500471/1000000),(437467/500000)), ((99129/250000),(220/251)), ((336627/1000000),(9539/12500)), ((16599/100000),(311167/500000)), ((546271/1000000),(874961/1000000)), ((356917/500000),1), ((31263/250000),(204713/500000)), ((124019/1000000),(68613/125000)), ((5351/6250),1)]
def cutGroup7 : List Cut := [⟨20,3,true,(212333/500000)⟩, ⟨21,4,true,(5309/10000)⟩, ⟨22,7,false,(9539/12500)⟩, ⟨23,11,false,(204713/500000)⟩, ⟨24,2,true,(5309/10000)⟩, ⟨0,0,true,(31267/250000)⟩, ⟨0,1,false,(546057/1000000)⟩, ⟨1,0,false,(723/2500)⟩]
theorem cutCheck7 : refineBox coordinateFactors box6 cutGroup7 = some box7 := by
  decide +kernel

def box8 : Box := [((31267/250000),(723/2500)), ((124019/1000000),(546057/1000000)), ((5309/10000),(867613/1000000)), ((212333/500000),(12927/15625)), ((5309/10000),(867613/1000000)), ((500511/1000000),(437467/500000)), ((99129/250000),(220/251)), ((336627/1000000),(9539/12500)), ((16599/100000),(622099/1000000)), ((546271/1000000),(218733/250000)), ((357089/500000),1), ((31267/250000),(204713/500000)), ((124019/1000000),(137183/250000)), ((856223/1000000),1)]
def cutGroup8 : List Cut := [⟨1,13,true,(856223/1000000)⟩, ⟨2,5,true,(500511/1000000)⟩, ⟨3,12,false,(137183/250000)⟩, ⟨4,11,true,(31267/250000)⟩, ⟨5,10,true,(357089/500000)⟩, ⟨6,3,false,(12927/15625)⟩, ⟨7,8,false,(622099/1000000)⟩, ⟨8,9,false,(218733/250000)⟩]
theorem cutCheck8 : refineBox coordinateFactors box7 cutGroup8 = some box8 := by
  decide +kernel

def box9 : Box := [((31267/250000),(723/2500)), ((124019/1000000),(546037/1000000)), ((5309/10000),(867571/1000000)), ((212333/500000),(12927/15625)), ((5309/10000),(867571/1000000)), ((500511/1000000),(437467/500000)), ((79313/200000),(220/251)), ((336863/1000000),(47691/62500)), ((83003/500000),(622099/1000000)), ((546327/1000000),(218733/250000)), ((357089/500000),1), ((31267/250000),(204713/500000)), ((124019/1000000),(137183/250000)), ((856223/1000000),1)]
def cutGroup9 : List Cut := [⟨9,9,true,(546327/1000000)⟩, ⟨10,7,true,(336863/1000000)⟩, ⟨11,8,true,(83003/500000)⟩, ⟨12,6,true,(79313/200000)⟩, ⟨13,7,false,(47691/62500)⟩, ⟨14,1,false,(546037/1000000)⟩, ⟨15,2,false,(867571/1000000)⟩, ⟨16,4,false,(867571/1000000)⟩]
theorem cutCheck9 : refineBox coordinateFactors box8 cutGroup9 = some box9 := by
  decide +kernel

def cutGroup10 : List Cut := [⟨21,4,true,(53091/100000)⟩, ⟨23,11,false,(409307/1000000)⟩, ⟨24,2,true,(53091/100000)⟩]
theorem cutCheck10 : refineBox coordinateFactors box9 cutGroup10 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : UpperPlacement a h b c e f X) (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state14, e.Holds (areaVars W)) :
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

theorem phaseOne_box (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 3 6)
    (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds true (Bracket.eval W (0,5,7)))
    (hAEP : OrientHolds true (Bracket.eval W (0,4,6)))
    (hAQS : OrientHolds true (Bracket.eval W (0,7,9))) : terminalBox.Holds (coords a h b c e f X) := by
  have hs := signs_hold p hc hbox hEHQ hAFP hAFQ hAEP hAQS
  have hx := p.domain.area_vars
  have hr := clauses_hold p hs
  have hb := seeds_hold p hbox hs
  have hstate0 := replayWithCorners_sound hs hx hr hb checked0
  have hstate1 := replayWithCorners_sound hs hx hr hstate0 checked1
  have hstate2 := replayWithCorners_sound hs hx hr hstate1 checked2
  have hkept3 := retain_endpoints hstate2 retainChecked3
  have hstate3 := replayWithCorners_sound hs hx hr hkept3 checked3
  have hstate4 := replayWithCorners_sound hs hx hr hstate3 checked4
  have hstate5 := replayWithCorners_sound hs hx hr hstate4 checked5
  have hstate6 := replayWithCorners_sound hs hx hr hstate5 checked6
  have hkept7 := retain_endpoints hstate6 retainChecked7
  have hstate7 := replayWithCorners_sound hs hx hr hkept7 checked7
  have hstate8 := replayWithCorners_sound hs hx hr hstate7 checked8
  have hstate9 := replayWithCorners_sound hs hx hr hstate8 checked9
  have hstate10 := replayWithCorners_sound hs hx hr hstate9 checked10
  have hkept11 := retain_endpoints hstate10 retainChecked11
  have hstate11 := replayWithCorners_sound hs hx hr hkept11 checked11
  have hstate12 := replayWithCorners_sound hs hx hr hstate11 checked12
  have hstate13 := replayWithCorners_sound hs hx hr hstate12 checked13
  have hkept14 := retain_endpoints hstate13 retainChecked14
  have hstate14 := replayWithCorners_sound hs hx hr hkept14 checked14
  exact coordinate_bounds p hbox hs hstate14


end Stage1

theorem bounds_hold (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 3 6)
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds true (Bracket.eval W (0,5,7)))
    (hAEP : OrientHolds true (Bracket.eval W (0,4,6)))
    (hAQS : OrientHolds true (Bracket.eval W (0,7,9))) : Stage1.terminalBox.Holds (coords a h b c e f X) := by
  have hbox := Stage0.phaseOne_box p hc hEHQ hAFP hAFQ hAEP hAQS
  exact Stage1.phaseOne_box p hc hbox hEHQ hAFP hAFQ hAEP hAQS

end Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.RE_SH.BoundsRmmppp
