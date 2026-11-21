module

public import Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.CRFS
public import Heilbronn.Ten.SixBoundary.OppositeCaps.SignGeometry
public import Heilbronn.Ten.SixBoundary.OppositeCaps.ExtremeSigns
public import Heilbronn.Ten.SixBoundary.OppositeCaps.LineOrder
public import Heilbronn.Ten.SixBoundary.OppositeCaps.ScalarModel
public import Heilbronn.Ten.SixBoundary.OppositeCaps.SpreadFactors
public import Heilbronn.Ten.SixBoundary.OppositeCaps.Separation
public import Heilbronn.Ten.SixBoundary.OppositeCaps.CaseTree
public import Heilbronn.Ten.OneCorner.CentralPairThreeCaps.PhysicalTerminal

/-! The scalar contradiction of the CR/FS route BoundsRpmmpp. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.CR_FS.BoundsRpmmpp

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

open UpperSigns.CR_FS (base)

namespace Stage0

def facts : List SFact := [Bracket.fact (0,7,9) true, Bracket.fact (6,9,4) false, Bracket.fact (6,9,0) true, Bracket.fact (7,8,1) false, Bracket.fact (7,8,2) false, Bracket.fact (7,8,0) false, Bracket.fact (6,8,2) false, Bracket.fact (6,8,0) false, Bracket.fact (7,2,4) true, Bracket.fact (7,2,1) false, Bracket.fact (7,2,9) false, Bracket.fact (3,7,5) false, Bracket.fact (6,2,1) false, Bracket.fact (6,2,9) false, Bracket.fact (7,0,4) true, Bracket.fact (7,0,3) true, Bracket.fact (6,0,3) true, Bracket.fact (2,7,5) false, Bracket.fact (2,6,4) false, Bracket.fact (4,1,6) true, Bracket.fact (4,1,7) false, Bracket.fact (0,5,6) false, Bracket.fact (0,5,7) true, Bracket.fact (0,4,6) true] ++ base

theorem signs_hold (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 2 5)
    (hEHP : OrientHolds true (Bracket.eval W (4,1,6)))
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds true (Bracket.eval W (0,5,7)))
    (hAEP : OrientHolds true (Bracket.eval W (0,4,6))) : AllHold (SFact.Holds W) facts := by
  have hP := p.upper_in_radial_octagon 0 p.upperP
  have hQ := p.upper_in_radial_octagon 1 p.upperQ
  let tb0 := Bracket.fact (4,1,6) true :: Bracket.fact (4,1,7) false :: Bracket.fact (0,5,6) false :: Bracket.fact (0,5,7) true :: Bracket.fact (0,4,6) true :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,6) true hEHP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) false hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) false hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,7) true hAFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,6) true hAEP, base_holds p hc⟩⟩⟩⟩⟩
  let tb8 := (Bracket.fact (3,7,5) false) :: (Bracket.fact (6,2,1) false) :: (Bracket.fact (6,2,9) false) :: (Bracket.fact (7,0,4) true) :: (Bracket.fact (7,0,3) true) :: (Bracket.fact (6,0,3) true) :: (Bracket.fact (2,7,5) false) :: (Bracket.fact (2,6,4) false) :: tb0
  have ht8 : AllHold (SFact.Holds W) tb8 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨4, .hull 5, .central false, .hull 4, false, false⟩, ⟨5, .hull 4, .central true, .hull 3, false, false⟩, ⟨2, .hull 6, .central false, .hull 5, false, true⟩, ⟨2, .hull 6, .central true, .hull 5, false, true⟩, ⟨4, .hull 4, .central true, .hull 3, false, true⟩, ⟨6, .central false, .hull 3, .hull 4, false, false⟩, ⟨7, .central false, .hull 2, .hull 3, false, false⟩, ⟨5, .hull 5, .central true, .hull 4, false, false⟩]) ht0 (by rfl)
  let tb16 := (Bracket.fact (7,8,1) false) :: (Bracket.fact (7,8,2) false) :: (Bracket.fact (7,8,0) false) :: (Bracket.fact (6,8,2) false) :: (Bracket.fact (6,8,0) false) :: (Bracket.fact (7,2,4) true) :: (Bracket.fact (7,2,1) false) :: (Bracket.fact (7,2,9) false) :: tb8
  have ht16 : AllHold (SFact.Holds W) tb16 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨6, .central true, .hull 3, .hull 4, false, false⟩, ⟨7, .central true, .hull 2, .hull 3, false, false⟩, ⟨4, .hull 5, .central true, .hull 3, false, true⟩, ⟨0, .central false, .hull 3, .hull 4, false, false⟩, ⟨1, .central false, .hull 2, .hull 3, false, false⟩, ⟨0, .central true, .hull 3, .hull 4, false, false⟩, ⟨1, .central true, .hull 2, .hull 3, false, false⟩, ⟨7, .central true, .hull 4, .hull 5, false, false⟩]) ht8 (by rfl)
  let tb18 := (Bracket.fact (6,9,4) false) :: (Bracket.fact (6,9,0) true) :: tb16
  have ht18 : AllHold (SFact.Holds W) tb18 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨0, .hull 6, .central false, .hull 5, false, true⟩, ⟨4, .central false, .hull 2, .hull 3, false, false⟩]) ht16 (by rfl)
  have hf18 : SFact.Holds W (Bracket.fact (0,7,9) true) := by
    have h : 0 < sarea (W 0) (W 7) (W 9) := by
      by_contra! hn
      have htrial : 0 ≤ sarea (W 7) (W 0) (W 9) := by
        rw [sarea_swap₁₂]
        exact neg_nonneg.mpr hn
      have hp : 0 < sarea (W 7) (W 0) (W 7) := (hc.both_side_pos hP hQ (F := W 7) (G := W 0) (vertexTest_sound (i := 7) (j := 0) (k := 3) ht18 (by decide)) (vertexTest_sound (i := 7) (j := 0) (k := 8) ht18 (by decide)) (vertexTest_sound (i := 7) (j := 0) (k := 5) ht18 (by decide)) (htrial) (Or.inl (Or.inl (Bracket.read_sound (b := (7,0,3)) (sg := true) ht18 (by decide))))).2
      rw [sarea_self₁₃] at hp
      exact (lt_irrefl _ hp).elim
    apply Bracket.fact_intro (0,7,9) true
    exact h
  let tb19 := (Bracket.fact (0,7,9) true) :: tb18
  have ht19 : AllHold (SFact.Holds W) tb19 :=
    List.forall_mem_cons.mpr ⟨hf18,ht18⟩
  exact ht19

def seeds : List Endpoint := [⟨145, false, (31657/55000)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨345, false, (31657/55000)⟩, ⟨259, false, (189/251)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨234, false, (41580/63001)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (2908323117/3465055000)⟩, ⟨47, false, (2480368117/3465055000)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨38, false, (31657/55000)⟩, ⟨25, false, (69/100)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨469, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨146, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨378, true, (279/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨359, true, (279/1000)⟩, ⟨135, true, (23343/55000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨279, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨125, true, (279/1000)⟩, ⟨124, true, (23343/55000)⟩, ⟨238, true, (93/1000)⟩, ⟨123, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨59, true, (279/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨15, true, (279/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨14, true, (279/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨35, true, (23343/55000)⟩, ⟨34, true, (190743992899/759275000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : UpperPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  have hbox := p.coarseBox_holds (p.upper_in_radial_octagon 0 p.upperP) (p.upper_in_radial_octagon 1 p.upperQ)
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (4,5,1) true (31657/55000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 4 5 1 true
              [(1,[4, 5]), (-1,[3, 4]), (-1,[5]), (1,[])] ((31657/55000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,9) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 3 5 9 true
              [(1,[4, 13]), (-1,[2, 13]), (-1,[12]), (1,[2])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,1) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 3 5 1 true
              [(1,[4, 5]), (-1,[2, 5]), (1,[2])] ((220/251))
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
    cap_seed hs (2,5,9) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 2 5 9 true
              [(1,[4, 13]), (-1,[1, 13]), (-1,[12]), (1,[1])] ((189/251))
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
    cap_seed hs (0,1,8) false (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 0 1 8 false
              [(1,[5, 10]), (-1,[0, 10])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,8) false (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 0 5 8 false
              [(-1,[4, 11]), (1,[0, 4]), (1,[10]), (-1,[0, 10])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,1) true (41580/63001) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 0 5 1 true
              [(1,[4, 5]), (-1,[0, 4])] ((41580/63001))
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
    cap_seed hs (0,4,7) true (2480368117/3465055000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 0 4 7 true
              [(1,[9]), (-1,[0]), (-1,[3, 8]), (1,[0, 8])] ((2480368117/3465055000))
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
    cap_seed hs (0,2,5) true (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.2.2.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cost_seed p.domain hs (6,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (6,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,7,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,5,1) true (23343/55000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 3 5 1 false
              [(-1,[4, 5]), (1,[2, 5]), (-1,[2])] ((-23343/55000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,4,1) true (23343/55000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 3 4 1 false
              [(-1,[5]), (1,[2, 5]), (-1,[2, 3])] ((-23343/55000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    cost_seed p.domain hs (2,3,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,1) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
def rel : Relation := Relation.fan (0,5,1) 7
def clause : Clause := [[(1,[15]), (-1,[57]), (-1,[157]), (-1,[17])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C0

namespace C1
def rel : Relation := Relation.plucker ⟨0,2,3,5,1⟩
def clause : Clause := [[(-1,[23, 15]), (1,[25, 13]), (-1,[12, 35])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.plucker ⟨4,3,5,1,8⟩
def clause : Clause := [[(1,[345, 148]), (-1,[134, 458]), (-1,[348, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.plucker ⟨5,0,3,1,7⟩
def clause : Clause := [[(-1,[35, 157]), (1,[15, 357]), (-1,[57, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨1,2,4,5,7⟩
def clause : Clause := [[(-1,[124, 157]), (-1,[125, 147]), (1,[127, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.six 2 1 0 3 5 9
def clause : Clause := [[(-1,[35, 129]), (-1,[359, 12]), (-1,[59, 123]), (1,[39, 125])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.six 6 7 0 3 5 9
def clause : Clause := [[(-1,[35, 679]), (1,[359, 67]), (-1,[59, 367]), (-1,[39, 567])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.six 6 9 0 3 5 1
def clause : Clause := [[(-1,[35, 169]), (1,[135, 69]), (-1,[15, 369]), (-1,[13, 569])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.affine (0,4,6,9)
def clause : Clause := [[(-1,[46]), (-1,[69]), (1,[49]), (-1,[469])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.supportPent (3,0,1,9,5) false
def clause : Clause := [(rel.index facts true).getD []]
end C9

namespace C10
def terms : SignedPoly := [(1,[(0,3,1)]),(-1,[(0,5,1)])]
def clause : Clause := [(terms.index facts).getD []]
end C10

namespace C11
def terms : SignedPoly := [(1,[]),(-1,[(1,3,4)]),(-1,[(1,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C11

namespace C12
def rel : Relation := Relation.fan (0,4,1) 6
def clause : Clause := [[(1,[14]), (-1,[46]), (-1,[146]), (-1,[16])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.fan (0,4,9) 6
def clause : Clause := [[(1,[49]), (-1,[46]), (-1,[469]), (-1,[69])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.fan (3,7,8) 6
def clause : Clause := [[(1,[378]), (-1,[367]), (-1,[678]), (-1,[368])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.plucker ⟨1,0,3,5,9⟩
def clause : Clause := [[(-1,[13, 159]), (1,[15, 139]), (-1,[19, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.six 0 4 3 6 7 9
def clause : Clause := [[(-1,[367, 49]), (-1,[679, 34]), (-1,[379, 46]), (1,[369, 47])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.six 5 1 3 6 7 9
def clause : Clause := [[(-1,[367, 159]), (-1,[679, 135]), (1,[379, 156]), (-1,[369, 157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.six 6 7 0 3 4 1
def clause : Clause := [[(-1,[34, 167]), (1,[134, 67]), (-1,[14, 367]), (-1,[13, 467])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.plucker ⟨1,0,4,7,9⟩
def clause : Clause := [[(-1,[14, 179]), (1,[17, 149]), (-1,[19, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.six 5 7 0 3 4 1
def clause : Clause := [[(-1,[34, 157]), (-1,[134, 57]), (1,[14, 357]), (-1,[13, 457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.plucker ⟨3,0,2,7,8⟩
def clause : Clause := [[(-1,[23, 378]), (-1,[37, 238]), (1,[38, 237])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.plucker ⟨4,0,3,1,8⟩
def clause : Clause := [[(-1,[34, 148]), (-1,[14, 348]), (1,[48, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.six 3 7 0 4 6 8
def clause : Clause := [[(-1,[46, 378]), (-1,[468, 37]), (1,[68, 347]), (-1,[48, 367])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.six 7 9 0 3 5 1
def clause : Clause := [[(-1,[35, 179]), (1,[135, 79]), (-1,[15, 379]), (-1,[13, 579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.affine (0,5,7,9)
def clause : Clause := [[(-1,[57]), (-1,[79]), (1,[59]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C25

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause]
theorem clauses_hold (p : UpperPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel true (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel false (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel false (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel false (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel true (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel true (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel false (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel false (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel false (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (3,0,1,9,5) false (by decide +kernel) (by decide +kernel),
    signed_clause hs C10.terms (by simpa [C10.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.2.2) (by decide +kernel),
    signed_clause hs C11.terms (by
      have h := p.upper_area.1
      norm_num [C11.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel true (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel true (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel false (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel false (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel false (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel true (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel false (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel false (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel true (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel true (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel false (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel true (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel false (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel false (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [9, 56, 25], ⟨17, false, (47399/100000)⟩⟩, ⟨.polynomial 1, [66, 59, 65, 63, 16], ⟨13, true, (11851/125000)⟩⟩, ⟨.polynomial 2, [46, 34, 44, 37, 5], ⟨148, true, (22731/200000)⟩⟩, ⟨.polynomial 3, [65, 28, 59, 44, 12], ⟨357, true, (11961/100000)⟩⟩, ⟨.polynomial 4, [53, 29, 52, 34, 4], ⟨127, true, (22731/200000)⟩⟩, ⟨.polynomial 5, [67, 51, 45, 69, 60, 56, 10], ⟨39, true, (54427/500000)⟩⟩, ⟨.polynomial 6, [68, 22, 61, 45, 0, 29, 7], ⟨67, true, (50161/500000)⟩⟩, ⟨.polynomial 7, [69, 26, 65, 45, 5, 29, 9], ⟨69, true, (52407/500000)⟩⟩]
def state0 : List Endpoint := [⟨69, true, (52407/500000)⟩, ⟨67, true, (50161/500000)⟩, ⟨39, true, (54427/500000)⟩, ⟨127, true, (22731/200000)⟩, ⟨357, true, (11961/100000)⟩, ⟨148, true, (22731/200000)⟩, ⟨13, true, (11851/125000)⟩, ⟨17, false, (47399/100000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [67, 0, 34], ⟨49, true, (145407/500000)⟩⟩, ⟨.polynomial 9, [71, 10], ⟨39, true, (112021/1000000)⟩⟩, ⟨.polynomial 10, [68], ⟨13, true, (279/1000)⟩⟩, ⟨.polynomial 11, [46], ⟨134, false, (721/1000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 5,1, true⟩, [25, 46, 69, 71, 21, 12], ⟨156, false, (279829/500000)⟩⟩, ⟨.barycentric ⟨(0,4,7), 6, 3,8, false⟩, [24, 41, 6, 72, 74, 55, 50], ⟨368, true, (23433/200000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 0,8, true⟩, [23, 39, 68, 70, 22, 21], ⟨78, false, (735583/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 3,4, true⟩, [20, 40, 10, 62, 21, 18, 3], ⟨347, false, (694549/1000000)⟩⟩]
def state1 : List Endpoint := [⟨347, false, (694549/1000000)⟩, ⟨78, false, (735583/1000000)⟩, ⟨368, true, (23433/200000)⟩, ⟨156, false, (279829/500000)⟩, ⟨134, false, (721/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨39, true, (112021/1000000)⟩, ⟨49, true, (145407/500000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.barycentric ⟨(2,5,9), 7, 0,1, true⟩, [20, 37, 61, 63, 80, 74, 69], ⟨17, true, (28993/250000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 0,1, true⟩, [1, 45, 56, 60, 6, 77, 0], ⟨16, true, (15963/100000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 0,9, true⟩, [2, 46, 57, 61, 8, 9, 70], ⟨69, true, (61017/500000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 0,1, true⟩, [20, 40, 55, 15, 8, 77, 72], ⟨17, true, (2171/15625)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,4, true⟩, [20, 45, 50, 53, 33, 32], ⟨47, false, (621147/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,4, true⟩, [21, 46, 51, 54, 24, 9], ⟨347, false, (36313/62500)⟩⟩, ⟨.polynomial 12, [81, 4, 53], ⟨14, true, (34563/100000)⟩⟩, ⟨.polynomial 13, [82, 4, 49], ⟨49, true, (154017/500000)⟩⟩]
def state2 : List Endpoint := [⟨49, true, (154017/500000)⟩, ⟨14, true, (34563/100000)⟩, ⟨347, false, (36313/62500)⟩, ⟨47, false, (621147/1000000)⟩, ⟨17, true, (2171/15625)⟩, ⟨69, true, (61017/500000)⟩, ⟨16, true, (15963/100000)⟩, ⟨17, true, (28993/250000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def kept3 : List Endpoint := [⟨49, true, (154017/500000)⟩, ⟨14, true, (34563/100000)⟩, ⟨347, false, (36313/62500)⟩, ⟨47, false, (621147/1000000)⟩, ⟨17, true, (2171/15625)⟩, ⟨78, false, (735583/1000000)⟩, ⟨368, true, (23433/200000)⟩, ⟨156, false, (279829/500000)⟩, ⟨134, false, (721/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨357, true, (11961/100000)⟩, ⟨148, true, (22731/200000)⟩, ⟨17, false, (47399/100000)⟩, ⟨145, false, (31657/55000)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (2908323117/3465055000)⟩, ⟨14, false, (189/251)⟩, ⟨38, false, (31657/55000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨469, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨146, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨135, true, (23343/55000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨35, true, (23343/55000)⟩, ⟨34, true, (190743992899/759275000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked3 : references state2 [0, 1, 2, 3, 4, 9, 10, 11, 12, 13, 20, 21, 23, 24, 25, 26, 33, 34, 36, 38, 40, 41, 42, 43, 44, 45, 46, 48, 49, 50, 51, 52, 53, 54, 55, 57, 60, 63, 65, 66, 67, 68, 74, 77, 80, 83, 85, 86, 87, 89] = some kept3 := by decide +kernel

def steps3 : List Step := [⟨.polynomial 0, [44, 4, 28], ⟨15, true, (20309/62500)⟩⟩, ⟨.polynomial 14, [38, 7, 22], ⟨378, true, (60633/200000)⟩⟩, ⟨.polynomial 15, [11, 29, 45, 40, 18], ⟨139, true, (99119/1000000)⟩⟩, ⟨.polynomial 16, [40, 3, 23, 51, 39, 48, 6], ⟨369, true, (97657/1000000)⟩⟩, ⟨.polynomial 17, [41, 31, 24, 42, 0, 32, 11], ⟨379, true, (1597/15625)⟩⟩, ⟨.polynomial 18, [53, 29, 6, 42, 14, 36, 13], ⟨67, true, (112973/1000000)⟩⟩, ⟨.polynomial 7, [53, 29, 5, 2, 15, 32, 21], ⟨69, true, (85023/500000)⟩⟩, ⟨.polynomial 8, [52, 0, 36], ⟨49, true, (178023/500000)⟩⟩]
def state3 : List Endpoint := [⟨49, true, (178023/500000)⟩, ⟨69, true, (85023/500000)⟩, ⟨67, true, (112973/1000000)⟩, ⟨379, true, (1597/15625)⟩, ⟨369, true, (97657/1000000)⟩, ⟨139, true, (99119/1000000)⟩, ⟨378, true, (60633/200000)⟩, ⟨15, true, (20309/62500)⟩] ++ kept3
theorem checked3 : replayWithCorners facts clauses kept3 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.polynomial 10, [7], ⟨13, true, (20309/62500)⟩⟩, ⟨.barycentric ⟨(0,4,7), 6, 3,8, false⟩, [12, 40, 3, 54, 55, 48, 7], ⟨368, true, (62233/500000)⟩⟩, ⟨.barycentric ⟨(0,4,9), 6, 5,1, true⟩, [27, 39, 3, 55, 26, 23, 37], ⟨156, false, (17483/31250)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 0,1, true⟩, [13, 42, 48, 51, 2, 12, 15], ⟨16, true, (201799/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 1,9, true⟩, [14, 43, 49, 52, 9, 44, 34], ⟨169, true, (93979/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 0,1, true⟩, [27, 38, 8, 23, 4, 12, 56], ⟨17, true, (15313/100000)⟩⟩, ⟨.polynomial 12, [59, 2, 48], ⟨14, true, (387799/1000000)⟩⟩, ⟨.polynomial 0, [59, 1, 43], ⟨15, true, (33913/100000)⟩⟩]
def state4 : List Endpoint := [⟨15, true, (33913/100000)⟩, ⟨14, true, (387799/1000000)⟩, ⟨17, true, (15313/100000)⟩, ⟨169, true, (93979/1000000)⟩, ⟨16, true, (201799/1000000)⟩, ⟨156, false, (17483/31250)⟩, ⟨368, true, (62233/500000)⟩, ⟨13, true, (20309/62500)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def steps5 : List Step := [⟨.polynomial 14, [53, 6, 37], ⟨378, true, (155233/500000)⟩⟩, ⟨.polynomial 15, [8, 44, 60, 55, 33], ⟨139, true, (105593/1000000)⟩⟩, ⟨.polynomial 19, [3, 40, 61, 51, 30], ⟨149, true, (18867/200000)⟩⟩, ⟨.polynomial 16, [56, 11, 39, 67, 14, 64, 22], ⟨369, true, (6639/62500)⟩⟩, ⟨.polynomial 17, [57, 47, 40, 58, 0, 48, 9], ⟨379, true, (103669/1000000)⟩⟩, ⟨.polynomial 20, [69, 49, 62, 65, 12, 56, 39], ⟨357, true, (123579/1000000)⟩⟩, ⟨.polynomial 18, [70, 46, 7, 59, 13, 53, 30], ⟨67, true, (124339/1000000)⟩⟩, ⟨.polynomial 7, [70, 10, 7, 3, 14, 49, 38], ⟨69, true, (4751/25000)⟩⟩]
def state5 : List Endpoint := [⟨69, true, (4751/25000)⟩, ⟨67, true, (124339/1000000)⟩, ⟨357, true, (123579/1000000)⟩, ⟨379, true, (103669/1000000)⟩, ⟨369, true, (6639/62500)⟩, ⟨149, true, (18867/200000)⟩, ⟨139, true, (105593/1000000)⟩, ⟨378, true, (155233/500000)⟩] ++ state4
theorem checked5 : replayWithCorners facts clauses state4 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.polynomial 8, [69, 0, 53], ⟨49, true, (9401/25000)⟩⟩, ⟨.polynomial 10, [9], ⟨13, true, (33913/100000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 6, 5,1, true⟩, [44, 60, 14, 71, 42, 39], ⟨156, false, (111171/200000)⟩⟩, ⟨.barycentric ⟨(0,4,7), 6, 3,8, false⟩, [30, 58, 4, 72, 73, 66, 10], ⟨368, true, (125559/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 0,1, true⟩, [30, 59, 65, 68, 2, 13, 14], ⟨16, true, (44093/200000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 1,9, true⟩, [31, 60, 66, 69, 11, 10, 51], ⟨169, true, (95229/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 0,1, true⟩, [44, 55, 9, 8, 4, 14, 73], ⟨17, true, (31457/200000)⟩⟩, ⟨.polynomial 12, [76, 2, 65], ⟨14, true, (81293/200000)⟩⟩]
def state6 : List Endpoint := [⟨14, true, (81293/200000)⟩, ⟨17, true, (31457/200000)⟩, ⟨169, true, (95229/1000000)⟩, ⟨16, true, (44093/200000)⟩, ⟨368, true, (125559/1000000)⟩, ⟨156, false, (111171/200000)⟩, ⟨13, true, (33913/100000)⟩, ⟨49, true, (9401/25000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def kept7 : List Endpoint := [⟨14, true, (81293/200000)⟩, ⟨17, true, (31457/200000)⟩, ⟨169, true, (95229/1000000)⟩, ⟨16, true, (44093/200000)⟩, ⟨368, true, (125559/1000000)⟩, ⟨156, false, (111171/200000)⟩, ⟨13, true, (33913/100000)⟩, ⟨49, true, (9401/25000)⟩, ⟨379, true, (103669/1000000)⟩, ⟨347, false, (36313/62500)⟩, ⟨47, false, (621147/1000000)⟩, ⟨78, false, (735583/1000000)⟩, ⟨134, false, (721/1000)⟩, ⟨148, true, (22731/200000)⟩, ⟨17, false, (47399/100000)⟩, ⟨145, false, (31657/55000)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨38, false, (31657/55000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨469, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨146, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨135, true, (23343/55000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨35, true, (23343/55000)⟩, ⟨34, true, (190743992899/759275000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked7 : references state6 [0, 1, 2, 3, 4, 5, 6, 7, 11, 34, 35, 37, 40, 43, 44, 45, 46, 47, 48, 50, 51, 52, 53, 54, 56, 57, 58, 59, 60, 61, 62, 63, 65, 66, 67, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81] = some kept7 := by decide +kernel

def steps7 : List Step := [⟨.polynomial 0, [42, 1, 28], ⟨15, true, (68657/200000)⟩⟩, ⟨.polynomial 14, [36, 5, 23], ⟨378, true, (311559/1000000)⟩⟩, ⟨.polynomial 15, [8, 29, 43, 38, 20], ⟨139, true, (13449/125000)⟩⟩, ⟨.polynomial 19, [3, 26, 44, 35, 17], ⟨149, true, (48999/500000)⟩⟩, ⟨.polynomial 16, [39, 11, 25, 50, 12, 47, 14], ⟨369, true, (27359/250000)⟩⟩, ⟨.polynomial 17, [40, 32, 26, 41, 0, 33, 10], ⟨379, true, (52439/500000)⟩⟩, ⟨.polynomial 20, [52, 34, 45, 48, 12, 40, 25], ⟨357, true, (125331/1000000)⟩⟩, ⟨.polynomial 18, [53, 31, 7, 42, 13, 38, 19], ⟨67, true, (2009/15625)⟩⟩]
def state7 : List Endpoint := [⟨67, true, (2009/15625)⟩, ⟨357, true, (125331/1000000)⟩, ⟨379, true, (52439/500000)⟩, ⟨369, true, (27359/250000)⟩, ⟨149, true, (48999/500000)⟩, ⟨139, true, (13449/125000)⟩, ⟨378, true, (311559/1000000)⟩, ⟨15, true, (68657/200000)⟩] ++ kept7
theorem checked7 : replayWithCorners facts clauses kept7 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.polynomial 7, [53, 10, 7, 3, 14, 34, 25], ⟨69, true, (196923/1000000)⟩⟩, ⟨.polynomial 8, [52, 0, 38], ⟨49, true, (382923/1000000)⟩⟩, ⟨.polynomial 10, [9], ⟨13, true, (68657/200000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 6, 5,1, true⟩, [30, 44, 14, 54, 29, 26], ⟨156, false, (553763/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,7), 6, 3,8, false⟩, [22, 43, 4, 55, 56, 49, 10], ⟨368, true, (125723/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 0,1, true⟩, [22, 44, 48, 51, 2, 13, 14], ⟨16, true, (113471/500000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 1,9, true⟩, [23, 45, 49, 52, 11, 10, 37], ⟨169, true, (19227/200000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 0,1, true⟩, [31, 40, 9, 8, 4, 14, 56], ⟨17, true, (39693/250000)⟩⟩]
def state8 : List Endpoint := [⟨17, true, (39693/250000)⟩, ⟨169, true, (19227/200000)⟩, ⟨16, true, (113471/500000)⟩, ⟨368, true, (125723/1000000)⟩, ⟨156, false, (553763/1000000)⟩, ⟨13, true, (68657/200000)⟩, ⟨49, true, (382923/1000000)⟩, ⟨69, true, (196923/1000000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def steps9 : List Step := [⟨.polynomial 12, [59, 2, 49], ⟨14, true, (206471/500000)⟩⟩, ⟨.polynomial 0, [59, 1, 45], ⟨15, true, (86193/250000)⟩⟩, ⟨.polynomial 14, [53, 5, 40], ⟨378, true, (311723/1000000)⟩⟩, ⟨.polynomial 15, [8, 46, 60, 55, 37], ⟨139, true, (54089/500000)⟩⟩, ⟨.polynomial 19, [3, 43, 61, 52, 34], ⟨149, true, (99269/1000000)⟩⟩, ⟨.polynomial 16, [56, 11, 42, 67, 15, 64, 31], ⟨369, true, (13831/125000)⟩⟩, ⟨.polynomial 17, [57, 49, 43, 58, 0, 50, 10], ⟨379, true, (52739/500000)⟩⟩, ⟨.polynomial 20, [69, 51, 62, 65, 12, 57, 42], ⟨357, true, (31461/250000)⟩⟩]
def state9 : List Endpoint := [⟨357, true, (31461/250000)⟩, ⟨379, true, (52739/500000)⟩, ⟨369, true, (13831/125000)⟩, ⟨149, true, (99269/1000000)⟩, ⟨139, true, (54089/500000)⟩, ⟨378, true, (311723/1000000)⟩, ⟨15, true, (86193/250000)⟩, ⟨14, true, (206471/500000)⟩] ++ state8
theorem checked9 : replayWithCorners facts clauses state8 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.polynomial 18, [70, 48, 7, 59, 13, 55, 36], ⟨67, true, (129947/1000000)⟩⟩, ⟨.polynomial 7, [70, 10, 7, 3, 14, 51, 42], ⟨69, true, (99673/500000)⟩⟩, ⟨.polynomial 8, [69, 0, 55], ⟨49, true, (192673/500000)⟩⟩, ⟨.polynomial 10, [9], ⟨13, true, (86193/250000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 6, 5,1, true⟩, [47, 61, 14, 71, 46, 43], ⟨156, false, (553037/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,7), 6, 3,8, false⟩, [39, 60, 4, 72, 73, 66, 10], ⟨368, true, (125747/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 0,1, true⟩, [39, 61, 65, 68, 2, 13, 14], ⟨16, true, (57307/250000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 1,9, true⟩, [40, 62, 66, 69, 11, 10, 54], ⟨169, true, (6027/62500)⟩⟩]
def state10 : List Endpoint := [⟨169, true, (6027/62500)⟩, ⟨16, true, (57307/250000)⟩, ⟨368, true, (125747/1000000)⟩, ⟨156, false, (553037/1000000)⟩, ⟨13, true, (86193/250000)⟩, ⟨49, true, (192673/500000)⟩, ⟨69, true, (99673/500000)⟩, ⟨67, true, (129947/1000000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def kept11 : List Endpoint := [⟨169, true, (6027/62500)⟩, ⟨16, true, (57307/250000)⟩, ⟨368, true, (125747/1000000)⟩, ⟨156, false, (553037/1000000)⟩, ⟨13, true, (86193/250000)⟩, ⟨49, true, (192673/500000)⟩, ⟨357, true, (31461/250000)⟩, ⟨379, true, (52739/500000)⟩, ⟨15, true, (86193/250000)⟩, ⟨347, false, (36313/62500)⟩, ⟨47, false, (621147/1000000)⟩, ⟨78, false, (735583/1000000)⟩, ⟨134, false, (721/1000)⟩, ⟨148, true, (22731/200000)⟩, ⟨17, false, (47399/100000)⟩, ⟨145, false, (31657/55000)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨38, false, (31657/55000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨469, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨146, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨135, true, (23343/55000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨35, true, (23343/55000)⟩, ⟨34, true, (190743992899/759275000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked11 : references state10 [0, 1, 2, 3, 4, 5, 8, 9, 14, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79] = some kept11 := by decide +kernel

def steps11 : List Step := [⟨.barycentric ⟨(3,5,9), 7, 0,1, true⟩, [16, 25, 7, 6, 4, 8, 41], ⟨17, true, (159363/1000000)⟩⟩, ⟨.polynomial 12, [44, 2, 34], ⟨14, true, (103807/250000)⟩⟩, ⟨.polynomial 0, [44, 1, 30], ⟨15, true, (345363/1000000)⟩⟩, ⟨.polynomial 14, [38, 5, 25], ⟨378, true, (311747/1000000)⟩⟩, ⟨.polynomial 15, [8, 31, 45, 40, 22], ⟨139, true, (108387/1000000)⟩⟩, ⟨.polynomial 19, [3, 28, 46, 37, 19], ⟨149, true, (99717/1000000)⟩⟩, ⟨.polynomial 16, [41, 11, 27, 52, 13, 49, 16], ⟨369, true, (1111/10000)⟩⟩, ⟨.polynomial 17, [42, 34, 28, 43, 0, 35, 10], ⟨379, true, (105693/1000000)⟩⟩]
def state11 : List Endpoint := [⟨379, true, (105693/1000000)⟩, ⟨369, true, (1111/10000)⟩, ⟨149, true, (99717/1000000)⟩, ⟨139, true, (108387/1000000)⟩, ⟨378, true, (311747/1000000)⟩, ⟨15, true, (345363/1000000)⟩, ⟨14, true, (103807/250000)⟩, ⟨17, true, (159363/1000000)⟩] ++ kept11
theorem checked11 : replayWithCorners facts clauses kept11 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.polynomial 20, [54, 36, 47, 50, 12, 42, 27], ⟨357, true, (31507/250000)⟩⟩, ⟨.polynomial 18, [55, 33, 7, 44, 13, 40, 21], ⟨67, true, (65217/500000)⟩⟩, ⟨.polynomial 7, [55, 10, 7, 3, 14, 36, 27], ⟨69, true, (25027/125000)⟩⟩, ⟨.polynomial 8, [54, 0, 40], ⟨49, true, (48277/125000)⟩⟩, ⟨.polynomial 10, [9], ⟨13, true, (345363/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 6, 5,1, true⟩, [32, 46, 14, 56, 31, 28], ⟨156, false, (27639/50000)⟩⟩, ⟨.barycentric ⟨(0,4,7), 6, 3,8, false⟩, [24, 45, 4, 57, 58, 51, 10], ⟨368, true, (125751/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 0,1, true⟩, [24, 46, 50, 53, 2, 13, 14], ⟨16, true, (23009/100000)⟩⟩]
def state12 : List Endpoint := [⟨16, true, (23009/100000)⟩, ⟨368, true, (125751/1000000)⟩, ⟨156, false, (27639/50000)⟩, ⟨13, true, (345363/1000000)⟩, ⟨49, true, (48277/125000)⟩, ⟨69, true, (25027/125000)⟩, ⟨67, true, (65217/500000)⟩, ⟨357, true, (31507/250000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.barycentric ⟨(3,4,7), 6, 1,9, true⟩, [25, 47, 51, 54, 11, 10, 39], ⟨169, true, (48269/500000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 0,1, true⟩, [33, 42, 9, 8, 4, 14, 58], ⟨17, true, (159591/1000000)⟩⟩, ⟨.polynomial 12, [61, 2, 51], ⟨14, true, (41609/100000)⟩⟩, ⟨.polynomial 0, [61, 1, 47], ⟨15, true, (345591/1000000)⟩⟩, ⟨.polynomial 14, [55, 5, 42], ⟨378, true, (311751/1000000)⟩⟩, ⟨.polynomial 15, [8, 48, 62, 57, 39], ⟨139, true, (10847/100000)⟩⟩, ⟨.polynomial 19, [3, 45, 63, 54, 36], ⟨149, true, (49943/500000)⟩⟩, ⟨.polynomial 16, [58, 11, 44, 69, 15, 66, 33], ⟨369, true, (111263/1000000)⟩⟩]
def state13 : List Endpoint := [⟨369, true, (111263/1000000)⟩, ⟨149, true, (49943/500000)⟩, ⟨139, true, (10847/100000)⟩, ⟨378, true, (311751/1000000)⟩, ⟨15, true, (345591/1000000)⟩, ⟨14, true, (41609/100000)⟩, ⟨17, true, (159591/1000000)⟩, ⟨169, true, (48269/500000)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def steps14 : List Step := [⟨.polynomial 17, [59, 51, 45, 60, 0, 52, 10], ⟨379, true, (105769/1000000)⟩⟩, ⟨.polynomial 20, [71, 53, 64, 67, 12, 59, 44], ⟨357, true, (126101/1000000)⟩⟩, ⟨.polynomial 18, [72, 50, 7, 61, 13, 57, 38], ⟨67, true, (130621/1000000)⟩⟩, ⟨.polynomial 7, [72, 10, 7, 3, 14, 53, 44], ⟨69, true, (200549/1000000)⟩⟩, ⟨.polynomial 8, [71, 0, 57], ⟨49, true, (386549/1000000)⟩⟩, ⟨.polynomial 10, [9], ⟨13, true, (345591/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 6, 5,1, true⟩, [49, 63, 14, 73, 48, 45], ⟨156, false, (138171/250000)⟩⟩, ⟨.barycentric ⟨(0,4,7), 6, 3,8, false⟩, [41, 62, 4, 74, 75, 68, 10], ⟨368, true, (15719/125000)⟩⟩]
def state14 : List Endpoint := [⟨368, true, (15719/125000)⟩, ⟨156, false, (138171/250000)⟩, ⟨13, true, (345591/1000000)⟩, ⟨49, true, (386549/1000000)⟩, ⟨69, true, (200549/1000000)⟩, ⟨67, true, (130621/1000000)⟩, ⟨357, true, (126101/1000000)⟩, ⟨379, true, (105769/1000000)⟩] ++ state13
theorem checked14 : replayWithCorners facts clauses state13 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.barycentric ⟨(3,4,7), 6, 0,1, true⟩, [41, 63, 67, 70, 2, 13, 14], ⟨16, true, (11521/50000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 1,9, true⟩, [42, 64, 68, 71, 11, 10, 56], ⟨169, true, (48289/500000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 0,1, true⟩, [50, 59, 9, 8, 4, 14, 75], ⟨17, true, (159677/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [50, 63, 67, 69, 81, 80, 5], ⟨37, true, (294451/1000000)⟩⟩, ⟨.polynomial 12, [79, 3, 69], ⟨14, true, (20821/50000)⟩⟩, ⟨.polynomial 0, [79, 2, 65], ⟨15, true, (345677/1000000)⟩⟩, ⟨.polynomial 14, [73, 6, 60], ⟨378, true, (38969/125000)⟩⟩, ⟨.polynomial 21, [86, 0, 3, 79, 59], ⟨237, true, (97947/1000000)⟩⟩]
def state15 : List Endpoint := [⟨237, true, (97947/1000000)⟩, ⟨378, true, (38969/125000)⟩, ⟨15, true, (345677/1000000)⟩, ⟨14, true, (20821/50000)⟩, ⟨37, true, (294451/1000000)⟩, ⟨17, true, (159677/1000000)⟩, ⟨169, true, (48289/500000)⟩, ⟨16, true, (11521/50000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def kept16 : List Endpoint := [⟨237, true, (97947/1000000)⟩, ⟨378, true, (38969/125000)⟩, ⟨15, true, (345677/1000000)⟩, ⟨14, true, (20821/50000)⟩, ⟨37, true, (294451/1000000)⟩, ⟨17, true, (159677/1000000)⟩, ⟨169, true, (48289/500000)⟩, ⟨16, true, (11521/50000)⟩, ⟨156, false, (138171/250000)⟩, ⟨13, true, (345591/1000000)⟩, ⟨49, true, (386549/1000000)⟩, ⟨379, true, (105769/1000000)⟩, ⟨347, false, (36313/62500)⟩, ⟨47, false, (621147/1000000)⟩, ⟨78, false, (735583/1000000)⟩, ⟨134, false, (721/1000)⟩, ⟨148, true, (22731/200000)⟩, ⟨17, false, (47399/100000)⟩, ⟨145, false, (31657/55000)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨38, false, (31657/55000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨469, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨146, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨135, true, (23343/55000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (23343/55000)⟩, ⟨34, true, (190743992899/759275000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked16 : references state15 [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 15, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 85, 86, 87] = some kept16 := by decide +kernel

def steps16 : List Step := [⟨.polynomial 22, [48, 16, 3, 40, 15], ⟨48, true, (93313/1000000)⟩⟩, ⟨.polynomial 15, [10, 31, 45, 40, 22], ⟨139, true, (108503/1000000)⟩⟩, ⟨.polynomial 19, [5, 28, 46, 37, 19], ⟨149, true, (99951/1000000)⟩⟩, ⟨.polynomial 16, [41, 13, 27, 51, 14, 49, 16], ⟨369, true, (27831/250000)⟩⟩, ⟨.polynomial 23, [50, 5, 37, 8, 3, 42, 16], ⟨68, true, (111969/1000000)⟩⟩, ⟨.polynomial 17, [43, 35, 29, 44, 1, 36, 13], ⟨379, true, (52899/500000)⟩⟩, ⟨.polynomial 20, [54, 37, 48, 51, 15, 43, 28], ⟨357, true, (126129/1000000)⟩⟩, ⟨.polynomial 18, [55, 34, 10, 45, 16, 41, 22], ⟨67, true, (130693/1000000)⟩⟩]
def state16 : List Endpoint := [⟨67, true, (130693/1000000)⟩, ⟨357, true, (126129/1000000)⟩, ⟨379, true, (52899/500000)⟩, ⟨68, true, (111969/1000000)⟩, ⟨369, true, (27831/250000)⟩, ⟨149, true, (99951/1000000)⟩, ⟨139, true, (108503/1000000)⟩, ⟨48, true, (93313/1000000)⟩] ++ kept16
theorem checked16 : replayWithCorners facts clauses kept16 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.polynomial 7, [55, 14, 10, 4, 17, 37, 28], ⟨69, true, (50169/250000)⟩⟩, ⟨.polynomial 8, [55, 0, 41], ⟨49, true, (96669/250000)⟩⟩, ⟨.polynomial 10, [12], ⟨13, true, (345677/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 6, 5,1, true⟩, [33, 47, 18, 57, 32, 29], ⟨156, false, (552647/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 2,3, false⟩, [26, 37, 7, 4, 61, 12, 55], ⟨236, true, (93753/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 0,1, true⟩, [25, 47, 51, 54, 2, 16, 18], ⟨16, true, (46109/200000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 1,9, true⟩, [26, 48, 52, 55, 12, 11, 40], ⟨169, true, (48297/500000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 0,1, true⟩, [34, 43, 9, 8, 4, 17, 59], ⟨17, true, (159709/1000000)⟩⟩]
def state17 : List Endpoint := [⟨17, true, (159709/1000000)⟩, ⟨169, true, (48297/500000)⟩, ⟨16, true, (46109/200000)⟩, ⟨236, true, (93753/1000000)⟩, ⟨156, false, (552647/1000000)⟩, ⟨13, true, (345677/1000000)⟩, ⟨49, true, (96669/250000)⟩, ⟨69, true, (50169/250000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def steps18 : List Step := [⟨.polynomial 12, [62, 2, 52], ⟨14, true, (83309/200000)⟩⟩, ⟨.polynomial 0, [62, 1, 48], ⟨15, true, (345709/1000000)⟩⟩, ⟨.polynomial 15, [7, 48, 62, 57, 39], ⟨139, true, (21703/200000)⟩⟩, ⟨.polynomial 19, [2, 45, 63, 54, 36], ⟨149, true, (12497/125000)⟩⟩, ⟨.polynomial 16, [58, 10, 44, 68, 14, 66, 33], ⟨369, true, (111347/1000000)⟩⟩, ⟨.polynomial 17, [59, 51, 45, 60, 0, 52, 9], ⟨379, true, (105809/1000000)⟩⟩, ⟨.polynomial 20, [70, 53, 64, 67, 11, 59, 44], ⟨357, true, (6307/50000)⟩⟩, ⟨.polynomial 7, [70, 8, 5, 2, 12, 52, 43], ⟨69, true, (50181/250000)⟩⟩]
def state18 : List Endpoint := [⟨69, true, (50181/250000)⟩, ⟨357, true, (6307/50000)⟩, ⟨379, true, (105809/1000000)⟩, ⟨369, true, (111347/1000000)⟩, ⟨149, true, (12497/125000)⟩, ⟨139, true, (21703/200000)⟩, ⟨15, true, (345709/1000000)⟩, ⟨14, true, (83309/200000)⟩] ++ state17
theorem checked18 : replayWithCorners facts clauses state17 steps18 = some state18 := by
  decide +kernel

def kept19 : List Endpoint := [⟨69, true, (50181/250000)⟩, ⟨357, true, (6307/50000)⟩, ⟨379, true, (105809/1000000)⟩, ⟨149, true, (12497/125000)⟩, ⟨139, true, (21703/200000)⟩, ⟨15, true, (345709/1000000)⟩, ⟨14, true, (83309/200000)⟩, ⟨17, true, (159709/1000000)⟩, ⟨16, true, (46109/200000)⟩, ⟨236, true, (93753/1000000)⟩, ⟨378, true, (38969/125000)⟩, ⟨347, false, (36313/62500)⟩, ⟨47, false, (621147/1000000)⟩, ⟨145, false, (31657/55000)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨38, false, (31657/55000)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨469, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨146, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨135, true, (23343/55000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (23343/55000)⟩, ⟨34, true, (190743992899/759275000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked19 : references state18 [0, 1, 2, 4, 5, 6, 7, 8, 10, 11, 25, 36, 37, 42, 43, 44, 45, 46, 47, 48, 50, 52, 53, 54, 55, 56, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73] = some kept19 := by decide +kernel

def steps19 : List Step := [⟨.polynomial 8, [38, 0, 25], ⟨49, true, (96681/250000)⟩⟩, ⟨.polynomial 10, [6], ⟨13, true, (345709/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 6, 5,1, true⟩, [19, 30, 10, 40, 18, 15], ⟨156, false, (552633/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 0,1, true⟩, [14, 29, 33, 36, 1, 9, 10], ⟨16, true, (3603/15625)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 1,9, true⟩, [15, 30, 34, 37, 8, 7, 24], ⟨169, true, (483/5000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 0,1, true⟩, [19, 26, 7, 6, 3, 10, 41], ⟨17, true, (159721/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [19, 30, 33, 35, 46, 45, 4], ⟨37, true, (29447/100000)⟩⟩, ⟨.polynomial 12, [45, 3, 35], ⟨14, true, (26037/62500)⟩⟩]
def state19 : List Endpoint := [⟨14, true, (26037/62500)⟩, ⟨37, true, (29447/100000)⟩, ⟨17, true, (159721/1000000)⟩, ⟨169, true, (483/5000)⟩, ⟨16, true, (3603/15625)⟩, ⟨156, false, (552633/1000000)⟩, ⟨13, true, (345709/1000000)⟩, ⟨49, true, (96681/250000)⟩] ++ kept19
theorem checked19 : replayWithCorners facts clauses kept19 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.polynomial 0, [45, 2, 32], ⟨15, true, (345721/1000000)⟩⟩, ⟨.polynomial 21, [50, 19, 2, 44, 27], ⟨237, true, (1959/20000)⟩⟩, ⟨.polynomial 16, [40, 9, 29, 50, 12, 48, 22], ⟨369, true, (27839/250000)⟩⟩, ⟨.polynomial 17, [41, 34, 30, 42, 0, 35, 8], ⟨379, true, (105813/1000000)⟩⟩, ⟨.polynomial 20, [52, 36, 46, 49, 10, 41, 29], ⟨357, true, (1971/15625)⟩⟩, ⟨.polynomial 7, [52, 8, 4, 2, 11, 35, 28], ⟨69, true, (100371/500000)⟩⟩, ⟨.polynomial 24, [53, 34, 5, 2, 12, 35, 29], ⟨79, true, (2469/20000)⟩⟩, ⟨.polynomial 8, [53, 1, 40], ⟨49, true, (193371/500000)⟩⟩]
def state20 : List Endpoint := [⟨49, true, (193371/500000)⟩, ⟨79, true, (2469/20000)⟩, ⟨69, true, (100371/500000)⟩, ⟨357, true, (1971/15625)⟩, ⟨379, true, (105813/1000000)⟩, ⟨369, true, (27839/250000)⟩, ⟨237, true, (1959/20000)⟩, ⟨15, true, (345721/1000000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def kept21 : List Endpoint := [⟨49, true, (193371/500000)⟩, ⟨79, true, (2469/20000)⟩, ⟨357, true, (1971/15625)⟩, ⟨379, true, (105813/1000000)⟩, ⟨369, true, (27839/250000)⟩, ⟨237, true, (1959/20000)⟩, ⟨15, true, (345721/1000000)⟩, ⟨14, true, (26037/62500)⟩, ⟨17, true, (159721/1000000)⟩, ⟨236, true, (93753/1000000)⟩, ⟨347, false, (36313/62500)⟩, ⟨359, false, (189/251)⟩, ⟨579, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩]
theorem retainChecked21 : references state20 [0, 1, 3, 4, 5, 6, 7, 8, 10, 25, 27, 30, 37, 38, 39, 42, 43, 46, 48, 49, 52, 53, 54] = some kept21 := by decide +kernel

def steps21 : List Step := [⟨.polynomial 25, [21, 1, 12], ⟨59, true, (6189/20000)⟩⟩, ⟨.polynomial 10, [7], ⟨13, true, (345721/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 0,1, true⟩, [12, 17, 19, 21, 0, 9, 10], ⟨16, true, (230609/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 0,1, true⟩, [14, 15, 6, 5, 1, 9, 23], ⟨17, true, (79863/500000)⟩⟩]
def state21 : List Endpoint := [⟨17, true, (79863/500000)⟩, ⟨16, true, (230609/1000000)⟩, ⟨13, true, (345721/1000000)⟩, ⟨59, true, (6189/20000)⟩] ++ kept21
theorem checked21 : replayWithCorners facts clauses kept21 steps21 = some state21 := by
  decide +kernel

def factor0 : Polynomial := [(1,[2, 5]), (-1,[0, 2]), ((-345721/1000000),[])]
def factor1 : Polynomial := [(1,[13]), (-1,[0]), (-1,[3, 12]), (1,[0, 12]), ((-193371/500000),[])]
def factor2 : Polynomial := [(1,[5]), (-1,[0]), ((-26037/62500),[])]
def factor3 : Polynomial := [(1,[4, 13]), (-1,[0, 4]), (-1,[12]), (1,[0, 12]), ((-6189/20000),[])]
def factor4 : Polynomial := [(-1,[11]), (1,[2, 11]), (1,[3, 10]), (-1,[2, 3]), ((-93/1000),[])]
def factor5 : Polynomial := [(1,[4, 13]), (1,[5, 12]), (-1,[4, 5]), (-1,[12]), ((-93/1000),[])]
def factor6 : Polynomial := [(1,[2, 7]), (-1,[1, 7]), ((-93753/1000000),[])]
def factor7 : Polynomial := [(-1,[6, 13]), (1,[6]), (1,[4, 13]), (1,[7, 12]), (-1,[4, 7]), (-1,[12]), ((-279/1000),[])]
def factor8 : Polynomial := [(1,[5, 6]), (-1,[0, 6]), ((-230609/1000000),[])]
def factor9 : Polynomial := [(1,[2, 9]), (-1,[1, 9]), ((-1959/20000),[])]
def factor10 : Polynomial := [(1,[5, 8]), (-1,[0, 8]), ((-79863/500000),[])]
def factor11 : Polynomial := [(1,[6, 13]), (-1,[2, 13]), (-1,[7, 12]), (1,[2, 7]), ((-27839/250000),[])]
def factor12 : Polynomial := [(1,[9]), (1,[5, 8]), (-1,[5]), (-1,[3, 8]), ((-93/1000),[])]
def factor13 : Polynomial := [(1,[4, 9]), (-1,[0, 4]), (-1,[8]), (1,[0, 8]), ((-93/1000),[])]
def factor14 : Polynomial := [(1,[7]), (-1,[0]), (-1,[3, 6]), (1,[0, 6]), ((-93/1000),[])]
def factor15 : Polynomial := [(1,[2]),(-1,[4])]
namespace CoordinateRelation16
def rel : Relation := Relation.quad (0,5,9,1) [7] false
end CoordinateRelation16
def factor16 : Polynomial := [(1,[4, 13]), (-1,[0, 4]), (-1,[12]), (1,[5, 12]), ((-449/1000),[])]
namespace CoordinateRelation17
def rel : Relation := Relation.quad (3,4,5,9) [6, 7] false
end CoordinateRelation17
def factor17 : Polynomial := [((32/125),[]), (-1,[3, 4]), (1,[2, 3]), (1,[4, 13]), (-1,[2, 13]), (-1,[12])]
namespace CoordinateRelation18
def terms : SignedPoly := [(1,[(0,3,1)]),(-1,[(0,5,1)])]
end CoordinateRelation18
def factor18 : Polynomial := [(1,[2, 5]), (-1,[0, 2]), (-1,[4, 5]), (1,[0, 4])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13, factor14, factor15, factor16, factor17, factor18]
theorem coordinateFactors_hold (p : UpperPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state21, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
  · have he := hb (⟨13, true, (345721/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,1) true hs (by decide) (by decide +kernel)
    change (((345721/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,1)) at he
    rw [← hsg] at he
    unfold factor0
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨49, true, (193371/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,9) true hs (by decide) (by decide +kernel)
    change (((193371/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,9)) at he
    rw [← hsg] at he
    unfold factor1
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨14, true, (26037/62500)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,1) true hs (by decide) (by decide +kernel)
    change (((26037/62500):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,1)) at he
    rw [← hsg] at he
    unfold factor2
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨59, true, (6189/20000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,5,9) true hs (by decide) (by decide +kernel)
    change (((6189/20000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,5,9)) at he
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
  · have he := hb (⟨159, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,1,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,1,9)) at he
    rw [← hsg] at he
    unfold factor5
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨236, true, (93753/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,6) true hs (by decide) (by decide +kernel)
    change (((93753/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,6)) at he
    rw [← hsg] at he
    unfold factor6
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨569, true, (279/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,6,9) false hs (by decide) (by decide +kernel)
    change (((279/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,6,9)) at he
    rw [← hsg] at he
    unfold factor7
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨16, true, (230609/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,6) false hs (by decide) (by decide +kernel)
    change (((230609/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,6)) at he
    rw [← hsg] at he
    unfold factor8
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨237, true, (1959/20000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,7) true hs (by decide) (by decide +kernel)
    change (((1959/20000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,7)) at he
    rw [← hsg] at he
    unfold factor9
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨17, true, (79863/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,7) false hs (by decide) (by decide +kernel)
    change (((79863/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,7)) at he
    rw [← hsg] at he
    unfold factor10
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨369, true, (27839/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,6,9) true hs (by decide) (by decide +kernel)
    change (((27839/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,6,9)) at he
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
  · have he := p.anchors.2.2.2.2.2.2.2.2.2
    unfold factor15
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have hr := quad_cost_clause p.domain hs (0,5,9,1) [7] false (by decide +kernel)
    change Clause.Holds (areaVars W) [(CoordinateRelation16.rel.index facts true).getD []] at hr
    have hel : (CoordinateRelation16.rel.index facts true).getD [] = (CoordinateRelation16.rel.terms.index facts).getD [] := by decide +kernel
    rw [hel] at hr
    have hrel := nonneg_of_index_clause (p := CoordinateRelation16.rel.terms) hs (by decide +kernel) hr
    unfold factor16
    norm_num [CoordinateRelation16.rel,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]
  · have hr := quad_cost_clause p.domain hs (3,4,5,9) [6, 7] false (by decide +kernel)
    change Clause.Holds (areaVars W) [(CoordinateRelation17.rel.index facts true).getD []] at hr
    have hel : (CoordinateRelation17.rel.index facts true).getD [] = (CoordinateRelation17.rel.terms.index facts).getD [] := by decide +kernel
    rw [hel] at hr
    have hrel := nonneg_of_index_clause (p := CoordinateRelation17.rel.terms) hs (by decide +kernel) hr
    unfold factor17
    norm_num [CoordinateRelation17.rel,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]
  · have hr := signed_clause hs CoordinateRelation18.terms (by simpa [CoordinateRelation18.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.2.2) (by decide +kernel)
    have hrel := nonneg_of_index_clause (p := CoordinateRelation18.terms) hs (by decide +kernel) hr
    unfold factor18
    norm_num [CoordinateRelation18.terms,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]

def terminalBox : Box := [((31/251),(459903/1000000)), ((31/251),(31657/55000)), ((529671/1000000),(220/251)), ((23343/55000),(220/251)), ((529671/1000000),(220/251)), ((540097/1000000),(220/251)), ((326697/1000000),(220/251)), ((314813/1000000),(629477/1000000)), ((106061/500000),(161721/250000)), ((279133/500000),(220/251)), ((702049/1000000),1), ((31/251),(31657/55000)), ((31/251),(227813/500000)), ((355503/500000),1)]

def box0 : Box := [((31/251),(459903/1000000)), ((31/251),(31657/55000)), ((114783/250000),(220/251)), ((23343/55000),(220/251)), ((5957/12500),(220/251)), ((540097/1000000),(220/251)), ((31/251),(220/251)), ((31/251),(220/251)), ((31/251),(220/251)), ((31/251),(220/251)), ((23343/44000),1), ((31/251),(31657/55000)), ((31/251),(6543/12500)), ((136853/250000),1)]
def cutGroup0 : List Cut := [⟨0,0,false,(241029/500000)⟩, ⟨0,2,true,(114783/250000)⟩, ⟨0,5,true,(258971/500000)⟩, ⟨1,13,true,(136853/250000)⟩, ⟨2,0,false,(459903/1000000)⟩, ⟨2,5,true,(540097/1000000)⟩, ⟨3,4,true,(5957/12500)⟩, ⟨3,12,false,(6543/12500)⟩]
theorem cutCheck0 : refineBox coordinateFactors coarseBox cutGroup0 = some box0 := by
  decide +kernel

def box1 : Box := [((31/251),(459903/1000000)), ((31/251),(31657/55000)), ((114783/250000),(220/251)), ((23343/55000),(220/251)), ((5957/12500),(220/251)), ((540097/1000000),(220/251)), ((153129/500000),(220/251)), ((124507/1000000),(629477/1000000)), ((106061/500000),(220/251)), ((130081/1000000),(220/251)), ((641449/1000000),1), ((31/251),(31657/55000)), ((31/251),(6543/12500)), ((355503/500000),1)]
def cutGroup1 : List Cut := [⟨3,13,true,(300033/500000)⟩, ⟨4,10,true,(641449/1000000)⟩, ⟨5,13,true,(355503/500000)⟩, ⟨6,7,true,(124507/1000000)⟩, ⟨7,7,false,(629477/1000000)⟩, ⟨8,6,true,(153129/500000)⟩, ⟨9,9,true,(130081/1000000)⟩, ⟨10,8,true,(106061/500000)⟩]
theorem cutCheck1 : refineBox coordinateFactors box0 cutGroup1 = some box1 := by
  decide +kernel

def box2 : Box := [((31/251),(459903/1000000)), ((31/251),(31657/55000)), ((529671/1000000),(220/251)), ((23343/55000),(220/251)), ((529671/1000000),(220/251)), ((540097/1000000),(220/251)), ((19913/62500),(220/251)), ((312379/1000000),(629477/1000000)), ((106061/500000),(161721/250000)), ((106341/200000),(220/251)), ((641449/1000000),1), ((31/251),(31657/55000)), ((31/251),(97239/200000)), ((355503/500000),1)]
def cutGroup2 : List Cut := [⟨11,6,true,(19913/62500)⟩, ⟨12,9,true,(106341/200000)⟩, ⟨13,8,false,(161721/250000)⟩, ⟨14,7,true,(312379/1000000)⟩, ⟨15,2,true,(5957/12500)⟩, ⟨16,4,true,(529671/1000000)⟩, ⟨17,12,false,(97239/200000)⟩, ⟨18,2,true,(529671/1000000)⟩]
theorem cutCheck2 : refineBox coordinateFactors box1 cutGroup2 = some box2 := by
  decide +kernel

def cutGroup3 : List Cut := [⟨4,10,true,(702049/1000000)⟩, ⟨7,12,false,(117687/250000)⟩, ⟨11,6,true,(326697/1000000)⟩, ⟨12,9,true,(279133/500000)⟩, ⟨14,7,true,(314813/1000000)⟩, ⟨17,12,false,(227813/500000)⟩]
theorem cutCheck3 : refineBox coordinateFactors box2 cutGroup3 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : UpperPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state21, e.Holds (areaVars W)) :
    terminalBox.Holds (coords a h b c e f X) := by
  have hbox := p.coarseBox_holds (p.upper_in_radial_octagon 0 p.upperP) (p.upper_in_radial_octagon 1 p.upperQ)
  have hf := coordinateFactors_hold p hs hb
  have hbox := refineBox_sound hbox hf cutCheck0
  have hbox := refineBox_sound hbox hf cutCheck1
  have hbox := refineBox_sound hbox hf cutCheck2
  have hbox := refineBox_sound hbox hf cutCheck3
  exact hbox

theorem phaseOne_box (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 2 5)
    (hEHP : OrientHolds true (Bracket.eval W (4,1,6)))
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds true (Bracket.eval W (0,5,7)))
    (hAEP : OrientHolds true (Bracket.eval W (0,4,6))) : terminalBox.Holds (coords a h b c e f X) := by
  have hs := signs_hold p hc hEHP hEHQ hAFP hAFQ hAEP
  have hx := p.domain.area_vars
  have hr := clauses_hold p hs
  have hb := seeds_hold p hs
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
  have hstate14 := replayWithCorners_sound hs hx hr hstate13 checked14
  have hstate15 := replayWithCorners_sound hs hx hr hstate14 checked15
  have hkept16 := retain_endpoints hstate15 retainChecked16
  have hstate16 := replayWithCorners_sound hs hx hr hkept16 checked16
  have hstate17 := replayWithCorners_sound hs hx hr hstate16 checked17
  have hstate18 := replayWithCorners_sound hs hx hr hstate17 checked18
  have hkept19 := retain_endpoints hstate18 retainChecked19
  have hstate19 := replayWithCorners_sound hs hx hr hkept19 checked19
  have hstate20 := replayWithCorners_sound hs hx hr hstate19 checked20
  have hkept21 := retain_endpoints hstate20 retainChecked21
  have hstate21 := replayWithCorners_sound hs hx hr hkept21 checked21
  exact coordinate_bounds p hs hstate21


end Stage0

namespace Stage1

def facts : List SFact := [Bracket.fact (6,9,4) false, Bracket.fact (7,8,1) false, Bracket.fact (6,8,2) false, Bracket.fact (6,8,0) false, Bracket.fact (7,2,9) false, Bracket.fact (6,2,9) false, Bracket.fact (7,0,4) true, Bracket.fact (7,0,9) false, Bracket.fact (3,7,5) false, Bracket.fact (2,7,5) false, Bracket.fact (2,6,4) false, Bracket.fact (2,7,8) false, Bracket.fact (2,1,7) false, Bracket.fact (2,1,6) false, Bracket.fact (2,4,7) true, Bracket.fact (0,7,8) false, Bracket.fact (0,6,9) true, Bracket.fact (0,3,7) true, Bracket.fact (0,3,6) true, Bracket.fact (4,1,6) true, Bracket.fact (4,1,7) false, Bracket.fact (0,5,6) false, Bracket.fact (0,5,7) true, Bracket.fact (0,4,6) true] ++ base

theorem signs_hold (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 2 5)
    (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
    (hEHP : OrientHolds true (Bracket.eval W (4,1,6)))
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds true (Bracket.eval W (0,5,7)))
    (hAEP : OrientHolds true (Bracket.eval W (0,4,6))) : AllHold (SFact.Holds W) facts := by
  have hP := p.upper_in_radial_octagon 0 p.upperP
  have hQ := p.upper_in_radial_octagon 1 p.upperQ
  let tb0 := Bracket.fact (4,1,6) true :: Bracket.fact (4,1,7) false :: Bracket.fact (0,5,6) false :: Bracket.fact (0,5,7) true :: Bracket.fact (0,4,6) true :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,6) true hEHP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) false hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) false hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,7) true hAFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,6) true hAEP, base_holds p hc⟩⟩⟩⟩⟩
  have hf0 : SFact.Holds W (Bracket.fact (0,3,6) true) := by
    apply Bracket.fact_intro (0,3,6) true
    have hl := p.domain.abs_clearance (a := 0) (b := 3) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 6 false
            [(-1,[2, 7]), (1,[0, 2]), (-1,[0, 6])] ((-5792681528141/251000000000000))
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
            [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((-149655572739/1000000000000))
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
            [(-1,[6, 13]), (1,[0, 6]), (1,[7, 12]), (-1,[0, 12])] ((484418183271/12550000000000))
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
            [(1,[8, 11]), (-1,[0, 8]), (-1,[9, 10]), (1,[0, 10])] ((63526439171/11000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb4 := (Bracket.fact (0,7,8) false) :: tb3
  have ht4 : AllHold (SFact.Holds W) tb4 :=
    List.forall_mem_cons.mpr ⟨hf3,ht3⟩
  have hf4 : SFact.Holds W (Bracket.fact (2,4,7) true) := by
    apply Bracket.fact_intro (2,4,7) true
    have hl := p.domain.abs_clearance (a := 2) (b := 4) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 7 false
            [(-1,[9]), (1,[1, 9]), (1,[3, 8]), (-1,[1, 3])] ((-48162851/1575025000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb5 := (Bracket.fact (2,4,7) true) :: tb4
  have ht5 : AllHold (SFact.Holds W) tb5 :=
    List.forall_mem_cons.mpr ⟨hf4,ht4⟩
  have hf5 : SFact.Holds W (Bracket.fact (2,1,6) false) := by
    apply Bracket.fact_intro (2,1,6) false
    have hl := p.domain.abs_clearance (a := 2) (b := 1) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 1 6 true
            [(-1,[1, 7]), (-1,[5, 6]), (1,[1, 5])] ((510031479609/13805000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb6 := (Bracket.fact (2,1,6) false) :: tb5
  have ht6 : AllHold (SFact.Holds W) tb6 :=
    List.forall_mem_cons.mpr ⟨hf5,ht5⟩
  have hf6 : SFact.Holds W (Bracket.fact (2,1,7) false) := by
    apply Bracket.fact_intro (2,1,7) false
    have hl := p.domain.abs_clearance (a := 2) (b := 1) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 1 7 true
            [(-1,[1, 9]), (-1,[5, 8]), (1,[1, 5])] ((-19032958631/6902500000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb7 := (Bracket.fact (2,1,7) false) :: tb6
  have ht7 : AllHold (SFact.Holds W) tb7 :=
    List.forall_mem_cons.mpr ⟨hf6,ht6⟩
  have hf7 : SFact.Holds W (Bracket.fact (2,7,8) false) := by
    apply Bracket.fact_intro (2,7,8) false
    have hl := p.domain.abs_clearance (a := 2) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 7 8 true
            [(1,[8, 11]), (-1,[1, 11]), (-1,[9, 10]), (1,[1, 9])] ((-30003821771637/1380500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb8 := (Bracket.fact (2,7,8) false) :: tb7
  have ht8 : AllHold (SFact.Holds W) tb8 :=
    List.forall_mem_cons.mpr ⟨hf7,ht7⟩
  let tb16 := (Bracket.fact (6,8,0) false) :: (Bracket.fact (7,2,9) false) :: (Bracket.fact (6,2,9) false) :: (Bracket.fact (7,0,4) true) :: (Bracket.fact (7,0,9) false) :: (Bracket.fact (3,7,5) false) :: (Bracket.fact (2,7,5) false) :: (Bracket.fact (2,6,4) false) :: tb8
  have ht16 : AllHold (SFact.Holds W) tb16 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨4, .hull 5, .central false, .hull 4, false, false⟩, ⟨5, .hull 4, .central true, .hull 3, false, false⟩, ⟨5, .hull 5, .central true, .hull 3, false, false⟩, ⟨6, .central true, .hull 2, .hull 4, false, false⟩, ⟨4, .hull 4, .central true, .hull 3, false, true⟩, ⟨6, .central false, .hull 3, .hull 4, false, false⟩, ⟨6, .central true, .hull 3, .hull 4, false, false⟩, ⟨0, .central false, .hull 3, .hull 4, false, false⟩]) ht8 (by rfl)
  let tb19 := (Bracket.fact (6,9,4) false) :: (Bracket.fact (7,8,1) false) :: (Bracket.fact (6,8,2) false) :: tb16
  have ht19 : AllHold (SFact.Holds W) tb19 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨1, .central false, .hull 2, .hull 3, false, false⟩, ⟨7, .central true, .hull 4, .hull 5, false, false⟩, ⟨4, .central false, .hull 2, .hull 3, false, false⟩]) ht16 (by rfl)
  exact ht19

def seeds : List Endpoint := [⟨156, false, (7537057/12550000)⟩, ⟨145, false, (140884993/251000000)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨345, false, (470329/1000000)⟩, ⟨259, false, (189/251)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨234, false, (41580/63001)⟩, ⟨19, false, (43056657/125500000)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (2908323117/3465055000)⟩, ⟨47, false, (4756912742327/6902500000000)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨25, false, (69/100)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨469, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨146, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨378, true, (279/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (110115007/251000000)⟩, ⟨279, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨125, true, (86061496239837/251000000000000)⟩, ⟨124, true, (286476197181/605000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨59, true, (279/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨15, true, (279/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨14, true, (279/1000)⟩, ⟨45, true, (279/1000)⟩, ⟨39, true, (47640489255363/251000000000000)⟩, ⟨38, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨34, true, (3905302593403/13805000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : UpperPlacement a h b c e f X) (hbox : Stage0.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (5,1,6) true (7537057/12550000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 1 6 true
              [(-1,[4, 7]), (-1,[5, 6]), (1,[4, 5]), (1,[6])] ((7537057/12550000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,5,1) true (140884993/251000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 5 1 true
              [(1,[4, 5]), (-1,[3, 4]), (-1,[5]), (1,[])] ((140884993/251000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,9) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 9 true
              [(1,[4, 13]), (-1,[2, 13]), (-1,[12]), (1,[2])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,1) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 1 true
              [(1,[4, 5]), (-1,[2, 5]), (1,[2])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,5) true (470329/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 5 true
              [(1,[]), (-1,[2]), (-1,[3, 4]), (1,[2, 3])] ((470329/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,9) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 5 9 true
              [(1,[4, 13]), (-1,[1, 13]), (-1,[12]), (1,[1])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,1) true (2908323117/3465055000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 5 1 true
              [(1,[4, 5]), (-1,[1, 5]), (1,[1])] ((2908323117/3465055000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,4) true (41580/63001) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 3 4 true
              [(1,[2, 3]), (-1,[1, 3])] ((41580/63001))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,1,9) false (43056657/125500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 1 9 false
              [(1,[5, 12]), (-1,[0, 12])] ((43056657/125500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,1,8) false (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 1 8 false
              [(1,[5, 10]), (-1,[0, 10])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,8) false (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 5 8 false
              [(-1,[4, 11]), (1,[0, 4]), (1,[10]), (-1,[0, 10])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,1) true (41580/63001) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 5 1 true
              [(1,[4, 5]), (-1,[0, 4])] ((41580/63001))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,9) true (2908323117/3465055000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 4 9 true
              [(1,[13]), (-1,[0]), (-1,[3, 12]), (1,[0, 12])] ((2908323117/3465055000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,7) true (4756912742327/6902500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 4 7 true
              [(1,[9]), (-1,[0]), (-1,[3, 8]), (1,[0, 8])] ((4756912742327/6902500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,1) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 4 1 true
              [(1,[5]), (-1,[0])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,5) true (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cap_seed hs (0,2,5) true (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.2.2.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cost_seed p.domain hs (6,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (6,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,7,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,5,1) true (529671/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 1 false
              [(-1,[4, 5]), (1,[2, 5]), (-1,[2])] ((-529671/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,4,1) true (110115007/251000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 1 false
              [(-1,[5]), (1,[2, 5]), (-1,[2, 3])] ((-110115007/251000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,5,1) true (86061496239837/251000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 5 1 false
              [(-1,[4, 5]), (1,[1, 5]), (-1,[1])] ((-86061496239837/251000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (2,4,1) true (286476197181/605000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 1 false
              [(-1,[5]), (1,[1, 5]), (-1,[1, 3])] ((-286476197181/605000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,1) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,5) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,3,9) true (47640489255363/251000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 9 false
              [(-1,[2, 13]), (1,[0, 2]), (-1,[0, 12])] ((-47640489255363/251000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,3,5) true (529671/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 5 false
              [(-1,[2]), (1,[0, 2]), (-1,[0, 4])] ((-529671/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,3,4) true (3905302593403/13805000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 4 false
              [(-1,[2, 3]), (1,[0, 2]), (-1,[0])] ((-3905302593403/13805000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def rel : Relation := Relation.fan (0,5,1) 7
def clause : Clause := [[(1,[15]), (-1,[57]), (-1,[157]), (-1,[17])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C0

namespace C1
def rel : Relation := Relation.plucker ⟨0,2,3,5,1⟩
def clause : Clause := [[(-1,[23, 15]), (1,[25, 13]), (-1,[12, 35])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.plucker ⟨4,3,5,1,8⟩
def clause : Clause := [[(1,[345, 148]), (-1,[134, 458]), (-1,[348, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.plucker ⟨5,0,3,1,7⟩
def clause : Clause := [[(-1,[35, 157]), (1,[15, 357]), (-1,[57, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨1,2,4,5,7⟩
def clause : Clause := [[(-1,[124, 157]), (-1,[125, 147]), (1,[127, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.six 5 1 3 6 7 9
def clause : Clause := [[(-1,[367, 159]), (-1,[679, 135]), (1,[379, 156]), (-1,[369, 157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.six 6 7 0 3 5 9
def clause : Clause := [[(-1,[35, 679]), (1,[359, 67]), (-1,[59, 367]), (-1,[39, 567])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.six 6 9 0 3 5 1
def clause : Clause := [[(-1,[35, 169]), (1,[135, 69]), (-1,[15, 369]), (-1,[13, 569])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.six 7 9 0 3 5 1
def clause : Clause := [[(-1,[35, 179]), (1,[135, 79]), (-1,[15, 379]), (-1,[13, 579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.affine (0,4,6,9)
def clause : Clause := [[(-1,[46]), (-1,[69]), (1,[49]), (-1,[469])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.affine (0,5,7,9)
def clause : Clause := [[(-1,[57]), (-1,[79]), (1,[59]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def terms : SignedPoly := [(1,[(0,3,1)]),(-1,[(0,5,1)])]
def clause : Clause := [(terms.index facts).getD []]
end C11

namespace C12
def terms : SignedPoly := [(1,[]),(-1,[(1,3,4)]),(-1,[(1,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C12

namespace C13
def terms : SignedPoly := earSupportTerms (0,3,4,9,1) true (1857769/1000000)
def clause : Clause := [(terms.index facts).getD []]
end C13

namespace C14
def rel : Relation := Relation.fan (0,4,5) 6
def clause : Clause := [[(1,[45]), (-1,[46]), (-1,[456]), (-1,[56])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.fan (0,4,1) 6
def clause : Clause := [[(1,[14]), (-1,[46]), (-1,[146]), (-1,[16])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.fan (0,4,9) 6
def clause : Clause := [[(1,[49]), (-1,[46]), (-1,[469]), (-1,[69])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.fan (3,7,8) 6
def clause : Clause := [[(1,[378]), (-1,[367]), (-1,[678]), (-1,[368])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.plucker ⟨4,0,3,5,8⟩
def clause : Clause := [[(-1,[34, 458]), (-1,[45, 348]), (1,[48, 345])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.plucker ⟨1,0,3,5,9⟩
def clause : Clause := [[(-1,[13, 159]), (1,[15, 139]), (-1,[19, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.six 0 4 3 6 7 9
def clause : Clause := [[(-1,[367, 49]), (-1,[679, 34]), (-1,[379, 46]), (1,[369, 47])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.six 3 7 0 4 6 8
def clause : Clause := [[(-1,[46, 378]), (-1,[468, 37]), (1,[68, 347]), (-1,[48, 367])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.plucker ⟨1,0,4,7,9⟩
def clause : Clause := [[(-1,[14, 179]), (1,[17, 149]), (-1,[19, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.six 4 6 0 3 7 8
def clause : Clause := [[(-1,[37, 468]), (-1,[378, 46]), (1,[78, 346]), (-1,[38, 467])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.plucker ⟨0,3,4,1,6⟩
def clause : Clause := [[(-1,[34, 16]), (-1,[13, 46]), (1,[36, 14])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.six 7 8 0 3 4 6
def clause : Clause := [[(-1,[34, 678]), (1,[346, 78]), (-1,[46, 378]), (-1,[36, 478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C25

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause]
theorem clauses_hold (p : UpperPlacement a h b c e f X) (hbox : Stage0.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel true (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel false (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel false (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel false (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel true (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel true (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel false (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel false (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel false (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel false (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel false (by decide) (by decide +kernel)),
    signed_clause hs C11.terms (by simpa [C11.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.2.2) (by decide +kernel),
    signed_clause hs C12.terms (by
      have h := p.upper_area.1
      norm_num [C12.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    ear_support_clause hs 0 3 4 9 1 true (531/1000) (66/125) (38/125) (1857769/1000000) (by decide +kernel) (by norm_num)
      (square_floor hs (0,3,4) true (531/1000) (3905302593403/13805000000000) (by decide) (by decide +kernel) (by norm_num) (floor_seed hs (0,3,4) true (3905302593403/13805000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 4 false
              [(-1,[2, 3]), (1,[0, 2]), (-1,[0])] ((-3905302593403/13805000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh])))
      (square_floor hs (3,4,9) true (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (3,4,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (4,9,1) true (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (4,9,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]))) (by decide +kernel),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel true (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel true (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel true (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel false (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel false (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel false (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel false (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel true (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel false (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel false (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel true (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel true (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [11, 52, 25], ⟨17, false, (47399/100000)⟩⟩, ⟨.polynomial 1, [64, 55, 63, 61, 17], ⟨13, true, (54497/500000)⟩⟩, ⟨.polynomial 2, [44, 34, 42, 37, 6], ⟨148, true, (70957/500000)⟩⟩, ⟨.polynomial 3, [63, 28, 55, 42, 14], ⟨357, true, (149273/1000000)⟩⟩, ⟨.polynomial 4, [50, 29, 49, 34, 5], ⟨127, true, (67633/500000)⟩⟩, ⟨.polynomial 5, [43, 29, 22, 44, 42, 30, 5], ⟨379, true, (4433/40000)⟩⟩, ⟨.polynomial 6, [66, 23, 57, 44, 64, 29, 8], ⟨67, true, (123319/1000000)⟩⟩, ⟨.polynomial 7, [67, 27, 61, 44, 5, 29, 10], ⟨69, true, (120497/1000000)⟩⟩]
def state0 : List Endpoint := [⟨69, true, (120497/1000000)⟩, ⟨67, true, (123319/1000000)⟩, ⟨379, true, (4433/40000)⟩, ⟨127, true, (67633/500000)⟩, ⟨357, true, (149273/1000000)⟩, ⟨148, true, (70957/500000)⟩, ⟨13, true, (54497/500000)⟩, ⟨17, false, (47399/100000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [68, 27, 62, 2, 6, 29, 11], ⟨79, true, (51521/500000)⟩⟩, ⟨.polynomial 9, [64, 1, 35], ⟨49, true, (306497/1000000)⟩⟩, ⟨.polynomial 10, [62, 1, 31], ⟨59, true, (144521/500000)⟩⟩, ⟨.polynomial 11, [65], ⟨13, true, (279/1000)⟩⟩, ⟨.polynomial 12, [47], ⟨134, false, (721/1000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 5,1, true⟩, [28, 47, 66, 68, 24, 14], ⟨156, false, (557733/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,7), 6, 3,8, false⟩, [27, 42, 7, 69, 73, 54, 50], ⟨368, true, (1181/10000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 0,8, true⟩, [26, 40, 65, 67, 25, 24], ⟨78, false, (735583/1000000)⟩⟩]
def state1 : List Endpoint := [⟨78, false, (735583/1000000)⟩, ⟨368, true, (1181/10000)⟩, ⟨156, false, (557733/1000000)⟩, ⟨134, false, (721/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨59, true, (144521/500000)⟩, ⟨49, true, (306497/1000000)⟩, ⟨79, true, (51521/500000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.barycentric ⟨(0,8,7), 6, 4,5, false⟩, [0, 34, 64, 9, 73, 49, 48], ⟨456, true, (29129/250000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 3,4, true⟩, [23, 42, 12, 61, 24, 21, 4], ⟨347, false, (336921/500000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 7, 0,1, true⟩, [23, 39, 61, 62, 80, 72, 67], ⟨17, true, (28993/250000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 0,1, true⟩, [1, 47, 57, 60, 7, 75, 0], ⟨16, true, (40243/250000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 0,9, true⟩, [2, 48, 58, 61, 78, 10, 11], ⟨69, true, (28619/200000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 0,1, true⟩, [23, 42, 15, 17, 9, 75, 70], ⟨17, true, (35837/250000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [23, 47, 52, 55, 83, 82, 10], ⟨37, true, (321177/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,4, true⟩, [24, 48, 53, 56, 38, 37], ⟨47, false, (617791/1000000)⟩⟩]
def state2 : List Endpoint := [⟨47, false, (617791/1000000)⟩, ⟨37, true, (321177/1000000)⟩, ⟨17, true, (35837/250000)⟩, ⟨69, true, (28619/200000)⟩, ⟨16, true, (40243/250000)⟩, ⟨17, true, (28993/250000)⟩, ⟨347, false, (336921/500000)⟩, ⟨456, true, (29129/250000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def kept3 : List Endpoint := [⟨47, false, (617791/1000000)⟩, ⟨37, true, (321177/1000000)⟩, ⟨17, true, (35837/250000)⟩, ⟨69, true, (28619/200000)⟩, ⟨16, true, (40243/250000)⟩, ⟨456, true, (29129/250000)⟩, ⟨78, false, (735583/1000000)⟩, ⟨368, true, (1181/10000)⟩, ⟨156, false, (557733/1000000)⟩, ⟨134, false, (721/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨59, true, (144521/500000)⟩, ⟨379, true, (4433/40000)⟩, ⟨357, true, (149273/1000000)⟩, ⟨148, true, (70957/500000)⟩, ⟨17, false, (47399/100000)⟩, ⟨145, false, (140884993/251000000)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨345, false, (470329/1000000)⟩, ⟨19, false, (43056657/125500000)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (2908323117/3465055000)⟩, ⟨14, false, (189/251)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨469, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨146, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨34, true, (3905302593403/13805000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked3 : references state2 [0, 1, 2, 3, 4, 7, 8, 9, 10, 11, 12, 13, 18, 20, 21, 23, 25, 26, 27, 28, 32, 35, 36, 38, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 62, 63, 64, 65, 71, 73, 76, 77, 79, 83, 84, 85, 86, 87] = some kept3 := by decide +kernel

def steps3 : List Step := [⟨.barycentric ⟨(4,5,1), 7, 3,4, true⟩, [16, 32, 37, 40, 19, 9], ⟨347, false, (280003/500000)⟩⟩, ⟨.polynomial 13, [11, 21], ⟨39, true, (56869/250000)⟩⟩, ⟨.polynomial 14, [51, 50, 7], ⟨45, true, (75629/250000)⟩⟩, ⟨.polynomial 15, [52, 7, 41], ⟨14, true, (86743/250000)⟩⟩, ⟨.polynomial 16, [53, 7, 37], ⟨49, true, (65819/200000)⟩⟩, ⟨.polynomial 0, [52, 7, 37], ⟨15, true, (82337/250000)⟩⟩, ⟨.polynomial 17, [47, 13, 31], ⟨378, true, (3041/10000)⟩⟩, ⟨.polynomial 18, [59, 46, 4, 50, 26], ⟨48, true, (57877/500000)⟩⟩]
def state3 : List Endpoint := [⟨48, true, (57877/500000)⟩, ⟨378, true, (3041/10000)⟩, ⟨15, true, (82337/250000)⟩, ⟨49, true, (65819/200000)⟩, ⟨14, true, (86743/250000)⟩, ⟨45, true, (75629/250000)⟩, ⟨39, true, (56869/250000)⟩, ⟨347, false, (280003/500000)⟩] ++ kept3
theorem checked3 : replayWithCorners facts clauses kept3 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.polynomial 19, [18, 39, 54, 50, 29], ⟨139, true, (2279/20000)⟩⟩, ⟨.polynomial 20, [50, 4, 33, 61, 21, 58, 9], ⟨369, true, (108809/1000000)⟩⟩, ⟨.polynomial 21, [59, 3, 44, 11, 2, 51, 9], ⟨68, true, (61531/500000)⟩⟩, ⟨.polynomial 5, [52, 42, 35, 53, 1, 43, 19], ⟨379, true, (121971/1000000)⟩⟩, ⟨.polynomial 6, [63, 36, 23, 53, 10, 42, 29], ⟨67, true, (32303/250000)⟩⟩, ⟨.polynomial 7, [64, 40, 7, 3, 23, 42, 31], ⟨69, true, (37179/200000)⟩⟩, ⟨.polynomial 8, [65, 40, 8, 2, 24, 42, 32], ⟨79, true, (26327/200000)⟩⟩, ⟨.polynomial 9, [64, 1, 48], ⟨49, true, (74379/200000)⟩⟩]
def state4 : List Endpoint := [⟨49, true, (74379/200000)⟩, ⟨79, true, (26327/200000)⟩, ⟨69, true, (37179/200000)⟩, ⟨67, true, (32303/250000)⟩, ⟨379, true, (121971/1000000)⟩, ⟨68, true, (61531/500000)⟩, ⟨369, true, (108809/1000000)⟩, ⟨139, true, (2279/20000)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def steps5 : List Step := [⟨.polynomial 10, [63, 1, 44], ⟨59, true, (63527/200000)⟩⟩, ⟨.polynomial 11, [11], ⟨13, true, (82337/250000)⟩⟩, ⟨.barycentric ⟨(0,4,7), 6, 3,8, false⟩, [18, 53, 5, 67, 68, 61, 11], ⟨368, true, (62389/500000)⟩⟩, ⟨.barycentric ⟨(0,4,9), 6, 5,1, true⟩, [41, 52, 5, 68, 40, 35, 50], ⟨156, false, (277349/500000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 4,5, false⟩, [26, 45, 9, 7, 17, 60, 59], ⟨456, true, (119489/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 0,1, true⟩, [20, 56, 62, 65, 3, 17, 23], ⟨16, true, (52013/250000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 0,9, true⟩, [21, 57, 63, 66, 20, 6, 7], ⟨69, true, (187451/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 1,9, true⟩, [22, 58, 64, 67, 14, 59, 49], ⟨169, true, (96479/1000000)⟩⟩]
def state5 : List Endpoint := [⟨169, true, (96479/1000000)⟩, ⟨69, true, (187451/1000000)⟩, ⟨16, true, (52013/250000)⟩, ⟨456, true, (119489/1000000)⟩, ⟨156, false, (277349/500000)⟩, ⟨368, true, (62389/500000)⟩, ⟨13, true, (82337/250000)⟩, ⟨59, true, (63527/200000)⟩] ++ state4
theorem checked5 : replayWithCorners facts clauses state4 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.barycentric ⟨(3,5,9), 7, 0,1, true⟩, [41, 52, 12, 37, 6, 18, 70], ⟨17, true, (6419/40000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [41, 57, 62, 65, 77, 76, 7], ⟨37, true, (82869/250000)⟩⟩, ⟨.polynomial 13, [8, 46], ⟨39, true, (134263/500000)⟩⟩, ⟨.polynomial 14, [76, 75, 6], ⟨45, true, (305489/1000000)⟩⟩, ⟨.polynomial 15, [77, 6, 66], ⟨14, true, (98513/250000)⟩⟩, ⟨.polynomial 16, [78, 6, 62], ⟨49, true, (373451/1000000)⟩⟩, ⟨.polynomial 0, [77, 5, 62], ⟨15, true, (13859/40000)⟩⟩, ⟨.polynomial 17, [72, 12, 56], ⟨378, true, (155389/500000)⟩⟩]
def state6 : List Endpoint := [⟨378, true, (155389/500000)⟩, ⟨15, true, (13859/40000)⟩, ⟨49, true, (373451/1000000)⟩, ⟨14, true, (98513/250000)⟩, ⟨45, true, (305489/1000000)⟩, ⟨39, true, (134263/500000)⟩, ⟨37, true, (82869/250000)⟩, ⟨17, true, (6419/40000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.polynomial 18, [84, 71, 4, 75, 51], ⟨48, true, (58171/500000)⟩⟩, ⟨.polynomial 19, [15, 64, 79, 75, 54], ⟨139, true, (24209/200000)⟩⟩, ⟨.polynomial 22, [5, 60, 80, 71, 49], ⟨149, true, (47781/500000)⟩⟩, ⟨.polynomial 20, [76, 5, 59, 87, 23, 84, 35], ⟨369, true, (29291/250000)⟩⟩, ⟨.polynomial 21, [85, 4, 70, 10, 3, 77, 35], ⟨68, true, (125979/1000000)⟩⟩, ⟨.polynomial 5, [78, 68, 61, 79, 1, 69, 17], ⟨379, true, (124039/1000000)⟩⟩, ⟨.polynomial 6, [89, 62, 21, 79, 11, 68, 55], ⟨67, true, (68907/500000)⟩⟩, ⟨.polynomial 7, [90, 15, 8, 3, 21, 68, 57], ⟨69, true, (209453/1000000)⟩⟩]
def state7 : List Endpoint := [⟨69, true, (209453/1000000)⟩, ⟨67, true, (68907/500000)⟩, ⟨379, true, (124039/1000000)⟩, ⟨68, true, (125979/1000000)⟩, ⟨369, true, (29291/250000)⟩, ⟨149, true, (47781/500000)⟩, ⟨139, true, (24209/200000)⟩, ⟨48, true, (58171/500000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def kept8 : List Endpoint := [⟨69, true, (209453/1000000)⟩, ⟨67, true, (68907/500000)⟩, ⟨379, true, (124039/1000000)⟩, ⟨68, true, (125979/1000000)⟩, ⟨149, true, (47781/500000)⟩, ⟨139, true, (24209/200000)⟩, ⟨378, true, (155389/500000)⟩, ⟨15, true, (13859/40000)⟩, ⟨14, true, (98513/250000)⟩, ⟨45, true, (305489/1000000)⟩, ⟨17, true, (6419/40000)⟩, ⟨16, true, (52013/250000)⟩, ⟨13, true, (82337/250000)⟩, ⟨347, false, (280003/500000)⟩, ⟨47, false, (617791/1000000)⟩, ⟨78, false, (735583/1000000)⟩, ⟨134, false, (721/1000)⟩, ⟨357, true, (149273/1000000)⟩, ⟨148, true, (70957/500000)⟩, ⟨17, false, (47399/100000)⟩, ⟨145, false, (140884993/251000000)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨345, false, (470329/1000000)⟩, ⟨19, false, (43056657/125500000)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨469, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨146, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨34, true, (3905302593403/13805000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked8 : references state7 [0, 1, 2, 3, 5, 6, 8, 9, 11, 12, 15, 18, 22, 39, 40, 46, 49, 53, 54, 55, 56, 57, 58, 59, 60, 61, 63, 64, 65, 66, 68, 69, 70, 71, 72, 73, 74, 75, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94] = some kept8 := by decide +kernel

def steps8 : List Step := [⟨.polynomial 8, [52, 29, 7, 2, 12, 30, 22], ⟨79, true, (70089/500000)⟩⟩, ⟨.polynomial 9, [51, 1, 36], ⟨49, true, (395453/1000000)⟩⟩, ⟨.polynomial 10, [50, 1, 32], ⟨59, true, (163089/500000)⟩⟩, ⟨.polynomial 11, [10], ⟨13, true, (13859/40000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 6, 5,1, true⟩, [30, 43, 15, 54, 29, 24], ⟨156, false, (551207/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,7), 6, 3,8, false⟩, [19, 42, 6, 55, 56, 49, 11], ⟨368, true, (125783/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 4,5, false⟩, [21, 34, 9, 7, 15, 47, 46], ⟨456, true, (23973/200000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 0,1, true⟩, [20, 44, 49, 52, 3, 15, 17], ⟨16, true, (115077/500000)⟩⟩]
def state8 : List Endpoint := [⟨16, true, (115077/500000)⟩, ⟨456, true, (23973/200000)⟩, ⟨368, true, (125783/1000000)⟩, ⟨156, false, (551207/1000000)⟩, ⟨13, true, (13859/40000)⟩, ⟨59, true, (163089/500000)⟩, ⟨49, true, (395453/1000000)⟩, ⟨79, true, (70089/500000)⟩] ++ kept8
theorem checked8 : replayWithCorners facts clauses kept8 steps8 = some state8 := by
  decide +kernel

def steps9 : List Step := [⟨.barycentric ⟨(3,4,7), 6, 1,9, true⟩, [21, 45, 50, 53, 13, 12, 37], ⟨169, true, (49041/500000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 0,1, true⟩, [30, 39, 11, 26, 5, 16, 56], ⟨17, true, (8303/50000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [30, 44, 48, 51, 63, 62, 6], ⟨37, true, (167157/500000)⟩⟩, ⟨.polynomial 13, [7, 35], ⟨39, true, (28249/100000)⟩⟩, ⟨.polynomial 14, [62, 61, 5], ⟨45, true, (61173/200000)⟩⟩, ⟨.polynomial 15, [63, 5, 52], ⟨14, true, (208077/500000)⟩⟩, ⟨.polynomial 0, [62, 4, 48], ⟨15, true, (17603/50000)⟩⟩, ⟨.polynomial 17, [57, 9, 43], ⟨378, true, (311783/1000000)⟩⟩]
def state9 : List Endpoint := [⟨378, true, (311783/1000000)⟩, ⟨15, true, (17603/50000)⟩, ⟨14, true, (208077/500000)⟩, ⟨45, true, (61173/200000)⟩, ⟨39, true, (28249/100000)⟩, ⟨37, true, (167157/500000)⟩, ⟨17, true, (8303/50000)⟩, ⟨169, true, (49041/500000)⟩] ++ state8
theorem checked9 : replayWithCorners facts clauses state8 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.polynomial 18, [69, 56, 3, 60, 39], ⟨48, true, (1819/15625)⟩⟩, ⟨.polynomial 19, [13, 50, 64, 60, 42], ⟨139, true, (61729/500000)⟩⟩, ⟨.polynomial 22, [4, 47, 65, 56, 37], ⟨149, true, (99899/1000000)⟩⟩, ⟨.polynomial 20, [61, 17, 46, 72, 21, 69, 33], ⟨369, true, (120787/1000000)⟩⟩, ⟨.polynomial 21, [70, 4, 56, 9, 3, 62, 33], ⟨68, true, (12663/100000)⟩⟩, ⟨.polynomial 23, [10, 57, 5, 71, 72, 58, 36], ⟨346, true, (23361/250000)⟩⟩, ⟨.polynomial 5, [64, 55, 49, 65, 2, 56, 17], ⟨379, true, (31359/250000)⟩⟩, ⟨.polynomial 6, [75, 50, 20, 65, 11, 55, 44], ⟨67, true, (140593/1000000)⟩⟩]
def state10 : List Endpoint := [⟨67, true, (140593/1000000)⟩, ⟨379, true, (31359/250000)⟩, ⟨346, true, (23361/250000)⟩, ⟨68, true, (12663/100000)⟩, ⟨369, true, (120787/1000000)⟩, ⟨149, true, (99899/1000000)⟩, ⟨139, true, (61729/500000)⟩, ⟨48, true, (1819/15625)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.polynomial 7, [76, 15, 9, 4, 20, 55, 46], ⟨69, true, (8723/40000)⟩⟩, ⟨.polynomial 8, [77, 54, 10, 2, 21, 55, 47], ⟨79, true, (71673/500000)⟩⟩, ⟨.polynomial 9, [76, 1, 61], ⟨49, true, (16163/40000)⟩⟩, ⟨.polynomial 10, [75, 1, 57], ⟨59, true, (164673/500000)⟩⟩, ⟨.polynomial 11, [13], ⟨13, true, (17603/50000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 6, 5,1, true⟩, [55, 68, 21, 79, 54, 49], ⟨156, false, (54831/100000)⟩⟩, ⟨.barycentric ⟨(0,4,7), 6, 3,8, false⟩, [44, 67, 6, 80, 81, 74, 14], ⟨368, true, (62967/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,8, true⟩, [56, 65, 21, 79, 14, 71, 49], ⟨478, true, (12899/125000)⟩⟩]
def state11 : List Endpoint := [⟨478, true, (12899/125000)⟩, ⟨368, true, (62967/500000)⟩, ⟨156, false, (54831/100000)⟩, ⟨13, true, (17603/50000)⟩, ⟨59, true, (164673/500000)⟩, ⟨49, true, (16163/40000)⟩, ⟨79, true, (71673/500000)⟩, ⟨69, true, (8723/40000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.barycentric ⟨(0,8,7), 6, 4,5, false⟩, [47, 60, 11, 8, 19, 73, 72], ⟨456, true, (14989/125000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 0,1, true⟩, [46, 70, 75, 11, 4, 19, 23], ⟨16, true, (238481/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 1,9, true⟩, [47, 71, 76, 12, 16, 15, 63], ⟨169, true, (99203/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 0,1, true⟩, [56, 65, 12, 52, 6, 20, 82], ⟨17, true, (168151/1000000)⟩⟩, ⟨.polynomial 13, [7, 60], ⟨39, true, (287043/1000000)⟩⟩, ⟨.polynomial 14, [87, 86, 4], ⟨45, true, (38239/125000)⟩⟩, ⟨.polynomial 15, [88, 4, 77], ⟨14, true, (424481/1000000)⟩⟩, ⟨.polynomial 0, [87, 3, 73], ⟨15, true, (354151/1000000)⟩⟩]
def state12 : List Endpoint := [⟨15, true, (354151/1000000)⟩, ⟨14, true, (424481/1000000)⟩, ⟨45, true, (38239/125000)⟩, ⟨39, true, (287043/1000000)⟩, ⟨17, true, (168151/1000000)⟩, ⟨169, true, (99203/1000000)⟩, ⟨16, true, (238481/1000000)⟩, ⟨456, true, (14989/125000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def kept13 : List Endpoint := [⟨15, true, (354151/1000000)⟩, ⟨14, true, (424481/1000000)⟩, ⟨45, true, (38239/125000)⟩, ⟨39, true, (287043/1000000)⟩, ⟨17, true, (168151/1000000)⟩, ⟨169, true, (99203/1000000)⟩, ⟨16, true, (238481/1000000)⟩, ⟨478, true, (12899/125000)⟩, ⟨368, true, (62967/500000)⟩, ⟨156, false, (54831/100000)⟩, ⟨13, true, (17603/50000)⟩, ⟨59, true, (164673/500000)⟩, ⟨49, true, (16163/40000)⟩, ⟨379, true, (31359/250000)⟩, ⟨347, false, (280003/500000)⟩, ⟨47, false, (617791/1000000)⟩, ⟨78, false, (735583/1000000)⟩, ⟨134, false, (721/1000)⟩, ⟨357, true, (149273/1000000)⟩, ⟨148, true, (70957/500000)⟩, ⟨17, false, (47399/100000)⟩, ⟨145, false, (140884993/251000000)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨345, false, (470329/1000000)⟩, ⟨19, false, (43056657/125500000)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨469, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨146, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨34, true, (3905302593403/13805000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked13 : references state12 [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 12, 13, 17, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 77, 78, 79, 80, 82, 83, 84, 86, 87, 88, 90, 91, 92, 93, 94, 95] = some kept13 := by decide +kernel

def steps13 : List Step := [⟨.polynomial 17, [41, 8, 29], ⟨378, true, (155967/500000)⟩⟩, ⟨.polynomial 24, [51, 7, 11, 48, 28], ⟨36, true, (133077/1000000)⟩⟩, ⟨.polynomial 18, [52, 42, 4, 45, 26], ⟨48, true, (58213/500000)⟩⟩, ⟨.polynomial 19, [13, 37, 48, 45, 29], ⟨139, true, (24849/200000)⟩⟩, ⟨.polynomial 22, [5, 34, 49, 42, 24], ⟨149, true, (101533/1000000)⟩⟩, ⟨.polynomial 20, [46, 17, 33, 55, 18, 52, 20], ⟨369, true, (24459/200000)⟩⟩, ⟨.polynomial 5, [47, 40, 34, 48, 0, 41, 15], ⟨379, true, (25271/200000)⟩⟩, ⟨.polynomial 6, [56, 35, 18, 48, 10, 40, 29], ⟨67, true, (141547/1000000)⟩⟩]
def state13 : List Endpoint := [⟨67, true, (141547/1000000)⟩, ⟨379, true, (25271/200000)⟩, ⟨369, true, (24459/200000)⟩, ⟨149, true, (101533/1000000)⟩, ⟨139, true, (24849/200000)⟩, ⟨48, true, (58213/500000)⟩, ⟨36, true, (133077/1000000)⟩, ⟨378, true, (155967/500000)⟩] ++ kept13
theorem checked13 : replayWithCorners facts clauses kept13 steps13 = some state13 := by
  decide +kernel

def steps14 : List Step := [⟨.polynomial 7, [57, 13, 8, 2, 18, 40, 31], ⟨69, true, (55357/250000)⟩⟩, ⟨.polynomial 25, [59, 38, 56, 8, 7, 16, 25], ⟨346, true, (5867/62500)⟩⟩, ⟨.polynomial 8, [59, 40, 10, 3, 20, 41, 33], ⟨79, true, (144609/1000000)⟩⟩, ⟨.polynomial 9, [58, 2, 47], ⟨49, true, (101857/250000)⟩⟩, ⟨.polynomial 10, [58, 1, 43], ⟨59, true, (330609/1000000)⟩⟩, ⟨.polynomial 11, [13], ⟨13, true, (354151/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 6, 5,1, true⟩, [41, 53, 20, 61, 40, 35], ⟨156, false, (273609/500000)⟩⟩, ⟨.barycentric ⟨(0,4,7), 6, 3,8, false⟩, [30, 52, 7, 62, 63, 58, 14], ⟨368, true, (125957/1000000)⟩⟩]
def state14 : List Endpoint := [⟨368, true, (125957/1000000)⟩, ⟨156, false, (273609/500000)⟩, ⟨13, true, (354151/1000000)⟩, ⟨59, true, (330609/1000000)⟩, ⟨49, true, (101857/250000)⟩, ⟨79, true, (144609/1000000)⟩, ⟨346, true, (5867/62500)⟩, ⟨69, true, (55357/250000)⟩] ++ state13
theorem checked14 : replayWithCorners facts clauses state13 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.barycentric ⟨(0,5,1), 7, 4,8, true⟩, [42, 51, 20, 62, 13, 56, 35], ⟨478, true, (103193/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 0,1, true⟩, [31, 54, 58, 7, 3, 18, 21], ⟨16, true, (30201/125000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 1,9, true⟩, [32, 55, 59, 8, 14, 13, 48], ⟨169, true, (19921/200000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 0,1, true⟩, [41, 50, 12, 37, 5, 19, 64], ⟨17, true, (42269/250000)⟩⟩, ⟨.polynomial 13, [6, 45], ⟨39, true, (72187/250000)⟩⟩, ⟨.polynomial 15, [68, 3, 60], ⟨14, true, (53451/125000)⟩⟩, ⟨.polynomial 0, [68, 2, 57], ⟨15, true, (88769/250000)⟩⟩, ⟨.polynomial 17, [64, 7, 52], ⟨378, true, (311957/1000000)⟩⟩]
def state15 : List Endpoint := [⟨378, true, (311957/1000000)⟩, ⟨15, true, (88769/250000)⟩, ⟨14, true, (53451/125000)⟩, ⟨39, true, (72187/250000)⟩, ⟨17, true, (42269/250000)⟩, ⟨169, true, (19921/200000)⟩, ⟨16, true, (30201/125000)⟩, ⟨478, true, (103193/1000000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.polynomial 24, [74, 6, 10, 71, 51], ⟨36, true, (13451/100000)⟩⟩, ⟨.polynomial 19, [11, 59, 70, 67, 51], ⟨139, true, (6227/50000)⟩⟩, ⟨.polynomial 22, [4, 56, 71, 64, 46], ⟨149, true, (51073/500000)⟩⟩, ⟨.polynomial 20, [68, 15, 55, 77, 20, 74, 42], ⟨369, true, (122939/1000000)⟩⟩, ⟨.polynomial 5, [69, 62, 56, 70, 0, 63, 13], ⟨379, true, (31679/250000)⟩⟩, ⟨.polynomial 6, [78, 57, 16, 70, 8, 62, 51], ⟨67, true, (70957/500000)⟩⟩, ⟨.polynomial 7, [79, 11, 7, 2, 16, 62, 53], ⟨69, true, (111363/500000)⟩⟩, ⟨.polynomial 25, [81, 60, 78, 7, 6, 14, 47], ⟨346, true, (23519/250000)⟩⟩]
def state16 : List Endpoint := [⟨346, true, (23519/250000)⟩, ⟨69, true, (111363/500000)⟩, ⟨67, true, (70957/500000)⟩, ⟨379, true, (31679/250000)⟩, ⟨369, true, (122939/1000000)⟩, ⟨149, true, (51073/500000)⟩, ⟨139, true, (6227/50000)⟩, ⟨36, true, (13451/100000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def kept17 : List Endpoint := [⟨346, true, (23519/250000)⟩, ⟨69, true, (111363/500000)⟩, ⟨67, true, (70957/500000)⟩, ⟨379, true, (31679/250000)⟩, ⟨149, true, (51073/500000)⟩, ⟨139, true, (6227/50000)⟩, ⟨378, true, (311957/1000000)⟩, ⟨15, true, (88769/250000)⟩, ⟨14, true, (53451/125000)⟩, ⟨17, true, (42269/250000)⟩, ⟨16, true, (30201/125000)⟩, ⟨478, true, (103193/1000000)⟩, ⟨13, true, (354151/1000000)⟩, ⟨347, false, (280003/500000)⟩, ⟨47, false, (617791/1000000)⟩, ⟨78, false, (735583/1000000)⟩, ⟨134, false, (721/1000)⟩, ⟨357, true, (149273/1000000)⟩, ⟨17, false, (47399/100000)⟩, ⟨145, false, (140884993/251000000)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨19, false, (43056657/125500000)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨469, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨146, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨34, true, (3905302593403/13805000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked17 : references state16 [0, 1, 2, 3, 5, 6, 8, 9, 10, 12, 14, 15, 18, 46, 47, 48, 49, 50, 52, 53, 54, 55, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84] = some kept17 := by decide +kernel

def steps17 : List Step := [⟨.polynomial 8, [45, 27, 7, 3, 12, 28, 21], ⟨79, true, (145111/1000000)⟩⟩, ⟨.polynomial 9, [44, 2, 34], ⟨49, true, (204363/500000)⟩⟩, ⟨.polynomial 10, [44, 1, 30], ⟨59, true, (331111/1000000)⟩⟩, ⟨.polynomial 11, [10], ⟨13, true, (88769/250000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 6, 5,1, true⟩, [28, 40, 14, 47, 27, 23], ⟨156, false, (68351/125000)⟩⟩, ⟨.barycentric ⟨(0,4,7), 6, 3,8, false⟩, [19, 39, 7, 48, 49, 44, 11], ⟨368, true, (3149/25000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 0,1, true⟩, [19, 40, 43, 6, 2, 14, 15], ⟨16, true, (242899/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 1,9, true⟩, [20, 41, 44, 7, 12, 11, 34], ⟨169, true, (24939/250000)⟩⟩]
def state17 : List Endpoint := [⟨169, true, (24939/250000)⟩, ⟨16, true, (242899/1000000)⟩, ⟨368, true, (3149/25000)⟩, ⟨156, false, (68351/125000)⟩, ⟨13, true, (88769/250000)⟩, ⟨59, true, (331111/1000000)⟩, ⟨49, true, (204363/500000)⟩, ⟨79, true, (145111/1000000)⟩] ++ kept17
theorem checked17 : replayWithCorners facts clauses kept17 steps17 = some state17 := by
  decide +kernel

def steps18 : List Step := [⟨.barycentric ⟨(3,5,9), 7, 0,1, true⟩, [28, 36, 11, 25, 4, 15, 49], ⟨17, true, (169471/1000000)⟩⟩, ⟨.polynomial 13, [5, 31], ⟨39, true, (144751/500000)⟩⟩, ⟨.polynomial 15, [53, 3, 46], ⟨14, true, (428899/1000000)⟩⟩, ⟨.polynomial 0, [53, 2, 43], ⟨15, true, (355471/1000000)⟩⟩, ⟨.polynomial 17, [49, 6, 38], ⟨378, true, (7799/25000)⟩⟩, ⟨.polynomial 24, [59, 6, 9, 56, 37], ⟨36, true, (135109/1000000)⟩⟩, ⟨.polynomial 19, [10, 45, 55, 52, 37], ⟨139, true, (12467/100000)⟩⟩, ⟨.polynomial 22, [4, 42, 56, 50, 33], ⟨149, true, (64/625)⟩⟩]
def state18 : List Endpoint := [⟨149, true, (64/625)⟩, ⟨139, true, (12467/100000)⟩, ⟨36, true, (135109/1000000)⟩, ⟨378, true, (7799/25000)⟩, ⟨15, true, (355471/1000000)⟩, ⟨14, true, (428899/1000000)⟩, ⟨39, true, (144751/500000)⟩, ⟨17, true, (169471/1000000)⟩] ++ state17
theorem checked18 : replayWithCorners facts clauses state17 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.polynomial 20, [53, 14, 41, 62, 19, 59, 30], ⟨369, true, (30797/250000)⟩⟩, ⟨.polynomial 5, [54, 48, 42, 55, 0, 49, 12], ⟨379, true, (63427/500000)⟩⟩, ⟨.polynomial 6, [63, 43, 15, 55, 8, 48, 38], ⟨67, true, (142069/1000000)⟩⟩, ⟨.polynomial 7, [64, 11, 7, 2, 15, 48, 40], ⟨69, true, (55817/250000)⟩⟩, ⟨.polynomial 25, [66, 46, 63, 7, 6, 31, 35], ⟨346, true, (94161/1000000)⟩⟩, ⟨.polynomial 9, [64, 1, 54], ⟨49, true, (102317/250000)⟩⟩, ⟨.polynomial 11, [10], ⟨13, true, (355471/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 6, 5,1, true⟩, [47, 59, 16, 66, 46, 42], ⟨156, false, (546639/1000000)⟩⟩]
def state19 : List Endpoint := [⟨156, false, (546639/1000000)⟩, ⟨13, true, (355471/1000000)⟩, ⟨49, true, (102317/250000)⟩, ⟨346, true, (94161/1000000)⟩, ⟨69, true, (55817/250000)⟩, ⟨67, true, (142069/1000000)⟩, ⟨379, true, (63427/500000)⟩, ⟨369, true, (30797/250000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.barycentric ⟨(0,4,7), 6, 3,8, false⟩, [38, 58, 5, 67, 68, 63, 11], ⟨368, true, (125961/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 0,1, true⟩, [38, 59, 62, 4, 2, 14, 16], ⟨16, true, (243443/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 1,9, true⟩, [39, 60, 63, 5, 11, 10, 53], ⟨169, true, (4991/50000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 0,1, true⟩, [47, 55, 9, 44, 4, 15, 68], ⟨17, true, (33927/200000)⟩⟩, ⟨.polynomial 15, [71, 2, 64], ⟨14, true, (429443/1000000)⟩⟩, ⟨.polynomial 0, [71, 1, 61], ⟨15, true, (71127/200000)⟩⟩, ⟨.polynomial 17, [67, 5, 56], ⟨378, true, (311961/1000000)⟩⟩, ⟨.polynomial 24, [77, 5, 8, 74, 55], ⟨36, true, (67681/500000)⟩⟩]
def state20 : List Endpoint := [⟨36, true, (67681/500000)⟩, ⟨378, true, (311961/1000000)⟩, ⟨15, true, (71127/200000)⟩, ⟨14, true, (429443/1000000)⟩, ⟨17, true, (33927/200000)⟩, ⟨169, true, (4991/50000)⟩, ⟨16, true, (243443/1000000)⟩, ⟨368, true, (125961/1000000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def kept21 : List Endpoint := [⟨36, true, (67681/500000)⟩, ⟨378, true, (311961/1000000)⟩, ⟨15, true, (71127/200000)⟩, ⟨14, true, (429443/1000000)⟩, ⟨17, true, (33927/200000)⟩, ⟨169, true, (4991/50000)⟩, ⟨16, true, (243443/1000000)⟩, ⟨156, false, (546639/1000000)⟩, ⟨13, true, (355471/1000000)⟩, ⟨49, true, (102317/250000)⟩, ⟨379, true, (63427/500000)⟩, ⟨478, true, (103193/1000000)⟩, ⟨347, false, (280003/500000)⟩, ⟨47, false, (617791/1000000)⟩, ⟨78, false, (735583/1000000)⟩, ⟨134, false, (721/1000)⟩, ⟨357, true, (149273/1000000)⟩, ⟨17, false, (47399/100000)⟩, ⟨145, false, (140884993/251000000)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨469, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨146, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨34, true, (3905302593403/13805000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked21 : references state20 [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 14, 43, 45, 46, 47, 48, 49, 50, 51, 52, 53, 55, 56, 57, 58, 59, 60, 61, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 77, 78, 79, 80] = some kept21 := by decide +kernel

def steps21 : List Step := [⟨.polynomial 19, [8, 28, 38, 35, 21], ⟨139, true, (62363/500000)⟩⟩, ⟨.polynomial 22, [4, 26, 39, 33, 18], ⟨149, true, (51253/500000)⟩⟩, ⟨.polynomial 20, [36, 11, 25, 44, 12, 42, 15], ⟨369, true, (123291/1000000)⟩⟩, ⟨.polynomial 5, [37, 31, 26, 38, 0, 32, 10], ⟨379, true, (12691/100000)⟩⟩, ⟨.polynomial 7, [45, 9, 6, 1, 12, 31, 24], ⟨69, true, (111749/500000)⟩⟩, ⟨.polynomial 25, [47, 29, 45, 6, 5, 16, 19], ⟨346, true, (23549/250000)⟩⟩, ⟨.polynomial 9, [46, 1, 36], ⟨49, true, (204749/500000)⟩⟩, ⟨.polynomial 11, [9], ⟨13, true, (71127/200000)⟩⟩]
def state21 : List Endpoint := [⟨13, true, (71127/200000)⟩, ⟨49, true, (204749/500000)⟩, ⟨346, true, (23549/250000)⟩, ⟨69, true, (111749/500000)⟩, ⟨379, true, (12691/100000)⟩, ⟨369, true, (123291/1000000)⟩, ⟨149, true, (51253/500000)⟩, ⟨139, true, (62363/500000)⟩] ++ kept21
theorem checked21 : replayWithCorners facts clauses kept21 steps21 = some state21 := by
  decide +kernel

def steps22 : List Step := [⟨.barycentric ⟨(0,4,1), 6, 5,1, true⟩, [30, 41, 14, 48, 29, 26], ⟨156, false, (68321/125000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 0,1, true⟩, [21, 40, 43, 3, 1, 12, 13], ⟨16, true, (24367/100000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 1,9, true⟩, [22, 41, 44, 4, 9, 8, 35], ⟨169, true, (99847/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 0,1, true⟩, [30, 37, 7, 27, 3, 13, 49], ⟨17, true, (84851/500000)⟩⟩, ⟨.polynomial 15, [52, 2, 45], ⟨14, true, (42967/100000)⟩⟩, ⟨.polynomial 0, [52, 1, 42], ⟨15, true, (177851/500000)⟩⟩, ⟨.polynomial 24, [56, 4, 6, 54, 36], ⟨36, true, (33867/250000)⟩⟩, ⟨.polynomial 20, [49, 8, 38, 57, 11, 55, 28], ⟨369, true, (61667/500000)⟩⟩]
def state22 : List Endpoint := [⟨369, true, (61667/500000)⟩, ⟨36, true, (33867/250000)⟩, ⟨15, true, (177851/500000)⟩, ⟨14, true, (42967/100000)⟩, ⟨17, true, (84851/500000)⟩, ⟨169, true, (99847/1000000)⟩, ⟨16, true, (24367/100000)⟩, ⟨156, false, (68321/125000)⟩] ++ state21
theorem checked22 : replayWithCorners facts clauses state21 steps22 = some state22 := by
  decide +kernel

def steps23 : List Step := [⟨.polynomial 5, [50, 44, 39, 51, 0, 45, 7], ⟨379, true, (63467/500000)⟩⟩, ⟨.polynomial 7, [58, 6, 3, 1, 9, 44, 37], ⟨69, true, (223593/1000000)⟩⟩, ⟨.polynomial 25, [60, 42, 58, 19, 3, 29, 32], ⟨346, true, (94211/1000000)⟩⟩, ⟨.polynomial 9, [59, 1, 49], ⟨49, true, (409593/1000000)⟩⟩, ⟨.polynomial 11, [6], ⟨13, true, (177851/500000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 6, 5,1, true⟩, [43, 54, 11, 61, 42, 39], ⟨156, false, (273269/500000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 0,1, true⟩, [34, 53, 56, 3, 1, 9, 10], ⟨16, true, (243763/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 0,1, true⟩, [42, 49, 6, 39, 2, 9, 61], ⟨17, true, (16973/100000)⟩⟩]
def state23 : List Endpoint := [⟨17, true, (16973/100000)⟩, ⟨16, true, (243763/1000000)⟩, ⟨156, false, (273269/500000)⟩, ⟨13, true, (177851/500000)⟩, ⟨49, true, (409593/1000000)⟩, ⟨346, true, (94211/1000000)⟩, ⟨69, true, (223593/1000000)⟩, ⟨379, true, (63467/500000)⟩] ++ state22
theorem checked23 : replayWithCorners facts clauses state22 steps23 = some state23 := by
  decide +kernel

def kept24 : List Endpoint := [⟨17, true, (16973/100000)⟩, ⟨16, true, (243763/1000000)⟩, ⟨156, false, (273269/500000)⟩, ⟨13, true, (177851/500000)⟩, ⟨49, true, (409593/1000000)⟩, ⟨379, true, (63467/500000)⟩, ⟨47, false, (617791/1000000)⟩, ⟨134, false, (721/1000)⟩, ⟨357, true, (149273/1000000)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨146, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨34, true, (3905302593403/13805000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked24 : references state23 [0, 1, 2, 3, 4, 7, 37, 39, 40, 43, 44, 47, 49, 50, 51, 52, 53, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68] = some kept24 := by decide +kernel

def steps24 : List Step := [⟨.polynomial 15, [25, 1, 18], ⟨14, true, (429763/1000000)⟩⟩, ⟨.polynomial 0, [25, 1, 17], ⟨15, true, (35573/100000)⟩⟩, ⟨.polynomial 20, [21, 6, 13, 29, 7, 27, 8], ⟨369, true, (15419/125000)⟩⟩, ⟨.polynomial 5, [22, 18, 14, 23, 0, 19, 5], ⟨379, true, (3967/31250)⟩⟩, ⟨.polynomial 8, [30, 16, 2, 0, 7, 17, 14], ⟨79, true, (145463/1000000)⟩⟩, ⟨.polynomial 11, [3], ⟨13, true, (35573/100000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 0,1, true⟩, [15, 19, 2, 14, 0, 4, 29], ⟨17, true, (84871/500000)⟩⟩]
def state24 : List Endpoint := [⟨17, true, (84871/500000)⟩, ⟨13, true, (35573/100000)⟩, ⟨79, true, (145463/1000000)⟩, ⟨379, true, (3967/31250)⟩, ⟨369, true, (15419/125000)⟩, ⟨15, true, (35573/100000)⟩, ⟨14, true, (429763/1000000)⟩] ++ kept24
theorem checked24 : replayWithCorners facts clauses kept24 steps24 = some state24 := by
  decide +kernel

def factor0 : Polynomial := [(1,[5]), (-1,[0]), ((-429763/1000000),[])]
def factor1 : Polynomial := [(-1,[5]), (1,[2, 5]), (-1,[2, 3]), ((721/1000),[])]
def factor2 : Polynomial := [(1,[4, 13]), (1,[5, 12]), (-1,[4, 5]), (-1,[12]), ((-93/1000),[])]
def factor3 : Polynomial := [(1,[5, 8]), (-1,[0, 8]), ((-84871/500000),[])]
def factor4 : Polynomial := [(1,[6, 13]), (-1,[2, 13]), (-1,[7, 12]), (1,[2, 7]), ((-15419/125000),[])]
def factor5 : Polynomial := [(1,[9]), (1,[5, 8]), (-1,[5]), (-1,[3, 8]), ((-93/1000),[])]
def factor6 : Polynomial := [(1,[7]), (-1,[0]), (-1,[3, 6]), (1,[0, 6]), ((-93/1000),[])]
def factor7 : Polynomial := [(1,[8, 13]), (-1,[0, 8]), (-1,[9, 12]), (1,[0, 12]), ((-145463/1000000),[])]
def factor8 : Polynomial := [(1,[3]),(-1,[3,1]),(-93/250,[])]
def factor9 : Polynomial := [(-1,[11]), (1,[2, 11]), (1,[3, 10]), (-1,[2, 3]), ((-93/1000),[])]
def factor10 : Polynomial := [(1,[2]),(-1,[4])]
namespace CoordinateRelation11
def rel : Relation := Relation.quad (3,4,5,9) [6, 7] false
end CoordinateRelation11
def factor11 : Polynomial := [((32/125),[]), (-1,[3, 4]), (1,[2, 3]), (1,[4, 13]), (-1,[2, 13]), (-1,[12])]
def factor12 : Polynomial := [(-1,[0, 1]), (1,[0, 2]), ((-93/1000),[])]
def factor13 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor14 : Polynomial := [(1,[5, 12]), (-1,[0, 12]), ((-93/1000),[])]
def factor15 : Polynomial := [(1,[2, 11]), (-1,[1, 11]), ((-93/1000),[])]
def factor16 : Polynomial := [(-1,[6, 13]), (1,[6]), (1,[4, 13]), (1,[7, 12]), (-1,[4, 7]), (-1,[12]), ((-279/1000),[])]
def factor17 : Polynomial := [(-1,[8, 13]), (1,[8]), (1,[4, 13]), (1,[9, 12]), (-1,[4, 9]), (-1,[12]), ((-93/1000),[])]
def factor18 : Polynomial := [(1,[4, 9]), (-1,[0, 4]), (-1,[8]), (1,[0, 8]), ((-93/1000),[])]
namespace CoordinateRelation19
def rel : Relation := Relation.quad (0,5,9,1) [7] false
end CoordinateRelation19
def factor19 : Polynomial := [(1,[4, 13]), (-1,[0, 4]), (-1,[12]), (1,[5, 12]), ((-449/1000),[])]
namespace CoordinateRelation20
def terms : SignedPoly := [(1,[(0,3,1)]),(-1,[(0,5,1)])]
end CoordinateRelation20
def factor20 : Polynomial := [(1,[2, 5]), (-1,[0, 2]), (-1,[4, 5]), (1,[0, 4])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13, factor14, factor15, factor16, factor17, factor18, factor19, factor20]
theorem coordinateFactors_hold (p : UpperPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state24, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
  · have he := hb (⟨14, true, (429763/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,1) true hs (by decide) (by decide +kernel)
    change (((429763/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,1)) at he
    rw [← hsg] at he
    unfold factor0
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨134, false, (721/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,1) true hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (3,4,1)) ≤ (((721/1000):ℚ):ℝ) at he
    rw [← hsg] at he
    unfold factor1
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨159, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,1,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,1,9)) at he
    rw [← hsg] at he
    unfold factor2
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨17, true, (84871/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,7) false hs (by decide) (by decide +kernel)
    change (((84871/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,7)) at he
    rw [← hsg] at he
    unfold factor3
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨369, true, (15419/125000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,6,9) true hs (by decide) (by decide +kernel)
    change (((15419/125000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,6,9)) at he
    rw [← hsg] at he
    unfold factor4
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨147, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,7) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,7)) at he
    rw [← hsg] at he
    unfold factor5
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨46, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,6)) at he
    rw [← hsg] at he
    unfold factor6
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨79, true, (145463/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,7,9) true hs (by decide) (by decide +kernel)
    change (((145463/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,7,9)) at he
    rw [← hsg] at he
    unfold factor7
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.simple_cap_costs.1
    unfold factor8
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    nlinarith only [he]
  · have he := hb (⟨348, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,8) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,8)) at he
    rw [← hsg] at he
    unfold factor9
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.2.2
    unfold factor10
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have hr := quad_cost_clause p.domain hs (3,4,5,9) [6, 7] false (by decide +kernel)
    change Clause.Holds (areaVars W) [(CoordinateRelation11.rel.index facts true).getD []] at hr
    have hel : (CoordinateRelation11.rel.index facts true).getD [] = (CoordinateRelation11.rel.terms.index facts).getD [] := by decide +kernel
    rw [hel] at hr
    have hrel := nonneg_of_index_clause (p := CoordinateRelation11.rel.terms) hs (by decide +kernel) hr
    unfold factor11
    norm_num [CoordinateRelation11.rel,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]
  · have he := hb (⟨23, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,3) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,3)) at he
    rw [← hsg] at he
    unfold factor12
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨12, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,1) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,1)) at he
    rw [← hsg] at he
    unfold factor13
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨19, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,9)) at he
    rw [← hsg] at he
    unfold factor14
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨238, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,8) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,8)) at he
    rw [← hsg] at he
    unfold factor15
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨569, true, (279/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,6,9) false hs (by decide) (by decide +kernel)
    change (((279/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,6,9)) at he
    rw [← hsg] at he
    unfold factor16
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨579, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,7,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,7,9)) at he
    rw [← hsg] at he
    unfold factor17
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨57, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,5,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,5,7)) at he
    rw [← hsg] at he
    unfold factor18
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have hr := quad_cost_clause p.domain hs (0,5,9,1) [7] false (by decide +kernel)
    change Clause.Holds (areaVars W) [(CoordinateRelation19.rel.index facts true).getD []] at hr
    have hel : (CoordinateRelation19.rel.index facts true).getD [] = (CoordinateRelation19.rel.terms.index facts).getD [] := by decide +kernel
    rw [hel] at hr
    have hrel := nonneg_of_index_clause (p := CoordinateRelation19.rel.terms) hs (by decide +kernel) hr
    unfold factor19
    norm_num [CoordinateRelation19.rel,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]
  · have hr := signed_clause hs CoordinateRelation20.terms (by simpa [CoordinateRelation20.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.2.2) (by decide +kernel)
    have hrel := nonneg_of_index_clause (p := CoordinateRelation20.terms) hs (by decide +kernel) hr
    unfold factor20
    norm_num [CoordinateRelation20.terms,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]

def terminalBox : Box := [((61843/500000),(111683/250000)), ((123537/1000000),(286153/500000)), ((52981/100000),(875377/1000000)), ((424433/1000000),(43489/50000)), ((52981/100000),(875377/1000000)), ((553449/1000000),(876309/1000000)), ((86673/250000),(220/251)), ((320947/1000000),(629327/1000000)), ((227923/1000000),(645719/1000000)), ((562981/1000000),(876309/1000000)), ((703447/1000000),1), ((123691/1000000),(31657/55000)), ((123537/1000000),(454977/1000000)), ((361351/500000),1)]

def box0 : Box := [((31/251),(111683/250000)), ((31/251),(31657/55000)), ((529671/1000000),(220/251)), ((23343/55000),(869941/1000000)), ((529671/1000000),(220/251)), ((138317/250000),(220/251)), ((86621/250000),(220/251)), ((320767/1000000),(629477/1000000)), ((14089/62500),(161721/250000)), ((562917/1000000),(220/251)), ((702049/1000000),1), ((31/251),(31657/55000)), ((31/251),(227813/500000)), ((722321/1000000),1)]
def cutGroup0 : List Cut := [⟨0,0,false,(111683/250000)⟩, ⟨0,5,true,(138317/250000)⟩, ⟨1,3,false,(869941/1000000)⟩, ⟨2,13,true,(722321/1000000)⟩, ⟨3,8,true,(14089/62500)⟩, ⟨4,6,true,(86621/250000)⟩, ⟨5,9,true,(562917/1000000)⟩, ⟨6,7,true,(320767/1000000)⟩]
theorem cutCheck0 : refineBox coordinateFactors Stage0.terminalBox cutGroup0 = some box0 := by
  decide +kernel

def box1 : Box := [((61843/500000),(111683/250000)), ((123537/1000000),(114477/200000)), ((529671/1000000),(54713/62500)), ((23343/55000),(869941/1000000)), ((529671/1000000),(54713/62500)), ((138317/250000),(220/251)), ((86621/250000),(220/251)), ((320767/1000000),(629477/1000000)), ((227877/1000000),(161721/250000)), ((562917/1000000),(220/251)), ((703347/1000000),1), ((31/251),(31657/55000)), ((31/251),(91/200)), ((722321/1000000),1)]
def cutGroup1 : List Cut := [⟨7,8,true,(227877/1000000)⟩, ⟨8,1,false,(114477/200000)⟩, ⟨9,2,false,(54713/62500)⟩, ⟨9,10,true,(703347/1000000)⟩, ⟨10,4,false,(54713/62500)⟩, ⟨11,12,false,(91/200)⟩, ⟨12,0,true,(61843/500000)⟩, ⟨13,1,true,(123537/1000000)⟩]
theorem cutCheck1 : refineBox coordinateFactors box0 cutGroup1 = some box1 := by
  decide +kernel

def box2 : Box := [((61843/500000),(111683/250000)), ((123537/1000000),(114477/200000)), ((529671/1000000),(875377/1000000)), ((23343/55000),(43489/50000)), ((529671/1000000),(54713/62500)), ((553449/1000000),(876309/1000000)), ((86621/250000),(220/251)), ((320767/1000000),(629477/1000000)), ((227877/1000000),(161721/250000)), ((562917/1000000),(220/251)), ((703447/1000000),1), ((123691/1000000),(31657/55000)), ((123537/1000000),(91/200)), ((361351/500000),1)]
def cutGroup2 : List Cut := [⟨0,5,true,(553449/1000000)⟩, ⟨14,12,true,(123537/1000000)⟩, ⟨15,11,true,(123691/1000000)⟩, ⟨9,2,false,(875377/1000000)⟩, ⟨9,10,true,(703447/1000000)⟩, ⟨1,3,false,(43489/50000)⟩, ⟨2,5,false,(876309/1000000)⟩, ⟨2,13,true,(361351/500000)⟩]
theorem cutCheck2 : refineBox coordinateFactors box1 cutGroup2 = some box2 := by
  decide +kernel

def box3 : Box := [((61843/500000),(111683/250000)), ((123537/1000000),(114477/200000)), ((529671/1000000),(875377/1000000)), ((23343/55000),(43489/50000)), ((529671/1000000),(875377/1000000)), ((553449/1000000),(876309/1000000)), ((86673/250000),(220/251)), ((320947/1000000),(629327/1000000)), ((227923/1000000),(645719/1000000)), ((562981/1000000),(876309/1000000)), ((703447/1000000),1), ((123691/1000000),(31657/55000)), ((123537/1000000),(91/200)), ((361351/500000),1)]
def cutGroup3 : List Cut := [⟨16,7,false,(629327/1000000)⟩, ⟨17,9,false,(876309/1000000)⟩, ⟨4,6,true,(86673/250000)⟩, ⟨5,9,true,(562981/1000000)⟩, ⟨18,8,false,(645719/1000000)⟩, ⟨6,7,true,(320947/1000000)⟩, ⟨7,8,true,(227923/1000000)⟩, ⟨10,4,false,(875377/1000000)⟩]
theorem cutCheck3 : refineBox coordinateFactors box2 cutGroup3 = some box3 := by
  decide +kernel

def cutGroup4 : List Cut := [⟨8,1,false,(286153/500000)⟩, ⟨8,3,true,(424433/1000000)⟩, ⟨19,4,true,(52981/100000)⟩, ⟨11,12,false,(454977/1000000)⟩, ⟨20,2,true,(52981/100000)⟩]
theorem cutCheck4 : refineBox coordinateFactors box3 cutGroup4 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : UpperPlacement a h b c e f X) (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state24, e.Holds (areaVars W)) :
    terminalBox.Holds (coords a h b c e f X) := by
  have hf := coordinateFactors_hold p hs hb
  have hbox := refineBox_sound hbox hf cutCheck0
  have hbox := refineBox_sound hbox hf cutCheck1
  have hbox := refineBox_sound hbox hf cutCheck2
  have hbox := refineBox_sound hbox hf cutCheck3
  have hbox := refineBox_sound hbox hf cutCheck4
  exact hbox

theorem phaseOne_box (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 2 5)
    (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
    (hEHP : OrientHolds true (Bracket.eval W (4,1,6)))
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds true (Bracket.eval W (0,5,7)))
    (hAEP : OrientHolds true (Bracket.eval W (0,4,6))) : terminalBox.Holds (coords a h b c e f X) := by
  have hs := signs_hold p hc hbox hEHP hEHQ hAFP hAFQ hAEP
  have hx := p.domain.area_vars
  have hr := clauses_hold p hbox hs
  have hb := seeds_hold p hbox hs
  have hstate0 := replayWithCorners_sound hs hx hr hb checked0
  have hstate1 := replayWithCorners_sound hs hx hr hstate0 checked1
  have hstate2 := replayWithCorners_sound hs hx hr hstate1 checked2
  have hkept3 := retain_endpoints hstate2 retainChecked3
  have hstate3 := replayWithCorners_sound hs hx hr hkept3 checked3
  have hstate4 := replayWithCorners_sound hs hx hr hstate3 checked4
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
  exact coordinate_bounds p hbox hs hstate24


end Stage1

theorem bounds_hold (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 2 5)
    (hEHP : OrientHolds true (Bracket.eval W (4,1,6)))
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds true (Bracket.eval W (0,5,7)))
    (hAEP : OrientHolds true (Bracket.eval W (0,4,6))) : Stage1.terminalBox.Holds (coords a h b c e f X) := by
  have hbox := Stage0.phaseOne_box p hc hEHP hEHQ hAFP hAFQ hAEP
  exact Stage1.phaseOne_box p hc hbox hEHP hEHQ hAFP hAFQ hAEP

end Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.CR_FS.BoundsRpmmpp
