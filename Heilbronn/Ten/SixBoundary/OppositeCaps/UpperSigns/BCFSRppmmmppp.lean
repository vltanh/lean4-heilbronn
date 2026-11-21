module

public import Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.BCFS
public import Heilbronn.Ten.SixBoundary.OppositeCaps.SignGeometry
public import Heilbronn.Ten.SixBoundary.OppositeCaps.ExtremeSigns
public import Heilbronn.Ten.SixBoundary.OppositeCaps.LineOrder
public import Heilbronn.Ten.SixBoundary.OppositeCaps.ScalarModel
public import Heilbronn.Ten.SixBoundary.OppositeCaps.SpreadFactors
public import Heilbronn.Ten.SixBoundary.OppositeCaps.Separation
public import Heilbronn.Ten.SixBoundary.OppositeCaps.CaseTree
public import Heilbronn.Ten.OneCorner.CentralPairThreeCaps.PhysicalTerminal
public import Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.BCFSBoundsRppmmm

/-! The scalar contradiction of the BC/FS route Rppmmmppp. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.BC_FS.Rppmmmppp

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

open UpperSigns.BC_FS (base)

namespace Stage0

def facts : List SFact := [Bracket.fact (1,8,7) true, Bracket.fact (7,9,4) false, Bracket.fact (7,8,2) false, Bracket.fact (7,8,0) false, Bracket.fact (6,8,2) false, Bracket.fact (7,8,5) true, Bracket.fact (6,2,1) false, Bracket.fact (6,9,8) false, Bracket.fact (1,6,8) true, Bracket.fact (6,0,3) true, Bracket.fact (5,6,8) true, Bracket.fact (7,0,9) false, Bracket.fact (2,7,4) false, Bracket.fact (4,6,9) false, Bracket.fact (2,1,7) false, Bracket.fact (0,6,9) true, Bracket.fact (0,3,7) true, Bracket.fact (4,1,6) true, Bracket.fact (4,1,7) true, Bracket.fact (0,5,6) false, Bracket.fact (0,5,7) false, Bracket.fact (0,4,6) false, Bracket.fact (0,4,7) true, Bracket.fact (0,6,8) true, Bracket.fact (2,4,6) true] ++ base

theorem signs_hold (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 1 5)
    (hbox : BoundsRppmmm.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hEHP : OrientHolds true (Bracket.eval W (4,1,6)))
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds false (Bracket.eval W (0,5,7)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAEQ : OrientHolds true (Bracket.eval W (0,4,7)))
    (hAPR : OrientHolds true (Bracket.eval W (0,6,8)))
    (hBEP : OrientHolds true (Bracket.eval W (2,4,6))) : AllHold (SFact.Holds W) facts := by
  have hP := p.upper_in_radial_octagon 0 p.upperP
  have hQ := p.upper_in_radial_octagon 1 p.upperQ
  let tb0 := Bracket.fact (4,1,6) true :: Bracket.fact (4,1,7) true :: Bracket.fact (0,5,6) false :: Bracket.fact (0,5,7) false :: Bracket.fact (0,4,6) false :: Bracket.fact (0,4,7) true :: Bracket.fact (0,6,8) true :: Bracket.fact (2,4,6) true :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,6) true hEHP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) true hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) false hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,7) false hAFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,6) false hAEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,7) true hAEQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,8) true hAPR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,4,6) true hBEP, base_holds p hc⟩⟩⟩⟩⟩⟩⟩⟩
  have hf0 : SFact.Holds W (Bracket.fact (0,3,7) true) := by
    apply Bracket.fact_intro (0,3,7) true
    have hl := p.domain.abs_clearance (a := 0) (b := 3) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmm.Stage1.terminalBox 0 3 7 false
            [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((342583278581/6902500000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmm.Stage1.terminalBox 0 6 9 false
            [(-1,[6, 13]), (1,[0, 6]), (1,[7, 12]), (-1,[0, 12])] ((4606319700791/50200000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmm.Stage1.terminalBox 2 1 7 true
            [(-1,[1, 9]), (-1,[5, 8]), (1,[1, 5])] ((8181201766673/125500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb3 := (Bracket.fact (2,1,7) false) :: tb2
  have ht3 : AllHold (SFact.Holds W) tb3 :=
    List.forall_mem_cons.mpr ⟨hf2,ht2⟩
  have hf3 : SFact.Holds W (Bracket.fact (4,6,9) false) := by
    apply Bracket.fact_intro (4,6,9) false
    have hl := p.domain.abs_clearance (a := 4) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmm.Stage1.terminalBox 4 6 9 true
            [(1,[6, 13]), (-1,[3, 6]), (-1,[13]), (-1,[7, 12]), (1,[7]), (1,[3, 12])] ((142564611/196093750000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb4 := (Bracket.fact (4,6,9) false) :: tb3
  have ht4 : AllHold (SFact.Holds W) tb4 :=
    List.forall_mem_cons.mpr ⟨hf3,ht3⟩
  let tb12 := (Bracket.fact (7,8,5) true) :: (Bracket.fact (6,2,1) false) :: (Bracket.fact (6,9,8) false) :: (Bracket.fact (1,6,8) true) :: (Bracket.fact (6,0,3) true) :: (Bracket.fact (5,6,8) true) :: (Bracket.fact (7,0,9) false) :: (Bracket.fact (2,7,4) false) :: tb4
  have ht12 : AllHold (SFact.Holds W) tb12 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨4, .hull 5, .central true, .hull 4, false, false⟩, ⟨6, .central true, .hull 2, .hull 3, false, false⟩, ⟨3, .central false, .hull 2, .hull 5, false, true⟩, ⟨2, .hull 6, .central false, .hull 5, false, true⟩, ⟨3, .central false, .hull 4, .hull 5, false, true⟩, ⟨3, .central false, .hull 3, .hull 5, false, false⟩, ⟨7, .central false, .hull 2, .hull 3, false, false⟩, ⟨5, .hull 6, .central true, .hull 5, false, true⟩]) ht4 (by rfl)
  let tb16 := (Bracket.fact (7,9,4) false) :: (Bracket.fact (7,8,2) false) :: (Bracket.fact (7,8,0) false) :: (Bracket.fact (6,8,2) false) :: tb12
  have ht16 : AllHold (SFact.Holds W) tb16 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨1, .central false, .hull 2, .hull 3, false, false⟩, ⟨0, .central true, .hull 3, .hull 4, false, false⟩, ⟨1, .central true, .hull 2, .hull 3, false, false⟩, ⟨4, .central true, .hull 2, .hull 3, false, false⟩]) ht12 (by rfl)
  have hf16 : SFact.Holds W (Bracket.fact (1,8,7) true) := by
    have hp : InTriangle (W 6) (W 8) (W 1) (W 3) := ⟨Bracket.read_sound (b := (8,1,6)) (sg := true) ht16 (by decide), Bracket.read_sound (b := (1,3,6)) (sg := true) ht16 (by decide), Bracket.read_sound (b := (3,8,6)) (sg := true) ht16 (by decide)⟩
    have hout : ¬ InTriangle (W 7) (W 8) (W 1) (W 3) := by
      intro hq
      have hc := p.two_triangle_cost (i := 3) (j := 7) (k := 2) (by decide) (by decide) (by decide) hp hq
      have hcap := p.long_triangle_caps.2.2.2.2.2.2.1
      rw [sarea_cycle (V 2) (V 3) (V 7)] at hc
      exact (hcap.trans (by norm_num : (69/100:ℝ) < 347/500)).not_ge hc
    have h := negative_of_triangle_outside hout
      (p.actual_noncollinear 8 1 7 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (1,3,7)) (sg := true) ht16 (by decide)) (Bracket.read_sound (b := (3,8,7)) (sg := true) ht16 (by decide))
    apply Bracket.fact_intro (1,8,7) true
    change 0 < sarea (W 1) (W 8) (W 7)
    rw [sarea_swap₁₂]
    exact neg_pos.mpr h
  let tb17 := (Bracket.fact (1,8,7) true) :: tb16
  have ht17 : AllHold (SFact.Holds W) tb17 :=
    List.forall_mem_cons.mpr ⟨hf16,ht16⟩
  exact ht17

def seeds : List Endpoint := [⟨149, false, (23253/50000)⟩, ⟨139, false, (8618742594109/12550000000000)⟩, ⟨138, false, (69/100)⟩, ⟨137, false, (1534490538149/2510000000000)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨259, false, (189/251)⟩, ⟨125, false, (26224608419/31500500000)⟩, ⟨249, false, (220/251)⟩, ⟨247, false, (15907728801649/25100000000000)⟩, ⟨124, false, (220/251)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (411891945741/627500000000)⟩, ⟨38, false, (31657/55000)⟩, ⟨28, false, (31657/55000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨679, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨148, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨137, true, (279/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (31/251)⟩, ⟨279, true, (93/1000)⟩, ⟨278, true, (279/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨247, true, (279/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (279/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨234, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨14, true, (279/1000)⟩, ⟨38, true, (279/1000)⟩, ⟨37, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : UpperPlacement a h b c e f X) (hbox : BoundsRppmmm.Stage1.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (4,1,9) false (23253/50000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmm.Stage1.terminalBox 4 1 9 false
              [(1,[13]), (1,[5, 12]), (-1,[5]), (-1,[3, 12])] ((23253/50000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,1,9) false (8618742594109/12550000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmm.Stage1.terminalBox 3 1 9 false
              [(1,[2, 13]), (1,[5, 12]), (-1,[2, 5])] ((8618742594109/12550000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,1,8) false (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.2.2.2.2.2.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cap_seed hs (3,1,7) false (1534490538149/2510000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmm.Stage1.terminalBox 3 1 7 false
              [(1,[2, 9]), (1,[5, 8]), (-1,[2, 5])] ((1534490538149/2510000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,1) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmm.Stage1.terminalBox 3 5 1 true
              [(1,[4, 5]), (-1,[2, 5]), (1,[2])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,1) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmm.Stage1.terminalBox 3 4 1 true
              [(1,[5]), (-1,[2, 5]), (1,[2, 3])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,9) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmm.Stage1.terminalBox 2 5 9 true
              [(1,[4, 13]), (-1,[1, 13]), (-1,[12]), (1,[1])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,1) true (26224608419/31500500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmm.Stage1.terminalBox 2 5 1 true
              [(1,[4, 5]), (-1,[1, 5]), (1,[1])] ((26224608419/31500500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,9) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmm.Stage1.terminalBox 2 4 9 true
              [(1,[13]), (-1,[1, 13]), (-1,[3, 12]), (1,[1, 3])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,7) true (15907728801649/25100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmm.Stage1.terminalBox 2 4 7 true
              [(1,[9]), (-1,[1, 9]), (-1,[3, 8]), (1,[1, 3])] ((15907728801649/25100000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,1) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmm.Stage1.terminalBox 2 4 1 true
              [(1,[5]), (-1,[1, 5]), (1,[1, 3])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,1) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmm.Stage1.terminalBox 0 4 1 true
              [(1,[5]), (-1,[0])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,5) true (411891945741/627500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmm.Stage1.terminalBox 0 4 5 true
              [(1,[]), (-1,[0]), (-1,[3, 4]), (1,[0, 4])] ((411891945741/627500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,8) true (31657/55000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmm.Stage1.terminalBox 0 3 8 true
              [(1,[2, 11]), (-1,[0, 2]), (1,[0, 10])] ((31657/55000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,8) true (31657/55000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmm.Stage1.terminalBox 0 2 8 true
              [(1,[1, 11]), (-1,[0, 1]), (1,[0, 10])] ((31657/55000))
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
    cost_seed p.domain hs (6,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (4,5,1) true (31/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmm.Stage1.terminalBox 4 5 1 false
              [(-1,[4, 5]), (1,[3, 4]), (1,[5]), (-1,[])] ((-31/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,7) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,1) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,1) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,4,5) true (31/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmm.Stage1.terminalBox 3 4 5 false
              [(-1,[]), (1,[2]), (1,[3, 4]), (-1,[2, 3])] ((-31/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,7,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,9) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,1) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,4) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,8) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,5) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def rel : Relation := Relation.fan (2,4,1) 6
def clause : Clause := [[(1,[124]), (-1,[246]), (-1,[146]), (-1,[126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C0

namespace C1
def rel : Relation := Relation.fan (2,4,1) 7
def clause : Clause := [[(1,[124]), (-1,[247]), (-1,[147]), (-1,[127])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.fan (3,4,1) 7
def clause : Clause := [[(1,[134]), (-1,[347]), (-1,[147]), (-1,[137])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.plucker ⟨2,0,3,4,1⟩
def clause : Clause := [[(-1,[23, 124]), (1,[24, 123]), (-1,[12, 234])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨2,4,6,7,9⟩
def clause : Clause := [[(-1,[246, 279]), (1,[247, 269]), (-1,[249, 267])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨3,2,4,1,8⟩
def clause : Clause := [[(1,[234, 138]), (-1,[123, 348]), (-1,[238, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨3,5,1,6,7⟩
def clause : Clause := [[(-1,[135, 367]), (1,[356, 137]), (-1,[357, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨4,2,3,1,7⟩
def clause : Clause := [[(-1,[234, 147]), (1,[124, 347]), (-1,[247, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨1,0,2,3,4⟩
def clause : Clause := [[(-1,[12, 134]), (1,[13, 124]), (-1,[14, 123])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨1,0,2,4,9⟩
def clause : Clause := [[(-1,[12, 149]), (1,[14, 129]), (-1,[19, 124])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨1,0,3,5,9⟩
def clause : Clause := [[(-1,[13, 159]), (1,[15, 139]), (-1,[19, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.plucker ⟨1,2,3,4,7⟩
def clause : Clause := [[(-1,[123, 147]), (-1,[124, 137]), (1,[127, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.plucker ⟨7,0,3,4,1⟩
def clause : Clause := [[(-1,[37, 147]), (-1,[47, 137]), (1,[17, 347])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.plucker ⟨7,2,4,1,8⟩
def clause : Clause := [[(-1,[247, 178]), (1,[127, 478]), (-1,[278, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.plucker ⟨9,2,4,5,1⟩
def clause : Clause := [[(-1,[249, 159]), (1,[259, 149]), (-1,[129, 459])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.six 0 6 3 4 1 8
def clause : Clause := [[(-1,[134, 68]), (-1,[148, 36]), (1,[138, 46]), (-1,[348, 16])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.six 2 6 3 4 1 7
def clause : Clause := [[(-1,[134, 267]), (-1,[147, 236]), (-1,[137, 246]), (1,[347, 126])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.six 3 6 2 4 1 7
def clause : Clause := [[(-1,[124, 367]), (-1,[147, 236]), (1,[127, 346]), (-1,[247, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.six 4 1 2 6 7 9
def clause : Clause := [[(-1,[267, 149]), (-1,[679, 124]), (1,[279, 146]), (-1,[269, 147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.six 6 7 2 4 1 9
def clause : Clause := [[(-1,[124, 679]), (-1,[149, 267]), (-1,[129, 467]), (1,[249, 167])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.six 6 7 3 4 5 1
def clause : Clause := [[(-1,[345, 167]), (-1,[145, 367]), (1,[135, 467]), (-1,[134, 567])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.six 6 8 0 2 4 1
def clause : Clause := [[(1,[24, 168]), (-1,[124, 68]), (-1,[14, 268]), (-1,[12, 468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.affine (0,2,4,6)
def clause : Clause := [[(1,[24]), (-1,[46]), (-1,[26]), (-1,[246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.affine (0,4,1,7)
def clause : Clause := [[(1,[14]), (-1,[17]), (-1,[47]), (-1,[147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.affine (2,4,1,6)
def clause : Clause := [[(1,[124]), (-1,[126]), (-1,[246]), (-1,[146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.affine (2,4,1,7)
def clause : Clause := [[(1,[124]), (-1,[127]), (-1,[247]), (-1,[147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.affine (2,4,6,7)
def clause : Clause := [[(-1,[246]), (-1,[267]), (1,[247]), (-1,[467])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.affine (3,4,1,7)
def clause : Clause := [[(1,[134]), (-1,[137]), (-1,[347]), (-1,[147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.affine (3,1,6,7)
def clause : Clause := [[(-1,[136]), (-1,[367]), (1,[137]), (-1,[167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.affine (3,1,6,8)
def clause : Clause := [[(-1,[136]), (-1,[368]), (1,[138]), (-1,[168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.affine (4,1,7,8)
def clause : Clause := [[(-1,[147]), (-1,[478]), (1,[148]), (-1,[178])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.supportPent (3,2,0,1,7) false
def clause : Clause := [(rel.index facts true).getD []]
end C31

namespace C32
def rel : Relation := Relation.supportPent (2,3,8,4,7) true
def clause : Clause := [(rel.index facts true).getD []]
end C32

namespace C33
def terms : SignedPoly := [(1,[(0,3,1)]),(-1,[(0,5,1)])]
def clause : Clause := [(terms.index facts).getD []]
end C33

namespace C34
def terms : SignedPoly := [(1,[]),(-1,[(1,3,4)]),(-1,[(1,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C34

namespace C35
def terms : SignedPoly := [(1,[]),(-1,[(1,3,5)]),(-1,[(3,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C35

namespace C36
def rel : Relation := Relation.fan (0,4,1) 7
def clause : Clause := [[(1,[14]), (-1,[47]), (-1,[147]), (-1,[17])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.fan (2,4,7) 6
def clause : Clause := [[(1,[247]), (-1,[246]), (-1,[467]), (-1,[267])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C37

namespace C38
def rel : Relation := Relation.fan (3,1,7) 6
def clause : Clause := [[(1,[137]), (-1,[136]), (-1,[167]), (-1,[367])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C38

namespace C39
def rel : Relation := Relation.fan (4,1,8) 7
def clause : Clause := [[(1,[148]), (-1,[147]), (-1,[178]), (-1,[478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C39

namespace C40
def rel : Relation := Relation.fan (5,6,9) 7
def clause : Clause := [[(1,[569]), (-1,[567]), (-1,[679]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C40

namespace C41
def rel : Relation := Relation.plucker ⟨3,0,5,1,6⟩
def clause : Clause := [[(-1,[35, 136]), (-1,[13, 356]), (1,[36, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C41

namespace C42
def rel : Relation := Relation.plucker ⟨1,3,4,5,7⟩
def clause : Clause := [[(1,[134, 157]), (-1,[135, 147]), (-1,[137, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C42

namespace C43
def rel : Relation := Relation.six 4 1 3 5 6 7
def clause : Clause := [[(-1,[356, 147]), (-1,[567, 134]), (-1,[367, 145]), (1,[357, 146])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C43

namespace C44
def rel : Relation := Relation.affine (0,3,6,8)
def clause : Clause := [[(-1,[36]), (-1,[68]), (1,[38]), (-1,[368])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C44

namespace C45
def rel : Relation := Relation.affine (2,4,6,9)
def clause : Clause := [[(-1,[246]), (-1,[269]), (1,[249]), (-1,[469])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C45

namespace C46
def rel : Relation := Relation.affine (3,4,1,6)
def clause : Clause := [[(1,[134]), (-1,[136]), (-1,[346]), (-1,[146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C46

namespace C47
def rel : Relation := Relation.affine (4,6,7,9)
def clause : Clause := [[(-1,[467]), (-1,[479]), (1,[469]), (-1,[679])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C47

namespace C48
def rel : Relation := Relation.fan (0,2,4) 6
def clause : Clause := [[(1,[24]), (-1,[26]), (-1,[246]), (-1,[46])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C48

namespace C49
def rel : Relation := Relation.fan (3,1,8) 6
def clause : Clause := [[(1,[138]), (-1,[136]), (-1,[168]), (-1,[368])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C49

namespace C50
def rel : Relation := Relation.plucker ⟨4,2,1,7,9⟩
def clause : Clause := [[(1,[124, 479]), (-1,[247, 149]), (-1,[249, 147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C50

namespace C51
def rel : Relation := Relation.plucker ⟨6,2,3,4,7⟩
def clause : Clause := [[(1,[236, 467]), (-1,[246, 367]), (-1,[267, 346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C51

namespace C52
def rel : Relation := Relation.plucker ⟨7,2,3,4,1⟩
def clause : Clause := [[(-1,[237, 147]), (-1,[247, 137]), (1,[127, 347])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C52

namespace C53
def rel : Relation := Relation.six 2 6 3 4 1 8
def clause : Clause := [[(1,[134, 268]), (-1,[148, 236]), (-1,[138, 246]), (-1,[348, 126])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C53

namespace C54
def rel : Relation := Relation.six 3 6 0 2 4 1
def clause : Clause := [[(-1,[24, 136]), (1,[124, 36]), (-1,[14, 236]), (-1,[12, 346])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C54

namespace C55
def rel : Relation := Relation.affine (0,2,6,8)
def clause : Clause := [[(-1,[26]), (-1,[68]), (1,[28]), (-1,[268])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C55

namespace C56
def rel : Relation := Relation.affine (2,3,6,7)
def clause : Clause := [[(-1,[236]), (-1,[267]), (1,[237]), (-1,[367])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C56

namespace C57
def rel : Relation := Relation.fan (3,4,1) 6
def clause : Clause := [[(1,[134]), (-1,[346]), (-1,[146]), (-1,[136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C57

namespace C58
def rel : Relation := Relation.plucker ⟨7,2,4,6,9⟩
def clause : Clause := [[(-1,[247, 679]), (-1,[267, 479]), (1,[279, 467])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C58

namespace C59
def rel : Relation := Relation.plucker ⟨3,1,6,7,8⟩
def clause : Clause := [[(-1,[136, 378]), (1,[137, 368]), (-1,[138, 367])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C59

namespace C60
def rel : Relation := Relation.plucker ⟨2,0,4,6,7⟩
def clause : Clause := [[(-1,[24, 267]), (1,[26, 247]), (-1,[27, 246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C60

namespace C61
def rel : Relation := Relation.affine (5,1,6,7)
def clause : Clause := [[(1,[156]), (-1,[567]), (-1,[157]), (-1,[167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C61

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause]
theorem clauses_hold (p : UpperPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel true (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel true (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel true (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel true (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel false (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel true (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel true (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel false (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel false (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel false (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel false (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel true (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel false (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel false (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel true (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel false (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel false (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel true (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel true (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel false (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel false (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel true (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel true (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel true (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel true (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel true (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel false (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel true (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel true (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel true (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel false (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (3,2,0,1,7) false (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (2,3,8,4,7) true (by decide +kernel) (by decide +kernel),
    signed_clause hs C33.terms (by simpa [C33.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.2.2) (by decide +kernel),
    signed_clause hs C34.terms (by
      have h := p.upper_area.1
      norm_num [C34.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    signed_clause hs C35.terms (by
      have h := p.upper_area.2
      norm_num [C35.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel true (by decide) (by decide +kernel)),
    (by rw [← C37.index_eq]; exact equation_clause hs C37.rel true (by decide) (by decide +kernel)),
    (by rw [← C38.index_eq]; exact equation_clause hs C38.rel false (by decide) (by decide +kernel)),
    (by rw [← C39.index_eq]; exact equation_clause hs C39.rel true (by decide) (by decide +kernel)),
    (by rw [← C40.index_eq]; exact equation_clause hs C40.rel false (by decide) (by decide +kernel)),
    (by rw [← C41.index_eq]; exact equation_clause hs C41.rel false (by decide) (by decide +kernel)),
    (by rw [← C42.index_eq]; exact equation_clause hs C42.rel false (by decide) (by decide +kernel)),
    (by rw [← C43.index_eq]; exact equation_clause hs C43.rel false (by decide) (by decide +kernel)),
    (by rw [← C44.index_eq]; exact equation_clause hs C44.rel false (by decide) (by decide +kernel)),
    (by rw [← C45.index_eq]; exact equation_clause hs C45.rel false (by decide) (by decide +kernel)),
    (by rw [← C46.index_eq]; exact equation_clause hs C46.rel true (by decide) (by decide +kernel)),
    (by rw [← C47.index_eq]; exact equation_clause hs C47.rel true (by decide) (by decide +kernel)),
    (by rw [← C48.index_eq]; exact equation_clause hs C48.rel true (by decide) (by decide +kernel)),
    (by rw [← C49.index_eq]; exact equation_clause hs C49.rel false (by decide) (by decide +kernel)),
    (by rw [← C50.index_eq]; exact equation_clause hs C50.rel true (by decide) (by decide +kernel)),
    (by rw [← C51.index_eq]; exact equation_clause hs C51.rel true (by decide) (by decide +kernel)),
    (by rw [← C52.index_eq]; exact equation_clause hs C52.rel false (by decide) (by decide +kernel)),
    (by rw [← C53.index_eq]; exact equation_clause hs C53.rel false (by decide) (by decide +kernel)),
    (by rw [← C54.index_eq]; exact equation_clause hs C54.rel false (by decide) (by decide +kernel)),
    (by rw [← C55.index_eq]; exact equation_clause hs C55.rel false (by decide) (by decide +kernel)),
    (by rw [← C56.index_eq]; exact equation_clause hs C56.rel false (by decide) (by decide +kernel)),
    (by rw [← C57.index_eq]; exact equation_clause hs C57.rel true (by decide) (by decide +kernel)),
    (by rw [← C58.index_eq]; exact equation_clause hs C58.rel true (by decide) (by decide +kernel)),
    (by rw [← C59.index_eq]; exact equation_clause hs C59.rel false (by decide) (by decide +kernel)),
    (by rw [← C60.index_eq]; exact equation_clause hs C60.rel true (by decide) (by decide +kernel)),
    (by rw [← C61.index_eq]; exact equation_clause hs C61.rel true (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [10, 46, 43], ⟨146, false, (138099/200000)⟩⟩, ⟨.polynomial 1, [11, 46, 27], ⟨127, false, (100899/200000)⟩⟩, ⟨.polynomial 2, [7, 34, 28], ⟨347, false, (100899/200000)⟩⟩, ⟨.polynomial 3, [68, 50, 67, 54, 19], ⟨123, true, (106073/1000000)⟩⟩, ⟨.polynomial 4, [50, 43, 48, 46, 13], ⟨269, true, (28871/250000)⟩⟩, ⟨.polynomial 5, [1, 41, 53, 42, 7], ⟨234, true, (21567/200000)⟩⟩, ⟨.polynomial 6, [41, 37, 40, 39, 9], ⟨356, true, (2993/25000)⟩⟩, ⟨.polynomial 7, [1, 33, 52, 44, 17], ⟨347, true, (232351/1000000)⟩⟩]
def state0 : List Endpoint := [⟨347, true, (232351/1000000)⟩, ⟨356, true, (2993/25000)⟩, ⟨234, true, (21567/200000)⟩, ⟨269, true, (28871/250000)⟩, ⟨123, true, (106073/1000000)⟩, ⟨347, false, (100899/200000)⟩, ⟨127, false, (100899/200000)⟩, ⟨146, false, (138099/200000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [72, 45, 66, 4, 18], ⟨13, true, (107401/1000000)⟩⟩, ⟨.polynomial 9, [73, 33, 63, 56, 20], ⟨129, true, (243/2500)⟩⟩, ⟨.polynomial 10, [1, 31, 64, 45, 11], ⟨15, true, (4341/40000)⟩⟩, ⟨.polynomial 11, [7, 37, 58, 43, 16], ⟨127, true, (58041/250000)⟩⟩, ⟨.polynomial 12, [72, 38, 69, 44, 9], ⟨17, true, (102863/1000000)⟩⟩, ⟨.polynomial 13, [58, 31, 53, 39, 11], ⟨478, true, (102863/1000000)⟩⟩, ⟨.polynomial 14, [58, 35, 4, 41, 20], ⟨149, true, (97719/1000000)⟩⟩, ⟨.polynomial 15, [52, 67, 40, 76, 51, 70, 17], ⟨46, true, (71839/500000)⟩⟩]
def state1 : List Endpoint := [⟨46, true, (71839/500000)⟩, ⟨149, true, (97719/1000000)⟩, ⟨478, true, (102863/1000000)⟩, ⟨17, true, (102863/1000000)⟩, ⟨127, true, (58041/250000)⟩, ⟨15, true, (4341/40000)⟩, ⟨129, true, (243/2500)⟩, ⟨13, true, (107401/1000000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 16, [53, 58, 42, 66, 48, 62, 13], ⟨126, true, (196509/1000000)⟩⟩, ⟨.polynomial 17, [64, 48, 43, 67, 62, 50, 15], ⟨346, true, (196509/1000000)⟩⟩, ⟨.polynomial 18, [60, 3, 35, 65, 13, 44, 17], ⟨279, true, (122187/1000000)⟩⟩, ⟨.polynomial 19, [66, 36, 4, 61, 9, 42, 27], ⟨167, true, (47159/500000)⟩⟩, ⟨.polynomial 20, [58, 0, 49, 51, 57, 40, 24], ⟨467, true, (100031/1000000)⟩⟩, ⟨.polynomial 21, [68, 73, 79, 62, 85, 43, 37], ⟨168, true, (71839/500000)⟩⟩, ⟨.polynomial 22, [85, 6, 68], ⟨24, true, (164839/500000)⟩⟩, ⟨.polynomial 23, [80, 10, 49], ⟨14, true, (288863/1000000)⟩⟩]
def state2 : List Endpoint := [⟨14, true, (288863/1000000)⟩, ⟨24, true, (164839/500000)⟩, ⟨168, true, (71839/500000)⟩, ⟨467, true, (100031/1000000)⟩, ⟨167, true, (47159/500000)⟩, ⟨279, true, (122187/1000000)⟩, ⟨346, true, (196509/1000000)⟩, ⟨126, true, (196509/1000000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 24, [34, 70, 7], ⟨146, false, (293493/500000)⟩⟩, ⟨.polynomial 25, [35, 13, 51], ⟨247, false, (551331/1000000)⟩⟩, ⟨.polynomial 26, [72, 68, 5], ⟨247, true, (286031/1000000)⟩⟩, ⟨.polynomial 27, [32, 19, 53], ⟨137, false, (68893/125000)⟩⟩, ⟨.polynomial 28, [61, 59, 8], ⟨137, true, (140159/500000)⟩⟩, ⟨.polynomial 29, [62, 59, 7], ⟨138, true, (164839/500000)⟩⟩, ⟨.polynomial 30, [56, 16, 48], ⟨148, true, (288863/1000000)⟩⟩, ⟨.polynomial 31, [80, 3], ⟨123, true, (8043/62500)⟩⟩]
def state3 : List Endpoint := [⟨123, true, (8043/62500)⟩, ⟨148, true, (288863/1000000)⟩, ⟨138, true, (164839/500000)⟩, ⟨137, true, (140159/500000)⟩, ⟨137, false, (68893/125000)⟩, ⟨247, true, (286031/1000000)⟩, ⟨247, false, (551331/1000000)⟩, ⟨146, false, (293493/500000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def kept4 : List Endpoint := [⟨123, true, (8043/62500)⟩, ⟨148, true, (288863/1000000)⟩, ⟨138, true, (164839/500000)⟩, ⟨137, true, (140159/500000)⟩, ⟨247, true, (286031/1000000)⟩, ⟨247, false, (551331/1000000)⟩, ⟨146, false, (293493/500000)⟩, ⟨14, true, (288863/1000000)⟩, ⟨24, true, (164839/500000)⟩, ⟨279, true, (122187/1000000)⟩, ⟨346, true, (196509/1000000)⟩, ⟨126, true, (196509/1000000)⟩, ⟨46, true, (71839/500000)⟩, ⟨149, true, (97719/1000000)⟩, ⟨478, true, (102863/1000000)⟩, ⟨17, true, (102863/1000000)⟩, ⟨127, true, (58041/250000)⟩, ⟨15, true, (4341/40000)⟩, ⟨356, true, (2993/25000)⟩, ⟨149, false, (23253/50000)⟩, ⟨138, false, (69/100)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨259, false, (189/251)⟩, ⟨125, false, (26224608419/31500500000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (411891945741/627500000000)⟩, ⟨38, false, (31657/55000)⟩, ⟨28, false, (31657/55000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨679, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨268, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (279/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨38, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked4 : references state3 [0, 1, 2, 3, 5, 6, 7, 8, 9, 13, 14, 15, 16, 17, 18, 19, 20, 21, 25, 32, 34, 36, 37, 38, 39, 40, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 58, 59, 60, 61, 63, 65, 67, 68, 69, 73, 74, 76, 78, 79, 80, 81, 82, 84, 85, 86, 88, 89, 91, 93, 94, 95, 96, 97] = some kept4 := by decide +kernel

def steps4 : List Step := [⟨.polynomial 32, [53, 5], ⟨234, true, (128637/1000000)⟩⟩, ⟨.polynomial 33, [18], ⟨13, true, (4341/40000)⟩⟩, ⟨.polynomial 34, [48], ⟨145, false, (153/500)⟩⟩, ⟨.polynomial 35, [47], ⟨345, false, (153/500)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 0,5, false⟩, [36, 54, 16, 67, 35, 32], ⟨56, false, (74059/125000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 3,8, false⟩, [37, 55, 17, 68, 65, 57, 50], ⟨368, true, (118069/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,1, false⟩, [36, 53, 61, 69, 13, 57, 7], ⟨146, true, (354323/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [37, 54, 62, 70, 66, 11, 21], ⟨467, true, (62891/500000)⟩⟩]
def state4 : List Endpoint := [⟨467, true, (62891/500000)⟩, ⟨146, true, (354323/1000000)⟩, ⟨368, true, (118069/1000000)⟩, ⟨56, false, (74059/125000)⟩, ⟨345, false, (153/500)⟩, ⟨145, false, (153/500)⟩, ⟨13, true, (4341/40000)⟩, ⟨234, true, (128637/1000000)⟩] ++ kept4
theorem checked4 : replayWithCorners facts clauses kept4 steps4 = some state4 := by
  decide +kernel

def steps5 : List Step := [⟨.barycentric ⟨(0,3,8), 6, 1,7, true⟩, [37, 2, 63, 69, 23, 11, 42], ⟨167, true, (125289/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 3,5, false⟩, [4, 45, 65, 67, 71, 27], ⟨357, true, (127729/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [36, 3, 21, 60, 62, 55, 12], ⟨368, true, (3691/31250)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 4,9, true⟩, [37, 4, 22, 61, 36, 30], ⟨469, false, (636331/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 2,1, false⟩, [38, 50, 28, 16, 38], ⟨127, false, (62183/125000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,4, false⟩, [39, 51, 29, 17, 12, 59], ⟨347, true, (1921/8000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,1, false⟩, [40, 52, 30, 18, 14, 36], ⟨137, false, (483809/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 4,9, false⟩, [41, 53, 31, 19, 64, 28], ⟨479, true, (4221/40000)⟩⟩]
def state5 : List Endpoint := [⟨479, true, (4221/40000)⟩, ⟨137, false, (483809/1000000)⟩, ⟨347, true, (1921/8000)⟩, ⟨127, false, (62183/125000)⟩, ⟨469, false, (636331/1000000)⟩, ⟨368, true, (3691/31250)⟩, ⟨357, true, (127729/1000000)⟩, ⟨167, true, (125289/1000000)⟩] ++ state4
theorem checked5 : replayWithCorners facts clauses state4 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.barycentric ⟨(2,4,7), 6, 0,1, true⟩, [21, 8, 64, 66, 80, 23, 31], ⟨16, true, (63851/500000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 2,9, true⟩, [22, 9, 65, 67, 66, 26], ⟨269, true, (34419/250000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 0,2, false⟩, [40, 11, 61, 28, 83, 26, 82], ⟨26, true, (3691/31250)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 5,1, true⟩, [41, 12, 62, 29, 40, 16], ⟨156, false, (309727/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 2,4, true⟩, [42, 58, 23, 6, 19, 46], ⟨247, false, (61191/125000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 3,4, true⟩, [43, 59, 24, 7, 43], ⟨347, false, (503177/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,1, false⟩, [44, 60, 25, 8, 66, 63], ⟨157, true, (22627/200000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 4,8, true⟩, [44, 0, 26, 13, 68, 63, 24], ⟨478, true, (60771/500000)⟩⟩]
def state6 : List Endpoint := [⟨478, true, (60771/500000)⟩, ⟨157, true, (22627/200000)⟩, ⟨347, false, (503177/1000000)⟩, ⟨247, false, (61191/125000)⟩, ⟨156, false, (309727/500000)⟩, ⟨26, true, (3691/31250)⟩, ⟨269, true, (34419/250000)⟩, ⟨16, true, (63851/500000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.barycentric ⟨(3,7,1), 6, 3,5, false⟩, [9, 15, 66, 67, 68, 14], ⟨356, true, (39489/250000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 4,8, true⟩, [10, 16, 67, 68, 70, 26, 1], ⟨468, true, (17017/125000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [32, 17, 18, 64, 65, 63, 61], ⟨579, true, (122469/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 0,1, true⟩, [15, 60, 11, 19, 34, 10, 84], ⟨17, true, (6369/50000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 2,9, true⟩, [16, 61, 12, 20, 77, 10], ⟨279, true, (124259/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 3,5, false⟩, [9, 20, 65, 6, 73, 4], ⟨357, true, (1663/12500)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 4,8, true⟩, [10, 21, 66, 7, 70, 31, 4], ⟨478, true, (130283/1000000)⟩⟩, ⟨.polynomial 36, [90, 3, 69], ⟨14, true, (15669/50000)⟩⟩]
def state7 : List Endpoint := [⟨14, true, (15669/50000)⟩, ⟨478, true, (130283/1000000)⟩, ⟨357, true, (1663/12500)⟩, ⟨279, true, (124259/1000000)⟩, ⟨17, true, (6369/50000)⟩, ⟨579, true, (122469/1000000)⟩, ⟨468, true, (17017/125000)⟩, ⟨356, true, (39489/250000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def kept8 : List Endpoint := [⟨14, true, (15669/50000)⟩, ⟨478, true, (130283/1000000)⟩, ⟨357, true, (1663/12500)⟩, ⟨279, true, (124259/1000000)⟩, ⟨17, true, (6369/50000)⟩, ⟨579, true, (122469/1000000)⟩, ⟨468, true, (17017/125000)⟩, ⟨356, true, (39489/250000)⟩, ⟨347, false, (503177/1000000)⟩, ⟨247, false, (61191/125000)⟩, ⟨26, true, (3691/31250)⟩, ⟨16, true, (63851/500000)⟩, ⟨137, false, (483809/1000000)⟩, ⟨127, false, (62183/125000)⟩, ⟨368, true, (3691/31250)⟩, ⟨167, true, (125289/1000000)⟩, ⟨467, true, (62891/500000)⟩, ⟨345, false, (153/500)⟩, ⟨145, false, (153/500)⟩, ⟨13, true, (4341/40000)⟩, ⟨123, true, (8043/62500)⟩, ⟨146, false, (293493/500000)⟩, ⟨149, true, (97719/1000000)⟩, ⟨138, false, (69/100)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨259, false, (189/251)⟩, ⟨125, false, (26224608419/31500500000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨14, false, (189/251)⟩, ⟨38, false, (31657/55000)⟩, ⟨28, false, (31657/55000)⟩, ⟨24, false, (69/100)⟩, ⟨679, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨268, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (279/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked8 : references state7 [0, 1, 2, 3, 4, 5, 6, 7, 10, 11, 13, 15, 17, 19, 21, 23, 24, 28, 29, 30, 32, 38, 45, 52, 53, 54, 55, 56, 57, 58, 59, 61, 62, 64, 65, 66, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 89, 91, 94, 96, 97] = some kept8 := by decide +kernel

def steps8 : List Step := [⟨.polynomial 37, [50, 48, 16], ⟨247, true, (155891/500000)⟩⟩, ⟨.polynomial 38, [44, 43, 16], ⟨137, true, (311289/1000000)⟩⟩, ⟨.polynomial 39, [40, 3, 37], ⟨148, true, (316283/1000000)⟩⟩, ⟨.polynomial 40, [39, 8, 37], ⟨569, true, (308469/1000000)⟩⟩, ⟨.polynomial 4, [54, 7, 53, 52, 13], ⟨269, true, (155451/1000000)⟩⟩, ⟨.polynomial 41, [63, 48, 24, 12, 29], ⟨36, true, (46597/500000)⟩⟩, ⟨.polynomial 6, [50, 48, 8, 49, 18], ⟨356, true, (158977/1000000)⟩⟩, ⟨.polynomial 8, [66, 53, 7, 27, 36], ⟨13, true, (119647/1000000)⟩⟩]
def state8 : List Endpoint := [⟨13, true, (119647/1000000)⟩, ⟨356, true, (158977/1000000)⟩, ⟨36, true, (46597/500000)⟩, ⟨269, true, (155451/1000000)⟩, ⟨569, true, (308469/1000000)⟩, ⟨148, true, (316283/1000000)⟩, ⟨137, true, (311289/1000000)⟩, ⟨247, true, (155891/500000)⟩] ++ kept8
theorem checked8 : replayWithCorners facts clauses kept8 steps8 = some state8 := by
  decide +kernel

def steps9 : List Step := [⟨.polynomial 9, [67, 30, 64, 59, 38], ⟨129, true, (97783/1000000)⟩⟩, ⟨.polynomial 11, [29, 47, 60, 7, 34], ⟨127, true, (26013/100000)⟩⟩, ⟨.polynomial 42, [54, 48, 8, 51, 35], ⟨157, true, (47/400)⟩⟩, ⟨.polynomial 14, [60, 48, 2, 50, 37], ⟨149, true, (97791/1000000)⟩⟩, ⟨.polynomial 15, [58, 67, 9, 6, 57, 23, 35], ⟨46, true, (153469/1000000)⟩⟩, ⟨.polynomial 16, [59, 61, 51, 67, 11, 63, 21], ⟨126, true, (202991/1000000)⟩⟩, ⟨.polynomial 17, [65, 56, 52, 68, 13, 57, 27], ⟨346, true, (41083/200000)⟩⟩, ⟨.polynomial 18, [63, 3, 49, 66, 10, 53, 36], ⟨279, true, (150077/1000000)⟩⟩]
def state9 : List Endpoint := [⟨279, true, (150077/1000000)⟩, ⟨346, true, (41083/200000)⟩, ⟨126, true, (202991/1000000)⟩, ⟨46, true, (153469/1000000)⟩, ⟨149, true, (97791/1000000)⟩, ⟨157, true, (47/400)⟩, ⟨127, true, (26013/100000)⟩, ⟨129, true, (97783/1000000)⟩] ++ state8
theorem checked9 : replayWithCorners facts clauses state8 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.polynomial 43, [9, 54, 52, 62, 58, 57, 37], ⟨357, true, (15471/100000)⟩⟩, ⟨.polynomial 21, [68, 72, 17, 64, 76, 23, 50], ⟨168, true, (77063/500000)⟩⟩, ⟨.polynomial 22, [28, 5, 68], ⟨24, true, (364581/1000000)⟩⟩, ⟨.polynomial 44, [13, 74, 33], ⟨38, true, (152153/500000)⟩⟩, ⟨.polynomial 25, [49, 19, 58], ⟨127, false, (471713/1000000)⟩⟩, ⟨.polynomial 45, [71, 49, 16], ⟨469, false, (157011/250000)⟩⟩, ⟨.polynomial 46, [47, 7, 65], ⟨146, false, (3613/6250)⟩⟩, ⟨.polynomial 27, [48, 21, 61], ⟨347, false, (236103/500000)⟩⟩]
def state10 : List Endpoint := [⟨347, false, (236103/500000)⟩, ⟨146, false, (3613/6250)⟩, ⟨469, false, (157011/250000)⟩, ⟨127, false, (471713/1000000)⟩, ⟨38, true, (152153/500000)⟩, ⟨24, true, (364581/1000000)⟩, ⟨168, true, (77063/500000)⟩, ⟨357, true, (15471/100000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.polynomial 29, [67, 38, 6], ⟨138, true, (182619/500000)⟩⟩, ⟨.polynomial 47, [41, 3, 59], ⟨479, false, (204631/500000)⟩⟩, ⟨.polynomial 31, [79, 38], ⟨123, true, (36763/250000)⟩⟩, ⟨.polynomial 32, [80, 36], ⟨234, true, (36373/250000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 3,8, false⟩, [61, 78, 15, 38, 8, 80, 73], ⟨368, true, (3037/25000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,1, false⟩, [61, 76, 84, 39, 29, 80, 26], ⟨146, true, (187737/500000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [62, 77, 85, 40, 87, 29, 31], ⟨467, true, (17/125)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 1,7, true⟩, [62, 2, 86, 25, 35, 29, 66], ⟨167, true, (67763/500000)⟩⟩]
def state11 : List Endpoint := [⟨167, true, (67763/500000)⟩, ⟨467, true, (17/125)⟩, ⟨146, true, (187737/500000)⟩, ⟨368, true, (3037/25000)⟩, ⟨234, true, (36373/250000)⟩, ⟨123, true, (36763/250000)⟩, ⟨479, false, (204631/500000)⟩, ⟨138, true, (182619/500000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [61, 2, 18, 82, 84, 77, 7], ⟨368, true, (24377/200000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,4, false⟩, [62, 71, 23, 32, 5, 79], ⟨347, true, (262303/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,1, false⟩, [63, 72, 24, 33, 7, 59], ⟨137, false, (45611/100000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 4,9, false⟩, [64, 73, 25, 34, 84, 23], ⟨479, true, (54211/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 5,1, true⟩, [65, 74, 26, 35, 63, 54], ⟨157, false, (95029/250000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 0,1, true⟩, [46, 6, 85, 87, 96, 37, 41], ⟨16, true, (141399/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 4,9, true⟩, [47, 7, 86, 88, 66, 12], ⟨469, false, (124243/200000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 0,2, false⟩, [64, 9, 82, 24, 99, 20, 98], ⟨26, true, (24363/200000)⟩⟩]
def state12 : List Endpoint := [⟨26, true, (24363/200000)⟩, ⟨469, false, (124243/200000)⟩, ⟨16, true, (141399/1000000)⟩, ⟨157, false, (95029/250000)⟩, ⟨479, true, (54211/500000)⟩, ⟨137, false, (45611/100000)⟩, ⟨347, true, (262303/1000000)⟩, ⟨368, true, (24377/200000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def kept13 : List Endpoint := [⟨26, true, (24363/200000)⟩, ⟨469, false, (124243/200000)⟩, ⟨16, true, (141399/1000000)⟩, ⟨157, false, (95029/250000)⟩, ⟨479, true, (54211/500000)⟩, ⟨137, false, (45611/100000)⟩, ⟨347, true, (262303/1000000)⟩, ⟨368, true, (24377/200000)⟩, ⟨167, true, (67763/500000)⟩, ⟨467, true, (17/125)⟩, ⟨234, true, (36373/250000)⟩, ⟨347, false, (236103/500000)⟩, ⟨146, false, (3613/6250)⟩, ⟨127, false, (471713/1000000)⟩, ⟨168, true, (77063/500000)⟩, ⟨357, true, (15471/100000)⟩, ⟨279, true, (150077/1000000)⟩, ⟨346, true, (41083/200000)⟩, ⟨46, true, (153469/1000000)⟩, ⟨149, true, (97791/1000000)⟩, ⟨157, true, (47/400)⟩, ⟨13, true, (119647/1000000)⟩, ⟨569, true, (308469/1000000)⟩, ⟨148, true, (316283/1000000)⟩, ⟨137, true, (311289/1000000)⟩, ⟨14, true, (15669/50000)⟩, ⟨345, false, (153/500)⟩, ⟨145, false, (153/500)⟩, ⟨138, false, (69/100)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨259, false, (189/251)⟩, ⟨125, false, (26224608419/31500500000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨14, false, (189/251)⟩, ⟨38, false, (31657/55000)⟩, ⟨28, false, (31657/55000)⟩, ⟨24, false, (69/100)⟩, ⟨679, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨267, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked13 : references state12 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 12, 16, 17, 19, 22, 23, 24, 25, 27, 28, 29, 32, 36, 37, 38, 40, 57, 58, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 88, 89, 90, 91, 92, 93, 95, 96, 97, 98, 99, 100] = some kept13 := by decide +kernel

def steps13 : List Step := [⟨.barycentric ⟨(3,4,1), 7, 2,4, true⟩, [30, 43, 24, 6, 10, 34], ⟨247, false, (7137/15625)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 4,8, true⟩, [30, 21, 25, 16, 51, 46, 24], ⟨478, true, (132411/1000000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 3,5, false⟩, [7, 10, 49, 50, 51, 17], ⟨356, true, (3461/20000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 4,7, true⟩, [8, 11, 50, 51, 14, 46], ⟨467, false, (6517/25000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 4,8, true⟩, [9, 12, 51, 52, 54, 27, 2], ⟨468, true, (73281/500000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 5,1, true⟩, [10, 13, 52, 53, 34, 8], ⟨156, false, (74571/125000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [18, 14, 15, 49, 50, 48, 28], ⟨579, true, (7979/62500)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 0,1, true⟩, [8, 46, 11, 16, 32, 9, 66], ⟨17, true, (134439/1000000)⟩⟩]
def state13 : List Endpoint := [⟨17, true, (134439/1000000)⟩, ⟨579, true, (7979/62500)⟩, ⟨156, false, (74571/125000)⟩, ⟨468, true, (73281/500000)⟩, ⟨467, false, (6517/25000)⟩, ⟨356, true, (3461/20000)⟩, ⟨478, true, (132411/1000000)⟩, ⟨247, false, (7137/15625)⟩] ++ kept13
theorem checked13 : replayWithCorners facts clauses kept13 steps13 = some state13 := by
  decide +kernel

def steps14 : List Step := [⟨.barycentric ⟨(5,1,6), 7, 4,8, true⟩, [2, 16, 49, 28, 53, 31, 3], ⟨478, true, (138357/1000000)⟩⟩, ⟨.polynomial 48, [9, 27, 63], ⟨24, true, (92071/250000)⟩⟩, ⟨.polynomial 36, [70, 2, 53], ⟨14, true, (320439/1000000)⟩⟩, ⟨.polynomial 37, [65, 63, 20], ⟨247, true, (161/500)⟩⟩, ⟨.polynomial 38, [60, 59, 20], ⟨137, true, (160763/500000)⟩⟩, ⟨.polynomial 49, [61, 20, 27], ⟨138, true, (369011/1000000)⟩⟩, ⟨.polynomial 39, [57, 5, 54], ⟨148, true, (324357/1000000)⟩⟩, ⟨.polynomial 40, [56, 8, 54], ⟨569, true, (4901/15625)⟩⟩]
def state14 : List Endpoint := [⟨569, true, (4901/15625)⟩, ⟨148, true, (324357/1000000)⟩, ⟨138, true, (369011/1000000)⟩, ⟨137, true, (160763/500000)⟩, ⟨247, true, (161/500)⟩, ⟨14, true, (320439/1000000)⟩, ⟨24, true, (92071/250000)⟩, ⟨478, true, (138357/1000000)⟩] ++ state13
theorem checked14 : replayWithCorners facts clauses state13 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.polynomial 4, [70, 32, 69, 68, 15], ⟨269, true, (171857/1000000)⟩⟩, ⟨.polynomial 41, [78, 65, 38, 14, 46], ⟨36, true, (48629/500000)⟩⟩, ⟨.polynomial 50, [6, 37, 71, 61, 52], ⟨479, true, (54781/500000)⟩⟩, ⟨.polynomial 9, [81, 38, 78, 74, 54], ⟨129, true, (1528/15625)⟩⟩, ⟨.polynomial 42, [69, 63, 7, 66, 50], ⟨157, true, (59471/500000)⟩⟩, ⟨.polynomial 51, [75, 68, 73, 38, 17], ⟨236, true, (53231/500000)⟩⟩, ⟨.polynomial 52, [79, 65, 10, 9, 33], ⟨127, true, (137099/500000)⟩⟩, ⟨.polynomial 52, [80, 66, 11, 10, 36], ⟨347, true, (54897/200000)⟩⟩]
def state15 : List Endpoint := [⟨347, true, (54897/200000)⟩, ⟨127, true, (137099/500000)⟩, ⟨236, true, (53231/500000)⟩, ⟨157, true, (59471/500000)⟩, ⟨129, true, (1528/15625)⟩, ⟨479, true, (54781/500000)⟩, ⟨36, true, (48629/500000)⟩, ⟨269, true, (171857/1000000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.polynomial 14, [77, 66, 4, 68, 55], ⟨149, true, (1528/15625)⟩⟩, ⟨.polynomial 15, [76, 83, 10, 7, 75, 27, 53], ⟨46, true, (39579/250000)⟩⟩, ⟨.polynomial 16, [77, 78, 69, 4, 13, 80, 37], ⟨126, true, (220973/1000000)⟩⟩, ⟨.polynomial 53, [12, 5, 13, 81, 77, 0, 57], ⟨268, true, (101997/1000000)⟩⟩, ⟨.polynomial 54, [18, 76, 17, 6, 90, 45, 62], ⟨36, true, (99793/1000000)⟩⟩, ⟨.polynomial 17, [84, 76, 72, 7, 17, 77, 42], ⟨346, true, (221297/1000000)⟩⟩, ⟨.polynomial 21, [85, 88, 19, 2, 92, 25, 68], ⟨168, true, (8033/50000)⟩⟩, ⟨.polynomial 55, [31, 89, 3], ⟨28, true, (79203/250000)⟩⟩]
def state16 : List Endpoint := [⟨28, true, (79203/250000)⟩, ⟨168, true, (8033/50000)⟩, ⟨346, true, (221297/1000000)⟩, ⟨36, true, (99793/1000000)⟩, ⟨268, true, (101997/1000000)⟩, ⟨126, true, (220973/1000000)⟩, ⟨46, true, (39579/250000)⟩, ⟨149, true, (1528/15625)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def kept17 : List Endpoint := [⟨28, true, (79203/250000)⟩, ⟨168, true, (8033/50000)⟩, ⟨346, true, (221297/1000000)⟩, ⟨36, true, (99793/1000000)⟩, ⟨268, true, (101997/1000000)⟩, ⟨126, true, (220973/1000000)⟩, ⟨46, true, (39579/250000)⟩, ⟨149, true, (1528/15625)⟩, ⟨347, true, (54897/200000)⟩, ⟨127, true, (137099/500000)⟩, ⟨236, true, (53231/500000)⟩, ⟨157, true, (59471/500000)⟩, ⟨479, true, (54781/500000)⟩, ⟨269, true, (171857/1000000)⟩, ⟨569, true, (4901/15625)⟩, ⟨148, true, (324357/1000000)⟩, ⟨137, true, (160763/500000)⟩, ⟨247, true, (161/500)⟩, ⟨14, true, (320439/1000000)⟩, ⟨478, true, (138357/1000000)⟩, ⟨17, true, (134439/1000000)⟩, ⟨247, false, (7137/15625)⟩, ⟨26, true, (24363/200000)⟩, ⟨137, false, (45611/100000)⟩, ⟨368, true, (24377/200000)⟩, ⟨467, true, (17/125)⟩, ⟨345, false, (153/500)⟩, ⟨145, false, (153/500)⟩, ⟨138, false, (69/100)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨259, false, (189/251)⟩, ⟨125, false, (26224608419/31500500000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨14, false, (189/251)⟩, ⟨38, false, (31657/55000)⟩, ⟨28, false, (31657/55000)⟩, ⟨24, false, (69/100)⟩, ⟨679, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked17 : references state16 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 15, 16, 17, 19, 20, 21, 23, 24, 31, 32, 37, 39, 41, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 84, 85, 86, 87, 88, 90, 91, 92, 94, 95] = some kept17 := by decide +kernel

def steps17 : List Step := [⟨.polynomial 44, [3, 56, 24], ⟨38, true, (157339/500000)⟩⟩, ⟨.polynomial 56, [11, 52, 48], ⟨237, true, (146231/500000)⟩⟩, ⟨.polynomial 25, [36, 19, 45], ⟨127, false, (92299/200000)⟩⟩, ⟨.polynomial 45, [56, 36, 16], ⟨469, false, (305819/500000)⟩⟩, ⟨.polynomial 46, [34, 6, 52], ⟨146, false, (281099/500000)⟩⟩, ⟨.polynomial 27, [35, 21, 48], ⟨347, false, (461969/1000000)⟩⟩, ⟨.polynomial 29, [54, 30, 7], ⟨138, true, (75109/200000)⟩⟩, ⟨.polynomial 47, [32, 3, 46], ⟨479, false, (191319/500000)⟩⟩]
def state17 : List Endpoint := [⟨479, false, (191319/500000)⟩, ⟨138, true, (75109/200000)⟩, ⟨347, false, (461969/1000000)⟩, ⟨146, false, (281099/500000)⟩, ⟨469, false, (305819/500000)⟩, ⟨127, false, (92299/200000)⟩, ⟨237, true, (146231/500000)⟩, ⟨38, true, (157339/500000)⟩] ++ kept17
theorem checked17 : replayWithCorners facts clauses kept17 steps17 = some state17 := by
  decide +kernel

def steps18 : List Step := [⟨.polynomial 31, [6, 31], ⟨123, true, (81033/500000)⟩⟩, ⟨.polynomial 32, [7, 30], ⟨234, true, (80939/500000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 3,8, false⟩, [48, 63, 16, 32, 9, 65, 60], ⟨368, true, (61439/500000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,1, false⟩, [48, 15, 67, 33, 29, 65, 26], ⟨146, true, (190813/500000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [49, 16, 68, 34, 70, 29, 31], ⟨467, true, (349/2500)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 1,7, true⟩, [49, 2, 69, 16, 33, 29, 53], ⟨167, true, (13877/100000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [48, 2, 19, 67, 69, 64, 7], ⟨368, true, (122979/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,1, false⟩, [49, 58, 24, 32, 6, 45], ⟨137, false, (444299/1000000)⟩⟩]
def state18 : List Endpoint := [⟨137, false, (444299/1000000)⟩, ⟨368, true, (122979/1000000)⟩, ⟨167, true, (13877/100000)⟩, ⟨467, true, (349/2500)⟩, ⟨146, true, (190813/500000)⟩, ⟨368, true, (61439/500000)⟩, ⟨234, true, (80939/500000)⟩, ⟨123, true, (81033/500000)⟩] ++ state17
theorem checked18 : replayWithCorners facts clauses state17 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.barycentric ⟨(2,4,1), 7, 5,1, true⟩, [50, 59, 25, 33, 48, 43], ⟨157, false, (9049/25000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 0,1, true⟩, [38, 4, 68, 70, 76, 35, 37], ⟨16, true, (4617/31250)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 4,9, true⟩, [39, 5, 69, 71, 51, 10], ⟨469, false, (119497/200000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 2,4, true⟩, [49, 62, 35, 27, 9, 53], ⟨247, false, (444793/1000000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 4,7, true⟩, [4, 6, 67, 68, 14, 63], ⟨467, false, (124553/500000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 4,8, true⟩, [5, 7, 68, 69, 71, 36, 40], ⟨468, true, (150921/1000000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 5,1, true⟩, [6, 8, 69, 70, 51, 5], ⟨156, false, (585327/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,1), 6, 0,2, false⟩, [51, 24, 8, 71, 83, 82, 23], ⟨26, true, (24633/200000)⟩⟩]
def state19 : List Endpoint := [⟨26, true, (24633/200000)⟩, ⟨156, false, (585327/1000000)⟩, ⟨468, true, (150921/1000000)⟩, ⟨467, false, (124553/500000)⟩, ⟨247, false, (444793/1000000)⟩, ⟨469, false, (119497/200000)⟩, ⟨16, true, (4617/31250)⟩, ⟨157, false, (9049/25000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [19, 10, 11, 67, 68, 66, 38], ⟨579, true, (64751/500000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 0,1, true⟩, [6, 64, 37, 12, 43, 7, 82], ⟨17, true, (138439/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 4,9, true⟩, [7, 65, 38, 13, 7], ⟨479, false, (72977/200000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 4,8, true⟩, [4, 13, 68, 38, 72, 42, 5], ⟨478, true, (141529/1000000)⟩⟩, ⟨.polynomial 48, [4, 34, 81], ⟨24, true, (374481/1000000)⟩⟩, ⟨.polynomial 36, [87, 3, 72], ⟨14, true, (324439/1000000)⟩⟩, ⟨.polynomial 0, [83, 35, 18], ⟨124, true, (695599/1000000)⟩⟩, ⟨.polynomial 37, [84, 82, 18], ⟨247, true, (407/1250)⟩⟩]
def state20 : List Endpoint := [⟨247, true, (407/1250)⟩, ⟨124, true, (695599/1000000)⟩, ⟨14, true, (324439/1000000)⟩, ⟨24, true, (374481/1000000)⟩, ⟨478, true, (141529/1000000)⟩, ⟨479, false, (72977/200000)⟩, ⟨17, true, (138439/1000000)⟩, ⟨579, true, (64751/500000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def kept21 : List Endpoint := [⟨247, true, (407/1250)⟩, ⟨124, true, (695599/1000000)⟩, ⟨14, true, (324439/1000000)⟩, ⟨24, true, (374481/1000000)⟩, ⟨478, true, (141529/1000000)⟩, ⟨479, false, (72977/200000)⟩, ⟨17, true, (138439/1000000)⟩, ⟨579, true, (64751/500000)⟩, ⟨26, true, (24633/200000)⟩, ⟨468, true, (150921/1000000)⟩, ⟨467, false, (124553/500000)⟩, ⟨247, false, (444793/1000000)⟩, ⟨16, true, (4617/31250)⟩, ⟨137, false, (444299/1000000)⟩, ⟨368, true, (122979/1000000)⟩, ⟨167, true, (13877/100000)⟩, ⟨146, true, (190813/500000)⟩, ⟨347, false, (461969/1000000)⟩, ⟨127, false, (92299/200000)⟩, ⟨237, true, (146231/500000)⟩, ⟨168, true, (8033/50000)⟩, ⟨346, true, (221297/1000000)⟩, ⟨36, true, (99793/1000000)⟩, ⟨149, true, (1528/15625)⟩, ⟨345, false, (153/500)⟩, ⟨138, false, (69/100)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨259, false, (189/251)⟩, ⟨125, false, (26224608419/31500500000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨14, false, (189/251)⟩, ⟨38, false, (31657/55000)⟩, ⟨28, false, (31657/55000)⟩, ⟨24, false, (69/100)⟩, ⟨679, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked21 : references state20 [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 12, 14, 16, 17, 18, 20, 26, 29, 30, 33, 34, 35, 39, 58, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 87, 88, 89, 90, 91, 92] = some kept21 := by decide +kernel

def steps21 : List Step := [⟨.polynomial 57, [21, 45, 16], ⟨134, true, (695923/1000000)⟩⟩, ⟨.polynomial 38, [46, 45, 16], ⟨137, true, (32477/100000)⟩⟩, ⟨.polynomial 49, [47, 16, 22], ⟨138, true, (376639/1000000)⟩⟩, ⟨.polynomial 39, [43, 7, 40], ⟨148, true, (327529/1000000)⟩⟩, ⟨.polynomial 40, [42, 11, 40], ⟨569, true, (157751/500000)⟩⟩, ⟨.polynomial 9, [60, 28, 58, 6, 37], ⟨129, true, (9799/100000)⟩⟩, ⟨.polynomial 42, [52, 46, 4, 49, 33], ⟨157, true, (119399/1000000)⟩⟩, ⟨.polynomial 51, [57, 51, 55, 28, 17], ⟨236, true, (58669/500000)⟩⟩]
def state21 : List Endpoint := [⟨236, true, (58669/500000)⟩, ⟨157, true, (119399/1000000)⟩, ⟨129, true, (9799/100000)⟩, ⟨569, true, (157751/500000)⟩, ⟨148, true, (327529/1000000)⟩, ⟨138, true, (376639/1000000)⟩, ⟨137, true, (32477/100000)⟩, ⟨134, true, (695923/1000000)⟩] ++ kept21
theorem checked21 : replayWithCorners facts clauses kept21 steps21 = some state21 := by
  decide +kernel

def steps22 : List Step := [⟨.polynomial 52, [27, 48, 8, 6, 25], ⟨127, true, (287777/1000000)⟩⟩, ⟨.polynomial 52, [28, 49, 9, 7, 27], ⟨347, true, (36009/125000)⟩⟩, ⟨.polynomial 14, [59, 49, 4, 51, 38], ⟨149, true, (97817/1000000)⟩⟩, ⟨.polynomial 15, [10, 63, 7, 33, 58, 23, 36], ⟨46, true, (161081/1000000)⟩⟩, ⟨.polynomial 16, [11, 60, 52, 4, 10, 62, 29], ⟨126, true, (229099/1000000)⟩⟩, ⟨.polynomial 53, [9, 5, 10, 63, 60, 0, 40], ⟨268, true, (54059/500000)⟩⟩, ⟨.polynomial 54, [17, 59, 16, 6, 69, 35, 45], ⟨36, true, (13331/125000)⟩⟩, ⟨.polynomial 17, [16, 59, 55, 7, 15, 60, 33], ⟨346, true, (57359/250000)⟩⟩]
def state22 : List Endpoint := [⟨346, true, (57359/250000)⟩, ⟨36, true, (13331/125000)⟩, ⟨268, true, (54059/500000)⟩, ⟨126, true, (229099/1000000)⟩, ⟨46, true, (161081/1000000)⟩, ⟨149, true, (97817/1000000)⟩, ⟨347, true, (36009/125000)⟩, ⟨127, true, (287777/1000000)⟩] ++ state21
theorem checked22 : replayWithCorners facts clauses state21 steps22 = some state22 := by
  decide +kernel

def steps23 : List Step := [⟨.polynomial 21, [17, 68, 18, 2, 71, 25, 51], ⟨168, true, (164933/1000000)⟩⟩, ⟨.polynomial 55, [25, 69, 3], ⟨28, true, (324283/1000000)⟩⟩, ⟨.polynomial 44, [3, 70, 32], ⟨38, true, (322627/1000000)⟩⟩, ⟨.polynomial 56, [11, 67, 63], ⟨237, true, (151669/500000)⟩⟩, ⟨.polynomial 25, [20, 11, 60], ⟨124, true, (706377/1000000)⟩⟩, ⟨.polynomial 25, [52, 21, 61], ⟨127, false, (91579/200000)⟩⟩, ⟨.polynomial 46, [49, 6, 67], ⟨146, false, (554059/1000000)⟩⟩, ⟨.polynomial 27, [13, 21, 63], ⟨134, true, (352921/500000)⟩⟩]
def state23 : List Endpoint := [⟨134, true, (352921/500000)⟩, ⟨146, false, (554059/1000000)⟩, ⟨127, false, (91579/200000)⟩, ⟨124, true, (706377/1000000)⟩, ⟨237, true, (151669/500000)⟩, ⟨38, true, (322627/1000000)⟩, ⟨28, true, (324283/1000000)⟩, ⟨168, true, (164933/1000000)⟩] ++ state22
theorem checked23 : replayWithCorners facts clauses state22 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.polynomial 27, [51, 22, 64], ⟨347, false, (18349/40000)⟩⟩, ⟨.polynomial 31, [5, 38], ⟨123, true, (34319/200000)⟩⟩, ⟨.polynomial 32, [6, 37], ⟨234, true, (21431/125000)⟩⟩, ⟨.polynomial 34, [3], ⟨145, false, (147079/500000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 3,8, false⟩, [63, 78, 16, 36, 9, 79, 75], ⟨368, true, (123949/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,1, false⟩, [63, 15, 81, 37, 31, 8, 25], ⟨146, true, (96703/250000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [64, 16, 82, 38, 84, 30, 34], ⟨467, true, (70483/500000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 1,7, true⟩, [64, 2, 83, 16, 37, 29, 68], ⟨167, true, (140233/1000000)⟩⟩]
def state24 : List Endpoint := [⟨167, true, (140233/1000000)⟩, ⟨467, true, (70483/500000)⟩, ⟨146, true, (96703/250000)⟩, ⟨368, true, (123949/1000000)⟩, ⟨145, false, (147079/500000)⟩, ⟨234, true, (21431/125000)⟩, ⟨123, true, (34319/200000)⟩, ⟨347, false, (18349/40000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.barycentric ⟨(2,4,1), 7, 3,1, false⟩, [63, 72, 23, 32, 6, 59], ⟨137, false, (54961/125000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 4,9, false⟩, [64, 73, 24, 33, 82, 22], ⟨479, true, (109973/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 5,1, true⟩, [65, 74, 25, 34, 63, 6], ⟨157, false, (69299/200000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 0,1, true⟩, [46, 4, 83, 85, 90, 37, 41], ⟨16, true, (150891/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 4,9, true⟩, [47, 5, 84, 86, 66, 41], ⟨469, false, (293131/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 2,4, true⟩, [64, 77, 35, 27, 10, 68], ⟨247, false, (440533/1000000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 4,7, true⟩, [5, 6, 82, 83, 13, 78], ⟨467, false, (122501/500000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 4,8, true⟩, [6, 7, 83, 84, 86, 35, 43], ⟨468, true, (15287/100000)⟩⟩]
def state25 : List Endpoint := [⟨468, true, (15287/100000)⟩, ⟨467, false, (122501/500000)⟩, ⟨247, false, (440533/1000000)⟩, ⟨469, false, (293131/500000)⟩, ⟨16, true, (150891/1000000)⟩, ⟨157, false, (69299/200000)⟩, ⟨479, true, (109973/1000000)⟩, ⟨137, false, (54961/125000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def kept26 : List Endpoint := [⟨468, true, (15287/100000)⟩, ⟨467, false, (122501/500000)⟩, ⟨247, false, (440533/1000000)⟩, ⟨469, false, (293131/500000)⟩, ⟨16, true, (150891/1000000)⟩, ⟨157, false, (69299/200000)⟩, ⟨479, true, (109973/1000000)⟩, ⟨137, false, (54961/125000)⟩, ⟨167, true, (140233/1000000)⟩, ⟨467, true, (70483/500000)⟩, ⟨146, true, (96703/250000)⟩, ⟨368, true, (123949/1000000)⟩, ⟨347, false, (18349/40000)⟩, ⟨146, false, (554059/1000000)⟩, ⟨127, false, (91579/200000)⟩, ⟨237, true, (151669/500000)⟩, ⟨28, true, (324283/1000000)⟩, ⟨168, true, (164933/1000000)⟩, ⟨346, true, (57359/250000)⟩, ⟨36, true, (13331/125000)⟩, ⟨126, true, (229099/1000000)⟩, ⟨46, true, (161081/1000000)⟩, ⟨149, true, (97817/1000000)⟩, ⟨157, true, (119399/1000000)⟩, ⟨569, true, (157751/500000)⟩, ⟨148, true, (327529/1000000)⟩, ⟨14, true, (324439/1000000)⟩, ⟨345, false, (153/500)⟩, ⟨138, false, (69/100)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨259, false, (189/251)⟩, ⟨125, false, (26224608419/31500500000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨14, false, (189/251)⟩, ⟨38, false, (31657/55000)⟩, ⟨28, false, (31657/55000)⟩, ⟨24, false, (69/100)⟩, ⟨679, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked26 : references state25 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 15, 17, 18, 20, 22, 23, 24, 25, 27, 28, 29, 33, 35, 36, 42, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96] = some kept26 := by decide +kernel

def steps26 : List Step := [⟨.barycentric ⟨(3,7,1), 6, 5,1, true⟩, [7, 8, 47, 48, 29, 5], ⟨156, false, (289501/500000)⟩⟩, ⟨.barycentric ⟨(3,8,1), 6, 0,2, false⟩, [29, 18, 12, 49, 60, 59, 17], ⟨26, true, (31043/250000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [15, 10, 11, 45, 46, 44, 26], ⟨579, true, (130347/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 0,1, true⟩, [6, 42, 9, 12, 29, 7, 59], ⟨17, true, (140573/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 4,9, true⟩, [7, 43, 10, 13, 7], ⟨479, false, (44037/125000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 4,8, true⟩, [4, 13, 46, 28, 50, 30, 5], ⟨478, true, (17877/125000)⟩⟩, ⟨.polynomial 48, [4, 27, 59], ⟨24, true, (378253/1000000)⟩⟩, ⟨.polynomial 36, [64, 3, 50], ⟨14, true, (326573/1000000)⟩⟩]
def state26 : List Endpoint := [⟨14, true, (326573/1000000)⟩, ⟨24, true, (378253/1000000)⟩, ⟨478, true, (17877/125000)⟩, ⟨479, false, (44037/125000)⟩, ⟨17, true, (140573/1000000)⟩, ⟨579, true, (130347/1000000)⟩, ⟨26, true, (31043/250000)⟩, ⟨156, false, (289501/500000)⟩] ++ kept26
theorem checked26 : replayWithCorners facts clauses kept26 steps26 = some state26 := by
  decide +kernel

def steps27 : List Step := [⟨.polynomial 0, [61, 28, 18], ⟨124, true, (708911/1000000)⟩⟩, ⟨.polynomial 37, [62, 60, 18], ⟨247, true, (163483/500000)⟩⟩, ⟨.polynomial 57, [28, 58, 20], ⟨134, true, (11082/15625)⟩⟩, ⟨.polynomial 38, [59, 58, 19], ⟨137, true, (326233/1000000)⟩⟩, ⟨.polynomial 49, [60, 23, 29], ⟨138, true, (190941/500000)⟩⟩, ⟨.polynomial 39, [56, 7, 53], ⟨148, true, (41127/125000)⟩⟩, ⟨.polynomial 40, [55, 11, 53], ⟨569, true, (316347/1000000)⟩⟩, ⟨.polynomial 50, [5, 37, 67, 58, 49], ⟨479, true, (55063/500000)⟩⟩]
def state27 : List Endpoint := [⟨479, true, (55063/500000)⟩, ⟨569, true, (316347/1000000)⟩, ⟨148, true, (41127/125000)⟩, ⟨138, true, (190941/500000)⟩, ⟨137, true, (326233/1000000)⟩, ⟨134, true, (11082/15625)⟩, ⟨247, true, (163483/500000)⟩, ⟨124, true, (708911/1000000)⟩] ++ state26
theorem checked27 : replayWithCorners facts clauses state26 steps27 = some state27 := by
  decide +kernel

def steps28 : List Step := [⟨.polynomial 9, [74, 38, 72, 7, 51], ⟨129, true, (99637/1000000)⟩⟩, ⟨.polynomial 42, [66, 60, 5, 63, 47], ⟨157, true, (23921/200000)⟩⟩, ⟨.polynomial 51, [71, 65, 69, 36, 19], ⟨236, true, (122393/1000000)⟩⟩, ⟨.polynomial 52, [34, 62, 9, 7, 31], ⟨127, true, (147013/500000)⟩⟩, ⟨.polynomial 52, [35, 63, 10, 8, 34], ⟨347, true, (294559/1000000)⟩⟩, ⟨.polynomial 58, [11, 60, 72, 5, 22], ⟨279, true, (33183/200000)⟩⟩, ⟨.polynomial 14, [74, 64, 5, 66, 53], ⟨149, true, (4901/50000)⟩⟩, ⟨.polynomial 15, [12, 78, 9, 42, 73, 27, 51], ⟨46, true, (33357/200000)⟩⟩]
def state28 : List Endpoint := [⟨46, true, (33357/200000)⟩, ⟨149, true, (4901/50000)⟩, ⟨279, true, (33183/200000)⟩, ⟨347, true, (294559/1000000)⟩, ⟨127, true, (147013/500000)⟩, ⟨236, true, (122393/1000000)⟩, ⟨157, true, (23921/200000)⟩, ⟨129, true, (99637/1000000)⟩] ++ state27
theorem checked28 : replayWithCorners facts clauses state27 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.polynomial 16, [13, 75, 67, 5, 12, 77, 36], ⟨126, true, (117371/500000)⟩⟩, ⟨.polynomial 53, [11, 6, 12, 78, 75, 0, 55], ⟨268, true, (11137/100000)⟩⟩, ⟨.polynomial 54, [19, 74, 18, 7, 84, 44, 60], ⟨36, true, (344/3125)⟩⟩, ⟨.polynomial 17, [18, 74, 70, 8, 17, 75, 41], ⟨346, true, (14703/62500)⟩⟩, ⟨.polynomial 21, [19, 83, 20, 2, 86, 28, 66], ⟨168, true, (168863/1000000)⟩⟩, ⟨.polynomial 55, [27, 84, 3], ⟨28, true, (164271/500000)⟩⟩, ⟨.polynomial 44, [3, 85, 41], ⟨38, true, (327029/1000000)⟩⟩, ⟨.polynomial 56, [12, 82, 78], ⟨237, true, (308393/1000000)⟩⟩]
def state29 : List Endpoint := [⟨237, true, (308393/1000000)⟩, ⟨38, true, (327029/1000000)⟩, ⟨28, true, (164271/500000)⟩, ⟨168, true, (168863/1000000)⟩, ⟨346, true, (14703/62500)⟩, ⟨36, true, (344/3125)⟩, ⟨268, true, (11137/100000)⟩, ⟨126, true, (117371/500000)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def kept30 : List Endpoint := [⟨237, true, (308393/1000000)⟩, ⟨38, true, (327029/1000000)⟩, ⟨28, true, (164271/500000)⟩, ⟨168, true, (168863/1000000)⟩, ⟨346, true, (14703/62500)⟩, ⟨36, true, (344/3125)⟩, ⟨268, true, (11137/100000)⟩, ⟨126, true, (117371/500000)⟩, ⟨46, true, (33357/200000)⟩, ⟨149, true, (4901/50000)⟩, ⟨279, true, (33183/200000)⟩, ⟨347, true, (294559/1000000)⟩, ⟨127, true, (147013/500000)⟩, ⟨157, true, (23921/200000)⟩, ⟨569, true, (316347/1000000)⟩, ⟨148, true, (41127/125000)⟩, ⟨137, true, (326233/1000000)⟩, ⟨247, true, (163483/500000)⟩, ⟨14, true, (326573/1000000)⟩, ⟨478, true, (17877/125000)⟩, ⟨479, false, (44037/125000)⟩, ⟨17, true, (140573/1000000)⟩, ⟨26, true, (31043/250000)⟩, ⟨247, false, (440533/1000000)⟩, ⟨137, false, (54961/125000)⟩, ⟨146, true, (96703/250000)⟩, ⟨368, true, (123949/1000000)⟩, ⟨345, false, (153/500)⟩, ⟨138, false, (69/100)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨259, false, (189/251)⟩, ⟨125, false, (26224608419/31500500000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨14, false, (189/251)⟩, ⟨38, false, (31657/55000)⟩, ⟨28, false, (31657/55000)⟩, ⟨24, false, (69/100)⟩, ⟨679, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked30 : references state29 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 17, 18, 20, 22, 24, 26, 27, 28, 30, 34, 39, 42, 43, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91] = some kept30 := by decide +kernel

def steps30 : List Step := [⟨.polynomial 25, [34, 17, 43], ⟨127, false, (456529/1000000)⟩⟩, ⟨.polynomial 46, [5, 49, 26], ⟨134, true, (35753/50000)⟩⟩, ⟨.polynomial 46, [32, 6, 50], ⟨146, false, (548247/1000000)⟩⟩, ⟨.polynomial 27, [33, 19, 46], ⟨347, false, (228631/500000)⟩⟩, ⟨.polynomial 29, [52, 30, 7], ⟨138, true, (96453/250000)⟩⟩, ⟨.polynomial 31, [5, 29], ⟨123, true, (43961/250000)⟩⟩, ⟨.polynomial 32, [6, 29], ⟨234, true, (17559/100000)⟩⟩, ⟨.polynomial 34, [5], ⟨145, false, (14247/50000)⟩⟩]
def state30 : List Endpoint := [⟨145, false, (14247/50000)⟩, ⟨234, true, (17559/100000)⟩, ⟨123, true, (43961/250000)⟩, ⟨138, true, (96453/250000)⟩, ⟨347, false, (228631/500000)⟩, ⟨146, false, (548247/1000000)⟩, ⟨134, true, (35753/50000)⟩, ⟨127, false, (456529/1000000)⟩] ++ kept30
theorem checked30 : replayWithCorners facts clauses kept30 steps30 = some state30 := by
  decide +kernel

def steps31 : List Step := [⟨.barycentric ⟨(0,2,4), 6, 3,8, false⟩, [46, 61, 16, 30, 9, 62, 58], ⟨368, true, (124543/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [46, 15, 64, 31, 66, 26, 28], ⟨467, true, (141593/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,1, false⟩, [46, 1, 65, 15, 28, 8, 25], ⟨146, true, (38981/100000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 1,7, true⟩, [47, 2, 66, 16, 32, 27, 51], ⟨167, true, (70489/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,1, false⟩, [46, 55, 24, 29, 6, 42], ⟨137, false, (437871/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,8, false⟩, [47, 56, 25, 30, 67, 63, 8], ⟨378, true, (20223/100000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 4,9, false⟩, [48, 57, 26, 31, 66, 23], ⟨479, true, (110201/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 5,1, true⟩, [49, 58, 27, 32, 47, 7], ⟨157, false, (338267/1000000)⟩⟩]
def state31 : List Endpoint := [⟨157, false, (338267/1000000)⟩, ⟨479, true, (110201/1000000)⟩, ⟨378, true, (20223/100000)⟩, ⟨137, false, (437871/1000000)⟩, ⟨167, true, (70489/500000)⟩, ⟨146, true, (38981/100000)⟩, ⟨467, true, (141593/1000000)⟩, ⟨368, true, (124543/1000000)⟩] ++ state30
theorem checked31 : replayWithCorners facts clauses state30 steps31 = some state31 := by
  decide +kernel

def steps32 : List Step := [⟨.barycentric ⟨(2,4,7), 6, 0,1, true⟩, [39, 6, 67, 69, 74, 34, 37], ⟨16, true, (4761/31250)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 4,9, true⟩, [40, 7, 68, 70, 50, 37], ⟨469, false, (580797/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 2,4, true⟩, [48, 61, 34, 29, 11, 52], ⟨247, false, (438631/1000000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 3,8, false⟩, [6, 7, 66, 67, 14, 5], ⟨368, true, (24979/200000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 4,7, true⟩, [7, 8, 67, 68, 16, 63], ⟨467, false, (243273/1000000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 4,8, true⟩, [8, 9, 68, 69, 71, 36, 40], ⟨468, true, (123/800)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 5,1, true⟩, [9, 10, 69, 70, 51, 6], ⟨156, false, (28801/50000)⟩⟩, ⟨.barycentric ⟨(3,8,1), 6, 0,2, false⟩, [51, 26, 3, 71, 82, 81, 25], ⟨26, true, (62373/500000)⟩⟩]
def state32 : List Endpoint := [⟨26, true, (62373/500000)⟩, ⟨156, false, (28801/50000)⟩, ⟨468, true, (123/800)⟩, ⟨467, false, (243273/1000000)⟩, ⟨368, true, (24979/200000)⟩, ⟨247, false, (438631/1000000)⟩, ⟨469, false, (580797/1000000)⟩, ⟨16, true, (4761/31250)⟩] ++ state31
theorem checked32 : replayWithCorners facts clauses state31 steps32 = some state32 := by
  decide +kernel

def steps33 : List Step := [⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [21, 12, 14, 67, 68, 66, 38], ⟨579, true, (65443/500000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 0,1, true⟩, [7, 64, 10, 15, 43, 8, 81], ⟨17, true, (70831/500000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 4,9, true⟩, [8, 65, 11, 16, 8], ⟨479, false, (86551/250000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 4,8, true⟩, [4, 15, 68, 40, 72, 42, 5], ⟨478, true, (143719/1000000)⟩⟩, ⟨.polynomial 48, [4, 36, 81], ⟨24, true, (384531/1000000)⟩⟩, ⟨.polynomial 36, [86, 3, 72], ⟨14, true, (163831/500000)⟩⟩, ⟨.polynomial 0, [83, 37, 19], ⟨124, true, (44847/62500)⟩⟩, ⟨.polynomial 37, [84, 82, 21], ⟨247, true, (327593/1000000)⟩⟩]
def state33 : List Endpoint := [⟨247, true, (327593/1000000)⟩, ⟨124, true, (44847/62500)⟩, ⟨14, true, (163831/500000)⟩, ⟨24, true, (384531/1000000)⟩, ⟨478, true, (143719/1000000)⟩, ⟨479, false, (86551/250000)⟩, ⟨17, true, (70831/500000)⟩, ⟨579, true, (65443/500000)⟩] ++ state32
theorem checked33 : replayWithCorners facts clauses state32 steps33 = some state33 := by
  decide +kernel

def kept34 : List Endpoint := [⟨247, true, (327593/1000000)⟩, ⟨124, true, (44847/62500)⟩, ⟨14, true, (163831/500000)⟩, ⟨24, true, (384531/1000000)⟩, ⟨478, true, (143719/1000000)⟩, ⟨479, false, (86551/250000)⟩, ⟨17, true, (70831/500000)⟩, ⟨579, true, (65443/500000)⟩, ⟨26, true, (62373/500000)⟩, ⟨468, true, (123/800)⟩, ⟨467, false, (243273/1000000)⟩, ⟨368, true, (24979/200000)⟩, ⟨247, false, (438631/1000000)⟩, ⟨16, true, (4761/31250)⟩, ⟨378, true, (20223/100000)⟩, ⟨137, false, (437871/1000000)⟩, ⟨167, true, (70489/500000)⟩, ⟨146, true, (38981/100000)⟩, ⟨347, false, (228631/500000)⟩, ⟨146, false, (548247/1000000)⟩, ⟨127, false, (456529/1000000)⟩, ⟨237, true, (308393/1000000)⟩, ⟨168, true, (168863/1000000)⟩, ⟨346, true, (14703/62500)⟩, ⟨36, true, (344/3125)⟩, ⟨149, true, (4901/50000)⟩, ⟨279, true, (33183/200000)⟩, ⟨345, false, (153/500)⟩, ⟨138, false, (69/100)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨259, false, (189/251)⟩, ⟨125, false, (26224608419/31500500000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨14, false, (189/251)⟩, ⟨38, false, (31657/55000)⟩, ⟨28, false, (31657/55000)⟩, ⟨24, false, (69/100)⟩, ⟨679, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked34 : references state33 [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 12, 13, 15, 18, 19, 20, 21, 28, 29, 31, 32, 35, 36, 37, 41, 42, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91] = some kept34 := by decide +kernel

def steps34 : List Step := [⟨.polynomial 57, [23, 48, 17], ⟨134, true, (359029/500000)⟩⟩, ⟨.polynomial 38, [49, 48, 17], ⟨137, true, (163489/500000)⟩⟩, ⟨.polynomial 49, [50, 13, 24], ⟨138, true, (193379/500000)⟩⟩, ⟨.polynomial 39, [46, 7, 43], ⟨148, true, (329719/1000000)⟩⟩, ⟨.polynomial 40, [45, 11, 43], ⟨569, true, (158443/500000)⟩⟩, ⟨.polynomial 4, [58, 31, 57, 56, 17], ⟨269, true, (91161/500000)⟩⟩, ⟨.polynomial 59, [54, 20, 3, 53, 21], ⟨368, true, (25019/200000)⟩⟩, ⟨.polynomial 9, [65, 32, 63, 8, 42], ⟨129, true, (100729/1000000)⟩⟩]
def state34 : List Endpoint := [⟨129, true, (100729/1000000)⟩, ⟨368, true, (25019/200000)⟩, ⟨269, true, (91161/500000)⟩, ⟨569, true, (158443/500000)⟩, ⟨148, true, (329719/1000000)⟩, ⟨138, true, (193379/500000)⟩, ⟨137, true, (163489/500000)⟩, ⟨134, true, (359029/500000)⟩] ++ kept34
theorem checked34 : replayWithCorners facts clauses kept34 steps34 = some state34 := by
  decide +kernel

def steps35 : List Step := [⟨.polynomial 42, [57, 51, 6, 54, 38], ⟨157, true, (11971/100000)⟩⟩, ⟨.polynomial 51, [62, 56, 60, 32, 19], ⟨236, true, (31371/250000)⟩⟩, ⟨.polynomial 52, [31, 53, 10, 8, 28], ⟨127, true, (18561/62500)⟩⟩, ⟨.polynomial 52, [32, 54, 11, 9, 31], ⟨347, true, (297453/1000000)⟩⟩, ⟨.polynomial 14, [64, 54, 4, 56, 43], ⟨149, true, (19631/200000)⟩⟩, ⟨.polynomial 15, [12, 68, 9, 37, 63, 26, 41], ⟨46, true, (84959/500000)⟩⟩, ⟨.polynomial 16, [13, 65, 57, 4, 12, 67, 32], ⟨126, true, (47613/200000)⟩⟩, ⟨.polynomial 53, [11, 5, 12, 68, 65, 0, 45], ⟨268, true, (113501/1000000)⟩⟩]
def state35 : List Endpoint := [⟨268, true, (113501/1000000)⟩, ⟨126, true, (47613/200000)⟩, ⟨46, true, (84959/500000)⟩, ⟨149, true, (19631/200000)⟩, ⟨347, true, (297453/1000000)⟩, ⟨127, true, (18561/62500)⟩, ⟨236, true, (31371/250000)⟩, ⟨157, true, (11971/100000)⟩] ++ state34
theorem checked35 : replayWithCorners facts clauses state34 steps35 = some state35 := by
  decide +kernel

def steps36 : List Step := [⟨.polynomial 54, [19, 64, 18, 6, 74, 39, 50], ⟨36, true, (112671/1000000)⟩⟩, ⟨.polynomial 17, [18, 64, 60, 7, 17, 65, 37], ⟨346, true, (23847/100000)⟩⟩, ⟨.polynomial 18, [69, 5, 57, 19, 12, 61, 37], ⟨279, true, (169297/1000000)⟩⟩, ⟨.polynomial 21, [20, 74, 21, 3, 77, 28, 57], ⟨168, true, (85667/500000)⟩⟩, ⟨.polynomial 22, [28, 6, 73], ⟨24, true, (24229/62500)⟩⟩, ⟨.polynomial 55, [29, 76, 5], ⟨28, true, (331247/1000000)⟩⟩, ⟨.polynomial 56, [12, 73, 69], ⟨237, true, (77871/250000)⟩⟩, ⟨.polynomial 25, [57, 23, 66], ⟨127, false, (227951/500000)⟩⟩]
def state36 : List Endpoint := [⟨127, false, (227951/500000)⟩, ⟨237, true, (77871/250000)⟩, ⟨28, true, (331247/1000000)⟩, ⟨24, true, (24229/62500)⟩, ⟨168, true, (85667/500000)⟩, ⟨279, true, (169297/1000000)⟩, ⟨346, true, (23847/100000)⟩, ⟨36, true, (112671/1000000)⟩] ++ state35
theorem checked36 : replayWithCorners facts clauses state35 steps36 = some state36 := by
  decide +kernel

def steps37 : List Step := [⟨.polynomial 46, [6, 72, 41], ⟨134, true, (2254/3125)⟩⟩, ⟨.polynomial 46, [55, 7, 73], ⟨146, false, (21801/40000)⟩⟩, ⟨.polynomial 27, [56, 24, 69], ⟨347, false, (456517/1000000)⟩⟩, ⟨.polynomial 29, [75, 20, 7], ⟨138, true, (389429/1000000)⟩⟩, ⟨.polynomial 31, [5, 43], ⟨123, true, (2227/12500)⟩⟩, ⟨.polynomial 32, [6, 41], ⟨234, true, (177929/1000000)⟩⟩, ⟨.polynomial 34, [5], ⟨145, false, (871/3125)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [68, 15, 86, 39, 88, 31, 35], ⟨467, true, (17737/125000)⟩⟩]
def state37 : List Endpoint := [⟨467, true, (17737/125000)⟩, ⟨145, false, (871/3125)⟩, ⟨234, true, (177929/1000000)⟩, ⟨123, true, (2227/12500)⟩, ⟨138, true, (389429/1000000)⟩, ⟨347, false, (456517/1000000)⟩, ⟨146, false, (21801/40000)⟩, ⟨134, true, (2254/3125)⟩] ++ state36
theorem checked37 : replayWithCorners facts clauses state36 steps37 = some state37 := by
  decide +kernel

def steps38 : List Step := [⟨.barycentric ⟨(0,3,8), 6, 4,1, false⟩, [68, 25, 87, 15, 34, 7, 28], ⟨146, true, (391663/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 1,7, true⟩, [69, 26, 88, 16, 39, 31, 73], ⟨167, true, (141381/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,1, false⟩, [68, 77, 23, 34, 5, 64], ⟨137, false, (218499/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,8, false⟩, [69, 78, 24, 35, 89, 85, 7], ⟨378, true, (203791/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 4,9, false⟩, [70, 79, 25, 36, 88, 23], ⟨479, true, (55161/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 5,1, true⟩, [71, 80, 26, 37, 69, 6], ⟨157, false, (333721/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 0,1, true⟩, [50, 6, 89, 91, 96, 40, 44], ⟨16, true, (153071/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 4,9, true⟩, [51, 7, 90, 92, 72, 44], ⟨469, false, (36139/62500)⟩⟩]
def state38 : List Endpoint := [⟨469, false, (36139/62500)⟩, ⟨16, true, (153071/1000000)⟩, ⟨157, false, (333721/1000000)⟩, ⟨479, true, (55161/500000)⟩, ⟨378, true, (203791/1000000)⟩, ⟨137, false, (218499/500000)⟩, ⟨167, true, (141381/1000000)⟩, ⟨146, true, (391663/1000000)⟩] ++ state37
theorem checked38 : replayWithCorners facts clauses state37 steps38 = some state38 := by
  decide +kernel

def kept39 : List Endpoint := [⟨469, false, (36139/62500)⟩, ⟨16, true, (153071/1000000)⟩, ⟨157, false, (333721/1000000)⟩, ⟨479, true, (55161/500000)⟩, ⟨378, true, (203791/1000000)⟩, ⟨137, false, (218499/500000)⟩, ⟨167, true, (141381/1000000)⟩, ⟨146, true, (391663/1000000)⟩, ⟨467, true, (17737/125000)⟩, ⟨234, true, (177929/1000000)⟩, ⟨138, true, (389429/1000000)⟩, ⟨347, false, (456517/1000000)⟩, ⟨146, false, (21801/40000)⟩, ⟨127, false, (227951/500000)⟩, ⟨237, true, (77871/250000)⟩, ⟨28, true, (331247/1000000)⟩, ⟨24, true, (24229/62500)⟩, ⟨168, true, (85667/500000)⟩, ⟨279, true, (169297/1000000)⟩, ⟨346, true, (23847/100000)⟩, ⟨36, true, (112671/1000000)⟩, ⟨126, true, (47613/200000)⟩, ⟨46, true, (84959/500000)⟩, ⟨149, true, (19631/200000)⟩, ⟨347, true, (297453/1000000)⟩, ⟨157, true, (11971/100000)⟩, ⟨569, true, (158443/500000)⟩, ⟨148, true, (329719/1000000)⟩, ⟨137, true, (163489/500000)⟩, ⟨14, true, (163831/500000)⟩, ⟨478, true, (143719/1000000)⟩, ⟨345, false, (153/500)⟩, ⟨138, false, (69/100)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨259, false, (189/251)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨14, false, (189/251)⟩, ⟨38, false, (31657/55000)⟩, ⟨28, false, (31657/55000)⟩, ⟨24, false, (69/100)⟩, ⟨679, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked39 : references state38 [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 12, 13, 14, 16, 17, 18, 19, 20, 21, 22, 23, 25, 26, 27, 28, 31, 35, 36, 38, 42, 44, 67, 68, 69, 70, 71, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99] = some kept39 := by decide +kernel

def steps39 : List Step := [⟨.barycentric ⟨(3,4,1), 7, 0,2, false⟩, [34, 46, 28, 24, 62, 16, 61], ⟨27, true, (8117/40000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 2,4, true⟩, [35, 47, 29, 25, 10, 38], ⟨247, false, (437637/1000000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 3,8, false⟩, [7, 8, 52, 53, 12, 6], ⟨368, true, (63123/500000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 4,7, true⟩, [8, 9, 53, 54, 14, 49], ⟨467, false, (121209/500000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 4,8, true⟩, [9, 10, 54, 55, 57, 31, 34], ⟨468, true, (154171/1000000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 5,1, true⟩, [10, 11, 55, 56, 38, 7], ⟨156, false, (143613/250000)⟩⟩, ⟨.barycentric ⟨(3,8,1), 6, 0,2, false⟩, [38, 23, 3, 57, 68, 67, 21], ⟨26, true, (125111/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [19, 13, 15, 53, 54, 52, 33], ⟨579, true, (65601/500000)⟩⟩]
def state39 : List Endpoint := [⟨579, true, (65601/500000)⟩, ⟨26, true, (125111/1000000)⟩, ⟨156, false, (143613/250000)⟩, ⟨468, true, (154171/1000000)⟩, ⟨467, false, (121209/500000)⟩, ⟨368, true, (63123/500000)⟩, ⟨247, false, (437637/1000000)⟩, ⟨27, true, (8117/40000)⟩] ++ kept39
theorem checked39 : replayWithCorners facts clauses kept39 steps39 = some state39 := by
  decide +kernel

def steps40 : List Step := [⟨.barycentric ⟨(4,9,6), 7, 0,1, true⟩, [8, 50, 11, 16, 37, 9, 67], ⟨17, true, (142203/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 4,9, true⟩, [9, 51, 12, 17, 9], ⟨479, false, (10729/31250)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 4,8, true⟩, [4, 16, 54, 35, 58, 37, 5], ⟨478, true, (14407/100000)⟩⟩, ⟨.polynomial 48, [4, 33, 67], ⟨24, true, (388029/1000000)⟩⟩, ⟨.polynomial 36, [72, 3, 58], ⟨14, true, (328203/1000000)⟩⟩, ⟨.polynomial 0, [69, 34, 20], ⟨124, true, (90341/125000)⟩⟩, ⟨.polynomial 37, [70, 68, 22], ⟨247, true, (40987/125000)⟩⟩, ⟨.polynomial 57, [34, 66, 22], ⟨134, true, (723133/1000000)⟩⟩]
def state40 : List Endpoint := [⟨134, true, (723133/1000000)⟩, ⟨247, true, (40987/125000)⟩, ⟨124, true, (90341/125000)⟩, ⟨14, true, (328203/1000000)⟩, ⟨24, true, (388029/1000000)⟩, ⟨478, true, (14407/100000)⟩, ⟨479, false, (10729/31250)⟩, ⟨17, true, (142203/1000000)⟩] ++ state39
theorem checked40 : replayWithCorners facts clauses state39 steps40 = some state40 := by
  decide +kernel

def steps41 : List Step := [⟨.polynomial 38, [67, 66, 22], ⟨137, true, (327381/1000000)⟩⟩, ⟨.polynomial 49, [68, 14, 34], ⟨138, true, (19529/50000)⟩⟩, ⟨.polynomial 39, [64, 7, 61], ⟨148, true, (33007/100000)⟩⟩, ⟨.polynomial 40, [63, 11, 61], ⟨569, true, (158601/500000)⟩⟩, ⟨.polynomial 60, [8, 74, 19, 76, 18], ⟨26, true, (6279/50000)⟩⟩, ⟨.polynomial 4, [77, 39, 76, 75, 19], ⟨269, true, (91727/500000)⟩⟩, ⟨.polynomial 59, [73, 26, 4, 72, 27], ⟨368, true, (126491/1000000)⟩⟩, ⟨.polynomial 9, [84, 46, 82, 9, 61], ⟨129, true, (20277/200000)⟩⟩]
def state41 : List Endpoint := [⟨129, true, (20277/200000)⟩, ⟨368, true, (126491/1000000)⟩, ⟨269, true, (91727/500000)⟩, ⟨26, true, (6279/50000)⟩, ⟨569, true, (158601/500000)⟩, ⟨148, true, (33007/100000)⟩, ⟨138, true, (19529/50000)⟩, ⟨137, true, (327381/1000000)⟩] ++ state40
theorem checked41 : replayWithCorners facts clauses state40 steps41 = some state41 := by
  decide +kernel

def steps42 : List Step := [⟨.polynomial 42, [76, 70, 7, 73, 58], ⟨157, true, (119767/1000000)⟩⟩, ⟨.polynomial 51, [81, 75, 79, 44, 21], ⟨236, true, (127163/1000000)⟩⟩, ⟨.polynomial 52, [40, 72, 11, 9, 37], ⟨127, true, (298597/1000000)⟩⟩, ⟨.polynomial 52, [41, 73, 12, 10, 40], ⟨347, true, (299/1000)⟩⟩, ⟨.polynomial 14, [83, 73, 4, 75, 63], ⟨149, true, (24559/250000)⟩⟩, ⟨.polynomial 15, [13, 87, 10, 49, 82, 30, 61], ⟨46, true, (85997/500000)⟩⟩, ⟨.polynomial 16, [14, 84, 76, 4, 13, 86, 41], ⟨126, true, (29989/125000)⟩⟩, ⟨.polynomial 53, [12, 5, 13, 87, 84, 0, 65], ⟨268, true, (22957/200000)⟩⟩]
def state42 : List Endpoint := [⟨268, true, (22957/200000)⟩, ⟨126, true, (29989/125000)⟩, ⟨46, true, (85997/500000)⟩, ⟨149, true, (24559/250000)⟩, ⟨347, true, (299/1000)⟩, ⟨127, true, (298597/1000000)⟩, ⟨236, true, (127163/1000000)⟩, ⟨157, true, (119767/1000000)⟩] ++ state41
theorem checked42 : replayWithCorners facts clauses state41 steps42 = some state42 := by
  decide +kernel

def kept43 : List Endpoint := [⟨268, true, (22957/200000)⟩, ⟨126, true, (29989/125000)⟩, ⟨46, true, (85997/500000)⟩, ⟨149, true, (24559/250000)⟩, ⟨347, true, (299/1000)⟩, ⟨127, true, (298597/1000000)⟩, ⟨236, true, (127163/1000000)⟩, ⟨157, true, (119767/1000000)⟩, ⟨368, true, (126491/1000000)⟩, ⟨269, true, (91727/500000)⟩, ⟨26, true, (6279/50000)⟩, ⟨569, true, (158601/500000)⟩, ⟨148, true, (33007/100000)⟩, ⟨137, true, (327381/1000000)⟩, ⟨247, true, (40987/125000)⟩, ⟨124, true, (90341/125000)⟩, ⟨14, true, (328203/1000000)⟩, ⟨24, true, (388029/1000000)⟩, ⟨478, true, (14407/100000)⟩, ⟨479, false, (10729/31250)⟩, ⟨17, true, (142203/1000000)⟩, ⟨468, true, (154171/1000000)⟩, ⟨247, false, (437637/1000000)⟩, ⟨27, true, (8117/40000)⟩, ⟨137, false, (218499/500000)⟩, ⟨146, true, (391663/1000000)⟩, ⟨146, false, (21801/40000)⟩, ⟨127, false, (227951/500000)⟩, ⟨346, true, (23847/100000)⟩, ⟨345, false, (153/500)⟩, ⟨138, false, (69/100)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨259, false, (189/251)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨14, false, (189/251)⟩, ⟨38, false, (31657/55000)⟩, ⟨28, false, (31657/55000)⟩, ⟨24, false, (69/100)⟩, ⟨679, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked43 : references state42 [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 12, 13, 15, 17, 18, 19, 20, 21, 22, 23, 27, 30, 31, 37, 39, 44, 45, 51, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94] = some kept43 := by decide +kernel

def steps43 : List Step := [⟨.polynomial 54, [17, 49, 16, 6, 59, 28, 35], ⟨36, true, (11409/100000)⟩⟩, ⟨.polynomial 17, [16, 49, 45, 7, 15, 50, 28], ⟨346, true, (120129/500000)⟩⟩, ⟨.polynomial 18, [54, 5, 42, 17, 11, 46, 28], ⟨279, true, (42847/250000)⟩⟩, ⟨.polynomial 21, [18, 59, 19, 3, 62, 24, 42], ⟨168, true, (43197/250000)⟩⟩, ⟨.polynomial 22, [14, 6, 58], ⟨24, true, (195287/500000)⟩⟩, ⟨.polynomial 56, [11, 57, 53], ⟨237, true, (313163/1000000)⟩⟩, ⟨.polynomial 25, [41, 20, 50], ⟨127, false, (455599/1000000)⟩⟩, ⟨.polynomial 46, [5, 56, 32], ⟨134, true, (724921/1000000)⟩⟩]
def state43 : List Endpoint := [⟨134, true, (724921/1000000)⟩, ⟨127, false, (455599/1000000)⟩, ⟨237, true, (313163/1000000)⟩, ⟨24, true, (195287/500000)⟩, ⟨168, true, (43197/250000)⟩, ⟨279, true, (42847/250000)⟩, ⟨346, true, (120129/500000)⟩, ⟨36, true, (11409/100000)⟩] ++ kept43
theorem checked43 : replayWithCorners facts clauses kept43 steps43 = some state43 := by
  decide +kernel

def steps44 : List Step := [⟨.polynomial 46, [40, 6, 57], ⟨146, false, (543237/1000000)⟩⟩, ⟨.polynomial 27, [41, 22, 53], ⟨347, false, (228057/500000)⟩⟩, ⟨.polynomial 29, [59, 18, 6], ⟨138, true, (392279/1000000)⟩⟩, ⟨.polynomial 31, [5, 35], ⟨123, true, (44847/250000)⟩⟩, ⟨.polynomial 32, [6, 34], ⟨234, true, (22399/125000)⟩⟩, ⟨.polynomial 34, [5], ⟨145, false, (275079/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [52, 14, 70, 24, 72, 28, 32], ⟨467, true, (28419/200000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,1, false⟩, [52, 23, 71, 14, 31, 7, 27], ⟨146, true, (392673/1000000)⟩⟩]
def state44 : List Endpoint := [⟨146, true, (392673/1000000)⟩, ⟨467, true, (28419/200000)⟩, ⟨145, false, (275079/1000000)⟩, ⟨234, true, (22399/125000)⟩, ⟨123, true, (44847/250000)⟩, ⟨138, true, (392279/1000000)⟩, ⟨347, false, (228057/500000)⟩, ⟨146, false, (543237/1000000)⟩] ++ state43
theorem checked44 : replayWithCorners facts clauses state43 steps44 = some state44 := by
  decide +kernel

def steps45 : List Step := [⟨.barycentric ⟨(0,3,8), 6, 1,7, true⟩, [53, 24, 72, 15, 36, 29, 57], ⟨167, true, (141683/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,1, false⟩, [52, 61, 22, 31, 5, 49], ⟨137, false, (87313/200000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,8, false⟩, [53, 62, 23, 32, 73, 69, 7], ⟨378, true, (1281/6250)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 4,9, false⟩, [54, 63, 24, 33, 72, 22], ⟨479, true, (55193/500000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 0,2, false⟩, [42, 5, 72, 74, 15, 43], ⟨26, true, (126121/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 0,1, true⟩, [43, 6, 73, 75, 80, 37, 41], ⟨16, true, (153437/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 4,9, true⟩, [44, 7, 74, 76, 56, 41], ⟨469, false, (115387/200000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 5,1, true⟩, [55, 7, 72, 21, 54, 9], ⟨156, false, (71553/125000)⟩⟩]
def state45 : List Endpoint := [⟨156, false, (71553/125000)⟩, ⟨469, false, (115387/200000)⟩, ⟨16, true, (153437/1000000)⟩, ⟨26, true, (126121/1000000)⟩, ⟨479, true, (55193/500000)⟩, ⟨378, true, (1281/6250)⟩, ⟨137, false, (87313/200000)⟩, ⟨167, true, (141683/1000000)⟩] ++ state44
theorem checked45 : replayWithCorners facts clauses state44 steps45 = some state45 := by
  decide +kernel

def steps46 : List Step := [⟨.barycentric ⟨(3,4,1), 7, 0,2, false⟩, [56, 68, 37, 28, 84, 19, 83], ⟨27, true, (204147/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 2,4, true⟩, [57, 69, 38, 29, 12, 60], ⟨247, false, (4371/10000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 3,8, false⟩, [8, 9, 74, 75, 15, 7], ⟨368, true, (127227/1000000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 4,7, true⟩, [9, 10, 75, 76, 17, 71], ⟨467, false, (120987/500000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 4,8, true⟩, [10, 11, 76, 77, 79, 40, 46], ⟨468, true, (154381/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [20, 12, 14, 73, 74, 72, 40], ⟨579, true, (65691/500000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 0,1, true⟩, [7, 70, 10, 15, 46, 8, 87], ⟨17, true, (142477/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 4,9, true⟩, [8, 71, 11, 16, 8], ⟨479, false, (4273/12500)⟩⟩]
def state46 : List Endpoint := [⟨479, false, (4273/12500)⟩, ⟨17, true, (142477/1000000)⟩, ⟨579, true, (65691/500000)⟩, ⟨468, true, (154381/1000000)⟩, ⟨467, false, (120987/500000)⟩, ⟨368, true, (127227/1000000)⟩, ⟨247, false, (4371/10000)⟩, ⟨27, true, (204147/1000000)⟩] ++ state45
theorem checked46 : replayWithCorners facts clauses state45 steps46 = some state46 := by
  decide +kernel

def kept47 : List Endpoint := [⟨479, false, (4273/12500)⟩, ⟨17, true, (142477/1000000)⟩, ⟨579, true, (65691/500000)⟩, ⟨468, true, (154381/1000000)⟩, ⟨467, false, (120987/500000)⟩, ⟨368, true, (127227/1000000)⟩, ⟨247, false, (4371/10000)⟩, ⟨27, true, (204147/1000000)⟩, ⟨156, false, (71553/125000)⟩, ⟨16, true, (153437/1000000)⟩, ⟨26, true, (126121/1000000)⟩, ⟨378, true, (1281/6250)⟩, ⟨137, false, (87313/200000)⟩, ⟨167, true, (141683/1000000)⟩, ⟨146, true, (392673/1000000)⟩, ⟨467, true, (28419/200000)⟩, ⟨347, false, (228057/500000)⟩, ⟨146, false, (543237/1000000)⟩, ⟨127, false, (455599/1000000)⟩, ⟨237, true, (313163/1000000)⟩, ⟨168, true, (43197/250000)⟩, ⟨279, true, (42847/250000)⟩, ⟨346, true, (120129/500000)⟩, ⟨36, true, (11409/100000)⟩, ⟨126, true, (29989/125000)⟩, ⟨46, true, (85997/500000)⟩, ⟨149, true, (24559/250000)⟩, ⟨157, true, (119767/1000000)⟩, ⟨148, true, (33007/100000)⟩, ⟨345, false, (153/500)⟩, ⟨138, false, (69/100)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨259, false, (189/251)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨14, false, (189/251)⟩, ⟨38, false, (31657/55000)⟩, ⟨28, false, (31657/55000)⟩, ⟨24, false, (69/100)⟩, ⟨679, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked47 : references state46 [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 13, 14, 15, 16, 17, 22, 23, 25, 26, 28, 29, 30, 31, 33, 34, 35, 39, 44, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92] = some kept47 := by decide +kernel

def steps47 : List Step := [⟨.barycentric ⟨(5,1,6), 7, 4,8, true⟩, [8, 13, 42, 27, 46, 28, 3], ⟨478, true, (72179/500000)⟩⟩, ⟨.polynomial 48, [11, 26, 55], ⟨24, true, (78223/200000)⟩⟩, ⟨.polynomial 36, [60, 3, 46], ⟨14, true, (328477/1000000)⟩⟩, ⟨.polynomial 0, [57, 27, 17], ⟨124, true, (145117/200000)⟩⟩, ⟨.polynomial 37, [58, 56, 19], ⟨247, true, (65619/200000)⟩⟩, ⟨.polynomial 57, [27, 54, 19], ⟨134, true, (725931/1000000)⟩⟩, ⟨.polynomial 38, [55, 54, 19], ⟨137, true, (327683/1000000)⟩⟩, ⟨.polynomial 49, [56, 12, 27], ⟨138, true, (78603/200000)⟩⟩]
def state47 : List Endpoint := [⟨138, true, (78603/200000)⟩, ⟨137, true, (327683/1000000)⟩, ⟨134, true, (725931/1000000)⟩, ⟨247, true, (65619/200000)⟩, ⟨124, true, (145117/200000)⟩, ⟨14, true, (328477/1000000)⟩, ⟨24, true, (78223/200000)⟩, ⟨478, true, (72179/500000)⟩] ++ kept47
theorem checked47 : replayWithCorners facts clauses kept47 steps47 = some state47 := by
  decide +kernel

def steps48 : List Step := [⟨.polynomial 39, [52, 7, 49], ⟨148, true, (165179/500000)⟩⟩, ⟨.polynomial 40, [51, 11, 49], ⟨569, true, (158691/500000)⟩⟩, ⟨.polynomial 60, [8, 62, 17, 64, 16], ⟨26, true, (126651/1000000)⟩⟩, ⟨.polynomial 4, [65, 32, 64, 63, 17], ⟨269, true, (1473/8000)⟩⟩, ⟨.polynomial 59, [61, 23, 4, 60, 24], ⟨368, true, (15923/125000)⟩⟩, ⟨.polynomial 9, [72, 39, 70, 9, 49], ⟨129, true, (25437/250000)⟩⟩, ⟨.polynomial 42, [64, 58, 7, 61, 46], ⟨157, true, (11981/100000)⟩⟩, ⟨.polynomial 51, [69, 63, 67, 37, 19], ⟨236, true, (128083/1000000)⟩⟩]
def state48 : List Endpoint := [⟨236, true, (128083/1000000)⟩, ⟨157, true, (11981/100000)⟩, ⟨129, true, (25437/250000)⟩, ⟨368, true, (15923/125000)⟩, ⟨269, true, (1473/8000)⟩, ⟨26, true, (126651/1000000)⟩, ⟨569, true, (158691/500000)⟩, ⟨148, true, (165179/500000)⟩] ++ state47
theorem checked48 : replayWithCorners facts clauses state47 steps48 = some state48 := by
  decide +kernel

def steps49 : List Step := [⟨.polynomial 52, [35, 60, 11, 9, 32], ⟨127, true, (299563/1000000)⟩⟩, ⟨.polynomial 52, [36, 61, 12, 10, 35], ⟨347, true, (149951/500000)⟩⟩, ⟨.polynomial 14, [71, 61, 4, 63, 51], ⟨149, true, (98281/1000000)⟩⟩, ⟨.polynomial 15, [13, 75, 10, 42, 70, 28, 49], ⟨46, true, (173147/1000000)⟩⟩, ⟨.polynomial 16, [14, 72, 64, 4, 13, 74, 36], ⟨126, true, (240943/1000000)⟩⟩, ⟨.polynomial 53, [12, 5, 13, 75, 72, 0, 53], ⟨268, true, (115541/1000000)⟩⟩, ⟨.polynomial 54, [20, 71, 19, 6, 81, 44, 57], ⟨36, true, (7187/62500)⟩⟩, ⟨.polynomial 17, [19, 71, 67, 7, 18, 72, 41], ⟨346, true, (241229/1000000)⟩⟩]
def state49 : List Endpoint := [⟨346, true, (241229/1000000)⟩, ⟨36, true, (7187/62500)⟩, ⟨268, true, (115541/1000000)⟩, ⟨126, true, (240943/1000000)⟩, ⟨46, true, (173147/1000000)⟩, ⟨149, true, (98281/1000000)⟩, ⟨347, true, (149951/500000)⟩, ⟨127, true, (299563/1000000)⟩] ++ state48
theorem checked49 : replayWithCorners facts clauses state48 steps49 = some state49 := by
  decide +kernel

def steps50 : List Step := [⟨.polynomial 18, [76, 5, 64, 20, 12, 68, 41], ⟨279, true, (43141/250000)⟩⟩, ⟨.polynomial 21, [21, 81, 22, 3, 84, 28, 64], ⟨168, true, (173607/1000000)⟩⟩, ⟨.polynomial 22, [15, 6, 80], ⟨24, true, (196399/500000)⟩⟩, ⟨.polynomial 56, [11, 79, 75], ⟨237, true, (314083/1000000)⟩⟩, ⟨.polynomial 25, [63, 23, 72], ⟨127, false, (2277/5000)⟩⟩, ⟨.polynomial 46, [5, 78, 43], ⟨134, true, (363451/500000)⟩⟩, ⟨.polynomial 46, [62, 6, 79], ⟨146, false, (271133/500000)⟩⟩, ⟨.polynomial 27, [63, 24, 75], ⟨347, false, (113953/250000)⟩⟩]
def state50 : List Endpoint := [⟨347, false, (113953/250000)⟩, ⟨146, false, (271133/500000)⟩, ⟨134, true, (363451/500000)⟩, ⟨127, false, (2277/5000)⟩, ⟨237, true, (314083/1000000)⟩, ⟨24, true, (196399/500000)⟩, ⟨168, true, (173607/1000000)⟩, ⟨279, true, (43141/250000)⟩] ++ state49
theorem checked50 : replayWithCorners facts clauses state49 steps50 = some state50 := by
  decide +kernel

def steps51 : List Step := [⟨.polynomial 29, [81, 19, 6], ⟨138, true, (393991/1000000)⟩⟩, ⟨.polynomial 31, [5, 45], ⟨123, true, (11253/62500)⟩⟩, ⟨.polynomial 32, [6, 40], ⟨234, true, (179883/1000000)⟩⟩, ⟨.polynomial 34, [5], ⟨145, false, (136549/500000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [74, 14, 92, 25, 94, 31, 35], ⟨467, true, (71143/500000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,1, false⟩, [74, 24, 93, 14, 34, 7, 28], ⟨146, true, (98307/250000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 1,7, true⟩, [75, 25, 94, 15, 39, 31, 79], ⟨167, true, (35467/250000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,1, false⟩, [74, 83, 22, 34, 5, 71], ⟨137, false, (54537/125000)⟩⟩]
def state51 : List Endpoint := [⟨137, false, (54537/125000)⟩, ⟨167, true, (35467/250000)⟩, ⟨146, true, (98307/250000)⟩, ⟨467, true, (71143/500000)⟩, ⟨145, false, (136549/500000)⟩, ⟨234, true, (179883/1000000)⟩, ⟨123, true, (11253/62500)⟩, ⟨138, true, (393991/1000000)⟩] ++ state50
theorem checked51 : replayWithCorners facts clauses state50 steps51 = some state51 := by
  decide +kernel

def kept52 : List Endpoint := [⟨137, false, (54537/125000)⟩, ⟨167, true, (35467/250000)⟩, ⟨146, true, (98307/250000)⟩, ⟨467, true, (71143/500000)⟩, ⟨145, false, (136549/500000)⟩, ⟨234, true, (179883/1000000)⟩, ⟨138, true, (393991/1000000)⟩, ⟨347, false, (113953/250000)⟩, ⟨146, false, (271133/500000)⟩, ⟨127, false, (2277/5000)⟩, ⟨237, true, (314083/1000000)⟩, ⟨24, true, (196399/500000)⟩, ⟨168, true, (173607/1000000)⟩, ⟨279, true, (43141/250000)⟩, ⟨346, true, (241229/1000000)⟩, ⟨36, true, (7187/62500)⟩, ⟨126, true, (240943/1000000)⟩, ⟨46, true, (173147/1000000)⟩, ⟨149, true, (98281/1000000)⟩, ⟨347, true, (149951/500000)⟩, ⟨127, true, (299563/1000000)⟩, ⟨157, true, (11981/100000)⟩, ⟨569, true, (158691/500000)⟩, ⟨148, true, (165179/500000)⟩, ⟨137, true, (327683/1000000)⟩, ⟨247, true, (65619/200000)⟩, ⟨14, true, (328477/1000000)⟩, ⟨478, true, (72179/500000)⟩, ⟨479, false, (4273/12500)⟩, ⟨17, true, (142477/1000000)⟩, ⟨247, false, (4371/10000)⟩, ⟨27, true, (204147/1000000)⟩, ⟨345, false, (153/500)⟩, ⟨138, false, (69/100)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨259, false, (189/251)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨14, false, (189/251)⟩, ⟨38, false, (31657/55000)⟩, ⟨28, false, (31657/55000)⟩, ⟨24, false, (69/100)⟩, ⟨679, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked52 : references state51 [0, 1, 2, 3, 4, 5, 7, 8, 9, 11, 12, 13, 14, 15, 16, 17, 19, 20, 21, 22, 23, 25, 30, 31, 33, 35, 37, 39, 40, 41, 46, 47, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100] = some kept52 := by decide +kernel

def steps52 : List Step := [⟨.barycentric ⟨(2,4,1), 7, 3,8, false⟩, [38, 47, 20, 25, 58, 54, 6], ⟨378, true, (51417/250000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 4,9, false⟩, [39, 48, 21, 26, 57, 19], ⟨479, true, (4417/40000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 0,2, false⟩, [32, 5, 57, 59, 13, 33], ⟨26, true, (127009/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 0,1, true⟩, [33, 6, 58, 60, 65, 29, 32], ⟨16, true, (38407/250000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 4,9, true⟩, [34, 7, 59, 61, 41, 32], ⟨469, false, (461/800)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 5,1, true⟩, [40, 7, 57, 19, 39, 9], ⟨156, false, (285621/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 0,2, false⟩, [41, 53, 30, 25, 69, 17, 68], ⟨27, true, (205081/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 2,4, true⟩, [42, 54, 31, 26, 12, 45], ⟨247, false, (17469/40000)⟩⟩]
def state52 : List Endpoint := [⟨247, false, (17469/40000)⟩, ⟨27, true, (205081/1000000)⟩, ⟨156, false, (285621/500000)⟩, ⟨469, false, (461/800)⟩, ⟨16, true, (38407/250000)⟩, ⟨26, true, (127009/1000000)⟩, ⟨479, true, (4417/40000)⟩, ⟨378, true, (51417/250000)⟩] ++ kept52
theorem checked52 : replayWithCorners facts clauses kept52 steps52 = some state52 := by
  decide +kernel

def steps53 : List Step := [⟨.barycentric ⟨(3,7,1), 6, 3,8, false⟩, [8, 9, 59, 60, 14, 7], ⟨368, true, (63911/500000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 4,7, true⟩, [9, 10, 60, 61, 16, 56], ⟨467, false, (241669/1000000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 4,8, true⟩, [10, 11, 61, 62, 64, 33, 37], ⟨468, true, (77271/500000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [19, 12, 14, 58, 59, 57, 33], ⟨579, true, (65741/500000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 0,1, true⟩, [7, 55, 10, 15, 38, 8, 72], ⟨17, true, (142621/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 4,9, true⟩, [8, 56, 11, 16, 8], ⟨479, false, (85241/250000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 4,8, true⟩, [8, 15, 59, 35, 63, 37, 3], ⟨478, true, (2891/20000)⟩⟩, ⟨.polynomial 48, [12, 32, 72], ⟨24, true, (98289/250000)⟩⟩]
def state53 : List Endpoint := [⟨24, true, (98289/250000)⟩, ⟨478, true, (2891/20000)⟩, ⟨479, false, (85241/250000)⟩, ⟨17, true, (142621/1000000)⟩, ⟨579, true, (65741/500000)⟩, ⟨468, true, (77271/500000)⟩, ⟨467, false, (241669/1000000)⟩, ⟨368, true, (63911/500000)⟩] ++ state52
theorem checked53 : replayWithCorners facts clauses state52 steps53 = some state53 := by
  decide +kernel

def steps54 : List Step := [⟨.polynomial 36, [77, 3, 63], ⟨14, true, (328621/1000000)⟩⟩, ⟨.polynomial 0, [74, 33, 19], ⟨124, true, (727171/1000000)⟩⟩, ⟨.polynomial 37, [75, 73, 21], ⟨247, true, (164143/500000)⟩⟩, ⟨.polynomial 57, [33, 71, 21], ⟨134, true, (727457/1000000)⟩⟩, ⟨.polynomial 38, [72, 71, 21], ⟨137, true, (81967/250000)⟩⟩, ⟨.polynomial 49, [73, 12, 33], ⟨138, true, (394429/1000000)⟩⟩, ⟨.polynomial 39, [69, 7, 66], ⟨148, true, (6611/20000)⟩⟩, ⟨.polynomial 40, [68, 11, 66], ⟨569, true, (158741/500000)⟩⟩]
def state54 : List Endpoint := [⟨569, true, (158741/500000)⟩, ⟨148, true, (6611/20000)⟩, ⟨138, true, (394429/1000000)⟩, ⟨137, true, (81967/250000)⟩, ⟨134, true, (727457/1000000)⟩, ⟨247, true, (164143/500000)⟩, ⟨124, true, (727171/1000000)⟩, ⟨14, true, (328621/1000000)⟩] ++ state53
theorem checked54 : replayWithCorners facts clauses state53 steps54 = some state54 := by
  decide +kernel

def steps55 : List Step := [⟨.polynomial 60, [8, 79, 17, 81, 16], ⟨26, true, (127393/1000000)⟩⟩, ⟨.polynomial 4, [82, 38, 81, 80, 17], ⟨269, true, (184533/1000000)⟩⟩, ⟨.polynomial 59, [78, 25, 4, 77, 26], ⟨368, true, (25583/200000)⟩⟩, ⟨.polynomial 9, [89, 45, 87, 9, 66], ⟨129, true, (101949/1000000)⟩⟩, ⟨.polynomial 42, [81, 75, 7, 78, 63], ⟨157, true, (29959/250000)⟩⟩, ⟨.polynomial 51, [86, 80, 84, 43, 19], ⟨236, true, (128619/1000000)⟩⟩, ⟨.polynomial 52, [40, 77, 11, 9, 37], ⟨127, true, (15011/50000)⟩⟩, ⟨.polynomial 52, [41, 78, 12, 10, 40], ⟨347, true, (75123/250000)⟩⟩]
def state55 : List Endpoint := [⟨347, true, (75123/250000)⟩, ⟨127, true, (15011/50000)⟩, ⟨236, true, (128619/1000000)⟩, ⟨157, true, (29959/250000)⟩, ⟨129, true, (101949/1000000)⟩, ⟨368, true, (25583/200000)⟩, ⟨269, true, (184533/1000000)⟩, ⟨26, true, (127393/1000000)⟩] ++ state54
theorem checked55 : replayWithCorners facts clauses state54 steps55 = some state55 := by
  decide +kernel

def kept56 : List Endpoint := [⟨347, true, (75123/250000)⟩, ⟨127, true, (15011/50000)⟩, ⟨236, true, (128619/1000000)⟩, ⟨157, true, (29959/250000)⟩, ⟨129, true, (101949/1000000)⟩, ⟨368, true, (25583/200000)⟩, ⟨269, true, (184533/1000000)⟩, ⟨26, true, (127393/1000000)⟩, ⟨569, true, (158741/500000)⟩, ⟨148, true, (6611/20000)⟩, ⟨138, true, (394429/1000000)⟩, ⟨137, true, (81967/250000)⟩, ⟨134, true, (727457/1000000)⟩, ⟨247, true, (164143/500000)⟩, ⟨124, true, (727171/1000000)⟩, ⟨14, true, (328621/1000000)⟩, ⟨24, true, (98289/250000)⟩, ⟨478, true, (2891/20000)⟩, ⟨479, false, (85241/250000)⟩, ⟨17, true, (142621/1000000)⟩, ⟨468, true, (77271/500000)⟩, ⟨247, false, (17469/40000)⟩, ⟨27, true, (205081/1000000)⟩, ⟨16, true, (38407/250000)⟩, ⟨137, false, (54537/125000)⟩, ⟨146, true, (98307/250000)⟩, ⟨347, false, (113953/250000)⟩, ⟨146, false, (271133/500000)⟩, ⟨127, false, (2277/5000)⟩, ⟨346, true, (241229/1000000)⟩, ⟨36, true, (7187/62500)⟩, ⟨345, false, (153/500)⟩, ⟨138, false, (69/100)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨259, false, (189/251)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨14, false, (189/251)⟩, ⟨38, false, (31657/55000)⟩, ⟨28, false, (31657/55000)⟩, ⟨24, false, (69/100)⟩, ⟨679, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked56 : references state55 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 21, 24, 25, 28, 32, 34, 39, 40, 41, 46, 47, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95] = some kept56 := by decide +kernel

def steps56 : List Step := [⟨.polynomial 14, [55, 45, 4, 47, 35], ⟨149, true, (49153/500000)⟩⟩, ⟨.polynomial 15, [13, 59, 10, 31, 54, 24, 33], ⟨46, true, (86921/500000)⟩⟩, ⟨.polynomial 16, [14, 56, 48, 4, 13, 58, 28], ⟨126, true, (241561/1000000)⟩⟩, ⟨.polynomial 53, [12, 5, 13, 59, 56, 0, 37], ⟨268, true, (115987/1000000)⟩⟩, ⟨.polynomial 54, [20, 55, 19, 6, 65, 33, 41], ⟨36, true, (115533/1000000)⟩⟩, ⟨.polynomial 17, [19, 55, 51, 7, 18, 56, 33], ⟨346, true, (241807/1000000)⟩⟩, ⟨.polynomial 18, [60, 5, 48, 20, 12, 52, 33], ⟨279, true, (173219/1000000)⟩⟩, ⟨.polynomial 21, [21, 65, 22, 3, 68, 27, 48], ⟨168, true, (174079/1000000)⟩⟩]
def state56 : List Endpoint := [⟨168, true, (174079/1000000)⟩, ⟨279, true, (173219/1000000)⟩, ⟨346, true, (241807/1000000)⟩, ⟨36, true, (115533/1000000)⟩, ⟨268, true, (115987/1000000)⟩, ⟨126, true, (241561/1000000)⟩, ⟨46, true, (86921/500000)⟩, ⟨149, true, (49153/500000)⟩] ++ kept56
theorem checked56 : replayWithCorners facts clauses kept56 steps56 = some state56 := by
  decide +kernel

def steps57 : List Step := [⟨.polynomial 22, [15, 6, 64], ⟨24, true, (78847/200000)⟩⟩, ⟨.polynomial 56, [11, 63, 59], ⟨237, true, (314619/1000000)⟩⟩, ⟨.polynomial 24, [66, 7, 35], ⟨124, true, (727789/1000000)⟩⟩, ⟨.polynomial 25, [48, 24, 57], ⟨127, false, (455209/1000000)⟩⟩, ⟨.polynomial 46, [6, 63, 37], ⟨134, true, (145607/200000)⟩⟩, ⟨.polynomial 46, [47, 7, 64], ⟨146, false, (67711/125000)⟩⟩, ⟨.polynomial 27, [48, 25, 60], ⟨347, false, (455627/1000000)⟩⟩, ⟨.polynomial 29, [66, 20, 7], ⟨138, true, (197497/500000)⟩⟩]
def state57 : List Endpoint := [⟨138, true, (197497/500000)⟩, ⟨347, false, (455627/1000000)⟩, ⟨146, false, (67711/125000)⟩, ⟨134, true, (145607/200000)⟩, ⟨127, false, (455209/1000000)⟩, ⟨124, true, (727789/1000000)⟩, ⟨237, true, (314619/1000000)⟩, ⟨24, true, (78847/200000)⟩] ++ state56
theorem checked57 : replayWithCorners facts clauses state56 steps57 = some state57 := by
  decide +kernel

def steps58 : List Step := [⟨.polynomial 31, [6, 40], ⟨123, true, (90219/500000)⟩⟩, ⟨.polynomial 32, [7, 38], ⟨234, true, (90153/500000)⟩⟩, ⟨.polynomial 34, [5], ⟨145, false, (54393/200000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,1, false⟩, [59, 15, 77, 26, 34, 8, 28], ⟨146, true, (393543/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [60, 16, 78, 27, 80, 33, 37], ⟨467, true, (71213/500000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 1,7, true⟩, [60, 26, 79, 16, 40, 32, 64], ⟨167, true, (17747/125000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,1, false⟩, [59, 68, 23, 35, 5, 56], ⟨137, false, (436063/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,8, false⟩, [60, 69, 24, 36, 80, 76, 7], ⟨378, true, (20611/100000)⟩⟩]
def state58 : List Endpoint := [⟨378, true, (20611/100000)⟩, ⟨137, false, (436063/1000000)⟩, ⟨167, true, (17747/125000)⟩, ⟨467, true, (71213/500000)⟩, ⟨146, true, (393543/1000000)⟩, ⟨145, false, (54393/200000)⟩, ⟨234, true, (90153/500000)⟩, ⟨123, true, (90219/500000)⟩] ++ state57
theorem checked58 : replayWithCorners facts clauses state57 steps58 = some state58 := by
  decide +kernel

def steps59 : List Step := [⟨.barycentric ⟨(2,4,1), 7, 4,9, false⟩, [61, 70, 25, 37, 79, 23], ⟨479, true, (13807/125000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 0,2, false⟩, [46, 4, 79, 81, 16, 47], ⟨26, true, (127623/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 0,1, true⟩, [47, 5, 80, 82, 87, 41, 45], ⟨16, true, (153741/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 4,9, true⟩, [48, 6, 81, 83, 63, 45], ⟨469, false, (287903/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 5,1, true⟩, [62, 8, 79, 22, 61, 9], ⟨156, false, (35659/62500)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 0,2, false⟩, [63, 75, 40, 29, 91, 20, 90], ⟨27, true, (102841/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 2,4, true⟩, [64, 76, 41, 30, 12, 67], ⟨247, false, (87299/200000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 3,8, false⟩, [8, 9, 81, 82, 15, 7], ⟨368, true, (64099/500000)⟩⟩]
def state59 : List Endpoint := [⟨368, true, (64099/500000)⟩, ⟨247, false, (87299/200000)⟩, ⟨27, true, (102841/500000)⟩, ⟨156, false, (35659/62500)⟩, ⟨469, false, (287903/500000)⟩, ⟨16, true, (153741/1000000)⟩, ⟨26, true, (127623/1000000)⟩, ⟨479, true, (13807/125000)⟩] ++ state58
theorem checked59 : replayWithCorners facts clauses state58 steps59 = some state59 := by
  decide +kernel

def kept60 : List Endpoint := [⟨368, true, (64099/500000)⟩, ⟨247, false, (87299/200000)⟩, ⟨27, true, (102841/500000)⟩, ⟨156, false, (35659/62500)⟩, ⟨469, false, (287903/500000)⟩, ⟨16, true, (153741/1000000)⟩, ⟨26, true, (127623/1000000)⟩, ⟨479, true, (13807/125000)⟩, ⟨378, true, (20611/100000)⟩, ⟨137, false, (436063/1000000)⟩, ⟨167, true, (17747/125000)⟩, ⟨467, true, (71213/500000)⟩, ⟨146, true, (393543/1000000)⟩, ⟨347, false, (455627/1000000)⟩, ⟨146, false, (67711/125000)⟩, ⟨127, false, (455209/1000000)⟩, ⟨237, true, (314619/1000000)⟩, ⟨168, true, (174079/1000000)⟩, ⟨279, true, (173219/1000000)⟩, ⟨346, true, (241807/1000000)⟩, ⟨126, true, (241561/1000000)⟩, ⟨46, true, (86921/500000)⟩, ⟨149, true, (49153/500000)⟩, ⟨157, true, (29959/250000)⟩, ⟨569, true, (158741/500000)⟩, ⟨148, true, (6611/20000)⟩, ⟨14, true, (328621/1000000)⟩, ⟨478, true, (2891/20000)⟩, ⟨345, false, (153/500)⟩, ⟨134, false, (220/251)⟩, ⟨259, false, (189/251)⟩, ⟨124, false, (220/251)⟩, ⟨14, false, (189/251)⟩, ⟨38, false, (31657/55000)⟩, ⟨28, false, (31657/55000)⟩, ⟨679, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked60 : references state59 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 17, 18, 20, 22, 24, 25, 26, 29, 30, 31, 35, 40, 41, 47, 49, 63, 66, 67, 69, 70, 71, 72, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 90, 91, 92, 93] = some kept60 := by decide +kernel

def steps60 : List Step := [⟨.barycentric ⟨(3,7,1), 6, 4,7, true⟩, [9, 10, 43, 44, 13, 39], ⟨467, false, (30181/125000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 4,8, true⟩, [10, 11, 44, 45, 47, 26, 28], ⟨468, true, (4833/31250)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [16, 12, 13, 41, 42, 40, 26], ⟨579, true, (6577/50000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 0,1, true⟩, [7, 38, 10, 14, 29, 8, 54], ⟨17, true, (142707/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 4,8, true⟩, [7, 14, 41, 27, 45, 29, 2], ⟨478, true, (144671/1000000)⟩⟩, ⟨.polynomial 48, [11, 26, 54], ⟨24, true, (78893/200000)⟩⟩, ⟨.polynomial 36, [58, 2, 45], ⟨14, true, (328707/1000000)⟩⟩, ⟨.polynomial 0, [56, 27, 19], ⟨124, true, (91013/125000)⟩⟩]
def state60 : List Endpoint := [⟨124, true, (91013/125000)⟩, ⟨14, true, (328707/1000000)⟩, ⟨24, true, (78893/200000)⟩, ⟨478, true, (144671/1000000)⟩, ⟨17, true, (142707/1000000)⟩, ⟨579, true, (6577/50000)⟩, ⟨468, true, (4833/31250)⟩, ⟨467, false, (30181/125000)⟩] ++ kept60
theorem checked60 : replayWithCorners facts clauses kept60 steps60 = some state60 := by
  decide +kernel

def steps61 : List Step := [⟨.polynomial 37, [57, 55, 19], ⟨247, true, (164213/500000)⟩⟩, ⟨.polynomial 57, [28, 53, 21], ⟨134, true, (14567/20000)⟩⟩, ⟨.polynomial 38, [54, 53, 20], ⟨137, true, (40997/125000)⟩⟩, ⟨.polynomial 49, [55, 11, 28], ⟨138, true, (395277/1000000)⟩⟩, ⟨.polynomial 39, [51, 7, 48], ⟨148, true, (330671/1000000)⟩⟩, ⟨.polynomial 40, [50, 10, 48], ⟨569, true, (15877/50000)⟩⟩, ⟨.polynomial 60, [8, 61, 16, 63, 15], ⟨26, true, (127867/1000000)⟩⟩, ⟨.polynomial 4, [64, 33, 63, 62, 16], ⟨269, true, (18477/100000)⟩⟩]
def state61 : List Endpoint := [⟨269, true, (18477/100000)⟩, ⟨26, true, (127867/1000000)⟩, ⟨569, true, (15877/50000)⟩, ⟨148, true, (330671/1000000)⟩, ⟨138, true, (395277/1000000)⟩, ⟨137, true, (40997/125000)⟩, ⟨134, true, (14567/20000)⟩, ⟨247, true, (164213/500000)⟩] ++ state60
theorem checked61 : replayWithCorners facts clauses state60 steps61 = some state61 := by
  decide +kernel

def steps62 : List Step := [⟨.polynomial 59, [60, 24, 4, 59, 25], ⟨368, true, (64129/500000)⟩⟩, ⟨.polynomial 9, [70, 39, 68, 9, 49], ⟨129, true, (25517/250000)⟩⟩, ⟨.polynomial 42, [63, 57, 7, 60, 47], ⟨157, true, (119851/1000000)⟩⟩, ⟨.polynomial 51, [68, 62, 66, 38, 18], ⟨236, true, (128959/1000000)⟩⟩, ⟨.polynomial 52, [36, 59, 11, 9, 33], ⟨127, true, (30063/100000)⟩⟩, ⟨.polynomial 52, [37, 60, 12, 10, 36], ⟨347, true, (150453/500000)⟩⟩, ⟨.polynomial 14, [70, 60, 4, 62, 52], ⟨149, true, (1229/12500)⟩⟩, ⟨.polynomial 16, [13, 70, 62, 3, 12, 72, 36], ⟨126, true, (241933/1000000)⟩⟩]
def state62 : List Endpoint := [⟨126, true, (241933/1000000)⟩, ⟨149, true, (1229/12500)⟩, ⟨347, true, (150453/500000)⟩, ⟨127, true, (30063/100000)⟩, ⟨236, true, (128959/1000000)⟩, ⟨157, true, (119851/1000000)⟩, ⟨129, true, (25517/250000)⟩, ⟨368, true, (64129/500000)⟩] ++ state61
theorem checked62 : replayWithCorners facts clauses state61 steps62 = some state62 := by
  decide +kernel

def kept63 : List Endpoint := [⟨126, true, (241933/1000000)⟩, ⟨149, true, (1229/12500)⟩, ⟨347, true, (150453/500000)⟩, ⟨127, true, (30063/100000)⟩, ⟨236, true, (128959/1000000)⟩, ⟨157, true, (119851/1000000)⟩, ⟨368, true, (64129/500000)⟩, ⟨269, true, (18477/100000)⟩, ⟨26, true, (127867/1000000)⟩, ⟨569, true, (15877/50000)⟩, ⟨148, true, (330671/1000000)⟩, ⟨138, true, (395277/1000000)⟩, ⟨137, true, (40997/125000)⟩, ⟨247, true, (164213/500000)⟩, ⟨124, true, (91013/125000)⟩, ⟨14, true, (328707/1000000)⟩, ⟨24, true, (78893/200000)⟩, ⟨478, true, (144671/1000000)⟩, ⟨247, false, (87299/200000)⟩, ⟨167, true, (17747/125000)⟩, ⟨146, true, (393543/1000000)⟩, ⟨146, false, (67711/125000)⟩, ⟨127, false, (455209/1000000)⟩, ⟨346, true, (241807/1000000)⟩, ⟨345, false, (153/500)⟩, ⟨134, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨38, false, (31657/55000)⟩, ⟨28, false, (31657/55000)⟩, ⟨679, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked63 : references state62 [0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 11, 12, 13, 15, 16, 17, 18, 19, 25, 34, 36, 38, 39, 43, 52, 53, 55, 57, 58, 59, 61, 62, 63, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77] = some kept63 := by decide +kernel

def steps63 : List Step := [⟨.polynomial 53, [10, 4, 11, 39, 36, 0, 25], ⟨268, true, (58131/500000)⟩⟩, ⟨.polynomial 54, [17, 35, 16, 5, 44, 24, 27], ⟨36, true, (57937/500000)⟩⟩, ⟨.polynomial 17, [16, 35, 34, 6, 15, 36, 24], ⟨346, true, (242197/1000000)⟩⟩, ⟨.polynomial 18, [40, 4, 32, 17, 10, 35, 24], ⟨279, true, (173607/1000000)⟩⟩, ⟨.polynomial 55, [12, 44, 3], ⟨28, true, (337129/1000000)⟩⟩, ⟨.polynomial 44, [3, 45, 11], ⟨38, true, (84283/250000)⟩⟩, ⟨.polynomial 56, [10, 43, 39], ⟨237, true, (314959/1000000)⟩⟩, ⟨.polynomial 24, [46, 7, 27], ⟨124, true, (182119/250000)⟩⟩]
def state63 : List Endpoint := [⟨124, true, (182119/250000)⟩, ⟨237, true, (314959/1000000)⟩, ⟨38, true, (84283/250000)⟩, ⟨28, true, (337129/1000000)⟩, ⟨279, true, (173607/1000000)⟩, ⟨346, true, (242197/1000000)⟩, ⟨36, true, (57937/500000)⟩, ⟨268, true, (58131/500000)⟩] ++ kept63
theorem checked63 : replayWithCorners facts clauses kept63 steps63 = some state63 := by
  decide +kernel

def steps64 : List Step := [⟨.polynomial 46, [5, 42, 28], ⟨134, true, (36437/50000)⟩⟩, ⟨.polynomial 61, [14, 39, 28], ⟨156, true, (354827/1000000)⟩⟩, ⟨.polynomial 34, [1], ⟨145, false, (13563/50000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [39, 10, 51, 19, 53, 24, 28], ⟨467, true, (142517/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,1, false⟩, [39, 18, 52, 10, 27, 3, 22], ⟨146, true, (393737/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 2,9, true⟩, [31, 1, 50, 52, 51, 9], ⟨269, true, (184853/1000000)⟩⟩]
def state64 : List Endpoint := [⟨269, true, (184853/1000000)⟩, ⟨146, true, (393737/1000000)⟩, ⟨467, true, (142517/1000000)⟩, ⟨145, false, (13563/50000)⟩, ⟨156, true, (354827/1000000)⟩, ⟨134, true, (36437/50000)⟩] ++ state63
theorem checked64 : replayWithCorners facts clauses state63 steps64 = some state64 := by
  decide +kernel

def factor0 : Polynomial := [(1,[2, 11]), (-1,[0, 2]), (1,[0, 10]), ((-84283/250000),[])]
def factor1 : Polynomial := [(1,[5]), (-1,[0]), ((-328707/1000000),[])]
def factor2 : Polynomial := [(1,[13]), (-1,[1, 13]), (-1,[3, 12]), (1,[1, 3]), ((-347/500),[])]
def factor3 : Polynomial := [(1,[5]), (-1,[1, 5]), (1,[1, 3]), ((-182119/250000),[])]
def factor4 : Polynomial := [(-1,[11]), (1,[2, 11]), (1,[3, 10]), (-1,[2, 3]), ((-93/1000),[])]
def factor5 : Polynomial := [((-347/500),[]), (1,[2]), (1,[3, 4]), (-1,[2, 3])]
def factor6 : Polynomial := [(1,[5]), (-1,[2, 5]), (1,[2, 3]), ((-36437/50000),[])]
def factor7 : Polynomial := [(1,[4, 5]), (-1,[2, 5]), (1,[2]), ((-347/500),[])]
def factor8 : Polynomial := [(-1,[11]), (-1,[5, 10]), (1,[5]), (1,[3, 10]), ((-330671/1000000),[])]
def factor9 : Polynomial := [(-1,[4, 5]), (1,[3, 4]), (1,[5]), ((-36437/50000),[])]
def factor10 : Polynomial := [(1,[4, 13]), (1,[5, 12]), (-1,[4, 5]), (-1,[12]), ((-93/1000),[])]
def factor11 : Polynomial := [(1,[2, 7]), (-1,[1, 7]), ((-128959/1000000),[])]
def factor12 : Polynomial := [(-1,[6, 13]), (1,[6]), (1,[4, 13]), (1,[7, 12]), (-1,[4, 7]), (-1,[12]), ((-15877/50000),[])]
def factor13 : Polynomial := [(1,[7]), (-1,[2, 7]), (-1,[3, 6]), (1,[2, 3]), ((-242197/1000000),[])]
def factor14 : Polynomial := [(-1,[4, 7]), (-1,[5, 6]), (1,[4, 5]), (1,[6]), ((-354827/1000000),[])]
def factor15 : Polynomial := [(1,[2, 9]), (-1,[1, 9]), ((-314959/1000000),[])]
def factor16 : Polynomial := [(1,[2, 9]), (1,[5, 8]), (-1,[2, 5]), ((-40997/125000),[])]
def factor17 : Polynomial := [(1,[9]), (-1,[2, 9]), (-1,[3, 8]), (1,[2, 3]), ((-150453/500000),[])]
def factor18 : Polynomial := [(1,[6, 9]), (-1,[1, 9]), (-1,[7, 8]), (1,[1, 7]), ((-93/1000),[])]
def factor19 : Polynomial := [(1,[6, 13]), (-1,[1, 13]), (-1,[7, 12]), (1,[1, 7]), ((-184853/1000000),[])]
def factor20 : Polynomial := [(1,[8, 13]), (-1,[1, 13]), (-1,[9, 12]), (1,[1, 9]), ((-173607/1000000),[])]
def factor21 : Polynomial := [(-1,[7]), (-1,[5, 6]), (1,[5]), (1,[3, 6]), ((-393737/1000000),[])]
def factor22 : Polynomial := [(1,[6, 11]), (-1,[0, 6]), (-1,[7, 10]), (1,[0, 10]), ((-93/1000),[])]
def factor23 : Polynomial := [(1,[1, 9]), (1,[5, 8]), (-1,[1, 5]), ((-30063/100000),[])]
def factor24 : Polynomial := [(1,[1, 7]), (1,[5, 6]), (-1,[1, 5]), ((-241933/1000000),[])]
def factor25 : Polynomial := [(1,[5]),(-1,[3])]
def factor26 : Polynomial := [(1,[2]),(-1,[4])]
def factor27 : Polynomial := [(1,[0, 2]), (-1,[0, 1]), ((-93/1000),[])]
def factor28 : Polynomial := [(1,[4]), (-1,[12]), (-1,[3, 4]), (1,[3, 12]), ((-93/1000),[])]
def factor29 : Polynomial := [(1,[4]), (-1,[12]), (-1,[4, 5]), (1,[5, 12]), ((-93/1000),[])]
def factor30 : Polynomial := [(1,[5, 12]), (-1,[0, 12]), ((-93/1000),[])]
def factor31 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor32 : Polynomial := [(1,[4]),(-1,[3])]
namespace CoordinateRelation33
def terms : SignedPoly := [(1,[(0,3,1)]),(-1,[(0,5,1)])]
end CoordinateRelation33
def factor33 : Polynomial := [(1,[2, 5]), (-1,[0, 2]), (-1,[4, 5]), (1,[0, 4])]
def factor34 : Polynomial := [(1,[1, 11]), (-1,[0, 1]), (1,[0, 10]), ((-337129/1000000),[])]
def factor35 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor36 : Polynomial := [(1,[5, 12]), (-1,[0, 12]), ((-93/1000),[])]
def factor37 : Polynomial := [(-1,[9]), (-1,[5, 8]), (1,[5]), (1,[3, 8]), ((-93/1000),[])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13, factor14, factor15, factor16, factor17, factor18, factor19, factor20, factor21, factor22, factor23, factor24, factor25, factor26, factor27, factor28, factor29, factor30, factor31, factor32, factor33, factor34, factor35, factor36, factor37]
theorem coordinateFactors_hold (p : UpperPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state64, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
  · have he := hb (⟨38, true, (84283/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,8) true hs (by decide) (by decide +kernel)
    change (((84283/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,8)) at he
    rw [← hsg] at he
    unfold factor0
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨14, true, (328707/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,1) true hs (by decide) (by decide +kernel)
    change (((328707/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,1)) at he
    rw [← hsg] at he
    unfold factor1
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨249, true, (347/500)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,9) true hs (by decide) (by decide +kernel)
    change (((347/500):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,9)) at he
    rw [← hsg] at he
    unfold factor2
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨124, true, (182119/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,1) true hs (by decide) (by decide +kernel)
    change (((182119/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,1)) at he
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
  · have he := hb (⟨345, false, (153/500)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,5) true hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (3,4,5)) ≤ (((153/500):ℚ):ℝ) at he
    rw [← hsg] at he
    unfold factor5
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨134, true, (36437/50000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,1) true hs (by decide) (by decide +kernel)
    change (((36437/50000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,1)) at he
    rw [← hsg] at he
    unfold factor6
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨135, true, (347/500)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,5,1) true hs (by decide) (by decide +kernel)
    change (((347/500):ℚ):ℝ) ≤ areaVars W (areaIndex (3,5,1)) at he
    rw [← hsg] at he
    unfold factor7
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨148, true, (330671/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,8) true hs (by decide) (by decide +kernel)
    change (((330671/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,8)) at he
    rw [← hsg] at he
    unfold factor8
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨145, false, (13563/50000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,5,1) true hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (4,5,1)) ≤ (((13563/50000):ℚ):ℝ) at he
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
  · have he := hb (⟨236, true, (128959/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,6) true hs (by decide) (by decide +kernel)
    change (((128959/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,6)) at he
    rw [← hsg] at he
    unfold factor11
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨569, true, (15877/50000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,6,9) false hs (by decide) (by decide +kernel)
    change (((15877/50000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,6,9)) at he
    rw [← hsg] at he
    unfold factor12
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨346, true, (242197/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,6) true hs (by decide) (by decide +kernel)
    change (((242197/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,6)) at he
    rw [← hsg] at he
    unfold factor13
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨156, true, (354827/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,1,6) true hs (by decide) (by decide +kernel)
    change (((354827/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,1,6)) at he
    rw [← hsg] at he
    unfold factor14
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨237, true, (314959/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,7) true hs (by decide) (by decide +kernel)
    change (((314959/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,7)) at he
    rw [← hsg] at he
    unfold factor15
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨137, true, (40997/125000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,1,7) false hs (by decide) (by decide +kernel)
    change (((40997/125000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,1,7)) at he
    rw [← hsg] at he
    unfold factor16
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨347, true, (150453/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,7) true hs (by decide) (by decide +kernel)
    change (((150453/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,7)) at he
    rw [← hsg] at he
    unfold factor17
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨267, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,6,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,6,7)) at he
    rw [← hsg] at he
    unfold factor18
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨269, true, (184853/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,6,9) true hs (by decide) (by decide +kernel)
    change (((184853/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,6,9)) at he
    rw [← hsg] at he
    unfold factor19
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨279, true, (173607/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,7,9) true hs (by decide) (by decide +kernel)
    change (((173607/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,7,9)) at he
    rw [← hsg] at he
    unfold factor20
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨146, true, (393737/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,6) true hs (by decide) (by decide +kernel)
    change (((393737/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,6)) at he
    rw [← hsg] at he
    unfold factor21
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨68, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,6,8) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,6,8)) at he
    rw [← hsg] at he
    unfold factor22
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨127, true, (30063/100000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,1,7) false hs (by decide) (by decide +kernel)
    change (((30063/100000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,1,7)) at he
    rw [← hsg] at he
    unfold factor23
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨126, true, (241933/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,1,6) false hs (by decide) (by decide +kernel)
    change (((241933/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,1,6)) at he
    rw [← hsg] at he
    unfold factor24
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.1
    unfold factor25
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.2.2
    unfold factor26
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.projected_budgets.2.t2
    unfold factor27
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t6
    unfold factor28
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t7
    unfold factor29
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t8
    unfold factor30
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t1
    unfold factor31
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.contact_order
    unfold factor32
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have hr := signed_clause hs CoordinateRelation33.terms (by simpa [CoordinateRelation33.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.2.2) (by decide +kernel)
    have hrel := nonneg_of_index_clause (p := CoordinateRelation33.terms) hs (by decide +kernel) hr
    unfold factor33
    norm_num [CoordinateRelation33.terms,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]
  · have he := hb (⟨28, true, (337129/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,8) true hs (by decide) (by decide +kernel)
    change (((337129/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,8)) at he
    rw [← hsg] at he
    unfold factor34
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨12, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,1) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,1)) at he
    rw [← hsg] at he
    unfold factor35
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨19, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,9)) at he
    rw [← hsg] at he
    unfold factor36
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨147, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,7)) at he
    rw [← hsg] at he
    unfold factor37
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]

def terminalBox : Box := [((10013/62500),(544559/1000000)), ((2042/15625),(453531/1000000)), ((322769/500000),(855993/1000000)), ((322769/500000),(855993/1000000)), ((322769/500000),(855993/1000000)), ((322769/500000),(34873/40000)), ((170357/500000),(40673/62500)), ((88867/500000),(8953/20000)), ((89729/250000),(637591/1000000)), ((253483/500000),(19397/25000)), ((834121/1000000),1), ((13497/62500),(532991/1000000)), ((2042/15625),(407077/1000000)), ((39893/50000),1)]

def box0 : Box := [((31/251),(136947/250000)), ((31/251),(260199/500000)), ((267153/500000),(175107/200000)), ((26747/50000),(220/251)), ((536179/1000000),(220/251)), ((567867/1000000),(220/251)), ((8067/31250),(91949/125000)), ((31/251),(4697/8000)), ((113017/500000),(147117/200000)), ((370523/1000000),(156699/200000)), ((70911/100000),1), ((64651/500000),(31657/55000)), ((31/251),(92931/200000)), ((144339/200000),1)]
def cutGroup0 : List Cut := [⟨0,11,true,(64651/500000)⟩, ⟨1,0,false,(136947/250000)⟩, ⟨2,12,false,(92931/200000)⟩, ⟨2,13,true,(144339/200000)⟩, ⟨3,5,true,(567867/1000000)⟩, ⟨4,2,false,(175107/200000)⟩, ⟨4,10,true,(70911/100000)⟩, ⟨5,4,true,(536179/1000000)⟩]
theorem cutCheck0 : refineBox coordinateFactors BoundsRppmmm.Stage1.terminalBox cutGroup0 = some box0 := by
  decide +kernel

def box1 : Box := [((31/251),(136947/250000)), ((31/251),(260199/500000)), ((267153/500000),(175107/200000)), ((15267/25000),(220/251)), ((34741/62500),(220/251)), ((567867/1000000),(220/251)), ((8067/31250),(68133/100000)), ((171481/1000000),(289147/500000)), ((113017/500000),(147117/200000)), ((370523/1000000),(156699/200000)), ((70911/100000),1), ((64651/500000),(17057/31250)), ((31/251),(92931/200000)), ((734863/1000000),1)]
def cutGroup1 : List Cut := [⟨6,3,true,(599959/1000000)⟩, ⟨7,4,true,(34741/62500)⟩, ⟨8,11,false,(17057/31250)⟩, ⟨9,3,true,(15267/25000)⟩, ⟨10,13,true,(734863/1000000)⟩, ⟨11,7,true,(171481/1000000)⟩, ⟨12,7,false,(289147/500000)⟩, ⟨13,6,false,(68133/100000)⟩]
theorem cutCheck1 : refineBox coordinateFactors box0 cutGroup1 = some box1 := by
  decide +kernel

def box2 : Box := [((31/251),(136947/250000)), ((31/251),(473543/1000000)), ((267153/500000),(175107/200000)), ((15267/25000),(220/251)), ((34741/62500),(220/251)), ((567867/1000000),(220/251)), ((154179/500000),(68133/100000)), ((171481/1000000),(22707/40000)), ((37139/125000),(20109/31250)), ((104703/250000),(156699/200000)), ((70911/100000),1), ((64651/500000),(17057/31250)), ((31/251),(92931/200000)), ((734863/1000000),1)]
def cutGroup2 : List Cut := [⟨14,7,false,(22707/40000)⟩, ⟨15,1,false,(473543/1000000)⟩, ⟨15,9,true,(104703/250000)⟩, ⟨16,8,true,(245103/1000000)⟩, ⟨17,8,false,(20109/31250)⟩, ⟨18,6,true,(134409/500000)⟩, ⟨19,6,true,(154179/500000)⟩, ⟨20,8,true,(37139/125000)⟩]
theorem cutCheck2 : refineBox coordinateFactors box1 cutGroup2 = some box2 := by
  decide +kernel

def box3 : Box := [((24733/200000),(136947/250000)), ((31/251),(473543/1000000)), ((34741/62500),(175107/200000)), ((15267/25000),(220/251)), ((34741/62500),(175107/200000)), ((15267/25000),(220/251)), ((335531/1000000),(68133/100000)), ((171481/1000000),(454183/1000000)), ((34959/100000),(20109/31250)), ((104703/250000),(156699/200000)), ((70911/100000),1), ((64651/500000),(17057/31250)), ((31/251),(92931/200000)), ((734863/1000000),1)]
def cutGroup3 : List Cut := [⟨21,7,false,(241379/500000)⟩, ⟨22,7,false,(454183/1000000)⟩, ⟨23,8,true,(34959/100000)⟩, ⟨24,6,true,(335531/1000000)⟩, ⟨25,5,true,(15267/25000)⟩, ⟨26,2,true,(34741/62500)⟩, ⟨26,4,false,(175107/200000)⟩, ⟨27,0,true,(24733/200000)⟩]
theorem cutCheck3 : refineBox coordinateFactors box2 cutGroup3 = some box3 := by
  decide +kernel

def box4 : Box := [((149409/1000000),(136947/250000)), ((3089/25000),(473543/1000000)), ((15267/25000),(175107/200000)), ((15267/25000),(175107/200000)), ((15267/25000),(175107/200000)), ((15267/25000),(175267/200000)), ((335531/1000000),(68133/100000)), ((171481/1000000),(454183/1000000)), ((34959/100000),(20109/31250)), ((104703/250000),(156699/200000)), ((70911/100000),1), ((64651/500000),(17057/31250)), ((3089/25000),(92931/200000)), ((734863/1000000),1)]
def cutGroup4 : List Cut := [⟨28,3,false,(175267/200000)⟩, ⟨29,5,false,(175267/200000)⟩, ⟨30,12,true,(3089/25000)⟩, ⟨31,1,true,(3089/25000)⟩, ⟨32,3,false,(175107/200000)⟩, ⟨32,4,true,(15267/25000)⟩, ⟨33,2,true,(15267/25000)⟩, ⟨34,0,true,(149409/1000000)⟩]
theorem cutCheck4 : refineBox coordinateFactors box3 cutGroup4 = some box4 := by
  decide +kernel

def box5 : Box := [((149409/1000000),(136907/250000)), ((25587/200000),(473543/1000000)), ((15267/25000),(107719/125000)), ((15267/25000),(175107/200000)), ((15267/25000),(175107/200000)), ((15267/25000),(175267/200000)), ((335531/1000000),(68133/100000)), ((171481/1000000),(454183/1000000)), ((34959/100000),(20109/31250)), ((104703/250000),(156699/200000)), ((403547/500000),1), ((101417/500000),(17057/31250)), ((25587/200000),(1311/3125)), ((29739/40000),1)]
def cutGroup5 : List Cut := [⟨35,1,true,(25587/200000)⟩, ⟨0,11,true,(101417/500000)⟩, ⟨1,0,false,(136907/250000)⟩, ⟨36,12,true,(25587/200000)⟩, ⟨2,12,false,(1311/3125)⟩, ⟨2,13,true,(29739/40000)⟩, ⟨4,2,false,(107719/125000)⟩, ⟨4,10,true,(403547/500000)⟩]
theorem cutCheck5 : refineBox coordinateFactors box4 cutGroup5 = some box5 := by
  decide +kernel

def box6 : Box := [((149409/1000000),(136907/250000)), ((25587/200000),(5747/12500)), ((15267/25000),(107719/125000)), ((126929/200000),(175107/200000)), ((15267/25000),(175107/200000)), ((15267/25000),(437801/500000)), ((335531/1000000),(656841/1000000)), ((175737/1000000),(454183/1000000)), ((34959/100000),(20109/31250)), ((214603/500000),(156699/200000)), ((403547/500000),1), ((101417/500000),(545019/1000000)), ((25587/200000),(1311/3125)), ((773789/1000000),1)]
def cutGroup6 : List Cut := [⟨6,3,true,(126929/200000)⟩, ⟨8,11,false,(545019/1000000)⟩, ⟨10,5,false,(437801/500000)⟩, ⟨10,13,true,(773789/1000000)⟩, ⟨11,7,true,(175737/1000000)⟩, ⟨13,6,false,(656841/1000000)⟩, ⟨15,1,false,(5747/12500)⟩, ⟨15,9,true,(214603/500000)⟩]
theorem cutCheck6 : refineBox coordinateFactors box5 cutGroup6 = some box6 := by
  decide +kernel

def box7 : Box := [((149409/1000000),(136907/250000)), ((25587/200000),(5747/12500)), ((15267/25000),(107719/125000)), ((126929/200000),(175107/200000)), ((15267/25000),(107719/125000)), ((126929/200000),(437801/500000)), ((337941/1000000),(656841/1000000)), ((175737/1000000),(453753/1000000)), ((89233/250000),(128357/200000)), ((245013/500000),(782579/1000000)), ((403547/500000),1), ((101417/500000),(545019/1000000)), ((25587/200000),(1311/3125)), ((773789/1000000),1)]
def cutGroup7 : List Cut := [⟨16,9,true,(245013/500000)⟩, ⟨17,8,false,(128357/200000)⟩, ⟨37,9,false,(782579/1000000)⟩, ⟨22,7,false,(453753/1000000)⟩, ⟨23,8,true,(89233/250000)⟩, ⟨24,6,true,(337941/1000000)⟩, ⟨25,5,true,(126929/200000)⟩, ⟨26,4,false,(107719/125000)⟩]
theorem cutCheck7 : refineBox coordinateFactors box6 cutGroup7 = some box7 := by
  decide +kernel

def box8 : Box := [((10013/62500),(136907/250000)), ((64239/500000),(5747/12500)), ((126929/200000),(107719/125000)), ((126929/200000),(107719/125000)), ((126929/200000),(107719/125000)), ((126929/200000),(436633/500000)), ((337941/1000000),(656841/1000000)), ((175737/1000000),(453753/1000000)), ((89233/250000),(128357/200000)), ((245013/500000),(782579/1000000)), ((403547/500000),1), ((101417/500000),(545019/1000000)), ((64239/500000),(1311/3125)), ((773789/1000000),1)]
def cutGroup8 : List Cut := [⟨28,3,false,(436633/500000)⟩, ⟨29,5,false,(436633/500000)⟩, ⟨30,12,true,(64239/500000)⟩, ⟨31,1,true,(64239/500000)⟩, ⟨32,3,false,(107719/125000)⟩, ⟨32,4,true,(126929/200000)⟩, ⟨33,2,true,(126929/200000)⟩, ⟨34,0,true,(10013/62500)⟩]
theorem cutCheck8 : refineBox coordinateFactors box7 cutGroup8 = some box8 := by
  decide +kernel

def box9 : Box := [((10013/62500),(544559/1000000)), ((16303/125000),(5747/12500)), ((126929/200000),(855993/1000000)), ((322769/500000),(107719/125000)), ((126929/200000),(107719/125000)), ((126929/200000),(436633/500000)), ((337941/1000000),(656841/1000000)), ((175737/1000000),(453753/1000000)), ((89233/250000),(128357/200000)), ((245013/500000),(782579/1000000)), ((834121/1000000),1), ((13497/62500),(545019/1000000)), ((16303/125000),(407077/1000000)), ((773789/1000000),1)]
def cutGroup9 : List Cut := [⟨35,1,true,(16303/125000)⟩, ⟨0,11,true,(13497/62500)⟩, ⟨1,0,false,(544559/1000000)⟩, ⟨36,12,true,(16303/125000)⟩, ⟨2,12,false,(407077/1000000)⟩, ⟨4,2,false,(855993/1000000)⟩, ⟨4,10,true,(834121/1000000)⟩, ⟨6,3,true,(322769/500000)⟩]
theorem cutCheck9 : refineBox coordinateFactors box8 cutGroup9 = some box9 := by
  decide +kernel

def box10 : Box := [((10013/62500),(544559/1000000)), ((16303/125000),(453531/1000000)), ((126929/200000),(855993/1000000)), ((322769/500000),(107719/125000)), ((126929/200000),(107719/125000)), ((126929/200000),(174567/200000)), ((337941/1000000),(40673/62500)), ((88867/500000),(453753/1000000)), ((89233/250000),(637591/1000000)), ((253483/500000),(782579/1000000)), ((834121/1000000),1), ((13497/62500),(532991/1000000)), ((16303/125000),(407077/1000000)), ((39893/50000),1)]
def cutGroup10 : List Cut := [⟨8,11,false,(532991/1000000)⟩, ⟨10,5,false,(174567/200000)⟩, ⟨10,13,true,(39893/50000)⟩, ⟨11,7,true,(88867/500000)⟩, ⟨13,6,false,(40673/62500)⟩, ⟨15,1,false,(453531/1000000)⟩, ⟨16,9,true,(253483/500000)⟩, ⟨17,8,false,(637591/1000000)⟩]
theorem cutCheck10 : refineBox coordinateFactors box9 cutGroup10 = some box10 := by
  decide +kernel

def box11 : Box := [((10013/62500),(544559/1000000)), ((16303/125000),(453531/1000000)), ((126929/200000),(855993/1000000)), ((322769/500000),(107719/125000)), ((126929/200000),(855993/1000000)), ((322769/500000),(34873/40000)), ((170357/500000),(40673/62500)), ((88867/500000),(8953/20000)), ((89729/250000),(637591/1000000)), ((253483/500000),(19397/25000)), ((834121/1000000),1), ((13497/62500),(532991/1000000)), ((2042/15625),(407077/1000000)), ((39893/50000),1)]
def cutGroup11 : List Cut := [⟨37,9,false,(19397/25000)⟩, ⟨22,7,false,(8953/20000)⟩, ⟨23,8,true,(89729/250000)⟩, ⟨24,6,true,(170357/500000)⟩, ⟨25,5,true,(322769/500000)⟩, ⟨26,4,false,(855993/1000000)⟩, ⟨29,5,false,(34873/40000)⟩, ⟨30,12,true,(2042/15625)⟩]
theorem cutCheck11 : refineBox coordinateFactors box10 cutGroup11 = some box11 := by
  decide +kernel

def cutGroup12 : List Cut := [⟨31,1,true,(2042/15625)⟩, ⟨32,3,false,(855993/1000000)⟩, ⟨32,4,true,(322769/500000)⟩, ⟨33,2,true,(322769/500000)⟩]
theorem cutCheck12 : refineBox coordinateFactors box11 cutGroup12 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : UpperPlacement a h b c e f X) (hbox : BoundsRppmmm.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state64, e.Holds (areaVars W)) :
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
    (hc : Crossings V (X 0) (X 1) 1 5)
    (hbox : BoundsRppmmm.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hEHP : OrientHolds true (Bracket.eval W (4,1,6)))
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds false (Bracket.eval W (0,5,7)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAEQ : OrientHolds true (Bracket.eval W (0,4,7)))
    (hAPR : OrientHolds true (Bracket.eval W (0,6,8)))
    (hBEP : OrientHolds true (Bracket.eval W (2,4,6))) : terminalBox.Holds (coords a h b c e f X) := by
  have hs := signs_hold p hc hbox hEHP hEHQ hAFP hAFQ hAEP hAEQ hAPR hBEP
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
  have hkept34 := retain_endpoints hstate33 retainChecked34
  have hstate34 := replayWithCorners_sound hs hx hr hkept34 checked34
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
  exact coordinate_bounds p hbox hs hstate64


end Stage0

namespace Stage1

def facts : List SFact := [Bracket.fact (1,8,7) true, Bracket.fact (6,8,2) false, Bracket.fact (1,6,8) true, Bracket.fact (6,0,3) true, Bracket.fact (6,8,9) true, Bracket.fact (5,7,8) true, Bracket.fact (5,6,8) true, Bracket.fact (4,7,9) false, Bracket.fact (4,6,9) false, Bracket.fact (2,7,8) false, Bracket.fact (2,1,7) false, Bracket.fact (2,1,6) false, Bracket.fact (2,4,7) true, Bracket.fact (0,7,9) true, Bracket.fact (0,7,8) false, Bracket.fact (0,6,9) true, Bracket.fact (0,3,7) true, Bracket.fact (4,1,6) true, Bracket.fact (4,1,7) true, Bracket.fact (0,5,6) false, Bracket.fact (0,5,7) false, Bracket.fact (0,4,6) false, Bracket.fact (0,4,7) true, Bracket.fact (0,6,8) true, Bracket.fact (2,4,6) true] ++ base

theorem signs_hold (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 1 5)
    (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
    (hEHP : OrientHolds true (Bracket.eval W (4,1,6)))
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds false (Bracket.eval W (0,5,7)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAEQ : OrientHolds true (Bracket.eval W (0,4,7)))
    (hAPR : OrientHolds true (Bracket.eval W (0,6,8)))
    (hBEP : OrientHolds true (Bracket.eval W (2,4,6))) : AllHold (SFact.Holds W) facts := by
  have hP := p.upper_in_radial_octagon 0 p.upperP
  have hQ := p.upper_in_radial_octagon 1 p.upperQ
  let tb0 := Bracket.fact (4,1,6) true :: Bracket.fact (4,1,7) true :: Bracket.fact (0,5,6) false :: Bracket.fact (0,5,7) false :: Bracket.fact (0,4,6) false :: Bracket.fact (0,4,7) true :: Bracket.fact (0,6,8) true :: Bracket.fact (2,4,6) true :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,6) true hEHP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) true hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) false hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,7) false hAFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,6) false hAEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,7) true hAEQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,8) true hAPR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,4,6) true hBEP, base_holds p hc⟩⟩⟩⟩⟩⟩⟩⟩
  have hf0 : SFact.Holds W (Bracket.fact (0,3,7) true) := by
    apply Bracket.fact_intro (0,3,7) true
    have hl := p.domain.abs_clearance (a := 0) (b := 3) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 7 false
            [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((-32654318639/200000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 6 9 false
            [(-1,[6, 13]), (1,[0, 6]), (1,[7, 12]), (-1,[0, 12])] ((-49484020153/500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb2 := (Bracket.fact (0,6,9) true) :: tb1
  have ht2 : AllHold (SFact.Holds W) tb2 :=
    List.forall_mem_cons.mpr ⟨hf1,ht1⟩
  have hf2 : SFact.Holds W (Bracket.fact (0,7,8) false) := by
    apply Bracket.fact_intro (0,7,8) false
    have hl := p.domain.abs_clearance (a := 0) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 7 8 true
            [(1,[8, 11]), (-1,[0, 8]), (-1,[9, 10]), (1,[0, 10])] ((261258279/7812500000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb3 := (Bracket.fact (0,7,8) false) :: tb2
  have ht3 : AllHold (SFact.Holds W) tb3 :=
    List.forall_mem_cons.mpr ⟨hf2,ht2⟩
  have hf3 : SFact.Holds W (Bracket.fact (0,7,9) true) := by
    apply Bracket.fact_intro (0,7,9) true
    have hl := p.domain.abs_clearance (a := 0) (b := 7) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 7 9 false
            [(-1,[8, 13]), (1,[0, 8]), (1,[9, 12]), (-1,[0, 12])] ((2720300689/125000000000))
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
            [(-1,[9]), (1,[1, 9]), (1,[3, 8]), (-1,[1, 3])] ((-6806207713/1000000000000))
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
            [(-1,[1, 7]), (-1,[5, 6]), (1,[1, 5])] ((17748802271/1000000000000))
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
            [(-1,[1, 9]), (-1,[5, 8]), (1,[1, 5])] ((-147437074571/1000000000000))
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
            [(1,[8, 11]), (-1,[1, 11]), (-1,[9, 10]), (1,[1, 9])] ((-17288375481/200000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb8 := (Bracket.fact (2,7,8) false) :: tb7
  have ht8 : AllHold (SFact.Holds W) tb8 :=
    List.forall_mem_cons.mpr ⟨hf7,ht7⟩
  have hf8 : SFact.Holds W (Bracket.fact (4,6,9) false) := by
    apply Bracket.fact_intro (4,6,9) false
    have hl := p.domain.abs_clearance (a := 4) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 6 9 true
            [(1,[6, 13]), (-1,[3, 6]), (-1,[13]), (-1,[7, 12]), (1,[7]), (1,[3, 12])] ((-5329001979/31250000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb9 := (Bracket.fact (4,6,9) false) :: tb8
  have ht9 : AllHold (SFact.Holds W) tb9 :=
    List.forall_mem_cons.mpr ⟨hf8,ht8⟩
  have hf9 : SFact.Holds W (Bracket.fact (4,7,9) false) := by
    apply Bracket.fact_intro (4,7,9) false
    have hl := p.domain.abs_clearance (a := 4) (b := 7) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 7 9 true
            [(1,[8, 13]), (-1,[3, 8]), (-1,[13]), (-1,[9, 12]), (1,[9]), (1,[3, 12])] ((29052500503/500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb10 := (Bracket.fact (4,7,9) false) :: tb9
  have ht10 : AllHold (SFact.Holds W) tb10 :=
    List.forall_mem_cons.mpr ⟨hf9,ht9⟩
  have hf10 : SFact.Holds W (Bracket.fact (5,6,8) true) := by
    apply Bracket.fact_intro (5,6,8) true
    have hl := p.domain.abs_clearance (a := 5) (b := 6) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 6 8 false
            [(-1,[6, 11]), (1,[6]), (1,[4, 11]), (1,[7, 10]), (-1,[4, 7]), (-1,[10])] ((-77857320073/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb11 := (Bracket.fact (5,6,8) true) :: tb10
  have ht11 : AllHold (SFact.Holds W) tb11 :=
    List.forall_mem_cons.mpr ⟨hf10,ht10⟩
  have hf11 : SFact.Holds W (Bracket.fact (5,7,8) true) := by
    apply Bracket.fact_intro (5,7,8) true
    have hl := p.domain.abs_clearance (a := 5) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 7 8 false
            [(-1,[8, 11]), (1,[8]), (1,[4, 11]), (1,[9, 10]), (-1,[4, 9]), (-1,[10])] ((-45976542483/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb12 := (Bracket.fact (5,7,8) true) :: tb11
  have ht12 : AllHold (SFact.Holds W) tb12 :=
    List.forall_mem_cons.mpr ⟨hf11,ht11⟩
  have hf12 : SFact.Holds W (Bracket.fact (6,8,9) true) := by
    apply Bracket.fact_intro (6,8,9) true
    have hl := p.domain.abs_clearance (a := 6) (b := 8) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 6 8 9 false
            [(-1,[10, 13]), (1,[7, 10]), (1,[6, 13]), (1,[11, 12]), (-1,[6, 11]), (-1,[7, 12])] ((5628944171/100000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb13 := (Bracket.fact (6,8,9) true) :: tb12
  have ht13 : AllHold (SFact.Holds W) tb13 :=
    List.forall_mem_cons.mpr ⟨hf12,ht12⟩
  let tb16 := (Bracket.fact (6,8,2) false) :: (Bracket.fact (1,6,8) true) :: (Bracket.fact (6,0,3) true) :: tb13
  have ht16 : AllHold (SFact.Holds W) tb16 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨2, .hull 6, .central false, .hull 5, false, true⟩, ⟨3, .central false, .hull 4, .hull 5, false, true⟩, ⟨1, .central false, .hull 2, .hull 3, false, false⟩]) ht13 (by rfl)
  have hf16 : SFact.Holds W (Bracket.fact (1,8,7) true) := by
    apply Bracket.fact_intro (1,8,7) true
    change 0 < sarea (W 1) (W 8) (W 7)
    by_contra! hn
    have hne := p.actual_noncollinear 1 8 7 (by decide) (by decide) (by decide)
    have hp : OrientHolds false (Bracket.eval W (1,8,7)) :=
      lt_of_le_of_ne hn hne
    let ts := (Bracket.fact (1,8,7) false) :: tb16
    have hts : AllHold (SFact.Holds W) ts :=
      List.forall_mem_cons.mpr ⟨Bracket.fact_intro (1,8,7) false hp,ht16⟩
    have hl := p.domain.triangle_checked (t := (3,1,8)) (sg := false) (ps := [6, 7]) hts (by decide +kernel)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 1 8 false
          [(1,[2, 11]), (1,[5, 10]), (-1,[2, 5])] ((163273694327/250000000000))
          (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
          (by decide +kernel) (by decide +kernel) hbox
    norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,sgArea,quadArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hl hu
    nlinarith only [hl,hu]
  let tb17 := (Bracket.fact (1,8,7) true) :: tb16
  have ht17 : AllHold (SFact.Holds W) tb17 :=
    List.forall_mem_cons.mpr ⟨hf16,ht16⟩
  exact ht17

def seeds : List Endpoint := [⟨157, false, (98509994103/250000000000)⟩, ⟨149, false, (177231/500000)⟩, ⟨138, false, (163273694327/250000000000)⟩, ⟨137, false, (130790264641/250000000000)⟩, ⟨135, false, (855993/1000000)⟩, ⟨349, false, (15903399921/20000000000)⟩, ⟨134, false, (53850302649/62500000000)⟩, ⟨345, false, (177231/500000)⟩, ⟨259, false, (145061/200000)⟩, ⟨125, false, (16088148663/20000000000)⟩, ⟨249, false, (13583/15625)⟩, ⟨247, false, (65893993487/125000000000)⟩, ⟨124, false, (13589936681/15625000000)⟩, ⟨57, false, (8064110687/25000000000)⟩, ⟨14, false, (711617/1000000)⟩, ⟨45, false, (26324652123/50000000000)⟩, ⟨38, false, (16784106763/31250000000)⟩, ⟨35, false, (855993/1000000)⟩, ⟨28, false, (8485112519/15625000000)⟩, ⟨25, false, (336347652129/500000000000)⟩, ⟨24, false, (342901986727/500000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨148, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (8649697351/62500000000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨138, true, (279/1000)⟩, ⟨137, true, (279/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (144007/1000000)⟩, ⟨279, true, (93/1000)⟩, ⟨278, true, (279/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨247, true, (279/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (279/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨123, true, (61973907383/500000000000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨14, true, (279/1000)⟩, ⟨45, true, (279/1000)⟩, ⟨38, true, (279/1000)⟩, ⟨37, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨34, true, (23675347877/50000000000)⟩, ⟨28, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : UpperPlacement a h b c e f X) (hbox : Stage0.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (5,1,7) true (98509994103/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 1 7 true
              [(-1,[4, 9]), (-1,[5, 8]), (1,[4, 5]), (1,[8])] ((98509994103/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,1,9) false (177231/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 1 9 false
              [(1,[13]), (1,[5, 12]), (-1,[5]), (-1,[3, 12])] ((177231/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,1,8) false (163273694327/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 1 8 false
              [(1,[2, 11]), (1,[5, 10]), (-1,[2, 5])] ((163273694327/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,1,7) false (130790264641/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 1 7 false
              [(1,[2, 9]), (1,[5, 8]), (-1,[2, 5])] ((130790264641/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,1) true (855993/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 1 true
              [(1,[4, 5]), (-1,[2, 5]), (1,[2])] ((855993/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,9) true (15903399921/20000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 9 true
              [(1,[13]), (-1,[2, 13]), (-1,[3, 12]), (1,[2, 3])] ((15903399921/20000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,1) true (53850302649/62500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 1 true
              [(1,[5]), (-1,[2, 5]), (1,[2, 3])] ((53850302649/62500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,5) true (177231/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 5 true
              [(1,[]), (-1,[2]), (-1,[3, 4]), (1,[2, 3])] ((177231/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,9) true (145061/200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 5 9 true
              [(1,[4, 13]), (-1,[1, 13]), (-1,[12]), (1,[1])] ((145061/200000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,1) true (16088148663/20000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 5 1 true
              [(1,[4, 5]), (-1,[1, 5]), (1,[1])] ((16088148663/20000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,9) true (13583/15625) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 9 true
              [(1,[13]), (-1,[1, 13]), (-1,[3, 12]), (1,[1, 3])] ((13583/15625))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,7) true (65893993487/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 7 true
              [(1,[9]), (-1,[1, 9]), (-1,[3, 8]), (1,[1, 3])] ((65893993487/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,1) true (13589936681/15625000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 1 true
              [(1,[5]), (-1,[1, 5]), (1,[1, 3])] ((13589936681/15625000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,7) false (8064110687/25000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 5 7 false
              [(-1,[4, 9]), (1,[0, 4]), (1,[8]), (-1,[0, 8])] ((8064110687/25000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,1) true (711617/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 4 1 true
              [(1,[5]), (-1,[0])] ((711617/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,5) true (26324652123/50000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 4 5 true
              [(1,[]), (-1,[0]), (-1,[3, 4]), (1,[0, 4])] ((26324652123/50000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,8) true (16784106763/31250000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 8 true
              [(1,[2, 11]), (-1,[0, 2]), (1,[0, 10])] ((16784106763/31250000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,5) true (855993/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 5 true
              [(1,[2]), (-1,[0, 2]), (1,[0, 4])] ((855993/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,8) true (8485112519/15625000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 8 true
              [(1,[1, 11]), (-1,[0, 1]), (1,[0, 10])] ((8485112519/15625000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,5) true (336347652129/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 5 true
              [(1,[1]), (-1,[0, 1]), (1,[0, 4])] ((336347652129/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,4) true (342901986727/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 4 true
              [(1,[1, 3]), (-1,[0, 1]), (1,[0])] ((342901986727/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cost_seed p.domain hs (6,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (4,5,1) true (8649697351/62500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 5 1 false
              [(-1,[4, 5]), (1,[3, 4]), (1,[5]), (-1,[])] ((-8649697351/62500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,7) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,1) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,1) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,4,5) true (144007/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 5 false
              [(-1,[]), (1,[2]), (1,[3, 4]), (-1,[2, 3])] ((-144007/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,7,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,9) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,1) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,3,1) true (61973907383/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 3 1 false
              [(-1,[2, 5]), (1,[1, 5])] ((-61973907383/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,8) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,5) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,3,4) true (23675347877/50000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 4 false
              [(-1,[2, 3]), (1,[0, 2]), (-1,[0])] ((-23675347877/50000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,8) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def rel : Relation := Relation.fan (2,4,1) 7
def clause : Clause := [[(1,[124]), (-1,[247]), (-1,[147]), (-1,[127])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C0

namespace C1
def rel : Relation := Relation.fan (3,4,1) 6
def clause : Clause := [[(1,[134]), (-1,[346]), (-1,[146]), (-1,[136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.fan (3,4,1) 7
def clause : Clause := [[(1,[134]), (-1,[347]), (-1,[147]), (-1,[137])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.plucker ⟨2,4,6,7,9⟩
def clause : Clause := [[(-1,[246, 279]), (1,[247, 269]), (-1,[249, 267])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨3,5,1,6,7⟩
def clause : Clause := [[(-1,[135, 367]), (1,[356, 137]), (-1,[357, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨4,0,3,5,8⟩
def clause : Clause := [[(-1,[34, 458]), (-1,[45, 348]), (1,[48, 345])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨1,0,2,4,9⟩
def clause : Clause := [[(-1,[12, 149]), (1,[14, 129]), (-1,[19, 124])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨1,2,3,4,7⟩
def clause : Clause := [[(-1,[123, 147]), (-1,[124, 137]), (1,[127, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨7,0,3,4,1⟩
def clause : Clause := [[(-1,[37, 147]), (-1,[47, 137]), (1,[17, 347])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨7,2,4,1,8⟩
def clause : Clause := [[(-1,[247, 178]), (1,[127, 478]), (-1,[278, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨9,2,4,5,1⟩
def clause : Clause := [[(-1,[249, 159]), (1,[259, 149]), (-1,[129, 459])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.six 0 6 3 4 1 8
def clause : Clause := [[(-1,[134, 68]), (-1,[148, 36]), (1,[138, 46]), (-1,[348, 16])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.six 0 7 3 4 1 8
def clause : Clause := [[(1,[134, 78]), (-1,[148, 37]), (-1,[138, 47]), (-1,[348, 17])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.six 0 8 2 4 6 7
def clause : Clause := [[(-1,[246, 78]), (1,[467, 28]), (-1,[267, 48]), (-1,[247, 68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.six 2 6 3 4 1 7
def clause : Clause := [[(-1,[134, 267]), (-1,[147, 236]), (-1,[137, 246]), (1,[347, 126])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.six 3 6 2 4 1 7
def clause : Clause := [[(-1,[124, 367]), (-1,[147, 236]), (1,[127, 346]), (-1,[247, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.six 4 1 2 6 7 9
def clause : Clause := [[(-1,[267, 149]), (-1,[679, 124]), (1,[279, 146]), (-1,[269, 147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.six 6 7 2 4 1 9
def clause : Clause := [[(-1,[124, 679]), (-1,[149, 267]), (-1,[129, 467]), (1,[249, 167])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.six 6 7 3 4 5 1
def clause : Clause := [[(-1,[345, 167]), (-1,[145, 367]), (1,[135, 467]), (-1,[134, 567])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.six 6 8 0 2 4 1
def clause : Clause := [[(1,[24, 168]), (-1,[124, 68]), (-1,[14, 268]), (-1,[12, 468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.affine (0,4,1,7)
def clause : Clause := [[(1,[14]), (-1,[17]), (-1,[47]), (-1,[147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.affine (2,4,6,7)
def clause : Clause := [[(-1,[246]), (-1,[267]), (1,[247]), (-1,[467])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.affine (3,4,1,6)
def clause : Clause := [[(1,[134]), (-1,[136]), (-1,[346]), (-1,[146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.affine (3,1,6,7)
def clause : Clause := [[(-1,[136]), (-1,[367]), (1,[137]), (-1,[167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.affine (3,1,6,8)
def clause : Clause := [[(-1,[136]), (-1,[368]), (1,[138]), (-1,[168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.affine (4,1,7,8)
def clause : Clause := [[(-1,[147]), (-1,[478]), (1,[148]), (-1,[178])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.supportPent (3,2,0,1,7) false
def clause : Clause := [(rel.index facts true).getD []]
end C26

namespace C27
def rel : Relation := Relation.supportPent (0,1,9,5,4) false
def clause : Clause := [(rel.index facts true).getD []]
end C27

namespace C28
def rel : Relation := Relation.supportPent (2,3,8,4,7) true
def clause : Clause := [(rel.index facts true).getD []]
end C28

namespace C29
def terms : SignedPoly := [(1,[(0,3,1)]),(-1,[(0,5,1)])]
def clause : Clause := [(terms.index facts).getD []]
end C29

namespace C30
def terms : SignedPoly := [(1,[]),(-1,[(1,3,4)]),(-1,[(1,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C30

namespace C31
def terms : SignedPoly := [(1,[]),(-1,[(1,3,5)]),(-1,[(3,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C31

namespace C32
def rel : Relation := Relation.fan (0,4,1) 7
def clause : Clause := [[(1,[14]), (-1,[47]), (-1,[147]), (-1,[17])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.fan (2,4,7) 6
def clause : Clause := [[(1,[247]), (-1,[246]), (-1,[467]), (-1,[267])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.fan (3,1,7) 6
def clause : Clause := [[(1,[137]), (-1,[136]), (-1,[167]), (-1,[367])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.fan (3,1,8) 6
def clause : Clause := [[(1,[138]), (-1,[136]), (-1,[168]), (-1,[368])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.fan (4,1,8) 7
def clause : Clause := [[(1,[148]), (-1,[147]), (-1,[178]), (-1,[478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.plucker ⟨3,0,5,1,6⟩
def clause : Clause := [[(-1,[35, 136]), (-1,[13, 356]), (1,[36, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C37

namespace C38
def rel : Relation := Relation.plucker ⟨1,0,3,4,7⟩
def clause : Clause := [[(-1,[13, 147]), (-1,[14, 137]), (1,[17, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C38

namespace C39
def rel : Relation := Relation.plucker ⟨1,3,4,5,7⟩
def clause : Clause := [[(1,[134, 157]), (-1,[135, 147]), (-1,[137, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C39

namespace C40
def rel : Relation := Relation.plucker ⟨6,2,3,4,7⟩
def clause : Clause := [[(1,[236, 467]), (-1,[246, 367]), (-1,[267, 346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C40

namespace C41
def rel : Relation := Relation.six 2 6 3 4 1 8
def clause : Clause := [[(1,[134, 268]), (-1,[148, 236]), (-1,[138, 246]), (-1,[348, 126])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C41

namespace C42
def rel : Relation := Relation.six 4 1 3 5 6 7
def clause : Clause := [[(-1,[356, 147]), (-1,[567, 134]), (-1,[367, 145]), (1,[357, 146])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C42

namespace C43
def rel : Relation := Relation.affine (0,2,6,8)
def clause : Clause := [[(-1,[26]), (-1,[68]), (1,[28]), (-1,[268])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C43

namespace C44
def rel : Relation := Relation.affine (0,3,6,8)
def clause : Clause := [[(-1,[36]), (-1,[68]), (1,[38]), (-1,[368])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C44

namespace C45
def rel : Relation := Relation.affine (2,3,6,7)
def clause : Clause := [[(-1,[236]), (-1,[267]), (1,[237]), (-1,[367])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C45

namespace C46
def rel : Relation := Relation.affine (2,4,1,7)
def clause : Clause := [[(1,[124]), (-1,[127]), (-1,[247]), (-1,[147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C46

namespace C47
def rel : Relation := Relation.affine (3,4,1,7)
def clause : Clause := [[(1,[134]), (-1,[137]), (-1,[347]), (-1,[147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C47

namespace C48
def rel : Relation := Relation.plucker ⟨7,2,3,4,1⟩
def clause : Clause := [[(-1,[237, 147]), (-1,[247, 137]), (1,[127, 347])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C48

namespace C49
def rel : Relation := Relation.affine (0,2,4,6)
def clause : Clause := [[(1,[24]), (-1,[46]), (-1,[26]), (-1,[246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C49

namespace C50
def rel : Relation := Relation.affine (2,4,6,9)
def clause : Clause := [[(-1,[246]), (-1,[269]), (1,[249]), (-1,[469])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C50

namespace C51
def rel : Relation := Relation.affine (4,6,7,9)
def clause : Clause := [[(-1,[467]), (-1,[479]), (1,[469]), (-1,[679])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C51

namespace C52
def rel : Relation := Relation.fan (0,2,4) 6
def clause : Clause := [[(1,[24]), (-1,[26]), (-1,[246]), (-1,[46])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C52

namespace C53
def rel : Relation := Relation.fan (2,4,1) 6
def clause : Clause := [[(1,[124]), (-1,[246]), (-1,[146]), (-1,[126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C53

namespace C54
def rel : Relation := Relation.plucker ⟨2,0,4,6,7⟩
def clause : Clause := [[(-1,[24, 267]), (1,[26, 247]), (-1,[27, 246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C54

namespace C55
def rel : Relation := Relation.plucker ⟨3,1,6,7,8⟩
def clause : Clause := [[(-1,[136, 378]), (1,[137, 368]), (-1,[138, 367])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C55

namespace C56
def rel : Relation := Relation.six 3 6 0 2 4 1
def clause : Clause := [[(-1,[24, 136]), (1,[124, 36]), (-1,[14, 236]), (-1,[12, 346])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C56

namespace C57
def rel : Relation := Relation.affine (2,3,1,6)
def clause : Clause := [[(1,[123]), (-1,[126]), (-1,[236]), (1,[136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C57

namespace C58
def rel : Relation := Relation.plucker ⟨1,2,4,5,9⟩
def clause : Clause := [[(-1,[124, 159]), (1,[125, 149]), (-1,[129, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C58

namespace C59
def rel : Relation := Relation.affine (2,3,4,6)
def clause : Clause := [[(1,[234]), (1,[246]), (-1,[236]), (-1,[346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C59

namespace C60
def rel : Relation := Relation.affine (2,3,1,7)
def clause : Clause := [[(1,[123]), (-1,[127]), (-1,[237]), (1,[137])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C60

namespace C61
def rel : Relation := Relation.plucker ⟨1,0,2,3,4⟩
def clause : Clause := [[(-1,[12, 134]), (1,[13, 124]), (-1,[14, 123])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C61

namespace C62
def rel : Relation := Relation.supportPent (5,4,8,6,0) false
def clause : Clause := [(rel.index facts true).getD []]
end C62

namespace C63
def rel : Relation := Relation.affine (2,3,4,7)
def clause : Clause := [[(1,[234]), (1,[247]), (-1,[237]), (-1,[347])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C63

namespace C64
def rel : Relation := Relation.plucker ⟨7,0,4,5,6⟩
def clause : Clause := [[(-1,[47, 567]), (-1,[57, 467]), (1,[67, 457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C64

namespace C65
def rel : Relation := Relation.affine (0,3,6,7)
def clause : Clause := [[(-1,[36]), (-1,[67]), (1,[37]), (-1,[367])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C65

namespace C66
def rel : Relation := Relation.affine (2,4,1,6)
def clause : Clause := [[(1,[124]), (-1,[126]), (-1,[246]), (-1,[146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C66

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause, C63.clause, C64.clause, C65.clause, C66.clause]
theorem clauses_hold (p : UpperPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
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
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel false (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel false (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel true (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel false (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel false (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel false (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel false (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel true (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel true (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel false (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel false (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel true (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel true (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel false (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel true (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel true (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel true (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel false (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (3,2,0,1,7) false (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (0,1,9,5,4) false (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (2,3,8,4,7) true (by decide +kernel) (by decide +kernel),
    signed_clause hs C29.terms (by simpa [C29.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.2.2) (by decide +kernel),
    signed_clause hs C30.terms (by
      have h := p.upper_area.1
      norm_num [C30.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    signed_clause hs C31.terms (by
      have h := p.upper_area.2
      norm_num [C31.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel true (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel true (by decide) (by decide +kernel)),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel false (by decide) (by decide +kernel)),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel false (by decide) (by decide +kernel)),
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel true (by decide) (by decide +kernel)),
    (by rw [← C37.index_eq]; exact equation_clause hs C37.rel false (by decide) (by decide +kernel)),
    (by rw [← C38.index_eq]; exact equation_clause hs C38.rel true (by decide) (by decide +kernel)),
    (by rw [← C39.index_eq]; exact equation_clause hs C39.rel false (by decide) (by decide +kernel)),
    (by rw [← C40.index_eq]; exact equation_clause hs C40.rel true (by decide) (by decide +kernel)),
    (by rw [← C41.index_eq]; exact equation_clause hs C41.rel false (by decide) (by decide +kernel)),
    (by rw [← C42.index_eq]; exact equation_clause hs C42.rel false (by decide) (by decide +kernel)),
    (by rw [← C43.index_eq]; exact equation_clause hs C43.rel false (by decide) (by decide +kernel)),
    (by rw [← C44.index_eq]; exact equation_clause hs C44.rel false (by decide) (by decide +kernel)),
    (by rw [← C45.index_eq]; exact equation_clause hs C45.rel false (by decide) (by decide +kernel)),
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
    (by rw [← C56.index_eq]; exact equation_clause hs C56.rel false (by decide) (by decide +kernel)),
    (by rw [← C57.index_eq]; exact equation_clause hs C57.rel true (by decide) (by decide +kernel)),
    (by rw [← C58.index_eq]; exact equation_clause hs C58.rel false (by decide) (by decide +kernel)),
    (by rw [← C59.index_eq]; exact equation_clause hs C59.rel true (by decide) (by decide +kernel)),
    (by rw [← C60.index_eq]; exact equation_clause hs C60.rel true (by decide) (by decide +kernel)),
    (by rw [← C61.index_eq]; exact equation_clause hs C61.rel false (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (5,4,8,6,0) false (by decide +kernel) (by decide +kernel),
    (by rw [← C63.index_eq]; exact equation_clause hs C63.rel true (by decide) (by decide +kernel)),
    (by rw [← C64.index_eq]; exact equation_clause hs C64.rel true (by decide) (by decide +kernel)),
    (by rw [← C65.index_eq]; exact equation_clause hs C65.rel false (by decide) (by decide +kernel)),
    (by rw [← C66.index_eq]; exact equation_clause hs C66.rel true (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [12, 48, 28], ⟨127, false, (124439/250000)⟩⟩, ⟨.polynomial 1, [7, 41, 37], ⟨146, false, (135121/200000)⟩⟩, ⟨.polynomial 2, [8, 37, 30], ⟨347, false, (97921/200000)⟩⟩, ⟨.polynomial 3, [52, 46, 50, 49, 14], ⟨269, true, (69421/500000)⟩⟩, ⟨.polynomial 4, [42, 37, 41, 40, 7], ⟨356, true, (139901/1000000)⟩⟩, ⟨.polynomial 5, [72, 35, 67, 44, 12], ⟨48, true, (98717/500000)⟩⟩, ⟨.polynomial 6, [76, 32, 63, 56, 20], ⟨129, true, (102851/1000000)⟩⟩, ⟨.polynomial 7, [61, 35, 57, 42, 13], ⟨127, true, (47621/200000)⟩⟩]
def state0 : List Endpoint := [⟨127, true, (47621/200000)⟩, ⟨129, true, (102851/1000000)⟩, ⟨48, true, (98717/500000)⟩, ⟨356, true, (139901/1000000)⟩, ⟨269, true, (69421/500000)⟩, ⟨347, false, (97921/200000)⟩, ⟨146, false, (135121/200000)⟩, ⟨127, false, (124439/250000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [72, 36, 68, 43, 5], ⟨17, true, (105991/1000000)⟩⟩, ⟨.polynomial 9, [57, 31, 53, 37, 8], ⟨478, true, (20851/200000)⟩⟩, ⟨.polynomial 10, [57, 34, 3, 39, 18], ⟨149, true, (102173/1000000)⟩⟩, ⟨.polynomial 11, [52, 66, 38, 76, 50, 69, 13], ⟨46, true, (151797/1000000)⟩⟩, ⟨.polynomial 12, [39, 76, 46, 72, 51, 3, 18], ⟨78, true, (131899/1000000)⟩⟩, ⟨.polynomial 13, [62, 0, 59, 7, 61, 68, 31], ⟨467, true, (5209/50000)⟩⟩, ⟨.polynomial 14, [55, 60, 42, 67, 49, 63, 11], ⟨126, true, (40497/200000)⟩⟩, ⟨.polynomial 15, [65, 48, 43, 68, 63, 51, 14], ⟨346, true, (199169/1000000)⟩⟩]
def state1 : List Endpoint := [⟨346, true, (199169/1000000)⟩, ⟨126, true, (40497/200000)⟩, ⟨467, true, (5209/50000)⟩, ⟨78, true, (131899/1000000)⟩, ⟨46, true, (151797/1000000)⟩, ⟨149, true, (102173/1000000)⟩, ⟨478, true, (20851/200000)⟩, ⟨17, true, (105991/1000000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 16, [62, 5, 37, 66, 12, 44, 14], ⟨279, true, (32177/250000)⟩⟩, ⟨.polynomial 17, [67, 38, 6, 63, 10, 3, 27], ⟨167, true, (97501/1000000)⟩⟩, ⟨.polynomial 18, [60, 0, 49, 51, 59, 41, 22], ⟨467, true, (106839/1000000)⟩⟩, ⟨.polynomial 19, [69, 74, 80, 64, 89, 44, 39], ⟨168, true, (144557/1000000)⟩⟩, ⟨.polynomial 20, [80, 11, 48], ⟨14, true, (291991/1000000)⟩⟩, ⟨.polynomial 21, [70, 67, 2], ⟨247, true, (292839/1000000)⟩⟩, ⟨.polynomial 22, [28, 6, 58], ⟨146, false, (142359/250000)⟩⟩, ⟨.polynomial 23, [59, 56, 5], ⟨137, true, (283501/1000000)⟩⟩]
def state2 : List Endpoint := [⟨137, true, (283501/1000000)⟩, ⟨146, false, (142359/250000)⟩, ⟨247, true, (292839/1000000)⟩, ⟨14, true, (291991/1000000)⟩, ⟨168, true, (144557/1000000)⟩, ⟨467, true, (106839/1000000)⟩, ⟨167, true, (97501/1000000)⟩, ⟨279, true, (32177/250000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 24, [60, 56, 4], ⟨138, true, (330557/1000000)⟩⟩, ⟨.polynomial 25, [53, 15, 47], ⟨148, true, (58051/200000)⟩⟩, ⟨.polynomial 26, [78, 29], ⟨123, true, (136319/1000000)⟩⟩, ⟨.polynomial 27, [6, 42], ⟨15, true, (35429/250000)⟩⟩, ⟨.polynomial 28, [80, 39], ⟨234, true, (135231/1000000)⟩⟩, ⟨.polynomial 29, [1], ⟨13, true, (35429/250000)⟩⟩, ⟨.polynomial 30, [71], ⟨145, false, (153/500)⟩⟩, ⟨.polynomial 31, [69], ⟨345, false, (153/500)⟩⟩]
def state3 : List Endpoint := [⟨345, false, (153/500)⟩, ⟨145, false, (153/500)⟩, ⟨13, true, (35429/250000)⟩, ⟨234, true, (135231/1000000)⟩, ⟨15, true, (35429/250000)⟩, ⟨123, true, (136319/1000000)⟩, ⟨148, true, (58051/200000)⟩, ⟨138, true, (330557/1000000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def kept4 : List Endpoint := [⟨345, false, (153/500)⟩, ⟨145, false, (153/500)⟩, ⟨13, true, (35429/250000)⟩, ⟨234, true, (135231/1000000)⟩, ⟨15, true, (35429/250000)⟩, ⟨123, true, (136319/1000000)⟩, ⟨148, true, (58051/200000)⟩, ⟨138, true, (330557/1000000)⟩, ⟨137, true, (283501/1000000)⟩, ⟨146, false, (142359/250000)⟩, ⟨247, true, (292839/1000000)⟩, ⟨14, true, (291991/1000000)⟩, ⟨168, true, (144557/1000000)⟩, ⟨279, true, (32177/250000)⟩, ⟨346, true, (199169/1000000)⟩, ⟨126, true, (40497/200000)⟩, ⟨46, true, (151797/1000000)⟩, ⟨149, true, (102173/1000000)⟩, ⟨478, true, (20851/200000)⟩, ⟨17, true, (105991/1000000)⟩, ⟨127, true, (47621/200000)⟩, ⟨356, true, (139901/1000000)⟩, ⟨157, false, (98509994103/250000000000)⟩, ⟨149, false, (177231/500000)⟩, ⟨138, false, (163273694327/250000000000)⟩, ⟨135, false, (855993/1000000)⟩, ⟨349, false, (15903399921/20000000000)⟩, ⟨134, false, (53850302649/62500000000)⟩, ⟨259, false, (145061/200000)⟩, ⟨125, false, (16088148663/20000000000)⟩, ⟨249, false, (13583/15625)⟩, ⟨247, false, (65893993487/125000000000)⟩, ⟨124, false, (13589936681/15625000000)⟩, ⟨57, false, (8064110687/25000000000)⟩, ⟨14, false, (711617/1000000)⟩, ⟨45, false, (26324652123/50000000000)⟩, ⟨38, false, (16784106763/31250000000)⟩, ⟨35, false, (855993/1000000)⟩, ⟨28, false, (8485112519/15625000000)⟩, ⟨25, false, (336347652129/500000000000)⟩, ⟨24, false, (342901986727/500000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (8649697351/62500000000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨268, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨38, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨28, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked4 : references state3 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 15, 16, 17, 20, 21, 22, 23, 24, 27, 32, 33, 34, 36, 37, 38, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 60, 61, 62, 63, 65, 68, 70, 71, 73, 77, 78, 79, 81, 82, 83, 87, 88, 89, 91, 92, 95, 97, 98, 100, 101, 102, 103] = some kept4 := by decide +kernel

def steps4 : List Step := [⟨.barycentric ⟨(0,2,4), 6, 0,5, false⟩, [40, 57, 16, 69, 39, 35], ⟨56, false, (561647/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 3,8, false⟩, [41, 58, 17, 70, 66, 60, 53], ⟨368, true, (59111/500000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [40, 56, 62, 71, 66, 12, 20], ⟨467, true, (129151/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,1, false⟩, [39, 1, 63, 69, 14, 56, 9], ⟨146, true, (360547/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 1,7, true⟩, [40, 2, 64, 70, 23, 12, 46], ⟨167, true, (25769/200000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 3,5, false⟩, [4, 48, 66, 68, 72, 26], ⟨357, true, (138081/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [38, 2, 21, 63, 65, 58, 13], ⟨368, true, (118401/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 2,1, false⟩, [39, 52, 27, 17, 39], ⟨127, false, (483917/1000000)⟩⟩]
def state4 : List Endpoint := [⟨127, false, (483917/1000000)⟩, ⟨368, true, (118401/1000000)⟩, ⟨357, true, (138081/1000000)⟩, ⟨167, true, (25769/200000)⟩, ⟨146, true, (360547/1000000)⟩, ⟨467, true, (129151/1000000)⟩, ⟨368, true, (59111/500000)⟩, ⟨56, false, (561647/1000000)⟩] ++ kept4
theorem checked4 : replayWithCorners facts clauses kept4 steps4 = some state4 := by
  decide +kernel

def steps5 : List Step := [⟨.barycentric ⟨(2,4,1), 7, 3,4, false⟩, [40, 53, 28, 18, 11, 61], ⟨347, true, (248123/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,1, false⟩, [41, 54, 29, 19, 14, 36], ⟨137, false, (232403/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 4,9, false⟩, [42, 55, 30, 20, 66, 27], ⟨479, true, (108607/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 0,1, true⟩, [42, 8, 66, 68, 81, 22, 30], ⟨16, true, (130397/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 2,9, true⟩, [43, 9, 67, 69, 68, 25], ⟨269, true, (145141/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 4,9, true⟩, [40, 9, 63, 27, 39, 36], ⟨469, false, (607467/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 2,4, true⟩, [41, 59, 22, 5, 17, 46], ⟨247, false, (475097/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 3,4, true⟩, [42, 60, 23, 6, 42], ⟨347, false, (30319/62500)⟩⟩]
def state5 : List Endpoint := [⟨347, false, (30319/62500)⟩, ⟨247, false, (475097/1000000)⟩, ⟨469, false, (607467/1000000)⟩, ⟨269, true, (145141/1000000)⟩, ⟨16, true, (130397/1000000)⟩, ⟨479, true, (108607/1000000)⟩, ⟨137, false, (232403/500000)⟩, ⟨347, true, (248123/1000000)⟩] ++ state4
theorem checked5 : replayWithCorners facts clauses state4 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.barycentric ⟨(3,4,1), 7, 5,1, false⟩, [43, 61, 24, 7, 67, 64], ⟨157, true, (60223/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 4,8, true⟩, [42, 0, 25, 11, 69, 64, 23], ⟨478, true, (124819/1000000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 0,5, false⟩, [8, 13, 67, 68, 55, 22, 51], ⟨56, false, (274819/500000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 3,5, false⟩, [9, 14, 68, 69, 70, 13], ⟨356, true, (33297/200000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 4,7, true⟩, [10, 15, 69, 70, 4, 65], ⟨467, false, (136187/500000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 4,8, true⟩, [11, 16, 70, 71, 73, 27, 3], ⟨468, true, (138833/1000000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 5,1, true⟩, [12, 17, 71, 72, 47, 44], ⟨156, false, (296147/500000)⟩⟩, ⟨.barycentric ⟨(3,8,1), 6, 0,2, false⟩, [47, 35, 16, 73, 94, 93, 91], ⟨26, true, (59743/500000)⟩⟩]
def state6 : List Endpoint := [⟨26, true, (59743/500000)⟩, ⟨156, false, (296147/500000)⟩, ⟨468, true, (138833/1000000)⟩, ⟨467, false, (136187/500000)⟩, ⟨356, true, (33297/200000)⟩, ⟨56, false, (274819/500000)⟩, ⟨478, true, (124819/1000000)⟩, ⟨157, true, (60223/500000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.barycentric ⟨(4,9,6), 7, 0,1, true⟩, [10, 65, 13, 21, 35, 12, 86], ⟨17, true, (2603/20000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 2,9, true⟩, [11, 66, 14, 22, 81, 12], ⟨279, true, (132197/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 0,5, false⟩, [3, 21, 69, 9, 30, 7], ⟨57, false, (321519/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 3,5, false⟩, [4, 22, 70, 10, 78, 7], ⟨357, true, (5713/40000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 4,8, true⟩, [5, 23, 71, 11, 75, 34, 6], ⟨478, true, (33323/250000)⟩⟩, ⟨.polynomial 32, [93, 4, 74], ⟨14, true, (6323/20000)⟩⟩, ⟨.polynomial 33, [87, 85, 27], ⟨247, true, (315151/1000000)⟩⟩, ⟨.polynomial 34, [81, 80, 26], ⟨137, true, (62969/200000)⟩⟩]
def state7 : List Endpoint := [⟨137, true, (62969/200000)⟩, ⟨247, true, (315151/1000000)⟩, ⟨14, true, (6323/20000)⟩, ⟨478, true, (33323/250000)⟩, ⟨357, true, (5713/40000)⟩, ⟨57, false, (321519/1000000)⟩, ⟨279, true, (132197/1000000)⟩, ⟨17, true, (2603/20000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def kept8 : List Endpoint := [⟨137, true, (62969/200000)⟩, ⟨247, true, (315151/1000000)⟩, ⟨14, true, (6323/20000)⟩, ⟨478, true, (33323/250000)⟩, ⟨357, true, (5713/40000)⟩, ⟨57, false, (321519/1000000)⟩, ⟨279, true, (132197/1000000)⟩, ⟨26, true, (59743/500000)⟩, ⟨468, true, (138833/1000000)⟩, ⟨467, false, (136187/500000)⟩, ⟨356, true, (33297/200000)⟩, ⟨347, false, (30319/62500)⟩, ⟨247, false, (475097/1000000)⟩, ⟨16, true, (130397/1000000)⟩, ⟨137, false, (232403/500000)⟩, ⟨127, false, (483917/1000000)⟩, ⟨368, true, (118401/1000000)⟩, ⟨345, false, (153/500)⟩, ⟨145, false, (153/500)⟩, ⟨13, true, (35429/250000)⟩, ⟨123, true, (136319/1000000)⟩, ⟨146, false, (142359/250000)⟩, ⟨168, true, (144557/1000000)⟩, ⟨346, true, (199169/1000000)⟩, ⟨149, true, (102173/1000000)⟩, ⟨149, false, (177231/500000)⟩, ⟨138, false, (163273694327/250000000000)⟩, ⟨135, false, (855993/1000000)⟩, ⟨349, false, (15903399921/20000000000)⟩, ⟨134, false, (53850302649/62500000000)⟩, ⟨259, false, (145061/200000)⟩, ⟨125, false, (16088148663/20000000000)⟩, ⟨249, false, (13583/15625)⟩, ⟨124, false, (13589936681/15625000000)⟩, ⟨14, false, (711617/1000000)⟩, ⟨45, false, (26324652123/50000000000)⟩, ⟨38, false, (16784106763/31250000000)⟩, ⟨35, false, (855993/1000000)⟩, ⟨28, false, (8485112519/15625000000)⟩, ⟨24, false, (342901986727/500000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (8649697351/62500000000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨267, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked8 : references state7 [0, 1, 2, 3, 4, 5, 6, 8, 10, 11, 12, 16, 17, 20, 22, 24, 25, 32, 33, 34, 37, 41, 44, 46, 49, 55, 56, 57, 58, 59, 60, 61, 62, 64, 66, 67, 68, 69, 70, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 87, 88, 89, 90, 91, 92, 94, 95, 96, 99, 102, 103] = some kept8 := by decide +kernel

def steps8 : List Step := [⟨.polynomial 35, [49, 16, 22], ⟨138, true, (177979/500000)⟩⟩, ⟨.polynomial 36, [45, 4, 42], ⟨148, true, (79823/250000)⟩⟩, ⟨.polynomial 3, [57, 8, 56, 55, 14], ⟨269, true, (161727/1000000)⟩⟩, ⟨.polynomial 37, [65, 52, 22, 13, 30], ⟨36, true, (51481/500000)⟩⟩, ⟨.polynomial 4, [54, 52, 8, 53, 18], ⟨356, true, (83717/500000)⟩⟩, ⟨.polynomial 6, [68, 29, 64, 61, 39], ⟨129, true, (2081/20000)⟩⟩, ⟨.polynomial 38, [25, 50, 8, 6, 35], ⟨17, true, (130823/1000000)⟩⟩, ⟨.polynomial 7, [27, 51, 63, 7, 36], ⟨127, true, (268313/1000000)⟩⟩]
def state8 : List Endpoint := [⟨127, true, (268313/1000000)⟩, ⟨17, true, (130823/1000000)⟩, ⟨129, true, (2081/20000)⟩, ⟨356, true, (83717/500000)⟩, ⟨36, true, (51481/500000)⟩, ⟨269, true, (161727/1000000)⟩, ⟨148, true, (79823/250000)⟩, ⟨138, true, (177979/500000)⟩] ++ kept8
theorem checked8 : replayWithCorners facts clauses kept8 steps8 = some state8 := by
  decide +kernel

def steps9 : List Step := [⟨.polynomial 39, [58, 52, 8, 55, 37], ⟨157, true, (3137/25000)⟩⟩, ⟨.polynomial 40, [64, 57, 62, 32, 18], ⟨236, true, (49879/500000)⟩⟩, ⟨.polynomial 10, [64, 53, 4, 55, 40], ⟨149, true, (102327/1000000)⟩⟩, ⟨.polynomial 11, [63, 69, 9, 7, 62, 24, 37], ⟨46, true, (16773/100000)⟩⟩, ⟨.polynomial 14, [64, 65, 56, 2, 12, 67, 23], ⟨126, true, (212531/1000000)⟩⟩, ⟨.polynomial 41, [11, 3, 12, 68, 64, 0, 42], ⟨268, true, (98329/1000000)⟩⟩, ⟨.polynomial 15, [70, 62, 58, 4, 15, 63, 29], ⟨346, true, (26639/125000)⟩⟩, ⟨.polynomial 16, [68, 4, 55, 71, 12, 59, 36], ⟨279, true, (39117/250000)⟩⟩]
def state9 : List Endpoint := [⟨279, true, (39117/250000)⟩, ⟨346, true, (26639/125000)⟩, ⟨268, true, (98329/1000000)⟩, ⟨126, true, (212531/1000000)⟩, ⟨46, true, (16773/100000)⟩, ⟨149, true, (102327/1000000)⟩, ⟨236, true, (49879/500000)⟩, ⟨157, true, (3137/25000)⟩] ++ state8
theorem checked9 : replayWithCorners facts clauses state8 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.polynomial 42, [11, 60, 58, 68, 64, 63, 37], ⟨357, true, (163291/1000000)⟩⟩, ⟨.polynomial 19, [73, 75, 19, 3, 80, 25, 56], ⟨168, true, (158267/1000000)⟩⟩, ⟨.polynomial 43, [25, 76, 4], ⟨28, true, (62163/200000)⟩⟩, ⟨.polynomial 44, [15, 77, 35], ⟨38, true, (314363/1000000)⟩⟩, ⟨.polynomial 20, [81, 13, 64], ⟨14, true, (316823/1000000)⟩⟩, ⟨.polynomial 45, [11, 74, 69], ⟨237, true, (142879/500000)⟩⟩, ⟨.polynomial 46, [55, 23, 66], ⟨127, false, (92321/200000)⟩⟩, ⟨.polynomial 22, [52, 8, 72], ⟨146, false, (555493/1000000)⟩⟩]
def state10 : List Endpoint := [⟨146, false, (555493/1000000)⟩, ⟨127, false, (92321/200000)⟩, ⟨237, true, (142879/500000)⟩, ⟨14, true, (316823/1000000)⟩, ⟨38, true, (314363/1000000)⟩, ⟨28, true, (62163/200000)⟩, ⟨168, true, (158267/1000000)⟩, ⟨357, true, (163291/1000000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.polynomial 47, [53, 24, 68], ⟨347, false, (1418/3125)⟩⟩, ⟨.polynomial 26, [3, 39], ⟨123, true, (77961/500000)⟩⟩, ⟨.polynomial 27, [5, 61], ⟨15, true, (19221/125000)⟩⟩, ⟨.polynomial 28, [5, 39], ⟨234, true, (153047/1000000)⟩⟩, ⟨.polynomial 29, [1], ⟨13, true, (19221/125000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 3,8, false⟩, [68, 84, 17, 36, 9, 86, 80], ⟨368, true, (61509/500000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [68, 16, 88, 37, 91, 31, 33], ⟨467, true, (13991/100000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,1, false⟩, [67, 1, 89, 27, 10, 83, 29], ⟨146, true, (191303/500000)⟩⟩]
def state11 : List Endpoint := [⟨146, true, (191303/500000)⟩, ⟨467, true, (13991/100000)⟩, ⟨368, true, (61509/500000)⟩, ⟨13, true, (19221/125000)⟩, ⟨234, true, (153047/1000000)⟩, ⟨15, true, (19221/125000)⟩, ⟨123, true, (77961/500000)⟩, ⟨347, false, (1418/3125)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.barycentric ⟨(0,3,8), 6, 1,7, true⟩, [68, 2, 90, 28, 25, 32, 73], ⟨167, true, (35019/250000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,4, false⟩, [66, 77, 25, 34, 5, 85], ⟨347, true, (267831/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,1, false⟩, [67, 78, 26, 35, 8, 63], ⟨137, false, (440607/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 4,9, false⟩, [68, 79, 27, 36, 89, 24], ⟨479, true, (27821/250000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 5,1, true⟩, [69, 80, 28, 37, 67, 54], ⟨157, false, (359181/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 0,1, true⟩, [49, 6, 90, 92, 100, 16, 30], ⟨16, true, (144217/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 4,9, true⟩, [67, 6, 87, 23, 66, 63], ⟨469, false, (120067/200000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 2,4, true⟩, [68, 83, 39, 5, 11, 72], ⟨247, false, (441533/1000000)⟩⟩]
def state12 : List Endpoint := [⟨247, false, (441533/1000000)⟩, ⟨469, false, (120067/200000)⟩, ⟨16, true, (144217/1000000)⟩, ⟨157, false, (359181/1000000)⟩, ⟨479, true, (27821/250000)⟩, ⟨137, false, (440607/1000000)⟩, ⟨347, true, (267831/1000000)⟩, ⟨167, true, (35019/250000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def kept13 : List Endpoint := [⟨247, false, (441533/1000000)⟩, ⟨469, false, (120067/200000)⟩, ⟨16, true, (144217/1000000)⟩, ⟨157, false, (359181/1000000)⟩, ⟨479, true, (27821/250000)⟩, ⟨137, false, (440607/1000000)⟩, ⟨167, true, (35019/250000)⟩, ⟨467, true, (13991/100000)⟩, ⟨368, true, (61509/500000)⟩, ⟨13, true, (19221/125000)⟩, ⟨15, true, (19221/125000)⟩, ⟨347, false, (1418/3125)⟩, ⟨146, false, (555493/1000000)⟩, ⟨127, false, (92321/200000)⟩, ⟨237, true, (142879/500000)⟩, ⟨14, true, (316823/1000000)⟩, ⟨28, true, (62163/200000)⟩, ⟨168, true, (158267/1000000)⟩, ⟨357, true, (163291/1000000)⟩, ⟨279, true, (39117/250000)⟩, ⟨346, true, (26639/125000)⟩, ⟨149, true, (102327/1000000)⟩, ⟨157, true, (3137/25000)⟩, ⟨148, true, (79823/250000)⟩, ⟨137, true, (62969/200000)⟩, ⟨57, false, (321519/1000000)⟩, ⟨345, false, (153/500)⟩, ⟨149, false, (177231/500000)⟩, ⟨138, false, (163273694327/250000000000)⟩, ⟨135, false, (855993/1000000)⟩, ⟨134, false, (53850302649/62500000000)⟩, ⟨259, false, (145061/200000)⟩, ⟨125, false, (16088148663/20000000000)⟩, ⟨249, false, (13583/15625)⟩, ⟨124, false, (13589936681/15625000000)⟩, ⟨14, false, (711617/1000000)⟩, ⟨45, false, (26324652123/50000000000)⟩, ⟨38, false, (16784106763/31250000000)⟩, ⟨35, false, (855993/1000000)⟩, ⟨28, false, (8485112519/15625000000)⟩, ⟨24, false, (342901986727/500000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (8649697351/62500000000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨267, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked13 : references state12 [0, 1, 2, 3, 4, 5, 7, 9, 10, 11, 13, 15, 16, 17, 18, 19, 21, 22, 23, 24, 25, 29, 31, 38, 40, 45, 57, 65, 66, 67, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104] = some kept13 := by decide +kernel

def steps13 : List Step := [⟨.barycentric ⟨(3,5,1), 7, 4,8, true⟩, [29, 22, 24, 18, 52, 47, 23], ⟨478, true, (136167/1000000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 0,5, false⟩, [6, 7, 50, 51, 39, 11, 26], ⟨56, false, (8282/15625)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 3,5, false⟩, [7, 8, 51, 52, 53, 20], ⟨356, true, (3619/20000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 4,7, true⟩, [8, 9, 52, 53, 14, 48], ⟨467, false, (121289/500000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 4,8, true⟩, [9, 10, 53, 54, 56, 27, 3], ⟨468, true, (1199/8000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 5,1, true⟩, [10, 11, 54, 55, 34, 8], ⟨156, false, (285227/500000)⟩⟩, ⟨.barycentric ⟨(3,8,1), 6, 0,2, false⟩, [34, 23, 14, 56, 71, 70, 22], ⟨26, true, (7751/62500)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 0,1, true⟩, [8, 48, 11, 14, 22, 9, 67], ⟨17, true, (137167/1000000)⟩⟩]
def state13 : List Endpoint := [⟨17, true, (137167/1000000)⟩, ⟨26, true, (7751/62500)⟩, ⟨156, false, (285227/500000)⟩, ⟨468, true, (1199/8000)⟩, ⟨467, false, (121289/500000)⟩, ⟨356, true, (3619/20000)⟩, ⟨56, false, (8282/15625)⟩, ⟨478, true, (136167/1000000)⟩] ++ kept13
theorem checked13 : replayWithCorners facts clauses kept13 steps13 = some state13 := by
  decide +kernel

def steps14 : List Step := [⟨.barycentric ⟨(5,1,6), 7, 0,5, false⟩, [2, 14, 51, 30, 18, 6], ⟨57, false, (288413/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 4,8, true⟩, [3, 15, 52, 31, 56, 32, 4], ⟨478, true, (71201/500000)⟩⟩, ⟨.polynomial 32, [72, 2, 55], ⟨14, true, (323167/1000000)⟩⟩, ⟨.polynomial 33, [67, 65, 18], ⟨247, true, (32591/100000)⟩⟩, ⟨.polynomial 34, [62, 61, 18], ⟨137, true, (81519/250000)⟩⟩, ⟨.polynomial 35, [63, 21, 30], ⟨138, true, (74857/200000)⟩⟩, ⟨.polynomial 36, [59, 4, 56], ⟨148, true, (164201/500000)⟩⟩, ⟨.polynomial 3, [71, 34, 70, 69, 15], ⟨269, true, (179133/1000000)⟩⟩]
def state14 : List Endpoint := [⟨269, true, (179133/1000000)⟩, ⟨148, true, (164201/500000)⟩, ⟨138, true, (74857/200000)⟩, ⟨137, true, (81519/250000)⟩, ⟨247, true, (32591/100000)⟩, ⟨14, true, (323167/1000000)⟩, ⟨478, true, (71201/500000)⟩, ⟨57, false, (288413/1000000)⟩] ++ state13
theorem checked14 : replayWithCorners facts clauses state13 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.polynomial 37, [79, 66, 25, 13, 45], ⟨36, true, (21581/200000)⟩⟩, ⟨.polynomial 6, [81, 38, 77, 74, 52], ⟨129, true, (10407/100000)⟩⟩, ⟨.polynomial 38, [27, 63, 7, 5, 48], ⟨17, true, (1389/10000)⟩⟩, ⟨.polynomial 39, [70, 64, 6, 67, 49], ⟨157, true, (31821/250000)⟩⟩, ⟨.polynomial 40, [76, 69, 74, 40, 16], ⟨236, true, (117357/1000000)⟩⟩, ⟨.polynomial 48, [35, 66, 9, 8, 32], ⟨127, true, (292769/1000000)⟩⟩, ⟨.polynomial 48, [36, 67, 10, 9, 35], ⟨347, true, (287793/1000000)⟩⟩, ⟨.polynomial 10, [78, 67, 5, 69, 54], ⟨149, true, (10233/100000)⟩⟩]
def state15 : List Endpoint := [⟨149, true, (10233/100000)⟩, ⟨347, true, (287793/1000000)⟩, ⟨127, true, (292769/1000000)⟩, ⟨236, true, (117357/1000000)⟩, ⟨157, true, (31821/250000)⟩, ⟨17, true, (1389/10000)⟩, ⟨129, true, (10407/100000)⟩, ⟨36, true, (21581/200000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.polynomial 11, [77, 83, 9, 7, 76, 26, 52], ⟨46, true, (8681/50000)⟩⟩, ⟨.polynomial 14, [78, 79, 70, 4, 12, 81, 36], ⟨126, true, (233121/1000000)⟩⟩, ⟨.polynomial 41, [11, 5, 12, 82, 78, 0, 56], ⟨268, true, (110293/1000000)⟩⟩, ⟨.polynomial 15, [84, 76, 72, 6, 15, 77, 40], ⟨346, true, (114563/500000)⟩⟩, ⟨.polynomial 42, [25, 73, 71, 81, 77, 76, 40], ⟨357, true, (169653/1000000)⟩⟩, ⟨.polynomial 19, [86, 88, 18, 2, 93, 24, 69], ⟨168, true, (20801/125000)⟩⟩, ⟨.polynomial 49, [23, 5, 86], ⟨24, true, (97659/250000)⟩⟩, ⟨.polynomial 43, [24, 90, 4], ⟨28, true, (327309/1000000)⟩⟩]
def state16 : List Endpoint := [⟨28, true, (327309/1000000)⟩, ⟨24, true, (97659/250000)⟩, ⟨168, true, (20801/125000)⟩, ⟨357, true, (169653/1000000)⟩, ⟨346, true, (114563/500000)⟩, ⟨268, true, (110293/1000000)⟩, ⟨126, true, (233121/1000000)⟩, ⟨46, true, (8681/50000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def kept17 : List Endpoint := [⟨28, true, (327309/1000000)⟩, ⟨24, true, (97659/250000)⟩, ⟨168, true, (20801/125000)⟩, ⟨357, true, (169653/1000000)⟩, ⟨346, true, (114563/500000)⟩, ⟨268, true, (110293/1000000)⟩, ⟨126, true, (233121/1000000)⟩, ⟨46, true, (8681/50000)⟩, ⟨149, true, (10233/100000)⟩, ⟨347, true, (287793/1000000)⟩, ⟨127, true, (292769/1000000)⟩, ⟨236, true, (117357/1000000)⟩, ⟨157, true, (31821/250000)⟩, ⟨17, true, (1389/10000)⟩, ⟨36, true, (21581/200000)⟩, ⟨269, true, (179133/1000000)⟩, ⟨148, true, (164201/500000)⟩, ⟨137, true, (81519/250000)⟩, ⟨247, true, (32591/100000)⟩, ⟨478, true, (71201/500000)⟩, ⟨57, false, (288413/1000000)⟩, ⟨26, true, (7751/62500)⟩, ⟨247, false, (441533/1000000)⟩, ⟨137, false, (440607/1000000)⟩, ⟨467, true, (13991/100000)⟩, ⟨368, true, (61509/500000)⟩, ⟨345, false, (153/500)⟩, ⟨149, false, (177231/500000)⟩, ⟨138, false, (163273694327/250000000000)⟩, ⟨135, false, (855993/1000000)⟩, ⟨134, false, (53850302649/62500000000)⟩, ⟨259, false, (145061/200000)⟩, ⟨125, false, (16088148663/20000000000)⟩, ⟨249, false, (13583/15625)⟩, ⟨124, false, (13589936681/15625000000)⟩, ⟨14, false, (711617/1000000)⟩, ⟨45, false, (26324652123/50000000000)⟩, ⟨38, false, (16784106763/31250000000)⟩, ⟨35, false, (855993/1000000)⟩, ⟨28, false, (8485112519/15625000000)⟩, ⟨24, false, (342901986727/500000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (8649697351/62500000000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked17 : references state16 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 16, 17, 19, 20, 22, 23, 25, 32, 37, 39, 40, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 86, 87, 88, 90, 91, 92, 93, 94, 95, 96, 97] = some kept17 := by decide +kernel

def steps17 : List Step := [⟨.polynomial 44, [14, 57, 25], ⟨38, true, (323923/1000000)⟩⟩, ⟨.polynomial 20, [61, 14, 46], ⟨14, true, (3249/10000)⟩⟩, ⟨.polynomial 45, [13, 55, 51], ⟨237, true, (303357/1000000)⟩⟩, ⟨.polynomial 46, [21, 13, 48], ⟨124, true, (711679/1000000)⟩⟩, ⟨.polynomial 46, [38, 22, 49], ⟨127, false, (225423/500000)⟩⟩, ⟨.polynomial 50, [60, 38, 20], ⟨469, false, (597179/1000000)⟩⟩, ⟨.polynomial 47, [15, 23, 51], ⟨134, true, (706869/1000000)⟩⟩, ⟨.polynomial 47, [37, 24, 52], ⟨347, false, (442529/1000000)⟩⟩]
def state17 : List Endpoint := [⟨347, false, (442529/1000000)⟩, ⟨134, true, (706869/1000000)⟩, ⟨469, false, (597179/1000000)⟩, ⟨127, false, (225423/500000)⟩, ⟨124, true, (711679/1000000)⟩, ⟨237, true, (303357/1000000)⟩, ⟨14, true, (3249/10000)⟩, ⟨38, true, (323923/1000000)⟩] ++ kept17
theorem checked17 : replayWithCorners facts clauses kept17 steps17 = some state17 := by
  decide +kernel

def steps18 : List Step := [⟨.polynomial 24, [58, 33, 10], ⟨138, true, (191213/500000)⟩⟩, ⟨.polynomial 51, [33, 3, 50], ⟨479, false, (364269/1000000)⟩⟩, ⟨.polynomial 26, [7, 33], ⟨123, true, (1727/10000)⟩⟩, ⟨.polynomial 27, [9, 47], ⟨15, true, (19711/125000)⟩⟩, ⟨.polynomial 28, [9, 34], ⟨234, true, (86213/500000)⟩⟩, ⟨.polynomial 29, [1], ⟨13, true, (19711/125000)⟩⟩, ⟨.polynomial 30, [7], ⟨145, false, (293131/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 3,8, false⟩, [55, 70, 22, 36, 14, 71, 67], ⟨368, true, (62157/500000)⟩⟩]
def state18 : List Endpoint := [⟨368, true, (62157/500000)⟩, ⟨145, false, (293131/1000000)⟩, ⟨13, true, (19711/125000)⟩, ⟨234, true, (86213/500000)⟩, ⟨15, true, (19711/125000)⟩, ⟨123, true, (1727/10000)⟩, ⟨479, false, (364269/1000000)⟩, ⟨138, true, (191213/500000)⟩] ++ state17
theorem checked18 : replayWithCorners facts clauses state17 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.barycentric ⟨(0,2,8), 6, 4,1, false⟩, [55, 21, 73, 37, 14, 12, 32], ⟨146, true, (391937/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [56, 22, 74, 38, 77, 35, 36], ⟨467, true, (144169/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 1,7, true⟩, [55, 2, 75, 32, 31, 35, 60], ⟨167, true, (71991/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,1, false⟩, [53, 64, 29, 37, 8, 49], ⟨137, false, (85631/200000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,8, false⟩, [54, 65, 30, 38, 76, 72, 11], ⟨378, true, (50363/250000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 4,9, false⟩, [55, 66, 31, 39, 75, 29], ⟨479, true, (112551/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 5,1, true⟩, [56, 67, 32, 40, 54, 7], ⟨157, false, (82721/250000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 0,1, true⟩, [45, 5, 76, 78, 85, 21, 36], ⟨16, true, (18939/125000)⟩⟩]
def state19 : List Endpoint := [⟨16, true, (18939/125000)⟩, ⟨157, false, (82721/250000)⟩, ⟨479, true, (112551/1000000)⟩, ⟨378, true, (50363/250000)⟩, ⟨137, false, (85631/200000)⟩, ⟨167, true, (71991/500000)⟩, ⟨467, true, (144169/1000000)⟩, ⟨146, true, (391937/1000000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.barycentric ⟨(2,4,7), 6, 4,9, true⟩, [46, 6, 77, 79, 57, 14], ⟨469, false, (72479/125000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 0,2, false⟩, [55, 70, 42, 34, 88, 26, 87], ⟨27, true, (5141/25000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 2,4, true⟩, [56, 71, 43, 35, 13, 60], ⟨247, false, (53513/125000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 0,5, false⟩, [7, 8, 76, 77, 65, 15, 47], ⟨56, false, (256263/500000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 3,5, false⟩, [8, 9, 77, 78, 79, 31], ⟨356, true, (93797/500000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 3,1, false⟩, [9, 10, 78, 79, 9], ⟨136, false, (191173/1000000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 3,8, false⟩, [10, 11, 79, 80, 21, 9], ⟨368, true, (15853/125000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 4,7, true⟩, [11, 12, 80, 81, 23, 76], ⟨467, false, (57521/250000)⟩⟩]
def state20 : List Endpoint := [⟨467, false, (57521/250000)⟩, ⟨368, true, (15853/125000)⟩, ⟨136, false, (191173/1000000)⟩, ⟨356, true, (93797/500000)⟩, ⟨56, false, (256263/500000)⟩, ⟨247, false, (53513/125000)⟩, ⟨27, true, (5141/25000)⟩, ⟨469, false, (72479/125000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.barycentric ⟨(3,7,1), 6, 4,8, true⟩, [12, 13, 81, 82, 84, 48, 51], ⟨468, true, (77431/500000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 5,1, true⟩, [13, 14, 82, 83, 62, 10], ⟨156, false, (556003/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,1), 6, 0,2, false⟩, [62, 36, 3, 84, 97, 96, 34], ⟨26, true, (25273/200000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 0,1, true⟩, [10, 76, 13, 17, 33, 11, 93], ⟨17, true, (8847/62500)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 4,9, true⟩, [11, 77, 14, 18, 11], ⟨479, false, (342663/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 0,5, false⟩, [3, 18, 80, 49, 25, 9], ⟨57, false, (2677/10000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 4,8, true⟩, [4, 19, 81, 50, 85, 54, 5], ⟨478, true, (18317/125000)⟩⟩, ⟨.polynomial 52, [4, 46, 94], ⟨24, true, (78597/200000)⟩⟩]
def state21 : List Endpoint := [⟨24, true, (78597/200000)⟩, ⟨478, true, (18317/125000)⟩, ⟨57, false, (2677/10000)⟩, ⟨479, false, (342663/1000000)⟩, ⟨17, true, (8847/62500)⟩, ⟨26, true, (25273/200000)⟩, ⟨156, false, (556003/1000000)⟩, ⟨468, true, (77431/500000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def kept22 : List Endpoint := [⟨24, true, (78597/200000)⟩, ⟨478, true, (18317/125000)⟩, ⟨57, false, (2677/10000)⟩, ⟨479, false, (342663/1000000)⟩, ⟨17, true, (8847/62500)⟩, ⟨468, true, (77431/500000)⟩, ⟨467, false, (57521/250000)⟩, ⟨368, true, (15853/125000)⟩, ⟨136, false, (191173/1000000)⟩, ⟨356, true, (93797/500000)⟩, ⟨247, false, (53513/125000)⟩, ⟨27, true, (5141/25000)⟩, ⟨16, true, (18939/125000)⟩, ⟨378, true, (50363/250000)⟩, ⟨137, false, (85631/200000)⟩, ⟨167, true, (71991/500000)⟩, ⟨467, true, (144169/1000000)⟩, ⟨146, true, (391937/1000000)⟩, ⟨13, true, (19711/125000)⟩, ⟨347, false, (442529/1000000)⟩, ⟨127, false, (225423/500000)⟩, ⟨237, true, (303357/1000000)⟩, ⟨168, true, (20801/125000)⟩, ⟨346, true, (114563/500000)⟩, ⟨126, true, (233121/1000000)⟩, ⟨149, true, (10233/100000)⟩, ⟨345, false, (153/500)⟩, ⟨149, false, (177231/500000)⟩, ⟨138, false, (163273694327/250000000000)⟩, ⟨135, false, (855993/1000000)⟩, ⟨134, false, (53850302649/62500000000)⟩, ⟨259, false, (145061/200000)⟩, ⟨125, false, (16088148663/20000000000)⟩, ⟨249, false, (13583/15625)⟩, ⟨124, false, (13589936681/15625000000)⟩, ⟨14, false, (711617/1000000)⟩, ⟨45, false, (26324652123/50000000000)⟩, ⟨38, false, (16784106763/31250000000)⟩, ⟨35, false, (855993/1000000)⟩, ⟨28, false, (8485112519/15625000000)⟩, ⟨24, false, (342901986727/500000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (8649697351/62500000000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked22 : references state21 [0, 1, 2, 3, 4, 7, 8, 9, 10, 11, 13, 14, 16, 19, 20, 21, 22, 23, 26, 32, 35, 37, 42, 44, 46, 48, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103] = some kept22 := by decide +kernel

def steps22 : List Step := [⟨.polynomial 32, [60, 4, 45], ⟨14, true, (5118/15625)⟩⟩, ⟨.polynomial 53, [56, 25, 18], ⟨124, true, (359029/500000)⟩⟩, ⟨.polynomial 33, [57, 55, 18], ⟨247, true, (330169/1000000)⟩⟩, ⟨.polynomial 1, [26, 53, 20], ⟨134, true, (714063/1000000)⟩⟩, ⟨.polynomial 34, [54, 53, 19], ⟨137, true, (164991/500000)⟩⟩, ⟨.polynomial 35, [55, 12, 27], ⟨138, true, (48279/125000)⟩⟩, ⟨.polynomial 36, [51, 7, 48], ⟨148, true, (41567/125000)⟩⟩, ⟨.polynomial 54, [7, 60, 18, 62, 17], ⟨26, true, (130043/1000000)⟩⟩]
def state22 : List Endpoint := [⟨26, true, (130043/1000000)⟩, ⟨148, true, (41567/125000)⟩, ⟨138, true, (48279/125000)⟩, ⟨137, true, (164991/500000)⟩, ⟨134, true, (714063/1000000)⟩, ⟨247, true, (330169/1000000)⟩, ⟨124, true, (359029/500000)⟩, ⟨14, true, (5118/15625)⟩] ++ kept22
theorem checked22 : replayWithCorners facts clauses kept22 steps22 = some state22 := by
  decide +kernel

def steps23 : List Step := [⟨.polynomial 37, [69, 58, 26, 17, 37], ⟨36, true, (54979/500000)⟩⟩, ⟨.polynomial 55, [59, 22, 3, 58, 23], ⟨368, true, (127651/1000000)⟩⟩, ⟨.polynomial 6, [72, 35, 68, 8, 45], ⟨129, true, (21443/200000)⟩⟩, ⟨.polynomial 38, [29, 56, 10, 6, 41], ⟨17, true, (35617/250000)⟩⟩, ⟨.polynomial 39, [63, 57, 7, 60, 42], ⟨157, true, (15989/125000)⟩⟩, ⟨.polynomial 40, [68, 62, 66, 36, 19], ⟨236, true, (130203/1000000)⟩⟩, ⟨.polynomial 48, [35, 59, 11, 9, 33], ⟨127, true, (6199/20000)⟩⟩, ⟨.polynomial 48, [36, 60, 12, 10, 35], ⟨347, true, (38029/125000)⟩⟩]
def state23 : List Endpoint := [⟨347, true, (38029/125000)⟩, ⟨127, true, (6199/20000)⟩, ⟨236, true, (130203/1000000)⟩, ⟨157, true, (15989/125000)⟩, ⟨17, true, (35617/250000)⟩, ⟨129, true, (21443/200000)⟩, ⟨368, true, (127651/1000000)⟩, ⟨36, true, (54979/500000)⟩] ++ state22
theorem checked23 : replayWithCorners facts clauses state22 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.polynomial 10, [70, 60, 5, 62, 47], ⟨149, true, (102733/1000000)⟩⟩, ⟨.polynomial 11, [13, 74, 10, 8, 69, 29, 45], ⟨46, true, (44811/250000)⟩⟩, ⟨.polynomial 14, [14, 71, 63, 4, 13, 73, 37], ⟨126, true, (123387/500000)⟩⟩, ⟨.polynomial 41, [12, 5, 13, 74, 71, 0, 49], ⟨268, true, (118577/1000000)⟩⟩, ⟨.polynomial 56, [20, 70, 19, 6, 82, 43, 54], ⟨36, true, (57777/500000)⟩⟩, ⟨.polynomial 15, [19, 70, 66, 7, 18, 71, 41], ⟨346, true, (48617/200000)⟩⟩, ⟨.polynomial 19, [20, 79, 21, 2, 84, 27, 62], ⟨168, true, (5469/31250)⟩⟩, ⟨.polynomial 49, [15, 5, 78], ⟨24, true, (402287/1000000)⟩⟩]
def state24 : List Endpoint := [⟨24, true, (402287/1000000)⟩, ⟨168, true, (5469/31250)⟩, ⟨346, true, (48617/200000)⟩, ⟨36, true, (57777/500000)⟩, ⟨268, true, (118577/1000000)⟩, ⟨126, true, (123387/500000)⟩, ⟨46, true, (44811/250000)⟩, ⟨149, true, (102733/1000000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.polynomial 20, [84, 12, 69], ⟨14, true, (82117/250000)⟩⟩, ⟨.polynomial 57, [11, 6, 33], ⟨123, true, (46451/250000)⟩⟩, ⟨.polynomial 45, [12, 79, 75], ⟨237, true, (316203/1000000)⟩⟩, ⟨.polynomial 46, [24, 12, 72], ⟨124, true, (733119/1000000)⟩⟩, ⟨.polynomial 46, [62, 25, 73], ⟨127, false, (446587/1000000)⟩⟩, ⟨.polynomial 22, [7, 79, 46], ⟨134, true, (364011/500000)⟩⟩, ⟨.polynomial 47, [60, 25, 75], ⟨347, false, (438623/1000000)⟩⟩, ⟨.polynomial 24, [81, 21, 8], ⟨138, true, (395659/1000000)⟩⟩]
def state25 : List Endpoint := [⟨138, true, (395659/1000000)⟩, ⟨347, false, (438623/1000000)⟩, ⟨134, true, (364011/500000)⟩, ⟨127, false, (446587/1000000)⟩, ⟨124, true, (733119/1000000)⟩, ⟨237, true, (316203/1000000)⟩, ⟨123, true, (46451/250000)⟩, ⟨14, true, (82117/250000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def steps26 : List Step := [⟨.polynomial 27, [7, 68], ⟨15, true, (159419/1000000)⟩⟩, ⟨.polynomial 28, [6, 43], ⟨234, true, (91939/500000)⟩⟩, ⟨.polynomial 29, [1], ⟨13, true, (159419/1000000)⟩⟩, ⟨.polynomial 30, [5], ⟨145, false, (135989/500000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,1, false⟩, [75, 16, 93, 28, 11, 8, 29], ⟨146, true, (398741/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [76, 17, 94, 29, 97, 34, 38], ⟨467, true, (36609/250000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 1,7, true⟩, [75, 28, 95, 17, 26, 33, 80], ⟨167, true, (145791/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,1, false⟩, [73, 84, 24, 36, 13, 69], ⟨137, false, (84507/200000)⟩⟩]
def state26 : List Endpoint := [⟨137, false, (84507/200000)⟩, ⟨167, true, (145791/1000000)⟩, ⟨467, true, (36609/250000)⟩, ⟨146, true, (398741/1000000)⟩, ⟨145, false, (135989/500000)⟩, ⟨13, true, (159419/1000000)⟩, ⟨234, true, (91939/500000)⟩, ⟨15, true, (159419/1000000)⟩] ++ state25
theorem checked26 : replayWithCorners facts clauses state25 steps26 = some state26 := by
  decide +kernel

def kept27 : List Endpoint := [⟨137, false, (84507/200000)⟩, ⟨167, true, (145791/1000000)⟩, ⟨467, true, (36609/250000)⟩, ⟨146, true, (398741/1000000)⟩, ⟨145, false, (135989/500000)⟩, ⟨13, true, (159419/1000000)⟩, ⟨234, true, (91939/500000)⟩, ⟨15, true, (159419/1000000)⟩, ⟨138, true, (395659/1000000)⟩, ⟨347, false, (438623/1000000)⟩, ⟨127, false, (446587/1000000)⟩, ⟨237, true, (316203/1000000)⟩, ⟨14, true, (82117/250000)⟩, ⟨24, true, (402287/1000000)⟩, ⟨168, true, (5469/31250)⟩, ⟨346, true, (48617/200000)⟩, ⟨36, true, (57777/500000)⟩, ⟨126, true, (123387/500000)⟩, ⟨46, true, (44811/250000)⟩, ⟨149, true, (102733/1000000)⟩, ⟨347, true, (38029/125000)⟩, ⟨127, true, (6199/20000)⟩, ⟨157, true, (15989/125000)⟩, ⟨17, true, (35617/250000)⟩, ⟨148, true, (41567/125000)⟩, ⟨137, true, (164991/500000)⟩, ⟨247, true, (330169/1000000)⟩, ⟨478, true, (18317/125000)⟩, ⟨57, false, (2677/10000)⟩, ⟨479, false, (342663/1000000)⟩, ⟨247, false, (53513/125000)⟩, ⟨27, true, (5141/25000)⟩, ⟨345, false, (153/500)⟩, ⟨149, false, (177231/500000)⟩, ⟨138, false, (163273694327/250000000000)⟩, ⟨135, false, (855993/1000000)⟩, ⟨134, false, (53850302649/62500000000)⟩, ⟨125, false, (16088148663/20000000000)⟩, ⟨249, false, (13583/15625)⟩, ⟨124, false, (13589936681/15625000000)⟩, ⟨14, false, (711617/1000000)⟩, ⟨45, false, (26324652123/50000000000)⟩, ⟨38, false, (16784106763/31250000000)⟩, ⟨35, false, (855993/1000000)⟩, ⟨28, false, (8485112519/15625000000)⟩, ⟨24, false, (342901986727/500000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (8649697351/62500000000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked27 : references state26 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 13, 15, 16, 17, 18, 19, 21, 22, 23, 24, 25, 27, 28, 33, 35, 37, 41, 42, 43, 50, 51, 66, 67, 68, 69, 70, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 102, 103] = some kept27 := by decide +kernel

def steps27 : List Step := [⟨.barycentric ⟨(2,4,1), 7, 3,8, false⟩, [39, 50, 21, 26, 60, 56, 8], ⟨378, true, (51973/250000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 4,9, false⟩, [40, 51, 22, 27, 59, 20], ⟨479, true, (22641/200000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 5,1, true⟩, [41, 52, 23, 28, 39, 6], ⟨157, false, (309307/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 0,2, false⟩, [33, 5, 60, 62, 16, 34], ⟨26, true, (4127/31250)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 0,1, true⟩, [34, 6, 61, 63, 69, 16, 27], ⟨16, true, (77449/500000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 4,9, true⟩, [35, 7, 62, 64, 43, 34], ⟨469, false, (283029/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 0,2, false⟩, [42, 56, 31, 26, 72, 19, 71], ⟨27, true, (52863/250000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 2,4, true⟩, [43, 57, 32, 27, 13, 46], ⟨247, false, (16917/40000)⟩⟩]
def state27 : List Endpoint := [⟨247, false, (16917/40000)⟩, ⟨27, true, (52863/250000)⟩, ⟨469, false, (283029/500000)⟩, ⟨16, true, (77449/500000)⟩, ⟨26, true, (4127/31250)⟩, ⟨157, false, (309307/1000000)⟩, ⟨479, true, (22641/200000)⟩, ⟨378, true, (51973/250000)⟩] ++ kept27
theorem checked27 : replayWithCorners facts clauses kept27 steps27 = some state27 := by
  decide +kernel

def steps28 : List Step := [⟨.barycentric ⟨(3,7,1), 6, 0,5, false⟩, [8, 9, 61, 62, 51, 15, 36], ⟨56, false, (251509/500000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 3,8, false⟩, [9, 10, 62, 63, 17, 8], ⟨368, true, (132841/1000000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 4,7, true⟩, [10, 11, 63, 64, 19, 60], ⟨467, false, (14067/62500)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 4,8, true⟩, [11, 12, 64, 65, 67, 35, 38], ⟨468, true, (31501/200000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 5,1, true⟩, [12, 13, 65, 66, 47, 9], ⟨156, false, (8551/15625)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 0,1, true⟩, [7, 59, 11, 15, 25, 8, 75], ⟨17, true, (2251/15625)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 0,5, false⟩, [1, 15, 62, 36, 21, 5], ⟨57, false, (256443/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 4,8, true⟩, [2, 16, 63, 37, 66, 39, 3], ⟨478, true, (74391/500000)⟩⟩]
def state28 : List Endpoint := [⟨478, true, (74391/500000)⟩, ⟨57, false, (256443/1000000)⟩, ⟨17, true, (2251/15625)⟩, ⟨156, false, (8551/15625)⟩, ⟨468, true, (31501/200000)⟩, ⟨467, false, (14067/62500)⟩, ⟨368, true, (132841/1000000)⟩, ⟨56, false, (251509/500000)⟩] ++ state27
theorem checked28 : replayWithCorners facts clauses state27 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.polynomial 52, [12, 34, 75], ⟨24, true, (101077/250000)⟩⟩, ⟨.polynomial 32, [81, 3, 67], ⟨14, true, (20629/62500)⟩⟩, ⟨.polynomial 53, [77, 35, 21], ⟨124, true, (147703/200000)⟩⟩, ⟨.polynomial 33, [78, 76, 21], ⟨247, true, (83109/250000)⟩⟩, ⟨.polynomial 33, [12, 77, 22], ⟨246, false, (183489/1000000)⟩⟩, ⟨.polynomial 1, [36, 75, 24], ⟨134, true, (367413/500000)⟩⟩, ⟨.polynomial 34, [76, 75, 23], ⟨137, true, (331791/1000000)⟩⟩, ⟨.polynomial 35, [77, 13, 37], ⟨138, true, (400849/1000000)⟩⟩]
def state29 : List Endpoint := [⟨138, true, (400849/1000000)⟩, ⟨137, true, (331791/1000000)⟩, ⟨134, true, (367413/500000)⟩, ⟨246, false, (183489/1000000)⟩, ⟨247, true, (83109/250000)⟩, ⟨124, true, (147703/200000)⟩, ⟨14, true, (20629/62500)⟩, ⟨24, true, (101077/250000)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.polynomial 36, [74, 8, 71], ⟨148, true, (167391/500000)⟩⟩, ⟨.polynomial 54, [8, 82, 18, 84, 17], ⟨26, true, (135403/1000000)⟩⟩, ⟨.polynomial 55, [80, 25, 2, 79, 26], ⟨368, true, (133983/1000000)⟩⟩, ⟨.polynomial 6, [92, 46, 89, 8, 67], ⟨129, true, (109941/1000000)⟩⟩, ⟨.polynomial 38, [33, 78, 10, 5, 64], ⟨17, true, (14431/100000)⟩⟩, ⟨.polynomial 58, [10, 78, 1, 81, 66], ⟨149, true, (13037/125000)⟩⟩, ⟨.polynomial 39, [85, 80, 7, 82, 66], ⟨157, true, (64101/500000)⟩⟩, ⟨.polynomial 40, [90, 84, 88, 46, 20], ⟨236, true, (13887/100000)⟩⟩]
def state30 : List Endpoint := [⟨236, true, (13887/100000)⟩, ⟨157, true, (64101/500000)⟩, ⟨149, true, (13037/125000)⟩, ⟨17, true, (14431/100000)⟩, ⟨129, true, (109941/1000000)⟩, ⟨368, true, (133983/1000000)⟩, ⟨26, true, (135403/1000000)⟩, ⟨148, true, (167391/500000)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

def kept31 : List Endpoint := [⟨236, true, (13887/100000)⟩, ⟨157, true, (64101/500000)⟩, ⟨149, true, (13037/125000)⟩, ⟨17, true, (14431/100000)⟩, ⟨368, true, (133983/1000000)⟩, ⟨26, true, (135403/1000000)⟩, ⟨148, true, (167391/500000)⟩, ⟨138, true, (400849/1000000)⟩, ⟨137, true, (331791/1000000)⟩, ⟨134, true, (367413/500000)⟩, ⟨246, false, (183489/1000000)⟩, ⟨247, true, (83109/250000)⟩, ⟨124, true, (147703/200000)⟩, ⟨14, true, (20629/62500)⟩, ⟨24, true, (101077/250000)⟩, ⟨478, true, (74391/500000)⟩, ⟨57, false, (256443/1000000)⟩, ⟨468, true, (31501/200000)⟩, ⟨247, false, (16917/40000)⟩, ⟨27, true, (52863/250000)⟩, ⟨16, true, (77449/500000)⟩, ⟨137, false, (84507/200000)⟩, ⟨146, true, (398741/1000000)⟩, ⟨347, false, (438623/1000000)⟩, ⟨127, false, (446587/1000000)⟩, ⟨237, true, (316203/1000000)⟩, ⟨346, true, (48617/200000)⟩, ⟨36, true, (57777/500000)⟩, ⟨345, false, (153/500)⟩, ⟨149, false, (177231/500000)⟩, ⟨138, false, (163273694327/250000000000)⟩, ⟨135, false, (855993/1000000)⟩, ⟨134, false, (53850302649/62500000000)⟩, ⟨125, false, (16088148663/20000000000)⟩, ⟨249, false, (13583/15625)⟩, ⟨124, false, (13589936681/15625000000)⟩, ⟨14, false, (711617/1000000)⟩, ⟨45, false, (26324652123/50000000000)⟩, ⟨38, false, (16784106763/31250000000)⟩, ⟨35, false, (855993/1000000)⟩, ⟨28, false, (8485112519/15625000000)⟩, ⟨24, false, (342901986727/500000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (8649697351/62500000000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked31 : references state30 [0, 1, 2, 3, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 20, 24, 25, 27, 32, 35, 41, 42, 43, 47, 48, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98] = some kept31 := by decide +kernel

def steps31 : List Step := [⟨.polynomial 48, [25, 46, 11, 8, 23], ⟨127, true, (31851/100000)⟩⟩, ⟨.polynomial 48, [26, 47, 12, 9, 25], ⟨347, true, (31283/100000)⟩⟩, ⟨.polynomial 11, [11, 59, 8, 29, 54, 22, 32], ⟨46, true, (185929/1000000)⟩⟩, ⟨.polynomial 14, [12, 56, 49, 3, 11, 58, 26], ⟨126, true, (63899/250000)⟩⟩, ⟨.polynomial 41, [10, 4, 11, 59, 56, 0, 36], ⟨268, true, (62407/500000)⟩⟩, ⟨.polynomial 56, [19, 55, 18, 5, 66, 31, 40], ⟨36, true, (121923/1000000)⟩⟩, ⟨.polynomial 15, [18, 55, 52, 6, 17, 56, 30], ⟨346, true, (12597/50000)⟩⟩, ⟨.polynomial 19, [19, 64, 20, 2, 68, 24, 48], ⟨168, true, (181577/1000000)⟩⟩]
def state31 : List Endpoint := [⟨168, true, (181577/1000000)⟩, ⟨346, true, (12597/50000)⟩, ⟨36, true, (121923/1000000)⟩, ⟨268, true, (62407/500000)⟩, ⟨126, true, (63899/250000)⟩, ⟨46, true, (185929/1000000)⟩, ⟨347, true, (31283/100000)⟩, ⟨127, true, (31851/100000)⟩] ++ kept31
theorem checked31 : replayWithCorners facts clauses kept31 steps31 = some state31 := by
  decide +kernel

def steps32 : List Step := [⟨.polynomial 49, [13, 5, 63], ⟨24, true, (103583/250000)⟩⟩, ⟨.polynomial 20, [69, 12, 55], ⟨14, true, (33031/100000)⟩⟩, ⟨.polynomial 59, [10, 20, 3], ⟨234, true, (207321/1000000)⟩⟩, ⟨.polynomial 60, [36, 10, 32], ⟨123, true, (106089/500000)⟩⟩, ⟨.polynomial 45, [12, 65, 61], ⟨237, true, (32487/100000)⟩⟩, ⟨.polynomial 46, [48, 24, 59], ⟨127, false, (2777/6250)⟩⟩, ⟨.polynomial 22, [7, 64, 36], ⟨134, true, (743681/1000000)⟩⟩, ⟨.polynomial 47, [47, 23, 61], ⟨347, false, (218407/500000)⟩⟩]
def state32 : List Endpoint := [⟨347, false, (218407/500000)⟩, ⟨134, true, (743681/1000000)⟩, ⟨127, false, (2777/6250)⟩, ⟨237, true, (32487/100000)⟩, ⟨123, true, (106089/500000)⟩, ⟨234, true, (207321/1000000)⟩, ⟨14, true, (33031/100000)⟩, ⟨24, true, (103583/250000)⟩] ++ state31
theorem checked32 : replayWithCorners facts clauses state31 steps32 = some state32 := by
  decide +kernel

def steps33 : List Step := [⟨.polynomial 24, [66, 20, 8], ⟨138, true, (5107/12500)⟩⟩, ⟨.polynomial 27, [7, 54], ⟨15, true, (160313/1000000)⟩⟩, ⟨.polynomial 30, [3], ⟨145, false, (256319/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [59, 14, 76, 24, 79, 30, 34], ⟨467, true, (147913/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,1, false⟩, [58, 24, 77, 14, 10, 5, 26], ⟨146, true, (201451/500000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 1,7, true⟩, [59, 25, 78, 15, 24, 29, 64], ⟨167, true, (147147/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 4,9, true⟩, [57, 1, 18, 77, 56, 51], ⟨469, false, (139699/250000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,1, false⟩, [58, 69, 22, 34, 11, 55], ⟨137, false, (417469/1000000)⟩⟩]
def state33 : List Endpoint := [⟨137, false, (417469/1000000)⟩, ⟨469, false, (139699/250000)⟩, ⟨167, true, (147147/1000000)⟩, ⟨146, true, (201451/500000)⟩, ⟨467, true, (147913/1000000)⟩, ⟨145, false, (256319/1000000)⟩, ⟨15, true, (160313/1000000)⟩, ⟨138, true, (5107/12500)⟩] ++ state32
theorem checked33 : replayWithCorners facts clauses state32 steps33 = some state33 := by
  decide +kernel

def steps34 : List Step := [⟨.barycentric ⟨(2,4,1), 7, 3,8, false⟩, [59, 70, 23, 35, 80, 76, 7], ⟨378, true, (53403/250000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 4,9, false⟩, [60, 71, 24, 36, 79, 27], ⟨479, true, (11407/100000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 5,1, true⟩, [61, 72, 25, 37, 59, 7], ⟨157, false, (74059/250000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 0,2, false⟩, [45, 7, 80, 82, 18, 46], ⟨26, true, (17201/125000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 0,1, true⟩, [46, 8, 81, 83, 89, 18, 31], ⟨16, true, (78233/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 4,5, true⟩, [61, 8, 79, 22, 57, 10], ⟨456, false, (64611/250000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 0,2, false⟩, [62, 76, 38, 28, 92, 21, 91], ⟨27, true, (10837/50000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 2,4, true⟩, [63, 77, 39, 29, 20, 66], ⟨247, false, (418569/1000000)⟩⟩]
def state34 : List Endpoint := [⟨247, false, (418569/1000000)⟩, ⟨27, true, (10837/50000)⟩, ⟨456, false, (64611/250000)⟩, ⟨16, true, (78233/500000)⟩, ⟨26, true, (17201/125000)⟩, ⟨157, false, (74059/250000)⟩, ⟨479, true, (11407/100000)⟩, ⟨378, true, (53403/250000)⟩] ++ state33
theorem checked34 : replayWithCorners facts clauses state33 steps34 = some state34 := by
  decide +kernel

def steps35 : List Step := [⟨.barycentric ⟨(3,7,1), 6, 0,5, false⟩, [8, 10, 81, 82, 71, 14, 48], ⟨56, false, (124007/250000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 3,8, false⟩, [9, 11, 82, 83, 16, 8], ⟨368, true, (138601/1000000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 4,7, true⟩, [10, 12, 83, 84, 18, 80], ⟨467, false, (110739/500000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 4,8, true⟩, [11, 13, 84, 85, 87, 41, 50], ⟨468, true, (19911/125000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 5,1, true⟩, [12, 14, 85, 86, 67, 9], ⟨156, false, (108121/200000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 0,1, true⟩, [14, 79, 11, 17, 27, 8, 95], ⟨17, true, (2909/20000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 4,8, true⟩, [1, 16, 82, 39, 85, 44, 2], ⟨478, true, (150313/1000000)⟩⟩, ⟨.polynomial 52, [11, 36, 94], ⟨24, true, (416537/1000000)⟩⟩]
def state35 : List Endpoint := [⟨24, true, (416537/1000000)⟩, ⟨478, true, (150313/1000000)⟩, ⟨17, true, (2909/20000)⟩, ⟨156, false, (108121/200000)⟩, ⟨468, true, (19911/125000)⟩, ⟨467, false, (110739/500000)⟩, ⟨368, true, (138601/1000000)⟩, ⟨56, false, (124007/250000)⟩] ++ state34
theorem checked35 : replayWithCorners facts clauses state34 steps35 = some state35 := by
  decide +kernel

def kept36 : List Endpoint := [⟨24, true, (416537/1000000)⟩, ⟨478, true, (150313/1000000)⟩, ⟨17, true, (2909/20000)⟩, ⟨468, true, (19911/125000)⟩, ⟨467, false, (110739/500000)⟩, ⟨368, true, (138601/1000000)⟩, ⟨56, false, (124007/250000)⟩, ⟨247, false, (418569/1000000)⟩, ⟨27, true, (10837/50000)⟩, ⟨456, false, (64611/250000)⟩, ⟨16, true, (78233/500000)⟩, ⟨378, true, (53403/250000)⟩, ⟨137, false, (417469/1000000)⟩, ⟨167, true, (147147/1000000)⟩, ⟨146, true, (201451/500000)⟩, ⟨467, true, (147913/1000000)⟩, ⟨347, false, (218407/500000)⟩, ⟨127, false, (2777/6250)⟩, ⟨237, true, (32487/100000)⟩, ⟨123, true, (106089/500000)⟩, ⟨168, true, (181577/1000000)⟩, ⟨346, true, (12597/50000)⟩, ⟨36, true, (121923/1000000)⟩, ⟨126, true, (63899/250000)⟩, ⟨149, true, (13037/125000)⟩, ⟨345, false, (153/500)⟩, ⟨149, false, (177231/500000)⟩, ⟨138, false, (163273694327/250000000000)⟩, ⟨135, false, (855993/1000000)⟩, ⟨134, false, (53850302649/62500000000)⟩, ⟨125, false, (16088148663/20000000000)⟩, ⟨249, false, (13583/15625)⟩, ⟨124, false, (13589936681/15625000000)⟩, ⟨14, false, (711617/1000000)⟩, ⟨38, false, (16784106763/31250000000)⟩, ⟨28, false, (8485112519/15625000000)⟩, ⟨24, false, (342901986727/500000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (8649697351/62500000000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked36 : references state35 [0, 1, 2, 4, 5, 6, 7, 8, 9, 10, 11, 15, 16, 18, 19, 20, 24, 26, 27, 28, 32, 33, 34, 36, 42, 68, 69, 70, 71, 72, 73, 74, 75, 76, 78, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102] = some kept36 := by decide +kernel

def steps36 : List Step := [⟨.polynomial 32, [55, 2, 41], ⟨14, true, (6629/20000)⟩⟩, ⟨.polynomial 53, [51, 24, 15], ⟨124, true, (375749/500000)⟩⟩, ⟨.polynomial 33, [52, 50, 17], ⟨247, true, (333913/1000000)⟩⟩, ⟨.polynomial 33, [10, 51, 18], ⟨246, false, (22207/125000)⟩⟩, ⟨.polynomial 1, [25, 49, 18], ⟨134, true, (373921/500000)⟩⟩, ⟨.polynomial 34, [50, 49, 18], ⟨137, true, (333147/1000000)⟩⟩, ⟨.polynomial 35, [51, 11, 26], ⟨138, true, (206589/500000)⟩⟩, ⟨.polynomial 36, [48, 8, 45], ⟨148, true, (336313/1000000)⟩⟩]
def state36 : List Endpoint := [⟨148, true, (336313/1000000)⟩, ⟨138, true, (206589/500000)⟩, ⟨137, true, (333147/1000000)⟩, ⟨134, true, (373921/500000)⟩, ⟨246, false, (22207/125000)⟩, ⟨247, true, (333913/1000000)⟩, ⟨124, true, (375749/500000)⟩, ⟨14, true, (6629/20000)⟩] ++ kept36
theorem checked36 : replayWithCorners facts clauses kept36 steps36 = some state36 := by
  decide +kernel

def steps37 : List Step := [⟨.polynomial 54, [8, 56, 16, 58, 15], ⟨26, true, (28141/200000)⟩⟩, ⟨.polynomial 55, [54, 20, 2, 53, 21], ⟨368, true, (13963/100000)⟩⟩, ⟨.polynomial 61, [66, 5, 9, 29, 42], ⟨13, true, (160821/1000000)⟩⟩, ⟨.polynomial 6, [67, 35, 64, 9, 44], ⟨129, true, (55921/500000)⟩⟩, ⟨.polynomial 38, [1, 53, 11, 6, 41], ⟨17, true, (36379/250000)⟩⟩, ⟨.polynomial 58, [11, 53, 1, 56, 43], ⟨149, true, (26531/250000)⟩⟩, ⟨.polynomial 39, [60, 55, 8, 57, 43], ⟨157, true, (6421/50000)⟩⟩, ⟨.polynomial 40, [65, 59, 63, 36, 19], ⟨236, true, (72421/500000)⟩⟩]
def state37 : List Endpoint := [⟨236, true, (72421/500000)⟩, ⟨157, true, (6421/50000)⟩, ⟨149, true, (26531/250000)⟩, ⟨17, true, (36379/250000)⟩, ⟨129, true, (55921/500000)⟩, ⟨13, true, (160821/1000000)⟩, ⟨368, true, (13963/100000)⟩, ⟨26, true, (28141/200000)⟩] ++ state36
theorem checked37 : replayWithCorners facts clauses state36 steps37 = some state37 := by
  decide +kernel

def steps38 : List Step := [⟨.polynomial 48, [34, 57, 13, 10, 32], ⟨127, true, (323833/1000000)⟩⟩, ⟨.polynomial 48, [35, 58, 14, 11, 34], ⟨347, true, (159181/500000)⟩⟩, ⟨.polynomial 11, [13, 70, 10, 40, 65, 28, 45], ⟨46, true, (191557/1000000)⟩⟩, ⟨.polynomial 14, [14, 67, 60, 3, 13, 69, 35], ⟨126, true, (52197/200000)⟩⟩, ⟨.polynomial 41, [12, 4, 13, 70, 67, 0, 49], ⟨268, true, (16163/125000)⟩⟩, ⟨.polynomial 56, [21, 66, 20, 5, 77, 42, 53], ⟨36, true, (63337/500000)⟩⟩, ⟨.polynomial 15, [20, 66, 63, 6, 19, 67, 39], ⟨346, true, (128751/500000)⟩⟩, ⟨.polynomial 19, [21, 75, 22, 2, 79, 26, 59], ⟨168, true, (186001/1000000)⟩⟩]
def state38 : List Endpoint := [⟨168, true, (186001/1000000)⟩, ⟨346, true, (128751/500000)⟩, ⟨36, true, (63337/500000)⟩, ⟨268, true, (16163/125000)⟩, ⟨126, true, (52197/200000)⟩, ⟨46, true, (191557/1000000)⟩, ⟨347, true, (159181/500000)⟩, ⟨127, true, (323833/1000000)⟩] ++ state37
theorem checked38 : replayWithCorners facts clauses state37 steps38 = some state38 := by
  decide +kernel

def steps39 : List Step := [⟨.polynomial 49, [15, 5, 74], ⟨24, true, (212631/500000)⟩⟩, ⟨.polynomial 20, [80, 12, 66], ⟨14, true, (82879/250000)⟩⟩, ⟨.polynomial 59, [10, 22, 3], ⟨234, true, (14043/62500)⟩⟩, ⟨.polynomial 60, [45, 10, 39], ⟨123, true, (115617/500000)⟩⟩, ⟨.polynomial 45, [12, 76, 72], ⟨237, true, (165421/500000)⟩⟩, ⟨.polynomial 46, [61, 26, 70], ⟨127, false, (442843/1000000)⟩⟩, ⟨.polynomial 22, [7, 75, 44], ⟨134, true, (188351/250000)⟩⟩, ⟨.polynomial 47, [60, 25, 72], ⟨347, false, (217729/500000)⟩⟩]
def state39 : List Endpoint := [⟨347, false, (217729/500000)⟩, ⟨134, true, (188351/250000)⟩, ⟨127, false, (442843/1000000)⟩, ⟨237, true, (165421/500000)⟩, ⟨123, true, (115617/500000)⟩, ⟨234, true, (14043/62500)⟩, ⟨14, true, (82879/250000)⟩, ⟨24, true, (212631/500000)⟩] ++ state38
theorem checked39 : replayWithCorners facts clauses state38 steps39 = some state39 := by
  decide +kernel

def steps40 : List Step := [⟨.polynomial 24, [77, 22, 8], ⟨138, true, (418631/1000000)⟩⟩, ⟨.polynomial 62, [42, 39], ⟨45, false, (501713/1000000)⟩⟩, ⟨.polynomial 30, [3], ⟨145, false, (61649/250000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [70, 14, 87, 26, 90, 32, 36], ⟨467, true, (149107/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,1, false⟩, [70, 26, 88, 14, 10, 5, 28], ⟨146, true, (405699/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 1,7, true⟩, [71, 27, 89, 15, 24, 31, 75], ⟨167, true, (29647/200000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 4,9, true⟩, [70, 1, 18, 88, 69, 64], ⟨469, false, (55341/100000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,1, false⟩, [71, 80, 22, 36, 11, 68], ⟨137, false, (25873/62500)⟩⟩]
def state40 : List Endpoint := [⟨137, false, (25873/62500)⟩, ⟨469, false, (55341/100000)⟩, ⟨167, true, (29647/200000)⟩, ⟨146, true, (405699/1000000)⟩, ⟨467, true, (149107/1000000)⟩, ⟨145, false, (61649/250000)⟩, ⟨45, false, (501713/1000000)⟩, ⟨138, true, (418631/1000000)⟩] ++ state39
theorem checked40 : replayWithCorners facts clauses state39 steps40 = some state40 := by
  decide +kernel

def kept41 : List Endpoint := [⟨137, false, (25873/62500)⟩, ⟨469, false, (55341/100000)⟩, ⟨167, true, (29647/200000)⟩, ⟨146, true, (405699/1000000)⟩, ⟨467, true, (149107/1000000)⟩, ⟨145, false, (61649/250000)⟩, ⟨45, false, (501713/1000000)⟩, ⟨138, true, (418631/1000000)⟩, ⟨347, false, (217729/500000)⟩, ⟨127, false, (442843/1000000)⟩, ⟨237, true, (165421/500000)⟩, ⟨123, true, (115617/500000)⟩, ⟨234, true, (14043/62500)⟩, ⟨14, true, (82879/250000)⟩, ⟨24, true, (212631/500000)⟩, ⟨168, true, (186001/1000000)⟩, ⟨346, true, (128751/500000)⟩, ⟨36, true, (63337/500000)⟩, ⟨126, true, (52197/200000)⟩, ⟨46, true, (191557/1000000)⟩, ⟨347, true, (159181/500000)⟩, ⟨127, true, (323833/1000000)⟩, ⟨157, true, (6421/50000)⟩, ⟨149, true, (26531/250000)⟩, ⟨17, true, (36379/250000)⟩, ⟨148, true, (336313/1000000)⟩, ⟨137, true, (333147/1000000)⟩, ⟨247, true, (333913/1000000)⟩, ⟨478, true, (150313/1000000)⟩, ⟨247, false, (418569/1000000)⟩, ⟨27, true, (10837/50000)⟩, ⟨345, false, (153/500)⟩, ⟨138, false, (163273694327/250000000000)⟩, ⟨135, false, (855993/1000000)⟩, ⟨134, false, (53850302649/62500000000)⟩, ⟨125, false, (16088148663/20000000000)⟩, ⟨124, false, (13589936681/15625000000)⟩, ⟨14, false, (711617/1000000)⟩, ⟨38, false, (16784106763/31250000000)⟩, ⟨28, false, (8485112519/15625000000)⟩, ⟨24, false, (342901986727/500000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (8649697351/62500000000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked41 : references state40 [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 12, 13, 14, 15, 16, 17, 18, 20, 21, 22, 23, 25, 26, 27, 32, 34, 37, 41, 47, 48, 65, 67, 68, 69, 70, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97] = some kept41 := by decide +kernel

def steps41 : List Step := [⟨.barycentric ⟨(2,4,1), 7, 3,8, false⟩, [36, 45, 21, 27, 55, 51, 7], ⟨378, true, (109007/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 4,9, false⟩, [37, 46, 22, 28, 54, 24], ⟨479, true, (114949/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 0,2, false⟩, [31, 6, 54, 56, 16, 32], ⟨26, true, (142643/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 0,1, true⟩, [32, 7, 55, 57, 63, 16, 27], ⟨16, true, (157663/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 5,1, true⟩, [38, 7, 53, 20, 37, 9], ⟨156, false, (66799/125000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 0,2, false⟩, [39, 50, 31, 25, 66, 19, 65], ⟨27, true, (221471/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 2,4, true⟩, [40, 51, 32, 26, 18, 42], ⟨247, false, (207663/500000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 3,8, false⟩, [7, 9, 55, 56, 14, 6], ⟨368, true, (5721/40000)⟩⟩]
def state41 : List Endpoint := [⟨368, true, (5721/40000)⟩, ⟨247, false, (207663/500000)⟩, ⟨27, true, (221471/1000000)⟩, ⟨156, false, (66799/125000)⟩, ⟨16, true, (157663/1000000)⟩, ⟨26, true, (142643/1000000)⟩, ⟨479, true, (114949/1000000)⟩, ⟨378, true, (109007/500000)⟩] ++ kept41
theorem checked41 : replayWithCorners facts clauses kept41 steps41 = some state41 := by
  decide +kernel

def steps42 : List Step := [⟨.barycentric ⟨(3,7,1), 6, 4,7, true⟩, [8, 10, 56, 57, 16, 53], ⟨467, false, (21891/100000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 4,8, true⟩, [9, 11, 57, 58, 60, 34, 37], ⟨468, true, (160537/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 0,1, true⟩, [11, 51, 8, 14, 23, 6, 67], ⟨17, true, (146513/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 4,8, true⟩, [6, 13, 54, 33, 57, 36, 1], ⟨478, true, (151573/1000000)⟩⟩, ⟨.polynomial 52, [9, 31, 66], ⟨24, true, (267/625)⟩⟩, ⟨.polynomial 32, [72, 2, 58], ⟨14, true, (332513/1000000)⟩⟩, ⟨.polynomial 53, [68, 32, 17], ⟨124, true, (189921/250000)⟩⟩, ⟨.polynomial 33, [69, 67, 19], ⟨247, true, (335107/1000000)⟩⟩]
def state42 : List Endpoint := [⟨247, true, (335107/1000000)⟩, ⟨124, true, (189921/250000)⟩, ⟨14, true, (332513/1000000)⟩, ⟨24, true, (267/625)⟩, ⟨478, true, (151573/1000000)⟩, ⟨17, true, (146513/1000000)⟩, ⟨468, true, (160537/1000000)⟩, ⟨467, false, (21891/100000)⟩] ++ state41
theorem checked42 : replayWithCorners facts clauses state41 steps42 = some state42 := by
  decide +kernel

def steps43 : List Step := [⟨.polynomial 1, [32, 65, 19], ⟨134, true, (756201/1000000)⟩⟩, ⟨.polynomial 34, [66, 65, 19], ⟨137, true, (66847/200000)⟩⟩, ⟨.polynomial 35, [67, 10, 33], ⟨138, true, (211013/500000)⟩⟩, ⟨.polynomial 36, [64, 7, 61], ⟨148, true, (337573/1000000)⟩⟩, ⟨.polynomial 54, [7, 72, 14, 74, 13], ⟨26, true, (581/4000)⟩⟩, ⟨.polynomial 55, [70, 20, 2, 69, 21], ⟨368, true, (35947/250000)⟩⟩, ⟨.polynomial 61, [82, 5, 8, 33, 58], ⟨13, true, (8463/50000)⟩⟩, ⟨.polynomial 6, [83, 46, 80, 8, 60], ⟨129, true, (2263/20000)⟩⟩]
def state43 : List Endpoint := [⟨129, true, (2263/20000)⟩, ⟨13, true, (8463/50000)⟩, ⟨368, true, (35947/250000)⟩, ⟨26, true, (581/4000)⟩, ⟨148, true, (337573/1000000)⟩, ⟨138, true, (211013/500000)⟩, ⟨137, true, (66847/200000)⟩, ⟨134, true, (756201/1000000)⟩] ++ state42
theorem checked43 : replayWithCorners facts clauses state42 steps43 = some state43 := by
  decide +kernel

def steps44 : List Step := [⟨.polynomial 38, [1, 69, 10, 6, 58], ⟨17, true, (73629/500000)⟩⟩, ⟨.polynomial 58, [10, 69, 1, 72, 60], ⟨149, true, (3353/31250)⟩⟩, ⟨.polynomial 39, [76, 71, 8, 73, 60], ⟨157, true, (25719/200000)⟩⟩, ⟨.polynomial 40, [81, 75, 79, 43, 18], ⟨236, true, (18613/125000)⟩⟩, ⟨.polynomial 48, [38, 73, 12, 10, 36], ⟨127, true, (81967/250000)⟩⟩, ⟨.polynomial 48, [39, 74, 13, 11, 38], ⟨347, true, (403/1250)⟩⟩, ⟨.polynomial 11, [13, 86, 10, 47, 81, 26, 62], ⟨46, true, (24451/125000)⟩⟩, ⟨.polynomial 14, [14, 83, 76, 3, 13, 85, 39], ⟨126, true, (264683/1000000)⟩⟩]
def state44 : List Endpoint := [⟨126, true, (264683/1000000)⟩, ⟨46, true, (24451/125000)⟩, ⟨347, true, (403/1250)⟩, ⟨127, true, (81967/250000)⟩, ⟨236, true, (18613/125000)⟩, ⟨157, true, (25719/200000)⟩, ⟨149, true, (3353/31250)⟩, ⟨17, true, (73629/500000)⟩] ++ state43
theorem checked44 : replayWithCorners facts clauses state43 steps44 = some state44 := by
  decide +kernel

def kept45 : List Endpoint := [⟨126, true, (264683/1000000)⟩, ⟨46, true, (24451/125000)⟩, ⟨347, true, (403/1250)⟩, ⟨127, true, (81967/250000)⟩, ⟨236, true, (18613/125000)⟩, ⟨157, true, (25719/200000)⟩, ⟨149, true, (3353/31250)⟩, ⟨17, true, (73629/500000)⟩, ⟨368, true, (35947/250000)⟩, ⟨26, true, (581/4000)⟩, ⟨148, true, (337573/1000000)⟩, ⟨138, true, (211013/500000)⟩, ⟨137, true, (66847/200000)⟩, ⟨247, true, (335107/1000000)⟩, ⟨124, true, (189921/250000)⟩, ⟨14, true, (332513/1000000)⟩, ⟨24, true, (267/625)⟩, ⟨478, true, (151573/1000000)⟩, ⟨468, true, (160537/1000000)⟩, ⟨247, false, (207663/500000)⟩, ⟨27, true, (221471/1000000)⟩, ⟨137, false, (25873/62500)⟩, ⟨146, true, (405699/1000000)⟩, ⟨45, false, (501713/1000000)⟩, ⟨127, false, (442843/1000000)⟩, ⟨237, true, (165421/500000)⟩, ⟨346, true, (128751/500000)⟩, ⟨345, false, (153/500)⟩, ⟨138, false, (163273694327/250000000000)⟩, ⟨135, false, (855993/1000000)⟩, ⟨134, false, (53850302649/62500000000)⟩, ⟨125, false, (16088148663/20000000000)⟩, ⟨124, false, (13589936681/15625000000)⟩, ⟨14, false, (711617/1000000)⟩, ⟨38, false, (16784106763/31250000000)⟩, ⟨28, false, (8485112519/15625000000)⟩, ⟨24, false, (342901986727/500000000000)⟩, ⟨178, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (8649697351/62500000000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked45 : references state44 [0, 1, 2, 3, 4, 5, 6, 7, 10, 11, 12, 13, 14, 16, 17, 18, 19, 20, 22, 25, 26, 32, 35, 38, 41, 42, 48, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93] = some kept45 := by decide +kernel

def steps45 : List Step := [⟨.polynomial 41, [10, 4, 11, 49, 46, 0, 30], ⟨268, true, (66231/500000)⟩⟩, ⟨.polynomial 56, [17, 45, 16, 5, 56, 27, 33], ⟨36, true, (130139/1000000)⟩⟩, ⟨.polynomial 15, [16, 45, 42, 6, 15, 46, 26], ⟨346, true, (4081/15625)⟩⟩, ⟨.polynomial 19, [17, 54, 18, 2, 58, 21, 39], ⟨168, true, (189013/1000000)⟩⟩, ⟨.polynomial 49, [13, 5, 53], ⟨24, true, (216929/500000)⟩⟩, ⟨.polynomial 20, [59, 12, 45], ⟨14, true, (166629/500000)⟩⟩, ⟨.polynomial 63, [31, 25, 8], ⟨234, true, (59479/250000)⟩⟩, ⟨.polynomial 60, [32, 10, 28], ⟨123, true, (122371/500000)⟩⟩]
def state45 : List Endpoint := [⟨123, true, (122371/500000)⟩, ⟨234, true, (59479/250000)⟩, ⟨14, true, (166629/500000)⟩, ⟨24, true, (216929/500000)⟩, ⟨168, true, (189013/1000000)⟩, ⟨346, true, (4081/15625)⟩, ⟨36, true, (130139/1000000)⟩, ⟨268, true, (66231/500000)⟩] ++ kept45
theorem checked45 : replayWithCorners facts clauses kept45 steps45 = some state45 := by
  decide +kernel

def steps46 : List Step := [⟨.polynomial 45, [12, 55, 51], ⟨237, true, (41863/125000)⟩⟩, ⟨.polynomial 46, [41, 22, 49], ⟨127, false, (441649/1000000)⟩⟩, ⟨.polynomial 22, [7, 54, 32], ⟨134, true, (759883/1000000)⟩⟩, ⟨.polynomial 47, [41, 23, 51], ⟨347, false, (43437/100000)⟩⟩, ⟨.polynomial 24, [56, 20, 8], ⟨138, true, (425801/1000000)⟩⟩, ⟨.polynomial 27, [7, 36], ⟨15, true, (169817/1000000)⟩⟩, ⟨.polynomial 29, [0], ⟨13, true, (169817/1000000)⟩⟩, ⟨.polynomial 30, [4], ⟨145, false, (240117/1000000)⟩⟩]
def state46 : List Endpoint := [⟨145, false, (240117/1000000)⟩, ⟨13, true, (169817/1000000)⟩, ⟨15, true, (169817/1000000)⟩, ⟨138, true, (425801/1000000)⟩, ⟨347, false, (43437/100000)⟩, ⟨134, true, (759883/1000000)⟩, ⟨127, false, (441649/1000000)⟩, ⟨237, true, (41863/125000)⟩] ++ state45
theorem checked46 : replayWithCorners facts clauses state45 steps46 = some state46 := by
  decide +kernel

def steps47 : List Step := [⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [51, 15, 67, 25, 70, 29, 33], ⟨467, true, (9383/62500)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,1, false⟩, [51, 25, 68, 15, 11, 6, 27], ⟨146, true, (16327/40000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 1,7, true⟩, [52, 26, 69, 16, 25, 30, 55], ⟨167, true, (9331/62500)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,1, false⟩, [51, 59, 22, 32, 11, 49], ⟨137, false, (411341/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,8, false⟩, [52, 60, 23, 33, 70, 66, 7], ⟨378, true, (27653/125000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 0,2, false⟩, [40, 4, 68, 70, 16, 41], ⟨26, true, (146741/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 0,1, true⟩, [41, 5, 69, 71, 77, 16, 29], ⟨16, true, (39737/250000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 5,1, true⟩, [53, 5, 67, 20, 52, 7], ⟨156, false, (265017/500000)⟩⟩]
def state47 : List Endpoint := [⟨156, false, (265017/500000)⟩, ⟨16, true, (39737/250000)⟩, ⟨26, true, (146741/1000000)⟩, ⟨378, true, (27653/125000)⟩, ⟨137, false, (411341/1000000)⟩, ⟨167, true, (9331/62500)⟩, ⟨146, true, (16327/40000)⟩, ⟨467, true, (9383/62500)⟩] ++ state46
theorem checked47 : replayWithCorners facts clauses state46 steps47 = some state47 := by
  decide +kernel

def steps48 : List Step := [⟨.barycentric ⟨(3,4,1), 7, 0,2, false⟩, [54, 64, 36, 26, 80, 19, 79], ⟨27, true, (112613/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 0,1, true⟩, [55, 65, 37, 27, 10, 19], ⟨17, true, (147607/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 2,4, true⟩, [56, 66, 38, 28, 19, 58], ⟨247, false, (412799/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 4,5, true⟩, [57, 67, 39, 29, 54, 11], ⟨457, false, (40661/250000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 3,8, false⟩, [8, 9, 71, 72, 15, 7], ⟨368, true, (29257/200000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 4,7, true⟩, [9, 10, 72, 73, 17, 69], ⟨467, false, (216931/1000000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 4,8, true⟩, [10, 11, 73, 74, 76, 40, 47], ⟨468, true, (80769/500000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 4,8, true⟩, [7, 12, 69, 36, 72, 41, 0], ⟨478, true, (152541/1000000)⟩⟩]
def state48 : List Endpoint := [⟨478, true, (152541/1000000)⟩, ⟨468, true, (80769/500000)⟩, ⟨467, false, (216931/1000000)⟩, ⟨368, true, (29257/200000)⟩, ⟨457, false, (40661/250000)⟩, ⟨247, false, (412799/1000000)⟩, ⟨17, true, (147607/1000000)⟩, ⟨27, true, (112613/500000)⟩] ++ state47
theorem checked48 : replayWithCorners facts clauses state47 steps48 = some state48 := by
  decide +kernel

def kept49 : List Endpoint := [⟨478, true, (152541/1000000)⟩, ⟨468, true, (80769/500000)⟩, ⟨467, false, (216931/1000000)⟩, ⟨368, true, (29257/200000)⟩, ⟨457, false, (40661/250000)⟩, ⟨247, false, (412799/1000000)⟩, ⟨17, true, (147607/1000000)⟩, ⟨27, true, (112613/500000)⟩, ⟨16, true, (39737/250000)⟩, ⟨26, true, (146741/1000000)⟩, ⟨378, true, (27653/125000)⟩, ⟨137, false, (411341/1000000)⟩, ⟨167, true, (9331/62500)⟩, ⟨146, true, (16327/40000)⟩, ⟨467, true, (9383/62500)⟩, ⟨347, false, (43437/100000)⟩, ⟨127, false, (441649/1000000)⟩, ⟨237, true, (41863/125000)⟩, ⟨123, true, (122371/500000)⟩, ⟨168, true, (189013/1000000)⟩, ⟨346, true, (4081/15625)⟩, ⟨36, true, (130139/1000000)⟩, ⟨126, true, (264683/1000000)⟩, ⟨46, true, (24451/125000)⟩, ⟨149, true, (3353/31250)⟩, ⟨345, false, (153/500)⟩, ⟨138, false, (163273694327/250000000000)⟩, ⟨135, false, (855993/1000000)⟩, ⟨134, false, (53850302649/62500000000)⟩, ⟨125, false, (16088148663/20000000000)⟩, ⟨124, false, (13589936681/15625000000)⟩, ⟨14, false, (711617/1000000)⟩, ⟨38, false, (16784106763/31250000000)⟩, ⟨28, false, (8485112519/15625000000)⟩, ⟨24, false, (342901986727/500000000000)⟩, ⟨178, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (8649697351/62500000000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked49 : references state48 [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 12, 13, 14, 15, 20, 22, 23, 24, 28, 29, 30, 32, 33, 38, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88] = some kept49 := by decide +kernel

def steps49 : List Step := [⟨.polynomial 52, [9, 23, 47], ⟨24, true, (435349/1000000)⟩⟩, ⟨.polynomial 32, [53, 7, 39], ⟨14, true, (333607/1000000)⟩⟩, ⟨.polynomial 53, [49, 24, 15], ⟨124, true, (382929/500000)⟩⟩, ⟨.polynomial 33, [50, 48, 17], ⟨247, true, (5252/15625)⟩⟩, ⟨.polynomial 1, [24, 46, 17], ⟨134, true, (762359/1000000)⟩⟩, ⟨.polynomial 34, [47, 46, 17], ⟨137, true, (5239/15625)⟩⟩, ⟨.polynomial 35, [48, 9, 25], ⟨138, true, (214149/500000)⟩⟩, ⟨.polynomial 36, [45, 7, 42], ⟨148, true, (338541/1000000)⟩⟩]
def state49 : List Endpoint := [⟨148, true, (338541/1000000)⟩, ⟨138, true, (214149/500000)⟩, ⟨137, true, (5239/15625)⟩, ⟨134, true, (762359/1000000)⟩, ⟨247, true, (5252/15625)⟩, ⟨124, true, (382929/500000)⟩, ⟨14, true, (333607/1000000)⟩, ⟨24, true, (435349/1000000)⟩] ++ kept49
theorem checked49 : replayWithCorners facts clauses kept49 steps49 = some state49 := by
  decide +kernel

def steps50 : List Step := [⟨.polynomial 54, [7, 53, 15, 55, 13], ⟨26, true, (148821/1000000)⟩⟩, ⟨.polynomial 55, [51, 19, 2, 50, 20], ⟨368, true, (2937/20000)⟩⟩, ⟨.polynomial 61, [63, 5, 8, 28, 40], ⟨13, true, (17539/100000)⟩⟩, ⟨.polynomial 6, [64, 35, 61, 8, 42], ⟨129, true, (11411/100000)⟩⟩, ⟨.polynomial 38, [1, 50, 10, 6, 40], ⟨17, true, (29751/200000)⟩⟩, ⟨.polynomial 58, [10, 50, 1, 53, 42], ⟨149, true, (4327/40000)⟩⟩, ⟨.polynomial 39, [57, 52, 8, 54, 42], ⟨157, true, (25753/200000)⟩⟩, ⟨.polynomial 40, [62, 56, 60, 35, 17], ⟨236, true, (151841/1000000)⟩⟩]
def state50 : List Endpoint := [⟨236, true, (151841/1000000)⟩, ⟨157, true, (25753/200000)⟩, ⟨149, true, (4327/40000)⟩, ⟨17, true, (29751/200000)⟩, ⟨129, true, (11411/100000)⟩, ⟨13, true, (17539/100000)⟩, ⟨368, true, (2937/20000)⟩, ⟨26, true, (148821/1000000)⟩] ++ state49
theorem checked50 : replayWithCorners facts clauses state49 steps50 = some state50 := by
  decide +kernel

def steps51 : List Step := [⟨.polynomial 64, [68, 52, 67, 30, 20], ⟨67, true, (6951/50000)⟩⟩, ⟨.polynomial 48, [34, 55, 13, 11, 32], ⟨127, true, (66233/200000)⟩⟩, ⟨.polynomial 48, [35, 56, 14, 12, 34], ⟨347, true, (325707/1000000)⟩⟩, ⟨.polynomial 11, [14, 68, 11, 40, 63, 27, 45], ⟨46, true, (49663/250000)⟩⟩, ⟨.polynomial 14, [15, 65, 58, 4, 14, 67, 35], ⟨126, true, (267521/1000000)⟩⟩, ⟨.polynomial 41, [13, 5, 14, 68, 65, 0, 49], ⟨268, true, (67383/500000)⟩⟩, ⟨.polynomial 56, [21, 64, 20, 6, 75, 42, 52], ⟨36, true, (66359/500000)⟩⟩, ⟨.polynomial 15, [20, 64, 61, 7, 19, 65, 39], ⟨346, true, (264023/1000000)⟩⟩]
def state51 : List Endpoint := [⟨346, true, (264023/1000000)⟩, ⟨36, true, (66359/500000)⟩, ⟨268, true, (67383/500000)⟩, ⟨126, true, (267521/1000000)⟩, ⟨46, true, (49663/250000)⟩, ⟨347, true, (325707/1000000)⟩, ⟨127, true, (66233/200000)⟩, ⟨67, true, (6951/50000)⟩] ++ state50
theorem checked51 : replayWithCorners facts clauses state50 steps51 = some state51 := by
  decide +kernel

def steps52 : List Step := [⟨.polynomial 19, [21, 73, 22, 2, 77, 25, 58], ⟨168, true, (95659/500000)⟩⟩, ⟨.polynomial 49, [16, 5, 72], ⟨24, true, (440473/1000000)⟩⟩, ⟨.polynomial 65, [3, 9, 67], ⟨37, true, (182369/500000)⟩⟩, ⟨.polynomial 20, [79, 14, 65], ⟨14, true, (66951/200000)⟩⟩, ⟨.polynomial 63, [45, 33, 9], ⟨234, true, (61953/250000)⟩⟩, ⟨.polynomial 60, [46, 11, 40], ⟨123, true, (31841/125000)⟩⟩, ⟨.polynomial 45, [14, 75, 71], ⟨237, true, (337841/1000000)⟩⟩, ⟨.polynomial 46, [61, 27, 69], ⟨127, false, (110157/250000)⟩⟩]
def state52 : List Endpoint := [⟨127, false, (110157/250000)⟩, ⟨237, true, (337841/1000000)⟩, ⟨123, true, (31841/125000)⟩, ⟨234, true, (61953/250000)⟩, ⟨14, true, (66951/200000)⟩, ⟨37, true, (182369/500000)⟩, ⟨24, true, (440473/1000000)⟩, ⟨168, true, (95659/500000)⟩] ++ state51
theorem checked52 : replayWithCorners facts clauses state51 steps52 = some state52 := by
  decide +kernel

def steps53 : List Step := [⟨.polynomial 22, [8, 74, 45], ⟨134, true, (382599/500000)⟩⟩, ⟨.polynomial 47, [61, 27, 71], ⟨347, false, (433309/1000000)⟩⟩, ⟨.polynomial 24, [76, 24, 9], ⟨138, true, (6737/15625)⟩⟩, ⟨.polynomial 30, [2], ⟨145, false, (117401/500000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [69, 14, 85, 27, 88, 32, 36], ⟨467, true, (75477/500000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,1, false⟩, [69, 27, 86, 14, 9, 4, 29], ⟨146, true, (410223/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 1,7, true⟩, [70, 28, 87, 15, 25, 32, 73], ⟨167, true, (150199/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,1, false⟩, [69, 77, 21, 35, 9, 67], ⟨137, false, (204631/500000)⟩⟩]
def state53 : List Endpoint := [⟨137, false, (204631/500000)⟩, ⟨167, true, (150199/1000000)⟩, ⟨146, true, (410223/1000000)⟩, ⟨467, true, (75477/500000)⟩, ⟨145, false, (117401/500000)⟩, ⟨138, true, (6737/15625)⟩, ⟨347, false, (433309/1000000)⟩, ⟨134, true, (382599/500000)⟩] ++ state52
theorem checked53 : replayWithCorners facts clauses state52 steps53 = some state53 := by
  decide +kernel

def kept54 : List Endpoint := [⟨137, false, (204631/500000)⟩, ⟨167, true, (150199/1000000)⟩, ⟨146, true, (410223/1000000)⟩, ⟨467, true, (75477/500000)⟩, ⟨145, false, (117401/500000)⟩, ⟨138, true, (6737/15625)⟩, ⟨347, false, (433309/1000000)⟩, ⟨127, false, (110157/250000)⟩, ⟨237, true, (337841/1000000)⟩, ⟨123, true, (31841/125000)⟩, ⟨234, true, (61953/250000)⟩, ⟨14, true, (66951/200000)⟩, ⟨37, true, (182369/500000)⟩, ⟨24, true, (440473/1000000)⟩, ⟨168, true, (95659/500000)⟩, ⟨346, true, (264023/1000000)⟩, ⟨36, true, (66359/500000)⟩, ⟨126, true, (267521/1000000)⟩, ⟨46, true, (49663/250000)⟩, ⟨347, true, (325707/1000000)⟩, ⟨127, true, (66233/200000)⟩, ⟨157, true, (25753/200000)⟩, ⟨149, true, (4327/40000)⟩, ⟨17, true, (29751/200000)⟩, ⟨13, true, (17539/100000)⟩, ⟨148, true, (338541/1000000)⟩, ⟨137, true, (5239/15625)⟩, ⟨247, true, (5252/15625)⟩, ⟨478, true, (152541/1000000)⟩, ⟨247, false, (412799/1000000)⟩, ⟨27, true, (112613/500000)⟩, ⟨345, false, (153/500)⟩, ⟨138, false, (163273694327/250000000000)⟩, ⟨135, false, (855993/1000000)⟩, ⟨134, false, (53850302649/62500000000)⟩, ⟨125, false, (16088148663/20000000000)⟩, ⟨124, false, (13589936681/15625000000)⟩, ⟨14, false, (711617/1000000)⟩, ⟨38, false, (16784106763/31250000000)⟩, ⟨28, false, (8485112519/15625000000)⟩, ⟨24, false, (342901986727/500000000000)⟩, ⟨178, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (8649697351/62500000000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked54 : references state53 [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 19, 20, 21, 22, 25, 26, 27, 29, 32, 34, 36, 40, 45, 47, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94] = some kept54 := by decide +kernel

def steps54 : List Step := [⟨.barycentric ⟨(2,4,1), 7, 3,8, false⟩, [36, 44, 20, 27, 54, 50, 5], ⟨378, true, (223689/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 0,2, false⟩, [30, 4, 52, 54, 14, 31], ⟨26, true, (18747/125000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 0,1, true⟩, [31, 5, 53, 55, 61, 13, 25], ⟨16, true, (80013/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 5,1, true⟩, [37, 5, 51, 18, 36, 7], ⟨156, false, (6583/12500)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 0,2, false⟩, [38, 48, 30, 23, 64, 17, 63], ⟨27, true, (11411/50000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 0,1, true⟩, [39, 49, 31, 24, 29, 16], ⟨17, true, (74601/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 2,4, true⟩, [40, 50, 32, 25, 16, 42], ⟨247, false, (20533/50000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 4,5, true⟩, [41, 51, 33, 26, 38, 11], ⟨457, false, (32001/200000)⟩⟩]
def state54 : List Endpoint := [⟨457, false, (32001/200000)⟩, ⟨247, false, (20533/50000)⟩, ⟨17, true, (74601/500000)⟩, ⟨27, true, (11411/50000)⟩, ⟨156, false, (6583/12500)⟩, ⟨16, true, (80013/500000)⟩, ⟨26, true, (18747/125000)⟩, ⟨378, true, (223689/1000000)⟩] ++ kept54
theorem checked54 : replayWithCorners facts clauses kept54 steps54 = some state54 := by
  decide +kernel

def steps55 : List Step := [⟨.barycentric ⟨(3,7,1), 6, 3,8, false⟩, [8, 9, 55, 56, 13, 7], ⟨368, true, (18601/125000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 4,7, true⟩, [9, 10, 56, 57, 15, 53], ⟨467, false, (13453/62500)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 4,8, true⟩, [10, 11, 57, 58, 60, 35, 38], ⟨468, true, (81163/500000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 4,8, true⟩, [7, 12, 53, 32, 56, 36, 0], ⟨478, true, (15331/100000)⟩⟩, ⟨.polynomial 52, [10, 30, 65], ⟨24, true, (110407/250000)⟩⟩, ⟨.polynomial 32, [71, 7, 57], ⟨14, true, (167601/500000)⟩⟩, ⟨.polynomial 53, [67, 31, 16], ⟨124, true, (96343/125000)⟩⟩, ⟨.polynomial 33, [68, 66, 18], ⟨247, true, (168477/500000)⟩⟩]
def state55 : List Endpoint := [⟨247, true, (168477/500000)⟩, ⟨124, true, (96343/125000)⟩, ⟨14, true, (167601/500000)⟩, ⟨24, true, (110407/250000)⟩, ⟨478, true, (15331/100000)⟩, ⟨468, true, (81163/500000)⟩, ⟨467, false, (13453/62500)⟩, ⟨368, true, (18601/125000)⟩] ++ state54
theorem checked55 : replayWithCorners facts clauses state54 steps55 = some state55 := by
  decide +kernel

def steps56 : List Step := [⟨.polynomial 1, [31, 64, 18], ⟨134, true, (383623/500000)⟩⟩, ⟨.polynomial 34, [65, 64, 18], ⟨137, true, (336199/1000000)⟩⟩, ⟨.polynomial 35, [66, 9, 32], ⟨138, true, (216563/500000)⟩⟩, ⟨.polynomial 36, [63, 7, 60], ⟨148, true, (33931/100000)⟩⟩, ⟨.polynomial 54, [7, 71, 15, 73, 13], ⟨26, true, (9481/62500)⟩⟩, ⟨.polynomial 55, [69, 20, 2, 68, 21], ⟨368, true, (149253/1000000)⟩⟩, ⟨.polynomial 61, [81, 5, 8, 31, 58], ⟨13, true, (18021/100000)⟩⟩, ⟨.polynomial 6, [82, 45, 79, 8, 60], ⟨129, true, (7179/62500)⟩⟩]
def state56 : List Endpoint := [⟨129, true, (7179/62500)⟩, ⟨13, true, (18021/100000)⟩, ⟨368, true, (149253/1000000)⟩, ⟨26, true, (9481/62500)⟩, ⟨148, true, (33931/100000)⟩, ⟨138, true, (216563/500000)⟩, ⟨137, true, (336199/1000000)⟩, ⟨134, true, (383623/500000)⟩] ++ state55
theorem checked56 : replayWithCorners facts clauses state55 steps56 = some state56 := by
  decide +kernel

def steps57 : List Step := [⟨.polynomial 58, [9, 67, 0, 70, 59], ⟨149, true, (108869/1000000)⟩⟩, ⟨.polynomial 39, [74, 69, 7, 71, 59], ⟨157, true, (12891/100000)⟩⟩, ⟨.polynomial 40, [79, 73, 77, 41, 16], ⟨236, true, (30851/200000)⟩⟩, ⟨.polynomial 8, [39, 71, 85, 9, 33], ⟨17, true, (3761/25000)⟩⟩, ⟨.polynomial 64, [86, 70, 85, 31, 20], ⟨67, true, (141793/1000000)⟩⟩, ⟨.polynomial 48, [37, 73, 13, 11, 35], ⟨127, true, (83487/250000)⟩⟩, ⟨.polynomial 48, [38, 74, 14, 12, 37], ⟨347, true, (328401/1000000)⟩⟩, ⟨.polynomial 11, [14, 86, 11, 47, 81, 28, 63], ⟨46, true, (40199/200000)⟩⟩]
def state57 : List Endpoint := [⟨46, true, (40199/200000)⟩, ⟨347, true, (328401/1000000)⟩, ⟨127, true, (83487/250000)⟩, ⟨67, true, (141793/1000000)⟩, ⟨17, true, (3761/25000)⟩, ⟨236, true, (30851/200000)⟩, ⟨157, true, (12891/100000)⟩, ⟨149, true, (108869/1000000)⟩] ++ state56
theorem checked57 : replayWithCorners facts clauses state56 steps57 = some state57 := by
  decide +kernel

def kept58 : List Endpoint := [⟨46, true, (40199/200000)⟩, ⟨347, true, (328401/1000000)⟩, ⟨127, true, (83487/250000)⟩, ⟨67, true, (141793/1000000)⟩, ⟨17, true, (3761/25000)⟩, ⟨236, true, (30851/200000)⟩, ⟨157, true, (12891/100000)⟩, ⟨149, true, (108869/1000000)⟩, ⟨13, true, (18021/100000)⟩, ⟨368, true, (149253/1000000)⟩, ⟨26, true, (9481/62500)⟩, ⟨148, true, (33931/100000)⟩, ⟨138, true, (216563/500000)⟩, ⟨137, true, (336199/1000000)⟩, ⟨134, true, (383623/500000)⟩, ⟨247, true, (168477/500000)⟩, ⟨124, true, (96343/125000)⟩, ⟨14, true, (167601/500000)⟩, ⟨24, true, (110407/250000)⟩, ⟨478, true, (15331/100000)⟩, ⟨468, true, (81163/500000)⟩, ⟨247, false, (20533/50000)⟩, ⟨27, true, (11411/50000)⟩, ⟨137, false, (204631/500000)⟩, ⟨146, true, (410223/1000000)⟩, ⟨347, false, (433309/1000000)⟩, ⟨127, false, (110157/250000)⟩, ⟨237, true, (337841/1000000)⟩, ⟨346, true, (264023/1000000)⟩, ⟨135, false, (855993/1000000)⟩, ⟨134, false, (53850302649/62500000000)⟩, ⟨125, false, (16088148663/20000000000)⟩, ⟨124, false, (13589936681/15625000000)⟩, ⟨14, false, (711617/1000000)⟩, ⟨38, false, (16784106763/31250000000)⟩, ⟨28, false, (8485112519/15625000000)⟩, ⟨24, false, (342901986727/500000000000)⟩, ⟨178, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (8649697351/62500000000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked58 : references state57 [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 25, 27, 32, 34, 38, 39, 40, 47, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 82, 83, 84, 85, 86, 87, 88, 90, 91, 92] = some kept58 := by decide +kernel

def steps58 : List Step := [⟨.polynomial 14, [14, 46, 40, 5, 13, 48, 25], ⟨126, true, (16871/62500)⟩⟩, ⟨.polynomial 41, [12, 6, 13, 49, 46, 0, 31], ⟨268, true, (68317/500000)⟩⟩, ⟨.polynomial 56, [20, 46, 19, 7, 55, 30, 34], ⟨36, true, (67451/500000)⟩⟩, ⟨.polynomial 15, [19, 46, 43, 8, 18, 47, 29], ⟨346, true, (5327/20000)⟩⟩, ⟨.polynomial 19, [20, 54, 21, 2, 57, 24, 40], ⟨168, true, (193313/1000000)⟩⟩, ⟨.polynomial 49, [15, 5, 53], ⟨24, true, (445691/1000000)⟩⟩, ⟨.polynomial 65, [3, 9, 49], ⟨37, true, (73939/200000)⟩⟩, ⟨.polynomial 20, [59, 11, 47], ⟨14, true, (8411/25000)⟩⟩]
def state58 : List Endpoint := [⟨14, true, (8411/25000)⟩, ⟨37, true, (73939/200000)⟩, ⟨24, true, (445691/1000000)⟩, ⟨168, true, (193313/1000000)⟩, ⟨346, true, (5327/20000)⟩, ⟨36, true, (67451/500000)⟩, ⟨268, true, (68317/500000)⟩, ⟨126, true, (16871/62500)⟩] ++ kept58
theorem checked58 : replayWithCorners facts clauses kept58 steps58 = some state58 := by
  decide +kernel

def steps59 : List Step := [⟨.polynomial 63, [35, 29, 9], ⟨234, true, (127791/500000)⟩⟩, ⟨.polynomial 60, [36, 11, 32], ⟨123, true, (262527/1000000)⟩⟩, ⟨.polynomial 45, [15, 56, 53], ⟨237, true, (68051/200000)⟩⟩, ⟨.polynomial 46, [43, 26, 51], ⟨127, false, (219901/500000)⟩⟩, ⟨.polynomial 22, [8, 56, 36], ⟨134, true, (769573/1000000)⟩⟩, ⟨.polynomial 47, [43, 26, 53], ⟨347, false, (216203/500000)⟩⟩, ⟨.polynomial 24, [58, 23, 9], ⟨138, true, (217783/500000)⟩⟩, ⟨.polynomial 30, [2], ⟨145, false, (230427/1000000)⟩⟩]
def state59 : List Endpoint := [⟨145, false, (230427/1000000)⟩, ⟨138, true, (217783/500000)⟩, ⟨347, false, (216203/500000)⟩, ⟨134, true, (769573/1000000)⟩, ⟨127, false, (219901/500000)⟩, ⟨237, true, (68051/200000)⟩, ⟨123, true, (262527/1000000)⟩, ⟨234, true, (127791/500000)⟩] ++ state58
theorem checked59 : replayWithCorners facts clauses state58 steps59 = some state59 := by
  decide +kernel

def steps60 : List Step := [⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [51, 14, 66, 26, 68, 31, 35], ⟨467, true, (1213/8000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,1, false⟩, [51, 26, 67, 14, 9, 4, 28], ⟨146, true, (412159/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 1,7, true⟩, [52, 27, 68, 15, 22, 31, 55], ⟨167, true, (151073/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,1, false⟩, [51, 59, 21, 34, 9, 49], ⟨137, false, (40761/100000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,8, false⟩, [52, 60, 22, 35, 69, 65, 5], ⟨378, true, (112857/500000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 0,2, false⟩, [42, 4, 67, 69, 15, 43], ⟨26, true, (152617/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 5,1, true⟩, [52, 4, 66, 18, 51, 6], ⟨156, false, (32741/62500)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 0,2, false⟩, [53, 63, 36, 24, 77, 17, 76], ⟨27, true, (11531/50000)⟩⟩]
def state60 : List Endpoint := [⟨27, true, (11531/50000)⟩, ⟨156, false, (32741/62500)⟩, ⟨26, true, (152617/1000000)⟩, ⟨378, true, (112857/500000)⟩, ⟨137, false, (40761/100000)⟩, ⟨167, true, (151073/1000000)⟩, ⟨146, true, (412159/1000000)⟩, ⟨467, true, (1213/8000)⟩] ++ state59
theorem checked60 : replayWithCorners facts clauses state59 steps60 = some state60 := by
  decide +kernel

def kept61 : List Endpoint := [⟨27, true, (11531/50000)⟩, ⟨156, false, (32741/62500)⟩, ⟨26, true, (152617/1000000)⟩, ⟨378, true, (112857/500000)⟩, ⟨137, false, (40761/100000)⟩, ⟨167, true, (151073/1000000)⟩, ⟨146, true, (412159/1000000)⟩, ⟨467, true, (1213/8000)⟩, ⟨138, true, (217783/500000)⟩, ⟨347, false, (216203/500000)⟩, ⟨127, false, (219901/500000)⟩, ⟨237, true, (68051/200000)⟩, ⟨234, true, (127791/500000)⟩, ⟨14, true, (8411/25000)⟩, ⟨37, true, (73939/200000)⟩, ⟨168, true, (193313/1000000)⟩, ⟨346, true, (5327/20000)⟩, ⟨126, true, (16871/62500)⟩, ⟨46, true, (40199/200000)⟩, ⟨347, true, (328401/1000000)⟩, ⟨157, true, (12891/100000)⟩, ⟨149, true, (108869/1000000)⟩, ⟨13, true, (18021/100000)⟩, ⟨148, true, (33931/100000)⟩, ⟨137, true, (336199/1000000)⟩, ⟨478, true, (15331/100000)⟩, ⟨134, false, (53850302649/62500000000)⟩, ⟨125, false, (16088148663/20000000000)⟩, ⟨124, false, (13589936681/15625000000)⟩, ⟨14, false, (711617/1000000)⟩, ⟨178, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (8649697351/62500000000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked61 : references state60 [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 12, 13, 15, 16, 17, 19, 20, 23, 24, 25, 30, 31, 32, 35, 37, 43, 54, 55, 56, 57, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 74, 75, 76, 77] = some kept61 := by decide +kernel

def steps61 : List Step := [⟨.barycentric ⟨(3,4,1), 7, 0,1, true⟩, [26, 33, 24, 19, 22, 13], ⟨17, true, (15073/100000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 2,4, true⟩, [27, 34, 25, 20, 13, 29], ⟨247, false, (40891/100000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 3,8, false⟩, [6, 7, 38, 39, 10, 5], ⟨368, true, (150877/1000000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 4,7, true⟩, [7, 8, 39, 40, 12, 36], ⟨467, false, (213873/1000000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 4,8, true⟩, [8, 9, 40, 41, 42, 27, 29], ⟨468, true, (81479/500000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 4,8, true⟩, [6, 10, 36, 25, 39, 28, 0], ⟨478, true, (76971/500000)⟩⟩, ⟨.polynomial 52, [8, 24, 47], ⟨24, true, (111653/250000)⟩⟩, ⟨.polynomial 32, [51, 6, 40], ⟨14, true, (33673/100000)⟩⟩]
def state61 : List Endpoint := [⟨14, true, (33673/100000)⟩, ⟨24, true, (111653/250000)⟩, ⟨478, true, (76971/500000)⟩, ⟨468, true, (81479/500000)⟩, ⟨467, false, (213873/1000000)⟩, ⟨368, true, (150877/1000000)⟩, ⟨247, false, (40891/100000)⟩, ⟨17, true, (15073/100000)⟩] ++ kept61
theorem checked61 : replayWithCorners facts clauses kept61 steps61 = some state61 := by
  decide +kernel

def steps62 : List Step := [⟨.polynomial 53, [49, 25, 14], ⟨124, true, (155019/200000)⟩⟩, ⟨.polynomial 33, [50, 48, 16], ⟨247, true, (2701/8000)⟩⟩, ⟨.polynomial 1, [26, 47, 16], ⟨134, true, (771509/1000000)⟩⟩, ⟨.polynomial 34, [48, 47, 16], ⟨137, true, (337073/1000000)⟩⟩, ⟨.polynomial 35, [49, 9, 27], ⟨138, true, (43719/100000)⟩⟩, ⟨.polynomial 36, [46, 7, 43], ⟨148, true, (169971/500000)⟩⟩, ⟨.polynomial 54, [7, 53, 14, 55, 12], ⟨26, true, (6161/40000)⟩⟩, ⟨.polynomial 55, [52, 18, 2, 51, 19], ⟨368, true, (151247/1000000)⟩⟩]
def state62 : List Endpoint := [⟨368, true, (151247/1000000)⟩, ⟨26, true, (6161/40000)⟩, ⟨148, true, (169971/500000)⟩, ⟨138, true, (43719/100000)⟩, ⟨137, true, (337073/1000000)⟩, ⟨134, true, (771509/1000000)⟩, ⟨247, true, (2701/8000)⟩, ⟨124, true, (155019/200000)⟩] ++ state61
theorem checked62 : replayWithCorners facts clauses state61 steps62 = some state62 := by
  decide +kernel

def steps63 : List Step := [⟨.polynomial 6, [61, 37, 59, 7, 45], ⟨129, true, (115523/1000000)⟩⟩, ⟨.polynomial 58, [8, 49, 0, 52, 44], ⟨149, true, (54743/500000)⟩⟩, ⟨.polynomial 40, [59, 54, 57, 34, 14], ⟨236, true, (78129/500000)⟩⟩, ⟨.polynomial 8, [33, 52, 63, 7, 28], ⟨17, true, (19001/125000)⟩⟩, ⟨.polynomial 48, [31, 53, 10, 8, 29], ⟨127, true, (336369/1000000)⟩⟩, ⟨.polynomial 48, [32, 54, 11, 9, 31], ⟨347, true, (41339/125000)⟩⟩, ⟨.polynomial 14, [11, 61, 55, 3, 10, 63, 31], ⟨126, true, (68009/250000)⟩⟩, ⟨.polynomial 41, [9, 4, 10, 64, 61, 0, 49], ⟨268, true, (138203/1000000)⟩⟩]
def state63 : List Endpoint := [⟨268, true, (138203/1000000)⟩, ⟨126, true, (68009/250000)⟩, ⟨347, true, (41339/125000)⟩, ⟨127, true, (336369/1000000)⟩, ⟨17, true, (19001/125000)⟩, ⟨236, true, (78129/500000)⟩, ⟨149, true, (54743/500000)⟩, ⟨129, true, (115523/1000000)⟩] ++ state62
theorem checked63 : replayWithCorners facts clauses state62 steps63 = some state63 := by
  decide +kernel

def kept64 : List Endpoint := [⟨268, true, (138203/1000000)⟩, ⟨126, true, (68009/250000)⟩, ⟨347, true, (41339/125000)⟩, ⟨127, true, (336369/1000000)⟩, ⟨17, true, (19001/125000)⟩, ⟨236, true, (78129/500000)⟩, ⟨149, true, (54743/500000)⟩, ⟨368, true, (151247/1000000)⟩, ⟨26, true, (6161/40000)⟩, ⟨148, true, (169971/500000)⟩, ⟨137, true, (337073/1000000)⟩, ⟨247, true, (2701/8000)⟩, ⟨124, true, (155019/200000)⟩, ⟨14, true, (33673/100000)⟩, ⟨24, true, (111653/250000)⟩, ⟨146, true, (412159/1000000)⟩, ⟨127, false, (219901/500000)⟩, ⟨346, true, (5327/20000)⟩, ⟨124, false, (13589936681/15625000000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked64 : references state63 [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 12, 14, 15, 16, 17, 30, 34, 40, 52, 56, 57, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69] = some kept64 := by decide +kernel

def steps64 : List Step := [⟨.polynomial 56, [14, 22, 13, 5, 30, 17, 18], ⟨36, true, (13673/100000)⟩⟩, ⟨.polynomial 15, [13, 22, 21, 6, 12, 23, 17], ⟨346, true, (16771/62500)⟩⟩, ⟨.polynomial 43, [10, 29, 2], ⟨28, true, (96307/250000)⟩⟩, ⟨.polynomial 44, [2, 30, 10], ⟨38, true, (380977/1000000)⟩⟩, ⟨.polynomial 20, [33, 8, 24], ⟨14, true, (42251/125000)⟩⟩, ⟨.polynomial 45, [10, 29, 26], ⟨237, true, (171129/500000)⟩⟩, ⟨.polynomial 66, [32, 7, 21], ⟨124, true, (155439/200000)⟩⟩, ⟨.polynomial 22, [5, 29, 22], ⟨134, true, (154699/200000)⟩⟩]
def state64 : List Endpoint := [⟨134, true, (154699/200000)⟩, ⟨124, true, (155439/200000)⟩, ⟨237, true, (171129/500000)⟩, ⟨14, true, (42251/125000)⟩, ⟨38, true, (380977/1000000)⟩, ⟨28, true, (96307/250000)⟩, ⟨346, true, (16771/62500)⟩, ⟨36, true, (13673/100000)⟩] ++ kept64
theorem checked64 : replayWithCorners facts clauses kept64 steps64 = some state64 := by
  decide +kernel

def factor0 : Polynomial := [(1,[1, 11]), (-1,[0, 1]), (1,[0, 10]), ((-96307/250000),[])]
def factor1 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor2 : Polynomial := [(1,[2, 11]), (-1,[0, 2]), (1,[0, 10]), ((-380977/1000000),[])]
def factor3 : Polynomial := [(1,[5]), (-1,[0]), ((-42251/125000),[])]
def factor4 : Polynomial := [(1,[5, 12]), (-1,[0, 12]), ((-93/1000),[])]
def factor5 : Polynomial := [(1,[13]), (-1,[1, 13]), (-1,[3, 12]), (1,[1, 3]), ((-347/500),[])]
def factor6 : Polynomial := [(1,[5]), (-1,[1, 5]), (1,[1, 3]), ((-155439/200000),[])]
def factor7 : Polynomial := [(-1,[11]), (1,[2, 11]), (1,[3, 10]), (-1,[2, 3]), ((-93/1000),[])]
def factor8 : Polynomial := [(1,[5]), (-1,[2, 5]), (1,[2, 3]), ((-154699/200000),[])]
def factor9 : Polynomial := [(-1,[11]), (-1,[5, 10]), (1,[5]), (1,[3, 10]), ((-169971/500000),[])]
def factor10 : Polynomial := [(1,[13]), (1,[5, 12]), (-1,[5]), (-1,[3, 12]), ((-54743/500000),[])]
def factor11 : Polynomial := [(1,[4, 13]), (1,[5, 12]), (-1,[4, 5]), (-1,[12]), ((-93/1000),[])]
def factor12 : Polynomial := [(1,[2, 7]), (-1,[1, 7]), ((-78129/500000),[])]
def factor13 : Polynomial := [(1,[2, 7]), (1,[5, 6]), (-1,[2, 5]), ((-93/1000),[])]
def factor14 : Polynomial := [(1,[7]), (-1,[2, 7]), (-1,[3, 6]), (1,[2, 3]), ((-16771/62500),[])]
def factor15 : Polynomial := [(1,[2, 9]), (-1,[1, 9]), ((-171129/500000),[])]
def factor16 : Polynomial := [(1,[2, 9]), (1,[5, 8]), (-1,[2, 5]), ((-337073/1000000),[])]
def factor17 : Polynomial := [(1,[9]), (-1,[2, 9]), (-1,[3, 8]), (1,[2, 3]), ((-41339/125000),[])]
def factor18 : Polynomial := [(-1,[9]), (-1,[5, 8]), (1,[5]), (1,[3, 8]), ((-93/1000),[])]
def factor19 : Polynomial := [(1,[9]), (-1,[0]), (-1,[3, 8]), (1,[0, 8]), ((-93/1000),[])]
def factor20 : Polynomial := [(1,[6, 11]), (-1,[0, 6]), (-1,[7, 10]), (1,[0, 10]), ((-93/1000),[])]
def factor21 : Polynomial := [(1,[9]), (-1,[1, 9]), (-1,[3, 8]), (1,[1, 3]), ((-2701/8000),[])]
def factor22 : Polynomial := [(1,[1, 7]), (1,[5, 6]), (-1,[1, 5]), ((-68009/250000),[])]
def factor23 : Polynomial := [(1,[1, 9]), (1,[5, 8]), (-1,[1, 5]), ((-336369/1000000),[])]
def factor24 : Polynomial := [(1,[5]),(-1,[3])]
def factor25 : Polynomial := [(1,[2]),(-1,[4])]
def factor26 : Polynomial := [(1,[4]), (-1,[12]), (-1,[4, 5]), (1,[5, 12]), ((-93/1000),[])]
def factor27 : Polynomial := [(1,[5, 12]), (-1,[0, 12]), ((-93/1000),[])]
def factor28 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor29 : Polynomial := [(1,[4]),(-1,[3])]
namespace CoordinateRelation30
def terms : SignedPoly := [(1,[(0,3,1)]),(-1,[(0,5,1)])]
end CoordinateRelation30
def factor30 : Polynomial := [(1,[2, 5]), (-1,[0, 2]), (-1,[4, 5]), (1,[0, 4])]
def factor31 : Polynomial := [(-1,[6, 11]), (1,[1, 11]), (1,[7, 10]), (-1,[1, 7]), ((-138203/1000000),[])]
def factor32 : Polynomial := [(1,[7]), (-1,[1, 7]), (-1,[3, 6]), (1,[1, 3]), ((-93/1000),[])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13, factor14, factor15, factor16, factor17, factor18, factor19, factor20, factor21, factor22, factor23, factor24, factor25, factor26, factor27, factor28, factor29, factor30, factor31, factor32]
theorem coordinateFactors_hold (p : UpperPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state64, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
  · have he := hb (⟨28, true, (96307/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,8) true hs (by decide) (by decide +kernel)
    change (((96307/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,8)) at he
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
  · have he := hb (⟨38, true, (380977/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,8) true hs (by decide) (by decide +kernel)
    change (((380977/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,8)) at he
    rw [← hsg] at he
    unfold factor2
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨14, true, (42251/125000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,1) true hs (by decide) (by decide +kernel)
    change (((42251/125000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,1)) at he
    rw [← hsg] at he
    unfold factor3
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨19, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,9)) at he
    rw [← hsg] at he
    unfold factor4
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨249, true, (347/500)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,9) true hs (by decide) (by decide +kernel)
    change (((347/500):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,9)) at he
    rw [← hsg] at he
    unfold factor5
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨124, true, (155439/200000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,1) true hs (by decide) (by decide +kernel)
    change (((155439/200000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,1)) at he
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
  · have he := hb (⟨134, true, (154699/200000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,1) true hs (by decide) (by decide +kernel)
    change (((154699/200000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,1)) at he
    rw [← hsg] at he
    unfold factor8
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨148, true, (169971/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,8) true hs (by decide) (by decide +kernel)
    change (((169971/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,8)) at he
    rw [← hsg] at he
    unfold factor9
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨149, true, (54743/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,9) false hs (by decide) (by decide +kernel)
    change (((54743/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,9)) at he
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
  · have he := hb (⟨236, true, (78129/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,6) true hs (by decide) (by decide +kernel)
    change (((78129/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,6)) at he
    rw [← hsg] at he
    unfold factor12
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨136, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,1,6) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,1,6)) at he
    rw [← hsg] at he
    unfold factor13
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨346, true, (16771/62500)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,6) true hs (by decide) (by decide +kernel)
    change (((16771/62500):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,6)) at he
    rw [← hsg] at he
    unfold factor14
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨237, true, (171129/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,7) true hs (by decide) (by decide +kernel)
    change (((171129/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,7)) at he
    rw [← hsg] at he
    unfold factor15
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨137, true, (337073/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,1,7) false hs (by decide) (by decide +kernel)
    change (((337073/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,1,7)) at he
    rw [← hsg] at he
    unfold factor16
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨347, true, (41339/125000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,7) true hs (by decide) (by decide +kernel)
    change (((41339/125000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,7)) at he
    rw [← hsg] at he
    unfold factor17
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨147, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,7)) at he
    rw [← hsg] at he
    unfold factor18
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨47, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,7)) at he
    rw [← hsg] at he
    unfold factor19
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨68, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,6,8) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,6,8)) at he
    rw [← hsg] at he
    unfold factor20
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨247, true, (2701/8000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,7) true hs (by decide) (by decide +kernel)
    change (((2701/8000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,7)) at he
    rw [← hsg] at he
    unfold factor21
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨126, true, (68009/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,1,6) false hs (by decide) (by decide +kernel)
    change (((68009/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,1,6)) at he
    rw [← hsg] at he
    unfold factor22
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨127, true, (336369/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,1,7) false hs (by decide) (by decide +kernel)
    change (((336369/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,1,7)) at he
    rw [← hsg] at he
    unfold factor23
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.1
    unfold factor24
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.2.2
    unfold factor25
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.projected_budgets.2.t7
    unfold factor26
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t8
    unfold factor27
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t1
    unfold factor28
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.contact_order
    unfold factor29
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have hr := signed_clause hs CoordinateRelation30.terms (by simpa [CoordinateRelation30.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.2.2) (by decide +kernel)
    have hrel := nonneg_of_index_clause (p := CoordinateRelation30.terms) hs (by decide +kernel) hr
    unfold factor30
    norm_num [CoordinateRelation30.terms,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]
  · have he := hb (⟨268, true, (138203/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,6,8) false hs (by decide) (by decide +kernel)
    change (((138203/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,6,8)) at he
    rw [← hsg] at he
    unfold factor31
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨246, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,6)) at he
    rw [← hsg] at he
    unfold factor32
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]

def terminalBox : Box := [((63637/200000),(32493/62500)), ((173517/1000000),(89519/250000)), ((743577/1000000),(202493/250000)), ((743577/1000000),(202493/250000)), ((743577/1000000),(202493/250000)), ((752121/1000000),(427077/500000)), ((448987/1000000),(579751/1000000)), ((34369/125000),(80331/200000)), ((442497/1000000),(549493/1000000)), ((316909/500000),(186691/250000)), ((957173/1000000),1), ((329653/1000000),(463687/1000000)), ((173517/1000000),(88347/250000)), ((114727/125000),1)]

def box0 : Box := [((52519/200000),(533817/1000000)), ((152651/1000000),(453531/1000000)), ((322769/500000),(855993/1000000)), ((322769/500000),(855993/1000000)), ((322769/500000),(855993/1000000)), ((355899/500000),(34873/40000)), ((170357/500000),(40673/62500)), ((88867/500000),(8953/20000)), ((89729/250000),(637591/1000000)), ((253483/500000),(19397/25000)), ((834121/1000000),1), ((145577/500000),(532991/1000000)), ((152651/1000000),(97551/250000)), ((79867/100000),1)]
def cutGroup0 : List Cut := [⟨0,0,true,(52519/200000)⟩, ⟨1,1,true,(152651/1000000)⟩, ⟨2,11,true,(145577/500000)⟩, ⟨3,0,false,(533817/1000000)⟩, ⟨4,12,true,(152651/1000000)⟩, ⟨5,12,false,(97551/250000)⟩, ⟨5,13,true,(79867/100000)⟩, ⟨6,5,true,(355899/500000)⟩]
theorem cutCheck0 : refineBox coordinateFactors Stage0.terminalBox cutGroup0 = some box0 := by
  decide +kernel

def box1 : Box := [((52519/200000),(533817/1000000)), ((152651/1000000),(453531/1000000)), ((322769/500000),(104419/125000)), ((359751/500000),(855993/1000000)), ((322769/500000),(855993/1000000)), ((355899/500000),(34711/40000)), ((170357/500000),(40673/62500)), ((114441/500000),(8953/20000)), ((89729/250000),(637591/1000000)), ((253483/500000),(19397/25000)), ((874749/1000000),1), ((145577/500000),(259017/500000)), ((152651/1000000),(97551/250000)), ((871839/1000000),1)]
def cutGroup1 : List Cut := [⟨7,2,false,(104419/125000)⟩, ⟨7,10,true,(874749/1000000)⟩, ⟨8,3,true,(359751/500000)⟩, ⟨9,11,false,(259017/500000)⟩, ⟨10,13,true,(41123/50000)⟩, ⟨11,5,false,(34711/40000)⟩, ⟨11,13,true,(871839/1000000)⟩, ⟨12,7,true,(114441/500000)⟩]
theorem cutCheck1 : refineBox coordinateFactors box0 cutGroup1 = some box1 := by
  decide +kernel

def box2 : Box := [((52519/200000),(533817/1000000)), ((152651/1000000),(39423/100000)), ((322769/500000),(104419/125000)), ((359751/500000),(855993/1000000)), ((322769/500000),(855993/1000000)), ((355899/500000),(34711/40000)), ((370213/1000000),(303989/500000)), ((114441/500000),(8953/20000)), ((199173/500000),(299121/500000)), ((268801/500000),(385041/500000)), ((874749/1000000),1), ((145577/500000),(259017/500000)), ((152651/1000000),(97551/250000)), ((871839/1000000),1)]
def cutGroup2 : List Cut := [⟨13,6,true,(370213/1000000)⟩, ⟨14,6,false,(303989/500000)⟩, ⟨15,1,false,(39423/100000)⟩, ⟨16,8,true,(199173/500000)⟩, ⟨16,9,true,(13273/25000)⟩, ⟨17,8,false,(299121/500000)⟩, ⟨18,9,false,(385041/500000)⟩, ⟨19,9,true,(268801/500000)⟩]
theorem cutCheck2 : refineBox coordinateFactors box1 cutGroup2 = some box2 := by
  decide +kernel

def box3 : Box := [((52519/200000),(533817/1000000)), ((152651/1000000),(39423/100000)), ((322769/500000),(104419/125000)), ((359751/500000),(855993/1000000)), ((322769/500000),(104419/125000)), ((359751/500000),(863777/1000000)), ((389621/1000000),(303989/500000)), ((114441/500000),(217487/500000)), ((404807/1000000),(7379/12500)), ((562237/1000000),(385041/500000)), ((874749/1000000),1), ((145577/500000),(259017/500000)), ((152651/1000000),(97551/250000)), ((871839/1000000),1)]
def cutGroup3 : List Cut := [⟨20,7,false,(217487/500000)⟩, ⟨21,8,false,(7379/12500)⟩, ⟨21,9,true,(562237/1000000)⟩, ⟨22,6,true,(389621/1000000)⟩, ⟨23,8,true,(404807/1000000)⟩, ⟨24,5,true,(359751/500000)⟩, ⟨25,4,false,(104419/125000)⟩, ⟨26,5,false,(863777/1000000)⟩]
theorem cutCheck3 : refineBox coordinateFactors box2 cutGroup3 = some box3 := by
  decide +kernel

def box4 : Box := [((149399/500000),(533817/1000000)), ((164607/1000000),(39423/100000)), ((359751/500000),(104419/125000)), ((359751/500000),(104419/125000)), ((359751/500000),(104419/125000)), ((359751/500000),(863777/1000000)), ((389621/1000000),(303989/500000)), ((114441/500000),(217487/500000)), ((404807/1000000),(7379/12500)), ((562237/1000000),(385041/500000)), ((874749/1000000),1), ((20087/62500),(259017/500000)), ((30939/200000),(97551/250000)), ((871839/1000000),1)]
def cutGroup4 : List Cut := [⟨27,12,true,(30939/200000)⟩, ⟨28,1,true,(30939/200000)⟩, ⟨29,3,false,(104419/125000)⟩, ⟨29,4,true,(359751/500000)⟩, ⟨30,2,true,(359751/500000)⟩, ⟨0,0,true,(149399/500000)⟩, ⟨1,1,true,(164607/1000000)⟩, ⟨2,11,true,(20087/62500)⟩]
theorem cutCheck4 : refineBox coordinateFactors box3 cutGroup4 = some box4 := by
  decide +kernel

def box5 : Box := [((149399/500000),(525769/1000000)), ((164607/1000000),(39423/100000)), ((359751/500000),(819053/1000000)), ((369149/500000),(104419/125000)), ((359751/500000),(104419/125000)), ((369673/500000),(863777/1000000)), ((389621/1000000),(303989/500000)), ((114441/500000),(217487/500000)), ((404807/1000000),(7379/12500)), ((562237/1000000),(385041/500000)), ((751/800),1), ((20087/62500),(503799/1000000)), ((164607/1000000),(361123/1000000)), ((871839/1000000),1)]
def cutGroup5 : List Cut := [⟨3,0,false,(525769/1000000)⟩, ⟨4,12,true,(164607/1000000)⟩, ⟨5,12,false,(361123/1000000)⟩, ⟨6,5,true,(369673/500000)⟩, ⟨7,2,false,(819053/1000000)⟩, ⟨7,10,true,(751/800)⟩, ⟨7,11,false,(503799/1000000)⟩, ⟨8,3,true,(369149/500000)⟩]
theorem cutCheck5 : refineBox coordinateFactors box4 cutGroup5 = some box5 := by
  decide +kernel

def box6 : Box := [((149399/500000),(525769/1000000)), ((164607/1000000),(37461/100000)), ((359751/500000),(819053/1000000)), ((369149/500000),(104419/125000)), ((359751/500000),(104419/125000)), ((369673/500000),(861349/1000000)), ((421989/1000000),(592049/1000000)), ((48771/200000),(217487/500000)), ((404807/1000000),(7379/12500)), ((562237/1000000),(385041/500000)), ((751/800),1), ((20087/62500),(7768/15625)), ((164607/1000000),(361123/1000000)), ((451019/500000),1)]
def cutGroup6 : List Cut := [⟨9,11,false,(7768/15625)⟩, ⟨11,5,false,(861349/1000000)⟩, ⟨11,13,true,(451019/500000)⟩, ⟨12,7,true,(238763/1000000)⟩, ⟨13,6,true,(421989/1000000)⟩, ⟨13,7,true,(48771/200000)⟩, ⟨14,6,false,(592049/1000000)⟩, ⟨15,1,false,(37461/100000)⟩]
theorem cutCheck6 : refineBox coordinateFactors box5 cutGroup6 = some box6 := by
  decide +kernel

def box7 : Box := [((149399/500000),(525769/1000000)), ((164607/1000000),(37461/100000)), ((359751/500000),(819053/1000000)), ((369149/500000),(104419/125000)), ((359751/500000),(819053/1000000)), ((369673/500000),(861349/1000000)), ((421989/1000000),(592049/1000000)), ((49067/200000),(420693/1000000)), ((421857/1000000),(141073/250000)), ((24049/40000),(378691/500000)), ((751/800),1), ((20087/62500),(7768/15625)), ((164607/1000000),(361123/1000000)), ((451019/500000),1)]
def cutGroup7 : List Cut := [⟨16,8,true,(421857/1000000)⟩, ⟨16,9,true,(24049/40000)⟩, ⟨17,8,false,(589967/1000000)⟩, ⟨18,9,false,(378691/500000)⟩, ⟨20,7,false,(420693/1000000)⟩, ⟨21,8,false,(141073/250000)⟩, ⟨31,7,true,(49067/200000)⟩, ⟨25,4,false,(819053/1000000)⟩]
theorem cutCheck7 : refineBox coordinateFactors box6 cutGroup7 = some box7 := by
  decide +kernel

def box8 : Box := [((63637/200000),(525769/1000000)), ((86157/500000),(37461/100000)), ((369149/500000),(819053/1000000)), ((369149/500000),(819053/1000000)), ((369149/500000),(819053/1000000)), ((369673/500000),(107237/125000)), ((421989/1000000),(592049/1000000)), ((49067/200000),(420693/1000000)), ((421857/1000000),(141073/250000)), ((24049/40000),(378691/500000)), ((751/800),1), ((20087/62500),(7768/15625)), ((166339/1000000),(361123/1000000)), ((451019/500000),1)]
def cutGroup8 : List Cut := [⟨26,5,false,(107237/125000)⟩, ⟨27,12,true,(166339/1000000)⟩, ⟨28,1,true,(166339/1000000)⟩, ⟨29,3,false,(819053/1000000)⟩, ⟨29,4,true,(369149/500000)⟩, ⟨30,2,true,(369149/500000)⟩, ⟨0,0,true,(63637/200000)⟩, ⟨1,1,true,(86157/500000)⟩]
theorem cutCheck8 : refineBox coordinateFactors box7 cutGroup8 = some box8 := by
  decide +kernel

def box9 : Box := [((63637/200000),(32493/62500)), ((86157/500000),(37461/100000)), ((369149/500000),(202493/250000)), ((369149/500000),(819053/1000000)), ((369149/500000),(819053/1000000)), ((752121/1000000),(107237/125000)), ((421989/1000000),(592049/1000000)), ((49067/200000),(420693/1000000)), ((421857/1000000),(141073/250000)), ((24049/40000),(378691/500000)), ((957173/1000000),1), ((329653/1000000),(463687/1000000)), ((86157/500000),(88347/250000)), ((451019/500000),1)]
def cutGroup9 : List Cut := [⟨2,11,true,(329653/1000000)⟩, ⟨3,0,false,(32493/62500)⟩, ⟨4,12,true,(86157/500000)⟩, ⟨5,12,false,(88347/250000)⟩, ⟨6,5,true,(752121/1000000)⟩, ⟨7,2,false,(202493/250000)⟩, ⟨7,10,true,(957173/1000000)⟩, ⟨7,11,false,(463687/1000000)⟩]
theorem cutCheck9 : refineBox coordinateFactors box8 cutGroup9 = some box9 := by
  decide +kernel

def box10 : Box := [((63637/200000),(32493/62500)), ((86157/500000),(89519/250000)), ((369149/500000),(202493/250000)), ((743577/1000000),(819053/1000000)), ((369149/500000),(819053/1000000)), ((752121/1000000),(428101/500000)), ((448987/1000000),(14499/25000)), ((34369/125000),(420693/1000000)), ((442497/1000000),(141073/250000)), ((24049/40000),(378691/500000)), ((957173/1000000),1), ((329653/1000000),(463687/1000000)), ((86157/500000),(88347/250000)), ((114727/125000),1)]
def cutGroup10 : List Cut := [⟨8,3,true,(743577/1000000)⟩, ⟨11,5,false,(428101/500000)⟩, ⟨11,13,true,(114727/125000)⟩, ⟨13,6,true,(448987/1000000)⟩, ⟨13,7,true,(34369/125000)⟩, ⟨14,6,false,(14499/25000)⟩, ⟨15,1,false,(89519/250000)⟩, ⟨16,8,true,(442497/1000000)⟩]
theorem cutCheck10 : refineBox coordinateFactors box9 cutGroup10 = some box10 := by
  decide +kernel

def box11 : Box := [((63637/200000),(32493/62500)), ((86157/500000),(89519/250000)), ((369149/500000),(202493/250000)), ((743577/1000000),(819053/1000000)), ((369149/500000),(202493/250000)), ((752121/1000000),(427077/500000)), ((448987/1000000),(579751/1000000)), ((34369/125000),(80331/200000)), ((442497/1000000),(549493/1000000)), ((316909/500000),(186691/250000)), ((957173/1000000),1), ((329653/1000000),(463687/1000000)), ((173517/1000000),(88347/250000)), ((114727/125000),1)]
def cutGroup11 : List Cut := [⟨16,9,true,(316909/500000)⟩, ⟨18,9,false,(186691/250000)⟩, ⟨20,7,false,(80331/200000)⟩, ⟨32,6,false,(579751/1000000)⟩, ⟨21,8,false,(549493/1000000)⟩, ⟨25,4,false,(202493/250000)⟩, ⟨26,5,false,(427077/500000)⟩, ⟨27,12,true,(173517/1000000)⟩]
theorem cutCheck11 : refineBox coordinateFactors box10 cutGroup11 = some box11 := by
  decide +kernel

def cutGroup12 : List Cut := [⟨28,1,true,(173517/1000000)⟩, ⟨29,3,false,(202493/250000)⟩, ⟨29,4,true,(743577/1000000)⟩, ⟨30,2,true,(743577/1000000)⟩]
theorem cutCheck12 : refineBox coordinateFactors box11 cutGroup12 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : UpperPlacement a h b c e f X) (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state64, e.Holds (areaVars W)) :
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
    (hc : Crossings V (X 0) (X 1) 1 5)
    (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
    (hEHP : OrientHolds true (Bracket.eval W (4,1,6)))
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds false (Bracket.eval W (0,5,7)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAEQ : OrientHolds true (Bracket.eval W (0,4,7)))
    (hAPR : OrientHolds true (Bracket.eval W (0,6,8)))
    (hBEP : OrientHolds true (Bracket.eval W (2,4,6))) : terminalBox.Holds (coords a h b c e f X) := by
  have hs := signs_hold p hc hbox hEHP hEHQ hAFP hAFQ hAEP hAEQ hAPR hBEP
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
  have hkept49 := retain_endpoints hstate48 retainChecked49
  have hstate49 := replayWithCorners_sound hs hx hr hkept49 checked49
  have hstate50 := replayWithCorners_sound hs hx hr hstate49 checked50
  have hstate51 := replayWithCorners_sound hs hx hr hstate50 checked51
  have hstate52 := replayWithCorners_sound hs hx hr hstate51 checked52
  have hstate53 := replayWithCorners_sound hs hx hr hstate52 checked53
  have hkept54 := retain_endpoints hstate53 retainChecked54
  have hstate54 := replayWithCorners_sound hs hx hr hkept54 checked54
  have hstate55 := replayWithCorners_sound hs hx hr hstate54 checked55
  have hstate56 := replayWithCorners_sound hs hx hr hstate55 checked56
  have hstate57 := replayWithCorners_sound hs hx hr hstate56 checked57
  have hkept58 := retain_endpoints hstate57 retainChecked58
  have hstate58 := replayWithCorners_sound hs hx hr hkept58 checked58
  have hstate59 := replayWithCorners_sound hs hx hr hstate58 checked59
  have hstate60 := replayWithCorners_sound hs hx hr hstate59 checked60
  have hkept61 := retain_endpoints hstate60 retainChecked61
  have hstate61 := replayWithCorners_sound hs hx hr hkept61 checked61
  have hstate62 := replayWithCorners_sound hs hx hr hstate61 checked62
  have hstate63 := replayWithCorners_sound hs hx hr hstate62 checked63
  have hkept64 := retain_endpoints hstate63 retainChecked64
  have hstate64 := replayWithCorners_sound hs hx hr hkept64 checked64
  exact coordinate_bounds p hbox hs hstate64


end Stage1

namespace Stage2

def facts : List SFact := [Bracket.fact (7,8,9) true, Bracket.fact (6,8,9) true, Bracket.fact (1,7,8) false, Bracket.fact (1,6,8) true, Bracket.fact (5,7,8) true, Bracket.fact (5,6,8) true, Bracket.fact (4,7,9) false, Bracket.fact (4,6,9) false, Bracket.fact (3,7,9) true, Bracket.fact (3,6,9) false, Bracket.fact (2,7,8) false, Bracket.fact (2,6,8) false, Bracket.fact (2,1,7) false, Bracket.fact (2,1,6) false, Bracket.fact (2,5,7) true, Bracket.fact (2,5,6) false, Bracket.fact (2,4,7) true, Bracket.fact (0,7,9) true, Bracket.fact (0,7,8) false, Bracket.fact (0,6,9) true, Bracket.fact (0,3,7) true, Bracket.fact (0,3,6) true, Bracket.fact (4,1,6) true, Bracket.fact (4,1,7) true, Bracket.fact (0,5,6) false, Bracket.fact (0,5,7) false, Bracket.fact (0,4,6) false, Bracket.fact (0,4,7) true, Bracket.fact (0,6,8) true, Bracket.fact (2,4,6) true] ++ base

theorem signs_hold (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 1 5)
    (hbox : Stage1.terminalBox.Holds (coords a h b c e f X))
    (hEHP : OrientHolds true (Bracket.eval W (4,1,6)))
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds false (Bracket.eval W (0,5,7)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAEQ : OrientHolds true (Bracket.eval W (0,4,7)))
    (hAPR : OrientHolds true (Bracket.eval W (0,6,8)))
    (hBEP : OrientHolds true (Bracket.eval W (2,4,6))) : AllHold (SFact.Holds W) facts := by
  have hP := p.upper_in_radial_octagon 0 p.upperP
  have hQ := p.upper_in_radial_octagon 1 p.upperQ
  let tb0 := Bracket.fact (4,1,6) true :: Bracket.fact (4,1,7) true :: Bracket.fact (0,5,6) false :: Bracket.fact (0,5,7) false :: Bracket.fact (0,4,6) false :: Bracket.fact (0,4,7) true :: Bracket.fact (0,6,8) true :: Bracket.fact (2,4,6) true :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,6) true hEHP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) true hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) false hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,7) false hAFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,6) false hAEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,7) true hAEQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,8) true hAPR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,4,6) true hBEP, base_holds p hc⟩⟩⟩⟩⟩⟩⟩⟩
  have hf0 : SFact.Holds W (Bracket.fact (0,3,6) true) := by
    apply Bracket.fact_intro (0,3,6) true
    have hl := p.domain.abs_clearance (a := 0) (b := 3) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 3 6 false
            [(-1,[2, 7]), (1,[0, 2]), (-1,[0, 6])] ((-2189478229/62500000000))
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
            [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((-157382303973/500000000000))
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
            [(-1,[6, 13]), (1,[0, 6]), (1,[7, 12]), (-1,[0, 12])] ((-199179934397/1000000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 7 8 true
            [(1,[8, 11]), (-1,[0, 8]), (-1,[9, 10]), (1,[0, 10])] ((-133919493787/1000000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 7 9 false
            [(-1,[8, 13]), (1,[0, 8]), (1,[9, 12]), (-1,[0, 12])] ((-11988336291/125000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb5 := (Bracket.fact (0,7,9) true) :: tb4
  have ht5 : AllHold (SFact.Holds W) tb5 :=
    List.forall_mem_cons.mpr ⟨hf4,ht4⟩
  have hf5 : SFact.Holds W (Bracket.fact (2,4,7) true) := by
    apply Bracket.fact_intro (2,4,7) true
    have hl := p.domain.abs_clearance (a := 2) (b := 4) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 4 7 false
            [(-1,[9]), (1,[1, 9]), (1,[3, 8]), (-1,[1, 3])] ((-109654884711/500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb6 := (Bracket.fact (2,4,7) true) :: tb5
  have ht6 : AllHold (SFact.Holds W) tb6 :=
    List.forall_mem_cons.mpr ⟨hf5,ht5⟩
  have hf6 : SFact.Holds W (Bracket.fact (2,5,6) false) := by
    apply Bracket.fact_intro (2,5,6) false
    have hl := p.domain.abs_clearance (a := 2) (b := 5) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 5 6 true
            [(1,[4, 7]), (-1,[1, 7]), (-1,[6]), (1,[1])] ((2264882197/25000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb7 := (Bracket.fact (2,5,6) false) :: tb6
  have ht7 : AllHold (SFact.Holds W) tb7 :=
    List.forall_mem_cons.mpr ⟨hf6,ht6⟩
  have hf7 : SFact.Holds W (Bracket.fact (2,5,7) true) := by
    apply Bracket.fact_intro (2,5,7) true
    have hl := p.domain.abs_clearance (a := 2) (b := 5) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 5 7 false
            [(-1,[4, 9]), (1,[1, 9]), (1,[8]), (-1,[1])] ((366542773/25000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb8 := (Bracket.fact (2,5,7) true) :: tb7
  have ht8 : AllHold (SFact.Holds W) tb8 :=
    List.forall_mem_cons.mpr ⟨hf7,ht7⟩
  have hf8 : SFact.Holds W (Bracket.fact (2,1,6) false) := by
    apply Bracket.fact_intro (2,1,6) false
    have hl := p.domain.abs_clearance (a := 2) (b := 1) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 1 6 true
            [(-1,[1, 7]), (-1,[5, 6]), (1,[1, 5])] ((-166829784583/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb9 := (Bracket.fact (2,1,6) false) :: tb8
  have ht9 : AllHold (SFact.Holds W) tb9 :=
    List.forall_mem_cons.mpr ⟨hf8,ht8⟩
  have hf9 : SFact.Holds W (Bracket.fact (2,1,7) false) := by
    apply Bracket.fact_intro (2,1,7) false
    have hl := p.domain.abs_clearance (a := 2) (b := 1) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 1 7 true
            [(-1,[1, 9]), (-1,[5, 8]), (1,[1, 5])] ((-290449821109/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb10 := (Bracket.fact (2,1,7) false) :: tb9
  have ht10 : AllHold (SFact.Holds W) tb10 :=
    List.forall_mem_cons.mpr ⟨hf9,ht9⟩
  have hf10 : SFact.Holds W (Bracket.fact (2,6,8) false) := by
    apply Bracket.fact_intro (2,6,8) false
    have hl := p.domain.abs_clearance (a := 2) (b := 6) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 6 8 true
            [(1,[6, 11]), (-1,[1, 11]), (-1,[7, 10]), (1,[1, 7])] ((-13551179877/500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb11 := (Bracket.fact (2,6,8) false) :: tb10
  have ht11 : AllHold (SFact.Holds W) tb11 :=
    List.forall_mem_cons.mpr ⟨hf10,ht10⟩
  have hf11 : SFact.Holds W (Bracket.fact (2,7,8) false) := by
    apply Bracket.fact_intro (2,7,8) false
    have hl := p.domain.abs_clearance (a := 2) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 7 8 true
            [(1,[8, 11]), (-1,[1, 11]), (-1,[9, 10]), (1,[1, 9])] ((-290960887867/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb12 := (Bracket.fact (2,7,8) false) :: tb11
  have ht12 : AllHold (SFact.Holds W) tb12 :=
    List.forall_mem_cons.mpr ⟨hf11,ht11⟩
  have hf12 : SFact.Holds W (Bracket.fact (3,6,9) false) := by
    apply Bracket.fact_intro (3,6,9) false
    have hl := p.domain.abs_clearance (a := 3) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 3 6 9 true
            [(1,[6, 13]), (-1,[2, 13]), (-1,[7, 12]), (1,[2, 7])] ((19651331321/250000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 3 7 9 false
            [(-1,[8, 13]), (1,[2, 13]), (1,[9, 12]), (-1,[2, 9])] ((4880240143/62500000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb14 := (Bracket.fact (3,7,9) true) :: tb13
  have ht14 : AllHold (SFact.Holds W) tb14 :=
    List.forall_mem_cons.mpr ⟨hf13,ht13⟩
  have hf14 : SFact.Holds W (Bracket.fact (4,6,9) false) := by
    apply Bracket.fact_intro (4,6,9) false
    have hl := p.domain.abs_clearance (a := 4) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 4 6 9 true
            [(1,[6, 13]), (-1,[3, 6]), (-1,[13]), (-1,[7, 12]), (1,[7]), (1,[3, 12])] ((-11772585351/40000000000))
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
            [(1,[8, 13]), (-1,[3, 8]), (-1,[13]), (-1,[9, 12]), (1,[9]), (1,[3, 12])] ((-18965471963/250000000000))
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
            [(-1,[6, 11]), (1,[6]), (1,[4, 11]), (1,[7, 10]), (-1,[4, 7]), (-1,[10])] ((-105773748759/500000000000))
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
            [(-1,[8, 11]), (1,[8]), (1,[4, 11]), (1,[9, 10]), (-1,[4, 9]), (-1,[10])] ((-39544992237/250000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb18 := (Bracket.fact (5,7,8) true) :: tb17
  have ht18 : AllHold (SFact.Holds W) tb18 :=
    List.forall_mem_cons.mpr ⟨hf17,ht17⟩
  have hf18 : SFact.Holds W (Bracket.fact (1,6,8) true) := by
    apply Bracket.fact_intro (1,6,8) true
    have hl := p.domain.abs_clearance (a := 1) (b := 6) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 1 6 8 false
            [(-1,[6, 11]), (1,[5, 6]), (1,[7, 10]), (-1,[5, 10])] ((-1810606943/20000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 1 7 8 true
            [(1,[8, 11]), (-1,[5, 8]), (-1,[9, 10]), (1,[5, 10])] ((47555523901/1000000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 6 8 9 false
            [(-1,[10, 13]), (1,[7, 10]), (1,[6, 13]), (1,[11, 12]), (-1,[6, 11]), (-1,[7, 12])] ((-82780428237/500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb21 := (Bracket.fact (6,8,9) true) :: tb20
  have ht21 : AllHold (SFact.Holds W) tb21 :=
    List.forall_mem_cons.mpr ⟨hf20,ht20⟩
  have hf21 : SFact.Holds W (Bracket.fact (7,8,9) true) := by
    apply Bracket.fact_intro (7,8,9) true
    have hl := p.domain.abs_clearance (a := 7) (b := 8) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 7 8 9 false
            [(-1,[10, 13]), (1,[9, 10]), (1,[8, 13]), (1,[11, 12]), (-1,[8, 11]), (-1,[9, 12])] ((10886155747/125000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb22 := (Bracket.fact (7,8,9) true) :: tb21
  have ht22 : AllHold (SFact.Holds W) tb22 :=
    List.forall_mem_cons.mpr ⟨hf21,ht21⟩
  exact ht22

def seeds : List Endpoint := [⟨345, false, (256423/1000000)⟩, ⟨245, false, (20129974769/50000000000)⟩, ⟨28, false, (510136171083/1000000000000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (4881011701/50000000000)⟩, ⟨456, true, (19681342481/125000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨58, true, (501340014353/1000000000000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨34, true, (39656044199/62500000000)⟩]
theorem seeds_hold (p : UpperPlacement a h b c e f X) (hbox : Stage1.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (3,4,5) true (256423/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 3 4 5 true
              [(1,[]), (-1,[2]), (-1,[3, 4]), (1,[2, 3])] ((256423/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,5) true (20129974769/50000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 4 5 true
              [(1,[]), (-1,[1]), (-1,[3, 4]), (1,[1, 3])] ((20129974769/50000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,8) true (510136171083/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 2 8 true
              [(1,[1, 11]), (-1,[0, 1]), (1,[0, 10])] ((510136171083/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cost_seed p.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (4,5,7) true (4881011701/50000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 4 5 7 false
              [(-1,[4, 9]), (1,[3, 4]), (1,[9]), (1,[8]), (-1,[]), (-1,[3, 8])] ((-4881011701/50000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (4,5,6) true (19681342481/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 4 5 6 false
              [(-1,[4, 7]), (1,[3, 4]), (1,[7]), (1,[6]), (-1,[]), (-1,[3, 6])] ((-19681342481/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,5,8) false (501340014353/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 5 8 true
              [(1,[4, 11]), (-1,[0, 4]), (-1,[10]), (1,[0, 10])] ((-501340014353/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,3,4) true (39656044199/62500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 3 4 false
              [(-1,[2, 3]), (1,[0, 2]), (-1,[0])] ((-39656044199/62500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    List.forall_mem_nil _⟩

namespace C0
def rel : Relation := Relation.fan (0,4,5) 7
def clause : Clause := [[(1,[45]), (-1,[47]), (-1,[457]), (-1,[57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C0

namespace C1
def rel : Relation := Relation.fan (2,4,5) 6
def clause : Clause := [[(1,[245]), (-1,[246]), (-1,[456]), (-1,[256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.plucker ⟨4,0,3,5,8⟩
def clause : Clause := [[(-1,[34, 458]), (-1,[45, 348]), (1,[48, 345])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.six 0 8 2 4 5 6
def clause : Clause := [[(-1,[245, 68]), (1,[456, 28]), (-1,[256, 48]), (-1,[246, 58])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.affine (2,4,5,6)
def clause : Clause := [[(1,[245]), (-1,[256]), (-1,[246]), (-1,[456])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C4

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause]
theorem clauses_hold (_p : UpperPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel true (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel true (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel false (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel true (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel true (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [12, 11, 4], ⟨45, true, (14181/50000)⟩⟩, ⟨.polynomial 1, [9, 8, 6], ⟨245, true, (6869/20000)⟩⟩, ⟨.polynomial 1, [3, 10, 9], ⟨456, false, (1083/5000)⟩⟩, ⟨.polynomial 2, [16, 6, 2, 9, 3], ⟨48, true, (41623/125000)⟩⟩, ⟨.polynomial 3, [1, 6, 11, 0, 12, 14, 13], ⟨245, false, (1769/5000)⟩⟩, ⟨.polynomial 3, [3, 14, 12, 1, 13, 15, 7], ⟨456, true, (214713/1000000)⟩⟩, ⟨.polynomial 4, [14, 13, 0], ⟨245, true, (400713/1000000)⟩⟩]
def state0 : List Endpoint := [⟨245, true, (400713/1000000)⟩, ⟨456, true, (214713/1000000)⟩, ⟨245, false, (1769/5000)⟩, ⟨48, true, (41623/125000)⟩, ⟨456, false, (1083/5000)⟩, ⟨245, true, (6869/20000)⟩, ⟨45, true, (14181/50000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

theorem excluded (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 1 5)
    (hbox : Stage1.terminalBox.Holds (coords a h b c e f X))
    (hEHP : OrientHolds true (Bracket.eval W (4,1,6)))
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds false (Bracket.eval W (0,5,7)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAEQ : OrientHolds true (Bracket.eval W (0,4,7)))
    (hAPR : OrientHolds true (Bracket.eval W (0,6,8)))
    (hBEP : OrientHolds true (Bracket.eval W (2,4,6))) : False := by
  have hs := signs_hold p hc hbox hEHP hEHQ hAFP hAFQ hAEP hAEQ hAPR hBEP
  have hx := p.domain.area_vars
  have hr := clauses_hold p hs
  have hb := seeds_hold p hbox hs
  have hstate0 := replayWithCorners_sound hs hx hr hb checked0
  exact false_of_endpoints (index := areaIndex (2,4,5))
    (l := 0) (u := 2) (low := (400713/1000000)) (high := (1769/5000))
    hstate0 (by decide +kernel) (by decide +kernel) (by norm_num)


end Stage2

theorem excluded (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 1 5)
    (hEHP : OrientHolds true (Bracket.eval W (4,1,6)))
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds false (Bracket.eval W (0,5,7)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAEQ : OrientHolds true (Bracket.eval W (0,4,7)))
    (hAPR : OrientHolds true (Bracket.eval W (0,6,8)))
    (hBEP : OrientHolds true (Bracket.eval W (2,4,6))) : False := by
  have hbox := BoundsRppmmm.bounds_hold p hc  hEHP hEHQ hAFP hAFQ hAEP
  have hbox := Stage0.phaseOne_box p hc hbox hEHP hEHQ hAFP hAFQ hAEP hAEQ hAPR hBEP
  have hbox := Stage1.phaseOne_box p hc hbox hEHP hEHQ hAFP hAFQ hAEP hAEQ hAPR hBEP
  exact Stage2.excluded p hc hbox hEHP hEHQ hAFP hAFQ hAEP hAEQ hAPR hBEP

end Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.BC_FS.Rppmmmppp
