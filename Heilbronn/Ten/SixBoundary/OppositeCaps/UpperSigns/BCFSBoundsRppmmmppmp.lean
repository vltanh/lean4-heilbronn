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
public import Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.BCFSBoundsRppmmmppm

/-! The scalar contradiction of the BC/FS route BoundsRppmmmppmp. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.BC_FS.BoundsRppmmmppmp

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

def facts : List SFact := [Bracket.fact (1,8,7) true, Bracket.fact (7,9,4) false, Bracket.fact (7,8,2) false, Bracket.fact (7,8,0) false, Bracket.fact (5,6,2) false, Bracket.fact (7,8,5) true, Bracket.fact (6,9,8) false, Bracket.fact (1,6,8) true, Bracket.fact (6,0,3) true, Bracket.fact (7,0,9) false, Bracket.fact (2,7,4) false, Bracket.fact (5,6,8) true, Bracket.fact (4,6,9) false, Bracket.fact (2,1,7) false, Bracket.fact (2,1,6) false, Bracket.fact (0,6,9) true, Bracket.fact (0,3,7) true, Bracket.fact (4,1,6) true, Bracket.fact (4,1,7) true, Bracket.fact (0,5,6) false, Bracket.fact (0,5,7) false, Bracket.fact (0,4,6) false, Bracket.fact (0,4,7) true, Bracket.fact (0,6,8) true, Bracket.fact (2,4,6) false, Bracket.fact (2,5,7) true] ++ base

theorem signs_hold (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 1 5)
    (hbox : BoundsRppmmmppm.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hEHP : OrientHolds true (Bracket.eval W (4,1,6)))
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds false (Bracket.eval W (0,5,7)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAEQ : OrientHolds true (Bracket.eval W (0,4,7)))
    (hAPR : OrientHolds true (Bracket.eval W (0,6,8)))
    (hBEP : OrientHolds false (Bracket.eval W (2,4,6)))
    (hBFQ : OrientHolds true (Bracket.eval W (2,5,7))) : AllHold (SFact.Holds W) facts := by
  have hP := p.upper_in_radial_octagon 0 p.upperP
  have hQ := p.upper_in_radial_octagon 1 p.upperQ
  let tb0 := Bracket.fact (4,1,6) true :: Bracket.fact (4,1,7) true :: Bracket.fact (0,5,6) false :: Bracket.fact (0,5,7) false :: Bracket.fact (0,4,6) false :: Bracket.fact (0,4,7) true :: Bracket.fact (0,6,8) true :: Bracket.fact (2,4,6) false :: Bracket.fact (2,5,7) true :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,6) true hEHP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) true hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) false hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,7) false hAFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,6) false hAEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,7) true hAEQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,8) true hAPR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,4,6) false hBEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,5,7) true hBFQ, base_holds p hc⟩⟩⟩⟩⟩⟩⟩⟩⟩
  have hf0 : SFact.Holds W (Bracket.fact (0,3,7) true) := by
    apply Bracket.fact_intro (0,3,7) true
    have hl := p.domain.abs_clearance (a := 0) (b := 3) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmppm.Stage1.terminalBox 0 3 7 false
            [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((-17189491307/1255000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmppm.Stage1.terminalBox 0 6 9 false
            [(-1,[6, 13]), (1,[0, 6]), (1,[7, 12]), (-1,[0, 12])] ((-1327590670637/31375000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb2 := (Bracket.fact (0,6,9) true) :: tb1
  have ht2 : AllHold (SFact.Holds W) tb2 :=
    List.forall_mem_cons.mpr ⟨hf1,ht1⟩
  have hf2 : SFact.Holds W (Bracket.fact (2,1,6) false) := by
    apply Bracket.fact_intro (2,1,6) false
    have hl := p.domain.abs_clearance (a := 2) (b := 1) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmppm.Stage1.terminalBox 2 1 6 true
            [(-1,[1, 7]), (-1,[5, 6]), (1,[1, 5])] ((2765039635729/125500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb3 := (Bracket.fact (2,1,6) false) :: tb2
  have ht3 : AllHold (SFact.Holds W) tb3 :=
    List.forall_mem_cons.mpr ⟨hf2,ht2⟩
  have hf3 : SFact.Holds W (Bracket.fact (2,1,7) false) := by
    apply Bracket.fact_intro (2,1,7) false
    have hl := p.domain.abs_clearance (a := 2) (b := 1) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmppm.Stage1.terminalBox 2 1 7 true
            [(-1,[1, 9]), (-1,[5, 8]), (1,[1, 5])] ((556456347221/125500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb4 := (Bracket.fact (2,1,7) false) :: tb3
  have ht4 : AllHold (SFact.Holds W) tb4 :=
    List.forall_mem_cons.mpr ⟨hf3,ht3⟩
  have hf4 : SFact.Holds W (Bracket.fact (4,6,9) false) := by
    apply Bracket.fact_intro (4,6,9) false
    have hl := p.domain.abs_clearance (a := 4) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmppm.Stage1.terminalBox 4 6 9 true
            [(1,[6, 13]), (-1,[3, 6]), (-1,[13]), (-1,[7, 12]), (1,[7]), (1,[3, 12])] ((-1648422463/20000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb5 := (Bracket.fact (4,6,9) false) :: tb4
  have ht5 : AllHold (SFact.Holds W) tb5 :=
    List.forall_mem_cons.mpr ⟨hf4,ht4⟩
  have hf5 : SFact.Holds W (Bracket.fact (5,6,8) true) := by
    apply Bracket.fact_intro (5,6,8) true
    have hl := p.domain.abs_clearance (a := 5) (b := 6) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmppm.Stage1.terminalBox 5 6 8 false
            [(-1,[6, 11]), (1,[6]), (1,[4, 11]), (1,[7, 10]), (-1,[4, 7]), (-1,[10])] ((10193451804749/125500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb6 := (Bracket.fact (5,6,8) true) :: tb5
  have ht6 : AllHold (SFact.Holds W) tb6 :=
    List.forall_mem_cons.mpr ⟨hf5,ht5⟩
  let tb14 := (Bracket.fact (7,8,0) false) :: (Bracket.fact (5,6,2) false) :: (Bracket.fact (7,8,5) true) :: (Bracket.fact (6,9,8) false) :: (Bracket.fact (1,6,8) true) :: (Bracket.fact (6,0,3) true) :: (Bracket.fact (7,0,9) false) :: (Bracket.fact (2,7,4) false) :: tb6
  have ht14 : AllHold (SFact.Holds W) tb14 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨4, .hull 5, .central true, .hull 4, false, false⟩, ⟨6, .central true, .hull 2, .hull 3, false, false⟩, ⟨2, .hull 6, .central false, .hull 5, false, true⟩, ⟨3, .central false, .hull 4, .hull 5, false, true⟩, ⟨3, .central false, .hull 3, .hull 5, false, false⟩, ⟨5, .hull 6, .central true, .hull 5, false, true⟩, ⟨1, .hull 4, .central false, .hull 3, false, false⟩, ⟨0, .central true, .hull 3, .hull 4, false, false⟩]) ht6 (by rfl)
  let tb16 := (Bracket.fact (7,9,4) false) :: (Bracket.fact (7,8,2) false) :: tb14
  have ht16 : AllHold (SFact.Holds W) tb16 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨1, .central true, .hull 2, .hull 3, false, false⟩, ⟨4, .central true, .hull 2, .hull 3, false, false⟩]) ht14 (by rfl)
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

def seeds : List Endpoint := [⟨158, false, (26005028599/31500500000)⟩, ⟨149, false, (231979/500000)⟩, ⟨137, false, (19114418807767/31375000000000)⟩, ⟨135, false, (220/251)⟩, ⟨349, false, (26005013037/31500500000)⟩, ⟨134, false, (220/251)⟩, ⟨125, false, (52059629949/63001000000)⟩, ⟨124, false, (220/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (41123572586767/62750000000000)⟩, ⟨38, false, (34863627/62750000)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (13160916007/15750250000)⟩, ⟨25, false, (69/100)⟩, ⟨679, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨148, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨137, true, (279/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (31/251)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (268021/500000)⟩, ⟨245, true, (10941370051/63001000000)⟩, ⟨237, true, (279/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨235, true, (279/1000)⟩, ⟨234, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨14, true, (279/1000)⟩, ⟨45, true, (279/1000)⟩, ⟨37, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨34, true, (21626427413233/62750000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : UpperPlacement a h b c e f X) (hbox : BoundsRppmmmppm.Stage1.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (5,1,8) true (26005028599/31500500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmppm.Stage1.terminalBox 5 1 8 true
              [(-1,[4, 11]), (-1,[5, 10]), (1,[4, 5]), (1,[10])] ((26005028599/31500500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,1,9) false (231979/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmppm.Stage1.terminalBox 4 1 9 false
              [(1,[13]), (1,[5, 12]), (-1,[5]), (-1,[3, 12])] ((231979/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,1,7) false (19114418807767/31375000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmppm.Stage1.terminalBox 3 1 7 false
              [(1,[2, 9]), (1,[5, 8]), (-1,[2, 5])] ((19114418807767/31375000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,1) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmppm.Stage1.terminalBox 3 5 1 true
              [(1,[4, 5]), (-1,[2, 5]), (1,[2])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,9) true (26005013037/31500500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmppm.Stage1.terminalBox 3 4 9 true
              [(1,[13]), (-1,[2, 13]), (-1,[3, 12]), (1,[2, 3])] ((26005013037/31500500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,1) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmppm.Stage1.terminalBox 3 4 1 true
              [(1,[5]), (-1,[2, 5]), (1,[2, 3])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,1) true (52059629949/63001000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmppm.Stage1.terminalBox 2 5 1 true
              [(1,[4, 5]), (-1,[1, 5]), (1,[1])] ((52059629949/63001000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,1) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmppm.Stage1.terminalBox 2 4 1 true
              [(1,[5]), (-1,[1, 5]), (1,[1, 3])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,4) true (41580/63001) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmppm.Stage1.terminalBox 2 3 4 true
              [(1,[2, 3]), (-1,[1, 3])] ((41580/63001))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,1) true (41580/63001) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmppm.Stage1.terminalBox 0 5 1 true
              [(1,[4, 5]), (-1,[0, 4])] ((41580/63001))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,1) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmppm.Stage1.terminalBox 0 4 1 true
              [(1,[5]), (-1,[0])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,5) true (41123572586767/62750000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmppm.Stage1.terminalBox 0 4 5 true
              [(1,[]), (-1,[0]), (-1,[3, 4]), (1,[0, 4])] ((41123572586767/62750000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,8) true (34863627/62750000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmppm.Stage1.terminalBox 0 3 8 true
              [(1,[2, 11]), (-1,[0, 2]), (1,[0, 10])] ((34863627/62750000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,5) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmppm.Stage1.terminalBox 0 3 5 true
              [(1,[2]), (-1,[0, 2]), (1,[0, 4])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,4) true (13160916007/15750250000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmppm.Stage1.terminalBox 0 3 4 true
              [(1,[2, 3]), (-1,[0, 2]), (1,[0])] ((13160916007/15750250000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,5) true (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.2.2.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cost_seed p.domain hs (6,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (4,5,1) true (31/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmppm.Stage1.terminalBox 4 5 1 false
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
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmppm.Stage1.terminalBox 3 4 5 false
              [(-1,[]), (1,[2]), (1,[3, 4]), (-1,[2, 3])] ((-31/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,4,1) true (268021/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmppm.Stage1.terminalBox 2 4 1 false
              [(-1,[5]), (1,[1, 5]), (-1,[1, 3])] ((-268021/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (2,4,5) true (10941370051/63001000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmppm.Stage1.terminalBox 2 4 5 false
              [(-1,[]), (1,[1]), (1,[3, 4]), (-1,[1, 3])] ((-10941370051/63001000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,3,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,5) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,4) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,5) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,3,4) true (21626427413233/62750000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmppm.Stage1.terminalBox 0 3 4 false
              [(-1,[2, 3]), (1,[0, 2]), (-1,[0])] ((-21626427413233/62750000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def rel : Relation := Relation.fan (3,4,1) 7
def clause : Clause := [[(1,[134]), (-1,[347]), (-1,[147]), (-1,[137])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C0

namespace C1
def rel : Relation := Relation.plucker ⟨0,2,3,5,1⟩
def clause : Clause := [[(-1,[23, 15]), (1,[25, 13]), (-1,[12, 35])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.plucker ⟨3,0,2,4,1⟩
def clause : Clause := [[(-1,[23, 134]), (1,[34, 123]), (-1,[13, 234])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.plucker ⟨3,4,5,1,7⟩
def clause : Clause := [[(-1,[345, 137]), (-1,[134, 357]), (1,[347, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨3,4,1,6,7⟩
def clause : Clause := [[(-1,[134, 367]), (1,[346, 137]), (-1,[347, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨5,0,2,3,7⟩
def clause : Clause := [[(1,[25, 357]), (-1,[35, 257]), (-1,[57, 235])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨1,0,2,3,4⟩
def clause : Clause := [[(-1,[12, 134]), (1,[13, 124]), (-1,[14, 123])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨1,2,3,4,7⟩
def clause : Clause := [[(-1,[123, 147]), (-1,[124, 137]), (1,[127, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨1,3,4,5,7⟩
def clause : Clause := [[(1,[134, 157]), (-1,[135, 147]), (-1,[137, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨7,0,3,4,1⟩
def clause : Clause := [[(-1,[37, 147]), (-1,[47, 137]), (1,[17, 347])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.six 0 2 3 5 1 7
def clause : Clause := [[(1,[135, 27]), (-1,[157, 23]), (-1,[137, 25]), (-1,[357, 12])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.six 0 3 2 4 5 7
def clause : Clause := [[(-1,[245, 37]), (-1,[457, 23]), (-1,[257, 34]), (1,[247, 35])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.six 2 4 3 1 6 7
def clause : Clause := [[(-1,[136, 247]), (1,[167, 234]), (-1,[367, 124]), (-1,[137, 246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.six 2 6 0 3 4 5
def clause : Clause := [[(1,[34, 256]), (-1,[345, 26]), (-1,[45, 236]), (-1,[35, 246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.six 2 7 0 3 4 5
def clause : Clause := [[(-1,[34, 257]), (-1,[345, 27]), (-1,[45, 237]), (1,[35, 247])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.six 4 1 2 3 5 7
def clause : Clause := [[(-1,[235, 147]), (1,[357, 124]), (-1,[257, 134]), (-1,[237, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.affine (0,2,5,7)
def clause : Clause := [[(1,[25]), (-1,[57]), (-1,[27]), (-1,[257])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.affine (0,4,1,7)
def clause : Clause := [[(1,[14]), (-1,[17]), (-1,[47]), (-1,[147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.affine (2,3,4,6)
def clause : Clause := [[(1,[234]), (-1,[246]), (-1,[236]), (-1,[346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.affine (3,1,6,7)
def clause : Clause := [[(-1,[136]), (-1,[367]), (1,[137]), (-1,[167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.affine (5,1,6,7)
def clause : Clause := [[(1,[156]), (-1,[567]), (-1,[157]), (-1,[167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def terms : SignedPoly := [(1,[(2,3,1)]),(-1,[(2,3,4)])]
def clause : Clause := [(terms.index facts).getD []]
end C21

namespace C22
def rel : Relation := Relation.fan (0,2,5) 7
def clause : Clause := [[(1,[25]), (-1,[27]), (-1,[257]), (-1,[57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.fan (0,3,7) 6
def clause : Clause := [[(1,[37]), (-1,[36]), (-1,[367]), (-1,[67])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.fan (0,4,1) 7
def clause : Clause := [[(1,[14]), (-1,[47]), (-1,[147]), (-1,[17])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.fan (2,3,4) 6
def clause : Clause := [[(1,[234]), (-1,[236]), (-1,[346]), (-1,[246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.fan (2,3,7) 6
def clause : Clause := [[(1,[237]), (-1,[236]), (-1,[367]), (-1,[267])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.fan (3,1,7) 6
def clause : Clause := [[(1,[137]), (-1,[136]), (-1,[167]), (-1,[367])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.fan (4,1,6) 7
def clause : Clause := [[(1,[146]), (-1,[147]), (-1,[167]), (-1,[467])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.fan (4,1,8) 7
def clause : Clause := [[(1,[148]), (-1,[147]), (-1,[178]), (-1,[478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.fan (5,6,9) 7
def clause : Clause := [[(1,[569]), (-1,[567]), (-1,[679]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.plucker ⟨3,2,1,6,7⟩
def clause : Clause := [[(-1,[123, 367]), (1,[236, 137]), (-1,[237, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.plucker ⟨3,5,1,6,7⟩
def clause : Clause := [[(-1,[135, 367]), (1,[356, 137]), (-1,[357, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.plucker ⟨1,0,3,4,7⟩
def clause : Clause := [[(-1,[13, 147]), (-1,[14, 137]), (1,[17, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.plucker ⟨1,2,3,4,6⟩
def clause : Clause := [[(-1,[123, 146]), (-1,[124, 136]), (1,[126, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.six 3 1 0 2 5 7
def clause : Clause := [[(-1,[25, 137]), (-1,[257, 13]), (-1,[57, 123]), (1,[27, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.six 3 1 2 4 5 6
def clause : Clause := [[(-1,[245, 136]), (-1,[456, 123]), (1,[256, 134]), (-1,[246, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.six 3 1 2 4 5 7
def clause : Clause := [[(-1,[245, 137]), (-1,[457, 123]), (-1,[257, 134]), (1,[247, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C37

namespace C38
def rel : Relation := Relation.six 3 1 2 4 6 7
def clause : Clause := [[(-1,[246, 137]), (-1,[467, 123]), (1,[267, 134]), (-1,[247, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C38

namespace C39
def rel : Relation := Relation.six 5 7 2 3 4 1
def clause : Clause := [[(-1,[234, 157]), (-1,[134, 257]), (1,[124, 357]), (-1,[123, 457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C39

namespace C40
def rel : Relation := Relation.affine (2,3,6,7)
def clause : Clause := [[(-1,[236]), (-1,[267]), (1,[237]), (-1,[367])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C40

namespace C41
def rel : Relation := Relation.affine (3,5,1,6)
def clause : Clause := [[(1,[135]), (-1,[136]), (-1,[356]), (-1,[156])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C41

namespace C42
def rel : Relation := Relation.fan (2,3,5) 6
def clause : Clause := [[(1,[235]), (-1,[236]), (-1,[356]), (-1,[256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C42

namespace C43
def rel : Relation := Relation.fan (3,5,1) 6
def clause : Clause := [[(1,[135]), (-1,[356]), (-1,[156]), (-1,[136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C43

namespace C44
def rel : Relation := Relation.plucker ⟨3,0,5,1,6⟩
def clause : Clause := [[(-1,[35, 136]), (-1,[13, 356]), (1,[36, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C44

namespace C45
def rel : Relation := Relation.plucker ⟨5,0,2,3,4⟩
def clause : Clause := [[(-1,[25, 345]), (1,[35, 245]), (-1,[45, 235])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C45

namespace C46
def rel : Relation := Relation.affine (0,3,6,7)
def clause : Clause := [[(-1,[36]), (-1,[67]), (1,[37]), (-1,[367])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C46

namespace C47
def rel : Relation := Relation.plucker ⟨1,0,3,5,9⟩
def clause : Clause := [[(-1,[13, 159]), (1,[15, 139]), (-1,[19, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C47

namespace C48
def rel : Relation := Relation.fan (2,5,1) 7
def clause : Clause := [[(1,[125]), (-1,[257]), (-1,[157]), (-1,[127])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C48

namespace C49
def rel : Relation := Relation.six 7 9 2 5 1 6
def clause : Clause := [[(-1,[125, 679]), (1,[156, 279]), (-1,[126, 579]), (-1,[256, 179])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C49

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause]
theorem clauses_hold (p : UpperPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel true (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel false (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel false (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel true (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel true (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel false (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel false (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel true (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel false (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel false (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel true (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel false (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel true (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel true (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel true (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel false (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel true (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel true (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel true (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel true (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel true (by decide) (by decide +kernel)),
    signed_clause hs C21.terms (by simpa [C21.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.1) (by decide +kernel),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel true (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel true (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel true (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel true (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel true (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel false (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel true (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel true (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel false (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel false (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel true (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel true (by decide) (by decide +kernel)),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel true (by decide) (by decide +kernel)),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel true (by decide) (by decide +kernel)),
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel true (by decide) (by decide +kernel)),
    (by rw [← C37.index_eq]; exact equation_clause hs C37.rel true (by decide) (by decide +kernel)),
    (by rw [← C38.index_eq]; exact equation_clause hs C38.rel false (by decide) (by decide +kernel)),
    (by rw [← C39.index_eq]; exact equation_clause hs C39.rel true (by decide) (by decide +kernel)),
    (by rw [← C40.index_eq]; exact equation_clause hs C40.rel false (by decide) (by decide +kernel)),
    (by rw [← C41.index_eq]; exact equation_clause hs C41.rel true (by decide) (by decide +kernel)),
    (by rw [← C42.index_eq]; exact equation_clause hs C42.rel true (by decide) (by decide +kernel)),
    (by rw [← C43.index_eq]; exact equation_clause hs C43.rel true (by decide) (by decide +kernel)),
    (by rw [← C44.index_eq]; exact equation_clause hs C44.rel false (by decide) (by decide +kernel)),
    (by rw [← C45.index_eq]; exact equation_clause hs C45.rel false (by decide) (by decide +kernel)),
    (by rw [← C46.index_eq]; exact equation_clause hs C46.rel false (by decide) (by decide +kernel)),
    (by rw [← C47.index_eq]; exact equation_clause hs C47.rel false (by decide) (by decide +kernel)),
    (by rw [← C48.index_eq]; exact equation_clause hs C48.rel true (by decide) (by decide +kernel)),
    (by rw [← C49.index_eq]; exact equation_clause hs C49.rel false (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [5, 31, 24], ⟨347, false, (100899/200000)⟩⟩, ⟨.polynomial 1, [62, 51, 60, 57, 16], ⟨13, true, (106073/1000000)⟩⟩, ⟨.polynomial 2, [63, 38, 0, 47, 16], ⟨123, true, (112657/1000000)⟩⟩, ⟨.polynomial 3, [40, 34, 39, 36, 6], ⟨347, true, (2259/20000)⟩⟩, ⟨.polynomial 4, [40, 34, 0, 36, 6], ⟨346, true, (123183/1000000)⟩⟩, ⟨.polynomial 5, [61, 43, 54, 49, 20], ⟨357, true, (131143/1000000)⟩⟩, ⟨.polynomial 6, [65, 42, 58, 3, 13], ⟨13, true, (13687/125000)⟩⟩, ⟨.polynomial 7, [4, 31, 47, 38, 12], ⟨127, true, (91291/500000)⟩⟩]
def state0 : List Endpoint := [⟨127, true, (91291/500000)⟩, ⟨13, true, (13687/125000)⟩, ⟨357, true, (131143/1000000)⟩, ⟨346, true, (123183/1000000)⟩, ⟨347, true, (2259/20000)⟩, ⟨123, true, (112657/1000000)⟩, ⟨13, true, (106073/1000000)⟩, ⟨347, false, (100899/200000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [42, 32, 39, 36, 13], ⟨157, true, (2259/20000)⟩⟩, ⟨.polynomial 9, [63, 33, 60, 40, 8], ⟨17, true, (102863/1000000)⟩⟩, ⟨.polynomial 10, [1, 71, 41, 70, 4, 69, 13], ⟨27, true, (28677/250000)⟩⟩, ⟨.polynomial 11, [52, 65, 38, 72, 49, 68, 24], ⟨247, true, (101717/1000000)⟩⟩, ⟨.polynomial 12, [44, 0, 42, 52, 43, 51, 20], ⟨167, true, (129181/1000000)⟩⟩, ⟨.polynomial 13, [50, 71, 66, 56, 69, 52, 27], ⟨256, true, (61019/500000)⟩⟩, ⟨.polynomial 14, [71, 52, 51, 3, 67, 56, 27], ⟨247, true, (141541/1000000)⟩⟩, ⟨.polynomial 15, [59, 39, 53, 51, 57, 43, 22], ⟨357, true, (142553/1000000)⟩⟩]
def state1 : List Endpoint := [⟨357, true, (142553/1000000)⟩, ⟨247, true, (141541/1000000)⟩, ⟨256, true, (61019/500000)⟩, ⟨167, true, (129181/1000000)⟩, ⟨247, true, (101717/1000000)⟩, ⟨27, true, (28677/250000)⟩, ⟨17, true, (102863/1000000)⟩, ⟨157, true, (2259/20000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 16, [5, 65, 54], ⟨25, true, (75177/250000)⟩⟩, ⟨.polynomial 17, [68, 7, 41], ⟨14, true, (288863/1000000)⟩⟩, ⟨.polynomial 18, [61, 57, 13], ⟨234, true, (309183/1000000)⟩⟩, ⟨.polynomial 19, [51, 49, 6], ⟨137, true, (315181/1000000)⟩⟩, ⟨.polynomial 20, [11, 40, 7], ⟨156, true, (335131/1000000)⟩⟩, ⟨.polynomial 21, [2], ⟨123, true, (309183/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 0,3, true⟩, [37, 60, 71, 11, 83, 35], ⟨37, false, (627687/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 3,5, false⟩, [0, 53, 70, 78, 79, 7], ⟨356, true, (61973/500000)⟩⟩]
def state2 : List Endpoint := [⟨356, true, (61973/500000)⟩, ⟨37, false, (627687/1000000)⟩, ⟨123, true, (309183/1000000)⟩, ⟨156, true, (335131/1000000)⟩, ⟨137, true, (315181/1000000)⟩, ⟨234, true, (309183/1000000)⟩, ⟨14, true, (288863/1000000)⟩, ⟨25, true, (75177/250000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.barycentric ⟨(0,3,8), 6, 4,5, false⟩, [36, 53, 70, 79, 77, 61, 50], ⟨456, true, (3231/25000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,1, false⟩, [37, 54, 71, 80, 7, 61, 48], ⟨146, true, (87529/250000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 1,7, true⟩, [38, 55, 72, 81, 16, 6, 43], ⟨167, true, (131841/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 2,6, false⟩, [38, 54, 76, 78, 85, 66, 13], ⟨267, true, (607/6250)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,5, true⟩, [36, 23, 67, 71, 11, 84, 81], ⟨56, true, (341529/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,1, true⟩, [37, 24, 68, 72, 88, 22, 11], ⟨16, true, (122923/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,7, false⟩, [38, 25, 69, 73, 68, 14, 57], ⟨567, true, (49991/500000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 3,4, false⟩, [37, 22, 23, 69, 12, 68, 67], ⟨347, true, (53273/250000)⟩⟩]
def state3 : List Endpoint := [⟨347, true, (53273/250000)⟩, ⟨567, true, (49991/500000)⟩, ⟨16, true, (122923/1000000)⟩, ⟨56, true, (341529/1000000)⟩, ⟨267, true, (607/6250)⟩, ⟨167, true, (131841/1000000)⟩, ⟨146, true, (87529/250000)⟩, ⟨456, true, (3231/25000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.barycentric ⟨(2,5,1), 7, 4,6, true⟩, [38, 23, 24, 70, 71, 7, 6], ⟨467, true, (16243/125000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 3,1, false⟩, [38, 57, 13, 1, 38], ⟨137, false, (570403/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,1, false⟩, [39, 58, 14, 2, 68, 62], ⟨157, true, (3689/31250)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 0,2, false⟩, [38, 14, 67, 11, 96, 18, 94], ⟨26, true, (57519/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 4,1, true⟩, [39, 15, 68, 12, 41, 64], ⟨146, false, (161611/250000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 4,9, true⟩, [40, 16, 69, 13, 41, 62, 38], ⟨469, false, (13539/20000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,2, false⟩, [41, 3, 18, 22, 99, 21, 97], ⟨27, true, (16769/100000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 4,8, true⟩, [42, 4, 19, 23, 74, 65, 62], ⟨478, true, (123251/1000000)⟩⟩]
def state4 : List Endpoint := [⟨478, true, (123251/1000000)⟩, ⟨27, true, (16769/100000)⟩, ⟨469, false, (13539/20000)⟩, ⟨146, false, (161611/250000)⟩, ⟨26, true, (57519/500000)⟩, ⟨157, true, (3689/31250)⟩, ⟨137, false, (570403/1000000)⟩, ⟨467, true, (16243/125000)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def kept5 : List Endpoint := [⟨478, true, (123251/1000000)⟩, ⟨27, true, (16769/100000)⟩, ⟨469, false, (13539/20000)⟩, ⟨146, false, (161611/250000)⟩, ⟨26, true, (57519/500000)⟩, ⟨157, true, (3689/31250)⟩, ⟨137, false, (570403/1000000)⟩, ⟨467, true, (16243/125000)⟩, ⟨347, true, (53273/250000)⟩, ⟨567, true, (49991/500000)⟩, ⟨16, true, (122923/1000000)⟩, ⟨56, true, (341529/1000000)⟩, ⟨267, true, (607/6250)⟩, ⟨167, true, (131841/1000000)⟩, ⟨456, true, (3231/25000)⟩, ⟨123, true, (309183/1000000)⟩, ⟨137, true, (315181/1000000)⟩, ⟨14, true, (288863/1000000)⟩, ⟨357, true, (142553/1000000)⟩, ⟨247, true, (141541/1000000)⟩, ⟨158, false, (26005028599/31500500000)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨125, false, (52059629949/63001000000)⟩, ⟨124, false, (220/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨38, false, (34863627/62750000)⟩, ⟨35, false, (220/251)⟩, ⟨679, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨148, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (31/251)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (268021/500000)⟩, ⟨245, true, (10941370051/63001000000)⟩, ⟨237, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨45, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked5 : references state4 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 18, 20, 22, 24, 25, 40, 43, 45, 46, 47, 48, 49, 50, 52, 53, 56, 57, 58, 59, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 72, 74, 75, 76, 77, 78, 79, 80, 81, 82, 86, 88, 89, 91, 93, 95, 96, 99, 101] = some kept5 := by decide +kernel

def steps5 : List Step := [⟨.barycentric ⟨(3,5,1), 7, 5,1, true⟩, [21, 5, 16, 18, 21], ⟨157, false, (418761/1000000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 2,3, false⟩, [7, 14, 44, 45, 16, 54], ⟨236, true, (47949/500000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 3,4, false⟩, [8, 15, 45, 46, 49, 10], ⟨346, true, (73947/500000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 4,8, true⟩, [9, 16, 46, 47, 49, 39, 3], ⟨468, true, (64129/500000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 5,1, true⟩, [10, 17, 47, 48, 25, 3], ⟨156, false, (658959/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [8, 18, 12, 42, 43, 39, 38], ⟨579, true, (59879/500000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 0,1, true⟩, [8, 36, 41, 13, 23, 16, 61], ⟨17, true, (62009/500000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 3,4, false⟩, [2, 20, 16, 12, 55, 54, 4], ⟨347, true, (107217/500000)⟩⟩]
def state5 : List Endpoint := [⟨347, true, (107217/500000)⟩, ⟨17, true, (62009/500000)⟩, ⟨579, true, (59879/500000)⟩, ⟨156, false, (658959/1000000)⟩, ⟨468, true, (64129/500000)⟩, ⟨346, true, (73947/500000)⟩, ⟨236, true, (47949/500000)⟩, ⟨157, false, (418761/1000000)⟩] ++ kept5
theorem checked5 : replayWithCorners facts clauses kept5 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.barycentric ⟨(5,1,6), 7, 4,8, true⟩, [3, 21, 17, 13, 47, 44, 4], ⟨478, true, (127537/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 0,6, false⟩, [29, 40, 41, 14, 20, 19, 63], ⟨67, true, (7773/62500)⟩⟩, ⟨.polynomial 22, [11, 66, 59], ⟨25, true, (35369/100000)⟩⟩, ⟨.polynomial 23, [70, 1, 54], ⟨37, true, (9699/31250)⟩⟩, ⟨.polynomial 24, [69, 5, 49], ⟨14, true, (155009/500000)⟩⟩, ⟨.polynomial 25, [11, 63, 10], ⟨234, true, (42099/125000)⟩⟩, ⟨.polynomial 26, [12, 26, 57], ⟨237, true, (143009/500000)⟩⟩, ⟨.polynomial 0, [37, 7, 52], ⟨137, false, (569061/1000000)⟩⟩]
def state6 : List Endpoint := [⟨137, false, (569061/1000000)⟩, ⟨237, true, (143009/500000)⟩, ⟨234, true, (42099/125000)⟩, ⟨14, true, (155009/500000)⟩, ⟨37, true, (9699/31250)⟩, ⟨25, true, (35369/100000)⟩, ⟨67, true, (7773/62500)⟩, ⟨478, true, (127537/1000000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.polynomial 27, [60, 59, 29], ⟨137, true, (317841/1000000)⟩⟩, ⟨.polynomial 28, [54, 24, 30], ⟨146, true, (70957/200000)⟩⟩, ⟨.polynomial 29, [55, 9, 49], ⟨148, true, (313537/1000000)⟩⟩, ⟨.polynomial 30, [28, 13, 49], ⟨569, true, (15637/50000)⟩⟩, ⟨.polynomial 31, [35, 63, 5, 64, 4], ⟨236, true, (97271/1000000)⟩⟩, ⟨.polynomial 4, [68, 64, 13, 65, 5], ⟨346, true, (74231/500000)⟩⟩, ⟨.polynomial 32, [67, 65, 40, 66, 6], ⟨356, true, (27343/200000)⟩⟩, ⟨.polynomial 6, [84, 70, 10, 38, 47], ⟨13, true, (36599/200000)⟩⟩]
def state7 : List Endpoint := [⟨13, true, (36599/200000)⟩, ⟨356, true, (27343/200000)⟩, ⟨346, true, (74231/500000)⟩, ⟨236, true, (97271/1000000)⟩, ⟨569, true, (15637/50000)⟩, ⟨148, true, (313537/1000000)⟩, ⟨146, true, (70957/200000)⟩, ⟨137, true, (317841/1000000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def kept8 : List Endpoint := [⟨13, true, (36599/200000)⟩, ⟨356, true, (27343/200000)⟩, ⟨346, true, (74231/500000)⟩, ⟨236, true, (97271/1000000)⟩, ⟨569, true, (15637/50000)⟩, ⟨148, true, (313537/1000000)⟩, ⟨146, true, (70957/200000)⟩, ⟨137, true, (317841/1000000)⟩, ⟨234, true, (42099/125000)⟩, ⟨14, true, (155009/500000)⟩, ⟨37, true, (9699/31250)⟩, ⟨25, true, (35369/100000)⟩, ⟨26, true, (57519/500000)⟩, ⟨467, true, (16243/125000)⟩, ⟨567, true, (49991/500000)⟩, ⟨456, true, (3231/25000)⟩, ⟨123, true, (309183/1000000)⟩, ⟨247, true, (141541/1000000)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨125, false, (52059629949/63001000000)⟩, ⟨124, false, (220/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨38, false, (34863627/62750000)⟩, ⟨35, false, (220/251)⟩, ⟨679, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (31/251)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (268021/500000)⟩, ⟨245, true, (10941370051/63001000000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨45, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked8 : references state7 [0, 1, 2, 3, 4, 5, 6, 7, 10, 11, 12, 13, 28, 31, 33, 38, 39, 43, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 58, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 78, 79, 80, 81, 82, 83, 84, 85, 86] = some kept8 := by decide +kernel

def steps8 : List Step := [⟨.polynomial 33, [0, 30, 9, 7, 19], ⟨17, true, (131837/1000000)⟩⟩, ⟨.polynomial 34, [17, 7, 45, 38, 20], ⟨126, true, (91013/500000)⟩⟩, ⟨.polynomial 7, [18, 32, 46, 9, 21], ⟨127, true, (227189/1000000)⟩⟩, ⟨.polynomial 8, [41, 33, 10, 37, 22], ⟨157, true, (118423/1000000)⟩⟩, ⟨.polynomial 12, [41, 21, 40, 48, 11, 47, 26], ⟨167, true, (70133/500000)⟩⟩, ⟨.polynomial 35, [16, 12, 47, 5, 53, 21, 23], ⟨27, true, (564/3125)⟩⟩, ⟨.polynomial 36, [51, 43, 21, 22, 49, 44, 25], ⟨256, true, (137653/1000000)⟩⟩, ⟨.polynomial 37, [52, 14, 40, 23, 49, 47, 25], ⟨247, true, (169419/1000000)⟩⟩]
def state8 : List Endpoint := [⟨247, true, (169419/1000000)⟩, ⟨256, true, (137653/1000000)⟩, ⟨27, true, (564/3125)⟩, ⟨167, true, (70133/500000)⟩, ⟨157, true, (118423/1000000)⟩, ⟨127, true, (227189/1000000)⟩, ⟨126, true, (91013/500000)⟩, ⟨17, true, (131837/1000000)⟩] ++ kept8
theorem checked8 : replayWithCorners facts clauses kept8 steps8 = some state8 := by
  decide +kernel

def steps9 : List Step := [⟨.polynomial 38, [51, 15, 21, 24, 0, 45, 27], ⟨267, true, (48769/500000)⟩⟩, ⟨.polynomial 39, [17, 5, 49, 51, 25, 42, 30], ⟨357, true, (75973/500000)⟩⟩, ⟨.polynomial 16, [4, 58, 52], ⟨25, true, (4581/12500)⟩⟩, ⟨.polynomial 17, [60, 10, 41], ⟨14, true, (317837/1000000)⟩⟩, ⟨.polynomial 18, [15, 55, 14], ⟨234, true, (338733/1000000)⟩⟩, ⟨.polynomial 40, [16, 4, 49], ⟨237, true, (287809/1000000)⟩⟩, ⟨.polynomial 41, [32, 15, 51], ⟨156, false, (32339/50000)⟩⟩, ⟨.polynomial 19, [52, 51, 10], ⟨137, true, (163133/500000)⟩⟩]
def state9 : List Endpoint := [⟨137, true, (163133/500000)⟩, ⟨156, false, (32339/50000)⟩, ⟨237, true, (287809/1000000)⟩, ⟨234, true, (338733/1000000)⟩, ⟨14, true, (317837/1000000)⟩, ⟨25, true, (4581/12500)⟩, ⟨357, true, (75973/500000)⟩, ⟨267, true, (48769/500000)⟩] ++ state8
theorem checked9 : replayWithCorners facts clauses state8 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.polynomial 20, [12, 30, 11], ⟨156, true, (358671/1000000)⟩⟩, ⟨.polynomial 21, [4], ⟨123, true, (338733/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,1, false⟩, [43, 53, 64, 69, 6, 58, 23], ⟨146, true, (377941/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 2,6, false⟩, [43, 49, 18, 68, 31, 62, 17], ⟨267, true, (106717/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,7, true⟩, [42, 22, 63, 23, 14, 30, 69], ⟨67, true, (143307/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,7, false⟩, [43, 23, 64, 24, 63, 11, 54], ⟨567, true, (50653/500000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 3,4, false⟩, [42, 18, 19, 64, 9, 63, 62], ⟨347, true, (218557/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 4,6, true⟩, [43, 19, 20, 65, 66, 38, 4], ⟨467, true, (16879/125000)⟩⟩]
def state10 : List Endpoint := [⟨467, true, (16879/125000)⟩, ⟨347, true, (218557/1000000)⟩, ⟨567, true, (50653/500000)⟩, ⟨67, true, (143307/1000000)⟩, ⟨267, true, (106717/1000000)⟩, ⟨146, true, (377941/1000000)⟩, ⟨123, true, (338733/1000000)⟩, ⟨156, true, (358671/1000000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.barycentric ⟨(3,4,1), 6, 2,1, true⟩, [43, 5, 61, 26, 6, 68], ⟨126, true, (25367/125000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 0,1, true⟩, [44, 55, 9, 2, 25, 13], ⟨17, true, (2152/15625)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 2,1, true⟩, [45, 56, 10, 3, 8, 70], ⟨127, true, (235477/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 3,1, false⟩, [46, 57, 11, 4, 46], ⟨137, false, (282469/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,1, false⟩, [47, 58, 12, 5, 66, 62], ⟨157, true, (11961/100000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 0,2, false⟩, [47, 12, 66, 30, 83, 18, 82], ⟨26, true, (122017/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 4,1, true⟩, [48, 13, 67, 31, 49, 64], ⟨146, false, (25347/40000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,2, false⟩, [49, 2, 15, 21, 85, 20, 84], ⟨27, true, (487/2500)⟩⟩]
def state11 : List Endpoint := [⟨27, true, (487/2500)⟩, ⟨146, false, (25347/40000)⟩, ⟨26, true, (122017/1000000)⟩, ⟨157, true, (11961/100000)⟩, ⟨137, false, (282469/500000)⟩, ⟨127, true, (235477/1000000)⟩, ⟨17, true, (2152/15625)⟩, ⟨126, true, (25367/125000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.barycentric ⟨(3,5,1), 7, 4,8, true⟩, [50, 3, 16, 22, 71, 64, 37], ⟨478, true, (131231/1000000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 2,3, false⟩, [5, 28, 69, 70, 15, 19], ⟨236, true, (103141/1000000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 3,4, false⟩, [6, 29, 70, 71, 74, 11], ⟨346, true, (9389/62500)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 3,5, false⟩, [7, 30, 71, 72, 73, 25], ⟨356, true, (139259/1000000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 4,8, true⟩, [8, 31, 72, 73, 75, 41, 3], ⟨468, true, (67799/500000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [6, 32, 13, 67, 68, 66, 41], ⟨579, true, (125249/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 4,8, true⟩, [23, 33, 16, 9, 70, 43, 1], ⟨478, true, (6771/50000)⟩⟩, ⟨.polynomial 22, [7, 87, 81], ⟨25, true, (238/625)⟩⟩]
def state12 : List Endpoint := [⟨25, true, (238/625)⟩, ⟨478, true, (6771/50000)⟩, ⟨579, true, (125249/1000000)⟩, ⟨468, true, (67799/500000)⟩, ⟨356, true, (139259/1000000)⟩, ⟨346, true, (9389/62500)⟩, ⟨236, true, (103141/1000000)⟩, ⟨478, true, (131231/1000000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def kept13 : List Endpoint := [⟨25, true, (238/625)⟩, ⟨478, true, (6771/50000)⟩, ⟨579, true, (125249/1000000)⟩, ⟨356, true, (139259/1000000)⟩, ⟨346, true, (9389/62500)⟩, ⟨236, true, (103141/1000000)⟩, ⟨26, true, (122017/1000000)⟩, ⟨157, true, (11961/100000)⟩, ⟨137, false, (282469/500000)⟩, ⟨127, true, (235477/1000000)⟩, ⟨17, true, (2152/15625)⟩, ⟨126, true, (25367/125000)⟩, ⟨567, true, (50653/500000)⟩, ⟨67, true, (143307/1000000)⟩, ⟨267, true, (106717/1000000)⟩, ⟨123, true, (338733/1000000)⟩, ⟨137, true, (163133/500000)⟩, ⟨247, true, (169419/1000000)⟩, ⟨256, true, (137653/1000000)⟩, ⟨13, true, (36599/200000)⟩, ⟨456, true, (3231/25000)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨125, false, (52059629949/63001000000)⟩, ⟨124, false, (220/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨38, false, (34863627/62750000)⟩, ⟨35, false, (220/251)⟩, ⟨679, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (31/251)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (268021/500000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨45, true, (279/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked13 : references state12 [0, 1, 2, 4, 5, 6, 10, 11, 12, 13, 14, 15, 18, 19, 20, 22, 24, 32, 33, 40, 55, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 86, 87, 88, 89, 90, 92, 93, 94] = some kept13 := by decide +kernel

def steps13 : List Step := [⟨.polynomial 24, [51, 10, 33], ⟨14, true, (20233/62500)⟩⟩, ⟨.polynomial 25, [6, 47, 5], ⟨234, true, (69273/200000)⟩⟩, ⟨.polynomial 42, [7, 20, 5], ⟨235, true, (380053/1000000)⟩⟩, ⟨.polynomial 26, [8, 17, 42], ⟨237, true, (151429/500000)⟩⟩, ⟨.polynomial 43, [25, 7, 44], ⟨156, false, (161059/250000)⟩⟩, ⟨.polynomial 29, [38, 6, 36], ⟨148, true, (16071/50000)⟩⟩, ⟨.polynomial 30, [18, 8, 36], ⟨569, true, (63911/200000)⟩⟩, ⟨.polynomial 44, [60, 47, 26, 10, 28], ⟨36, true, (102711/1000000)⟩⟩]
def state13 : List Endpoint := [⟨36, true, (102711/1000000)⟩, ⟨569, true, (63911/200000)⟩, ⟨148, true, (16071/50000)⟩, ⟨156, false, (161059/250000)⟩, ⟨237, true, (151429/500000)⟩, ⟨235, true, (380053/1000000)⟩, ⟨234, true, (69273/200000)⟩, ⟨14, true, (20233/62500)⟩] ++ kept13
theorem checked13 : replayWithCorners facts clauses kept13 steps13 = some state13 := by
  decide +kernel

def steps14 : List Step := [⟨.polynomial 31, [23, 47, 4, 48, 16], ⟨236, true, (52809/500000)⟩⟩, ⟨.polynomial 45, [9, 53, 61, 6, 38], ⟨245, true, (87317/500000)⟩⟩, ⟨.polynomial 6, [64, 53, 9, 25, 34], ⟨13, true, (39749/200000)⟩⟩, ⟨.polynomial 33, [0, 44, 10, 27, 33], ⟨17, true, (17699/125000)⟩⟩, ⟨.polynomial 12, [52, 29, 51, 59, 28, 58, 37], ⟨167, true, (72691/500000)⟩⟩, ⟨.polynomial 35, [13, 29, 58, 2, 63, 28, 34], ⟨27, true, (198777/1000000)⟩⟩, ⟨.polynomial 36, [4, 54, 34, 29, 60, 55, 36], ⟨256, true, (4441/31250)⟩⟩, ⟨.polynomial 37, [5, 31, 51, 30, 60, 58, 36], ⟨247, true, (174583/1000000)⟩⟩]
def state14 : List Endpoint := [⟨247, true, (174583/1000000)⟩, ⟨256, true, (4441/31250)⟩, ⟨27, true, (198777/1000000)⟩, ⟨167, true, (72691/500000)⟩, ⟨17, true, (17699/125000)⟩, ⟨13, true, (39749/200000)⟩, ⟨245, true, (87317/500000)⟩, ⟨236, true, (52809/500000)⟩] ++ state13
theorem checked14 : replayWithCorners facts clauses state13 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.polynomial 39, [14, 23, 59, 61, 31, 52, 40], ⟨357, true, (39211/250000)⟩⟩, ⟨.polynomial 16, [3, 67, 62], ⟨25, true, (384777/1000000)⟩⟩, ⟨.polynomial 46, [10, 31, 57], ⟨37, true, (169509/500000)⟩⟩, ⟨.polynomial 17, [70, 7, 52], ⟨14, true, (40949/125000)⟩⟩, ⟨.polynomial 18, [11, 66, 24], ⟨234, true, (174421/500000)⟩⟩, ⟨.polynomial 40, [12, 35, 60], ⟨237, true, (61067/200000)⟩⟩, ⟨.polynomial 19, [62, 61, 9], ⟨137, true, (165691/500000)⟩⟩, ⟨.polynomial 20, [30, 35, 10], ⟨156, true, (183149/500000)⟩⟩]
def state15 : List Endpoint := [⟨156, true, (183149/500000)⟩, ⟨137, true, (165691/500000)⟩, ⟨237, true, (61067/200000)⟩, ⟨234, true, (174421/500000)⟩, ⟨14, true, (40949/125000)⟩, ⟨37, true, (169509/500000)⟩, ⟨25, true, (384777/1000000)⟩, ⟨357, true, (39211/250000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.polynomial 21, [3], ⟨123, true, (174421/500000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,1, false⟩, [53, 63, 73, 17, 5, 68, 19], ⟨146, true, (192409/500000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 2,6, false⟩, [53, 59, 14, 77, 32, 72, 37], ⟨267, true, (110161/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,7, true⟩, [52, 31, 73, 18, 13, 8, 78], ⟨67, true, (151743/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,7, false⟩, [53, 32, 74, 19, 73, 11, 64], ⟨567, true, (25499/250000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 3,4, false⟩, [52, 36, 38, 74, 8, 73, 72], ⟨347, true, (220329/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 4,6, true⟩, [53, 37, 39, 75, 76, 50, 4], ⟨467, true, (13617/100000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 2,1, true⟩, [53, 5, 71, 35, 6, 78], ⟨126, true, (13127/62500)⟩⟩]
def state16 : List Endpoint := [⟨126, true, (13127/62500)⟩, ⟨467, true, (13617/100000)⟩, ⟨347, true, (220329/1000000)⟩, ⟨567, true, (25499/250000)⟩, ⟨67, true, (151743/1000000)⟩, ⟨267, true, (110161/1000000)⟩, ⟨146, true, (192409/500000)⟩, ⟨123, true, (174421/500000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.barycentric ⟨(3,4,1), 7, 0,1, true⟩, [54, 65, 9, 2, 21, 12], ⟨17, true, (72471/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 2,1, true⟩, [55, 66, 10, 3, 8, 80], ⟨127, true, (119839/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 3,1, false⟩, [56, 67, 11, 4, 56], ⟨137, false, (281583/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,1, false⟩, [57, 68, 12, 5, 76, 72], ⟨157, true, (120331/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 0,2, false⟩, [57, 12, 76, 39, 91, 18, 90], ⟨26, true, (61979/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 4,1, true⟩, [58, 13, 77, 40, 59, 74], ⟨146, false, (631131/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,2, false⟩, [59, 2, 15, 21, 93, 20, 92], ⟨27, true, (101657/500000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 2,3, false⟩, [4, 26, 78, 79, 14, 17], ⟨236, true, (108029/1000000)⟩⟩]
def state17 : List Endpoint := [⟨236, true, (108029/1000000)⟩, ⟨27, true, (101657/500000)⟩, ⟨146, false, (631131/1000000)⟩, ⟨26, true, (61979/500000)⟩, ⟨157, true, (120331/1000000)⟩, ⟨137, false, (281583/500000)⟩, ⟨127, true, (119839/500000)⟩, ⟨17, true, (72471/500000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def kept18 : List Endpoint := [⟨236, true, (108029/1000000)⟩, ⟨27, true, (101657/500000)⟩, ⟨146, false, (631131/1000000)⟩, ⟨26, true, (61979/500000)⟩, ⟨157, true, (120331/1000000)⟩, ⟨137, false, (281583/500000)⟩, ⟨127, true, (119839/500000)⟩, ⟨17, true, (72471/500000)⟩, ⟨126, true, (13127/62500)⟩, ⟨467, true, (13617/100000)⟩, ⟨347, true, (220329/1000000)⟩, ⟨567, true, (25499/250000)⟩, ⟨67, true, (151743/1000000)⟩, ⟨267, true, (110161/1000000)⟩, ⟨123, true, (174421/500000)⟩, ⟨137, true, (165691/500000)⟩, ⟨357, true, (39211/250000)⟩, ⟨247, true, (174583/1000000)⟩, ⟨256, true, (4441/31250)⟩, ⟨167, true, (72691/500000)⟩, ⟨13, true, (39749/200000)⟩, ⟨569, true, (63911/200000)⟩, ⟨148, true, (16071/50000)⟩, ⟨156, false, (161059/250000)⟩, ⟨478, true, (6771/50000)⟩, ⟨456, true, (3231/25000)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨125, false, (52059629949/63001000000)⟩, ⟨124, false, (220/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨38, false, (34863627/62750000)⟩, ⟨35, false, (220/251)⟩, ⟨679, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (31/251)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (268021/500000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨45, true, (279/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked18 : references state17 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 17, 23, 24, 25, 27, 29, 33, 34, 35, 41, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95] = some kept18 := by decide +kernel

def steps18 : List Step := [⟨.barycentric ⟨(3,7,1), 6, 3,4, false⟩, [5, 19, 44, 45, 48, 10], ⟨346, true, (15099/100000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 3,5, false⟩, [6, 20, 45, 46, 47, 17], ⟨356, true, (70253/500000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 4,8, true⟩, [7, 21, 46, 47, 49, 24, 26], ⟨468, true, (5509/40000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [5, 22, 12, 41, 42, 40, 24], ⟨579, true, (126383/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 4,8, true⟩, [27, 23, 15, 8, 44, 26, 1], ⟨478, true, (137517/1000000)⟩⟩, ⟨.polynomial 22, [6, 60, 55], ⟨25, true, (194657/500000)⟩⟩, ⟨.polynomial 24, [62, 13, 44], ⟨14, true, (165471/500000)⟩⟩, ⟨.polynomial 25, [7, 58, 6], ⟨234, true, (352019/1000000)⟩⟩]
def state18 : List Endpoint := [⟨234, true, (352019/1000000)⟩, ⟨14, true, (165471/500000)⟩, ⟨25, true, (194657/500000)⟩, ⟨478, true, (137517/1000000)⟩, ⟨579, true, (126383/1000000)⟩, ⟨468, true, (5509/40000)⟩, ⟨356, true, (70253/500000)⟩, ⟨346, true, (15099/100000)⟩] ++ kept18
theorem checked18 : replayWithCorners facts clauses kept18 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.polynomial 42, [8, 26, 6], ⟨235, true, (390647/1000000)⟩⟩, ⟨.polynomial 26, [9, 22, 53], ⟨237, true, (31119/100000)⟩⟩, ⟨.polynomial 43, [36, 8, 55], ⟨156, false, (642989/1000000)⟩⟩, ⟨.polynomial 29, [49, 6, 47], ⟨148, true, (323517/1000000)⟩⟩, ⟨.polynomial 30, [23, 8, 47], ⟨569, true, (321379/1000000)⟩⟩, ⟨.polynomial 44, [71, 58, 33, 11, 39], ⟨36, true, (13187/125000)⟩⟩, ⟨.polynomial 31, [28, 58, 4, 59, 19], ⟨236, true, (27249/250000)⟩⟩, ⟨.polynomial 45, [9, 64, 72, 6, 49], ⟨245, true, (89603/500000)⟩⟩]
def state19 : List Endpoint := [⟨245, true, (89603/500000)⟩, ⟨236, true, (27249/250000)⟩, ⟨36, true, (13187/125000)⟩, ⟨569, true, (321379/1000000)⟩, ⟨148, true, (323517/1000000)⟩, ⟨156, false, (642989/1000000)⟩, ⟨237, true, (31119/100000)⟩, ⟨235, true, (390647/1000000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.polynomial 6, [75, 64, 9, 30, 45], ⟨13, true, (4107/20000)⟩⟩, ⟨.polynomial 33, [0, 55, 10, 32, 44], ⟨17, true, (14691/100000)⟩⟩, ⟨.polynomial 12, [63, 35, 62, 70, 33, 69, 48], ⟨167, true, (14683/100000)⟩⟩, ⟨.polynomial 35, [13, 34, 69, 2, 74, 33, 45], ⟨27, true, (25749/125000)⟩⟩, ⟨.polynomial 36, [4, 65, 45, 34, 71, 66, 47], ⟨256, true, (18011/125000)⟩⟩, ⟨.polynomial 37, [5, 36, 62, 35, 71, 69, 47], ⟨247, true, (178403/1000000)⟩⟩, ⟨.polynomial 39, [14, 26, 70, 72, 36, 63, 51], ⟨357, true, (158977/1000000)⟩⟩, ⟨.polynomial 16, [3, 78, 73], ⟨25, true, (48999/125000)⟩⟩]
def state20 : List Endpoint := [⟨25, true, (48999/125000)⟩, ⟨357, true, (158977/1000000)⟩, ⟨247, true, (178403/1000000)⟩, ⟨256, true, (18011/125000)⟩, ⟨27, true, (25749/125000)⟩, ⟨167, true, (14683/100000)⟩, ⟨17, true, (14691/100000)⟩, ⟨13, true, (4107/20000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.polynomial 46, [10, 36, 68], ⟨37, true, (350239/1000000)⟩⟩, ⟨.polynomial 17, [81, 7, 63], ⟨14, true, (33291/100000)⟩⟩, ⟨.polynomial 18, [11, 77, 25], ⟨234, true, (176493/500000)⟩⟩, ⟨.polynomial 40, [12, 40, 71], ⟨237, true, (312157/1000000)⟩⟩, ⟨.polynomial 19, [73, 72, 9], ⟨137, true, (33283/100000)⟩⟩, ⟨.polynomial 20, [33, 40, 10], ⟨156, true, (369157/1000000)⟩⟩, ⟨.polynomial 21, [3], ⟨123, true, (176493/500000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,1, false⟩, [64, 74, 84, 17, 5, 79, 19], ⟨146, true, (387103/1000000)⟩⟩]
def state21 : List Endpoint := [⟨146, true, (387103/1000000)⟩, ⟨123, true, (176493/500000)⟩, ⟨156, true, (369157/1000000)⟩, ⟨137, true, (33283/100000)⟩, ⟨237, true, (312157/1000000)⟩, ⟨234, true, (176493/500000)⟩, ⟨14, true, (33291/100000)⟩, ⟨37, true, (350239/1000000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def steps22 : List Step := [⟨.barycentric ⟨(0,4,1), 7, 2,6, false⟩, [64, 70, 14, 88, 35, 83, 40], ⟨267, true, (111277/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,7, true⟩, [63, 32, 84, 18, 13, 8, 89], ⟨67, true, (155097/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,7, false⟩, [64, 33, 85, 19, 84, 11, 75], ⟨567, true, (12787/125000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 3,4, false⟩, [63, 39, 41, 85, 8, 84, 83], ⟨347, true, (221129/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 4,6, true⟩, [64, 40, 42, 86, 87, 61, 4], ⟨467, true, (136611/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 2,1, true⟩, [64, 5, 82, 36, 6, 89], ⟨126, true, (53193/250000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 0,1, true⟩, [65, 76, 9, 2, 21, 12], ⟨17, true, (37051/250000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 2,1, true⟩, [66, 77, 10, 3, 8, 91], ⟨127, true, (241003/1000000)⟩⟩]
def state22 : List Endpoint := [⟨127, true, (241003/1000000)⟩, ⟨17, true, (37051/250000)⟩, ⟨126, true, (53193/250000)⟩, ⟨467, true, (136611/1000000)⟩, ⟨347, true, (221129/1000000)⟩, ⟨567, true, (12787/125000)⟩, ⟨67, true, (155097/1000000)⟩, ⟨267, true, (111277/1000000)⟩] ++ state21
theorem checked22 : replayWithCorners facts clauses state21 steps22 = some state22 := by
  decide +kernel

def kept23 : List Endpoint := [⟨127, true, (241003/1000000)⟩, ⟨17, true, (37051/250000)⟩, ⟨126, true, (53193/250000)⟩, ⟨467, true, (136611/1000000)⟩, ⟨347, true, (221129/1000000)⟩, ⟨567, true, (12787/125000)⟩, ⟨67, true, (155097/1000000)⟩, ⟨267, true, (111277/1000000)⟩, ⟨123, true, (176493/500000)⟩, ⟨156, true, (369157/1000000)⟩, ⟨137, true, (33283/100000)⟩, ⟨237, true, (312157/1000000)⟩, ⟨25, true, (48999/125000)⟩, ⟨357, true, (158977/1000000)⟩, ⟨247, true, (178403/1000000)⟩, ⟨256, true, (18011/125000)⟩, ⟨167, true, (14683/100000)⟩, ⟨13, true, (4107/20000)⟩, ⟨569, true, (321379/1000000)⟩, ⟨148, true, (323517/1000000)⟩, ⟨156, false, (642989/1000000)⟩, ⟨478, true, (137517/1000000)⟩, ⟨356, true, (70253/500000)⟩, ⟨456, true, (3231/25000)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨125, false, (52059629949/63001000000)⟩, ⟨124, false, (220/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨38, false, (34863627/62750000)⟩, ⟨35, false, (220/251)⟩, ⟨679, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (31/251)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (268021/500000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨45, true, (279/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked23 : references state22 [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 12, 16, 17, 18, 19, 21, 23, 27, 28, 29, 35, 38, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100] = some kept23 := by decide +kernel

def steps23 : List Step := [⟨.barycentric ⟨(3,4,1), 7, 3,1, false⟩, [25, 36, 10, 4, 25], ⟨137, false, (281183/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,1, false⟩, [26, 37, 11, 5, 45, 41], ⟨157, true, (24107/200000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 0,2, false⟩, [26, 11, 45, 24, 60, 14, 59], ⟨26, true, (31181/250000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 4,1, true⟩, [27, 12, 46, 25, 28, 43], ⟨146, false, (157471/250000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,2, false⟩, [28, 2, 14, 17, 62, 16, 61], ⟨27, true, (41307/200000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 2,3, false⟩, [4, 21, 47, 48, 13, 16], ⟨236, true, (27499/250000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 3,4, false⟩, [5, 22, 48, 49, 52, 10], ⟨346, true, (151337/1000000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 3,5, false⟩, [6, 23, 49, 50, 51, 20], ⟨356, true, (141059/1000000)⟩⟩]
def state23 : List Endpoint := [⟨356, true, (141059/1000000)⟩, ⟨346, true, (151337/1000000)⟩, ⟨236, true, (27499/250000)⟩, ⟨27, true, (41307/200000)⟩, ⟨146, false, (157471/250000)⟩, ⟨26, true, (31181/250000)⟩, ⟨157, true, (24107/200000)⟩, ⟨137, false, (281183/500000)⟩] ++ kept23
theorem checked23 : replayWithCorners facts clauses kept23 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.barycentric ⟨(3,7,1), 6, 4,8, true⟩, [7, 24, 50, 51, 53, 27, 29], ⟨468, true, (138483/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [5, 25, 12, 45, 46, 44, 27], ⟨579, true, (126719/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 4,8, true⟩, [30, 26, 15, 8, 48, 29, 1], ⟨478, true, (691/5000)⟩⟩, ⟨.polynomial 22, [6, 64, 59], ⟨25, true, (78507/200000)⟩⟩, ⟨.polynomial 24, [66, 13, 48], ⟨14, true, (83551/250000)⟩⟩, ⟨.polynomial 42, [7, 28, 5], ⟨235, true, (395143/1000000)⟩⟩, ⟨.polynomial 26, [8, 21, 56], ⟨237, true, (314273/1000000)⟩⟩, ⟨.polynomial 43, [39, 7, 58], ⟨156, false, (160609/250000)⟩⟩]
def state24 : List Endpoint := [⟨156, false, (160609/250000)⟩, ⟨237, true, (314273/1000000)⟩, ⟨235, true, (395143/1000000)⟩, ⟨14, true, (83551/250000)⟩, ⟨25, true, (78507/200000)⟩, ⟨478, true, (691/5000)⟩, ⟨579, true, (126719/1000000)⟩, ⟨468, true, (138483/1000000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.polynomial 29, [52, 5, 50], ⟨148, true, (1621/5000)⟩⟩, ⟨.polynomial 30, [22, 7, 50], ⟨569, true, (64403/200000)⟩⟩, ⟨.polynomial 44, [74, 61, 35, 10, 42], ⟨36, true, (26671/250000)⟩⟩, ⟨.polynomial 31, [27, 61, 4, 62, 18], ⟨236, true, (55173/500000)⟩⟩, ⟨.polynomial 45, [8, 67, 75, 6, 52], ⟨245, true, (181091/1000000)⟩⟩, ⟨.polynomial 6, [78, 67, 8, 29, 48], ⟨13, true, (52057/250000)⟩⟩, ⟨.polynomial 33, [0, 58, 9, 32, 47], ⟨17, true, (149/1000)⟩⟩, ⟨.polynomial 12, [66, 37, 65, 73, 33, 72, 51], ⟨167, true, (36893/250000)⟩⟩]
def state25 : List Endpoint := [⟨167, true, (36893/250000)⟩, ⟨17, true, (149/1000)⟩, ⟨13, true, (52057/250000)⟩, ⟨245, true, (181091/1000000)⟩, ⟨236, true, (55173/500000)⟩, ⟨36, true, (26671/250000)⟩, ⟨569, true, (64403/200000)⟩, ⟨148, true, (1621/5000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def steps26 : List Step := [⟨.polynomial 35, [12, 34, 72, 2, 77, 32, 48], ⟨27, true, (52151/250000)⟩⟩, ⟨.polynomial 36, [4, 68, 48, 33, 74, 69, 50], ⟨256, true, (144899/1000000)⟩⟩, ⟨.polynomial 37, [5, 36, 65, 34, 74, 72, 50], ⟨247, true, (35971/200000)⟩⟩, ⟨.polynomial 15, [13, 63, 75, 73, 12, 67, 54], ⟨357, true, (79923/500000)⟩⟩, ⟨.polynomial 16, [3, 81, 76], ⟨25, true, (98651/250000)⟩⟩, ⟨.polynomial 46, [10, 35, 71], ⟨37, true, (354781/1000000)⟩⟩, ⟨.polynomial 17, [84, 7, 66], ⟨14, true, (67/200)⟩⟩, ⟨.polynomial 18, [11, 80, 24], ⟨234, true, (354683/1000000)⟩⟩]
def state26 : List Endpoint := [⟨234, true, (354683/1000000)⟩, ⟨14, true, (67/200)⟩, ⟨37, true, (354781/1000000)⟩, ⟨25, true, (98651/250000)⟩, ⟨357, true, (79923/500000)⟩, ⟨247, true, (35971/200000)⟩, ⟨256, true, (144899/1000000)⟩, ⟨27, true, (52151/250000)⟩] ++ state25
theorem checked26 : replayWithCorners facts clauses state25 steps26 = some state26 := by
  decide +kernel

def steps27 : List Step := [⟨.polynomial 40, [12, 39, 74], ⟨237, true, (314623/1000000)⟩⟩, ⟨.polynomial 19, [76, 75, 9], ⟨137, true, (83393/250000)⟩⟩, ⟨.polynomial 20, [32, 39, 10], ⟨156, true, (370403/1000000)⟩⟩, ⟨.polynomial 21, [3], ⟨123, true, (354683/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,1, false⟩, [67, 77, 87, 17, 5, 82, 19], ⟨146, true, (387907/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 2,6, false⟩, [67, 73, 14, 91, 34, 86, 39], ⟨267, true, (11171/100000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,7, true⟩, [66, 31, 87, 18, 13, 8, 92], ⟨67, true, (39099/250000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,7, false⟩, [67, 32, 88, 19, 87, 11, 78], ⟨567, true, (102419/1000000)⟩⟩]
def state27 : List Endpoint := [⟨567, true, (102419/1000000)⟩, ⟨67, true, (39099/250000)⟩, ⟨267, true, (11171/100000)⟩, ⟨146, true, (387907/1000000)⟩, ⟨123, true, (354683/1000000)⟩, ⟨156, true, (370403/1000000)⟩, ⟨137, true, (83393/250000)⟩, ⟨237, true, (314623/1000000)⟩] ++ state26
theorem checked27 : replayWithCorners facts clauses state26 steps27 = some state27 := by
  decide +kernel

def kept28 : List Endpoint := [⟨567, true, (102419/1000000)⟩, ⟨67, true, (39099/250000)⟩, ⟨267, true, (11171/100000)⟩, ⟨146, true, (387907/1000000)⟩, ⟨123, true, (354683/1000000)⟩, ⟨156, true, (370403/1000000)⟩, ⟨137, true, (83393/250000)⟩, ⟨237, true, (314623/1000000)⟩, ⟨234, true, (354683/1000000)⟩, ⟨14, true, (67/200)⟩, ⟨25, true, (98651/250000)⟩, ⟨357, true, (79923/500000)⟩, ⟨247, true, (35971/200000)⟩, ⟨256, true, (144899/1000000)⟩, ⟨167, true, (36893/250000)⟩, ⟨13, true, (52057/250000)⟩, ⟨569, true, (64403/200000)⟩, ⟨148, true, (1621/5000)⟩, ⟨156, false, (160609/250000)⟩, ⟨478, true, (691/5000)⟩, ⟨356, true, (141059/1000000)⟩, ⟨346, true, (151337/1000000)⟩, ⟨157, true, (24107/200000)⟩, ⟨127, true, (241003/1000000)⟩, ⟨456, true, (3231/25000)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨125, false, (52059629949/63001000000)⟩, ⟨124, false, (220/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨38, false, (34863627/62750000)⟩, ⟨35, false, (220/251)⟩, ⟨679, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (31/251)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (268021/500000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨45, true, (279/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked28 : references state27 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 14, 16, 18, 22, 23, 24, 29, 32, 33, 38, 40, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98] = some kept28 := by decide +kernel

def steps28 : List Step := [⟨.barycentric ⟨(2,5,1), 7, 3,4, false⟩, [27, 22, 23, 49, 8, 48, 47], ⟨347, true, (221433/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 4,6, true⟩, [28, 23, 24, 50, 51, 25, 4], ⟨467, true, (3419/25000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 2,1, true⟩, [28, 5, 46, 23, 6, 53], ⟨126, true, (213847/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 0,1, true⟩, [29, 40, 9, 2, 18, 12], ⟨17, true, (74793/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 2,1, true⟩, [30, 41, 10, 3, 8, 55], ⟨127, true, (241637/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 3,1, false⟩, [31, 42, 11, 4, 31], ⟨137, false, (281031/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,1, false⟩, [32, 43, 12, 5, 51, 47], ⟨157, true, (120639/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 0,2, false⟩, [32, 12, 51, 27, 66, 17, 65], ⟨26, true, (125001/1000000)⟩⟩]
def state28 : List Endpoint := [⟨26, true, (125001/1000000)⟩, ⟨157, true, (120639/1000000)⟩, ⟨137, false, (281031/500000)⟩, ⟨127, true, (241637/1000000)⟩, ⟨17, true, (74793/500000)⟩, ⟨126, true, (213847/1000000)⟩, ⟨467, true, (3419/25000)⟩, ⟨347, true, (221433/1000000)⟩] ++ kept28
theorem checked28 : replayWithCorners facts clauses kept28 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.barycentric ⟨(3,5,1), 6, 4,1, true⟩, [33, 13, 52, 28, 34, 49], ⟨146, false, (629331/1000000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 2,3, false⟩, [3, 23, 52, 53, 13, 16], ⟨236, true, (13843/125000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 3,4, false⟩, [4, 24, 53, 54, 57, 9], ⟨346, true, (151469/1000000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 3,5, false⟩, [5, 25, 54, 55, 56, 22], ⟨356, true, (141279/1000000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 4,8, true⟩, [6, 26, 55, 56, 58, 29, 31], ⟨468, true, (138733/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [4, 27, 11, 50, 51, 49, 29], ⟨579, true, (63421/500000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 4,8, true⟩, [32, 28, 14, 7, 53, 31, 1], ⟨478, true, (69223/500000)⟩⟩, ⟨.polynomial 24, [70, 11, 52], ⟨14, true, (167793/500000)⟩⟩]
def state29 : List Endpoint := [⟨14, true, (167793/500000)⟩, ⟨478, true, (69223/500000)⟩, ⟨579, true, (63421/500000)⟩, ⟨468, true, (138733/1000000)⟩, ⟨356, true, (141279/1000000)⟩, ⟨346, true, (151469/1000000)⟩, ⟨236, true, (13843/125000)⟩, ⟨146, false, (629331/1000000)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.polynomial 42, [6, 29, 4], ⟨235, true, (198461/500000)⟩⟩, ⟨.polynomial 26, [7, 19, 60], ⟨237, true, (157727/500000)⟩⟩, ⟨.polynomial 43, [43, 6, 62], ⟨156, false, (80277/125000)⟩⟩, ⟨.polynomial 29, [56, 4, 54], ⟨148, true, (162223/500000)⟩⟩, ⟨.polynomial 30, [20, 6, 54], ⟨569, true, (322261/1000000)⟩⟩, ⟨.polynomial 44, [78, 65, 36, 9, 46], ⟨36, true, (67/625)⟩⟩, ⟨.polynomial 31, [26, 65, 4, 66, 16], ⟨236, true, (55441/500000)⟩⟩, ⟨.polynomial 45, [33, 71, 79, 6, 56], ⟨245, true, (45487/250000)⟩⟩]
def state30 : List Endpoint := [⟨245, true, (45487/250000)⟩, ⟨236, true, (55441/500000)⟩, ⟨36, true, (67/625)⟩, ⟨569, true, (322261/1000000)⟩, ⟨148, true, (162223/500000)⟩, ⟨156, false, (80277/125000)⟩, ⟨237, true, (157727/500000)⟩, ⟨235, true, (198461/500000)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

def steps31 : List Step := [⟨.polynomial 6, [82, 71, 8, 28, 52], ⟨13, true, (41887/200000)⟩⟩, ⟨.polynomial 33, [0, 62, 9, 31, 51], ⟨17, true, (149937/1000000)⟩⟩, ⟨.polynomial 12, [70, 38, 69, 77, 32, 76, 55], ⟨167, true, (73941/500000)⟩⟩, ⟨.polynomial 35, [37, 33, 76, 2, 81, 31, 52], ⟨27, true, (13127/62500)⟩⟩, ⟨.polynomial 36, [4, 72, 52, 32, 78, 73, 54], ⟨256, true, (3631/25000)⟩⟩, ⟨.polynomial 37, [5, 35, 69, 33, 78, 76, 54], ⟨247, true, (90257/500000)⟩⟩, ⟨.polynomial 15, [13, 67, 79, 77, 12, 71, 58], ⟨357, true, (80101/500000)⟩⟩, ⟨.polynomial 16, [3, 85, 80], ⟨25, true, (6188/15625)⟩⟩]
def state31 : List Endpoint := [⟨25, true, (6188/15625)⟩, ⟨357, true, (80101/500000)⟩, ⟨247, true, (90257/500000)⟩, ⟨256, true, (3631/25000)⟩, ⟨27, true, (13127/62500)⟩, ⟨167, true, (73941/500000)⟩, ⟨17, true, (149937/1000000)⟩, ⟨13, true, (41887/200000)⟩] ++ state30
theorem checked31 : replayWithCorners facts clauses state30 steps31 = some state31 := by
  decide +kernel

def kept32 : List Endpoint := [⟨25, true, (6188/15625)⟩, ⟨357, true, (80101/500000)⟩, ⟨247, true, (90257/500000)⟩, ⟨256, true, (3631/25000)⟩, ⟨27, true, (13127/62500)⟩, ⟨167, true, (73941/500000)⟩, ⟨17, true, (149937/1000000)⟩, ⟨13, true, (41887/200000)⟩, ⟨236, true, (55441/500000)⟩, ⟨36, true, (67/625)⟩, ⟨569, true, (322261/1000000)⟩, ⟨148, true, (162223/500000)⟩, ⟨156, false, (80277/125000)⟩, ⟨478, true, (69223/500000)⟩, ⟨356, true, (141279/1000000)⟩, ⟨346, true, (151469/1000000)⟩, ⟨26, true, (125001/1000000)⟩, ⟨157, true, (120639/1000000)⟩, ⟨127, true, (241637/1000000)⟩, ⟨126, true, (213847/1000000)⟩, ⟨567, true, (102419/1000000)⟩, ⟨67, true, (39099/250000)⟩, ⟨267, true, (11171/100000)⟩, ⟨456, true, (3231/25000)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨125, false, (52059629949/63001000000)⟩, ⟨124, false, (220/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨38, false, (34863627/62750000)⟩, ⟨35, false, (220/251)⟩, ⟨679, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (31/251)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (268021/500000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨45, true, (279/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked32 : references state31 [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 12, 13, 17, 20, 21, 24, 25, 27, 29, 32, 33, 34, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91] = some kept32 := by decide +kernel

def steps32 : List Step := [⟨.polynomial 46, [9, 21, 42], ⟨37, true, (89149/250000)⟩⟩, ⟨.polynomial 17, [55, 7, 37], ⟨14, true, (335937/1000000)⟩⟩, ⟨.polynomial 18, [10, 51, 17], ⟨234, true, (355351/1000000)⟩⟩, ⟨.polynomial 40, [11, 25, 45], ⟨237, true, (39449/125000)⟩⟩, ⟨.polynomial 19, [47, 46, 9], ⟨137, true, (166941/500000)⟩⟩, ⟨.polynomial 20, [22, 25, 10], ⟨156, true, (18547/50000)⟩⟩, ⟨.polynomial 21, [3], ⟨123, true, (355351/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,1, false⟩, [38, 48, 58, 16, 5, 53, 18], ⟨146, true, (97057/250000)⟩⟩]
def state32 : List Endpoint := [⟨146, true, (97057/250000)⟩, ⟨123, true, (355351/1000000)⟩, ⟨156, true, (18547/50000)⟩, ⟨137, true, (166941/500000)⟩, ⟨237, true, (39449/125000)⟩, ⟨234, true, (355351/1000000)⟩, ⟨14, true, (335937/1000000)⟩, ⟨37, true, (89149/250000)⟩] ++ kept32
theorem checked32 : replayWithCorners facts clauses kept32 steps32 = some state32 := by
  decide +kernel

def steps33 : List Step := [⟨.barycentric ⟨(0,4,1), 7, 2,6, false⟩, [38, 44, 14, 62, 24, 57, 27], ⟨267, true, (111877/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,7, true⟩, [37, 24, 58, 17, 13, 8, 63], ⟨67, true, (78501/500000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,7, false⟩, [38, 25, 59, 18, 58, 11, 49], ⟨567, true, (102469/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 3,4, false⟩, [37, 28, 29, 59, 8, 58, 57], ⟨347, true, (5539/25000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 4,6, true⟩, [38, 29, 30, 60, 61, 35, 4], ⟨467, true, (17103/125000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 2,1, true⟩, [38, 5, 56, 28, 6, 63], ⟨126, true, (214273/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 0,1, true⟩, [39, 50, 9, 2, 21, 12], ⟨17, true, (15019/100000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 2,1, true⟩, [40, 51, 10, 3, 8, 65], ⟨127, true, (120949/500000)⟩⟩]
def state33 : List Endpoint := [⟨127, true, (120949/500000)⟩, ⟨17, true, (15019/100000)⟩, ⟨126, true, (214273/1000000)⟩, ⟨467, true, (17103/125000)⟩, ⟨347, true, (5539/25000)⟩, ⟨567, true, (102469/1000000)⟩, ⟨67, true, (78501/500000)⟩, ⟨267, true, (111877/1000000)⟩] ++ state32
theorem checked33 : replayWithCorners facts clauses state32 steps33 = some state33 := by
  decide +kernel

def steps34 : List Step := [⟨.barycentric ⟨(3,4,1), 7, 3,1, false⟩, [41, 52, 11, 4, 41], ⟨137, false, (112387/200000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,1, false⟩, [42, 53, 12, 5, 61, 57], ⟨157, true, (120683/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 0,2, false⟩, [42, 12, 61, 32, 76, 18, 75], ⟨26, true, (125153/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 4,1, true⟩, [43, 13, 62, 33, 44, 59], ⟨146, false, (629111/1000000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 2,3, false⟩, [3, 25, 62, 63, 13, 16], ⟨236, true, (347/3125)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 3,4, false⟩, [4, 26, 63, 64, 67, 9], ⟨346, true, (37881/250000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 3,5, false⟩, [5, 27, 64, 65, 66, 23], ⟨356, true, (14137/100000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 4,8, true⟩, [6, 28, 65, 66, 68, 34, 36], ⟨468, true, (5553/40000)⟩⟩]
def state34 : List Endpoint := [⟨468, true, (5553/40000)⟩, ⟨356, true, (14137/100000)⟩, ⟨346, true, (37881/250000)⟩, ⟨236, true, (347/3125)⟩, ⟨146, false, (629111/1000000)⟩, ⟨26, true, (125153/1000000)⟩, ⟨157, true, (120683/1000000)⟩, ⟨137, false, (112387/200000)⟩] ++ state33
theorem checked34 : replayWithCorners facts clauses state33 steps34 = some state34 := by
  decide +kernel

def steps35 : List Step := [⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [4, 29, 11, 60, 61, 59, 34], ⟨579, true, (126891/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 4,8, true⟩, [37, 30, 14, 7, 63, 36, 1], ⟨478, true, (138539/1000000)⟩⟩, ⟨.polynomial 24, [80, 11, 62], ⟨14, true, (33619/100000)⟩⟩, ⟨.polynomial 42, [6, 30, 4], ⟨235, true, (7953/20000)⟩⟩, ⟨.polynomial 26, [7, 19, 70], ⟨237, true, (315917/1000000)⟩⟩, ⟨.polynomial 43, [53, 6, 72], ⟨156, false, (5137/8000)⟩⟩, ⟨.polynomial 29, [66, 4, 64], ⟨148, true, (324539/1000000)⟩⟩, ⟨.polynomial 30, [20, 6, 64], ⟨569, true, (8059/25000)⟩⟩]
def state35 : List Endpoint := [⟨569, true, (8059/25000)⟩, ⟨148, true, (324539/1000000)⟩, ⟨156, false, (5137/8000)⟩, ⟨237, true, (315917/1000000)⟩, ⟨235, true, (7953/20000)⟩, ⟨14, true, (33619/100000)⟩, ⟨478, true, (138539/1000000)⟩, ⟨579, true, (126891/1000000)⟩] ++ state34
theorem checked35 : replayWithCorners facts clauses state34 steps35 = some state35 := by
  decide +kernel

def kept36 : List Endpoint := [⟨569, true, (8059/25000)⟩, ⟨148, true, (324539/1000000)⟩, ⟨156, false, (5137/8000)⟩, ⟨237, true, (315917/1000000)⟩, ⟨235, true, (7953/20000)⟩, ⟨14, true, (33619/100000)⟩, ⟨478, true, (138539/1000000)⟩, ⟨356, true, (14137/100000)⟩, ⟨346, true, (37881/250000)⟩, ⟨26, true, (125153/1000000)⟩, ⟨157, true, (120683/1000000)⟩, ⟨137, false, (112387/200000)⟩, ⟨127, true, (120949/500000)⟩, ⟨126, true, (214273/1000000)⟩, ⟨567, true, (102469/1000000)⟩, ⟨67, true, (78501/500000)⟩, ⟨267, true, (111877/1000000)⟩, ⟨123, true, (355351/1000000)⟩, ⟨137, true, (166941/500000)⟩, ⟨25, true, (6188/15625)⟩, ⟨247, true, (90257/500000)⟩, ⟨13, true, (41887/200000)⟩, ⟨456, true, (3231/25000)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨125, false, (52059629949/63001000000)⟩, ⟨124, false, (220/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨38, false, (34863627/62750000)⟩, ⟨35, false, (220/251)⟩, ⟨679, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (31/251)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (268021/500000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨45, true, (279/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked36 : references state35 [0, 1, 2, 3, 4, 5, 6, 9, 10, 13, 14, 15, 16, 18, 21, 22, 23, 25, 27, 32, 34, 39, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90] = some kept36 := by decide +kernel

def steps36 : List Step := [⟨.polynomial 44, [55, 42, 21, 7, 23], ⟨36, true, (13427/125000)⟩⟩, ⟨.polynomial 31, [18, 42, 4, 43, 12], ⟨236, true, (55547/500000)⟩⟩, ⟨.polynomial 45, [21, 48, 56, 6, 33], ⟨245, true, (182381/1000000)⟩⟩, ⟨.polynomial 6, [59, 48, 8, 20, 29], ⟨13, true, (41987/200000)⟩⟩, ⟨.polynomial 33, [0, 39, 9, 22, 28], ⟨17, true, (150339/1000000)⟩⟩, ⟨.polynomial 12, [47, 25, 46, 54, 23, 53, 32], ⟨167, true, (74009/500000)⟩⟩, ⟨.polynomial 35, [25, 24, 53, 2, 58, 23, 29], ⟨27, true, (210839/1000000)⟩⟩, ⟨.polynomial 36, [4, 49, 29, 24, 55, 50, 31], ⟨256, true, (18173/125000)⟩⟩]
def state36 : List Endpoint := [⟨256, true, (18173/125000)⟩, ⟨27, true, (210839/1000000)⟩, ⟨167, true, (74009/500000)⟩, ⟨17, true, (150339/1000000)⟩, ⟨13, true, (41987/200000)⟩, ⟨245, true, (182381/1000000)⟩, ⟨236, true, (55547/500000)⟩, ⟨36, true, (13427/125000)⟩] ++ kept36
theorem checked36 : replayWithCorners facts clauses kept36 steps36 = some state36 := by
  decide +kernel

def steps37 : List Step := [⟨.polynomial 37, [5, 26, 46, 25, 55, 53, 31], ⟨247, true, (36163/200000)⟩⟩, ⟨.polynomial 15, [13, 44, 56, 54, 12, 48, 35], ⟨357, true, (20043/125000)⟩⟩, ⟨.polynomial 16, [3, 62, 57], ⟨25, true, (396839/1000000)⟩⟩, ⟨.polynomial 46, [10, 26, 52], ⟨37, true, (178709/500000)⟩⟩, ⟨.polynomial 17, [65, 7, 47], ⟨14, true, (336339/1000000)⟩⟩, ⟨.polynomial 18, [11, 61, 21], ⟨234, true, (177809/500000)⟩⟩, ⟨.polynomial 40, [12, 30, 55], ⟨237, true, (315971/1000000)⟩⟩, ⟨.polynomial 19, [57, 56, 9], ⟨137, true, (167009/500000)⟩⟩]
def state37 : List Endpoint := [⟨137, true, (167009/500000)⟩, ⟨237, true, (315971/1000000)⟩, ⟨234, true, (177809/500000)⟩, ⟨14, true, (336339/1000000)⟩, ⟨37, true, (178709/500000)⟩, ⟨25, true, (396839/1000000)⟩, ⟨357, true, (20043/125000)⟩, ⟨247, true, (36163/200000)⟩] ++ state36
theorem checked37 : replayWithCorners facts clauses state36 steps37 = some state37 := by
  decide +kernel

def steps38 : List Step := [⟨.polynomial 20, [26, 30, 10], ⟨156, true, (37117/100000)⟩⟩, ⟨.polynomial 21, [3], ⟨123, true, (177809/500000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,1, false⟩, [48, 58, 68, 17, 5, 63, 19], ⟨146, true, (388357/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 2,6, false⟩, [48, 54, 14, 72, 28, 67, 32], ⟨267, true, (111949/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,7, true⟩, [47, 28, 68, 18, 13, 8, 73], ⟨67, true, (157313/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,7, false⟩, [48, 29, 69, 19, 68, 11, 59], ⟨567, true, (102489/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 3,4, false⟩, [47, 32, 34, 69, 8, 68, 67], ⟨347, true, (221611/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 4,6, true⟩, [48, 33, 35, 70, 71, 45, 4], ⟨467, true, (2737/20000)⟩⟩]
def state38 : List Endpoint := [⟨467, true, (2737/20000)⟩, ⟨347, true, (221611/1000000)⟩, ⟨567, true, (102489/1000000)⟩, ⟨67, true, (157313/1000000)⟩, ⟨267, true, (111949/1000000)⟩, ⟨146, true, (388357/1000000)⟩, ⟨123, true, (177809/500000)⟩, ⟨156, true, (37117/100000)⟩] ++ state37
theorem checked38 : replayWithCorners facts clauses state37 steps38 = some state38 := by
  decide +kernel

def steps39 : List Step := [⟨.barycentric ⟨(3,4,1), 6, 2,1, true⟩, [48, 5, 66, 32, 6, 73], ⟨126, true, (214443/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 0,1, true⟩, [49, 60, 9, 2, 21, 12], ⟨17, true, (9403/62500)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 2,1, true⟩, [50, 61, 10, 3, 8, 75], ⟨127, true, (242009/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 3,1, false⟩, [51, 62, 11, 4, 51], ⟨137, false, (140471/250000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,1, false⟩, [52, 63, 12, 5, 71, 67], ⟨157, true, (60351/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 0,2, false⟩, [52, 12, 71, 36, 86, 18, 85], ⟨26, true, (62619/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 4,1, true⟩, [53, 13, 72, 37, 54, 69], ⟨146, false, (31451/50000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 2,3, false⟩, [3, 25, 72, 73, 13, 16], ⟨236, true, (111157/1000000)⟩⟩]
def state39 : List Endpoint := [⟨236, true, (111157/1000000)⟩, ⟨146, false, (31451/50000)⟩, ⟨26, true, (62619/500000)⟩, ⟨157, true, (60351/500000)⟩, ⟨137, false, (140471/250000)⟩, ⟨127, true, (242009/1000000)⟩, ⟨17, true, (9403/62500)⟩, ⟨126, true, (214443/1000000)⟩] ++ state38
theorem checked39 : replayWithCorners facts clauses state38 steps39 = some state39 := by
  decide +kernel

def steps40 : List Step := [⟨.barycentric ⟨(3,7,1), 6, 3,4, false⟩, [4, 26, 73, 74, 77, 9], ⟨346, true, (75773/500000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 3,5, false⟩, [5, 27, 74, 75, 76, 23], ⟨356, true, (70703/500000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 4,8, true⟩, [6, 28, 75, 76, 78, 35, 40], ⟨468, true, (6943/50000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [4, 29, 11, 70, 71, 69, 35], ⟨579, true, (12691/100000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 4,8, true⟩, [38, 30, 14, 7, 73, 37, 1], ⟨478, true, (8661/62500)⟩⟩, ⟨.polynomial 24, [90, 11, 72], ⟨14, true, (5257/15625)⟩⟩, ⟨.polynomial 42, [6, 30, 4], ⟨235, true, (397947/1000000)⟩⟩, ⟨.polynomial 26, [7, 19, 80], ⟨237, true, (158053/500000)⟩⟩]
def state40 : List Endpoint := [⟨237, true, (158053/500000)⟩, ⟨235, true, (397947/1000000)⟩, ⟨14, true, (5257/15625)⟩, ⟨478, true, (8661/62500)⟩, ⟨579, true, (12691/100000)⟩, ⟨468, true, (6943/50000)⟩, ⟨356, true, (70703/500000)⟩, ⟨346, true, (75773/500000)⟩] ++ state39
theorem checked40 : replayWithCorners facts clauses state39 steps40 = some state40 := by
  decide +kernel

def kept41 : List Endpoint := [⟨237, true, (158053/500000)⟩, ⟨235, true, (397947/1000000)⟩, ⟨14, true, (5257/15625)⟩, ⟨478, true, (8661/62500)⟩, ⟨579, true, (12691/100000)⟩, ⟨356, true, (70703/500000)⟩, ⟨346, true, (75773/500000)⟩, ⟨26, true, (62619/500000)⟩, ⟨157, true, (60351/500000)⟩, ⟨137, false, (140471/250000)⟩, ⟨127, true, (242009/1000000)⟩, ⟨126, true, (214443/1000000)⟩, ⟨567, true, (102489/1000000)⟩, ⟨67, true, (157313/1000000)⟩, ⟨267, true, (111949/1000000)⟩, ⟨123, true, (177809/500000)⟩, ⟨137, true, (167009/500000)⟩, ⟨25, true, (396839/1000000)⟩, ⟨247, true, (36163/200000)⟩, ⟨13, true, (41987/200000)⟩, ⟨456, true, (3231/25000)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨125, false, (52059629949/63001000000)⟩, ⟨124, false, (220/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨38, false, (34863627/62750000)⟩, ⟨35, false, (220/251)⟩, ⟨679, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (31/251)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (268021/500000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨45, true, (279/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked41 : references state40 [0, 1, 2, 3, 4, 6, 7, 10, 11, 12, 13, 15, 18, 19, 20, 22, 24, 29, 31, 36, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97] = some kept41 := by decide +kernel

def steps41 : List Step := [⟨.polynomial 43, [21, 5, 40], ⟨156, false, (642089/1000000)⟩⟩, ⟨.polynomial 29, [34, 4, 32], ⟨148, true, (10143/31250)⟩⟩, ⟨.polynomial 30, [14, 6, 32], ⟨569, true, (322399/1000000)⟩⟩, ⟨.polynomial 44, [56, 43, 22, 8, 24], ⟨36, true, (21501/200000)⟩⟩, ⟨.polynomial 31, [19, 43, 4, 44, 13], ⟨236, true, (5559/50000)⟩⟩, ⟨.polynomial 45, [22, 49, 57, 6, 34], ⟨245, true, (18259/100000)⟩⟩, ⟨.polynomial 6, [60, 49, 8, 21, 30], ⟨13, true, (105071/500000)⟩⟩, ⟨.polynomial 33, [0, 40, 9, 23, 29], ⟨17, true, (9407/62500)⟩⟩]
def state41 : List Endpoint := [⟨17, true, (9407/62500)⟩, ⟨13, true, (105071/500000)⟩, ⟨245, true, (18259/100000)⟩, ⟨236, true, (5559/50000)⟩, ⟨36, true, (21501/200000)⟩, ⟨569, true, (322399/1000000)⟩, ⟨148, true, (10143/31250)⟩, ⟨156, false, (642089/1000000)⟩] ++ kept41
theorem checked41 : replayWithCorners facts clauses kept41 steps41 = some state41 := by
  decide +kernel

def steps42 : List Step := [⟨.polynomial 12, [48, 26, 47, 55, 24, 54, 33], ⟨167, true, (1851/12500)⟩⟩, ⟨.polynomial 35, [26, 25, 54, 2, 59, 24, 30], ⟨27, true, (105629/500000)⟩⟩, ⟨.polynomial 36, [4, 50, 30, 25, 56, 51, 32], ⟨256, true, (72723/500000)⟩⟩, ⟨.polynomial 37, [5, 27, 47, 26, 56, 54, 32], ⟨247, true, (180951/1000000)⟩⟩, ⟨.polynomial 15, [13, 45, 57, 55, 12, 49, 36], ⟨357, true, (80201/500000)⟩⟩, ⟨.polynomial 16, [3, 63, 58], ⟨25, true, (198629/500000)⟩⟩, ⟨.polynomial 46, [10, 27, 53], ⟨37, true, (178909/500000)⟩⟩, ⟨.polynomial 17, [66, 7, 48], ⟨14, true, (5258/15625)⟩⟩]
def state42 : List Endpoint := [⟨14, true, (5258/15625)⟩, ⟨37, true, (178909/500000)⟩, ⟨25, true, (198629/500000)⟩, ⟨357, true, (80201/500000)⟩, ⟨247, true, (180951/1000000)⟩, ⟨256, true, (72723/500000)⟩, ⟨27, true, (105629/500000)⟩, ⟨167, true, (1851/12500)⟩] ++ state41
theorem checked42 : replayWithCorners facts clauses state41 steps42 = some state42 := by
  decide +kernel

def steps43 : List Step := [⟨.polynomial 18, [11, 62, 22], ⟨234, true, (177863/500000)⟩⟩, ⟨.polynomial 40, [12, 31, 56], ⟨237, true, (316129/1000000)⟩⟩, ⟨.polynomial 19, [58, 57, 9], ⟨137, true, (1044/3125)⟩⟩, ⟨.polynomial 20, [27, 31, 10], ⟨156, true, (371271/1000000)⟩⟩, ⟨.polynomial 21, [3], ⟨123, true, (177863/500000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,1, false⟩, [49, 59, 69, 17, 5, 64, 19], ⟨146, true, (388411/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 2,6, false⟩, [49, 55, 14, 73, 29, 68, 33], ⟨267, true, (5599/50000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,7, true⟩, [48, 29, 69, 18, 13, 8, 74], ⟨67, true, (15747/100000)⟩⟩]
def state43 : List Endpoint := [⟨67, true, (15747/100000)⟩, ⟨267, true, (5599/50000)⟩, ⟨146, true, (388411/1000000)⟩, ⟨123, true, (177863/500000)⟩, ⟨156, true, (371271/1000000)⟩, ⟨137, true, (1044/3125)⟩, ⟨237, true, (316129/1000000)⟩, ⟨234, true, (177863/500000)⟩] ++ state42
theorem checked43 : replayWithCorners facts clauses state42 steps43 = some state43 := by
  decide +kernel

def steps44 : List Step := [⟨.barycentric ⟨(2,3,4), 6, 5,7, false⟩, [49, 30, 70, 19, 69, 11, 60], ⟨567, true, (102497/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 3,4, false⟩, [48, 33, 35, 70, 8, 69, 68], ⟨347, true, (221633/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 4,6, true⟩, [49, 34, 36, 71, 72, 46, 4], ⟨467, true, (6843/50000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 2,1, true⟩, [49, 5, 67, 33, 6, 74], ⟨126, true, (214513/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 0,1, true⟩, [50, 61, 9, 2, 21, 12], ⟨17, true, (941/6250)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 2,1, true⟩, [51, 62, 10, 3, 8, 76], ⟨127, true, (242059/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 3,1, false⟩, [52, 63, 11, 4, 52], ⟨137, false, (280931/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,1, false⟩, [53, 64, 12, 5, 72, 68], ⟨157, true, (120711/1000000)⟩⟩]
def state44 : List Endpoint := [⟨157, true, (120711/1000000)⟩, ⟨137, false, (280931/500000)⟩, ⟨127, true, (242059/1000000)⟩, ⟨17, true, (941/6250)⟩, ⟨126, true, (214513/1000000)⟩, ⟨467, true, (6843/50000)⟩, ⟨347, true, (221633/1000000)⟩, ⟨567, true, (102497/1000000)⟩] ++ state43
theorem checked44 : replayWithCorners facts clauses state43 steps44 = some state44 := by
  decide +kernel

def steps45 : List Step := [⟨.barycentric ⟨(3,5,1), 6, 0,2, false⟩, [53, 12, 72, 37, 87, 18, 86], ⟨26, true, (125283/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 4,1, true⟩, [54, 13, 73, 38, 55, 70], ⟨146, false, (78623/125000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 2,3, false⟩, [3, 25, 73, 74, 13, 16], ⟨236, true, (55603/500000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 3,4, false⟩, [4, 26, 74, 75, 78, 9], ⟨346, true, (37889/250000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 3,5, false⟩, [5, 27, 75, 76, 77, 23], ⟨356, true, (141421/1000000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 4,8, true⟩, [6, 28, 76, 77, 79, 35, 40], ⟨468, true, (69437/500000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [4, 29, 11, 71, 72, 70, 35], ⟨579, true, (63459/500000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 4,8, true⟩, [38, 30, 14, 7, 74, 37, 1], ⟨478, true, (13859/100000)⟩⟩]
def state45 : List Endpoint := [⟨478, true, (13859/100000)⟩, ⟨579, true, (63459/500000)⟩, ⟨468, true, (69437/500000)⟩, ⟨356, true, (141421/1000000)⟩, ⟨346, true, (37889/250000)⟩, ⟨236, true, (55603/500000)⟩, ⟨146, false, (78623/125000)⟩, ⟨26, true, (125283/1000000)⟩] ++ state44
theorem checked45 : replayWithCorners facts clauses state44 steps45 = some state45 := by
  decide +kernel

def kept46 : List Endpoint := [⟨478, true, (13859/100000)⟩, ⟨579, true, (63459/500000)⟩, ⟨356, true, (141421/1000000)⟩, ⟨346, true, (37889/250000)⟩, ⟨236, true, (55603/500000)⟩, ⟨26, true, (125283/1000000)⟩, ⟨157, true, (120711/1000000)⟩, ⟨137, false, (280931/500000)⟩, ⟨127, true, (242059/1000000)⟩, ⟨17, true, (941/6250)⟩, ⟨126, true, (214513/1000000)⟩, ⟨567, true, (102497/1000000)⟩, ⟨67, true, (15747/100000)⟩, ⟨267, true, (5599/50000)⟩, ⟨123, true, (177863/500000)⟩, ⟨137, true, (1044/3125)⟩, ⟨25, true, (198629/500000)⟩, ⟨247, true, (180951/1000000)⟩, ⟨256, true, (72723/500000)⟩, ⟨13, true, (105071/500000)⟩, ⟨456, true, (3231/25000)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨125, false, (52059629949/63001000000)⟩, ⟨124, false, (220/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨38, false, (34863627/62750000)⟩, ⟨35, false, (220/251)⟩, ⟨679, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (31/251)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (268021/500000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨45, true, (279/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked46 : references state45 [0, 1, 3, 4, 5, 7, 8, 9, 10, 11, 12, 15, 16, 17, 19, 21, 26, 28, 29, 33, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94] = some kept46 := by decide +kernel

def steps46 : List Step := [⟨.polynomial 24, [51, 9, 33], ⟨14, true, (4207/12500)⟩⟩, ⟨.polynomial 42, [5, 19, 3], ⟨235, true, (398073/1000000)⟩⟩, ⟨.polynomial 26, [6, 15, 41], ⟨237, true, (158093/500000)⟩⟩, ⟨.polynomial 43, [24, 5, 43], ⟨156, false, (321037/500000)⟩⟩, ⟨.polynomial 29, [37, 4, 35], ⟨148, true, (32459/100000)⟩⟩, ⟨.polynomial 30, [16, 6, 35], ⟨569, true, (64483/200000)⟩⟩, ⟨.polynomial 44, [59, 46, 25, 8, 27], ⟨36, true, (53771/500000)⟩⟩, ⟨.polynomial 31, [21, 46, 4, 47, 14], ⟨236, true, (22243/200000)⟩⟩]
def state46 : List Endpoint := [⟨236, true, (22243/200000)⟩, ⟨36, true, (53771/500000)⟩, ⟨569, true, (64483/200000)⟩, ⟨148, true, (32459/100000)⟩, ⟨156, false, (321037/500000)⟩, ⟨237, true, (158093/500000)⟩, ⟨235, true, (398073/1000000)⟩, ⟨14, true, (4207/12500)⟩] ++ kept46
theorem checked46 : replayWithCorners facts clauses kept46 steps46 = some state46 := by
  decide +kernel

def steps47 : List Step := [⟨.polynomial 45, [24, 52, 60, 6, 37], ⟨245, true, (182689/1000000)⟩⟩, ⟨.polynomial 6, [63, 52, 8, 23, 33], ⟨13, true, (210229/1000000)⟩⟩, ⟨.polynomial 33, [0, 43, 9, 25, 32], ⟨17, true, (150587/1000000)⟩⟩, ⟨.polynomial 47, [1, 43, 60, 52, 37], ⟨139, true, (15927/125000)⟩⟩, ⟨.polynomial 12, [52, 29, 51, 59, 27, 58, 37], ⟨167, true, (37027/250000)⟩⟩, ⟨.polynomial 35, [29, 28, 58, 3, 63, 27, 34], ⟨27, true, (211467/1000000)⟩⟩, ⟨.polynomial 36, [5, 54, 34, 28, 60, 55, 36], ⟨256, true, (2273/15625)⟩⟩, ⟨.polynomial 37, [6, 30, 51, 29, 60, 58, 36], ⟨247, true, (181013/1000000)⟩⟩]
def state47 : List Endpoint := [⟨247, true, (181013/1000000)⟩, ⟨256, true, (2273/15625)⟩, ⟨27, true, (211467/1000000)⟩, ⟨167, true, (37027/250000)⟩, ⟨139, true, (15927/125000)⟩, ⟨17, true, (150587/1000000)⟩, ⟨13, true, (210229/1000000)⟩, ⟨245, true, (182689/1000000)⟩] ++ state46
theorem checked47 : replayWithCorners facts clauses state46 steps47 = some state47 := by
  decide +kernel

def steps48 : List Step := [⟨.polynomial 15, [14, 49, 61, 59, 13, 53, 40], ⟨357, true, (160427/1000000)⟩⟩, ⟨.polynomial 16, [3, 67, 62], ⟨25, true, (397467/1000000)⟩⟩, ⟨.polynomial 46, [11, 30, 57], ⟨37, true, (89503/250000)⟩⟩, ⟨.polynomial 17, [70, 8, 52], ⟨14, true, (336587/1000000)⟩⟩, ⟨.polynomial 18, [12, 66, 23], ⟨234, true, (355771/1000000)⟩⟩, ⟨.polynomial 40, [13, 34, 60], ⟨237, true, (63239/200000)⟩⟩, ⟨.polynomial 19, [62, 61, 9], ⟨137, true, (83527/250000)⟩⟩, ⟨.polynomial 20, [29, 34, 10], ⟨156, true, (92829/250000)⟩⟩]
def state48 : List Endpoint := [⟨156, true, (92829/250000)⟩, ⟨137, true, (83527/250000)⟩, ⟨237, true, (63239/200000)⟩, ⟨234, true, (355771/1000000)⟩, ⟨14, true, (336587/1000000)⟩, ⟨37, true, (89503/250000)⟩, ⟨25, true, (397467/1000000)⟩, ⟨357, true, (160427/1000000)⟩] ++ state47
theorem checked48 : replayWithCorners facts clauses state47 steps48 = some state48 := by
  decide +kernel

def steps49 : List Step := [⟨.polynomial 21, [3], ⟨123, true, (355771/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [54, 8, 75, 6, 74, 13, 57], ⟨179, true, (96651/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,1, false⟩, [54, 64, 74, 19, 6, 69, 21], ⟨146, true, (24277/62500)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 2,6, false⟩, [54, 60, 16, 78, 32, 73, 37], ⟨267, true, (22399/200000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,7, true⟩, [53, 31, 74, 20, 14, 9, 79], ⟨67, true, (157547/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,7, false⟩, [54, 32, 75, 21, 74, 12, 65], ⟨567, true, (102501/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 3,4, false⟩, [53, 36, 38, 75, 9, 74, 73], ⟨347, true, (110821/500000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 4,6, true⟩, [54, 37, 39, 76, 77, 51, 4], ⟨467, true, (27373/200000)⟩⟩]
def state49 : List Endpoint := [⟨467, true, (27373/200000)⟩, ⟨347, true, (110821/500000)⟩, ⟨567, true, (102501/1000000)⟩, ⟨67, true, (157547/1000000)⟩, ⟨267, true, (22399/200000)⟩, ⟨146, true, (24277/62500)⟩, ⟨179, true, (96651/1000000)⟩, ⟨123, true, (355771/1000000)⟩] ++ state48
theorem checked49 : replayWithCorners facts clauses state48 steps49 = some state49 := by
  decide +kernel

def kept50 : List Endpoint := [⟨467, true, (27373/200000)⟩, ⟨347, true, (110821/500000)⟩, ⟨567, true, (102501/1000000)⟩, ⟨67, true, (157547/1000000)⟩, ⟨267, true, (22399/200000)⟩, ⟨146, true, (24277/62500)⟩, ⟨179, true, (96651/1000000)⟩, ⟨123, true, (355771/1000000)⟩, ⟨156, true, (92829/250000)⟩, ⟨137, true, (83527/250000)⟩, ⟨237, true, (63239/200000)⟩, ⟨14, true, (336587/1000000)⟩, ⟨25, true, (397467/1000000)⟩, ⟨357, true, (160427/1000000)⟩, ⟨247, true, (181013/1000000)⟩, ⟨256, true, (2273/15625)⟩, ⟨167, true, (37027/250000)⟩, ⟨13, true, (210229/1000000)⟩, ⟨569, true, (64483/200000)⟩, ⟨148, true, (32459/100000)⟩, ⟨156, false, (321037/500000)⟩, ⟨478, true, (13859/100000)⟩, ⟨356, true, (141421/1000000)⟩, ⟨346, true, (37889/250000)⟩, ⟨456, true, (3231/25000)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨125, false, (52059629949/63001000000)⟩, ⟨124, false, (220/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨679, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (31/251)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (268021/500000)⟩, ⟨68, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨45, true, (279/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked50 : references state49 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 14, 15, 16, 17, 19, 22, 26, 27, 28, 32, 34, 35, 52, 53, 54, 55, 56, 57, 61, 62, 63, 64, 65, 66, 67, 68, 69, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 83, 84, 85, 86] = some kept50 := by decide +kernel

def steps50 : List Step := [⟨.barycentric ⟨(3,4,1), 6, 2,1, true⟩, [26, 5, 40, 23, 7, 47], ⟨126, true, (214541/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 0,1, true⟩, [27, 35, 10, 2, 18, 12], ⟨17, true, (9413/62500)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 2,1, true⟩, [28, 36, 11, 3, 9, 49], ⟨127, true, (242081/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 3,1, false⟩, [29, 37, 12, 4, 29], ⟨137, false, (561853/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,1, false⟩, [30, 38, 13, 5, 45, 42], ⟨157, true, (24143/200000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 4,1, true⟩, [30, 13, 45, 27, 31, 43], ⟨146, false, (628969/1000000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 2,3, false⟩, [2, 22, 45, 46, 13, 16], ⟨236, true, (55613/500000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 3,4, false⟩, [3, 23, 46, 47, 50, 8], ⟨346, true, (3789/25000)⟩⟩]
def state50 : List Endpoint := [⟨346, true, (3789/25000)⟩, ⟨236, true, (55613/500000)⟩, ⟨146, false, (628969/1000000)⟩, ⟨157, true, (24143/200000)⟩, ⟨137, false, (561853/1000000)⟩, ⟨127, true, (242081/1000000)⟩, ⟨17, true, (9413/62500)⟩, ⟨126, true, (214541/1000000)⟩] ++ kept50
theorem checked50 : replayWithCorners facts clauses kept50 steps50 = some state50 := by
  decide +kernel

def steps51 : List Step := [⟨.barycentric ⟨(3,7,1), 6, 3,5, false⟩, [4, 24, 47, 48, 49, 21], ⟨356, true, (141427/1000000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 4,8, true⟩, [5, 25, 48, 49, 51, 28, 30], ⟨468, true, (138879/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [4, 26, 10, 44, 45, 43, 28], ⟨579, true, (126921/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 4,8, true⟩, [31, 27, 13, 6, 47, 30, 1], ⟨478, true, (34649/250000)⟩⟩, ⟨.polynomial 24, [61, 10, 46], ⟨14, true, (10519/31250)⟩⟩, ⟨.polynomial 42, [6, 28, 4], ⟨235, true, (637/1600)⟩⟩, ⟨.polynomial 26, [7, 18, 53], ⟨237, true, (316221/1000000)⟩⟩, ⟨.polynomial 48, [60, 12, 10], ⟨125, true, (113949/250000)⟩⟩]
def state51 : List Endpoint := [⟨125, true, (113949/250000)⟩, ⟨237, true, (316221/1000000)⟩, ⟨235, true, (637/1600)⟩, ⟨14, true, (10519/31250)⟩, ⟨478, true, (34649/250000)⟩, ⟨579, true, (126921/1000000)⟩, ⟨468, true, (138879/1000000)⟩, ⟨356, true, (141427/1000000)⟩] ++ state50
theorem checked51 : replayWithCorners facts clauses state50 steps51 = some state51 := by
  decide +kernel

def steps52 : List Step := [⟨.polynomial 43, [41, 7, 56], ⟨156, false, (160517/250000)⟩⟩, ⟨.polynomial 29, [51, 5, 49], ⟨148, true, (81149/250000)⟩⟩, ⟨.polynomial 30, [20, 7, 49], ⟨569, true, (161211/500000)⟩⟩, ⟨.polynomial 44, [70, 59, 36, 10, 44], ⟨36, true, (53779/500000)⟩⟩, ⟨.polynomial 31, [27, 59, 5, 60, 16], ⟨236, true, (11123/100000)⟩⟩, ⟨.polynomial 45, [33, 65, 71, 7, 51], ⟨245, true, (36547/200000)⟩⟩, ⟨.polynomial 6, [74, 65, 9, 29, 50], ⟨13, true, (105133/500000)⟩⟩, ⟨.polynomial 33, [0, 57, 10, 32, 49], ⟨17, true, (7531/50000)⟩⟩]
def state52 : List Endpoint := [⟨17, true, (7531/50000)⟩, ⟨13, true, (105133/500000)⟩, ⟨245, true, (36547/200000)⟩, ⟨236, true, (11123/100000)⟩, ⟨36, true, (53779/500000)⟩, ⟨569, true, (161211/500000)⟩, ⟨148, true, (81149/250000)⟩, ⟨156, false, (160517/250000)⟩] ++ state51
theorem checked52 : replayWithCorners facts clauses state51 steps52 = some state52 := by
  decide +kernel

def kept53 : List Endpoint := [⟨17, true, (7531/50000)⟩, ⟨245, true, (36547/200000)⟩, ⟨236, true, (11123/100000)⟩, ⟨36, true, (53779/500000)⟩, ⟨569, true, (161211/500000)⟩, ⟨148, true, (81149/250000)⟩, ⟨156, false, (160517/250000)⟩, ⟨125, true, (113949/250000)⟩, ⟨237, true, (316221/1000000)⟩, ⟨235, true, (637/1600)⟩, ⟨579, true, (126921/1000000)⟩, ⟨346, true, (3789/25000)⟩, ⟨157, true, (24143/200000)⟩, ⟨127, true, (242081/1000000)⟩, ⟨126, true, (214541/1000000)⟩, ⟨67, true, (157547/1000000)⟩, ⟨267, true, (22399/200000)⟩, ⟨179, true, (96651/1000000)⟩, ⟨123, true, (355771/1000000)⟩, ⟨137, true, (83527/250000)⟩, ⟨247, true, (181013/1000000)⟩, ⟨456, true, (3231/25000)⟩, ⟨134, false, (220/251)⟩, ⟨125, false, (52059629949/63001000000)⟩, ⟨124, false, (220/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨679, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (31/251)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (268021/500000)⟩, ⟨68, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩]
theorem retainChecked53 : references state52 [0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 13, 16, 19, 21, 23, 27, 28, 30, 31, 33, 38, 48, 50, 51, 52, 53, 55, 58, 61, 62, 63, 64, 65, 67, 68, 69, 70, 71, 72, 73] = some kept53 := by decide +kernel

def steps53 : List Step := [⟨.polynomial 12, [31, 20, 30, 37, 19, 36, 25], ⟨167, true, (3703/25000)⟩⟩, ⟨.polynomial 36, [2, 32, 22, 19, 37, 33, 23], ⟨256, true, (36371/250000)⟩⟩, ⟨.polynomial 15, [11, 29, 37, 35, 10, 31, 26], ⟨357, true, (160437/1000000)⟩⟩, ⟨.polynomial 49, [10, 29, 17, 13, 1, 20, 9], ⟨279, true, (16291/125000)⟩⟩, ⟨.polynomial 46, [7, 19, 34], ⟨37, true, (71621/200000)⟩⟩, ⟨.polynomial 17, [44, 5, 32], ⟨14, true, (16831/50000)⟩⟩, ⟨.polynomial 18, [8, 42, 17], ⟨234, true, (35579/100000)⟩⟩, ⟨.polynomial 40, [9, 23, 37], ⟨237, true, (12649/40000)⟩⟩]
def state53 : List Endpoint := [⟨237, true, (12649/40000)⟩, ⟨234, true, (35579/100000)⟩, ⟨14, true, (16831/50000)⟩, ⟨37, true, (71621/200000)⟩, ⟨279, true, (16291/125000)⟩, ⟨357, true, (160437/1000000)⟩, ⟨256, true, (36371/250000)⟩, ⟨167, true, (3703/25000)⟩] ++ kept53
theorem checked53 : replayWithCorners facts clauses kept53 steps53 = some state53 := by
  decide +kernel

def steps54 : List Step := [⟨.polynomial 19, [39, 38, 7], ⟨137, true, (8353/25000)⟩⟩, ⟨.polynomial 21, [2], ⟨123, true, (35579/100000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,7, false⟩, [35, 21, 46, 12, 45, 7, 38], ⟨567, true, (51251/500000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 3,4, false⟩, [34, 23, 24, 46, 4, 45, 44], ⟨347, true, (110823/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 3,1, false⟩, [34, 39, 3, 0, 34], ⟨137, false, (561849/1000000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 2,3, false⟩, [0, 12, 43, 44, 3, 5], ⟨236, true, (22247/200000)⟩⟩]
def state54 : List Endpoint := [⟨236, true, (22247/200000)⟩, ⟨137, false, (561849/1000000)⟩, ⟨347, true, (110823/500000)⟩, ⟨567, true, (51251/500000)⟩, ⟨123, true, (35579/100000)⟩, ⟨137, true, (8353/25000)⟩] ++ state53
theorem checked54 : replayWithCorners facts clauses state53 steps54 = some state54 := by
  decide +kernel

def factor0 : Polynomial := [(1,[5]), (-1,[0]), ((-16831/50000),[])]
def factor1 : Polynomial := [(-1,[11]), (-1,[5, 10]), (1,[5]), (1,[3, 10]), ((-81149/250000),[])]
def factor2 : Polynomial := [(1,[2, 7]), (-1,[1, 7]), ((-22247/200000),[])]
def factor3 : Polynomial := [(-1,[6, 13]), (1,[6]), (1,[4, 13]), (1,[7, 12]), (-1,[4, 7]), (-1,[12]), ((-161211/500000),[])]
def factor4 : Polynomial := [(1,[2, 9]), (-1,[1, 9]), ((-12649/40000),[])]
def factor5 : Polynomial := [(-1,[6, 9]), (1,[2, 9]), (1,[7, 8]), (-1,[2, 7]), ((-93/1000),[])]
def factor6 : Polynomial := [(-1,[6, 9]), (1,[6]), (1,[4, 9]), (1,[7, 8]), (-1,[4, 7]), (-1,[8]), ((-51251/500000),[])]
def factor7 : Polynomial := [(1,[4, 9]), (-1,[2, 9]), (-1,[8]), (1,[2]), ((-160437/1000000),[])]
def factor8 : Polynomial := [(1,[8, 13]), (-1,[1, 13]), (-1,[9, 12]), (1,[1, 9]), ((-16291/125000),[])]
def factor9 : Polynomial := [(1,[6, 11]), (-1,[0, 6]), (-1,[7, 10]), (1,[0, 10]), ((-93/1000),[])]
def factor10 : Polynomial := [(-1,[7]), (1,[1, 7]), (1,[3, 6]), (-1,[1, 3]), ((-93/1000),[])]
def factor11 : Polynomial := [(1,[4, 9]), (-1,[1, 9]), (-1,[8]), (1,[1]), ((-93/1000),[])]
def factor12 : Polynomial := [(1,[2, 9]), (-1,[0, 2]), (1,[0, 8]), ((-71621/200000),[])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12]
theorem coordinateFactors_hold (_p : UpperPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state54, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
  · have he := hb (⟨14, true, (16831/50000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,1) true hs (by decide) (by decide +kernel)
    change (((16831/50000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,1)) at he
    rw [← hsg] at he
    unfold factor0
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨148, true, (81149/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,8) true hs (by decide) (by decide +kernel)
    change (((81149/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,8)) at he
    rw [← hsg] at he
    unfold factor1
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨236, true, (22247/200000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,6) true hs (by decide) (by decide +kernel)
    change (((22247/200000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,6)) at he
    rw [← hsg] at he
    unfold factor2
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨569, true, (161211/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,6,9) false hs (by decide) (by decide +kernel)
    change (((161211/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,6,9)) at he
    rw [← hsg] at he
    unfold factor3
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨237, true, (12649/40000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,7) true hs (by decide) (by decide +kernel)
    change (((12649/40000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,7)) at he
    rw [← hsg] at he
    unfold factor4
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨367, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,6,7) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,6,7)) at he
    rw [← hsg] at he
    unfold factor5
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨567, true, (51251/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,6,7) false hs (by decide) (by decide +kernel)
    change (((51251/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,6,7)) at he
    rw [← hsg] at he
    unfold factor6
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨357, true, (160437/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,5,7) true hs (by decide) (by decide +kernel)
    change (((160437/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,5,7)) at he
    rw [← hsg] at he
    unfold factor7
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨279, true, (16291/125000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,7,9) true hs (by decide) (by decide +kernel)
    change (((16291/125000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,7,9)) at he
    rw [← hsg] at he
    unfold factor8
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨68, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,6,8) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,6,8)) at he
    rw [← hsg] at he
    unfold factor9
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨246, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,6) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,6)) at he
    rw [← hsg] at he
    unfold factor10
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨257, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,5,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,5,7)) at he
    rw [← hsg] at he
    unfold factor11
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨37, true, (71621/200000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,7) true hs (by decide) (by decide +kernel)
    change (((71621/200000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,7)) at he
    rw [← hsg] at he
    unfold factor12
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]

def terminalBox : Box := [((31/251),(4319/8000)), ((31/251),(470329/1000000)), ((268023/500000),(220/251)), ((268021/500000),(220/251)), ((268023/500000),(220/251)), ((268021/500000),(220/251)), ((188667/500000),(723681/1000000)), ((36931/250000),(455577/1000000)), ((253833/1000000),(347779/500000)), ((21703/50000),(156699/200000)), ((176879/250000),1), ((31/251),(551899/1000000)), ((31/251),(498187/1000000)), ((353761/500000),1)]

def box0 : Box := [((31/251),(4319/8000)), ((31/251),(470329/1000000)), ((268023/500000),(220/251)), ((268021/500000),(220/251)), ((268023/500000),(220/251)), ((268021/500000),(220/251)), ((92477/250000),(146107/200000)), ((36931/250000),(28807/62500)), ((4931/20000),(358029/500000)), ((10499/25000),(156699/200000)), ((176879/250000),1), ((31/251),(551899/1000000)), ((31/251),(498187/1000000)), ((353761/500000),1)]
def cutGroup0 : List Cut := [⟨0,0,false,(4319/8000)⟩, ⟨1,11,false,(551899/1000000)⟩, ⟨2,7,true,(36931/250000)⟩, ⟨3,12,false,(498187/1000000)⟩, ⟨4,9,true,(10499/25000)⟩, ⟨5,6,false,(146107/200000)⟩, ⟨6,8,false,(179787/250000)⟩, ⟨7,8,false,(358029/500000)⟩]
theorem cutCheck0 : refineBox coordinateFactors BoundsRppmmmppm.Stage1.terminalBox cutGroup0 = some box0 := by
  decide +kernel

def cutGroup1 : List Cut := [⟨8,8,true,(253833/1000000)⟩, ⟨9,7,false,(455659/1000000)⟩, ⟨10,6,true,(188667/500000)⟩, ⟨11,8,false,(347779/500000)⟩, ⟨12,9,true,(21703/50000)⟩, ⟨5,6,false,(723681/1000000)⟩, ⟨9,7,false,(455577/1000000)⟩]
theorem cutCheck1 : refineBox coordinateFactors box0 cutGroup1 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : UpperPlacement a h b c e f X) (hbox : BoundsRppmmmppm.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state54, e.Holds (areaVars W)) :
    terminalBox.Holds (coords a h b c e f X) := by
  have hf := coordinateFactors_hold p hs hb
  have hbox := refineBox_sound hbox hf cutCheck0
  have hbox := refineBox_sound hbox hf cutCheck1
  exact hbox

theorem phaseOne_box (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 1 5)
    (hbox : BoundsRppmmmppm.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hEHP : OrientHolds true (Bracket.eval W (4,1,6)))
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds false (Bracket.eval W (0,5,7)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAEQ : OrientHolds true (Bracket.eval W (0,4,7)))
    (hAPR : OrientHolds true (Bracket.eval W (0,6,8)))
    (hBEP : OrientHolds false (Bracket.eval W (2,4,6)))
    (hBFQ : OrientHolds true (Bracket.eval W (2,5,7))) : terminalBox.Holds (coords a h b c e f X) := by
  have hs := signs_hold p hc hbox hEHP hEHQ hAFP hAFQ hAEP hAEQ hAPR hBEP hBFQ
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
  exact coordinate_bounds p hbox hs hstate54


end Stage0

namespace Stage1

def facts : List SFact := [Bracket.fact (1,8,7) true, Bracket.fact (7,9,4) false, Bracket.fact (7,8,0) false, Bracket.fact (5,6,2) false, Bracket.fact (7,8,5) true, Bracket.fact (6,9,8) false, Bracket.fact (1,6,8) true, Bracket.fact (6,0,3) true, Bracket.fact (7,0,9) false, Bracket.fact (2,7,4) false, Bracket.fact (5,6,8) true, Bracket.fact (4,6,9) false, Bracket.fact (2,7,8) false, Bracket.fact (2,1,7) false, Bracket.fact (2,1,6) false, Bracket.fact (0,6,9) true, Bracket.fact (0,3,7) true, Bracket.fact (4,1,6) true, Bracket.fact (4,1,7) true, Bracket.fact (0,5,6) false, Bracket.fact (0,5,7) false, Bracket.fact (0,4,6) false, Bracket.fact (0,4,7) true, Bracket.fact (0,6,8) true, Bracket.fact (2,4,6) false, Bracket.fact (2,5,7) true] ++ base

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
    (hBEP : OrientHolds false (Bracket.eval W (2,4,6)))
    (hBFQ : OrientHolds true (Bracket.eval W (2,5,7))) : AllHold (SFact.Holds W) facts := by
  have hP := p.upper_in_radial_octagon 0 p.upperP
  have hQ := p.upper_in_radial_octagon 1 p.upperQ
  let tb0 := Bracket.fact (4,1,6) true :: Bracket.fact (4,1,7) true :: Bracket.fact (0,5,6) false :: Bracket.fact (0,5,7) false :: Bracket.fact (0,4,6) false :: Bracket.fact (0,4,7) true :: Bracket.fact (0,6,8) true :: Bracket.fact (2,4,6) false :: Bracket.fact (2,5,7) true :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,6) true hEHP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) true hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) false hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,7) false hAFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,6) false hAEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,7) true hAEQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,8) true hAPR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,4,6) false hBEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,5,7) true hBFQ, base_holds p hc⟩⟩⟩⟩⟩⟩⟩⟩⟩
  have hf0 : SFact.Holds W (Bracket.fact (0,3,7) true) := by
    apply Bracket.fact_intro (0,3,7) true
    have hl := p.domain.abs_clearance (a := 0) (b := 3) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 7 false
            [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((-88938086477/2008000000000))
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
            [(-1,[6, 13]), (1,[0, 6]), (1,[7, 12]), (-1,[0, 12])] ((-13788844429699/251000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb2 := (Bracket.fact (0,6,9) true) :: tb1
  have ht2 : AllHold (SFact.Holds W) tb2 :=
    List.forall_mem_cons.mpr ⟨hf1,ht1⟩
  have hf2 : SFact.Holds W (Bracket.fact (2,1,6) false) := by
    apply Bracket.fact_intro (2,1,6) false
    have hl := p.domain.abs_clearance (a := 2) (b := 1) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 1 6 true
            [(-1,[1, 7]), (-1,[5, 6]), (1,[1, 5])] ((754925204951/62750000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb3 := (Bracket.fact (2,1,6) false) :: tb2
  have ht3 : AllHold (SFact.Holds W) tb3 :=
    List.forall_mem_cons.mpr ⟨hf2,ht2⟩
  have hf3 : SFact.Holds W (Bracket.fact (2,1,7) false) := by
    apply Bracket.fact_intro (2,1,7) false
    have hl := p.domain.abs_clearance (a := 2) (b := 1) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 1 7 true
            [(-1,[1, 9]), (-1,[5, 8]), (1,[1, 5])] ((-180639122037/12550000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb4 := (Bracket.fact (2,1,7) false) :: tb3
  have ht4 : AllHold (SFact.Holds W) tb4 :=
    List.forall_mem_cons.mpr ⟨hf3,ht3⟩
  have hf4 : SFact.Holds W (Bracket.fact (2,7,8) false) := by
    apply Bracket.fact_intro (2,7,8) false
    have hl := p.domain.abs_clearance (a := 2) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 7 8 true
            [(1,[8, 11]), (-1,[1, 11]), (-1,[9, 10]), (1,[1, 9])] ((7808553395091/125500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb5 := (Bracket.fact (2,7,8) false) :: tb4
  have ht5 : AllHold (SFact.Holds W) tb5 :=
    List.forall_mem_cons.mpr ⟨hf4,ht4⟩
  have hf5 : SFact.Holds W (Bracket.fact (4,6,9) false) := by
    apply Bracket.fact_intro (4,6,9) false
    have hl := p.domain.abs_clearance (a := 4) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 6 9 true
            [(1,[6, 13]), (-1,[3, 6]), (-1,[13]), (-1,[7, 12]), (1,[7]), (1,[3, 12])] ((-17552313033/200000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb6 := (Bracket.fact (4,6,9) false) :: tb5
  have ht6 : AllHold (SFact.Holds W) tb6 :=
    List.forall_mem_cons.mpr ⟨hf5,ht5⟩
  have hf6 : SFact.Holds W (Bracket.fact (5,6,8) true) := by
    apply Bracket.fact_intro (5,6,8) true
    have hl := p.domain.abs_clearance (a := 5) (b := 6) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 6 8 false
            [(-1,[6, 11]), (1,[6]), (1,[4, 11]), (1,[7, 10]), (-1,[4, 7]), (-1,[10])] ((3792120322923/50200000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb7 := (Bracket.fact (5,6,8) true) :: tb6
  have ht7 : AllHold (SFact.Holds W) tb7 :=
    List.forall_mem_cons.mpr ⟨hf6,ht6⟩
  let tb15 := (Bracket.fact (7,8,0) false) :: (Bracket.fact (5,6,2) false) :: (Bracket.fact (7,8,5) true) :: (Bracket.fact (6,9,8) false) :: (Bracket.fact (1,6,8) true) :: (Bracket.fact (6,0,3) true) :: (Bracket.fact (7,0,9) false) :: (Bracket.fact (2,7,4) false) :: tb7
  have ht15 : AllHold (SFact.Holds W) tb15 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨4, .hull 5, .central true, .hull 4, false, false⟩, ⟨6, .central true, .hull 2, .hull 3, false, false⟩, ⟨2, .hull 6, .central false, .hull 5, false, true⟩, ⟨3, .central false, .hull 4, .hull 5, false, true⟩, ⟨3, .central false, .hull 3, .hull 5, false, false⟩, ⟨5, .hull 6, .central true, .hull 4, false, true⟩, ⟨1, .hull 4, .central false, .hull 3, false, false⟩, ⟨0, .central true, .hull 3, .hull 4, false, false⟩]) ht7 (by rfl)
  let tb16 := (Bracket.fact (7,9,4) false) :: tb15
  have ht16 : AllHold (SFact.Holds W) tb16 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨4, .central true, .hull 2, .hull 3, false, false⟩]) ht15 (by rfl)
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

def seeds : List Endpoint := [⟨158, false, (26005028599/31500500000)⟩, ⟨149, false, (231979/500000)⟩, ⟨139, false, (84550049059677/125500000000000)⟩, ⟨137, false, (37006145915109/62750000000000)⟩, ⟨135, false, (220/251)⟩, ⟨349, false, (26005013037/31500500000)⟩, ⟨134, false, (220/251)⟩, ⟨125, false, (52059629949/63001000000)⟩, ⟨124, false, (220/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (41123572586767/62750000000000)⟩, ⟨38, false, (27630781/50200000)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (420806139/504008000)⟩, ⟨25, false, (1384731543299/2008000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨148, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨137, true, (279/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (31/251)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (268021/500000)⟩, ⟨245, true, (10941370051/63001000000)⟩, ⟨237, true, (279/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨235, true, (279/1000)⟩, ⟨234, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨14, true, (279/1000)⟩, ⟨45, true, (279/1000)⟩, ⟨37, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨34, true, (21626427413233/62750000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : UpperPlacement a h b c e f X) (hbox : Stage0.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (5,1,8) true (26005028599/31500500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 1 8 true
              [(-1,[4, 11]), (-1,[5, 10]), (1,[4, 5]), (1,[10])] ((26005028599/31500500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,1,9) false (231979/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 1 9 false
              [(1,[13]), (1,[5, 12]), (-1,[5]), (-1,[3, 12])] ((231979/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,1,9) false (84550049059677/125500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 1 9 false
              [(1,[2, 13]), (1,[5, 12]), (-1,[2, 5])] ((84550049059677/125500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,1,7) false (37006145915109/62750000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 1 7 false
              [(1,[2, 9]), (1,[5, 8]), (-1,[2, 5])] ((37006145915109/62750000000000))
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
    cap_seed hs (3,4,9) true (26005013037/31500500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 9 true
              [(1,[13]), (-1,[2, 13]), (-1,[3, 12]), (1,[2, 3])] ((26005013037/31500500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,1) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 1 true
              [(1,[5]), (-1,[2, 5]), (1,[2, 3])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,1) true (52059629949/63001000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 5 1 true
              [(1,[4, 5]), (-1,[1, 5]), (1,[1])] ((52059629949/63001000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,1) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 1 true
              [(1,[5]), (-1,[1, 5]), (1,[1, 3])] ((220/251))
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
    cap_seed hs (0,5,1) true (41580/63001) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 5 1 true
              [(1,[4, 5]), (-1,[0, 4])] ((41580/63001))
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
    cap_seed hs (0,4,5) true (41123572586767/62750000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 4 5 true
              [(1,[]), (-1,[0]), (-1,[3, 4]), (1,[0, 4])] ((41123572586767/62750000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,8) true (27630781/50200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 8 true
              [(1,[2, 11]), (-1,[0, 2]), (1,[0, 10])] ((27630781/50200000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,5) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 5 true
              [(1,[2]), (-1,[0, 2]), (1,[0, 4])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,4) true (420806139/504008000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 4 true
              [(1,[2, 3]), (-1,[0, 2]), (1,[0])] ((420806139/504008000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,5) true (1384731543299/2008000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 5 true
              [(1,[1]), (-1,[0, 1]), (1,[0, 4])] ((1384731543299/2008000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cost_seed p.domain hs (6,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (4,5,1) true (31/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 5 1 false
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
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 5 false
              [(-1,[]), (1,[2]), (1,[3, 4]), (-1,[2, 3])] ((-31/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,4,1) true (268021/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 1 false
              [(-1,[5]), (1,[1, 5]), (-1,[1, 3])] ((-268021/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (2,4,5) true (10941370051/63001000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 5 false
              [(-1,[]), (1,[1]), (1,[3, 4]), (-1,[1, 3])] ((-10941370051/63001000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,3,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,5) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,4) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,5) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,3,4) true (21626427413233/62750000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 4 false
              [(-1,[2, 3]), (1,[0, 2]), (-1,[0])] ((-21626427413233/62750000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def rel : Relation := Relation.fan (3,4,1) 7
def clause : Clause := [[(1,[134]), (-1,[347]), (-1,[147]), (-1,[137])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C0

namespace C1
def rel : Relation := Relation.plucker ⟨0,2,3,5,1⟩
def clause : Clause := [[(-1,[23, 15]), (1,[25, 13]), (-1,[12, 35])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.plucker ⟨3,0,2,4,1⟩
def clause : Clause := [[(-1,[23, 134]), (1,[34, 123]), (-1,[13, 234])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.plucker ⟨3,4,5,1,7⟩
def clause : Clause := [[(-1,[345, 137]), (-1,[134, 357]), (1,[347, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨3,4,1,6,7⟩
def clause : Clause := [[(-1,[134, 367]), (1,[346, 137]), (-1,[347, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨3,5,1,6,7⟩
def clause : Clause := [[(-1,[135, 367]), (1,[356, 137]), (-1,[357, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨5,0,2,3,7⟩
def clause : Clause := [[(1,[25, 357]), (-1,[35, 257]), (-1,[57, 235])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨1,0,2,3,4⟩
def clause : Clause := [[(-1,[12, 134]), (1,[13, 124]), (-1,[14, 123])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨1,0,3,5,9⟩
def clause : Clause := [[(-1,[13, 159]), (1,[15, 139]), (-1,[19, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨1,2,3,4,7⟩
def clause : Clause := [[(-1,[123, 147]), (-1,[124, 137]), (1,[127, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨1,3,4,5,7⟩
def clause : Clause := [[(1,[134, 157]), (-1,[135, 147]), (-1,[137, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.plucker ⟨7,0,3,4,1⟩
def clause : Clause := [[(-1,[37, 147]), (-1,[47, 137]), (1,[17, 347])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.six 0 2 3 5 1 7
def clause : Clause := [[(1,[135, 27]), (-1,[157, 23]), (-1,[137, 25]), (-1,[357, 12])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.six 0 3 2 4 5 7
def clause : Clause := [[(-1,[245, 37]), (-1,[457, 23]), (-1,[257, 34]), (1,[247, 35])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.six 2 4 3 1 6 7
def clause : Clause := [[(-1,[136, 247]), (1,[167, 234]), (-1,[367, 124]), (-1,[137, 246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.six 2 6 0 3 4 5
def clause : Clause := [[(1,[34, 256]), (-1,[345, 26]), (-1,[45, 236]), (-1,[35, 246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.six 2 7 0 3 4 5
def clause : Clause := [[(-1,[34, 257]), (-1,[345, 27]), (-1,[45, 237]), (1,[35, 247])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.six 4 1 2 3 5 7
def clause : Clause := [[(-1,[235, 147]), (1,[357, 124]), (-1,[257, 134]), (-1,[237, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.affine (0,2,5,7)
def clause : Clause := [[(1,[25]), (-1,[57]), (-1,[27]), (-1,[257])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.affine (0,4,1,7)
def clause : Clause := [[(1,[14]), (-1,[17]), (-1,[47]), (-1,[147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.affine (2,3,4,6)
def clause : Clause := [[(1,[234]), (-1,[246]), (-1,[236]), (-1,[346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.affine (3,1,6,7)
def clause : Clause := [[(-1,[136]), (-1,[367]), (1,[137]), (-1,[167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.affine (5,1,6,7)
def clause : Clause := [[(1,[156]), (-1,[567]), (-1,[157]), (-1,[167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def terms : SignedPoly := [(1,[(2,3,1)]),(-1,[(2,3,4)])]
def clause : Clause := [(terms.index facts).getD []]
end C23

namespace C24
def terms : SignedPoly := [(1,[(0,3,1)]),(-1,[(0,5,1)])]
def clause : Clause := [(terms.index facts).getD []]
end C24

namespace C25
def rel : Relation := Relation.fan (0,2,5) 7
def clause : Clause := [[(1,[25]), (-1,[27]), (-1,[257]), (-1,[57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.fan (0,3,7) 6
def clause : Clause := [[(1,[37]), (-1,[36]), (-1,[367]), (-1,[67])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.fan (0,4,1) 7
def clause : Clause := [[(1,[14]), (-1,[47]), (-1,[147]), (-1,[17])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.fan (2,3,4) 6
def clause : Clause := [[(1,[234]), (-1,[236]), (-1,[346]), (-1,[246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.fan (2,3,7) 6
def clause : Clause := [[(1,[237]), (-1,[236]), (-1,[367]), (-1,[267])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.fan (3,1,7) 6
def clause : Clause := [[(1,[137]), (-1,[136]), (-1,[167]), (-1,[367])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.fan (4,1,6) 7
def clause : Clause := [[(1,[146]), (-1,[147]), (-1,[167]), (-1,[467])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.fan (4,1,8) 7
def clause : Clause := [[(1,[148]), (-1,[147]), (-1,[178]), (-1,[478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.fan (5,6,9) 7
def clause : Clause := [[(1,[569]), (-1,[567]), (-1,[679]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.plucker ⟨3,2,1,6,7⟩
def clause : Clause := [[(-1,[123, 367]), (1,[236, 137]), (-1,[237, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.plucker ⟨1,0,3,4,7⟩
def clause : Clause := [[(-1,[13, 147]), (-1,[14, 137]), (1,[17, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.plucker ⟨1,2,3,4,6⟩
def clause : Clause := [[(-1,[123, 146]), (-1,[124, 136]), (1,[126, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.six 3 1 0 2 5 7
def clause : Clause := [[(-1,[25, 137]), (-1,[257, 13]), (-1,[57, 123]), (1,[27, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C37

namespace C38
def rel : Relation := Relation.six 3 1 2 4 5 6
def clause : Clause := [[(-1,[245, 136]), (-1,[456, 123]), (1,[256, 134]), (-1,[246, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C38

namespace C39
def rel : Relation := Relation.six 3 1 2 4 5 7
def clause : Clause := [[(-1,[245, 137]), (-1,[457, 123]), (-1,[257, 134]), (1,[247, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C39

namespace C40
def rel : Relation := Relation.six 3 1 2 4 6 7
def clause : Clause := [[(-1,[246, 137]), (-1,[467, 123]), (1,[267, 134]), (-1,[247, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C40

namespace C41
def rel : Relation := Relation.six 5 7 2 3 4 1
def clause : Clause := [[(-1,[234, 157]), (-1,[134, 257]), (1,[124, 357]), (-1,[123, 457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C41

namespace C42
def rel : Relation := Relation.affine (2,3,6,7)
def clause : Clause := [[(-1,[236]), (-1,[267]), (1,[237]), (-1,[367])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C42

namespace C43
def rel : Relation := Relation.affine (3,5,1,6)
def clause : Clause := [[(1,[135]), (-1,[136]), (-1,[356]), (-1,[156])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C43

namespace C44
def rel : Relation := Relation.fan (2,3,5) 6
def clause : Clause := [[(1,[235]), (-1,[236]), (-1,[356]), (-1,[256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C44

namespace C45
def rel : Relation := Relation.fan (3,5,1) 6
def clause : Clause := [[(1,[135]), (-1,[356]), (-1,[156]), (-1,[136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C45

namespace C46
def rel : Relation := Relation.plucker ⟨3,0,5,1,6⟩
def clause : Clause := [[(-1,[35, 136]), (-1,[13, 356]), (1,[36, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C46

namespace C47
def rel : Relation := Relation.plucker ⟨5,0,2,3,4⟩
def clause : Clause := [[(-1,[25, 345]), (1,[35, 245]), (-1,[45, 235])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C47

namespace C48
def rel : Relation := Relation.affine (0,3,6,7)
def clause : Clause := [[(-1,[36]), (-1,[67]), (1,[37]), (-1,[367])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C48

namespace C49
def rel : Relation := Relation.fan (2,5,1) 7
def clause : Clause := [[(1,[125]), (-1,[257]), (-1,[157]), (-1,[127])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C49

namespace C50
def rel : Relation := Relation.six 7 9 2 5 1 6
def clause : Clause := [[(-1,[125, 679]), (1,[156, 279]), (-1,[126, 579]), (-1,[256, 179])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C50

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause]
theorem clauses_hold (p : UpperPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel true (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel false (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel false (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel true (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel true (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel true (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel false (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel false (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel false (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel true (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel false (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel false (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel true (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel false (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel true (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel true (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel true (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel false (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel true (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel true (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel true (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel true (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel true (by decide) (by decide +kernel)),
    signed_clause hs C23.terms (by simpa [C23.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.1) (by decide +kernel),
    signed_clause hs C24.terms (by simpa [C24.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.2.2) (by decide +kernel),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel true (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel true (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel true (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel true (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel true (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel false (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel true (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel true (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel false (by decide) (by decide +kernel)),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel false (by decide) (by decide +kernel)),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel true (by decide) (by decide +kernel)),
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel true (by decide) (by decide +kernel)),
    (by rw [← C37.index_eq]; exact equation_clause hs C37.rel true (by decide) (by decide +kernel)),
    (by rw [← C38.index_eq]; exact equation_clause hs C38.rel true (by decide) (by decide +kernel)),
    (by rw [← C39.index_eq]; exact equation_clause hs C39.rel true (by decide) (by decide +kernel)),
    (by rw [← C40.index_eq]; exact equation_clause hs C40.rel false (by decide) (by decide +kernel)),
    (by rw [← C41.index_eq]; exact equation_clause hs C41.rel true (by decide) (by decide +kernel)),
    (by rw [← C42.index_eq]; exact equation_clause hs C42.rel false (by decide) (by decide +kernel)),
    (by rw [← C43.index_eq]; exact equation_clause hs C43.rel true (by decide) (by decide +kernel)),
    (by rw [← C44.index_eq]; exact equation_clause hs C44.rel true (by decide) (by decide +kernel)),
    (by rw [← C45.index_eq]; exact equation_clause hs C45.rel true (by decide) (by decide +kernel)),
    (by rw [← C46.index_eq]; exact equation_clause hs C46.rel false (by decide) (by decide +kernel)),
    (by rw [← C47.index_eq]; exact equation_clause hs C47.rel false (by decide) (by decide +kernel)),
    (by rw [← C48.index_eq]; exact equation_clause hs C48.rel false (by decide) (by decide +kernel)),
    (by rw [← C49.index_eq]; exact equation_clause hs C49.rel true (by decide) (by decide +kernel)),
    (by rw [← C50.index_eq]; exact equation_clause hs C50.rel false (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [6, 32, 25], ⟨347, false, (100899/200000)⟩⟩, ⟨.polynomial 1, [62, 51, 60, 57, 17], ⟨13, true, (53067/500000)⟩⟩, ⟨.polynomial 2, [63, 39, 0, 48, 17], ⟨123, true, (112769/1000000)⟩⟩, ⟨.polynomial 3, [41, 35, 40, 37, 7], ⟨347, true, (2259/20000)⟩⟩, ⟨.polynomial 4, [41, 35, 0, 37, 7], ⟨346, true, (127253/1000000)⟩⟩, ⟨.polynomial 5, [40, 36, 39, 38, 8], ⟨356, true, (124107/1000000)⟩⟩, ⟨.polynomial 6, [62, 45, 55, 51, 22], ⟨357, true, (65609/500000)⟩⟩, ⟨.polynomial 7, [66, 44, 59, 4, 15], ⟨13, true, (27383/250000)⟩⟩]
def state0 : List Endpoint := [⟨13, true, (27383/250000)⟩, ⟨357, true, (65609/500000)⟩, ⟨356, true, (124107/1000000)⟩, ⟨346, true, (127253/1000000)⟩, ⟨347, true, (2259/20000)⟩, ⟨123, true, (112769/1000000)⟩, ⟨13, true, (53067/500000)⟩, ⟨347, false, (100899/200000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [0, 30, 56, 43, 10], ⟨15, true, (110921/1000000)⟩⟩, ⟨.polynomial 9, [6, 34, 50, 41, 15], ⟨127, true, (91297/500000)⟩⟩, ⟨.polynomial 10, [45, 35, 42, 39, 16], ⟨157, true, (2259/20000)⟩⟩, ⟨.polynomial 11, [65, 36, 62, 43, 10], ⟨17, true, (102863/1000000)⟩⟩, ⟨.polynomial 12, [1, 73, 44, 72, 5, 71, 16], ⟨27, true, (28679/250000)⟩⟩, ⟨.polynomial 13, [55, 67, 41, 74, 52, 70, 27], ⟨247, true, (101717/1000000)⟩⟩, ⟨.polynomial 14, [47, 0, 45, 55, 46, 54, 23], ⟨167, true, (129181/1000000)⟩⟩, ⟨.polynomial 15, [53, 73, 68, 59, 71, 55, 30], ⟨256, true, (122137/1000000)⟩⟩]
def state1 : List Endpoint := [⟨256, true, (122137/1000000)⟩, ⟨167, true, (129181/1000000)⟩, ⟨247, true, (101717/1000000)⟩, ⟨27, true, (28679/250000)⟩, ⟨17, true, (102863/1000000)⟩, ⟨157, true, (2259/20000)⟩, ⟨127, true, (91297/500000)⟩, ⟨15, true, (110921/1000000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 16, [73, 55, 54, 3, 69, 59, 30], ⟨247, true, (70771/500000)⟩⟩, ⟨.polynomial 17, [62, 42, 56, 54, 60, 46, 25], ⟨357, true, (142553/1000000)⟩⟩, ⟨.polynomial 18, [5, 67, 57], ⟨25, true, (75179/250000)⟩⟩, ⟨.polynomial 19, [70, 7, 44], ⟨14, true, (288863/1000000)⟩⟩, ⟨.polynomial 20, [64, 60, 15], ⟨234, true, (313253/1000000)⟩⟩, ⟨.polynomial 21, [54, 52, 6], ⟨137, true, (315181/1000000)⟩⟩, ⟨.polynomial 22, [11, 43, 7], ⟨156, true, (335131/1000000)⟩⟩, ⟨.polynomial 23, [2], ⟨123, true, (313253/1000000)⟩⟩]
def state2 : List Endpoint := [⟨123, true, (313253/1000000)⟩, ⟨156, true, (335131/1000000)⟩, ⟨137, true, (315181/1000000)⟩, ⟨234, true, (313253/1000000)⟩, ⟨14, true, (288863/1000000)⟩, ⟨25, true, (75179/250000)⟩, ⟨357, true, (142553/1000000)⟩, ⟨247, true, (70771/500000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 24, [15], ⟨13, true, (110921/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,5, false⟩, [38, 55, 72, 80, 78, 63, 52], ⟨456, true, (129581/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,1, false⟩, [39, 56, 73, 81, 6, 63, 50], ⟨146, true, (175393/500000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 1,7, true⟩, [40, 57, 74, 82, 15, 5, 45], ⟨167, true, (132207/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 2,6, false⟩, [40, 56, 77, 79, 86, 68, 12], ⟨267, true, (48567/500000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,5, true⟩, [38, 24, 69, 73, 10, 85, 82], ⟨56, true, (68333/200000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,1, true⟩, [39, 25, 70, 74, 89, 5, 10], ⟨16, true, (30781/250000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,7, false⟩, [40, 26, 71, 75, 70, 13, 59], ⟨567, true, (49991/500000)⟩⟩]
def state3 : List Endpoint := [⟨567, true, (49991/500000)⟩, ⟨16, true, (30781/250000)⟩, ⟨56, true, (68333/200000)⟩, ⟨267, true, (48567/500000)⟩, ⟨167, true, (132207/1000000)⟩, ⟨146, true, (175393/500000)⟩, ⟨456, true, (129581/1000000)⟩, ⟨13, true, (110921/1000000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.barycentric ⟨(2,5,1), 7, 3,4, false⟩, [39, 21, 22, 71, 11, 70, 69], ⟨347, true, (13353/62500)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 4,6, true⟩, [40, 22, 23, 72, 73, 7, 6], ⟨467, true, (8131/62500)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 3,1, false⟩, [40, 59, 12, 1, 40], ⟨137, false, (569847/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,1, false⟩, [41, 60, 13, 2, 70, 64], ⟨157, true, (3689/31250)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 0,2, false⟩, [40, 13, 69, 30, 97, 17, 95], ⟨26, true, (115039/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 4,1, true⟩, [41, 14, 70, 31, 43, 66], ⟨146, false, (646283/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 4,9, true⟩, [42, 15, 71, 32, 43, 64, 39], ⟨469, false, (676883/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,2, false⟩, [43, 3, 17, 21, 100, 20, 98], ⟨27, true, (167693/1000000)⟩⟩]
def state4 : List Endpoint := [⟨27, true, (167693/1000000)⟩, ⟨469, false, (676883/1000000)⟩, ⟨146, false, (646283/1000000)⟩, ⟨26, true, (115039/1000000)⟩, ⟨157, true, (3689/31250)⟩, ⟨137, false, (569847/1000000)⟩, ⟨467, true, (8131/62500)⟩, ⟨347, true, (13353/62500)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def kept5 : List Endpoint := [⟨27, true, (167693/1000000)⟩, ⟨469, false, (676883/1000000)⟩, ⟨146, false, (646283/1000000)⟩, ⟨26, true, (115039/1000000)⟩, ⟨157, true, (3689/31250)⟩, ⟨137, false, (569847/1000000)⟩, ⟨467, true, (8131/62500)⟩, ⟨347, true, (13353/62500)⟩, ⟨567, true, (49991/500000)⟩, ⟨16, true, (30781/250000)⟩, ⟨56, true, (68333/200000)⟩, ⟨267, true, (48567/500000)⟩, ⟨167, true, (132207/1000000)⟩, ⟨456, true, (129581/1000000)⟩, ⟨123, true, (313253/1000000)⟩, ⟨137, true, (315181/1000000)⟩, ⟨14, true, (288863/1000000)⟩, ⟨357, true, (142553/1000000)⟩, ⟨247, true, (70771/500000)⟩, ⟨158, false, (26005028599/31500500000)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨125, false, (52059629949/63001000000)⟩, ⟨124, false, (220/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨38, false, (27630781/50200000)⟩, ⟨35, false, (220/251)⟩, ⟨679, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨148, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (31/251)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (268021/500000)⟩, ⟨245, true, (10941370051/63001000000)⟩, ⟨237, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨45, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked5 : references state4 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 16, 18, 20, 22, 23, 40, 44, 46, 47, 48, 49, 50, 51, 53, 54, 57, 58, 59, 60, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 73, 75, 76, 77, 78, 79, 80, 81, 82, 83, 87, 88, 89, 91, 93, 95, 96, 99, 101] = some kept5 := by decide +kernel

def steps5 : List Step := [⟨.barycentric ⟨(3,5,1), 7, 4,8, true⟩, [20, 4, 15, 17, 45, 38, 35], ⟨478, true, (123251/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 5,1, true⟩, [21, 5, 16, 18, 21], ⟨157, false, (418761/1000000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 2,3, false⟩, [7, 14, 44, 45, 16, 54], ⟨236, true, (6041/62500)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 3,4, false⟩, [8, 15, 45, 46, 49, 10], ⟨346, true, (148129/1000000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 4,8, true⟩, [9, 16, 46, 47, 49, 39, 3], ⟨468, true, (32073/250000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 5,1, true⟩, [10, 17, 47, 48, 25, 3], ⟨156, false, (329373/500000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [8, 18, 12, 42, 43, 39, 38], ⟨579, true, (23953/200000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 0,1, true⟩, [8, 36, 41, 13, 23, 16, 61], ⟨17, true, (124049/1000000)⟩⟩]
def state5 : List Endpoint := [⟨17, true, (124049/1000000)⟩, ⟨579, true, (23953/200000)⟩, ⟨156, false, (329373/500000)⟩, ⟨468, true, (32073/250000)⟩, ⟨346, true, (148129/1000000)⟩, ⟨236, true, (6041/62500)⟩, ⟨157, false, (418761/1000000)⟩, ⟨478, true, (123251/1000000)⟩] ++ kept5
theorem checked5 : replayWithCorners facts clauses kept5 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.barycentric ⟨(5,1,6), 7, 3,4, false⟩, [2, 20, 16, 12, 55, 54, 4], ⟨347, true, (42901/200000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 4,8, true⟩, [3, 21, 17, 13, 47, 44, 4], ⟨478, true, (63777/500000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 0,6, false⟩, [29, 40, 41, 14, 20, 19, 63], ⟨67, true, (62203/500000)⟩⟩, ⟨.polynomial 25, [11, 66, 59], ⟨25, true, (353693/1000000)⟩⟩, ⟨.polynomial 26, [70, 1, 54], ⟨37, true, (155203/500000)⟩⟩, ⟨.polynomial 27, [69, 5, 49], ⟨14, true, (310049/1000000)⟩⟩, ⟨.polynomial 28, [11, 63, 10], ⟨234, true, (67557/200000)⟩⟩, ⟨.polynomial 29, [12, 26, 57], ⟨237, true, (28679/100000)⟩⟩]
def state6 : List Endpoint := [⟨237, true, (28679/100000)⟩, ⟨234, true, (67557/200000)⟩, ⟨14, true, (310049/1000000)⟩, ⟨37, true, (155203/500000)⟩, ⟨25, true, (353693/1000000)⟩, ⟨67, true, (62203/500000)⟩, ⟨478, true, (63777/500000)⟩, ⟨347, true, (42901/200000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.polynomial 0, [37, 7, 52], ⟨137, false, (56899/100000)⟩⟩, ⟨.polynomial 30, [60, 59, 29], ⟨137, true, (318207/1000000)⟩⟩, ⟨.polynomial 31, [54, 24, 30], ⟨146, true, (355303/1000000)⟩⟩, ⟨.polynomial 32, [55, 9, 49], ⟨148, true, (156777/500000)⟩⟩, ⟨.polynomial 33, [28, 13, 49], ⟨569, true, (312747/1000000)⟩⟩, ⟨.polynomial 34, [35, 63, 5, 64, 4], ⟨236, true, (3923/40000)⟩⟩, ⟨.polynomial 4, [68, 64, 13, 65, 5], ⟨346, true, (37123/250000)⟩⟩, ⟨.polynomial 5, [67, 65, 40, 66, 6], ⟨356, true, (34183/250000)⟩⟩]
def state7 : List Endpoint := [⟨356, true, (34183/250000)⟩, ⟨346, true, (37123/250000)⟩, ⟨236, true, (3923/40000)⟩, ⟨569, true, (312747/1000000)⟩, ⟨148, true, (156777/500000)⟩, ⟨146, true, (355303/1000000)⟩, ⟨137, true, (318207/1000000)⟩, ⟨137, false, (56899/100000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def kept8 : List Endpoint := [⟨356, true, (34183/250000)⟩, ⟨346, true, (37123/250000)⟩, ⟨236, true, (3923/40000)⟩, ⟨569, true, (312747/1000000)⟩, ⟨148, true, (156777/500000)⟩, ⟨146, true, (355303/1000000)⟩, ⟨137, true, (318207/1000000)⟩, ⟨234, true, (67557/200000)⟩, ⟨14, true, (310049/1000000)⟩, ⟨37, true, (155203/500000)⟩, ⟨25, true, (353693/1000000)⟩, ⟨26, true, (115039/1000000)⟩, ⟨467, true, (8131/62500)⟩, ⟨567, true, (49991/500000)⟩, ⟨456, true, (129581/1000000)⟩, ⟨123, true, (313253/1000000)⟩, ⟨247, true, (70771/500000)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨125, false, (52059629949/63001000000)⟩, ⟨124, false, (220/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨38, false, (27630781/50200000)⟩, ⟨35, false, (220/251)⟩, ⟨679, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (31/251)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (268021/500000)⟩, ⟨245, true, (10941370051/63001000000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨45, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked8 : references state7 [0, 1, 2, 3, 4, 5, 6, 9, 10, 11, 12, 27, 30, 32, 37, 38, 42, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 57, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 77, 78, 79, 80, 81, 82, 83, 84, 85] = some kept8 := by decide +kernel

def steps8 : List Step := [⟨.polynomial 7, [52, 39, 8, 15, 20], ⟨13, true, (36889/200000)⟩⟩, ⟨.polynomial 35, [0, 30, 9, 7, 19], ⟨17, true, (33033/250000)⟩⟩, ⟨.polynomial 36, [17, 7, 45, 38, 20], ⟨126, true, (183859/1000000)⟩⟩, ⟨.polynomial 9, [18, 32, 46, 9, 21], ⟨127, true, (45569/200000)⟩⟩, ⟨.polynomial 10, [41, 33, 10, 37, 22], ⟨157, true, (59237/500000)⟩⟩, ⟨.polynomial 14, [41, 21, 40, 48, 11, 47, 26], ⟨167, true, (70159/500000)⟩⟩, ⟨.polynomial 37, [16, 12, 47, 5, 53, 21, 23], ⟨27, true, (90607/500000)⟩⟩, ⟨.polynomial 38, [51, 43, 21, 22, 49, 44, 25], ⟨256, true, (1107/8000)⟩⟩]
def state8 : List Endpoint := [⟨256, true, (1107/8000)⟩, ⟨27, true, (90607/500000)⟩, ⟨167, true, (70159/500000)⟩, ⟨157, true, (59237/500000)⟩, ⟨127, true, (45569/200000)⟩, ⟨126, true, (183859/1000000)⟩, ⟨17, true, (33033/250000)⟩, ⟨13, true, (36889/200000)⟩] ++ kept8
theorem checked8 : replayWithCorners facts clauses kept8 steps8 = some state8 := by
  decide +kernel

def steps9 : List Step := [⟨.polynomial 39, [52, 14, 40, 23, 49, 47, 25], ⟨247, true, (42481/250000)⟩⟩, ⟨.polynomial 40, [51, 15, 21, 24, 0, 45, 27], ⟨267, true, (6143/62500)⟩⟩, ⟨.polynomial 41, [17, 5, 49, 51, 25, 42, 30], ⟨357, true, (152531/1000000)⟩⟩, ⟨.polynomial 18, [4, 58, 52], ⟨25, true, (183607/500000)⟩⟩, ⟨.polynomial 19, [60, 10, 41], ⟨14, true, (79533/250000)⟩⟩, ⟨.polynomial 20, [15, 55, 14], ⟨234, true, (339567/1000000)⟩⟩, ⟨.polynomial 42, [16, 4, 49], ⟨237, true, (289363/1000000)⟩⟩, ⟨.polynomial 43, [32, 15, 51], ⟨156, false, (646763/1000000)⟩⟩]
def state9 : List Endpoint := [⟨156, false, (646763/1000000)⟩, ⟨237, true, (289363/1000000)⟩, ⟨234, true, (339567/1000000)⟩, ⟨14, true, (79533/250000)⟩, ⟨25, true, (183607/500000)⟩, ⟨357, true, (152531/1000000)⟩, ⟨267, true, (6143/62500)⟩, ⟨247, true, (42481/250000)⟩] ++ state8
theorem checked9 : replayWithCorners facts clauses state8 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.polynomial 21, [52, 51, 10], ⟨137, true, (163159/500000)⟩⟩, ⟨.polynomial 22, [12, 30, 11], ⟨156, true, (179387/500000)⟩⟩, ⟨.polynomial 23, [4], ⟨123, true, (339567/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,1, false⟩, [43, 53, 64, 69, 6, 58, 23], ⟨146, true, (378609/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 2,6, false⟩, [43, 49, 18, 68, 31, 62, 17], ⟨267, true, (106943/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,7, true⟩, [42, 22, 63, 23, 14, 30, 69], ⟨67, true, (71741/500000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,7, false⟩, [43, 23, 64, 24, 63, 11, 54], ⟨567, true, (25347/250000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 3,4, false⟩, [42, 18, 19, 64, 9, 63, 62], ⟨347, true, (21869/100000)⟩⟩]
def state10 : List Endpoint := [⟨347, true, (21869/100000)⟩, ⟨567, true, (25347/250000)⟩, ⟨67, true, (71741/500000)⟩, ⟨267, true, (106943/1000000)⟩, ⟨146, true, (378609/1000000)⟩, ⟨123, true, (339567/1000000)⟩, ⟨156, true, (179387/500000)⟩, ⟨137, true, (163159/500000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.barycentric ⟨(2,5,1), 7, 4,6, true⟩, [43, 19, 20, 65, 66, 38, 4], ⟨467, true, (13523/100000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 2,1, true⟩, [43, 5, 61, 26, 6, 68], ⟨126, true, (40711/200000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 0,1, true⟩, [44, 55, 9, 2, 25, 13], ⟨17, true, (13801/100000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 2,1, true⟩, [45, 56, 10, 3, 8, 70], ⟨127, true, (235597/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 3,1, false⟩, [46, 57, 11, 4, 46], ⟨137, false, (112961/200000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,1, false⟩, [47, 58, 12, 5, 66, 62], ⟨157, true, (119617/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 0,2, false⟩, [47, 12, 66, 30, 83, 18, 82], ⟨26, true, (24419/200000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 4,1, true⟩, [48, 13, 67, 31, 49, 64], ⟨146, false, (316829/500000)⟩⟩]
def state11 : List Endpoint := [⟨146, false, (316829/500000)⟩, ⟨26, true, (24419/200000)⟩, ⟨157, true, (119617/1000000)⟩, ⟨137, false, (112961/200000)⟩, ⟨127, true, (235597/1000000)⟩, ⟨17, true, (13801/100000)⟩, ⟨126, true, (40711/200000)⟩, ⟨467, true, (13523/100000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.barycentric ⟨(3,5,1), 7, 0,2, false⟩, [49, 2, 15, 21, 85, 20, 84], ⟨27, true, (195089/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 4,8, true⟩, [50, 3, 16, 22, 71, 64, 37], ⟨478, true, (131381/1000000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 2,3, false⟩, [5, 28, 69, 70, 15, 19], ⟨236, true, (51779/500000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 3,4, false⟩, [6, 29, 70, 71, 74, 11], ⟨346, true, (75141/500000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 3,5, false⟩, [7, 30, 71, 72, 73, 25], ⟨356, true, (34847/250000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 4,8, true⟩, [8, 31, 72, 73, 75, 41, 3], ⟨468, true, (27127/200000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [6, 32, 13, 67, 68, 66, 41], ⟨579, true, (125251/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 4,8, true⟩, [23, 33, 16, 9, 70, 43, 1], ⟨478, true, (135459/1000000)⟩⟩]
def state12 : List Endpoint := [⟨478, true, (135459/1000000)⟩, ⟨579, true, (125251/1000000)⟩, ⟨468, true, (27127/200000)⟩, ⟨356, true, (34847/250000)⟩, ⟨346, true, (75141/500000)⟩, ⟨236, true, (51779/500000)⟩, ⟨478, true, (131381/1000000)⟩, ⟨27, true, (195089/1000000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def kept13 : List Endpoint := [⟨478, true, (135459/1000000)⟩, ⟨579, true, (125251/1000000)⟩, ⟨356, true, (34847/250000)⟩, ⟨346, true, (75141/500000)⟩, ⟨236, true, (51779/500000)⟩, ⟨27, true, (195089/1000000)⟩, ⟨26, true, (24419/200000)⟩, ⟨157, true, (119617/1000000)⟩, ⟨137, false, (112961/200000)⟩, ⟨127, true, (235597/1000000)⟩, ⟨17, true, (13801/100000)⟩, ⟨126, true, (40711/200000)⟩, ⟨567, true, (25347/250000)⟩, ⟨67, true, (71741/500000)⟩, ⟨267, true, (106943/1000000)⟩, ⟨123, true, (339567/1000000)⟩, ⟨137, true, (163159/500000)⟩, ⟨247, true, (42481/250000)⟩, ⟨256, true, (1107/8000)⟩, ⟨13, true, (36889/200000)⟩, ⟨456, true, (129581/1000000)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨125, false, (52059629949/63001000000)⟩, ⟨124, false, (220/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨38, false, (27630781/50200000)⟩, ⟨35, false, (220/251)⟩, ⟨679, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (31/251)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (268021/500000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨45, true, (279/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked13 : references state12 [0, 1, 3, 4, 5, 7, 9, 10, 11, 12, 13, 14, 17, 18, 19, 21, 23, 31, 32, 39, 54, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 85, 86, 87, 88, 89, 91, 92, 93] = some kept13 := by decide +kernel

def steps13 : List Step := [⟨.polynomial 25, [5, 50, 45], ⟨25, true, (381089/1000000)⟩⟩, ⟨.polynomial 27, [52, 11, 34], ⟨14, true, (32401/100000)⟩⟩, ⟨.polynomial 28, [6, 48, 5], ⟨234, true, (8671/25000)⟩⟩, ⟨.polynomial 44, [7, 21, 5], ⟨235, true, (381321/1000000)⟩⟩, ⟨.polynomial 29, [8, 18, 43], ⟨237, true, (303501/1000000)⟩⟩, ⟨.polynomial 45, [26, 7, 45], ⟨156, false, (644107/1000000)⟩⟩, ⟨.polynomial 32, [39, 6, 37], ⟨148, true, (321459/1000000)⟩⟩, ⟨.polynomial 33, [19, 8, 37], ⟨569, true, (319639/1000000)⟩⟩]
def state13 : List Endpoint := [⟨569, true, (319639/1000000)⟩, ⟨148, true, (321459/1000000)⟩, ⟨156, false, (644107/1000000)⟩, ⟨237, true, (303501/1000000)⟩, ⟨235, true, (381321/1000000)⟩, ⟨234, true, (8671/25000)⟩, ⟨14, true, (32401/100000)⟩, ⟨25, true, (381089/1000000)⟩] ++ kept13
theorem checked13 : replayWithCorners facts clauses kept13 steps13 = some state13 := by
  decide +kernel

def steps14 : List Step := [⟨.polynomial 46, [61, 48, 27, 10, 29], ⟨36, true, (12871/125000)⟩⟩, ⟨.polynomial 34, [24, 48, 4, 49, 17], ⟨236, true, (52943/500000)⟩⟩, ⟨.polynomial 47, [9, 54, 62, 6, 39], ⟨245, true, (87539/500000)⟩⟩, ⟨.polynomial 7, [65, 54, 9, 26, 35], ⟨13, true, (99581/500000)⟩⟩, ⟨.polynomial 35, [0, 45, 10, 28, 34], ⟨17, true, (443/3125)⟩⟩, ⟨.polynomial 14, [53, 30, 52, 60, 29, 59, 38], ⟨167, true, (7273/50000)⟩⟩, ⟨.polynomial 37, [13, 30, 59, 2, 64, 29, 35], ⟨27, true, (622/3125)⟩⟩, ⟨.polynomial 38, [4, 55, 35, 30, 61, 56, 37], ⟨256, true, (71207/500000)⟩⟩]
def state14 : List Endpoint := [⟨256, true, (71207/500000)⟩, ⟨27, true, (622/3125)⟩, ⟨167, true, (7273/50000)⟩, ⟨17, true, (443/3125)⟩, ⟨13, true, (99581/500000)⟩, ⟨245, true, (87539/500000)⟩, ⟨236, true, (52943/500000)⟩, ⟨36, true, (12871/125000)⟩] ++ state13
theorem checked14 : replayWithCorners facts clauses state13 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.polynomial 39, [5, 32, 52, 31, 61, 59, 37], ⟨247, true, (174847/1000000)⟩⟩, ⟨.polynomial 41, [14, 24, 60, 62, 32, 53, 41], ⟨357, true, (157/1000)⟩⟩, ⟨.polynomial 18, [3, 68, 63], ⟨25, true, (4813/12500)⟩⟩, ⟨.polynomial 48, [10, 32, 58], ⟨37, true, (6789/20000)⟩⟩, ⟨.polynomial 19, [71, 7, 53], ⟨14, true, (4097/12500)⟩⟩, ⟨.polynomial 20, [11, 67, 24], ⟨234, true, (21823/62500)⟩⟩, ⟨.polynomial 42, [12, 36, 61], ⟨237, true, (305829/1000000)⟩⟩, ⟨.polynomial 21, [63, 62, 9], ⟨137, true, (16573/50000)⟩⟩]
def state15 : List Endpoint := [⟨137, true, (16573/50000)⟩, ⟨237, true, (305829/1000000)⟩, ⟨234, true, (21823/62500)⟩, ⟨14, true, (4097/12500)⟩, ⟨37, true, (6789/20000)⟩, ⟨25, true, (4813/12500)⟩, ⟨357, true, (157/1000)⟩, ⟨247, true, (174847/1000000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.polynomial 22, [31, 36, 10], ⟨156, true, (73293/200000)⟩⟩, ⟨.polynomial 23, [3], ⟨123, true, (21823/62500)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,1, false⟩, [54, 64, 74, 17, 5, 69, 19], ⟨146, true, (385469/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 2,6, false⟩, [54, 60, 14, 78, 33, 73, 38], ⟨267, true, (110247/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,7, true⟩, [53, 31, 74, 18, 13, 8, 79], ⟨67, true, (151873/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,7, false⟩, [54, 32, 75, 19, 74, 11, 65], ⟨567, true, (51009/500000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 3,4, false⟩, [53, 37, 39, 75, 8, 74, 73], ⟨347, true, (110189/500000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 4,6, true⟩, [54, 38, 40, 76, 77, 51, 4], ⟨467, true, (27269/200000)⟩⟩]
def state16 : List Endpoint := [⟨467, true, (27269/200000)⟩, ⟨347, true, (110189/500000)⟩, ⟨567, true, (51009/500000)⟩, ⟨67, true, (151873/1000000)⟩, ⟨267, true, (110247/1000000)⟩, ⟨146, true, (385469/1000000)⟩, ⟨123, true, (21823/62500)⟩, ⟨156, true, (73293/200000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.barycentric ⟨(3,4,1), 6, 2,1, true⟩, [54, 5, 72, 35, 6, 79], ⟨126, true, (42087/200000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 0,1, true⟩, [55, 66, 9, 2, 21, 12], ⟨17, true, (145079/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 2,1, true⟩, [56, 67, 10, 3, 8, 81], ⟨127, true, (239761/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 3,1, false⟩, [57, 68, 11, 4, 57], ⟨137, false, (563117/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,1, false⟩, [58, 69, 12, 5, 77, 73], ⟨157, true, (60171/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 0,2, false⟩, [58, 12, 77, 39, 92, 18, 91], ⟨26, true, (61993/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 4,1, true⟩, [59, 13, 78, 40, 60, 75], ⟨146, false, (315501/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,2, false⟩, [60, 2, 15, 21, 94, 20, 93], ⟨27, true, (203439/1000000)⟩⟩]
def state17 : List Endpoint := [⟨27, true, (203439/1000000)⟩, ⟨146, false, (315501/500000)⟩, ⟨26, true, (61993/500000)⟩, ⟨157, true, (60171/500000)⟩, ⟨137, false, (563117/1000000)⟩, ⟨127, true, (239761/1000000)⟩, ⟨17, true, (145079/1000000)⟩, ⟨126, true, (42087/200000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def kept18 : List Endpoint := [⟨27, true, (203439/1000000)⟩, ⟨146, false, (315501/500000)⟩, ⟨26, true, (61993/500000)⟩, ⟨157, true, (60171/500000)⟩, ⟨137, false, (563117/1000000)⟩, ⟨127, true, (239761/1000000)⟩, ⟨17, true, (145079/1000000)⟩, ⟨126, true, (42087/200000)⟩, ⟨467, true, (27269/200000)⟩, ⟨347, true, (110189/500000)⟩, ⟨567, true, (51009/500000)⟩, ⟨67, true, (151873/1000000)⟩, ⟨267, true, (110247/1000000)⟩, ⟨123, true, (21823/62500)⟩, ⟨137, true, (16573/50000)⟩, ⟨237, true, (305829/1000000)⟩, ⟨357, true, (157/1000)⟩, ⟨247, true, (174847/1000000)⟩, ⟨256, true, (71207/500000)⟩, ⟨167, true, (7273/50000)⟩, ⟨13, true, (99581/500000)⟩, ⟨569, true, (319639/1000000)⟩, ⟨148, true, (321459/1000000)⟩, ⟨156, false, (644107/1000000)⟩, ⟨478, true, (135459/1000000)⟩, ⟨456, true, (129581/1000000)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨125, false, (52059629949/63001000000)⟩, ⟨124, false, (220/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨38, false, (27630781/50200000)⟩, ⟨35, false, (220/251)⟩, ⟨679, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (31/251)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (268021/500000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨45, true, (279/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked18 : references state17 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 16, 17, 22, 23, 24, 26, 28, 32, 33, 34, 40, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95] = some kept18 := by decide +kernel

def steps18 : List Step := [⟨.barycentric ⟨(3,7,1), 6, 2,3, false⟩, [4, 19, 44, 45, 13, 15], ⟨236, true, (54087/500000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 3,4, false⟩, [5, 20, 45, 46, 49, 10], ⟨346, true, (151011/1000000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 3,5, false⟩, [6, 21, 46, 47, 48, 18], ⟨356, true, (2196/15625)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 4,8, true⟩, [7, 22, 47, 48, 50, 25, 27], ⟨468, true, (68871/500000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [5, 23, 12, 42, 43, 41, 25], ⟨579, true, (126403/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 4,8, true⟩, [28, 24, 15, 8, 45, 27, 1], ⟨478, true, (17193/125000)⟩⟩, ⟨.polynomial 25, [6, 61, 56], ⟨25, true, (389439/1000000)⟩⟩, ⟨.polynomial 27, [63, 13, 45], ⟨14, true, (331079/1000000)⟩⟩]
def state18 : List Endpoint := [⟨14, true, (331079/1000000)⟩, ⟨25, true, (389439/1000000)⟩, ⟨478, true, (17193/125000)⟩, ⟨579, true, (126403/1000000)⟩, ⟨468, true, (68871/500000)⟩, ⟨356, true, (2196/15625)⟩, ⟨346, true, (151011/1000000)⟩, ⟨236, true, (54087/500000)⟩] ++ kept18
theorem checked18 : replayWithCorners facts clauses kept18 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.polynomial 28, [7, 59, 6], ⟨234, true, (70437/200000)⟩⟩, ⟨.polynomial 44, [8, 27, 6], ⟨235, true, (97783/250000)⟩⟩, ⟨.polynomial 29, [9, 22, 54], ⟨237, true, (311421/1000000)⟩⟩, ⟨.polynomial 45, [37, 8, 56], ⟨156, false, (642951/1000000)⟩⟩, ⟨.polynomial 32, [50, 6, 48], ⟨148, true, (40443/125000)⟩⟩, ⟨.polynomial 33, [23, 8, 48], ⟨569, true, (321421/1000000)⟩⟩, ⟨.polynomial 46, [72, 59, 34, 11, 40], ⟨36, true, (105571/1000000)⟩⟩, ⟨.polynomial 34, [28, 59, 4, 60, 19], ⟨236, true, (109097/1000000)⟩⟩]
def state19 : List Endpoint := [⟨236, true, (109097/1000000)⟩, ⟨36, true, (105571/1000000)⟩, ⟨569, true, (321421/1000000)⟩, ⟨148, true, (40443/125000)⟩, ⟨156, false, (642951/1000000)⟩, ⟨237, true, (311421/1000000)⟩, ⟨235, true, (97783/250000)⟩, ⟨234, true, (70437/200000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.polynomial 47, [9, 65, 73, 6, 50], ⟨245, true, (89689/500000)⟩⟩, ⟨.polynomial 7, [76, 65, 9, 30, 46], ⟨13, true, (25691/125000)⟩⟩, ⟨.polynomial 35, [0, 56, 10, 32, 45], ⟨17, true, (14701/100000)⟩⟩, ⟨.polynomial 14, [64, 36, 63, 71, 33, 70, 49], ⟨167, true, (73439/500000)⟩⟩, ⟨.polynomial 37, [13, 34, 70, 2, 75, 33, 46], ⟨27, true, (12883/62500)⟩⟩, ⟨.polynomial 38, [4, 66, 46, 34, 72, 67, 48], ⟨256, true, (14429/100000)⟩⟩, ⟨.polynomial 39, [5, 36, 63, 35, 72, 70, 48], ⟨247, true, (178519/1000000)⟩⟩, ⟨.polynomial 41, [14, 26, 71, 73, 36, 64, 52], ⟨357, true, (159039/1000000)⟩⟩]
def state20 : List Endpoint := [⟨357, true, (159039/1000000)⟩, ⟨247, true, (178519/1000000)⟩, ⟨256, true, (14429/100000)⟩, ⟨27, true, (12883/62500)⟩, ⟨167, true, (73439/500000)⟩, ⟨17, true, (14701/100000)⟩, ⟨13, true, (25691/125000)⟩, ⟨245, true, (89689/500000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.polynomial 18, [3, 79, 74], ⟨25, true, (6127/15625)⟩⟩, ⟨.polynomial 48, [10, 36, 69], ⟨37, true, (87611/250000)⟩⟩, ⟨.polynomial 19, [82, 7, 64], ⟨14, true, (33301/100000)⟩⟩, ⟨.polynomial 20, [11, 78, 25], ⟨234, true, (88277/250000)⟩⟩, ⟨.polynomial 42, [12, 40, 72], ⟨237, true, (39043/125000)⟩⟩, ⟨.polynomial 21, [74, 73, 9], ⟨137, true, (166439/500000)⟩⟩, ⟨.polynomial 22, [33, 40, 10], ⟨156, true, (184619/500000)⟩⟩, ⟨.polynomial 23, [3], ⟨123, true, (88277/250000)⟩⟩]
def state21 : List Endpoint := [⟨123, true, (88277/250000)⟩, ⟨156, true, (184619/500000)⟩, ⟨137, true, (166439/500000)⟩, ⟨237, true, (39043/125000)⟩, ⟨234, true, (88277/250000)⟩, ⟨14, true, (33301/100000)⟩, ⟨37, true, (87611/250000)⟩, ⟨25, true, (6127/15625)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def steps22 : List Step := [⟨.barycentric ⟨(0,3,8), 6, 4,1, false⟩, [65, 75, 85, 17, 5, 80, 19], ⟨146, true, (387737/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 2,6, false⟩, [65, 71, 14, 89, 35, 84, 40], ⟨267, true, (111331/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,7, true⟩, [64, 32, 85, 18, 13, 8, 90], ⟨67, true, (155161/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,7, false⟩, [65, 33, 86, 19, 85, 11, 76], ⟨567, true, (20461/200000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 3,4, false⟩, [64, 39, 41, 86, 8, 85, 84], ⟨347, true, (4423/20000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 4,6, true⟩, [65, 40, 42, 87, 88, 62, 4], ⟨467, true, (27357/200000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 2,1, true⟩, [65, 5, 83, 36, 6, 90], ⟨126, true, (213081/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 0,1, true⟩, [66, 77, 9, 2, 21, 12], ⟨17, true, (148279/1000000)⟩⟩]
def state22 : List Endpoint := [⟨17, true, (148279/1000000)⟩, ⟨126, true, (213081/1000000)⟩, ⟨467, true, (27357/200000)⟩, ⟨347, true, (4423/20000)⟩, ⟨567, true, (20461/200000)⟩, ⟨67, true, (155161/1000000)⟩, ⟨267, true, (111331/1000000)⟩, ⟨146, true, (387737/1000000)⟩] ++ state21
theorem checked22 : replayWithCorners facts clauses state21 steps22 = some state22 := by
  decide +kernel

def kept23 : List Endpoint := [⟨17, true, (148279/1000000)⟩, ⟨126, true, (213081/1000000)⟩, ⟨467, true, (27357/200000)⟩, ⟨347, true, (4423/20000)⟩, ⟨567, true, (20461/200000)⟩, ⟨67, true, (155161/1000000)⟩, ⟨267, true, (111331/1000000)⟩, ⟨123, true, (88277/250000)⟩, ⟨156, true, (184619/500000)⟩, ⟨137, true, (166439/500000)⟩, ⟨237, true, (39043/125000)⟩, ⟨25, true, (6127/15625)⟩, ⟨357, true, (159039/1000000)⟩, ⟨247, true, (178519/1000000)⟩, ⟨256, true, (14429/100000)⟩, ⟨167, true, (73439/500000)⟩, ⟨13, true, (25691/125000)⟩, ⟨569, true, (321421/1000000)⟩, ⟨148, true, (40443/125000)⟩, ⟨156, false, (642951/1000000)⟩, ⟨478, true, (17193/125000)⟩, ⟨356, true, (2196/15625)⟩, ⟨456, true, (129581/1000000)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨125, false, (52059629949/63001000000)⟩, ⟨124, false, (220/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨38, false, (27630781/50200000)⟩, ⟨35, false, (220/251)⟩, ⟨679, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (31/251)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (268021/500000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨45, true, (279/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked23 : references state22 [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 15, 16, 17, 18, 20, 22, 26, 27, 28, 34, 37, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100] = some kept23 := by decide +kernel

def steps23 : List Step := [⟨.barycentric ⟨(3,4,1), 7, 2,1, true⟩, [24, 35, 9, 3, 7, 49], ⟨127, true, (120523/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 3,1, false⟩, [25, 36, 10, 4, 25], ⟨137, false, (112469/200000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,1, false⟩, [26, 37, 11, 5, 45, 41], ⟨157, true, (60271/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 0,2, false⟩, [26, 11, 45, 24, 60, 14, 59], ⟨26, true, (62369/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 4,1, true⟩, [27, 12, 46, 25, 28, 43], ⟨146, false, (314923/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,2, false⟩, [28, 2, 14, 17, 62, 16, 61], ⟨27, true, (206603/1000000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 2,3, false⟩, [4, 21, 47, 48, 13, 16], ⟨236, true, (110051/1000000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 3,4, false⟩, [5, 22, 48, 49, 52, 10], ⟨346, true, (75673/500000)⟩⟩]
def state23 : List Endpoint := [⟨346, true, (75673/500000)⟩, ⟨236, true, (110051/1000000)⟩, ⟨27, true, (206603/1000000)⟩, ⟨146, false, (314923/500000)⟩, ⟨26, true, (62369/500000)⟩, ⟨157, true, (60271/500000)⟩, ⟨137, false, (112469/200000)⟩, ⟨127, true, (120523/500000)⟩] ++ kept23
theorem checked23 : replayWithCorners facts clauses kept23 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.barycentric ⟨(3,7,1), 6, 3,5, false⟩, [6, 23, 49, 50, 51, 20], ⟨356, true, (70537/500000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 4,8, true⟩, [7, 24, 50, 51, 53, 27, 29], ⟨468, true, (138493/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [5, 25, 12, 45, 46, 44, 27], ⟨579, true, (126727/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 4,8, true⟩, [30, 26, 15, 8, 48, 29, 1], ⟨478, true, (34553/250000)⟩⟩, ⟨.polynomial 25, [6, 64, 59], ⟨25, true, (392603/1000000)⟩⟩, ⟨.polynomial 27, [66, 13, 48], ⟨14, true, (334279/1000000)⟩⟩, ⟨.polynomial 44, [7, 28, 5], ⟨235, true, (79083/200000)⟩⟩, ⟨.polynomial 29, [8, 21, 56], ⟨237, true, (157191/500000)⟩⟩]
def state24 : List Endpoint := [⟨237, true, (157191/500000)⟩, ⟨235, true, (79083/200000)⟩, ⟨14, true, (334279/1000000)⟩, ⟨25, true, (392603/1000000)⟩, ⟨478, true, (34553/250000)⟩, ⟨579, true, (126727/1000000)⟩, ⟨468, true, (138493/1000000)⟩, ⟨356, true, (70537/500000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.polynomial 45, [39, 7, 58], ⟨156, false, (642421/1000000)⟩⟩, ⟨.polynomial 32, [52, 5, 50], ⟨148, true, (81053/250000)⟩⟩, ⟨.polynomial 33, [22, 7, 50], ⟨569, true, (20127/62500)⟩⟩, ⟨.polynomial 46, [74, 61, 35, 10, 42], ⟨36, true, (26679/250000)⟩⟩, ⟨.polynomial 34, [27, 61, 4, 62, 18], ⟨236, true, (27597/250000)⟩⟩, ⟨.polynomial 47, [8, 67, 75, 6, 52], ⟨245, true, (181187/1000000)⟩⟩, ⟨.polynomial 7, [78, 67, 8, 29, 48], ⟨13, true, (41661/200000)⟩⟩, ⟨.polynomial 35, [0, 58, 9, 32, 47], ⟨17, true, (29811/200000)⟩⟩]
def state25 : List Endpoint := [⟨17, true, (29811/200000)⟩, ⟨13, true, (41661/200000)⟩, ⟨245, true, (181187/1000000)⟩, ⟨236, true, (27597/250000)⟩, ⟨36, true, (26679/250000)⟩, ⟨569, true, (20127/62500)⟩, ⟨148, true, (81053/250000)⟩, ⟨156, false, (642421/1000000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def steps26 : List Step := [⟨.polynomial 14, [66, 37, 65, 73, 33, 72, 51], ⟨167, true, (36899/250000)⟩⟩, ⟨.polynomial 37, [12, 34, 72, 2, 77, 32, 48], ⟨27, true, (6521/31250)⟩⟩, ⟨.polynomial 38, [4, 68, 48, 33, 74, 69, 50], ⟨256, true, (18133/125000)⟩⟩, ⟨.polynomial 39, [5, 36, 65, 34, 74, 72, 50], ⟨247, true, (89957/500000)⟩⟩, ⟨.polynomial 17, [13, 63, 75, 73, 12, 67, 54], ⟨357, true, (159891/1000000)⟩⟩, ⟨.polynomial 18, [3, 81, 76], ⟨25, true, (24667/62500)⟩⟩, ⟨.polynomial 48, [10, 35, 71], ⟨37, true, (354877/1000000)⟩⟩, ⟨.polynomial 19, [84, 7, 66], ⟨14, true, (67011/200000)⟩⟩]
def state26 : List Endpoint := [⟨14, true, (67011/200000)⟩, ⟨37, true, (354877/1000000)⟩, ⟨25, true, (24667/62500)⟩, ⟨357, true, (159891/1000000)⟩, ⟨247, true, (89957/500000)⟩, ⟨256, true, (18133/125000)⟩, ⟨27, true, (6521/31250)⟩, ⟨167, true, (36899/250000)⟩] ++ state25
theorem checked26 : replayWithCorners facts clauses state25 steps26 = some state26 := by
  decide +kernel

def steps27 : List Step := [⟨.polynomial 20, [11, 80, 24], ⟨234, true, (177367/500000)⟩⟩, ⟨.polynomial 42, [12, 39, 74], ⟨237, true, (314719/1000000)⟩⟩, ⟨.polynomial 21, [76, 75, 9], ⟨137, true, (83399/250000)⟩⟩, ⟨.polynomial 22, [32, 39, 10], ⟨156, true, (370443/1000000)⟩⟩, ⟨.polynomial 23, [3], ⟨123, true, (177367/500000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,1, false⟩, [67, 77, 87, 17, 5, 82, 19], ⟨146, true, (97131/250000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 2,6, false⟩, [67, 73, 14, 91, 34, 86, 39], ⟨267, true, (447/4000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,7, true⟩, [66, 31, 87, 18, 13, 8, 92], ⟨67, true, (78213/500000)⟩⟩]
def state27 : List Endpoint := [⟨67, true, (78213/500000)⟩, ⟨267, true, (447/4000)⟩, ⟨146, true, (97131/250000)⟩, ⟨123, true, (177367/500000)⟩, ⟨156, true, (370443/1000000)⟩, ⟨137, true, (83399/250000)⟩, ⟨237, true, (314719/1000000)⟩, ⟨234, true, (177367/500000)⟩] ++ state26
theorem checked27 : replayWithCorners facts clauses state26 steps27 = some state27 := by
  decide +kernel

def kept28 : List Endpoint := [⟨67, true, (78213/500000)⟩, ⟨267, true, (447/4000)⟩, ⟨146, true, (97131/250000)⟩, ⟨123, true, (177367/500000)⟩, ⟨156, true, (370443/1000000)⟩, ⟨137, true, (83399/250000)⟩, ⟨237, true, (314719/1000000)⟩, ⟨234, true, (177367/500000)⟩, ⟨14, true, (67011/200000)⟩, ⟨25, true, (24667/62500)⟩, ⟨357, true, (159891/1000000)⟩, ⟨247, true, (89957/500000)⟩, ⟨256, true, (18133/125000)⟩, ⟨167, true, (36899/250000)⟩, ⟨13, true, (41661/200000)⟩, ⟨236, true, (27597/250000)⟩, ⟨569, true, (20127/62500)⟩, ⟨148, true, (81053/250000)⟩, ⟨156, false, (642421/1000000)⟩, ⟨478, true, (34553/250000)⟩, ⟨356, true, (70537/500000)⟩, ⟨346, true, (75673/500000)⟩, ⟨157, true, (60271/500000)⟩, ⟨127, true, (120523/500000)⟩, ⟨456, true, (129581/1000000)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨125, false, (52059629949/63001000000)⟩, ⟨124, false, (220/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨38, false, (27630781/50200000)⟩, ⟨35, false, (220/251)⟩, ⟨679, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (31/251)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (268021/500000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨45, true, (279/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked28 : references state27 [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 12, 13, 15, 17, 19, 21, 22, 23, 28, 31, 32, 37, 39, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97] = some kept28 := by decide +kernel

def steps28 : List Step := [⟨.barycentric ⟨(2,3,4), 6, 5,7, false⟩, [29, 21, 50, 15, 49, 10, 40], ⟨567, true, (4097/40000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 3,4, false⟩, [28, 23, 24, 50, 8, 49, 48], ⟨347, true, (221443/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 4,6, true⟩, [29, 24, 25, 51, 52, 26, 4], ⟨467, true, (13693/100000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 2,1, true⟩, [29, 5, 47, 24, 6, 54], ⟨126, true, (214119/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 0,1, true⟩, [30, 41, 9, 2, 18, 12], ⟨17, true, (18703/125000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 2,1, true⟩, [31, 42, 10, 3, 8, 56], ⟨127, true, (241657/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 3,1, false⟩, [32, 43, 11, 4, 32], ⟨137, false, (140513/250000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,1, false⟩, [33, 44, 12, 5, 52, 48], ⟨157, true, (120643/1000000)⟩⟩]
def state28 : List Endpoint := [⟨157, true, (120643/1000000)⟩, ⟨137, false, (140513/250000)⟩, ⟨127, true, (241657/1000000)⟩, ⟨17, true, (18703/125000)⟩, ⟨126, true, (214119/1000000)⟩, ⟨467, true, (13693/100000)⟩, ⟨347, true, (221443/1000000)⟩, ⟨567, true, (4097/40000)⟩] ++ kept28
theorem checked28 : replayWithCorners facts clauses kept28 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.barycentric ⟨(3,5,1), 6, 0,2, false⟩, [33, 12, 52, 28, 67, 17, 66], ⟨26, true, (7813/62500)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 4,1, true⟩, [34, 13, 53, 29, 35, 50], ⟨146, false, (157329/250000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 2,3, false⟩, [3, 23, 53, 54, 13, 16], ⟨236, true, (110771/1000000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 3,4, false⟩, [4, 24, 54, 55, 58, 9], ⟨346, true, (151473/1000000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 3,5, false⟩, [5, 25, 55, 56, 57, 22], ⟨356, true, (141289/1000000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 4,8, true⟩, [6, 26, 56, 57, 59, 30, 32], ⟨468, true, (69369/500000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [4, 27, 11, 51, 52, 50, 30], ⟨579, true, (63423/500000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 4,8, true⟩, [33, 28, 14, 7, 54, 32, 1], ⟨478, true, (34613/250000)⟩⟩]
def state29 : List Endpoint := [⟨478, true, (34613/250000)⟩, ⟨579, true, (63423/500000)⟩, ⟨468, true, (69369/500000)⟩, ⟨356, true, (141289/1000000)⟩, ⟨346, true, (151473/1000000)⟩, ⟨236, true, (110771/1000000)⟩, ⟨146, false, (157329/250000)⟩, ⟨26, true, (7813/62500)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.polynomial 27, [71, 11, 53], ⟨14, true, (41953/125000)⟩⟩, ⟨.polynomial 44, [6, 29, 4], ⟨235, true, (99281/250000)⟩⟩, ⟨.polynomial 29, [7, 19, 61], ⟨237, true, (315521/1000000)⟩⟩, ⟨.polynomial 45, [44, 6, 63], ⟨156, false, (321103/500000)⟩⟩, ⟨.polynomial 32, [57, 4, 55], ⟨148, true, (81113/250000)⟩⟩, ⟨.polynomial 33, [20, 6, 55], ⟨569, true, (322271/1000000)⟩⟩, ⟨.polynomial 46, [79, 66, 36, 9, 47], ⟨36, true, (53607/500000)⟩⟩, ⟨.polynomial 34, [26, 66, 4, 67, 16], ⟨236, true, (110903/1000000)⟩⟩]
def state30 : List Endpoint := [⟨236, true, (110903/1000000)⟩, ⟨36, true, (53607/500000)⟩, ⟨569, true, (322271/1000000)⟩, ⟨148, true, (81113/250000)⟩, ⟨156, false, (321103/500000)⟩, ⟨237, true, (315521/1000000)⟩, ⟨235, true, (99281/250000)⟩, ⟨14, true, (41953/125000)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

def steps31 : List Step := [⟨.polynomial 47, [33, 72, 80, 6, 57], ⟨245, true, (91011/500000)⟩⟩, ⟨.polynomial 7, [83, 72, 8, 28, 53], ⟨13, true, (20947/100000)⟩⟩, ⟨.polynomial 35, [0, 63, 9, 31, 52], ⟨17, true, (29993/200000)⟩⟩, ⟨.polynomial 14, [71, 38, 70, 78, 32, 77, 56], ⟨167, true, (147893/1000000)⟩⟩, ⟨.polynomial 37, [37, 33, 77, 2, 82, 31, 53], ⟨27, true, (210077/1000000)⟩⟩, ⟨.polynomial 38, [4, 73, 53, 32, 79, 74, 55], ⟨256, true, (145393/1000000)⟩⟩, ⟨.polynomial 39, [5, 35, 70, 33, 79, 77, 55], ⟨247, true, (180553/1000000)⟩⟩, ⟨.polynomial 17, [13, 68, 80, 78, 12, 72, 59], ⟨357, true, (20029/125000)⟩⟩]
def state31 : List Endpoint := [⟨357, true, (20029/125000)⟩, ⟨247, true, (180553/1000000)⟩, ⟨256, true, (145393/1000000)⟩, ⟨27, true, (210077/1000000)⟩, ⟨167, true, (147893/1000000)⟩, ⟨17, true, (29993/200000)⟩, ⟨13, true, (20947/100000)⟩, ⟨245, true, (91011/500000)⟩] ++ state30
theorem checked31 : replayWithCorners facts clauses state30 steps31 = some state31 := by
  decide +kernel

def kept32 : List Endpoint := [⟨357, true, (20029/125000)⟩, ⟨247, true, (180553/1000000)⟩, ⟨256, true, (145393/1000000)⟩, ⟨27, true, (210077/1000000)⟩, ⟨167, true, (147893/1000000)⟩, ⟨17, true, (29993/200000)⟩, ⟨13, true, (20947/100000)⟩, ⟨236, true, (110903/1000000)⟩, ⟨36, true, (53607/500000)⟩, ⟨569, true, (322271/1000000)⟩, ⟨148, true, (81113/250000)⟩, ⟨156, false, (321103/500000)⟩, ⟨478, true, (34613/250000)⟩, ⟨356, true, (141289/1000000)⟩, ⟨346, true, (151473/1000000)⟩, ⟨26, true, (7813/62500)⟩, ⟨157, true, (120643/1000000)⟩, ⟨127, true, (241657/1000000)⟩, ⟨126, true, (214119/1000000)⟩, ⟨567, true, (4097/40000)⟩, ⟨67, true, (78213/500000)⟩, ⟨267, true, (447/4000)⟩, ⟨456, true, (129581/1000000)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨125, false, (52059629949/63001000000)⟩, ⟨124, false, (220/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨38, false, (27630781/50200000)⟩, ⟨35, false, (220/251)⟩, ⟨679, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (31/251)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (268021/500000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨45, true, (279/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked32 : references state31 [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 12, 16, 19, 20, 23, 24, 26, 28, 31, 32, 33, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91] = some kept32 := by decide +kernel

def steps32 : List Step := [⟨.polynomial 18, [3, 52, 47], ⟨25, true, (396077/1000000)⟩⟩, ⟨.polynomial 48, [9, 21, 42], ⟨37, true, (2229/6250)⟩⟩, ⟨.polynomial 19, [55, 7, 37], ⟨14, true, (67193/200000)⟩⟩, ⟨.polynomial 20, [10, 51, 17], ⟨234, true, (22211/62500)⟩⟩, ⟨.polynomial 42, [11, 25, 45], ⟨237, true, (315653/1000000)⟩⟩, ⟨.polynomial 21, [47, 46, 9], ⟨137, true, (333893/1000000)⟩⟩, ⟨.polynomial 22, [22, 25, 10], ⟨156, true, (370961/1000000)⟩⟩, ⟨.polynomial 23, [3], ⟨123, true, (22211/62500)⟩⟩]
def state32 : List Endpoint := [⟨123, true, (22211/62500)⟩, ⟨156, true, (370961/1000000)⟩, ⟨137, true, (333893/1000000)⟩, ⟨237, true, (315653/1000000)⟩, ⟨234, true, (22211/62500)⟩, ⟨14, true, (67193/200000)⟩, ⟨37, true, (2229/6250)⟩, ⟨25, true, (396077/1000000)⟩] ++ kept32
theorem checked32 : replayWithCorners facts clauses kept32 steps32 = some state32 := by
  decide +kernel

def steps33 : List Step := [⟨.barycentric ⟨(0,3,8), 6, 4,1, false⟩, [38, 48, 58, 16, 5, 53, 18], ⟨146, true, (388837/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 2,6, false⟩, [38, 44, 14, 62, 24, 57, 27], ⟨267, true, (13989/125000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,7, true⟩, [37, 24, 58, 17, 13, 8, 63], ⟨67, true, (157019/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,7, false⟩, [38, 25, 59, 18, 58, 11, 49], ⟨567, true, (102473/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 3,4, false⟩, [37, 28, 29, 59, 8, 58, 57], ⟨347, true, (44313/200000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 4,6, true⟩, [38, 29, 30, 60, 61, 35, 4], ⟨467, true, (136993/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 2,1, true⟩, [38, 5, 56, 28, 6, 63], ⟨126, true, (214531/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 0,1, true⟩, [39, 50, 9, 2, 21, 12], ⟨17, true, (2347/15625)⟩⟩]
def state33 : List Endpoint := [⟨17, true, (2347/15625)⟩, ⟨126, true, (214531/1000000)⟩, ⟨467, true, (136993/1000000)⟩, ⟨347, true, (44313/200000)⟩, ⟨567, true, (102473/1000000)⟩, ⟨67, true, (157019/1000000)⟩, ⟨267, true, (13989/125000)⟩, ⟨146, true, (388837/1000000)⟩] ++ state32
theorem checked33 : replayWithCorners facts clauses state32 steps33 = some state33 := by
  decide +kernel

def steps34 : List Step := [⟨.barycentric ⟨(3,4,1), 7, 2,1, true⟩, [40, 51, 10, 3, 8, 65], ⟨127, true, (241907/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 3,1, false⟩, [41, 52, 11, 4, 41], ⟨137, false, (56193/100000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,1, false⟩, [42, 53, 12, 5, 61, 57], ⟨157, true, (24137/200000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 0,2, false⟩, [42, 12, 61, 32, 76, 18, 75], ⟨26, true, (125157/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 4,1, true⟩, [43, 13, 62, 33, 44, 59], ⟨146, false, (629101/1000000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 2,3, false⟩, [3, 25, 62, 63, 13, 16], ⟨236, true, (22211/200000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 3,4, false⟩, [4, 26, 63, 64, 67, 9], ⟨346, true, (75763/500000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 3,5, false⟩, [5, 27, 64, 65, 66, 23], ⟨356, true, (2209/15625)⟩⟩]
def state34 : List Endpoint := [⟨356, true, (2209/15625)⟩, ⟨346, true, (75763/500000)⟩, ⟨236, true, (22211/200000)⟩, ⟨146, false, (629101/1000000)⟩, ⟨26, true, (125157/1000000)⟩, ⟨157, true, (24137/200000)⟩, ⟨137, false, (56193/100000)⟩, ⟨127, true, (241907/1000000)⟩] ++ state33
theorem checked34 : replayWithCorners facts clauses state33 steps34 = some state34 := by
  decide +kernel

def steps35 : List Step := [⟨.barycentric ⟨(3,7,1), 6, 4,8, true⟩, [6, 28, 65, 66, 68, 34, 36], ⟨468, true, (138827/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [4, 29, 11, 60, 61, 59, 34], ⟨579, true, (126893/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 4,8, true⟩, [37, 30, 14, 7, 63, 36, 1], ⟨478, true, (138543/1000000)⟩⟩, ⟨.polynomial 27, [80, 11, 62], ⟨14, true, (21013/62500)⟩⟩, ⟨.polynomial 44, [6, 30, 4], ⟨235, true, (6216/15625)⟩⟩, ⟨.polynomial 29, [7, 19, 70], ⟨237, true, (315967/1000000)⟩⟩, ⟨.polynomial 45, [53, 6, 72], ⟨156, false, (642119/1000000)⟩⟩, ⟨.polynomial 32, [66, 4, 64], ⟨148, true, (324543/1000000)⟩⟩]
def state35 : List Endpoint := [⟨148, true, (324543/1000000)⟩, ⟨156, false, (642119/1000000)⟩, ⟨237, true, (315967/1000000)⟩, ⟨235, true, (6216/15625)⟩, ⟨14, true, (21013/62500)⟩, ⟨478, true, (138543/1000000)⟩, ⟨579, true, (126893/1000000)⟩, ⟨468, true, (138827/1000000)⟩] ++ state34
theorem checked35 : replayWithCorners facts clauses state34 steps35 = some state35 := by
  decide +kernel

def kept36 : List Endpoint := [⟨148, true, (324543/1000000)⟩, ⟨156, false, (642119/1000000)⟩, ⟨237, true, (315967/1000000)⟩, ⟨235, true, (6216/15625)⟩, ⟨14, true, (21013/62500)⟩, ⟨478, true, (138543/1000000)⟩, ⟨579, true, (126893/1000000)⟩, ⟨356, true, (2209/15625)⟩, ⟨346, true, (75763/500000)⟩, ⟨26, true, (125157/1000000)⟩, ⟨157, true, (24137/200000)⟩, ⟨137, false, (56193/100000)⟩, ⟨127, true, (241907/1000000)⟩, ⟨126, true, (214531/1000000)⟩, ⟨567, true, (102473/1000000)⟩, ⟨67, true, (157019/1000000)⟩, ⟨267, true, (13989/125000)⟩, ⟨123, true, (22211/62500)⟩, ⟨137, true, (333893/1000000)⟩, ⟨25, true, (396077/1000000)⟩, ⟨247, true, (180553/1000000)⟩, ⟨13, true, (20947/100000)⟩, ⟨456, true, (129581/1000000)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨125, false, (52059629949/63001000000)⟩, ⟨124, false, (220/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨38, false, (27630781/50200000)⟩, ⟨35, false, (220/251)⟩, ⟨679, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (31/251)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (268021/500000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨45, true, (279/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked36 : references state35 [0, 1, 2, 3, 4, 5, 6, 8, 9, 12, 13, 14, 15, 17, 20, 21, 22, 24, 26, 31, 33, 38, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89] = some kept36 := by decide +kernel

def steps36 : List Step := [⟨.polynomial 33, [14, 6, 32], ⟨569, true, (161183/500000)⟩⟩, ⟨.polynomial 46, [56, 43, 22, 8, 24], ⟨36, true, (107423/1000000)⟩⟩, ⟨.polynomial 34, [19, 43, 4, 44, 13], ⟨236, true, (111107/1000000)⟩⟩, ⟨.polynomial 47, [22, 49, 57, 6, 34], ⟨245, true, (182443/1000000)⟩⟩, ⟨.polynomial 7, [60, 49, 8, 21, 30], ⟨13, true, (6561/31250)⟩⟩, ⟨.polynomial 35, [0, 40, 9, 23, 29], ⟨17, true, (9397/62500)⟩⟩, ⟨.polynomial 14, [48, 26, 47, 55, 24, 54, 33], ⟨167, true, (5921/40000)⟩⟩, ⟨.polynomial 37, [26, 25, 54, 2, 59, 24, 30], ⟨27, true, (105433/500000)⟩⟩]
def state36 : List Endpoint := [⟨27, true, (105433/500000)⟩, ⟨167, true, (5921/40000)⟩, ⟨17, true, (9397/62500)⟩, ⟨13, true, (6561/31250)⟩, ⟨245, true, (182443/1000000)⟩, ⟨236, true, (111107/1000000)⟩, ⟨36, true, (107423/1000000)⟩, ⟨569, true, (161183/500000)⟩] ++ kept36
theorem checked36 : replayWithCorners facts clauses kept36 steps36 = some state36 := by
  decide +kernel

def steps37 : List Step := [⟨.polynomial 38, [4, 50, 30, 25, 56, 51, 32], ⟨256, true, (145533/1000000)⟩⟩, ⟨.polynomial 39, [5, 27, 47, 26, 56, 54, 32], ⟨247, true, (180843/1000000)⟩⟩, ⟨.polynomial 17, [13, 45, 57, 55, 12, 49, 36], ⟨357, true, (16037/100000)⟩⟩, ⟨.polynomial 18, [3, 63, 58], ⟨25, true, (198433/500000)⟩⟩, ⟨.polynomial 48, [10, 27, 53], ⟨37, true, (178721/500000)⟩⟩, ⟨.polynomial 19, [66, 7, 48], ⟨14, true, (10511/31250)⟩⟩, ⟨.polynomial 20, [11, 62, 22], ⟨234, true, (355633/1000000)⟩⟩, ⟨.polynomial 42, [12, 31, 56], ⟨237, true, (316019/1000000)⟩⟩]
def state37 : List Endpoint := [⟨237, true, (316019/1000000)⟩, ⟨234, true, (355633/1000000)⟩, ⟨14, true, (10511/31250)⟩, ⟨37, true, (178721/500000)⟩, ⟨25, true, (198433/500000)⟩, ⟨357, true, (16037/100000)⟩, ⟨247, true, (180843/1000000)⟩, ⟨256, true, (145533/1000000)⟩] ++ state36
theorem checked37 : replayWithCorners facts clauses state36 steps37 = some state37 := by
  decide +kernel

def steps38 : List Step := [⟨.polynomial 21, [58, 57, 9], ⟨137, true, (13361/40000)⟩⟩, ⟨.polynomial 22, [27, 31, 10], ⟨156, true, (371183/1000000)⟩⟩, ⟨.polynomial 23, [3], ⟨123, true, (355633/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,1, false⟩, [49, 59, 69, 17, 5, 64, 19], ⟨146, true, (388963/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 2,6, false⟩, [49, 55, 14, 73, 29, 68, 33], ⟨267, true, (111981/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,7, true⟩, [48, 29, 69, 18, 13, 8, 74], ⟨67, true, (157323/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,7, false⟩, [49, 30, 70, 19, 69, 11, 60], ⟨567, true, (102493/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 3,4, false⟩, [48, 33, 35, 70, 8, 69, 68], ⟨347, true, (110807/500000)⟩⟩]
def state38 : List Endpoint := [⟨347, true, (110807/500000)⟩, ⟨567, true, (102493/1000000)⟩, ⟨67, true, (157323/1000000)⟩, ⟨267, true, (111981/1000000)⟩, ⟨146, true, (388963/1000000)⟩, ⟨123, true, (355633/1000000)⟩, ⟨156, true, (371183/1000000)⟩, ⟨137, true, (13361/40000)⟩] ++ state37
theorem checked38 : replayWithCorners facts clauses state37 steps38 = some state38 := by
  decide +kernel

def steps39 : List Step := [⟨.barycentric ⟨(2,5,1), 7, 4,6, true⟩, [49, 34, 36, 71, 72, 46, 4], ⟨467, true, (68509/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 2,1, true⟩, [49, 5, 67, 33, 6, 74], ⟨126, true, (26837/125000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 0,1, true⟩, [50, 61, 9, 2, 21, 12], ⟨17, true, (150457/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 2,1, true⟩, [51, 62, 10, 3, 8, 76], ⟨127, true, (48403/200000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 3,1, false⟩, [52, 63, 11, 4, 52], ⟨137, false, (561881/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,1, false⟩, [53, 64, 12, 5, 72, 68], ⟨157, true, (120703/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 0,2, false⟩, [53, 12, 72, 37, 87, 18, 86], ⟨26, true, (125241/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 4,1, true⟩, [54, 13, 73, 38, 55, 70], ⟨146, false, (314507/500000)⟩⟩]
def state39 : List Endpoint := [⟨146, false, (314507/500000)⟩, ⟨26, true, (125241/1000000)⟩, ⟨157, true, (120703/1000000)⟩, ⟨137, false, (561881/1000000)⟩, ⟨127, true, (48403/200000)⟩, ⟨17, true, (150457/1000000)⟩, ⟨126, true, (26837/125000)⟩, ⟨467, true, (68509/500000)⟩] ++ state38
theorem checked39 : replayWithCorners facts clauses state38 steps39 = some state39 := by
  decide +kernel

def steps40 : List Step := [⟨.barycentric ⟨(3,7,1), 6, 2,3, false⟩, [3, 25, 73, 74, 13, 16], ⟨236, true, (1737/15625)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 3,4, false⟩, [4, 26, 74, 75, 78, 9], ⟨346, true, (37887/250000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 3,5, false⟩, [5, 27, 75, 76, 77, 23], ⟨356, true, (141411/1000000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 4,8, true⟩, [6, 28, 76, 77, 79, 35, 40], ⟨468, true, (69431/500000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [4, 29, 11, 71, 72, 70, 35], ⟨579, true, (126911/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 4,8, true⟩, [38, 30, 14, 7, 74, 37, 1], ⟨478, true, (138579/1000000)⟩⟩, ⟨.polynomial 27, [91, 11, 73], ⟨14, true, (336457/1000000)⟩⟩, ⟨.polynomial 44, [6, 30, 4], ⟨235, true, (12441/31250)⟩⟩]
def state40 : List Endpoint := [⟨235, true, (12441/31250)⟩, ⟨14, true, (336457/1000000)⟩, ⟨478, true, (138579/1000000)⟩, ⟨579, true, (126911/1000000)⟩, ⟨468, true, (69431/500000)⟩, ⟨356, true, (141411/1000000)⟩, ⟨346, true, (37887/250000)⟩, ⟨236, true, (1737/15625)⟩] ++ state39
theorem checked40 : replayWithCorners facts clauses state39 steps40 = some state40 := by
  decide +kernel

def kept41 : List Endpoint := [⟨235, true, (12441/31250)⟩, ⟨14, true, (336457/1000000)⟩, ⟨478, true, (138579/1000000)⟩, ⟨579, true, (126911/1000000)⟩, ⟨356, true, (141411/1000000)⟩, ⟨346, true, (37887/250000)⟩, ⟨236, true, (1737/15625)⟩, ⟨26, true, (125241/1000000)⟩, ⟨157, true, (120703/1000000)⟩, ⟨137, false, (561881/1000000)⟩, ⟨127, true, (48403/200000)⟩, ⟨126, true, (26837/125000)⟩, ⟨567, true, (102493/1000000)⟩, ⟨67, true, (157323/1000000)⟩, ⟨267, true, (111981/1000000)⟩, ⟨123, true, (355633/1000000)⟩, ⟨137, true, (13361/40000)⟩, ⟨25, true, (198433/500000)⟩, ⟨247, true, (180843/1000000)⟩, ⟨13, true, (6561/31250)⟩, ⟨456, true, (129581/1000000)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨125, false, (52059629949/63001000000)⟩, ⟨124, false, (220/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨38, false, (27630781/50200000)⟩, ⟨35, false, (220/251)⟩, ⟨679, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (31/251)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (268021/500000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨45, true, (279/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked41 : references state40 [0, 1, 2, 3, 5, 6, 7, 9, 10, 11, 12, 14, 17, 18, 19, 21, 23, 28, 30, 35, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97] = some kept41 := by decide +kernel

def steps41 : List Step := [⟨.polynomial 29, [6, 14, 39], ⟨237, true, (316149/1000000)⟩⟩, ⟨.polynomial 45, [22, 5, 41], ⟨156, false, (160521/250000)⟩⟩, ⟨.polynomial 32, [35, 4, 33], ⟨148, true, (324579/1000000)⟩⟩, ⟨.polynomial 33, [15, 6, 33], ⟨569, true, (80601/250000)⟩⟩, ⟨.polynomial 46, [57, 44, 23, 8, 25], ⟨36, true, (107509/1000000)⟩⟩, ⟨.polynomial 34, [20, 44, 4, 45, 14], ⟨236, true, (11119/100000)⟩⟩, ⟨.polynomial 47, [23, 50, 58, 6, 35], ⟨245, true, (91323/500000)⟩⟩, ⟨.polynomial 7, [61, 50, 8, 22, 31], ⟨13, true, (26269/125000)⟩⟩]
def state41 : List Endpoint := [⟨13, true, (26269/125000)⟩, ⟨245, true, (91323/500000)⟩, ⟨236, true, (11119/100000)⟩, ⟨36, true, (107509/1000000)⟩, ⟨569, true, (80601/250000)⟩, ⟨148, true, (324579/1000000)⟩, ⟨156, false, (160521/250000)⟩, ⟨237, true, (316149/1000000)⟩] ++ kept41
theorem checked41 : replayWithCorners facts clauses kept41 steps41 = some state41 := by
  decide +kernel

def steps42 : List Step := [⟨.polynomial 35, [0, 41, 9, 24, 30], ⟨17, true, (150519/1000000)⟩⟩, ⟨.polynomial 14, [49, 27, 48, 56, 25, 55, 34], ⟨167, true, (29617/200000)⟩⟩, ⟨.polynomial 37, [27, 26, 55, 2, 60, 25, 31], ⟨27, true, (105637/500000)⟩⟩, ⟨.polynomial 38, [4, 51, 31, 26, 57, 52, 33], ⟨256, true, (18199/125000)⟩⟩, ⟨.polynomial 39, [5, 28, 48, 27, 57, 55, 33], ⟨247, true, (7239/40000)⟩⟩, ⟨.polynomial 17, [13, 46, 58, 56, 12, 50, 37], ⟨357, true, (80213/500000)⟩⟩, ⟨.polynomial 18, [3, 64, 59], ⟨25, true, (198637/500000)⟩⟩, ⟨.polynomial 48, [10, 28, 54], ⟨37, true, (44729/125000)⟩⟩]
def state42 : List Endpoint := [⟨37, true, (44729/125000)⟩, ⟨25, true, (198637/500000)⟩, ⟨357, true, (80213/500000)⟩, ⟨247, true, (7239/40000)⟩, ⟨256, true, (18199/125000)⟩, ⟨27, true, (105637/500000)⟩, ⟨167, true, (29617/200000)⟩, ⟨17, true, (150519/1000000)⟩] ++ state41
theorem checked42 : replayWithCorners facts clauses state41 steps42 = some state42 := by
  decide +kernel

def steps43 : List Step := [⟨.polynomial 19, [67, 7, 49], ⟨14, true, (336519/1000000)⟩⟩, ⟨.polynomial 20, [11, 63, 22], ⟨234, true, (177869/500000)⟩⟩, ⟨.polynomial 42, [12, 32, 57], ⟨237, true, (316171/1000000)⟩⟩, ⟨.polynomial 21, [59, 58, 9], ⟨137, true, (66817/200000)⟩⟩, ⟨.polynomial 22, [28, 32, 10], ⟨156, true, (371281/1000000)⟩⟩, ⟨.polynomial 23, [3], ⟨123, true, (177869/500000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,1, false⟩, [50, 60, 70, 17, 5, 65, 19], ⟨146, true, (77803/200000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 2,6, false⟩, [50, 56, 14, 74, 30, 69, 34], ⟨267, true, (28003/250000)⟩⟩]
def state43 : List Endpoint := [⟨267, true, (28003/250000)⟩, ⟨146, true, (77803/200000)⟩, ⟨123, true, (177869/500000)⟩, ⟨156, true, (371281/1000000)⟩, ⟨137, true, (66817/200000)⟩, ⟨237, true, (316171/1000000)⟩, ⟨234, true, (177869/500000)⟩, ⟨14, true, (336519/1000000)⟩] ++ state42
theorem checked43 : replayWithCorners facts clauses state42 steps43 = some state43 := by
  decide +kernel

def steps44 : List Step := [⟨.barycentric ⟨(2,3,4), 6, 0,7, true⟩, [49, 29, 70, 18, 13, 8, 75], ⟨67, true, (39369/250000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,7, false⟩, [50, 30, 71, 19, 70, 11, 61], ⟨567, true, (102501/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 3,4, false⟩, [49, 34, 36, 71, 8, 70, 69], ⟨347, true, (44327/200000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 4,6, true⟩, [50, 35, 37, 72, 73, 47, 4], ⟨467, true, (137029/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 2,1, true⟩, [50, 5, 68, 33, 6, 75], ⟨126, true, (214763/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 0,1, true⟩, [51, 62, 9, 2, 21, 12], ⟨17, true, (30113/200000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 2,1, true⟩, [52, 63, 10, 3, 8, 77], ⟨127, true, (242063/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 3,1, false⟩, [53, 64, 11, 4, 53], ⟨137, false, (28093/50000)⟩⟩]
def state44 : List Endpoint := [⟨137, false, (28093/50000)⟩, ⟨127, true, (242063/1000000)⟩, ⟨17, true, (30113/200000)⟩, ⟨126, true, (214763/1000000)⟩, ⟨467, true, (137029/1000000)⟩, ⟨347, true, (44327/200000)⟩, ⟨567, true, (102501/1000000)⟩, ⟨67, true, (39369/250000)⟩] ++ state43
theorem checked44 : replayWithCorners facts clauses state43 steps44 = some state44 := by
  decide +kernel

def steps45 : List Step := [⟨.barycentric ⟨(3,4,1), 7, 5,1, false⟩, [54, 65, 12, 5, 73, 69], ⟨157, true, (15089/125000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 0,2, false⟩, [54, 12, 73, 37, 88, 18, 87], ⟨26, true, (31321/250000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 4,1, true⟩, [55, 13, 74, 38, 56, 71], ⟨146, false, (628979/1000000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 2,3, false⟩, [3, 25, 74, 75, 13, 16], ⟨236, true, (22243/200000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 3,4, false⟩, [4, 26, 75, 76, 79, 9], ⟨346, true, (151557/1000000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 3,5, false⟩, [5, 27, 76, 77, 78, 23], ⟨356, true, (70713/500000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 4,8, true⟩, [6, 28, 77, 78, 80, 35, 40], ⟨468, true, (1111/8000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [4, 29, 11, 72, 73, 71, 35], ⟨579, true, (126919/1000000)⟩⟩]
def state45 : List Endpoint := [⟨579, true, (126919/1000000)⟩, ⟨468, true, (1111/8000)⟩, ⟨356, true, (70713/500000)⟩, ⟨346, true, (151557/1000000)⟩, ⟨236, true, (22243/200000)⟩, ⟨146, false, (628979/1000000)⟩, ⟨26, true, (31321/250000)⟩, ⟨157, true, (15089/125000)⟩] ++ state44
theorem checked45 : replayWithCorners facts clauses state44 steps45 = some state45 := by
  decide +kernel

def kept46 : List Endpoint := [⟨579, true, (126919/1000000)⟩, ⟨468, true, (1111/8000)⟩, ⟨356, true, (70713/500000)⟩, ⟨346, true, (151557/1000000)⟩, ⟨236, true, (22243/200000)⟩, ⟨26, true, (31321/250000)⟩, ⟨157, true, (15089/125000)⟩, ⟨137, false, (28093/50000)⟩, ⟨127, true, (242063/1000000)⟩, ⟨17, true, (30113/200000)⟩, ⟨126, true, (214763/1000000)⟩, ⟨567, true, (102501/1000000)⟩, ⟨67, true, (39369/250000)⟩, ⟨267, true, (28003/250000)⟩, ⟨123, true, (177869/500000)⟩, ⟨137, true, (66817/200000)⟩, ⟨25, true, (198637/500000)⟩, ⟨247, true, (7239/40000)⟩, ⟨256, true, (18199/125000)⟩, ⟨167, true, (29617/200000)⟩, ⟨13, true, (26269/125000)⟩, ⟨148, true, (324579/1000000)⟩, ⟨156, false, (160521/250000)⟩, ⟨456, true, (129581/1000000)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨125, false, (52059629949/63001000000)⟩, ⟨124, false, (220/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨38, false, (27630781/50200000)⟩, ⟨35, false, (220/251)⟩, ⟨679, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (31/251)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (268021/500000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨45, true, (279/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked46 : references state45 [0, 1, 2, 3, 4, 6, 7, 8, 9, 10, 11, 14, 15, 16, 18, 20, 25, 27, 28, 30, 32, 37, 38, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94] = some kept46 := by decide +kernel

def steps46 : List Step := [⟨.barycentric ⟨(5,1,6), 7, 4,8, true⟩, [22, 19, 11, 6, 38, 21, 1], ⟨478, true, (138593/1000000)⟩⟩, ⟨.polynomial 27, [54, 10, 37], ⟨14, true, (67313/200000)⟩⟩, ⟨.polynomial 44, [6, 20, 4], ⟨235, true, (398233/1000000)⟩⟩, ⟨.polynomial 29, [7, 16, 45], ⟨237, true, (316227/1000000)⟩⟩, ⟨.polynomial 32, [40, 3, 38], ⟨148, true, (324593/1000000)⟩⟩, ⟨.polynomial 33, [16, 5, 38], ⟨569, true, (16121/50000)⟩⟩, ⟨.polynomial 46, [61, 49, 26, 8, 30], ⟨36, true, (21509/200000)⟩⟩, ⟨.polynomial 34, [21, 49, 3, 50, 14], ⟨236, true, (13903/125000)⟩⟩]
def state46 : List Endpoint := [⟨236, true, (13903/125000)⟩, ⟨36, true, (21509/200000)⟩, ⟨569, true, (16121/50000)⟩, ⟨148, true, (324593/1000000)⟩, ⟨237, true, (316227/1000000)⟩, ⟨235, true, (398233/1000000)⟩, ⟨14, true, (67313/200000)⟩, ⟨478, true, (138593/1000000)⟩] ++ kept46
theorem checked46 : replayWithCorners facts clauses kept46 steps46 = some state46 := by
  decide +kernel

def steps47 : List Step := [⟨.polynomial 47, [24, 54, 62, 5, 40], ⟨245, true, (91371/500000)⟩⟩, ⟨.polynomial 7, [65, 54, 7, 23, 36], ⟨13, true, (52559/250000)⟩⟩, ⟨.polynomial 35, [0, 46, 8, 25, 35], ⟨17, true, (2353/15625)⟩⟩, ⟨.polynomial 8, [1, 46, 62, 55, 40], ⟨139, true, (127417/1000000)⟩⟩, ⟨.polynomial 14, [55, 29, 54, 61, 27, 60, 40], ⟨167, true, (9257/62500)⟩⟩, ⟨.polynomial 37, [29, 28, 60, 3, 65, 27, 37], ⟨27, true, (211477/1000000)⟩⟩, ⟨.polynomial 38, [5, 57, 37, 28, 62, 58, 39], ⟨256, true, (72809/500000)⟩⟩, ⟨.polynomial 39, [6, 30, 54, 29, 62, 60, 39], ⟨247, true, (45259/250000)⟩⟩]
def state47 : List Endpoint := [⟨247, true, (45259/250000)⟩, ⟨256, true, (72809/500000)⟩, ⟨27, true, (211477/1000000)⟩, ⟨167, true, (9257/62500)⟩, ⟨139, true, (127417/1000000)⟩, ⟨17, true, (2353/15625)⟩, ⟨13, true, (52559/250000)⟩, ⟨245, true, (91371/500000)⟩] ++ state46
theorem checked47 : replayWithCorners facts clauses state46 steps47 = some state47 := by
  decide +kernel

def steps48 : List Step := [⟨.polynomial 17, [13, 52, 63, 61, 12, 56, 43], ⟨357, true, (3209/20000)⟩⟩, ⟨.polynomial 18, [3, 69, 64], ⟨25, true, (397477/1000000)⟩⟩, ⟨.polynomial 48, [11, 30, 60], ⟨37, true, (358021/1000000)⟩⟩, ⟨.polynomial 19, [72, 8, 55], ⟨14, true, (21037/62500)⟩⟩, ⟨.polynomial 20, [12, 68, 23], ⟨234, true, (355781/1000000)⟩⟩, ⟨.polynomial 42, [13, 34, 63], ⟨237, true, (79059/250000)⟩⟩, ⟨.polynomial 21, [65, 64, 9], ⟨137, true, (10441/31250)⟩⟩, ⟨.polynomial 22, [29, 34, 10], ⟨156, true, (14853/40000)⟩⟩]
def state48 : List Endpoint := [⟨156, true, (14853/40000)⟩, ⟨137, true, (10441/31250)⟩, ⟨237, true, (79059/250000)⟩, ⟨234, true, (355781/1000000)⟩, ⟨14, true, (21037/62500)⟩, ⟨37, true, (358021/1000000)⟩, ⟨25, true, (397477/1000000)⟩, ⟨357, true, (3209/20000)⟩] ++ state47
theorem checked48 : replayWithCorners facts clauses state47 steps48 = some state48 := by
  decide +kernel

def kept49 : List Endpoint := [⟨156, true, (14853/40000)⟩, ⟨137, true, (10441/31250)⟩, ⟨237, true, (79059/250000)⟩, ⟨234, true, (355781/1000000)⟩, ⟨14, true, (21037/62500)⟩, ⟨37, true, (358021/1000000)⟩, ⟨25, true, (397477/1000000)⟩, ⟨357, true, (3209/20000)⟩, ⟨247, true, (45259/250000)⟩, ⟨256, true, (72809/500000)⟩, ⟨167, true, (9257/62500)⟩, ⟨139, true, (127417/1000000)⟩, ⟨17, true, (2353/15625)⟩, ⟨36, true, (21509/200000)⟩, ⟨569, true, (16121/50000)⟩, ⟨148, true, (324593/1000000)⟩, ⟨356, true, (70713/500000)⟩, ⟨346, true, (151557/1000000)⟩, ⟨26, true, (31321/250000)⟩, ⟨157, true, (15089/125000)⟩, ⟨127, true, (242063/1000000)⟩, ⟨126, true, (214763/1000000)⟩, ⟨456, true, (129581/1000000)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨125, false, (52059629949/63001000000)⟩, ⟨234, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨38, false, (27630781/50200000)⟩, ⟨35, false, (220/251)⟩, ⟨679, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (31/251)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (268021/500000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨45, true, (279/1000)⟩]
theorem retainChecked49 : references state48 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 17, 18, 19, 26, 27, 29, 30, 32, 34, 47, 48, 49, 50, 52, 54, 55, 56, 57, 59, 60, 61, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78] = some kept49 := by decide +kernel

def steps49 : List Step := [⟨.polynomial 23, [3], ⟨123, true, (355781/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [30, 8, 47, 6, 46, 12, 32], ⟨179, true, (96651/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,1, false⟩, [30, 37, 46, 15, 6, 41, 17], ⟨146, true, (97259/250000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 2,6, false⟩, [30, 35, 15, 50, 21, 45, 24], ⟨267, true, (56013/500000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 3,4, false⟩, [29, 23, 24, 45, 7, 44, 43], ⟨347, true, (221643/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 4,6, true⟩, [30, 24, 25, 46, 47, 27, 2], ⟨467, true, (137033/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 2,1, true⟩, [30, 3, 43, 23, 5, 49], ⟨126, true, (214791/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 2,1, true⟩, [31, 39, 8, 2, 6, 50], ⟨127, true, (60521/250000)⟩⟩]
def state49 : List Endpoint := [⟨127, true, (60521/250000)⟩, ⟨126, true, (214791/1000000)⟩, ⟨467, true, (137033/1000000)⟩, ⟨347, true, (221643/1000000)⟩, ⟨267, true, (56013/500000)⟩, ⟨146, true, (97259/250000)⟩, ⟨179, true, (96651/1000000)⟩, ⟨123, true, (355781/1000000)⟩] ++ kept49
theorem checked49 : replayWithCorners facts clauses kept49 steps49 = some state49 := by
  decide +kernel

def steps50 : List Step := [⟨.barycentric ⟨(3,4,1), 7, 3,1, false⟩, [32, 40, 9, 3, 32], ⟨137, false, (140463/250000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,1, false⟩, [33, 41, 10, 4, 47, 43], ⟨157, true, (24143/200000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 4,1, true⟩, [33, 10, 47, 26, 34, 44], ⟨146, false, (157241/250000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 2,3, false⟩, [2, 21, 47, 48, 10, 13], ⟨236, true, (55617/500000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 3,4, false⟩, [3, 22, 48, 49, 51, 7], ⟨346, true, (3789/25000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 3,5, false⟩, [4, 23, 49, 50, 51, 20], ⟨356, true, (141431/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [3, 24, 8, 46, 47, 45, 28], ⟨579, true, (63461/500000)⟩⟩, ⟨.polynomial 44, [3, 24, 1], ⟨235, true, (398283/1000000)⟩⟩]
def state50 : List Endpoint := [⟨235, true, (398283/1000000)⟩, ⟨579, true, (63461/500000)⟩, ⟨356, true, (141431/1000000)⟩, ⟨346, true, (3789/25000)⟩, ⟨236, true, (55617/500000)⟩, ⟨146, false, (157241/250000)⟩, ⟨157, true, (24143/200000)⟩, ⟨137, false, (140463/250000)⟩] ++ state49
theorem checked50 : replayWithCorners facts clauses state49 steps50 = some state50 := by
  decide +kernel

def kept51 : List Endpoint := [⟨235, true, (398283/1000000)⟩, ⟨579, true, (63461/500000)⟩, ⟨356, true, (141431/1000000)⟩, ⟨346, true, (3789/25000)⟩, ⟨236, true, (55617/500000)⟩, ⟨157, true, (24143/200000)⟩, ⟨137, false, (140463/250000)⟩, ⟨127, true, (60521/250000)⟩, ⟨126, true, (214791/1000000)⟩, ⟨267, true, (56013/500000)⟩, ⟨179, true, (96651/1000000)⟩, ⟨123, true, (355781/1000000)⟩, ⟨137, true, (10441/31250)⟩, ⟨25, true, (397477/1000000)⟩, ⟨247, true, (45259/250000)⟩, ⟨456, true, (129581/1000000)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨125, false, (52059629949/63001000000)⟩, ⟨234, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨679, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (31/251)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (268021/500000)⟩, ⟨45, true, (279/1000)⟩]
theorem retainChecked51 : references state50 [0, 1, 2, 3, 4, 6, 7, 8, 9, 12, 14, 15, 17, 22, 24, 38, 39, 40, 41, 42, 45, 46, 48, 52, 53, 54, 55, 56, 57, 58, 59, 64] = some kept51 := by decide +kernel

def steps51 : List Step := [⟨.polynomial 29, [4, 9, 23], ⟨237, true, (15813/50000)⟩⟩, ⟨.polynomial 49, [29, 8, 6], ⟨125, true, (455799/1000000)⟩⟩, ⟨.polynomial 45, [18, 4, 26], ⟨156, false, (40129/62500)⟩⟩, ⟨.polynomial 34, [14, 26, 2, 27, 9], ⟨236, true, (55619/500000)⟩⟩, ⟨.polynomial 47, [17, 31, 35, 4, 24], ⟨245, true, (182787/1000000)⟩⟩, ⟨.polynomial 14, [29, 19, 28, 35, 17, 34, 24], ⟨167, true, (37031/250000)⟩⟩, ⟨.polynomial 38, [1, 30, 21, 17, 35, 31, 23], ⟨256, true, (145629/1000000)⟩⟩, ⟨.polynomial 50, [5, 28, 15, 8, 0, 17, 4], ⟨279, true, (130401/1000000)⟩⟩]
def state51 : List Endpoint := [⟨279, true, (130401/1000000)⟩, ⟨256, true, (145629/1000000)⟩, ⟨167, true, (37031/250000)⟩, ⟨245, true, (182787/1000000)⟩, ⟨236, true, (55619/500000)⟩, ⟨156, false, (40129/62500)⟩, ⟨125, true, (455799/1000000)⟩, ⟨237, true, (15813/50000)⟩] ++ kept51
theorem checked51 : replayWithCorners facts clauses kept51 steps51 = some state51 := by
  decide +kernel

def steps52 : List Step := [⟨.polynomial 20, [4, 37, 11], ⟨234, true, (177899/500000)⟩⟩, ⟨.polynomial 42, [5, 18, 32], ⟨237, true, (39533/125000)⟩⟩, ⟨.polynomial 21, [34, 33, 4], ⟨137, true, (83531/250000)⟩⟩, ⟨.polynomial 23, [2], ⟨123, true, (177899/500000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 3,4, false⟩, [30, 17, 19, 40, 3, 39, 38], ⟨347, true, (221647/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 3,1, false⟩, [30, 35, 2, 0, 30], ⟨137, false, (70231/125000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 2,3, false⟩, [0, 8, 37, 38, 2, 4], ⟨236, true, (111243/1000000)⟩⟩]
def state52 : List Endpoint := [⟨236, true, (111243/1000000)⟩, ⟨137, false, (70231/125000)⟩, ⟨347, true, (221647/1000000)⟩, ⟨123, true, (177899/500000)⟩, ⟨137, true, (83531/250000)⟩, ⟨237, true, (39533/125000)⟩, ⟨234, true, (177899/500000)⟩] ++ state51
theorem checked52 : replayWithCorners facts clauses state51 steps52 = some state52 := by
  decide +kernel

def factor0 : Polynomial := [(1,[2, 7]), (-1,[1, 7]), ((-111243/1000000),[])]
def factor1 : Polynomial := [(1,[8, 13]), (-1,[1, 13]), (-1,[9, 12]), (1,[1, 9]), ((-130401/1000000),[])]
def factor2 : Polynomial := [(-1,[7]), (1,[1, 7]), (1,[3, 6]), (-1,[1, 3]), ((-93/1000),[])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2]
theorem coordinateFactors_hold (_p : UpperPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state52, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_,List.forall_mem_nil _⟩
  · have he := hb (⟨236, true, (111243/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,6) true hs (by decide) (by decide +kernel)
    change (((111243/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,6)) at he
    rw [← hsg] at he
    unfold factor0
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨279, true, (130401/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,7,9) true hs (by decide) (by decide +kernel)
    change (((130401/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,7,9)) at he
    rw [← hsg] at he
    unfold factor1
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨246, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,6) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,6)) at he
    rw [← hsg] at he
    unfold factor2
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]

def terminalBox : Box := [((31/251),(4319/8000)), ((31/251),(470329/1000000)), ((268023/500000),(220/251)), ((268021/500000),(220/251)), ((268023/500000),(220/251)), ((268021/500000),(220/251)), ((75469/200000),(723681/1000000)), ((29547/200000),(455577/1000000)), ((126953/500000),(347779/500000)), ((21703/50000),(156699/200000)), ((176879/250000),1), ((31/251),(551899/1000000)), ((31/251),(498187/1000000)), ((353761/500000),1)]

def cutGroup0 : List Cut := [⟨0,7,true,(29547/200000)⟩, ⟨1,8,true,(126953/500000)⟩, ⟨2,6,true,(75469/200000)⟩]
theorem cutCheck0 : refineBox coordinateFactors Stage0.terminalBox cutGroup0 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : UpperPlacement a h b c e f X) (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state52, e.Holds (areaVars W)) :
    terminalBox.Holds (coords a h b c e f X) := by
  have hf := coordinateFactors_hold p hs hb
  have hbox := refineBox_sound hbox hf cutCheck0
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
    (hBEP : OrientHolds false (Bracket.eval W (2,4,6)))
    (hBFQ : OrientHolds true (Bracket.eval W (2,5,7))) : terminalBox.Holds (coords a h b c e f X) := by
  have hs := signs_hold p hc hbox hEHP hEHQ hAFP hAFQ hAEP hAEQ hAPR hBEP hBFQ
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
  have hstate45 := replayWithCorners_sound hs hx hr hstate44 checked45
  have hkept46 := retain_endpoints hstate45 retainChecked46
  have hstate46 := replayWithCorners_sound hs hx hr hkept46 checked46
  have hstate47 := replayWithCorners_sound hs hx hr hstate46 checked47
  have hstate48 := replayWithCorners_sound hs hx hr hstate47 checked48
  have hkept49 := retain_endpoints hstate48 retainChecked49
  have hstate49 := replayWithCorners_sound hs hx hr hkept49 checked49
  have hstate50 := replayWithCorners_sound hs hx hr hstate49 checked50
  have hkept51 := retain_endpoints hstate50 retainChecked51
  have hstate51 := replayWithCorners_sound hs hx hr hkept51 checked51
  have hstate52 := replayWithCorners_sound hs hx hr hstate51 checked52
  exact coordinate_bounds p hbox hs hstate52


end Stage1

theorem bounds_hold (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 1 5)
    (hEHP : OrientHolds true (Bracket.eval W (4,1,6)))
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds false (Bracket.eval W (0,5,7)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAEQ : OrientHolds true (Bracket.eval W (0,4,7)))
    (hAPR : OrientHolds true (Bracket.eval W (0,6,8)))
    (hBEP : OrientHolds false (Bracket.eval W (2,4,6)))
    (hBFQ : OrientHolds true (Bracket.eval W (2,5,7))) : Stage1.terminalBox.Holds (coords a h b c e f X) := by
  have hbox := BoundsRppmmmppm.bounds_hold p hc  hEHP hEHQ hAFP hAFQ hAEP hAEQ hAPR hBEP
  have hbox := Stage0.phaseOne_box p hc hbox hEHP hEHQ hAFP hAFQ hAEP hAEQ hAPR hBEP hBFQ
  exact Stage1.phaseOne_box p hc hbox hEHP hEHQ hAFP hAFQ hAEP hAEQ hAPR hBEP hBFQ

end Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.BC_FS.BoundsRppmmmppmp
