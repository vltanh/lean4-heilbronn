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
public import Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.BCFSBoundsRpmmmmpmm

/-! The scalar contradiction of the BC/FS route Rpmmmmpmmp. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.BC_FS.Rpmmmmpmmp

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

def facts : List SFact := [Bracket.fact (5,2,7) false, Bracket.fact (0,4,6) false, Bracket.fact (7,8,1) false, Bracket.fact (7,8,9) false, Bracket.fact (7,8,5) true, Bracket.fact (6,8,9) true, Bracket.fact (6,8,5) true, Bracket.fact (7,3,9) false, Bracket.fact (4,6,9) false, Bracket.fact (7,0,4) true, Bracket.fact (6,0,3) true, Bracket.fact (7,0,9) false, Bracket.fact (6,0,9) false, Bracket.fact (2,6,8) false, Bracket.fact (2,7,8) false, Bracket.fact (2,1,7) false, Bracket.fact (2,1,6) false, Bracket.fact (2,4,7) true, Bracket.fact (0,7,8) false, Bracket.fact (0,3,7) true, Bracket.fact (4,1,6) true, Bracket.fact (4,1,7) false, Bracket.fact (0,5,6) false, Bracket.fact (0,5,7) false, Bracket.fact (0,6,8) false, Bracket.fact (2,4,6) true, Bracket.fact (2,5,6) false, Bracket.fact (3,6,9) false, Bracket.fact (4,7,9) true] ++ base

theorem signs_hold (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 1 5)
    (hbox : BoundsRpmmmmpmm.Stage0.terminalBox.Holds (coords a h b c e f X))
    (hEHP : OrientHolds true (Bracket.eval W (4,1,6)))
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds false (Bracket.eval W (0,5,7)))
    (hAPR : OrientHolds false (Bracket.eval W (0,6,8)))
    (hBEP : OrientHolds true (Bracket.eval W (2,4,6)))
    (hBFP : OrientHolds false (Bracket.eval W (2,5,6)))
    (hCPS : OrientHolds false (Bracket.eval W (3,6,9)))
    (hEQS : OrientHolds true (Bracket.eval W (4,7,9))) : AllHold (SFact.Holds W) facts := by
  have hP := p.upper_in_radial_octagon 0 p.upperP
  have hQ := p.upper_in_radial_octagon 1 p.upperQ
  let tb0 := Bracket.fact (4,1,6) true :: Bracket.fact (4,1,7) false :: Bracket.fact (0,5,6) false :: Bracket.fact (0,5,7) false :: Bracket.fact (0,6,8) false :: Bracket.fact (2,4,6) true :: Bracket.fact (2,5,6) false :: Bracket.fact (3,6,9) false :: Bracket.fact (4,7,9) true :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,6) true hEHP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) false hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) false hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,7) false hAFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,8) false hAPR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,4,6) true hBEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,5,6) false hBFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,6,9) false hCPS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,7,9) true hEQS, base_holds p hc⟩⟩⟩⟩⟩⟩⟩⟩⟩
  have hf0 : SFact.Holds W (Bracket.fact (0,3,7) true) := by
    apply Bracket.fact_intro (0,3,7) true
    have hl := p.domain.abs_clearance (a := 0) (b := 3) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmmpmm.Stage0.terminalBox 0 3 7 false
            [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((-52135249479/862812500000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb1 := (Bracket.fact (0,3,7) true) :: tb0
  have ht1 : AllHold (SFact.Holds W) tb1 :=
    List.forall_mem_cons.mpr ⟨hf0,ht0⟩
  have hf1 : SFact.Holds W (Bracket.fact (0,7,8) false) := by
    apply Bracket.fact_intro (0,7,8) false
    have hl := p.domain.abs_clearance (a := 0) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmmpmm.Stage0.terminalBox 0 7 8 true
            [(1,[8, 11]), (-1,[0, 8]), (-1,[9, 10]), (1,[0, 10])] ((34217731007/687500000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb2 := (Bracket.fact (0,7,8) false) :: tb1
  have ht2 : AllHold (SFact.Holds W) tb2 :=
    List.forall_mem_cons.mpr ⟨hf1,ht1⟩
  have hf2 : SFact.Holds W (Bracket.fact (2,4,7) true) := by
    apply Bracket.fact_intro (2,4,7) true
    have hl := p.domain.abs_clearance (a := 2) (b := 4) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmmpmm.Stage0.terminalBox 2 4 7 false
            [(-1,[9]), (1,[1, 9]), (1,[3, 8]), (-1,[1, 3])] ((49730593/630010000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb3 := (Bracket.fact (2,4,7) true) :: tb2
  have ht3 : AllHold (SFact.Holds W) tb3 :=
    List.forall_mem_cons.mpr ⟨hf2,ht2⟩
  have hf3 : SFact.Holds W (Bracket.fact (2,1,6) false) := by
    apply Bracket.fact_intro (2,1,6) false
    have hl := p.domain.abs_clearance (a := 2) (b := 1) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmmpmm.Stage0.terminalBox 2 1 6 true
            [(-1,[1, 7]), (-1,[5, 6]), (1,[1, 5])] ((2279861999837/25100000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb4 := (Bracket.fact (2,1,6) false) :: tb3
  have ht4 : AllHold (SFact.Holds W) tb4 :=
    List.forall_mem_cons.mpr ⟨hf3,ht3⟩
  have hf4 : SFact.Holds W (Bracket.fact (2,1,7) false) := by
    apply Bracket.fact_intro (2,1,7) false
    have hl := p.domain.abs_clearance (a := 2) (b := 1) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmmpmm.Stage0.terminalBox 2 1 7 true
            [(-1,[1, 9]), (-1,[5, 8]), (1,[1, 5])] ((1026812451533/62750000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb5 := (Bracket.fact (2,1,7) false) :: tb4
  have ht5 : AllHold (SFact.Holds W) tb5 :=
    List.forall_mem_cons.mpr ⟨hf4,ht4⟩
  have hf5 : SFact.Holds W (Bracket.fact (2,7,8) false) := by
    apply Bracket.fact_intro (2,7,8) false
    have hl := p.domain.abs_clearance (a := 2) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmmpmm.Stage0.terminalBox 2 7 8 true
            [(1,[8, 11]), (-1,[1, 11]), (-1,[9, 10]), (1,[1, 9])] ((6077295546569/251000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb6 := (Bracket.fact (2,7,8) false) :: tb5
  have ht6 : AllHold (SFact.Holds W) tb6 :=
    List.forall_mem_cons.mpr ⟨hf5,ht5⟩
  let tb14 := (Bracket.fact (6,8,5) true) :: (Bracket.fact (7,3,9) false) :: (Bracket.fact (4,6,9) false) :: (Bracket.fact (7,0,4) true) :: (Bracket.fact (6,0,3) true) :: (Bracket.fact (7,0,9) false) :: (Bracket.fact (6,0,9) false) :: (Bracket.fact (2,6,8) false) :: tb6
  have ht14 : AllHold (SFact.Holds W) tb14 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨3, .hull 6, .central false, .hull 5, false, false⟩, ⟨6, .central false, .hull 2, .hull 3, false, false⟩, ⟨6, .central true, .hull 2, .hull 3, false, false⟩, ⟨2, .hull 6, .central false, .hull 5, false, true⟩, ⟨4, .hull 4, .central true, .hull 3, false, true⟩, ⟨6, .hull 6, .central false, .hull 4, false, false⟩, ⟨6, .central true, .hull 4, .hull 6, false, false⟩, ⟨5, .hull 6, .central false, .hull 5, false, true⟩]) ht6 (by rfl)
  let tb18 := (Bracket.fact (7,8,1) false) :: (Bracket.fact (7,8,9) false) :: (Bracket.fact (7,8,5) true) :: (Bracket.fact (6,8,9) true) :: tb14
  have ht18 : AllHold (SFact.Holds W) tb18 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨6, .hull 5, .central false, .hull 4, false, true⟩, ⟨5, .hull 6, .central true, .hull 5, false, true⟩, ⟨6, .central true, .hull 5, .hull 6, false, false⟩, ⟨7, .central true, .hull 4, .hull 5, false, false⟩]) ht14 (by rfl)
  have hf18 : SFact.Holds W (Bracket.fact (0,4,6) false) := by
    have hp : InTriangle (W 7) (W 0) (W 4) (W 5) := ⟨Bracket.read_sound (b := (0,4,7)) (sg := true) ht18 (by decide), Bracket.read_sound (b := (4,5,7)) (sg := true) ht18 (by decide), Bracket.read_sound (b := (5,0,7)) (sg := true) ht18 (by decide)⟩
    have hout : ¬ InTriangle (W 6) (W 0) (W 4) (W 5) := by
      intro hq
      have hc := p.two_triangle_cost (i := 0) (j := 4) (k := 5) (by decide) (by decide) (by decide) hq hp
      have hcap := p.long_triangle_caps.1
      exact (hcap.trans (by norm_num : (69/100:ℝ) < 347/500)).not_ge hc
    have h := negative_of_triangle_outside hout
      (p.actual_noncollinear 0 4 6 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (4,5,6)) (sg := true) ht18 (by decide)) (Bracket.read_sound (b := (5,0,6)) (sg := true) ht18 (by decide))
    apply Bracket.fact_intro (0,4,6) false
    exact h
  let tb19 := (Bracket.fact (0,4,6) false) :: tb18
  have ht19 : AllHold (SFact.Holds W) tb19 :=
    List.forall_mem_cons.mpr ⟨hf18,ht18⟩
  have hf19 : SFact.Holds W (Bracket.fact (5,2,7) false) := by
    have hp : InTriangle (W 6) (W 5) (W 2) (W 4) := ⟨Bracket.read_sound (b := (5,2,6)) (sg := true) ht19 (by decide), Bracket.read_sound (b := (2,4,6)) (sg := true) ht19 (by decide), Bracket.read_sound (b := (4,5,6)) (sg := true) ht19 (by decide)⟩
    have hout : ¬ InTriangle (W 7) (W 5) (W 2) (W 4) := by
      intro hq
      have hc := p.two_triangle_cost (i := 5) (j := 1) (k := 4) (by decide) (by decide) (by decide) hp hq
      have hcap := p.long_triangle_caps.2.1
      rw [← sarea_cycle (V 5) (V 1) (V 4)] at hc
      exact (hcap.trans (by norm_num : (69/100:ℝ) < 347/500)).not_ge hc
    have h := negative_of_triangle_outside hout
      (p.actual_noncollinear 5 2 7 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (2,4,7)) (sg := true) ht19 (by decide)) (Bracket.read_sound (b := (4,5,7)) (sg := true) ht19 (by decide))
    apply Bracket.fact_intro (5,2,7) false
    exact h
  let tb20 := (Bracket.fact (5,2,7) false) :: tb19
  have ht20 : AllHold (SFact.Holds W) tb20 :=
    List.forall_mem_cons.mpr ⟨hf19,ht19⟩
  exact ht20

def seeds : List Endpoint := [⟨589, false, (44601930313/63001000000)⟩, ⟨158, false, (2908323117/3465055000)⟩, ⟨459, false, (1329069793/2761000000)⟩, ⟨145, false, (31657/55000)⟩, ⟨139, false, (69/100)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨289, false, (220/251)⟩, ⟨129, false, (65273183/125500000)⟩, ⟨125, false, (26215380153/31500500000)⟩, ⟨249, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨239, false, (189/251)⟩, ⟨235, false, (189/251)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨48, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (26224608419/31500500000)⟩, ⟨35, false, (220/251)⟩, ⟨29, false, (7141630101/13750000000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨156, true, (279/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨459, true, (279/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨139, true, (279/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨349, true, (1564611877993/6902500000000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨345, true, (31/251)⟩, ⟨268, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨259, true, (279/1000)⟩, ⟨258, true, (279/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨125, true, (279/1000)⟩, ⟨247, true, (279/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (23343/55000)⟩, ⟨245, true, (279/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (279/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨235, true, (279/1000)⟩, ⟨89, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨59, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨56, true, (279/1000)⟩, ⟨15, true, (93/1000)⟩, ⟨48, true, (279/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨14, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (279/1000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : UpperPlacement a h b c e f X) (hbox : BoundsRpmmmmpmm.Stage0.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (5,8,9) false (44601930313/63001000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmmpmm.Stage0.terminalBox 5 8 9 false
              [(-1,[10, 13]), (1,[10]), (1,[4, 13]), (1,[11, 12]), (-1,[4, 11]), (-1,[12])] ((44601930313/63001000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (5,1,8) true (2908323117/3465055000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmmpmm.Stage0.terminalBox 5 1 8 true
              [(-1,[4, 11]), (-1,[5, 10]), (1,[4, 5]), (1,[10])] ((2908323117/3465055000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,5,9) true (1329069793/2761000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmmpmm.Stage0.terminalBox 4 5 9 true
              [(1,[4, 13]), (-1,[3, 4]), (-1,[13]), (-1,[12]), (1,[]), (1,[3, 12])] ((1329069793/2761000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,5,1) true (31657/55000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmmpmm.Stage0.terminalBox 4 5 1 true
              [(1,[4, 5]), (-1,[3, 4]), (-1,[5]), (1,[])] ((31657/55000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,1,9) false (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.2.2.2.2.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cap_seed hs (3,5,9) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmmpmm.Stage0.terminalBox 3 5 9 true
              [(1,[4, 13]), (-1,[2, 13]), (-1,[12]), (1,[2])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,1) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmmpmm.Stage0.terminalBox 3 5 1 true
              [(1,[4, 5]), (-1,[2, 5]), (1,[2])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,8,9) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmmpmm.Stage0.terminalBox 2 8 9 true
              [(1,[10, 13]), (-1,[1, 13]), (-1,[11, 12]), (1,[1, 11])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,1,9) false (65273183/125500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmmpmm.Stage0.terminalBox 2 1 9 false
              [(1,[1, 13]), (1,[5, 12]), (-1,[1, 5])] ((65273183/125500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,1) true (26215380153/31500500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmmpmm.Stage0.terminalBox 2 5 1 true
              [(1,[4, 5]), (-1,[1, 5]), (1,[1])] ((26215380153/31500500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,9) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmmpmm.Stage0.terminalBox 2 4 9 true
              [(1,[13]), (-1,[1, 13]), (-1,[3, 12]), (1,[1, 3])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,5) true (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cap_seed hs (2,3,9) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmmpmm.Stage0.terminalBox 2 3 9 true
              [(1,[2, 13]), (-1,[1, 13])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,5) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmmpmm.Stage0.terminalBox 2 3 5 true
              [(1,[2]), (-1,[1])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,8,9) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmmpmm.Stage0.terminalBox 0 8 9 true
              [(1,[10, 13]), (-1,[0, 10]), (-1,[11, 12]), (1,[0, 12])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,8) false (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmmpmm.Stage0.terminalBox 0 5 8 false
              [(-1,[4, 11]), (1,[0, 4]), (1,[10]), (-1,[0, 10])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,8) false (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmmpmm.Stage0.terminalBox 0 4 8 false
              [(-1,[11]), (1,[0]), (1,[3, 10]), (-1,[0, 10])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,5) true (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cap_seed hs (0,3,9) true (26224608419/31500500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmmpmm.Stage0.terminalBox 0 3 9 true
              [(1,[2, 13]), (-1,[0, 2]), (1,[0, 12])] ((26224608419/31500500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,5) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmmpmm.Stage0.terminalBox 0 3 5 true
              [(1,[2]), (-1,[0, 2]), (1,[0, 4])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,9) true (7141630101/13750000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmmpmm.Stage0.terminalBox 0 2 9 true
              [(1,[1, 13]), (-1,[0, 1]), (1,[0, 12])] ((7141630101/13750000000))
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
    cost_seed p.domain hs (1,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,6) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,9) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,1) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,4,9) true (1564611877993/6902500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmmpmm.Stage0.terminalBox 3 4 9 false
              [(-1,[13]), (1,[2, 13]), (1,[3, 12]), (-1,[2, 3])] ((-1564611877993/6902500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,4,1) true (23343/55000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmmpmm.Stage0.terminalBox 3 4 1 false
              [(-1,[5]), (1,[2, 5]), (-1,[2, 3])] ((-23343/55000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,4,5) true (31/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmmpmm.Stage0.terminalBox 3 4 5 false
              [(-1,[]), (1,[2]), (1,[3, 4]), (-1,[2, 3])] ((-31/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,4,1) true (23343/55000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmmpmm.Stage0.terminalBox 2 4 1 false
              [(-1,[5]), (1,[1, 5]), (-1,[1, 3])] ((-23343/55000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,4,5) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,5) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,8,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,8) false [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,6) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,5) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,4) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def rel : Relation := Relation.plucker ⟨0,2,3,5,1⟩
def clause : Clause := [[(-1,[23, 15]), (1,[25, 13]), (-1,[12, 35])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C0

namespace C1
def rel : Relation := Relation.plucker ⟨0,2,3,5,8⟩
def clause : Clause := [[(-1,[23, 58]), (-1,[25, 38]), (1,[28, 35])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.plucker ⟨0,3,5,6,8⟩
def clause : Clause := [[(-1,[35, 68]), (1,[36, 58]), (-1,[38, 56])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.plucker ⟨3,0,2,5,1⟩
def clause : Clause := [[(-1,[23, 135]), (1,[35, 123]), (-1,[13, 235])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨3,0,2,5,8⟩
def clause : Clause := [[(-1,[23, 358]), (-1,[35, 238]), (1,[38, 235])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨3,2,5,1,8⟩
def clause : Clause := [[(1,[235, 138]), (-1,[123, 358]), (-1,[238, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨5,0,2,3,7⟩
def clause : Clause := [[(1,[25, 357]), (-1,[35, 257]), (-1,[57, 235])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨5,0,2,7,8⟩
def clause : Clause := [[(1,[25, 578]), (-1,[57, 258]), (-1,[58, 257])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨5,0,3,4,9⟩
def clause : Clause := [[(-1,[35, 459]), (1,[45, 359]), (-1,[59, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨5,0,3,1,9⟩
def clause : Clause := [[(-1,[35, 159]), (-1,[15, 359]), (1,[59, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨5,0,4,8,9⟩
def clause : Clause := [[(1,[45, 589]), (-1,[58, 459]), (-1,[59, 458])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.plucker ⟨5,0,1,8,9⟩
def clause : Clause := [[(-1,[15, 589]), (-1,[58, 159]), (1,[59, 158])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.plucker ⟨5,3,4,1,9⟩
def clause : Clause := [[(-1,[345, 159]), (-1,[135, 459]), (1,[359, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.plucker ⟨1,0,3,5,9⟩
def clause : Clause := [[(-1,[13, 159]), (1,[15, 139]), (-1,[19, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.plucker ⟨1,3,4,5,9⟩
def clause : Clause := [[(-1,[134, 159]), (1,[135, 149]), (-1,[139, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.plucker ⟨8,0,3,4,5⟩
def clause : Clause := [[(-1,[38, 458]), (1,[48, 358]), (-1,[58, 348])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.plucker ⟨9,3,4,5,6⟩
def clause : Clause := [[(-1,[349, 569]), (1,[359, 469]), (-1,[369, 459])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.six 0 6 3 5 1 9
def clause : Clause := [[(1,[135, 69]), (-1,[159, 36]), (-1,[139, 56]), (-1,[359, 16])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.six 0 8 3 5 6 9
def clause : Clause := [[(1,[356, 89]), (-1,[569, 38]), (-1,[369, 58]), (-1,[359, 68])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.six 2 1 4 5 7 9
def clause : Clause := [[(-1,[457, 129]), (-1,[579, 124]), (-1,[479, 125]), (1,[459, 127])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.six 3 5 0 4 1 6
def clause : Clause := [[(-1,[14, 356]), (1,[146, 35]), (-1,[16, 345]), (-1,[46, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.six 3 5 4 1 7 9
def clause : Clause := [[(1,[147, 359]), (-1,[179, 345]), (-1,[479, 135]), (-1,[149, 357])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.six 3 1 0 4 5 9
def clause : Clause := [[(-1,[45, 139]), (-1,[459, 13]), (-1,[59, 134]), (1,[49, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.six 3 1 2 5 6 9
def clause : Clause := [[(-1,[256, 139]), (-1,[569, 123]), (1,[269, 135]), (-1,[259, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.six 3 9 2 4 5 6
def clause : Clause := [[(-1,[245, 369]), (1,[456, 239]), (-1,[256, 349]), (-1,[246, 359])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.six 4 1 0 2 5 7
def clause : Clause := [[(-1,[25, 147]), (-1,[257, 14]), (-1,[57, 124]), (1,[27, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.six 4 7 0 5 8 9
def clause : Clause := [[(-1,[58, 479]), (1,[589, 47]), (-1,[89, 457]), (-1,[59, 478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.six 4 7 3 5 1 8
def clause : Clause := [[(-1,[135, 478]), (1,[158, 347]), (-1,[138, 457]), (-1,[358, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.six 4 7 3 5 1 9
def clause : Clause := [[(-1,[135, 479]), (-1,[159, 347]), (-1,[139, 457]), (1,[359, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.six 4 9 0 5 6 7
def clause : Clause := [[(-1,[56, 479]), (-1,[567, 49]), (1,[67, 459]), (-1,[57, 469])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.six 4 9 5 1 6 7
def clause : Clause := [[(-1,[156, 479]), (1,[167, 459]), (-1,[567, 149]), (-1,[157, 469])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.six 5 1 3 4 7 9
def clause : Clause := [[(-1,[347, 159]), (-1,[479, 135]), (1,[379, 145]), (-1,[349, 157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.six 1 9 0 3 5 6
def clause : Clause := [[(1,[35, 169]), (-1,[356, 19]), (-1,[56, 139]), (-1,[36, 159])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.six 6 7 0 3 5 8
def clause : Clause := [[(1,[35, 678]), (-1,[358, 67]), (-1,[58, 367]), (-1,[38, 567])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.six 6 9 0 3 5 8
def clause : Clause := [[(1,[35, 689]), (-1,[358, 69]), (-1,[58, 369]), (-1,[38, 569])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.six 6 9 3 4 5 1
def clause : Clause := [[(-1,[345, 169]), (-1,[145, 369]), (1,[135, 469]), (-1,[134, 569])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.six 7 9 0 3 5 1
def clause : Clause := [[(-1,[35, 179]), (1,[135, 79]), (-1,[15, 379]), (-1,[13, 579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.six 7 9 0 4 5 8
def clause : Clause := [[(1,[45, 789]), (-1,[458, 79]), (-1,[58, 479]), (-1,[48, 579])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C37

namespace C38
def rel : Relation := Relation.six 7 9 2 4 5 1
def clause : Clause := [[(-1,[245, 179]), (1,[145, 279]), (-1,[125, 479]), (-1,[124, 579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C38

namespace C39
def rel : Relation := Relation.six 7 9 3 4 5 1
def clause : Clause := [[(-1,[345, 179]), (1,[145, 379]), (-1,[135, 479]), (-1,[134, 579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C39

namespace C40
def rel : Relation := Relation.affine (0,2,5,7)
def clause : Clause := [[(1,[25]), (-1,[57]), (-1,[27]), (-1,[257])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C40

namespace C41
def rel : Relation := Relation.affine (0,3,4,6)
def clause : Clause := [[(1,[34]), (-1,[46]), (-1,[36]), (-1,[346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C41

namespace C42
def rel : Relation := Relation.affine (0,3,6,7)
def clause : Clause := [[(-1,[36]), (-1,[67]), (1,[37]), (-1,[367])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C42

namespace C43
def rel : Relation := Relation.affine (0,3,6,9)
def clause : Clause := [[(-1,[36]), (-1,[69]), (1,[39]), (-1,[369])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C43

namespace C44
def rel : Relation := Relation.affine (0,4,5,7)
def clause : Clause := [[(1,[45]), (-1,[57]), (-1,[47]), (-1,[457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C44

namespace C45
def rel : Relation := Relation.affine (0,5,6,7)
def clause : Clause := [[(1,[56]), (-1,[67]), (-1,[57]), (-1,[567])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C45

namespace C46
def rel : Relation := Relation.affine (0,6,7,8)
def clause : Clause := [[(-1,[67]), (1,[78]), (-1,[68]), (-1,[678])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C46

namespace C47
def rel : Relation := Relation.affine (0,6,8,9)
def clause : Clause := [[(-1,[68]), (1,[89]), (-1,[69]), (-1,[689])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C47

namespace C48
def rel : Relation := Relation.affine (2,3,5,6)
def clause : Clause := [[(1,[235]), (-1,[256]), (-1,[236]), (-1,[356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C48

namespace C49
def rel : Relation := Relation.affine (2,4,5,6)
def clause : Clause := [[(1,[245]), (-1,[256]), (-1,[246]), (-1,[456])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C49

namespace C50
def rel : Relation := Relation.affine (2,4,6,9)
def clause : Clause := [[(-1,[246]), (-1,[269]), (1,[249]), (-1,[469])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C50

namespace C51
def rel : Relation := Relation.affine (2,5,1,7)
def clause : Clause := [[(1,[125]), (-1,[127]), (-1,[257]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C51

namespace C52
def rel : Relation := Relation.affine (2,5,7,9)
def clause : Clause := [[(-1,[257]), (-1,[279]), (1,[259]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C52

namespace C53
def rel : Relation := Relation.affine (3,5,7,9)
def clause : Clause := [[(-1,[357]), (-1,[379]), (1,[359]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C53

namespace C54
def rel : Relation := Relation.affine (3,1,6,9)
def clause : Clause := [[(-1,[136]), (-1,[369]), (1,[139]), (-1,[169])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C54

namespace C55
def rel : Relation := Relation.affine (4,5,1,7)
def clause : Clause := [[(1,[145]), (-1,[147]), (-1,[457]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C55

namespace C56
def rel : Relation := Relation.affine (5,1,6,7)
def clause : Clause := [[(1,[156]), (-1,[567]), (-1,[157]), (-1,[167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C56

namespace C57
def rel : Relation := Relation.affine (5,7,8,9)
def clause : Clause := [[(-1,[578]), (1,[589]), (-1,[579]), (-1,[789])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C57

namespace C58
def rel : Relation := Relation.supportPent (2,3,8,4,5) true
def clause : Clause := [(rel.index facts true).getD []]
end C58

namespace C59
def terms : SignedPoly := [(1,[(0,3,1)]),(-1,[(0,5,1)])]
def clause : Clause := [(terms.index facts).getD []]
end C59

namespace C60
def terms : SignedPoly := [(1,[]),(-1,[(1,3,4)]),(-1,[(1,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C60

namespace C61
def terms : SignedPoly := [(1,[]),(-1,[(1,3,5)]),(-1,[(3,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C61

namespace C62
def terms : SignedPoly := [((249/1000),[]), (-1,[(0,2,3)])]
def clause : Clause := [(terms.index facts).getD []]
end C62

namespace C63
def terms : SignedPoly := [((249/1000),[]), (-1,[(5,9,1)])]
def clause : Clause := [(terms.index facts).getD []]
end C63

namespace C64
def rel : Relation := Relation.fan (0,2,5) 7
def clause : Clause := [[(1,[25]), (-1,[27]), (-1,[257]), (-1,[57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C64

namespace C65
def rel : Relation := Relation.fan (0,4,8) 6
def clause : Clause := [[(1,[48]), (-1,[46]), (-1,[468]), (-1,[68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C65

namespace C66
def rel : Relation := Relation.fan (0,5,6) 7
def clause : Clause := [[(1,[56]), (-1,[57]), (-1,[567]), (-1,[67])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C66

namespace C67
def rel : Relation := Relation.fan (2,3,5) 6
def clause : Clause := [[(1,[235]), (-1,[236]), (-1,[356]), (-1,[256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C67

namespace C68
def rel : Relation := Relation.fan (2,3,7) 6
def clause : Clause := [[(1,[237]), (-1,[236]), (-1,[367]), (-1,[267])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C68

namespace C69
def rel : Relation := Relation.fan (2,4,5) 6
def clause : Clause := [[(1,[245]), (-1,[246]), (-1,[456]), (-1,[256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C69

namespace C70
def rel : Relation := Relation.fan (2,4,7) 6
def clause : Clause := [[(1,[247]), (-1,[246]), (-1,[467]), (-1,[267])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C70

namespace C71
def rel : Relation := Relation.fan (2,5,1) 7
def clause : Clause := [[(1,[125]), (-1,[257]), (-1,[157]), (-1,[127])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C71

namespace C72
def rel : Relation := Relation.fan (2,5,8) 6
def clause : Clause := [[(1,[258]), (-1,[256]), (-1,[568]), (-1,[268])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C72

namespace C73
def rel : Relation := Relation.fan (3,5,9) 7
def clause : Clause := [[(1,[359]), (-1,[357]), (-1,[579]), (-1,[379])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C73

namespace C74
def rel : Relation := Relation.fan (3,1,9) 6
def clause : Clause := [[(1,[139]), (-1,[136]), (-1,[169]), (-1,[369])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C74

namespace C75
def rel : Relation := Relation.fan (5,1,6) 7
def clause : Clause := [[(1,[156]), (-1,[157]), (-1,[167]), (-1,[567])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C75

namespace C76
def rel : Relation := Relation.fan (5,6,9) 7
def clause : Clause := [[(1,[569]), (-1,[567]), (-1,[679]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C76

namespace C77
def rel : Relation := Relation.fan (5,8,9) 7
def clause : Clause := [[(1,[589]), (-1,[578]), (-1,[789]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C77

namespace C78
def rel : Relation := Relation.plucker ⟨3,4,5,1,8⟩
def clause : Clause := [[(-1,[345, 138]), (1,[134, 358]), (-1,[348, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C78

namespace C79
def rel : Relation := Relation.plucker ⟨3,5,6,8,9⟩
def clause : Clause := [[(1,[356, 389]), (-1,[358, 369]), (-1,[359, 368])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C79

namespace C80
def rel : Relation := Relation.plucker ⟨4,2,3,5,8⟩
def clause : Clause := [[(-1,[234, 458]), (-1,[245, 348]), (1,[248, 345])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C80

namespace C81
def rel : Relation := Relation.plucker ⟨4,3,5,1,8⟩
def clause : Clause := [[(1,[345, 148]), (-1,[134, 458]), (-1,[348, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C81

namespace C82
def rel : Relation := Relation.plucker ⟨9,3,5,1,8⟩
def clause : Clause := [[(1,[359, 189]), (-1,[139, 589]), (-1,[389, 159])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C82

namespace C83
def rel : Relation := Relation.six 0 2 3 5 1 7
def clause : Clause := [[(1,[135, 27]), (-1,[157, 23]), (-1,[137, 25]), (-1,[357, 12])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C83

namespace C84
def rel : Relation := Relation.six 0 5 2 3 1 7
def clause : Clause := [[(-1,[123, 57]), (-1,[137, 25]), (1,[127, 35]), (-1,[237, 15])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C84

namespace C85
def rel : Relation := Relation.six 2 6 0 3 5 1
def clause : Clause := [[(1,[35, 126]), (-1,[135, 26]), (-1,[15, 236]), (-1,[13, 256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C85

namespace C86
def rel : Relation := Relation.six 2 6 3 4 5 8
def clause : Clause := [[(1,[345, 268]), (-1,[458, 236]), (-1,[358, 246]), (-1,[348, 256])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C86

namespace C87
def rel : Relation := Relation.six 2 6 3 1 7 9
def clause : Clause := [[(1,[137, 269]), (-1,[179, 236]), (-1,[379, 126]), (-1,[139, 267])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C87

namespace C88
def rel : Relation := Relation.six 3 6 0 4 5 8
def clause : Clause := [[(-1,[45, 368]), (-1,[458, 36]), (1,[58, 346]), (-1,[48, 356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C88

namespace C89
def rel : Relation := Relation.six 4 6 0 3 5 1
def clause : Clause := [[(1,[35, 146]), (-1,[135, 46]), (-1,[15, 346]), (-1,[13, 456])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C89

namespace C90
def rel : Relation := Relation.six 1 9 0 2 3 5
def clause : Clause := [[(1,[23, 159]), (-1,[235, 19]), (1,[35, 129]), (-1,[25, 139])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C90

namespace C91
def rel : Relation := Relation.six 7 8 3 5 1 9
def clause : Clause := [[(-1,[135, 789]), (-1,[159, 378]), (-1,[139, 578]), (1,[359, 178])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C91

namespace C92
def rel : Relation := Relation.affine (2,5,6,8)
def clause : Clause := [[(-1,[256]), (-1,[268]), (1,[258]), (-1,[568])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C92

namespace C93
def rel : Relation := Relation.affine (5,1,7,8)
def clause : Clause := [[(-1,[157]), (-1,[578]), (1,[158]), (-1,[178])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C93

namespace C94
def rel : Relation := Relation.supportPent (2,3,8,4,7) true
def clause : Clause := [(rel.index facts true).getD []]
end C94

namespace C95
def terms : SignedPoly := [(1,[(2,3,1)]),(-1,[(2,3,4)])]
def clause : Clause := [(terms.index facts).getD []]
end C95

namespace C96
def rel : Relation := Relation.fan (0,4,5) 7
def clause : Clause := [[(1,[45]), (-1,[47]), (-1,[457]), (-1,[57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C96

namespace C97
def rel : Relation := Relation.fan (4,5,1) 7
def clause : Clause := [[(1,[145]), (-1,[457]), (-1,[157]), (-1,[147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C97

namespace C98
def rel : Relation := Relation.fan (5,1,8) 7
def clause : Clause := [[(1,[158]), (-1,[157]), (-1,[178]), (-1,[578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C98

namespace C99
def rel : Relation := Relation.plucker ⟨5,0,2,4,7⟩
def clause : Clause := [[(1,[25, 457]), (-1,[45, 257]), (-1,[57, 245])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C99

namespace C100
def rel : Relation := Relation.plucker ⟨5,0,6,7,8⟩
def clause : Clause := [[(1,[56, 578]), (-1,[57, 568]), (-1,[58, 567])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C100

namespace C101
def rel : Relation := Relation.plucker ⟨1,3,5,8,9⟩
def clause : Clause := [[(1,[135, 189]), (-1,[138, 159]), (-1,[139, 158])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C101

namespace C102
def rel : Relation := Relation.six 0 5 3 6 8 9
def clause : Clause := [[(-1,[368, 59]), (1,[689, 35]), (-1,[389, 56]), (-1,[369, 58])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C102

namespace C103
def rel : Relation := Relation.six 3 1 0 2 5 7
def clause : Clause := [[(-1,[25, 137]), (-1,[257, 13]), (-1,[57, 123]), (1,[27, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C103

namespace C104
def rel : Relation := Relation.six 6 8 0 2 3 5
def clause : Clause := [[(-1,[23, 568]), (-1,[235, 68]), (1,[35, 268]), (-1,[25, 368])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C104

namespace C105
def rel : Relation := Relation.affine (0,2,3,5)
def clause : Clause := [[(1,[23]), (1,[35]), (-1,[25]), (-1,[235])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C105

namespace C106
def rel : Relation := Relation.affine (3,5,1,9)
def clause : Clause := [[(1,[135]), (-1,[139]), (-1,[359]), (1,[159])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C106

namespace C107
def rel : Relation := Relation.affine (4,5,7,9)
def clause : Clause := [[(-1,[457]), (-1,[479]), (1,[459]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C107

namespace C108
def rel : Relation := Relation.supportPent (5,9,1,0,6) true
def clause : Clause := [(rel.index facts true).getD []]
end C108

namespace C109
def terms : SignedPoly := earSupportTerms (1,9,5,4,3) false (1399489/1000000)
def clause : Clause := [(terms.index facts).getD []]
end C109

namespace C110
def rel : Relation := Relation.fan (0,5,8) 6
def clause : Clause := [[(1,[58]), (-1,[56]), (-1,[568]), (-1,[68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C110

namespace C111
def rel : Relation := Relation.plucker ⟨5,3,4,1,8⟩
def clause : Clause := [[(1,[345, 158]), (-1,[135, 458]), (-1,[358, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C111

namespace C112
def rel : Relation := Relation.plucker ⟨1,0,2,4,9⟩
def clause : Clause := [[(-1,[12, 149]), (1,[14, 129]), (-1,[19, 124])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C112

namespace C113
def rel : Relation := Relation.six 0 8 2 5 6 9
def clause : Clause := [[(-1,[256, 89]), (-1,[569, 28]), (1,[269, 58]), (-1,[259, 68])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C113

namespace C114
def rel : Relation := Relation.six 3 7 0 4 1 6
def clause : Clause := [[(-1,[14, 367]), (1,[146, 37]), (-1,[16, 347]), (-1,[46, 137])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C114

namespace C115
def rel : Relation := Relation.six 0 8 3 5 6 7
def clause : Clause := [[(1,[356, 78]), (-1,[567, 38]), (-1,[367, 58]), (-1,[357, 68])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C115

namespace C116
def rel : Relation := Relation.six 6 7 2 3 4 8
def clause : Clause := [[(1,[234, 678]), (-1,[348, 267]), (-1,[248, 367]), (-1,[238, 467])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C116

namespace C117
def rel : Relation := Relation.fan (3,5,1) 7
def clause : Clause := [[(1,[135]), (-1,[357]), (-1,[157]), (-1,[137])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C117

namespace C118
def rel : Relation := Relation.affine (3,5,1,7)
def clause : Clause := [[(1,[135]), (-1,[137]), (-1,[357]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C118

namespace C119
def rel : Relation := Relation.supportPent (5,4,8,3,2) false
def clause : Clause := [(rel.index facts true).getD []]
end C119

namespace C120
def rel : Relation := Relation.fan (0,3,9) 6
def clause : Clause := [[(1,[39]), (-1,[36]), (-1,[369]), (-1,[69])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C120

namespace C121
def rel : Relation := Relation.six 3 9 0 5 6 7
def clause : Clause := [[(-1,[56, 379]), (-1,[567, 39]), (1,[67, 359]), (-1,[57, 369])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C121

namespace C122
def rel : Relation := Relation.six 6 8 0 2 3 7
def clause : Clause := [[(-1,[23, 678]), (-1,[237, 68]), (1,[37, 268]), (-1,[27, 368])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C122

namespace C123
def rel : Relation := Relation.affine (0,5,6,8)
def clause : Clause := [[(-1,[56]), (-1,[68]), (1,[58]), (-1,[568])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C123

namespace C124
def rel : Relation := Relation.plucker ⟨0,2,5,1,9⟩
def clause : Clause := [[(-1,[25, 19]), (-1,[12, 59]), (1,[29, 15])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C124

namespace C125
def rel : Relation := Relation.plucker ⟨5,0,3,1,7⟩
def clause : Clause := [[(1,[35, 157]), (-1,[15, 357]), (-1,[57, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C125

namespace C126
def rel : Relation := Relation.six 4 7 0 3 5 9
def clause : Clause := [[(-1,[35, 479]), (1,[359, 47]), (-1,[59, 347]), (-1,[39, 457])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C126

namespace C127
def rel : Relation := Relation.six 7 9 4 5 1 6
def clause : Clause := [[(1,[145, 679]), (-1,[156, 479]), (-1,[146, 579]), (-1,[456, 179])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C127

namespace C128
def rel : Relation := Relation.affine (5,6,7,9)
def clause : Clause := [[(-1,[567]), (-1,[579]), (1,[569]), (-1,[679])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C128

namespace C129
def rel : Relation := Relation.plucker ⟨3,5,1,6,9⟩
def clause : Clause := [[(-1,[135, 369]), (1,[356, 139]), (-1,[359, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C129

namespace C130
def rel : Relation := Relation.plucker ⟨5,0,3,6,7⟩
def clause : Clause := [[(-1,[35, 567]), (1,[56, 357]), (-1,[57, 356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C130

namespace C131
def rel : Relation := Relation.plucker ⟨6,0,3,5,8⟩
def clause : Clause := [[(1,[36, 568]), (-1,[56, 368]), (-1,[68, 356])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C131

namespace C132
def rel : Relation := Relation.six 0 7 3 5 1 9
def clause : Clause := [[(1,[135, 79]), (-1,[159, 37]), (-1,[139, 57]), (-1,[359, 17])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C132

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause, C63.clause, C64.clause, C65.clause, C66.clause, C67.clause, C68.clause, C69.clause, C70.clause, C71.clause, C72.clause, C73.clause, C74.clause, C75.clause, C76.clause, C77.clause, C78.clause, C79.clause, C80.clause, C81.clause, C82.clause, C83.clause, C84.clause, C85.clause, C86.clause, C87.clause, C88.clause, C89.clause, C90.clause, C91.clause, C92.clause, C93.clause, C94.clause, C95.clause, C96.clause, C97.clause, C98.clause, C99.clause, C100.clause, C101.clause, C102.clause, C103.clause, C104.clause, C105.clause, C106.clause, C107.clause, C108.clause, C109.clause, C110.clause, C111.clause, C112.clause, C113.clause, C114.clause, C115.clause, C116.clause, C117.clause, C118.clause, C119.clause, C120.clause, C121.clause, C122.clause, C123.clause, C124.clause, C125.clause, C126.clause, C127.clause, C128.clause, C129.clause, C130.clause, C131.clause, C132.clause]
theorem clauses_hold (p : UpperPlacement a h b c e f X) (hbox : BoundsRpmmmmpmm.Stage0.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel false (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel true (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel true (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel false (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel true (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel true (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel false (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel true (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel true (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel true (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel false (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel false (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel true (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel false (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel false (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel false (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel true (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel true (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel true (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel true (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel false (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel false (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel true (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel false (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel false (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel true (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel true (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel false (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel false (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel false (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel true (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel true (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel false (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel false (by decide) (by decide +kernel)),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel false (by decide) (by decide +kernel)),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel false (by decide) (by decide +kernel)),
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel false (by decide) (by decide +kernel)),
    (by rw [← C37.index_eq]; exact equation_clause hs C37.rel true (by decide) (by decide +kernel)),
    (by rw [← C38.index_eq]; exact equation_clause hs C38.rel false (by decide) (by decide +kernel)),
    (by rw [← C39.index_eq]; exact equation_clause hs C39.rel false (by decide) (by decide +kernel)),
    (by rw [← C40.index_eq]; exact equation_clause hs C40.rel true (by decide) (by decide +kernel)),
    (by rw [← C41.index_eq]; exact equation_clause hs C41.rel true (by decide) (by decide +kernel)),
    (by rw [← C42.index_eq]; exact equation_clause hs C42.rel false (by decide) (by decide +kernel)),
    (by rw [← C43.index_eq]; exact equation_clause hs C43.rel false (by decide) (by decide +kernel)),
    (by rw [← C44.index_eq]; exact equation_clause hs C44.rel true (by decide) (by decide +kernel)),
    (by rw [← C45.index_eq]; exact equation_clause hs C45.rel false (by decide) (by decide +kernel)),
    (by rw [← C46.index_eq]; exact equation_clause hs C46.rel false (by decide) (by decide +kernel)),
    (by rw [← C47.index_eq]; exact equation_clause hs C47.rel true (by decide) (by decide +kernel)),
    (by rw [← C48.index_eq]; exact equation_clause hs C48.rel true (by decide) (by decide +kernel)),
    (by rw [← C49.index_eq]; exact equation_clause hs C49.rel true (by decide) (by decide +kernel)),
    (by rw [← C50.index_eq]; exact equation_clause hs C50.rel false (by decide) (by decide +kernel)),
    (by rw [← C51.index_eq]; exact equation_clause hs C51.rel true (by decide) (by decide +kernel)),
    (by rw [← C52.index_eq]; exact equation_clause hs C52.rel false (by decide) (by decide +kernel)),
    (by rw [← C53.index_eq]; exact equation_clause hs C53.rel false (by decide) (by decide +kernel)),
    (by rw [← C54.index_eq]; exact equation_clause hs C54.rel true (by decide) (by decide +kernel)),
    (by rw [← C55.index_eq]; exact equation_clause hs C55.rel true (by decide) (by decide +kernel)),
    (by rw [← C56.index_eq]; exact equation_clause hs C56.rel true (by decide) (by decide +kernel)),
    (by rw [← C57.index_eq]; exact equation_clause hs C57.rel false (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (2,3,8,4,5) true (by decide +kernel) (by decide +kernel),
    signed_clause hs C59.terms (by simpa [C59.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.2.2) (by decide +kernel),
    signed_clause hs C60.terms (by
      have h := p.upper_area.1
      norm_num [C60.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    signed_clause hs C61.terms (by
      have h := p.upper_area.2
      norm_num [C61.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    signed_clause hs C62.terms (by
      have hO := p.occupied_ear 4 1 (by decide) (triangleTests_sound (a := 4) (b := 5) (c := 9) (x := 7) hs (by decide +kernel))
      have hcap := p.other_ear_area_lt (p.interior 2).2.1 (p.interior 3).2.2.2 (i := 4) (j := 0) (by decide) hO
      change sarea (W 0) (W 2) (W 3) < 249/1000 at hcap
      norm_num [C62.terms,SignedPoly.evaluate,Bracket.eval]
      linarith only [hcap]) (by decide +kernel),
    signed_clause hs C63.terms (by
      have hO := p.occupied_ear 4 1 (by decide) (triangleTests_sound (a := 4) (b := 5) (c := 9) (x := 7) hs (by decide +kernel))
      have hcap := p.other_ear_area_lt (p.interior 2).2.1 (p.interior 3).2.2.2 (i := 4) (j := 5) (by decide) hO
      change sarea (W 5) (W 9) (W 1) < 249/1000 at hcap
      norm_num [C63.terms,SignedPoly.evaluate,Bracket.eval]
      linarith only [hcap]) (by decide +kernel),
    (by rw [← C64.index_eq]; exact equation_clause hs C64.rel true (by decide) (by decide +kernel)),
    (by rw [← C65.index_eq]; exact equation_clause hs C65.rel false (by decide) (by decide +kernel)),
    (by rw [← C66.index_eq]; exact equation_clause hs C66.rel false (by decide) (by decide +kernel)),
    (by rw [← C67.index_eq]; exact equation_clause hs C67.rel true (by decide) (by decide +kernel)),
    (by rw [← C68.index_eq]; exact equation_clause hs C68.rel true (by decide) (by decide +kernel)),
    (by rw [← C69.index_eq]; exact equation_clause hs C69.rel true (by decide) (by decide +kernel)),
    (by rw [← C70.index_eq]; exact equation_clause hs C70.rel true (by decide) (by decide +kernel)),
    (by rw [← C71.index_eq]; exact equation_clause hs C71.rel true (by decide) (by decide +kernel)),
    (by rw [← C72.index_eq]; exact equation_clause hs C72.rel false (by decide) (by decide +kernel)),
    (by rw [← C73.index_eq]; exact equation_clause hs C73.rel true (by decide) (by decide +kernel)),
    (by rw [← C74.index_eq]; exact equation_clause hs C74.rel false (by decide) (by decide +kernel)),
    (by rw [← C75.index_eq]; exact equation_clause hs C75.rel true (by decide) (by decide +kernel)),
    (by rw [← C76.index_eq]; exact equation_clause hs C76.rel false (by decide) (by decide +kernel)),
    (by rw [← C77.index_eq]; exact equation_clause hs C77.rel false (by decide) (by decide +kernel)),
    (by rw [← C78.index_eq]; exact equation_clause hs C78.rel true (by decide) (by decide +kernel)),
    (by rw [← C79.index_eq]; exact equation_clause hs C79.rel true (by decide) (by decide +kernel)),
    (by rw [← C80.index_eq]; exact equation_clause hs C80.rel false (by decide) (by decide +kernel)),
    (by rw [← C81.index_eq]; exact equation_clause hs C81.rel false (by decide) (by decide +kernel)),
    (by rw [← C82.index_eq]; exact equation_clause hs C82.rel true (by decide) (by decide +kernel)),
    (by rw [← C83.index_eq]; exact equation_clause hs C83.rel true (by decide) (by decide +kernel)),
    (by rw [← C84.index_eq]; exact equation_clause hs C84.rel true (by decide) (by decide +kernel)),
    (by rw [← C85.index_eq]; exact equation_clause hs C85.rel true (by decide) (by decide +kernel)),
    (by rw [← C86.index_eq]; exact equation_clause hs C86.rel false (by decide) (by decide +kernel)),
    (by rw [← C87.index_eq]; exact equation_clause hs C87.rel false (by decide) (by decide +kernel)),
    (by rw [← C88.index_eq]; exact equation_clause hs C88.rel true (by decide) (by decide +kernel)),
    (by rw [← C89.index_eq]; exact equation_clause hs C89.rel false (by decide) (by decide +kernel)),
    (by rw [← C90.index_eq]; exact equation_clause hs C90.rel false (by decide) (by decide +kernel)),
    (by rw [← C91.index_eq]; exact equation_clause hs C91.rel true (by decide) (by decide +kernel)),
    (by rw [← C92.index_eq]; exact equation_clause hs C92.rel true (by decide) (by decide +kernel)),
    (by rw [← C93.index_eq]; exact equation_clause hs C93.rel false (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (2,3,8,4,7) true (by decide +kernel) (by decide +kernel),
    signed_clause hs C95.terms (by simpa [C95.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.1) (by decide +kernel),
    (by rw [← C96.index_eq]; exact equation_clause hs C96.rel true (by decide) (by decide +kernel)),
    (by rw [← C97.index_eq]; exact equation_clause hs C97.rel true (by decide) (by decide +kernel)),
    (by rw [← C98.index_eq]; exact equation_clause hs C98.rel true (by decide) (by decide +kernel)),
    (by rw [← C99.index_eq]; exact equation_clause hs C99.rel false (by decide) (by decide +kernel)),
    (by rw [← C100.index_eq]; exact equation_clause hs C100.rel true (by decide) (by decide +kernel)),
    (by rw [← C101.index_eq]; exact equation_clause hs C101.rel true (by decide) (by decide +kernel)),
    (by rw [← C102.index_eq]; exact equation_clause hs C102.rel true (by decide) (by decide +kernel)),
    (by rw [← C103.index_eq]; exact equation_clause hs C103.rel true (by decide) (by decide +kernel)),
    (by rw [← C104.index_eq]; exact equation_clause hs C104.rel false (by decide) (by decide +kernel)),
    (by rw [← C105.index_eq]; exact equation_clause hs C105.rel true (by decide) (by decide +kernel)),
    (by rw [← C106.index_eq]; exact equation_clause hs C106.rel true (by decide) (by decide +kernel)),
    (by rw [← C107.index_eq]; exact equation_clause hs C107.rel false (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (5,9,1,0,6) true (by decide +kernel) (by decide +kernel),
    ear_support_clause hs 1 9 5 4 3 false (38/125) (66/125) (351/1000) (1399489/1000000) (by decide +kernel) (by norm_num)
      (square_floor hs (1,9,5) false (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (1,9,5) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (9,5,4) false (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (9,5,4) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (5,4,3) false (351/1000) (31/251) (by decide) (by decide +kernel) (by norm_num) (floor_seed hs (5,4,3) false (31/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmmpmm.Stage0.terminalBox 5 4 3 true
              [(-1,[]), (-1,[2, 3]), (1,[3, 4]), (1,[2])] ((-31/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]))) (by decide +kernel),
    (by rw [← C110.index_eq]; exact equation_clause hs C110.rel false (by decide) (by decide +kernel)),
    (by rw [← C111.index_eq]; exact equation_clause hs C111.rel true (by decide) (by decide +kernel)),
    (by rw [← C112.index_eq]; exact equation_clause hs C112.rel false (by decide) (by decide +kernel)),
    (by rw [← C113.index_eq]; exact equation_clause hs C113.rel true (by decide) (by decide +kernel)),
    (by rw [← C114.index_eq]; exact equation_clause hs C114.rel false (by decide) (by decide +kernel)),
    (by rw [← C115.index_eq]; exact equation_clause hs C115.rel true (by decide) (by decide +kernel)),
    (by rw [← C116.index_eq]; exact equation_clause hs C116.rel false (by decide) (by decide +kernel)),
    (by rw [← C117.index_eq]; exact equation_clause hs C117.rel true (by decide) (by decide +kernel)),
    (by rw [← C118.index_eq]; exact equation_clause hs C118.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (5,4,8,3,2) false (by decide +kernel) (by decide +kernel),
    (by rw [← C120.index_eq]; exact equation_clause hs C120.rel true (by decide) (by decide +kernel)),
    (by rw [← C121.index_eq]; exact equation_clause hs C121.rel false (by decide) (by decide +kernel)),
    (by rw [← C122.index_eq]; exact equation_clause hs C122.rel false (by decide) (by decide +kernel)),
    (by rw [← C123.index_eq]; exact equation_clause hs C123.rel true (by decide) (by decide +kernel)),
    (by rw [← C124.index_eq]; exact equation_clause hs C124.rel true (by decide) (by decide +kernel)),
    (by rw [← C125.index_eq]; exact equation_clause hs C125.rel true (by decide) (by decide +kernel)),
    (by rw [← C126.index_eq]; exact equation_clause hs C126.rel false (by decide) (by decide +kernel)),
    (by rw [← C127.index_eq]; exact equation_clause hs C127.rel true (by decide) (by decide +kernel)),
    (by rw [← C128.index_eq]; exact equation_clause hs C128.rel true (by decide) (by decide +kernel)),
    (by rw [← C129.index_eq]; exact equation_clause hs C129.rel true (by decide) (by decide +kernel)),
    (by rw [← C130.index_eq]; exact equation_clause hs C130.rel true (by decide) (by decide +kernel)),
    (by rw [← C131.index_eq]; exact equation_clause hs C131.rel false (by decide) (by decide +kernel)),
    (by rw [← C132.index_eq]; exact equation_clause hs C132.rel true (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [81, 71, 78, 76, 21], ⟨13, true, (106073/1000000)⟩⟩, ⟨.polynomial 1, [82, 69, 80, 76, 20], ⟨28, true, (103239/1000000)⟩⟩, ⟨.polynomial 2, [78, 66, 77, 72, 17], ⟨36, true, (103239/1000000)⟩⟩, ⟨.polynomial 3, [84, 44, 2, 65, 22], ⟨123, true, (107401/1000000)⟩⟩, ⟨.polynomial 4, [85, 44, 80, 63, 17], ⟨38, true, (243/2500)⟩⟩, ⟨.polynomial 5, [1, 45, 64, 46, 18], ⟨138, true, (98979/1000000)⟩⟩, ⟨.polynomial 6, [82, 58, 75, 68, 27], ⟨357, true, (131143/1000000)⟩⟩, ⟨.polynomial 7, [76, 58, 75, 59, 28], ⟨578, true, (131143/1000000)⟩⟩]
def state0 : List Endpoint := [⟨578, true, (131143/1000000)⟩, ⟨357, true, (131143/1000000)⟩, ⟨138, true, (98979/1000000)⟩, ⟨38, true, (243/2500)⟩, ⟨123, true, (107401/1000000)⟩, ⟨36, true, (103239/1000000)⟩, ⟨28, true, (103239/1000000)⟩, ⟨13, true, (106073/1000000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [84, 40, 75, 54, 25], ⟨359, true, (297263/1000000)⟩⟩, ⟨.polynomial 9, [85, 36, 80, 0, 15], ⟨59, true, (105177/1000000)⟩⟩, ⟨.polynomial 10, [78, 42, 0, 43, 10], ⟨45, true, (71829/250000)⟩⟩, ⟨.polynomial 10, [79, 43, 1, 44, 28], ⟨589, true, (294793/1000000)⟩⟩, ⟨.polynomial 11, [83, 0, 80, 39, 13], ⟨59, true, (2739/25000)⟩⟩, ⟨.polynomial 12, [59, 40, 54, 45, 16], ⟨359, true, (89089/250000)⟩⟩, ⟨.polynomial 13, [13, 41, 79, 55, 18], ⟨15, true, (21567/200000)⟩⟩, ⟨.polynomial 14, [60, 42, 53, 50, 21], ⟨149, true, (66921/500000)⟩⟩]
def state1 : List Endpoint := [⟨149, true, (66921/500000)⟩, ⟨15, true, (21567/200000)⟩, ⟨359, true, (89089/250000)⟩, ⟨59, true, (2739/25000)⟩, ⟨589, true, (294793/1000000)⟩, ⟨45, true, (71829/250000)⟩, ⟨59, true, (105177/1000000)⟩, ⟨359, true, (297263/1000000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 15, [11, 49, 84, 59, 32], ⟨358, true, (97719/1000000)⟩⟩, ⟨.polynomial 16, [59, 42, 53, 49, 22], ⟨469, true, (59223/500000)⟩⟩, ⟨.polynomial 17, [45, 15, 56, 88, 4, 84, 24], ⟨69, true, (68787/500000)⟩⟩, ⟨.polynomial 18, [44, 14, 55, 87, 5, 83, 33], ⟨356, true, (142387/1000000)⟩⟩, ⟨.polynomial 19, [54, 69, 44, 77, 50, 74, 22], ⟨127, true, (76933/500000)⟩⟩, ⟨.polynomial 20, [95, 1, 87, 67, 94, 62, 40], ⟨146, true, (101849/1000000)⟩⟩, ⟨.polynomial 21, [45, 68, 52, 63, 6, 15, 27], ⟨147, true, (62139/500000)⟩⟩, ⟨.polynomial 22, [12, 61, 55, 22, 10, 68, 29], ⟨49, true, (5571/31250)⟩⟩]
def state2 : List Endpoint := [⟨49, true, (5571/31250)⟩, ⟨147, true, (62139/500000)⟩, ⟨146, true, (101849/1000000)⟩, ⟨127, true, (76933/500000)⟩, ⟨356, true, (142387/1000000)⟩, ⟨69, true, (68787/500000)⟩, ⟨469, true, (59223/500000)⟩, ⟨358, true, (97719/1000000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 23, [77, 62, 49, 20, 74, 63, 30], ⟨269, true, (93393/1000000)⟩⟩, ⟨.polynomial 24, [83, 61, 78, 67, 81, 11, 37], ⟨456, true, (106467/1000000)⟩⟩, ⟨.polynomial 25, [105, 3, 78, 100, 95, 83, 29], ⟨27, true, (143843/1000000)⟩⟩, ⟨.polynomial 26, [95, 57, 90, 61, 14, 58, 27], ⟨47, true, (142209/1000000)⟩⟩, ⟨.polynomial 27, [69, 59, 22, 62, 11, 5, 29], ⟨347, true, (102333/1000000)⟩⟩, ⟨.polynomial 28, [70, 59, 56, 0, 67, 63, 34], ⟨147, true, (33203/250000)⟩⟩, ⟨.polynomial 29, [100, 60, 56, 6, 99, 12, 32], ⟨67, true, (111227/1000000)⟩⟩, ⟨.polynomial 30, [60, 61, 57, 15, 59, 13, 33], ⟨167, true, (102643/1000000)⟩⟩]
def state3 : List Endpoint := [⟨167, true, (102643/1000000)⟩, ⟨67, true, (111227/1000000)⟩, ⟨147, true, (33203/250000)⟩, ⟨347, true, (102333/1000000)⟩, ⟨47, true, (142209/1000000)⟩, ⟨27, true, (143843/1000000)⟩, ⟨456, true, (106467/1000000)⟩, ⟨269, true, (93393/1000000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.polynomial 31, [3, 59, 62, 73, 74, 60, 35], ⟨379, true, (41323/250000)⟩⟩, ⟨.polynomial 32, [13, 98, 103, 71, 30, 60, 52], ⟨169, true, (114871/1000000)⟩⟩, ⟨.polynomial 33, [17, 3, 102, 71, 29, 60, 53], ⟨678, true, (1927/20000)⟩⟩, ⟨.polynomial 34, [18, 16, 103, 71, 30, 60, 54], ⟨689, true, (59957/500000)⟩⟩, ⟨.polynomial 35, [82, 2, 71, 72, 81, 61, 42], ⟨469, true, (180887/1000000)⟩⟩, ⟨.polynomial 36, [113, 60, 22, 4, 36, 61, 43], ⟨79, true, (105227/1000000)⟩⟩, ⟨.polynomial 37, [71, 0, 106, 68, 110, 62, 55], ⟨789, true, (72663/500000)⟩⟩, ⟨.polynomial 38, [97, 62, 93, 69, 96, 63, 42], ⟨279, true, (79367/500000)⟩⟩]
def state4 : List Endpoint := [⟨279, true, (79367/500000)⟩, ⟨789, true, (72663/500000)⟩, ⟨79, true, (105227/1000000)⟩, ⟨469, true, (180887/1000000)⟩, ⟨689, true, (59957/500000)⟩, ⟨678, true, (1927/20000)⟩, ⟨169, true, (114871/1000000)⟩, ⟨379, true, (41323/250000)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def kept5 : List Endpoint := [⟨279, true, (79367/500000)⟩, ⟨789, true, (72663/500000)⟩, ⟨469, true, (180887/1000000)⟩, ⟨689, true, (59957/500000)⟩, ⟨678, true, (1927/20000)⟩, ⟨169, true, (114871/1000000)⟩, ⟨167, true, (102643/1000000)⟩, ⟨67, true, (111227/1000000)⟩, ⟨147, true, (33203/250000)⟩, ⟨47, true, (142209/1000000)⟩, ⟨27, true, (143843/1000000)⟩, ⟨456, true, (106467/1000000)⟩, ⟨269, true, (93393/1000000)⟩, ⟨146, true, (101849/1000000)⟩, ⟨127, true, (76933/500000)⟩, ⟨356, true, (142387/1000000)⟩, ⟨69, true, (68787/500000)⟩, ⟨358, true, (97719/1000000)⟩, ⟨15, true, (21567/200000)⟩, ⟨578, true, (131143/1000000)⟩, ⟨357, true, (131143/1000000)⟩, ⟨138, true, (98979/1000000)⟩, ⟨38, true, (243/2500)⟩, ⟨123, true, (107401/1000000)⟩, ⟨36, true, (103239/1000000)⟩, ⟨28, true, (103239/1000000)⟩, ⟨589, false, (44601930313/63001000000)⟩, ⟨158, false, (2908323117/3465055000)⟩, ⟨459, false, (1329069793/2761000000)⟩, ⟨145, false, (31657/55000)⟩, ⟨139, false, (69/100)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨289, false, (220/251)⟩, ⟨129, false, (65273183/125500000)⟩, ⟨125, false, (26215380153/31500500000)⟩, ⟨249, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨239, false, (189/251)⟩, ⟨235, false, (189/251)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (26224608419/31500500000)⟩, ⟨35, false, (220/251)⟩, ⟨29, false, (7141630101/13750000000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨459, true, (279/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨345, true, (31/251)⟩, ⟨268, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨247, true, (279/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (23343/55000)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (279/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨48, true, (279/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked5 : references state4 [0, 1, 3, 4, 5, 6, 8, 9, 10, 12, 13, 14, 15, 18, 19, 20, 21, 23, 25, 32, 33, 34, 35, 36, 37, 38, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 57, 58, 59, 60, 61, 62, 63, 64, 66, 67, 68, 70, 72, 73, 74, 76, 77, 79, 81, 83, 84, 85, 86, 87, 88, 89, 92, 93, 95, 96, 97, 99, 100, 101, 104, 105, 108, 109, 112, 113, 116, 117, 118, 120, 121] = some kept5 := by decide +kernel

def steps5 : List Step := [⟨.polynomial 39, [64, 48, 60, 53, 63, 49, 29], ⟨379, true, (25083/125000)⟩⟩, ⟨.polynomial 40, [11, 80, 69], ⟨25, true, (329843/1000000)⟩⟩, ⟨.polynomial 41, [26, 83, 64], ⟨34, true, (289239/1000000)⟩⟩, ⟨.polynomial 42, [27, 10, 61], ⟨37, true, (153733/500000)⟩⟩, ⟨.polynomial 43, [28, 20, 61], ⟨39, true, (333813/1000000)⟩⟩, ⟨.polynomial 44, [14, 84, 61], ⟨45, true, (328209/1000000)⟩⟩, ⟨.polynomial 45, [85, 13, 56], ⟨56, true, (297227/1000000)⟩⟩, ⟨.polynomial 46, [14, 83, 11], ⟨78, true, (300577/1000000)⟩⟩]
def state5 : List Endpoint := [⟨78, true, (300577/1000000)⟩, ⟨56, true, (297227/1000000)⟩, ⟨45, true, (328209/1000000)⟩, ⟨39, true, (333813/1000000)⟩, ⟨37, true, (153733/500000)⟩, ⟨34, true, (289239/1000000)⟩, ⟨25, true, (329843/1000000)⟩, ⟨379, true, (25083/125000)⟩] ++ kept5
theorem checked5 : replayWithCorners facts clauses kept5 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.polynomial 47, [84, 24, 11], ⟨89, true, (43811/125000)⟩⟩, ⟨.polynomial 48, [84, 78, 24], ⟨235, true, (328387/1000000)⟩⟩, ⟨.polynomial 49, [81, 79, 21], ⟨245, true, (292467/1000000)⟩⟩, ⟨.polynomial 50, [82, 23, 13], ⟨249, true, (4591/12500)⟩⟩, ⟨.polynomial 51, [80, 26, 64], ⟨125, true, (169933/500000)⟩⟩, ⟨.polynomial 52, [81, 13, 62], ⟨259, true, (172367/500000)⟩⟩, ⟨.polynomial 53, [34, 13, 63], ⟨359, true, (424807/1000000)⟩⟩, ⟨.polynomial 54, [74, 72, 20], ⟨139, true, (300871/1000000)⟩⟩]
def state6 : List Endpoint := [⟨139, true, (300871/1000000)⟩, ⟨359, true, (424807/1000000)⟩, ⟨259, true, (172367/500000)⟩, ⟨125, true, (169933/500000)⟩, ⟨249, true, (4591/12500)⟩, ⟨245, true, (292467/1000000)⟩, ⟨235, true, (328387/1000000)⟩, ⟨89, true, (43811/125000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.polynomial 55, [72, 24, 68], ⟨145, true, (79703/250000)⟩⟩, ⟨.polynomial 56, [69, 67, 23], ⟨156, true, (288643/1000000)⟩⟩, ⟨.polynomial 57, [37, 67, 19], ⟨589, true, (369469/1000000)⟩⟩, ⟨.polynomial 58, [9, 56], ⟨234, true, (53447/500000)⟩⟩, ⟨.polynomial 59, [38], ⟨13, true, (21567/200000)⟩⟩, ⟨.polynomial 60, [4], ⟨134, false, (170297/250000)⟩⟩, ⟨.polynomial 61, [82], ⟨345, false, (153/500)⟩⟩, ⟨.polynomial 62, [], ⟨23, false, (249/1000)⟩⟩]
def state7 : List Endpoint := [⟨23, false, (249/1000)⟩, ⟨345, false, (153/500)⟩, ⟨134, false, (170297/250000)⟩, ⟨13, true, (21567/200000)⟩, ⟨234, true, (53447/500000)⟩, ⟨589, true, (369469/1000000)⟩, ⟨156, true, (288643/1000000)⟩, ⟨145, true, (79703/250000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.polynomial 63, [], ⟨159, false, (249/1000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 0,5, false⟩, [72, 96, 106, 108, 71, 67], ⟨56, false, (597/1000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 0,3, true⟩, [72, 94, 105, 36, 112, 70], ⟨37, false, (627687/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 0,8, true⟩, [73, 95, 106, 37, 52, 68], ⟨78, false, (626307/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 2,4, true⟩, [74, 96, 107, 38, 75, 65], ⟨247, false, (597/1000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 3,5, false⟩, [75, 97, 108, 39, 111, 19], ⟨357, true, (137799/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 3,1, false⟩, [76, 98, 109, 40, 9, 53, 62], ⟨137, false, (152803/250000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 3,8, false⟩, [77, 99, 110, 41, 53, 104, 48], ⟨378, true, (94549/1000000)⟩⟩]
def state8 : List Endpoint := [⟨378, true, (94549/1000000)⟩, ⟨137, false, (152803/250000)⟩, ⟨357, true, (137799/1000000)⟩, ⟨247, false, (597/1000)⟩, ⟨78, false, (626307/1000000)⟩, ⟨37, false, (627687/1000000)⟩, ⟨56, false, (597/1000)⟩, ⟨159, false, (249/1000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def steps9 : List Step := [⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [76, 47, 25, 56, 109, 16, 83], ⟨169, true, (16349/100000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 4,8, true⟩, [77, 3, 112, 29, 113, 94, 88], ⟨478, true, (61121/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [78, 4, 113, 30, 111, 18, 85], ⟨179, true, (7191/62500)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 4,8, true⟩, [8, 93, 42, 59, 115, 96, 1], ⟨468, true, (125367/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 5,8, true⟩, [79, 93, 52, 60, 114, 53, 17], ⟨568, true, (49507/250000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 7,8, true⟩, [80, 94, 53, 61, 29, 5, 38], ⟨678, true, (123861/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 4,8, true⟩, [12, 88, 45, 117, 118, 93, 2], ⟨478, true, (15877/125000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 5,8, true⟩, [13, 89, 46, 118, 117, 2], ⟨578, true, (138959/1000000)⟩⟩]
def state9 : List Endpoint := [⟨578, true, (138959/1000000)⟩, ⟨478, true, (15877/125000)⟩, ⟨678, true, (123861/1000000)⟩, ⟨568, true, (49507/250000)⟩, ⟨468, true, (125367/1000000)⟩, ⟨179, true, (7191/62500)⟩, ⟨478, true, (61121/500000)⟩, ⟨169, true, (16349/100000)⟩] ++ state8
theorem checked9 : replayWithCorners facts clauses state8 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.barycentric ⟨(0,8,5), 6, 0,5, false⟩, [81, 3, 116, 33, 81], ⟨56, false, (585467/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 3,5, true⟩, [82, 4, 117, 34, 85, 58], ⟨356, false, (45313/100000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 2,3, false⟩, [14, 4, 118, 49, 128, 116, 115], ⟨236, true, (120619/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 0,1, true⟩, [82, 58, 112, 0, 127, 22, 61], ⟨16, true, (12151/125000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 6, 4,5, false⟩, [82, 101, 56, 1, 33, 108, 98], ⟨456, true, (84641/500000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 2,9, true⟩, [82, 0, 114, 116, 33, 31], ⟨269, true, (95967/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 3,8, false⟩, [83, 1, 115, 117, 119, 107, 63], ⟨368, true, (23409/250000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 6, 4,7, false⟩, [80, 50, 1, 112, 117, 8, 100], ⟨467, true, (122171/1000000)⟩⟩]
def state10 : List Endpoint := [⟨467, true, (122171/1000000)⟩, ⟨368, true, (23409/250000)⟩, ⟨269, true, (95967/1000000)⟩, ⟨456, true, (84641/500000)⟩, ⟨16, true, (12151/125000)⟩, ⟨236, true, (120619/1000000)⟩, ⟨356, false, (45313/100000)⟩, ⟨56, false, (585467/1000000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def kept11 : List Endpoint := [⟨467, true, (122171/1000000)⟩, ⟨368, true, (23409/250000)⟩, ⟨16, true, (12151/125000)⟩, ⟨236, true, (120619/1000000)⟩, ⟨356, false, (45313/100000)⟩, ⟨56, false, (585467/1000000)⟩, ⟨578, true, (138959/1000000)⟩, ⟨478, true, (15877/125000)⟩, ⟨568, true, (49507/250000)⟩, ⟨468, true, (125367/1000000)⟩, ⟨179, true, (7191/62500)⟩, ⟨169, true, (16349/100000)⟩, ⟨137, false, (152803/250000)⟩, ⟨357, true, (137799/1000000)⟩, ⟨247, false, (597/1000)⟩, ⟨37, false, (627687/1000000)⟩, ⟨159, false, (249/1000)⟩, ⟨23, false, (249/1000)⟩, ⟨345, false, (153/500)⟩, ⟨134, false, (170297/250000)⟩, ⟨234, true, (53447/500000)⟩, ⟨156, true, (288643/1000000)⟩, ⟨145, true, (79703/250000)⟩, ⟨139, true, (300871/1000000)⟩, ⟨359, true, (424807/1000000)⟩, ⟨125, true, (169933/500000)⟩, ⟨89, true, (43811/125000)⟩, ⟨56, true, (297227/1000000)⟩, ⟨45, true, (328209/1000000)⟩, ⟨39, true, (333813/1000000)⟩, ⟨34, true, (289239/1000000)⟩, ⟨25, true, (329843/1000000)⟩, ⟨379, true, (25083/125000)⟩, ⟨789, true, (72663/500000)⟩, ⟨469, true, (180887/1000000)⟩, ⟨147, true, (33203/250000)⟩, ⟨146, true, (101849/1000000)⟩, ⟨69, true, (68787/500000)⟩, ⟨358, true, (97719/1000000)⟩, ⟨15, true, (21567/200000)⟩, ⟨138, true, (98979/1000000)⟩, ⟨38, true, (243/2500)⟩, ⟨589, false, (44601930313/63001000000)⟩, ⟨158, false, (2908323117/3465055000)⟩, ⟨459, false, (1329069793/2761000000)⟩, ⟨145, false, (31657/55000)⟩, ⟨139, false, (69/100)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨289, false, (220/251)⟩, ⟨129, false, (65273183/125500000)⟩, ⟨125, false, (26215380153/31500500000)⟩, ⟨249, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨239, false, (189/251)⟩, ⟨235, false, (189/251)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (26224608419/31500500000)⟩, ⟨35, false, (220/251)⟩, ⟨29, false, (7141630101/13750000000)⟩, ⟨25, false, (69/100)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨459, true, (279/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨345, true, (31/251)⟩, ⟨268, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (23343/55000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨48, true, (279/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked11 : references state10 [0, 1, 4, 5, 6, 7, 8, 9, 11, 12, 13, 15, 17, 18, 19, 21, 23, 24, 25, 26, 28, 30, 31, 32, 33, 35, 39, 41, 42, 43, 45, 46, 47, 49, 50, 56, 61, 64, 65, 66, 69, 70, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 97, 98, 99, 100, 101, 102, 103, 104, 105, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 119, 120, 121, 124, 125, 126, 127, 128, 129, 130, 132, 133, 134] = some kept11 := by decide +kernel

def steps11 : List Step := [⟨.barycentric ⟨(3,4,1), 6, 0,2, false⟩, [19, 36, 72, 75, 95, 94, 93], ⟨26, true, (118393/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 7,9, false⟩, [20, 37, 73, 76, 33, 68, 11], ⟨679, true, (28027/250000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 3,5, false⟩, [48, 13, 73, 74, 75, 26], ⟨356, true, (30159/200000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 4,5, false⟩, [49, 14, 74, 75, 80, 25, 71], ⟨456, true, (170787/1000000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 5,1, true⟩, [50, 15, 75, 76, 52, 69], ⟨156, false, (627687/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,2, false⟩, [50, 71, 40, 75, 99, 36, 98], ⟨27, true, (177703/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 0,3, false⟩, [50, 69, 73, 76, 36, 98, 35], ⟨37, true, (376049/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 0,6, false⟩, [51, 70, 74, 77, 98, 34, 44], ⟨67, true, (141067/1000000)⟩⟩]
def state11 : List Endpoint := [⟨67, true, (141067/1000000)⟩, ⟨37, true, (376049/1000000)⟩, ⟨27, true, (177703/1000000)⟩, ⟨156, false, (627687/1000000)⟩, ⟨456, true, (170787/1000000)⟩, ⟨356, true, (30159/200000)⟩, ⟨679, true, (28027/250000)⟩, ⟨26, true, (118393/1000000)⟩] ++ kept11
theorem checked11 : replayWithCorners facts clauses kept11 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.barycentric ⟨(4,5,9), 7, 0,8, false⟩, [52, 71, 75, 78, 98, 96, 34], ⟨78, true, (93247/250000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 2,1, true⟩, [53, 72, 76, 79, 93, 34, 89], ⟨127, true, (204723/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 3,1, true⟩, [54, 73, 77, 80, 86, 83, 33], ⟨137, true, (400691/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 1,6, false⟩, [55, 74, 78, 81, 47, 32, 22], ⟨167, true, (74923/500000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 3,4, false⟩, [7, 0, 76, 78, 89, 88, 87], ⟨347, true, (74693/500000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 3,8, false⟩, [8, 1, 77, 79, 51, 53, 14], ⟨378, true, (47701/500000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 3,6, true⟩, [56, 47, 77, 20, 11, 15, 85], ⟨367, true, (104947/1000000)⟩⟩, ⟨.polynomial 64, [9, 104, 96], ⟨25, true, (363703/1000000)⟩⟩]
def state12 : List Endpoint := [⟨25, true, (363703/1000000)⟩, ⟨367, true, (104947/1000000)⟩, ⟨378, true, (47701/500000)⟩, ⟨347, true, (74693/500000)⟩, ⟨167, true, (74923/500000)⟩, ⟨137, true, (400691/1000000)⟩, ⟨127, true, (204723/1000000)⟩, ⟨78, true, (93247/250000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.polynomial 65, [107, 102, 25], ⟨48, true, (311367/1000000)⟩⟩, ⟨.polynomial 66, [106, 9, 81], ⟨56, true, (327067/1000000)⟩⟩, ⟨.polynomial 67, [21, 100, 15], ⟨235, true, (182207/500000)⟩⟩, ⟨.polynomial 68, [22, 98, 4], ⟨237, true, (159283/500000)⟩⟩, ⟨.polynomial 69, [103, 102, 16], ⟨245, true, (356787/1000000)⟩⟩, ⟨.polynomial 70, [104, 100, 21], ⟨247, true, (308171/1000000)⟩⟩, ⟨.polynomial 71, [103, 12, 88], ⟨125, true, (390723/1000000)⟩⟩, ⟨.polynomial 72, [105, 101, 31], ⟨258, true, (96007/250000)⟩⟩]
def state13 : List Endpoint := [⟨258, true, (96007/250000)⟩, ⟨125, true, (390723/1000000)⟩, ⟨247, true, (308171/1000000)⟩, ⟨245, true, (356787/1000000)⟩, ⟨237, true, (159283/500000)⟩, ⟨235, true, (182207/500000)⟩, ⟨56, true, (327067/1000000)⟩, ⟨48, true, (311367/1000000)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def steps14 : List Step := [⟨.polynomial 73, [37, 56, 87], ⟨359, true, (431463/1000000)⟩⟩, ⟨.polynomial 74, [97, 96, 36], ⟨139, true, (34949/100000)⟩⟩, ⟨.polynomial 75, [92, 90, 14], ⟨156, true, (167923/500000)⟩⟩, ⟨.polynomial 76, [91, 90, 25], ⟨569, true, (74527/250000)⟩⟩, ⟨.polynomial 77, [34, 91, 61], ⟨589, true, (75457/200000)⟩⟩, ⟨.polynomial 0, [124, 68, 122, 121, 91], ⟨13, true, (108073/1000000)⟩⟩, ⟨.polynomial 1, [125, 118, 14, 71, 90], ⟨28, true, (113969/1000000)⟩⟩, ⟨.polynomial 2, [123, 117, 72, 13, 88], ⟨36, true, (109907/1000000)⟩⟩]
def state14 : List Endpoint := [⟨36, true, (109907/1000000)⟩, ⟨28, true, (113969/1000000)⟩, ⟨13, true, (108073/1000000)⟩, ⟨589, true, (75457/200000)⟩, ⟨569, true, (74527/250000)⟩, ⟨156, true, (167923/500000)⟩, ⟨139, true, (34949/100000)⟩, ⟨359, true, (431463/1000000)⟩] ++ state13
theorem checked14 : replayWithCorners facts clauses state13 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.polynomial 3, [127, 105, 2, 13, 92], ⟨123, true, (118569/1000000)⟩⟩, ⟨.polynomial 4, [128, 71, 125, 118, 88], ⟨38, true, (97783/1000000)⟩⟩, ⟨.polynomial 5, [1, 72, 119, 107, 89], ⟨138, true, (101101/1000000)⟩⟩, ⟨.polynomial 78, [112, 0, 109, 108, 54], ⟨358, true, (113079/1000000)⟩⟩, ⟨.polynomial 79, [0, 107, 11, 37, 40], ⟨389, true, (56183/500000)⟩⟩, ⟨.polynomial 80, [57, 106, 16, 111, 55], ⟨248, true, (70461/500000)⟩⟩, ⟨.polynomial 81, [114, 107, 112, 60, 56], ⟨148, true, (225883/1000000)⟩⟩, ⟨.polynomial 6, [131, 120, 128, 20, 101], ⟨357, true, (28531/200000)⟩⟩]
def state15 : List Endpoint := [⟨357, true, (28531/200000)⟩, ⟨148, true, (225883/1000000)⟩, ⟨248, true, (70461/500000)⟩, ⟨389, true, (56183/500000)⟩, ⟨358, true, (113079/1000000)⟩, ⟨138, true, (101101/1000000)⟩, ⟨38, true, (97783/1000000)⟩, ⟨123, true, (118569/1000000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def kept16 : List Endpoint := [⟨357, true, (28531/200000)⟩, ⟨148, true, (225883/1000000)⟩, ⟨248, true, (70461/500000)⟩, ⟨389, true, (56183/500000)⟩, ⟨358, true, (113079/1000000)⟩, ⟨38, true, (97783/1000000)⟩, ⟨123, true, (118569/1000000)⟩, ⟨36, true, (109907/1000000)⟩, ⟨28, true, (113969/1000000)⟩, ⟨13, true, (108073/1000000)⟩, ⟨589, true, (75457/200000)⟩, ⟨569, true, (74527/250000)⟩, ⟨156, true, (167923/500000)⟩, ⟨139, true, (34949/100000)⟩, ⟨359, true, (431463/1000000)⟩, ⟨258, true, (96007/250000)⟩, ⟨125, true, (390723/1000000)⟩, ⟨247, true, (308171/1000000)⟩, ⟨245, true, (356787/1000000)⟩, ⟨237, true, (159283/500000)⟩, ⟨235, true, (182207/500000)⟩, ⟨56, true, (327067/1000000)⟩, ⟨48, true, (311367/1000000)⟩, ⟨25, true, (363703/1000000)⟩, ⟨367, true, (104947/1000000)⟩, ⟨378, true, (47701/500000)⟩, ⟨347, true, (74693/500000)⟩, ⟨137, true, (400691/1000000)⟩, ⟨78, true, (93247/250000)⟩, ⟨37, true, (376049/1000000)⟩, ⟨456, true, (170787/1000000)⟩, ⟨26, true, (118393/1000000)⟩, ⟨368, true, (23409/250000)⟩, ⟨16, true, (12151/125000)⟩, ⟨236, true, (120619/1000000)⟩, ⟨56, false, (585467/1000000)⟩, ⟨478, true, (15877/125000)⟩, ⟨568, true, (49507/250000)⟩, ⟨179, true, (7191/62500)⟩, ⟨137, false, (152803/250000)⟩, ⟨247, false, (597/1000)⟩, ⟨37, false, (627687/1000000)⟩, ⟨159, false, (249/1000)⟩, ⟨23, false, (249/1000)⟩, ⟨345, false, (153/500)⟩, ⟨89, true, (43811/125000)⟩, ⟨45, true, (328209/1000000)⟩, ⟨379, true, (25083/125000)⟩, ⟨789, true, (72663/500000)⟩, ⟨469, true, (180887/1000000)⟩, ⟨15, true, (21567/200000)⟩, ⟨589, false, (44601930313/63001000000)⟩, ⟨158, false, (2908323117/3465055000)⟩, ⟨459, false, (1329069793/2761000000)⟩, ⟨145, false, (31657/55000)⟩, ⟨139, false, (69/100)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨289, false, (220/251)⟩, ⟨129, false, (65273183/125500000)⟩, ⟨125, false, (26215380153/31500500000)⟩, ⟨249, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨239, false, (189/251)⟩, ⟨235, false, (189/251)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (26224608419/31500500000)⟩, ⟨35, false, (220/251)⟩, ⟨29, false, (7141630101/13750000000)⟩, ⟨25, false, (69/100)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨459, true, (279/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨345, true, (31/251)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (23343/55000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked16 : references state15 [0, 1, 2, 3, 4, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 29, 31, 33, 36, 39, 41, 42, 43, 45, 47, 48, 50, 52, 54, 55, 56, 57, 58, 66, 68, 72, 73, 74, 79, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 116, 117, 119, 121, 122, 123, 124, 125, 126, 127, 128, 129, 131, 132, 133, 135] = some kept16 := by decide +kernel

def steps16 : List Step := [⟨.polynomial 7, [95, 15, 94, 87, 71], ⟨578, true, (145299/1000000)⟩⟩, ⟨.polynomial 9, [98, 75, 51, 15, 58], ⟨59, true, (126719/1000000)⟩⟩, ⟨.polynomial 13, [11, 76, 95, 84, 57], ⟨15, true, (21621/200000)⟩⟩, ⟨.polynomial 82, [16, 13, 6, 77, 59], ⟨189, true, (18899/100000)⟩⟩, ⟨.polynomial 83, [79, 103, 31, 27, 4, 102, 61], ⟨27, true, (191271/1000000)⟩⟩, ⟨.polynomial 84, [11, 100, 32, 28, 24, 2, 74], ⟨127, true, (218139/1000000)⟩⟩, ⟨.polynomial 17, [80, 13, 19, 27, 20, 39, 63], ⟨69, true, (94963/500000)⟩⟩, ⟨.polynomial 18, [18, 12, 87, 101, 21, 99, 72], ⟨356, true, (76337/500000)⟩⟩]
def state16 : List Endpoint := [⟨356, true, (76337/500000)⟩, ⟨69, true, (94963/500000)⟩, ⟨127, true, (218139/1000000)⟩, ⟨27, true, (191271/1000000)⟩, ⟨189, true, (18899/100000)⟩, ⟨15, true, (21621/200000)⟩, ⟨59, true, (126719/1000000)⟩, ⟨578, true, (145299/1000000)⟩] ++ kept16
theorem checked16 : replayWithCorners facts clauses kept16 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.polynomial 85, [90, 39, 5, 42, 17, 96, 77], ⟨126, true, (60043/500000)⟩⟩, ⟨.polynomial 86, [87, 43, 13, 98, 92, 97, 53], ⟨268, true, (9929/100000)⟩⟩, ⟨.polynomial 87, [48, 44, 57, 1, 23, 96, 49], ⟨269, true, (115307/1000000)⟩⟩, ⟨.polynomial 22, [57, 24, 88, 20, 9, 95, 68], ⟨49, true, (22663/100000)⟩⟩, ⟨.polynomial 88, [58, 44, 90, 19, 34, 4, 78], ⟨346, true, (631/6250)⟩⟩, ⟨.polynomial 89, [95, 109, 10, 0, 22, 43, 82], ⟨146, true, (107147/1000000)⟩⟩, ⟨.polynomial 26, [108, 90, 59, 93, 12, 50, 65], ⟨47, true, (159943/1000000)⟩⟩, ⟨.polynomial 28, [97, 91, 89, 41, 28, 94, 71], ⟨147, true, (147329/1000000)⟩⟩]
def state17 : List Endpoint := [⟨147, true, (147329/1000000)⟩, ⟨47, true, (159943/1000000)⟩, ⟨146, true, (107147/1000000)⟩, ⟨346, true, (631/6250)⟩, ⟨49, true, (22663/100000)⟩, ⟨269, true, (115307/1000000)⟩, ⟨268, true, (9929/100000)⟩, ⟨126, true, (60043/500000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def steps18 : List Step := [⟨.polynomial 29, [37, 92, 89, 4, 111, 65, 69], ⟨67, true, (141919/1000000)⟩⟩, ⟨.polynomial 90, [37, 110, 40, 30, 60, 59, 86], ⟨129, true, (2259/20000)⟩⟩, ⟨.polynomial 34, [22, 11, 112, 98, 23, 29, 87], ⟨689, true, (32849/250000)⟩⟩, ⟨.polynomial 91, [101, 67, 93, 44, 32, 18, 75], ⟨178, true, (106581/500000)⟩⟩, ⟨.polynomial 36, [117, 58, 17, 67, 29, 92, 77], ⟨79, true, (31829/250000)⟩⟩, ⟨.polynomial 37, [99, 0, 115, 97, 43, 93, 88], ⟨789, true, (30533/200000)⟩⟩, ⟨.polynomial 38, [40, 60, 38, 98, 112, 94, 76], ⟨279, true, (101513/500000)⟩⟩, ⟨.polynomial 39, [108, 61, 105, 99, 107, 95, 77], ⟨379, true, (205397/1000000)⟩⟩]
def state18 : List Endpoint := [⟨379, true, (205397/1000000)⟩, ⟨279, true, (101513/500000)⟩, ⟨789, true, (30533/200000)⟩, ⟨79, true, (31829/250000)⟩, ⟨178, true, (106581/500000)⟩, ⟨689, true, (32849/250000)⟩, ⟨129, true, (2259/20000)⟩, ⟨67, true, (141919/1000000)⟩] ++ state17
theorem checked18 : replayWithCorners facts clauses state17 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.polynomial 40, [19, 119, 111], ⟨25, true, (377271/1000000)⟩⟩, ⟨.polynomial 41, [32, 121, 12], ⟨34, true, (303867/1000000)⟩⟩, ⟨.polynomial 43, [33, 19, 106], ⟨39, true, (392833/1000000)⟩⟩, ⟨.polynomial 44, [12, 122, 106], ⟨45, true, (345943/1000000)⟩⟩, ⟨.polynomial 45, [123, 11, 101], ⟨56, true, (327919/1000000)⟩⟩, ⟨.polynomial 47, [121, 22, 10], ⟨89, true, (207161/500000)⟩⟩, ⟨.polynomial 48, [64, 118, 22], ⟨235, true, (366293/1000000)⟩⟩, ⟨.polynomial 51, [118, 25, 106], ⟨125, true, (404139/1000000)⟩⟩]
def state19 : List Endpoint := [⟨125, true, (404139/1000000)⟩, ⟨235, true, (366293/1000000)⟩, ⟨89, true, (207161/500000)⟩, ⟨56, true, (327919/1000000)⟩, ⟨45, true, (345943/1000000)⟩, ⟨39, true, (392833/1000000)⟩, ⟨34, true, (303867/1000000)⟩, ⟨25, true, (377271/1000000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.polynomial 92, [120, 22, 69], ⟨258, true, (195159/500000)⟩⟩, ⟨.polynomial 52, [120, 10, 105], ⟨259, true, (194513/500000)⟩⟩, ⟨.polynomial 53, [34, 10, 106], ⟨359, true, (110263/250000)⟩⟩, ⟨.polynomial 55, [114, 19, 110], ⟨145, true, (333329/1000000)⟩⟩, ⟨.polynomial 93, [111, 35, 16], ⟨158, true, (451461/1000000)⟩⟩, ⟨.polynomial 94, [56, 77], ⟨234, true, (132657/1000000)⟩⟩, ⟨.polynomial 95, [0], ⟨123, true, (132657/1000000)⟩⟩, ⟨.polynomial 59, [36], ⟨13, true, (21621/200000)⟩⟩]
def state20 : List Endpoint := [⟨13, true, (21621/200000)⟩, ⟨123, true, (132657/1000000)⟩, ⟨234, true, (132657/1000000)⟩, ⟨158, true, (451461/1000000)⟩, ⟨145, true, (333329/1000000)⟩, ⟨359, true, (110263/250000)⟩, ⟨259, true, (194513/500000)⟩, ⟨258, true, (195159/500000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def kept21 : List Endpoint := [⟨13, true, (21621/200000)⟩, ⟨123, true, (132657/1000000)⟩, ⟨234, true, (132657/1000000)⟩, ⟨158, true, (451461/1000000)⟩, ⟨145, true, (333329/1000000)⟩, ⟨359, true, (110263/250000)⟩, ⟨259, true, (194513/500000)⟩, ⟨258, true, (195159/500000)⟩, ⟨125, true, (404139/1000000)⟩, ⟨235, true, (366293/1000000)⟩, ⟨89, true, (207161/500000)⟩, ⟨56, true, (327919/1000000)⟩, ⟨45, true, (345943/1000000)⟩, ⟨39, true, (392833/1000000)⟩, ⟨34, true, (303867/1000000)⟩, ⟨25, true, (377271/1000000)⟩, ⟨379, true, (205397/1000000)⟩, ⟨789, true, (30533/200000)⟩, ⟨689, true, (32849/250000)⟩, ⟨129, true, (2259/20000)⟩, ⟨67, true, (141919/1000000)⟩, ⟨147, true, (147329/1000000)⟩, ⟨47, true, (159943/1000000)⟩, ⟨146, true, (107147/1000000)⟩, ⟨346, true, (631/6250)⟩, ⟨269, true, (115307/1000000)⟩, ⟨268, true, (9929/100000)⟩, ⟨356, true, (76337/500000)⟩, ⟨69, true, (94963/500000)⟩, ⟨127, true, (218139/1000000)⟩, ⟨27, true, (191271/1000000)⟩, ⟨189, true, (18899/100000)⟩, ⟨15, true, (21621/200000)⟩, ⟨148, true, (225883/1000000)⟩, ⟨248, true, (70461/500000)⟩, ⟨358, true, (113079/1000000)⟩, ⟨38, true, (97783/1000000)⟩, ⟨36, true, (109907/1000000)⟩, ⟨28, true, (113969/1000000)⟩, ⟨156, true, (167923/500000)⟩, ⟨139, true, (34949/100000)⟩, ⟨247, true, (308171/1000000)⟩, ⟨245, true, (356787/1000000)⟩, ⟨237, true, (159283/500000)⟩, ⟨48, true, (311367/1000000)⟩, ⟨367, true, (104947/1000000)⟩, ⟨137, true, (400691/1000000)⟩, ⟨78, true, (93247/250000)⟩, ⟨37, true, (376049/1000000)⟩, ⟨56, false, (585467/1000000)⟩, ⟨247, false, (597/1000)⟩, ⟨37, false, (627687/1000000)⟩, ⟨159, false, (249/1000)⟩, ⟨23, false, (249/1000)⟩, ⟨345, false, (153/500)⟩, ⟨589, false, (44601930313/63001000000)⟩, ⟨158, false, (2908323117/3465055000)⟩, ⟨459, false, (1329069793/2761000000)⟩, ⟨145, false, (31657/55000)⟩, ⟨139, false, (69/100)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨289, false, (220/251)⟩, ⟨129, false, (65273183/125500000)⟩, ⟨125, false, (26215380153/31500500000)⟩, ⟨249, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨239, false, (189/251)⟩, ⟨235, false, (189/251)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (26224608419/31500500000)⟩, ⟨35, false, (220/251)⟩, ⟨29, false, (7141630101/13750000000)⟩, ⟨25, false, (69/100)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨459, true, (279/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨345, true, (31/251)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (23343/55000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked21 : references state20 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 18, 21, 22, 23, 24, 25, 26, 27, 29, 30, 32, 33, 34, 35, 36, 37, 41, 42, 44, 45, 47, 48, 52, 53, 57, 58, 59, 62, 64, 67, 68, 69, 75, 80, 81, 82, 83, 84, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134, 135, 136, 137, 138, 139] = some kept21 := by decide +kernel

def steps21 : List Step := [⟨.polynomial 60, [4], ⟨134, false, (666671/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 0,8, true⟩, [76, 91, 99, 31, 39, 71], ⟨78, false, (624861/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 3,5, false⟩, [77, 92, 100, 32, 102, 11], ⟨357, true, (142909/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 3,8, false⟩, [78, 93, 101, 33, 39, 97, 38], ⟨378, true, (9921/100000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 4,5, false⟩, [79, 94, 102, 34, 16, 46], ⟨457, true, (18943/200000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 4,8, true⟩, [80, 95, 103, 35, 49, 39, 87], ⟨478, true, (128891/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 5,8, true⟩, [81, 96, 104, 36, 103, 13], ⟨578, true, (146147/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [80, 34, 18, 44, 103, 47, 85], ⟨169, true, (188959/1000000)⟩⟩]
def state21 : List Endpoint := [⟨169, true, (188959/1000000)⟩, ⟨578, true, (146147/1000000)⟩, ⟨478, true, (128891/1000000)⟩, ⟨457, true, (18943/200000)⟩, ⟨378, true, (9921/100000)⟩, ⟨357, true, (142909/1000000)⟩, ⟨78, false, (624861/1000000)⟩, ⟨134, false, (666671/1000000)⟩] ++ kept21
theorem checked21 : replayWithCorners facts clauses kept21 steps21 = some state21 := by
  decide +kernel

def steps22 : List Step := [⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [81, 5, 106, 56, 104, 48, 86], ⟨179, true, (60107/500000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 4,8, true⟩, [60, 54, 29, 46, 53, 95, 3], ⟨468, true, (67897/500000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 5,8, true⟩, [61, 55, 30, 47, 107, 45, 3], ⟨568, true, (215997/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 7,8, true⟩, [83, 94, 39, 48, 58, 7, 28], ⟨678, true, (2737/20000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 4,8, true⟩, [61, 89, 32, 110, 56, 94, 2], ⟨478, true, (33621/250000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 0,5, false⟩, [83, 2, 108, 24, 83], ⟨56, false, (283749/500000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 3,5, true⟩, [84, 3, 109, 25, 87, 49], ⟨356, false, (41327/100000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 2,3, false⟩, [13, 3, 110, 35, 117, 58, 109], ⟨236, true, (126571/1000000)⟩⟩]
def state22 : List Endpoint := [⟨236, true, (126571/1000000)⟩, ⟨356, false, (41327/100000)⟩, ⟨56, false, (283749/500000)⟩, ⟨478, true, (33621/250000)⟩, ⟨678, true, (2737/20000)⟩, ⟨568, true, (215997/1000000)⟩, ⟨468, true, (67897/500000)⟩, ⟨179, true, (60107/500000)⟩] ++ state21
theorem checked22 : replayWithCorners facts clauses state21 steps22 = some state22 := by
  decide +kernel

def steps23 : List Step := [⟨.barycentric ⟨(2,3,5), 6, 0,1, true⟩, [84, 43, 107, 0, 117, 16, 48], ⟨16, true, (24351/250000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 6, 4,5, false⟩, [84, 100, 42, 1, 59, 105, 98], ⟨456, true, (35691/200000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 3,8, false⟩, [84, 0, 109, 110, 112, 104, 53], ⟨368, true, (47853/500000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 3,4, false⟩, [83, 98, 48, 109, 21, 107, 106], ⟨347, true, (31631/200000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 6, 4,7, false⟩, [82, 38, 45, 46, 61, 7, 100], ⟨467, true, (130713/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 7,9, false⟩, [20, 44, 105, 45, 37, 101, 12], ⟨679, true, (23037/200000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,2, false⟩, [83, 101, 68, 19, 124, 37, 123], ⟨27, true, (44591/200000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 3,5, false⟩, [82, 15, 106, 107, 108, 28], ⟨356, true, (30597/200000)⟩⟩]
def state23 : List Endpoint := [⟨356, true, (30597/200000)⟩, ⟨27, true, (44591/200000)⟩, ⟨679, true, (23037/200000)⟩, ⟨467, true, (130713/1000000)⟩, ⟨347, true, (31631/200000)⟩, ⟨368, true, (47853/500000)⟩, ⟨456, true, (35691/200000)⟩, ⟨16, true, (24351/250000)⟩] ++ state22
theorem checked23 : replayWithCorners facts clauses state22 steps23 = some state23 := by
  decide +kernel

def kept24 : List Endpoint := [⟨356, true, (30597/200000)⟩, ⟨27, true, (44591/200000)⟩, ⟨679, true, (23037/200000)⟩, ⟨467, true, (130713/1000000)⟩, ⟨347, true, (31631/200000)⟩, ⟨368, true, (47853/500000)⟩, ⟨456, true, (35691/200000)⟩, ⟨16, true, (24351/250000)⟩, ⟨236, true, (126571/1000000)⟩, ⟨356, false, (41327/100000)⟩, ⟨56, false, (283749/500000)⟩, ⟨478, true, (33621/250000)⟩, ⟨568, true, (215997/1000000)⟩, ⟨468, true, (67897/500000)⟩, ⟨179, true, (60107/500000)⟩, ⟨169, true, (188959/1000000)⟩, ⟨578, true, (146147/1000000)⟩, ⟨457, true, (18943/200000)⟩, ⟨357, true, (142909/1000000)⟩, ⟨134, false, (666671/1000000)⟩, ⟨123, true, (132657/1000000)⟩, ⟨158, true, (451461/1000000)⟩, ⟨259, true, (194513/500000)⟩, ⟨125, true, (404139/1000000)⟩, ⟨89, true, (207161/500000)⟩, ⟨56, true, (327919/1000000)⟩, ⟨39, true, (392833/1000000)⟩, ⟨34, true, (303867/1000000)⟩, ⟨379, true, (205397/1000000)⟩, ⟨789, true, (30533/200000)⟩, ⟨689, true, (32849/250000)⟩, ⟨129, true, (2259/20000)⟩, ⟨147, true, (147329/1000000)⟩, ⟨47, true, (159943/1000000)⟩, ⟨146, true, (107147/1000000)⟩, ⟨69, true, (94963/500000)⟩, ⟨189, true, (18899/100000)⟩, ⟨15, true, (21621/200000)⟩, ⟨148, true, (225883/1000000)⟩, ⟨358, true, (113079/1000000)⟩, ⟨38, true, (97783/1000000)⟩, ⟨156, true, (167923/500000)⟩, ⟨139, true, (34949/100000)⟩, ⟨247, false, (597/1000)⟩, ⟨37, false, (627687/1000000)⟩, ⟨159, false, (249/1000)⟩, ⟨23, false, (249/1000)⟩, ⟨345, false, (153/500)⟩, ⟨589, false, (44601930313/63001000000)⟩, ⟨158, false, (2908323117/3465055000)⟩, ⟨459, false, (1329069793/2761000000)⟩, ⟨145, false, (31657/55000)⟩, ⟨139, false, (69/100)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨289, false, (220/251)⟩, ⟨129, false, (65273183/125500000)⟩, ⟨125, false, (26215380153/31500500000)⟩, ⟨249, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨235, false, (189/251)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨45, false, (69/100)⟩, ⟨35, false, (220/251)⟩, ⟨29, false, (7141630101/13750000000)⟩, ⟨25, false, (69/100)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨345, true, (31/251)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (23343/55000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked24 : references state23 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 14, 15, 16, 17, 19, 21, 23, 25, 27, 30, 32, 34, 35, 37, 38, 40, 41, 42, 43, 45, 46, 47, 52, 55, 56, 57, 59, 60, 63, 64, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 91, 92, 93, 94, 95, 97, 98, 99, 100, 101, 102, 103, 104, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126] = some kept24 := by decide +kernel

def steps24 : List Step := [⟨.barycentric ⟨(4,5,9), 7, 0,3, false⟩, [50, 67, 71, 17, 27, 90, 26], ⟨37, true, (49593/125000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 0,6, false⟩, [51, 68, 72, 18, 90, 26, 36], ⟨67, true, (9841/62500)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 2,1, true⟩, [52, 69, 73, 19, 85, 25, 33], ⟨127, true, (229381/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 3,1, true⟩, [53, 70, 74, 20, 80, 78, 45], ⟨137, true, (107631/250000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 1,6, false⟩, [54, 71, 75, 21, 38, 45, 19], ⟨167, true, (41857/250000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 1,8, false⟩, [55, 72, 76, 22, 43, 26, 41], ⟨178, true, (123413/500000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 6,8, false⟩, [56, 73, 77, 23, 19, 18, 36], ⟨678, true, (14859/100000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 3,6, true⟩, [55, 36, 74, 23, 7, 12, 80], ⟨367, true, (10629/100000)⟩⟩]
def state24 : List Endpoint := [⟨367, true, (10629/100000)⟩, ⟨678, true, (14859/100000)⟩, ⟨178, true, (123413/500000)⟩, ⟨167, true, (41857/250000)⟩, ⟨137, true, (107631/250000)⟩, ⟨127, true, (229381/1000000)⟩, ⟨67, true, (9841/62500)⟩, ⟨37, true, (49593/125000)⟩] ++ kept24
theorem checked24 : replayWithCorners facts clauses kept24 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.polynomial 64, [9, 96, 88], ⟨25, true, (81791/200000)⟩⟩, ⟨.polynomial 96, [42, 97, 26], ⟨45, true, (173829/500000)⟩⟩, ⟨.polynomial 65, [99, 95, 23], ⟨48, true, (160897/500000)⟩⟩, ⟨.polynomial 66, [99, 9, 79], ⟨56, true, (10733/31250)⟩⟩, ⟨.polynomial 67, [20, 93, 12], ⟨235, true, (93139/250000)⟩⟩, ⟨.polynomial 68, [21, 92, 5], ⟨237, true, (325861/1000000)⟩⟩, ⟨.polynomial 69, [96, 95, 20], ⟨245, true, (72891/200000)⟩⟩, ⟨.polynomial 70, [97, 94, 18], ⟨247, true, (316713/1000000)⟩⟩]
def state25 : List Endpoint := [⟨247, true, (316713/1000000)⟩, ⟨245, true, (72891/200000)⟩, ⟨237, true, (325861/1000000)⟩, ⟨235, true, (93139/250000)⟩, ⟨56, true, (10733/31250)⟩, ⟨48, true, (160897/500000)⟩, ⟨45, true, (173829/500000)⟩, ⟨25, true, (81791/200000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def steps26 : List Step := [⟨.polynomial 71, [96, 13, 86], ⟨125, true, (415381/1000000)⟩⟩, ⟨.polynomial 73, [35, 45, 84], ⟨359, true, (220653/500000)⟩⟩, ⟨.polynomial 74, [92, 91, 33], ⟨139, true, (374959/1000000)⟩⟩, ⟨.polynomial 97, [36, 51, 89], ⟨145, true, (83761/250000)⟩⟩, ⟨.polynomial 75, [90, 88, 15], ⟨156, true, (88357/250000)⟩⟩, ⟨.polynomial 98, [91, 37, 15], ⟨158, true, (485973/1000000)⟩⟩, ⟨.polynomial 76, [90, 89, 24], ⟨569, true, (60237/200000)⟩⟩, ⟨.polynomial 0, [115, 60, 114, 113, 89], ⟨13, true, (108109/1000000)⟩⟩]
def state26 : List Endpoint := [⟨13, true, (108109/1000000)⟩, ⟨569, true, (60237/200000)⟩, ⟨158, true, (485973/1000000)⟩, ⟨156, true, (88357/250000)⟩, ⟨145, true, (83761/250000)⟩, ⟨139, true, (374959/1000000)⟩, ⟨359, true, (220653/500000)⟩, ⟨125, true, (415381/1000000)⟩] ++ state25
theorem checked26 : replayWithCorners facts clauses state25 steps26 = some state26 := by
  decide +kernel

def steps27 : List Step := [⟨.polynomial 1, [116, 111, 15, 64, 88], ⟨28, true, (5963/50000)⟩⟩, ⟨.polynomial 2, [115, 110, 65, 13, 87], ⟨36, true, (111953/1000000)⟩⟩, ⟨.polynomial 4, [118, 65, 116, 110, 86], ⟨38, true, (623/6250)⟩⟩, ⟨.polynomial 5, [47, 66, 111, 102, 87], ⟨138, true, (26409/250000)⟩⟩, ⟨.polynomial 78, [106, 0, 104, 103, 47], ⟨358, true, (58191/500000)⟩⟩, ⟨.polynomial 79, [0, 102, 11, 34, 38], ⟨389, true, (32097/250000)⟩⟩, ⟨.polynomial 81, [107, 102, 106, 10, 77], ⟨148, true, (7213/31250)⟩⟩, ⟨.polynomial 99, [21, 111, 119, 16, 97], ⟨457, true, (4799/50000)⟩⟩]
def state27 : List Endpoint := [⟨457, true, (4799/50000)⟩, ⟨148, true, (7213/31250)⟩, ⟨389, true, (32097/250000)⟩, ⟨358, true, (58191/500000)⟩, ⟨138, true, (26409/250000)⟩, ⟨38, true, (623/6250)⟩, ⟨36, true, (111953/1000000)⟩, ⟨28, true, (5963/50000)⟩] ++ state26
theorem checked27 : replayWithCorners facts clauses state26 steps27 = some state27 := by
  decide +kernel

def kept28 : List Endpoint := [⟨457, true, (4799/50000)⟩, ⟨148, true, (7213/31250)⟩, ⟨389, true, (32097/250000)⟩, ⟨358, true, (58191/500000)⟩, ⟨138, true, (26409/250000)⟩, ⟨38, true, (623/6250)⟩, ⟨36, true, (111953/1000000)⟩, ⟨28, true, (5963/50000)⟩, ⟨13, true, (108109/1000000)⟩, ⟨569, true, (60237/200000)⟩, ⟨158, true, (485973/1000000)⟩, ⟨156, true, (88357/250000)⟩, ⟨145, true, (83761/250000)⟩, ⟨139, true, (374959/1000000)⟩, ⟨359, true, (220653/500000)⟩, ⟨125, true, (415381/1000000)⟩, ⟨247, true, (316713/1000000)⟩, ⟨245, true, (72891/200000)⟩, ⟨237, true, (325861/1000000)⟩, ⟨235, true, (93139/250000)⟩, ⟨56, true, (10733/31250)⟩, ⟨48, true, (160897/500000)⟩, ⟨45, true, (173829/500000)⟩, ⟨25, true, (81791/200000)⟩, ⟨367, true, (10629/100000)⟩, ⟨678, true, (14859/100000)⟩, ⟨178, true, (123413/500000)⟩, ⟨137, true, (107631/250000)⟩, ⟨67, true, (9841/62500)⟩, ⟨37, true, (49593/125000)⟩, ⟨347, true, (31631/200000)⟩, ⟨368, true, (47853/500000)⟩, ⟨456, true, (35691/200000)⟩, ⟨16, true, (24351/250000)⟩, ⟨236, true, (126571/1000000)⟩, ⟨56, false, (283749/500000)⟩, ⟨478, true, (33621/250000)⟩, ⟨568, true, (215997/1000000)⟩, ⟨179, true, (60107/500000)⟩, ⟨169, true, (188959/1000000)⟩, ⟨123, true, (132657/1000000)⟩, ⟨259, true, (194513/500000)⟩, ⟨89, true, (207161/500000)⟩, ⟨15, true, (21621/200000)⟩, ⟨247, false, (597/1000)⟩, ⟨37, false, (627687/1000000)⟩, ⟨159, false, (249/1000)⟩, ⟨23, false, (249/1000)⟩, ⟨345, false, (153/500)⟩, ⟨589, false, (44601930313/63001000000)⟩, ⟨158, false, (2908323117/3465055000)⟩, ⟨459, false, (1329069793/2761000000)⟩, ⟨145, false, (31657/55000)⟩, ⟨139, false, (69/100)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨289, false, (220/251)⟩, ⟨129, false, (65273183/125500000)⟩, ⟨125, false, (26215380153/31500500000)⟩, ⟨249, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨45, false, (69/100)⟩, ⟨35, false, (220/251)⟩, ⟨29, false, (7141630101/13750000000)⟩, ⟨25, false, (69/100)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨345, true, (31/251)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (23343/55000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked28 : references state27 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 28, 30, 31, 36, 37, 38, 39, 40, 42, 43, 44, 46, 47, 52, 54, 56, 69, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124] = some kept28 := by decide +kernel

def steps28 : List Step := [⟨.polynomial 9, [90, 69, 43, 14, 55], ⟨59, true, (64033/500000)⟩⟩, ⟨.polynomial 100, [89, 38, 88, 69, 36], ⟨578, true, (149127/1000000)⟩⟩, ⟨.polynomial 13, [10, 71, 88, 77, 55], ⟨15, true, (10811/100000)⟩⟩, ⟨.polynomial 101, [7, 72, 16, 13, 58], ⟨189, true, (6847/31250)⟩⟩, ⟨.polynomial 84, [44, 92, 31, 27, 22, 1, 68], ⟨127, true, (127571/500000)⟩⟩, ⟨.polynomial 102, [36, 4, 7, 25, 78, 92, 69], ⟨689, true, (137929/1000000)⟩⟩, ⟨.polynomial 17, [75, 12, 19, 26, 20, 39, 61], ⟨69, true, (207849/1000000)⟩⟩, ⟨.polynomial 18, [16, 12, 80, 94, 21, 92, 68], ⟨356, true, (154713/1000000)⟩⟩]
def state28 : List Endpoint := [⟨356, true, (154713/1000000)⟩, ⟨69, true, (207849/1000000)⟩, ⟨689, true, (137929/1000000)⟩, ⟨127, true, (127571/500000)⟩, ⟨189, true, (6847/31250)⟩, ⟨15, true, (10811/100000)⟩, ⟨578, true, (149127/1000000)⟩, ⟨59, true, (64033/500000)⟩] ++ kept28
theorem checked28 : replayWithCorners facts clauses kept28 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.polynomial 103, [31, 35, 88, 16, 96, 48, 63], ⟨27, true, (11321/50000)⟩⟩, ⟨.polynomial 23, [90, 22, 18, 49, 50, 83, 64], ⟨269, true, (63323/500000)⟩⟩, ⟨.polynomial 88, [32, 41, 82, 16, 31, 2, 72], ⟨346, true, (106641/1000000)⟩⟩, ⟨.polynomial 89, [86, 100, 8, 0, 19, 43, 75], ⟨146, true, (108801/1000000)⟩⟩, ⟨.polynomial 26, [99, 83, 54, 12, 11, 48, 61], ⟨47, true, (34333/200000)⟩⟩, ⟨.polynomial 28, [88, 84, 82, 43, 26, 13, 67], ⟨147, true, (76521/500000)⟩⟩, ⟨.polynomial 90, [33, 100, 37, 27, 61, 60, 78], ⟨129, true, (7187/50000)⟩⟩, ⟨.polynomial 104, [107, 52, 34, 100, 38, 46, 79], ⟨268, true, (53551/500000)⟩⟩]
def state29 : List Endpoint := [⟨268, true, (53551/500000)⟩, ⟨129, true, (7187/50000)⟩, ⟨147, true, (76521/500000)⟩, ⟨47, true, (34333/200000)⟩, ⟨146, true, (108801/1000000)⟩, ⟨346, true, (106641/1000000)⟩, ⟨269, true, (63323/500000)⟩, ⟨27, true, (11321/50000)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.polynomial 35, [94, 55, 28, 89, 93, 25, 71], ⟨469, true, (13001/62500)⟩⟩, ⟨.polynomial 38, [34, 55, 32, 88, 100, 84, 69], ⟨279, true, (211809/1000000)⟩⟩, ⟨.polynomial 39, [96, 56, 93, 89, 95, 85, 70], ⟨379, true, (25813/125000)⟩⟩, ⟨.polynomial 105, [66, 42, 83], ⟨235, false, (35827/50000)⟩⟩, ⟨.polynomial 40, [11, 108, 100], ⟨25, true, (20621/50000)⟩⟩, ⟨.polynomial 41, [27, 110, 10], ⟨34, true, (155797/500000)⟩⟩, ⟨.polynomial 43, [28, 15, 95], ⟨39, true, (206401/500000)⟩⟩, ⟨.polynomial 44, [10, 111, 23], ⟨45, true, (72129/200000)⟩⟩]
def state30 : List Endpoint := [⟨45, true, (72129/200000)⟩, ⟨39, true, (206401/500000)⟩, ⟨34, true, (155797/500000)⟩, ⟨25, true, (20621/50000)⟩, ⟨235, false, (35827/50000)⟩, ⟨379, true, (25813/125000)⟩, ⟨279, true, (211809/1000000)⟩, ⟨469, true, (13001/62500)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

def steps31 : List Step := [⟨.polynomial 47, [109, 17, 18], ⟨89, true, (219389/500000)⟩⟩, ⟨.polynomial 48, [59, 106, 17], ⟨235, true, (93571/250000)⟩⟩, ⟨.polynomial 51, [106, 21, 96], ⟨125, true, (220571/500000)⟩⟩, ⟨.polynomial 92, [108, 11, 64], ⟨258, true, (416099/1000000)⟩⟩, ⟨.polynomial 52, [108, 10, 95], ⟨259, true, (397809/1000000)⟩⟩, ⟨.polynomial 106, [84, 43, 75], ⟨139, false, (684189/1000000)⟩⟩, ⟨.polynomial 106, [85, 43, 76], ⟨359, false, (93817/125000)⟩⟩, ⟨.polynomial 55, [31, 17, 101], ⟨145, true, (171011/500000)⟩⟩]
def state31 : List Endpoint := [⟨145, true, (171011/500000)⟩, ⟨359, false, (93817/125000)⟩, ⟨139, false, (684189/1000000)⟩, ⟨259, true, (397809/1000000)⟩, ⟨258, true, (416099/1000000)⟩, ⟨125, true, (220571/500000)⟩, ⟨235, true, (93571/250000)⟩, ⟨89, true, (219389/500000)⟩] ++ state30
theorem checked31 : replayWithCorners facts clauses state30 steps31 = some state31 := by
  decide +kernel

def steps32 : List Step := [⟨.polynomial 107, [32, 103, 99], ⟨459, true, (14099/50000)⟩⟩, ⟨.polynomial 93, [103, 31, 59], ⟨158, true, (488953/1000000)⟩⟩, ⟨.polynomial 108, [43, 69], ⟨59, true, (26821/200000)⟩⟩, ⟨.polynomial 94, [53, 79], ⟨234, true, (27139/200000)⟩⟩, ⟨.polynomial 95, [0], ⟨123, true, (27139/200000)⟩⟩, ⟨.polynomial 59, [34], ⟨13, true, (10811/100000)⟩⟩, ⟨.polynomial 60, [6], ⟨134, false, (328989/500000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 0,8, true⟩, [105, 119, 127, 30, 46, 101], ⟨78, false, (156037/250000)⟩⟩]
def state32 : List Endpoint := [⟨78, false, (156037/250000)⟩, ⟨134, false, (328989/500000)⟩, ⟨13, true, (10811/100000)⟩, ⟨123, true, (27139/200000)⟩, ⟨234, true, (27139/200000)⟩, ⟨59, true, (26821/200000)⟩, ⟨158, true, (488953/1000000)⟩, ⟨459, true, (14099/50000)⟩] ++ state31
theorem checked32 : replayWithCorners facts clauses state31 steps32 = some state32 := by
  decide +kernel

def kept33 : List Endpoint := [⟨78, false, (156037/250000)⟩, ⟨134, false, (328989/500000)⟩, ⟨13, true, (10811/100000)⟩, ⟨123, true, (27139/200000)⟩, ⟨59, true, (26821/200000)⟩, ⟨158, true, (488953/1000000)⟩, ⟨459, true, (14099/50000)⟩, ⟨359, false, (93817/125000)⟩, ⟨139, false, (684189/1000000)⟩, ⟨259, true, (397809/1000000)⟩, ⟨258, true, (416099/1000000)⟩, ⟨125, true, (220571/500000)⟩, ⟨235, true, (93571/250000)⟩, ⟨89, true, (219389/500000)⟩, ⟨45, true, (72129/200000)⟩, ⟨39, true, (206401/500000)⟩, ⟨34, true, (155797/500000)⟩, ⟨25, true, (20621/50000)⟩, ⟨235, false, (35827/50000)⟩, ⟨379, true, (25813/125000)⟩, ⟨469, true, (13001/62500)⟩, ⟨268, true, (53551/500000)⟩, ⟨129, true, (7187/50000)⟩, ⟨147, true, (76521/500000)⟩, ⟨47, true, (34333/200000)⟩, ⟨146, true, (108801/1000000)⟩, ⟨346, true, (106641/1000000)⟩, ⟨269, true, (63323/500000)⟩, ⟨27, true, (11321/50000)⟩, ⟨356, true, (154713/1000000)⟩, ⟨69, true, (207849/1000000)⟩, ⟨689, true, (137929/1000000)⟩, ⟨189, true, (6847/31250)⟩, ⟨15, true, (10811/100000)⟩, ⟨148, true, (7213/31250)⟩, ⟨389, true, (32097/250000)⟩, ⟨358, true, (58191/500000)⟩, ⟨38, true, (623/6250)⟩, ⟨36, true, (111953/1000000)⟩, ⟨156, true, (88357/250000)⟩, ⟨139, true, (374959/1000000)⟩, ⟨247, true, (316713/1000000)⟩, ⟨245, true, (72891/200000)⟩, ⟨237, true, (325861/1000000)⟩, ⟨56, true, (10733/31250)⟩, ⟨48, true, (160897/500000)⟩, ⟨367, true, (10629/100000)⟩, ⟨678, true, (14859/100000)⟩, ⟨137, true, (107631/250000)⟩, ⟨67, true, (9841/62500)⟩, ⟨37, true, (49593/125000)⟩, ⟨56, false, (283749/500000)⟩, ⟨478, true, (33621/250000)⟩, ⟨247, false, (597/1000)⟩, ⟨37, false, (627687/1000000)⟩, ⟨159, false, (249/1000)⟩, ⟨23, false, (249/1000)⟩, ⟨345, false, (153/500)⟩, ⟨589, false, (44601930313/63001000000)⟩, ⟨158, false, (2908323117/3465055000)⟩, ⟨459, false, (1329069793/2761000000)⟩, ⟨145, false, (31657/55000)⟩, ⟨135, false, (220/251)⟩, ⟨289, false, (220/251)⟩, ⟨129, false, (65273183/125500000)⟩, ⟨125, false, (26215380153/31500500000)⟩, ⟨249, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨45, false, (69/100)⟩, ⟨35, false, (220/251)⟩, ⟨29, false, (7141630101/13750000000)⟩, ⟨25, false, (69/100)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨345, true, (31/251)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (23343/55000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked33 : references state32 [0, 1, 2, 3, 5, 6, 7, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 36, 37, 41, 42, 43, 45, 46, 51, 53, 56, 57, 58, 60, 61, 64, 65, 67, 68, 69, 75, 76, 84, 85, 86, 87, 88, 89, 90, 91, 92, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132] = some kept33 := by decide +kernel

def steps33 : List Step := [⟨.barycentric ⟨(0,2,5), 7, 3,5, false⟩, [73, 87, 95, 28, 97, 12], ⟨357, true, (71993/500000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 4,5, false⟩, [74, 88, 96, 29, 15, 43], ⟨457, true, (9773/100000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 5,8, true⟩, [75, 89, 97, 30, 96, 12], ⟨578, true, (74811/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [74, 32, 47, 41, 96, 43, 79], ⟨169, true, (101743/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [75, 3, 99, 54, 97, 44, 80], ⟨179, true, (122917/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 4,8, true⟩, [59, 51, 54, 43, 50, 88, 57], ⟨468, true, (69571/500000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 5,8, true⟩, [60, 52, 55, 44, 100, 42, 3], ⟨568, true, (110061/500000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 4,8, true⟩, [58, 82, 56, 102, 52, 86, 1], ⟨478, true, (27611/200000)⟩⟩]
def state33 : List Endpoint := [⟨478, true, (27611/200000)⟩, ⟨568, true, (110061/500000)⟩, ⟨468, true, (69571/500000)⟩, ⟨179, true, (122917/1000000)⟩, ⟨169, true, (101743/500000)⟩, ⟨578, true, (74811/500000)⟩, ⟨457, true, (9773/100000)⟩, ⟨357, true, (71993/500000)⟩] ++ kept33
theorem checked33 : replayWithCorners facts clauses kept33 steps33 = some state33 := by
  decide +kernel

def steps34 : List Step := [⟨.barycentric ⟨(0,6,5), 7, 5,8, true⟩, [59, 83, 57, 103, 102, 1], ⟨578, true, (149803/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 0,5, false⟩, [78, 2, 101, 53, 78], ⟨56, false, (563373/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 3,5, true⟩, [79, 3, 102, 54, 81, 46], ⟨356, false, (197217/500000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 2,3, false⟩, [11, 58, 103, 60, 110, 54, 102], ⟨236, true, (127697/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 0,1, true⟩, [30, 41, 100, 0, 110, 14, 45], ⟨16, true, (97653/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 6, 4,5, false⟩, [80, 93, 40, 1, 55, 98, 19], ⟨456, true, (9007/50000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 3,8, false⟩, [80, 34, 41, 103, 105, 97, 49], ⟨368, true, (48377/500000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 6, 4,7, false⟩, [78, 46, 42, 36, 56, 7, 93], ⟨467, true, (67357/500000)⟩⟩]
def state34 : List Endpoint := [⟨467, true, (67357/500000)⟩, ⟨368, true, (48377/500000)⟩, ⟨456, true, (9007/50000)⟩, ⟨16, true, (97653/1000000)⟩, ⟨236, true, (127697/1000000)⟩, ⟨356, false, (197217/500000)⟩, ⟨56, false, (563373/1000000)⟩, ⟨578, true, (149803/1000000)⟩] ++ state33
theorem checked34 : replayWithCorners facts clauses state33 steps34 = some state34 := by
  decide +kernel

def steps35 : List Step := [⟨.barycentric ⟨(3,4,1), 6, 7,9, false⟩, [17, 41, 97, 42, 35, 94, 11], ⟨679, true, (116617/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,2, false⟩, [79, 94, 65, 16, 116, 34, 115], ⟨27, true, (49979/200000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 5,1, true⟩, [26, 14, 98, 99, 80, 94], ⟨156, false, (312787/500000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 0,3, false⟩, [79, 93, 97, 17, 35, 116, 34], ⟨37, true, (406021/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 0,6, false⟩, [80, 94, 98, 18, 116, 64, 50], ⟨67, true, (5147/31250)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 2,1, true⟩, [81, 95, 99, 19, 111, 32, 43], ⟨127, true, (255423/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 3,1, true⟩, [82, 96, 100, 20, 106, 104, 62], ⟨137, true, (55769/125000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 3,6, true⟩, [83, 97, 101, 21, 49, 52, 103], ⟨367, true, (53779/500000)⟩⟩]
def state35 : List Endpoint := [⟨367, true, (53779/500000)⟩, ⟨137, true, (55769/125000)⟩, ⟨127, true, (255423/1000000)⟩, ⟨67, true, (5147/31250)⟩, ⟨37, true, (406021/1000000)⟩, ⟨156, false, (312787/500000)⟩, ⟨27, true, (49979/200000)⟩, ⟨679, true, (116617/1000000)⟩] ++ state34
theorem checked35 : replayWithCorners facts clauses state34 steps35 = some state35 := by
  decide +kernel

def steps36 : List Step := [⟨.barycentric ⟨(4,5,9), 7, 1,6, false⟩, [84, 98, 102, 22, 49, 63, 20], ⟨167, true, (35057/200000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 1,8, false⟩, [85, 99, 103, 23, 59, 30, 57], ⟨178, true, (547/2000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 6,8, false⟩, [86, 100, 104, 24, 20, 19, 57], ⟨678, true, (77021/500000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 3,4, false⟩, [8, 2, 102, 104, 112, 111, 53], ⟨347, true, (9913/62500)⟩⟩, ⟨.polynomial 109, [68, 29], ⟨149, true, (198669/1000000)⟩⟩, ⟨.polynomial 64, [11, 124, 116], ⟨25, true, (87179/200000)⟩⟩, ⟨.polynomial 96, [54, 125, 28], ⟨45, true, (72479/200000)⟩⟩, ⟨.polynomial 65, [127, 123, 25], ⟨48, true, (162571/500000)⟩⟩]
def state36 : List Endpoint := [⟨48, true, (162571/500000)⟩, ⟨45, true, (72479/200000)⟩, ⟨25, true, (87179/200000)⟩, ⟨149, true, (198669/1000000)⟩, ⟨347, true, (9913/62500)⟩, ⟨678, true, (77021/500000)⟩, ⟨178, true, (547/2000)⟩, ⟨167, true, (35057/200000)⟩] ++ state35
theorem checked36 : replayWithCorners facts clauses state35 steps36 = some state36 := by
  decide +kernel

def kept37 : List Endpoint := [⟨48, true, (162571/500000)⟩, ⟨45, true, (72479/200000)⟩, ⟨25, true, (87179/200000)⟩, ⟨149, true, (198669/1000000)⟩, ⟨347, true, (9913/62500)⟩, ⟨678, true, (77021/500000)⟩, ⟨178, true, (547/2000)⟩, ⟨167, true, (35057/200000)⟩, ⟨367, true, (53779/500000)⟩, ⟨137, true, (55769/125000)⟩, ⟨127, true, (255423/1000000)⟩, ⟨67, true, (5147/31250)⟩, ⟨37, true, (406021/1000000)⟩, ⟨27, true, (49979/200000)⟩, ⟨679, true, (116617/1000000)⟩, ⟨467, true, (67357/500000)⟩, ⟨368, true, (48377/500000)⟩, ⟨456, true, (9007/50000)⟩, ⟨16, true, (97653/1000000)⟩, ⟨236, true, (127697/1000000)⟩, ⟨356, false, (197217/500000)⟩, ⟨56, false, (563373/1000000)⟩, ⟨578, true, (149803/1000000)⟩, ⟨478, true, (27611/200000)⟩, ⟨568, true, (110061/500000)⟩, ⟨179, true, (122917/1000000)⟩, ⟨169, true, (101743/500000)⟩, ⟨457, true, (9773/100000)⟩, ⟨357, true, (71993/500000)⟩, ⟨134, false, (328989/500000)⟩, ⟨13, true, (10811/100000)⟩, ⟨123, true, (27139/200000)⟩, ⟨59, true, (26821/200000)⟩, ⟨359, false, (93817/125000)⟩, ⟨139, false, (684189/1000000)⟩, ⟨259, true, (397809/1000000)⟩, ⟨89, true, (219389/500000)⟩, ⟨235, false, (35827/50000)⟩, ⟨379, true, (25813/125000)⟩, ⟨147, true, (76521/500000)⟩, ⟨356, true, (154713/1000000)⟩, ⟨358, true, (58191/500000)⟩, ⟨38, true, (623/6250)⟩, ⟨247, false, (597/1000)⟩, ⟨37, false, (627687/1000000)⟩, ⟨159, false, (249/1000)⟩, ⟨23, false, (249/1000)⟩, ⟨345, false, (153/500)⟩, ⟨589, false, (44601930313/63001000000)⟩, ⟨158, false, (2908323117/3465055000)⟩, ⟨459, false, (1329069793/2761000000)⟩, ⟨145, false, (31657/55000)⟩, ⟨135, false, (220/251)⟩, ⟨289, false, (220/251)⟩, ⟨129, false, (65273183/125500000)⟩, ⟨125, false, (26215380153/31500500000)⟩, ⟨249, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨45, false, (69/100)⟩, ⟨35, false, (220/251)⟩, ⟨29, false, (7141630101/13750000000)⟩, ⟨25, false, (69/100)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨345, true, (31/251)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (23343/55000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked37 : references state36 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 27, 28, 30, 31, 33, 34, 35, 36, 39, 40, 41, 45, 50, 51, 55, 61, 68, 69, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131] = some kept37 := by decide +kernel

def steps37 : List Step := [⟨.polynomial 66, [85, 11, 65], ⟨56, true, (21919/62500)⟩⟩, ⟨.polynomial 110, [60, 0, 83], ⟨568, false, (432791/1000000)⟩⟩, ⟨.polynomial 67, [21, 80, 42], ⟨235, true, (37541/100000)⟩⟩, ⟨.polynomial 68, [22, 79, 11], ⟨237, true, (65651/200000)⟩⟩, ⟨.polynomial 69, [83, 82, 21], ⟨245, true, (18307/50000)⟩⟩, ⟨.polynomial 70, [84, 81, 20], ⟨247, true, (160357/500000)⟩⟩, ⟨.polynomial 71, [83, 16, 73], ⟨125, true, (441423/1000000)⟩⟩, ⟨.polynomial 73, [35, 45, 71], ⟨359, true, (44349/100000)⟩⟩]
def state37 : List Endpoint := [⟨359, true, (44349/100000)⟩, ⟨125, true, (441423/1000000)⟩, ⟨247, true, (160357/500000)⟩, ⟨245, true, (18307/50000)⟩, ⟨237, true, (65651/200000)⟩, ⟨235, true, (37541/100000)⟩, ⟨568, false, (432791/1000000)⟩, ⟨56, true, (21919/62500)⟩] ++ kept37
theorem checked37 : replayWithCorners facts clauses kept37 steps37 = some state37 := by
  decide +kernel

def steps38 : List Step := [⟨.polynomial 74, [79, 78, 34], ⟨139, true, (194743/500000)⟩⟩, ⟨.polynomial 97, [36, 48, 76], ⟨145, true, (85943/250000)⟩⟩, ⟨.polynomial 75, [77, 75, 17], ⟨156, true, (72257/200000)⟩⟩, ⟨.polynomial 98, [78, 33, 17], ⟨158, true, (516303/1000000)⟩⟩, ⟨.polynomial 76, [77, 76, 26], ⟨569, true, (302617/1000000)⟩⟩, ⟨.polynomial 1, [102, 97, 15, 55, 74], ⟨28, true, (123209/1000000)⟩⟩, ⟨.polynomial 2, [101, 96, 56, 13, 73], ⟨36, true, (1419/12500)⟩⟩, ⟨.polynomial 4, [104, 56, 102, 96, 52], ⟨38, true, (105179/1000000)⟩⟩]
def state38 : List Endpoint := [⟨38, true, (105179/1000000)⟩, ⟨36, true, (1419/12500)⟩, ⟨28, true, (123209/1000000)⟩, ⟨569, true, (302617/1000000)⟩, ⟨158, true, (516303/1000000)⟩, ⟨156, true, (72257/200000)⟩, ⟨145, true, (85943/250000)⟩, ⟨139, true, (194743/500000)⟩] ++ state37
theorem checked38 : replayWithCorners facts clauses state37 steps38 = some state38 := by
  decide +kernel

def steps39 : List Step := [⟨.polynomial 5, [47, 57, 97, 88, 53], ⟨138, true, (56057/500000)⟩⟩, ⟨.polynomial 78, [92, 0, 90, 89, 46], ⟨358, true, (23827/200000)⟩⟩, ⟨.polynomial 79, [0, 88, 10, 34, 38], ⟨389, true, (136877/1000000)⟩⟩, ⟨.polynomial 81, [93, 88, 92, 9, 66], ⟨148, true, (233469/1000000)⟩⟩, ⟨.polynomial 99, [21, 97, 105, 15, 83], ⟨457, true, (98193/1000000)⟩⟩, ⟨.polynomial 100, [106, 45, 105, 86, 42], ⟨578, true, (1509/10000)⟩⟩, ⟨.polynomial 111, [94, 91, 4, 12, 71], ⟨345, true, (31423/250000)⟩⟩, ⟨.polynomial 112, [111, 26, 106, 103, 77], ⟨14, true, (55707/500000)⟩⟩]
def state39 : List Endpoint := [⟨14, true, (55707/500000)⟩, ⟨345, true, (31423/250000)⟩, ⟨578, true, (1509/10000)⟩, ⟨457, true, (98193/1000000)⟩, ⟨148, true, (233469/1000000)⟩, ⟨389, true, (136877/1000000)⟩, ⟨358, true, (23827/200000)⟩, ⟨138, true, (56057/500000)⟩] ++ state38
theorem checked39 : replayWithCorners facts clauses state38 steps39 = some state39 := by
  decide +kernel

def steps40 : List Step := [⟨.polynomial 13, [54, 90, 107, 96, 58], ⟨15, true, (27257/250000)⟩⟩, ⟨.polynomial 101, [8, 91, 16, 13, 77], ⟨189, true, (60331/250000)⟩⟩, ⟨.polynomial 84, [57, 111, 35, 28, 22, 1, 87], ⟨127, true, (69277/250000)⟩⟩, ⟨.polynomial 102, [43, 59, 8, 26, 97, 111, 88], ⟨689, true, (143207/1000000)⟩⟩, ⟨.polynomial 17, [94, 13, 19, 27, 20, 46, 80], ⟨69, true, (217297/1000000)⟩⟩, ⟨.polynomial 113, [107, 65, 16, 15, 64, 111, 88], ⟨269, true, (16413/125000)⟩⟩, ⟨.polynomial 18, [17, 14, 100, 114, 22, 112, 88], ⟨356, true, (78503/500000)⟩⟩, ⟨.polynomial 88, [32, 47, 100, 16, 31, 0, 90], ⟨346, true, (110291/1000000)⟩⟩]
def state40 : List Endpoint := [⟨346, true, (110291/1000000)⟩, ⟨356, true, (78503/500000)⟩, ⟨269, true, (16413/125000)⟩, ⟨69, true, (217297/1000000)⟩, ⟨689, true, (143207/1000000)⟩, ⟨127, true, (69277/250000)⟩, ⟨189, true, (60331/250000)⟩, ⟨15, true, (27257/250000)⟩] ++ state39
theorem checked40 : replayWithCorners facts clauses state39 steps40 = some state40 := by
  decide +kernel

def steps41 : List Step := [⟨.polynomial 114, [8, 40, 50, 36, 118, 41, 76], ⟨146, true, (10987/100000)⟩⟩, ⟨.polynomial 26, [117, 101, 69, 12, 65, 56, 81], ⟨47, true, (2784/15625)⟩⟩, ⟨.polynomial 28, [106, 102, 100, 38, 25, 13, 67], ⟨147, true, (39151/250000)⟩⟩, ⟨.polynomial 104, [124, 59, 32, 117, 37, 51, 96], ⟨268, true, (55653/500000)⟩⟩, ⟨.polynomial 35, [13, 62, 26, 106, 110, 23, 88], ⟨469, true, (21219/100000)⟩⟩, ⟨.polynomial 38, [32, 62, 30, 105, 117, 101, 88], ⟨279, true, (27261/125000)⟩⟩, ⟨.polynomial 39, [15, 63, 110, 106, 112, 102, 89], ⟨379, true, (4151/20000)⟩⟩, ⟨.polynomial 105, [85, 41, 100], ⟨235, false, (431/625)⟩⟩]
def state41 : List Endpoint := [⟨235, false, (431/625)⟩, ⟨379, true, (4151/20000)⟩, ⟨279, true, (27261/125000)⟩, ⟨469, true, (21219/100000)⟩, ⟨268, true, (55653/500000)⟩, ⟨147, true, (39151/250000)⟩, ⟨47, true, (2784/15625)⟩, ⟨146, true, (10987/100000)⟩] ++ state40
theorem checked41 : replayWithCorners facts clauses state40 steps41 = some state41 := by
  decide +kernel

def kept42 : List Endpoint := [⟨235, false, (431/625)⟩, ⟨379, true, (4151/20000)⟩, ⟨279, true, (27261/125000)⟩, ⟨469, true, (21219/100000)⟩, ⟨268, true, (55653/500000)⟩, ⟨147, true, (39151/250000)⟩, ⟨47, true, (2784/15625)⟩, ⟨146, true, (10987/100000)⟩, ⟨346, true, (110291/1000000)⟩, ⟨356, true, (78503/500000)⟩, ⟨269, true, (16413/125000)⟩, ⟨69, true, (217297/1000000)⟩, ⟨689, true, (143207/1000000)⟩, ⟨127, true, (69277/250000)⟩, ⟨189, true, (60331/250000)⟩, ⟨15, true, (27257/250000)⟩, ⟨345, true, (31423/250000)⟩, ⟨578, true, (1509/10000)⟩, ⟨457, true, (98193/1000000)⟩, ⟨148, true, (233469/1000000)⟩, ⟨389, true, (136877/1000000)⟩, ⟨358, true, (23827/200000)⟩, ⟨38, true, (105179/1000000)⟩, ⟨36, true, (1419/12500)⟩, ⟨28, true, (123209/1000000)⟩, ⟨569, true, (302617/1000000)⟩, ⟨156, true, (72257/200000)⟩, ⟨139, true, (194743/500000)⟩, ⟨359, true, (44349/100000)⟩, ⟨247, true, (160357/500000)⟩, ⟨245, true, (18307/50000)⟩, ⟨237, true, (65651/200000)⟩, ⟨568, false, (432791/1000000)⟩, ⟨56, true, (21919/62500)⟩, ⟨48, true, (162571/500000)⟩, ⟨25, true, (87179/200000)⟩, ⟨678, true, (77021/500000)⟩, ⟨178, true, (547/2000)⟩, ⟨367, true, (53779/500000)⟩, ⟨137, true, (55769/125000)⟩, ⟨67, true, (5147/31250)⟩, ⟨37, true, (406021/1000000)⟩, ⟨27, true, (49979/200000)⟩, ⟨236, true, (127697/1000000)⟩, ⟨56, false, (563373/1000000)⟩, ⟨478, true, (27611/200000)⟩, ⟨247, false, (597/1000)⟩, ⟨37, false, (627687/1000000)⟩, ⟨159, false, (249/1000)⟩, ⟨23, false, (249/1000)⟩, ⟨345, false, (153/500)⟩, ⟨589, false, (44601930313/63001000000)⟩, ⟨158, false, (2908323117/3465055000)⟩, ⟨459, false, (1329069793/2761000000)⟩, ⟨145, false, (31657/55000)⟩, ⟨135, false, (220/251)⟩, ⟨289, false, (220/251)⟩, ⟨129, false, (65273183/125500000)⟩, ⟨125, false, (26215380153/31500500000)⟩, ⟨249, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨45, false, (69/100)⟩, ⟨35, false, (220/251)⟩, ⟨29, false, (7141630101/13750000000)⟩, ⟨25, false, (69/100)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (23343/55000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked42 : references state41 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17, 18, 19, 20, 21, 22, 24, 25, 26, 27, 29, 31, 32, 34, 35, 36, 38, 39, 40, 42, 45, 46, 48, 49, 51, 52, 53, 59, 61, 63, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129] = some kept42 := by decide +kernel

def steps42 : List Step := [⟨.polynomial 41, [23, 87, 8], ⟨34, true, (316811/1000000)⟩⟩, ⟨.polynomial 43, [24, 12, 73], ⟨39, true, (423817/1000000)⟩⟩, ⟨.polynomial 44, [8, 88, 20], ⟨45, true, (369369/1000000)⟩⟩, ⟨.polynomial 47, [86, 14, 15], ⟨89, true, (7086/15625)⟩⟩, ⟨.polynomial 48, [47, 83, 13], ⟨235, true, (377703/1000000)⟩⟩, ⟨.polynomial 51, [83, 18, 74], ⟨125, true, (115777/250000)⟩⟩, ⟨.polynomial 52, [84, 8, 72], ⟨259, true, (50511/125000)⟩⟩, ⟨.polynomial 106, [62, 35, 55], ⟨139, false, (136401/200000)⟩⟩]
def state42 : List Endpoint := [⟨139, false, (136401/200000)⟩, ⟨259, true, (50511/125000)⟩, ⟨125, true, (115777/250000)⟩, ⟨235, true, (377703/1000000)⟩, ⟨89, true, (7086/15625)⟩, ⟨45, true, (369369/1000000)⟩, ⟨39, true, (423817/1000000)⟩, ⟨34, true, (316811/1000000)⟩] ++ kept42
theorem checked42 : replayWithCorners facts clauses kept42 steps42 = some state42 := by
  decide +kernel

def steps43 : List Step := [⟨.polynomial 106, [63, 35, 56], ⟨359, false, (736009/1000000)⟩⟩, ⟨.polynomial 55, [27, 14, 78], ⟨145, true, (347797/1000000)⟩⟩, ⟨.polynomial 107, [28, 80, 76], ⟨459, true, (284193/1000000)⟩⟩, ⟨.polynomial 93, [80, 28, 48], ⟨158, true, (2587/5000)⟩⟩, ⟨.polynomial 108, [37, 56], ⟨59, true, (135963/1000000)⟩⟩, ⟨.polynomial 94, [44, 59], ⟨234, true, (34173/250000)⟩⟩, ⟨.polynomial 95, [0], ⟨123, true, (34173/250000)⟩⟩, ⟨.polynomial 59, [30], ⟨13, true, (27257/250000)⟩⟩]
def state43 : List Endpoint := [⟨13, true, (27257/250000)⟩, ⟨123, true, (34173/250000)⟩, ⟨234, true, (34173/250000)⟩, ⟨59, true, (135963/1000000)⟩, ⟨158, true, (2587/5000)⟩, ⟨459, true, (284193/1000000)⟩, ⟨145, true, (347797/1000000)⟩, ⟨359, false, (736009/1000000)⟩] ++ state42
theorem checked43 : replayWithCorners facts clauses state42 steps43 = some state43 := by
  decide +kernel

def steps44 : List Step := [⟨.polynomial 60, [6], ⟨134, false, (652203/1000000)⟩⟩, ⟨.polynomial 61, [33], ⟨135, false, (218577/250000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 0,8, true⟩, [83, 96, 104, 60, 42, 79], ⟨78, false, (9744/15625)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 3,5, false⟩, [84, 97, 105, 61, 107, 14], ⟨357, true, (72223/500000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 4,5, false⟩, [85, 98, 106, 62, 17, 50], ⟨457, true, (99133/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [84, 30, 54, 44, 105, 48, 89], ⟨169, true, (21163/100000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [85, 2, 108, 63, 106, 49, 90], ⟨179, true, (62229/500000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 4,8, true⟩, [70, 61, 63, 46, 57, 98, 68], ⟨468, true, (140927/1000000)⟩⟩]
def state44 : List Endpoint := [⟨468, true, (140927/1000000)⟩, ⟨179, true, (62229/500000)⟩, ⟨169, true, (21163/100000)⟩, ⟨457, true, (99133/1000000)⟩, ⟨357, true, (72223/500000)⟩, ⟨78, false, (9744/15625)⟩, ⟨135, false, (218577/250000)⟩, ⟨134, false, (652203/1000000)⟩] ++ state43
theorem checked44 : replayWithCorners facts clauses state43 steps44 = some state44 := by
  decide +kernel

def steps45 : List Step := [⟨.barycentric ⟨(0,3,7), 6, 5,8, true⟩, [71, 62, 64, 47, 109, 45, 41], ⟨568, true, (111693/500000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 4,8, true⟩, [69, 92, 65, 111, 59, 96, 1], ⟨478, true, (4351/31250)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 5,8, true⟩, [70, 93, 66, 112, 111, 1], ⟨578, true, (151439/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 6,8, true⟩, [71, 94, 67, 113, 110, 59], ⟨678, false, (34319/125000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 0,5, false⟩, [89, 3, 111, 61, 89], ⟨56, false, (560109/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 3,5, true⟩, [90, 4, 112, 62, 92, 50], ⟨356, false, (192561/500000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 2,3, false⟩, [11, 66, 113, 70, 120, 61, 112], ⟨236, true, (128083/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 0,1, true⟩, [31, 40, 110, 0, 120, 15, 46], ⟨16, true, (49069/500000)⟩⟩]
def state45 : List Endpoint := [⟨16, true, (49069/500000)⟩, ⟨236, true, (128083/1000000)⟩, ⟨356, false, (192561/500000)⟩, ⟨56, false, (560109/1000000)⟩, ⟨678, false, (34319/125000)⟩, ⟨578, true, (151439/1000000)⟩, ⟨478, true, (4351/31250)⟩, ⟨568, true, (111693/500000)⟩] ++ state44
theorem checked45 : replayWithCorners facts clauses state44 steps45 = some state45 := by
  decide +kernel

def steps46 : List Step := [⟨.barycentric ⟨(2,3,9), 6, 4,5, false⟩, [92, 104, 42, 1, 62, 48, 21], ⟨456, true, (3647/20000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 3,8, false⟩, [92, 36, 43, 113, 115, 108, 53], ⟨368, true, (19531/200000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 6, 4,7, false⟩, [90, 46, 44, 38, 63, 8, 104], ⟨467, true, (137131/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 7,9, false⟩, [18, 42, 108, 43, 36, 105, 12], ⟨679, true, (7351/62500)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,2, false⟩, [18, 105, 75, 16, 126, 71, 125], ⟨27, true, (33497/125000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 5,1, true⟩, [29, 15, 109, 110, 19, 105], ⟨156, false, (623181/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 0,3, false⟩, [91, 104, 108, 17, 37, 126, 36], ⟨37, true, (411719/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 0,6, false⟩, [92, 105, 109, 18, 126, 72, 50], ⟨67, true, (33677/200000)⟩⟩]
def state46 : List Endpoint := [⟨67, true, (33677/200000)⟩, ⟨37, true, (411719/1000000)⟩, ⟨156, false, (623181/1000000)⟩, ⟨27, true, (33497/125000)⟩, ⟨679, true, (7351/62500)⟩, ⟨467, true, (137131/1000000)⟩, ⟨368, true, (19531/200000)⟩, ⟨456, true, (3647/20000)⟩] ++ state45
theorem checked46 : replayWithCorners facts clauses state45 steps46 = some state46 := by
  decide +kernel

def kept47 : List Endpoint := [⟨67, true, (33677/200000)⟩, ⟨37, true, (411719/1000000)⟩, ⟨156, false, (623181/1000000)⟩, ⟨27, true, (33497/125000)⟩, ⟨679, true, (7351/62500)⟩, ⟨467, true, (137131/1000000)⟩, ⟨368, true, (19531/200000)⟩, ⟨456, true, (3647/20000)⟩, ⟨16, true, (49069/500000)⟩, ⟨236, true, (128083/1000000)⟩, ⟨356, false, (192561/500000)⟩, ⟨56, false, (560109/1000000)⟩, ⟨678, false, (34319/125000)⟩, ⟨578, true, (151439/1000000)⟩, ⟨478, true, (4351/31250)⟩, ⟨568, true, (111693/500000)⟩, ⟨468, true, (140927/1000000)⟩, ⟨179, true, (62229/500000)⟩, ⟨169, true, (21163/100000)⟩, ⟨457, true, (99133/1000000)⟩, ⟨357, true, (72223/500000)⟩, ⟨78, false, (9744/15625)⟩, ⟨135, false, (218577/250000)⟩, ⟨134, false, (652203/1000000)⟩, ⟨13, true, (27257/250000)⟩, ⟨123, true, (34173/250000)⟩, ⟨234, true, (34173/250000)⟩, ⟨59, true, (135963/1000000)⟩, ⟨158, true, (2587/5000)⟩, ⟨359, false, (736009/1000000)⟩, ⟨139, false, (136401/200000)⟩, ⟨259, true, (50511/125000)⟩, ⟨125, true, (115777/250000)⟩, ⟨89, true, (7086/15625)⟩, ⟨235, false, (431/625)⟩, ⟨379, true, (4151/20000)⟩, ⟨147, true, (39151/250000)⟩, ⟨47, true, (2784/15625)⟩, ⟨146, true, (10987/100000)⟩, ⟨346, true, (110291/1000000)⟩, ⟨356, true, (78503/500000)⟩, ⟨689, true, (143207/1000000)⟩, ⟨189, true, (60331/250000)⟩, ⟨345, true, (31423/250000)⟩, ⟨148, true, (233469/1000000)⟩, ⟨358, true, (23827/200000)⟩, ⟨38, true, (105179/1000000)⟩, ⟨156, true, (72257/200000)⟩, ⟨139, true, (194743/500000)⟩, ⟨37, false, (627687/1000000)⟩, ⟨159, false, (249/1000)⟩, ⟨23, false, (249/1000)⟩, ⟨345, false, (153/500)⟩, ⟨589, false, (44601930313/63001000000)⟩, ⟨158, false, (2908323117/3465055000)⟩, ⟨459, false, (1329069793/2761000000)⟩, ⟨145, false, (31657/55000)⟩, ⟨289, false, (220/251)⟩, ⟨129, false, (65273183/125500000)⟩, ⟨125, false, (26215380153/31500500000)⟩, ⟨249, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨45, false, (69/100)⟩, ⟨35, false, (220/251)⟩, ⟨29, false, (7141630101/13750000000)⟩, ⟨25, false, (69/100)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (23343/55000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked47 : references state46 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 31, 32, 33, 34, 36, 40, 41, 45, 46, 47, 48, 49, 52, 54, 56, 59, 61, 62, 66, 67, 87, 88, 89, 90, 91, 92, 93, 94, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130] = some kept47 := by decide +kernel

def steps47 : List Step := [⟨.barycentric ⟨(4,5,9), 7, 3,1, true⟩, [55, 67, 71, 19, 77, 75, 48], ⟨137, true, (227533/500000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 3,6, true⟩, [56, 68, 72, 20, 40, 41, 74], ⟨367, true, (54353/500000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 1,6, false⟩, [57, 69, 73, 21, 40, 49, 20], ⟨167, true, (179399/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 1,8, false⟩, [58, 70, 74, 22, 47, 31, 45], ⟨178, true, (289941/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 6,8, false⟩, [59, 71, 75, 23, 20, 19, 45], ⟨678, true, (157327/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 3,4, false⟩, [7, 2, 73, 75, 48, 82, 44], ⟨347, true, (161603/1000000)⟩⟩, ⟨.polynomial 109, [54, 29], ⟨149, true, (103987/500000)⟩⟩, ⟨.polynomial 64, [10, 94, 86], ⟨25, true, (56747/125000)⟩⟩]
def state47 : List Endpoint := [⟨25, true, (56747/125000)⟩, ⟨149, true, (103987/500000)⟩, ⟨347, true, (161603/1000000)⟩, ⟨678, true, (157327/1000000)⟩, ⟨178, true, (289941/1000000)⟩, ⟨167, true, (179399/1000000)⟩, ⟨367, true, (54353/500000)⟩, ⟨137, true, (227533/500000)⟩] ++ kept47
theorem checked47 : replayWithCorners facts clauses kept47 steps47 = some state47 := by
  decide +kernel

def steps48 : List Step := [⟨.polynomial 96, [45, 95, 27], ⟨45, true, (370309/1000000)⟩⟩, ⟨.polynomial 65, [97, 93, 25], ⟨48, true, (326927/1000000)⟩⟩, ⟨.polynomial 66, [97, 10, 78], ⟨56, true, (70877/200000)⟩⟩, ⟨.polynomial 110, [73, 0, 95], ⟨568, false, (42911/100000)⟩⟩, ⟨.polynomial 67, [21, 92, 52], ⟨235, true, (378089/1000000)⟩⟩, ⟨.polynomial 68, [22, 91, 11], ⟨237, true, (329789/1000000)⟩⟩, ⟨.polynomial 69, [95, 94, 21], ⟨245, true, (7367/20000)⟩⟩, ⟨.polynomial 70, [96, 93, 20], ⟨247, true, (323131/1000000)⟩⟩]
def state48 : List Endpoint := [⟨247, true, (323131/1000000)⟩, ⟨245, true, (7367/20000)⟩, ⟨237, true, (329789/1000000)⟩, ⟨235, true, (378089/1000000)⟩, ⟨568, false, (42911/100000)⟩, ⟨56, true, (70877/200000)⟩, ⟨48, true, (326927/1000000)⟩, ⟨45, true, (370309/1000000)⟩] ++ state47
theorem checked48 : replayWithCorners facts clauses state47 steps48 = some state48 := by
  decide +kernel

def steps49 : List Step := [⟨.polynomial 73, [36, 51, 83], ⟨359, true, (111249/250000)⟩⟩, ⟨.polynomial 74, [91, 90, 35], ⟨139, true, (39763/100000)⟩⟩, ⟨.polynomial 97, [37, 54, 88], ⟨145, true, (348737/1000000)⟩⟩, ⟨.polynomial 75, [89, 87, 16], ⟨156, true, (365399/1000000)⟩⟩, ⟨.polynomial 98, [90, 33, 16], ⟨158, true, (26719/50000)⟩⟩, ⟨.polynomial 76, [89, 88, 25], ⟨569, true, (4744/15625)⟩⟩, ⟨.polynomial 1, [113, 108, 14, 68, 86], ⟨28, true, (128113/1000000)⟩⟩, ⟨.polynomial 2, [112, 107, 69, 12, 85], ⟨36, true, (58081/500000)⟩⟩]
def state49 : List Endpoint := [⟨36, true, (58081/500000)⟩, ⟨28, true, (128113/1000000)⟩, ⟨569, true, (4744/15625)⟩, ⟨158, true, (26719/50000)⟩, ⟨156, true, (365399/1000000)⟩, ⟨145, true, (348737/1000000)⟩, ⟨139, true, (39763/100000)⟩, ⟨359, true, (111249/250000)⟩] ++ state48
theorem checked49 : replayWithCorners facts clauses state48 steps49 = some state49 := by
  decide +kernel

def steps50 : List Step := [⟨.polynomial 4, [115, 69, 113, 107, 58], ⟨38, true, (5483/50000)⟩⟩, ⟨.polynomial 5, [50, 70, 108, 100, 59], ⟨138, true, (14651/125000)⟩⟩, ⟨.polynomial 78, [69, 0, 102, 101, 49], ⟨358, true, (30387/250000)⟩⟩, ⟨.polynomial 79, [0, 100, 10, 33, 37], ⟨389, true, (35547/250000)⟩⟩, ⟨.polynomial 80, [54, 100, 13, 104, 80], ⟨248, true, (153493/1000000)⟩⟩, ⟨.polynomial 81, [106, 101, 105, 10, 81], ⟨148, true, (117489/500000)⟩⟩, ⟨.polynomial 6, [119, 109, 117, 17, 96], ⟨357, true, (72249/500000)⟩⟩, ⟨.polynomial 99, [22, 110, 118, 16, 97], ⟨457, true, (49779/500000)⟩⟩]
def state50 : List Endpoint := [⟨457, true, (49779/500000)⟩, ⟨357, true, (72249/500000)⟩, ⟨148, true, (117489/500000)⟩, ⟨248, true, (153493/1000000)⟩, ⟨389, true, (35547/250000)⟩, ⟨358, true, (30387/250000)⟩, ⟨138, true, (14651/125000)⟩, ⟨38, true, (5483/50000)⟩] ++ state49
theorem checked50 : replayWithCorners facts clauses state49 steps50 = some state50 := by
  decide +kernel

def steps51 : List Step := [⟨.polynomial 100, [119, 47, 118, 100, 43], ⟨578, true, (152321/1000000)⟩⟩, ⟨.polynomial 111, [108, 105, 6, 14, 87], ⟨345, true, (127399/1000000)⟩⟩, ⟨.polynomial 112, [124, 27, 119, 116, 92], ⟨14, true, (56539/500000)⟩⟩, ⟨.polynomial 13, [59, 104, 120, 110, 65], ⟨15, true, (109503/1000000)⟩⟩, ⟨.polynomial 101, [10, 105, 18, 15, 58], ⟨189, true, (511/2000)⟩⟩, ⟨.polynomial 84, [62, 124, 36, 29, 23, 1, 101], ⟨127, true, (72851/250000)⟩⟩, ⟨.polynomial 102, [44, 65, 10, 27, 111, 124, 102], ⟨689, true, (73137/500000)⟩⟩, ⟨.polynomial 17, [108, 15, 21, 28, 22, 47, 61], ⟨69, true, (223477/1000000)⟩⟩]
def state51 : List Endpoint := [⟨69, true, (223477/1000000)⟩, ⟨689, true, (73137/500000)⟩, ⟨127, true, (72851/250000)⟩, ⟨189, true, (511/2000)⟩, ⟨15, true, (109503/1000000)⟩, ⟨14, true, (56539/500000)⟩, ⟨345, true, (127399/1000000)⟩, ⟨578, true, (152321/1000000)⟩] ++ state50
theorem checked51 : replayWithCorners facts clauses state50 steps51 = some state51 := by
  decide +kernel

def kept52 : List Endpoint := [⟨69, true, (223477/1000000)⟩, ⟨689, true, (73137/500000)⟩, ⟨127, true, (72851/250000)⟩, ⟨189, true, (511/2000)⟩, ⟨15, true, (109503/1000000)⟩, ⟨14, true, (56539/500000)⟩, ⟨345, true, (127399/1000000)⟩, ⟨578, true, (152321/1000000)⟩, ⟨457, true, (49779/500000)⟩, ⟨357, true, (72249/500000)⟩, ⟨148, true, (117489/500000)⟩, ⟨248, true, (153493/1000000)⟩, ⟨389, true, (35547/250000)⟩, ⟨358, true, (30387/250000)⟩, ⟨38, true, (5483/50000)⟩, ⟨36, true, (58081/500000)⟩, ⟨28, true, (128113/1000000)⟩, ⟨569, true, (4744/15625)⟩, ⟨156, true, (365399/1000000)⟩, ⟨145, true, (348737/1000000)⟩, ⟨139, true, (39763/100000)⟩, ⟨359, true, (111249/250000)⟩, ⟨247, true, (323131/1000000)⟩, ⟨245, true, (7367/20000)⟩, ⟨237, true, (329789/1000000)⟩, ⟨235, true, (378089/1000000)⟩, ⟨568, false, (42911/100000)⟩, ⟨56, true, (70877/200000)⟩, ⟨48, true, (326927/1000000)⟩, ⟨45, true, (370309/1000000)⟩, ⟨25, true, (56747/125000)⟩, ⟨347, true, (161603/1000000)⟩, ⟨678, true, (157327/1000000)⟩, ⟨178, true, (289941/1000000)⟩, ⟨367, true, (54353/500000)⟩, ⟨137, true, (227533/500000)⟩, ⟨67, true, (33677/200000)⟩, ⟨37, true, (411719/1000000)⟩, ⟨27, true, (33497/125000)⟩, ⟨467, true, (137131/1000000)⟩, ⟨368, true, (19531/200000)⟩, ⟨16, true, (49069/500000)⟩, ⟨236, true, (128083/1000000)⟩, ⟨56, false, (560109/1000000)⟩, ⟨678, false, (34319/125000)⟩, ⟨478, true, (4351/31250)⟩, ⟨568, true, (111693/500000)⟩, ⟨179, true, (62229/500000)⟩, ⟨169, true, (21163/100000)⟩, ⟨78, false, (9744/15625)⟩, ⟨135, false, (218577/250000)⟩, ⟨59, true, (135963/1000000)⟩, ⟨359, false, (736009/1000000)⟩, ⟨259, true, (50511/125000)⟩, ⟨125, true, (115777/250000)⟩, ⟨89, true, (7086/15625)⟩, ⟨37, false, (627687/1000000)⟩, ⟨159, false, (249/1000)⟩, ⟨23, false, (249/1000)⟩, ⟨345, false, (153/500)⟩, ⟨589, false, (44601930313/63001000000)⟩, ⟨158, false, (2908323117/3465055000)⟩, ⟨459, false, (1329069793/2761000000)⟩, ⟨145, false, (31657/55000)⟩, ⟨289, false, (220/251)⟩, ⟨129, false, (65273183/125500000)⟩, ⟨125, false, (26215380153/31500500000)⟩, ⟨249, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨45, false, (69/100)⟩, ⟨35, false, (220/251)⟩, ⟨29, false, (7141630101/13750000000)⟩, ⟨25, false, (69/100)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (23343/55000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked52 : references state51 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 16, 17, 18, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 34, 35, 36, 38, 39, 40, 41, 43, 45, 46, 48, 49, 51, 52, 54, 55, 57, 58, 61, 62, 67, 69, 71, 72, 73, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131] = some kept52 := by decide +kernel

def steps52 : List Step := [⟨.polynomial 113, [87, 55, 17, 16, 53, 91, 69], ⟨269, true, (33843/250000)⟩⟩, ⟨.polynomial 115, [76, 15, 35, 94, 10, 92, 50], ⟨356, true, (158877/1000000)⟩⟩, ⟨.polynomial 88, [31, 42, 81, 17, 30, 0, 71], ⟨346, true, (112843/1000000)⟩⟩, ⟨.polynomial 114, [8, 37, 44, 34, 98, 38, 59], ⟨146, true, (112273/1000000)⟩⟩, ⟨.polynomial 26, [97, 82, 59, 12, 55, 49, 64], ⟨47, true, (181681/1000000)⟩⟩, ⟨.polynomial 28, [87, 83, 81, 36, 25, 13, 57], ⟨147, true, (161897/1000000)⟩⟩, ⟨.polynomial 116, [89, 91, 17, 40, 96, 45, 50], ⟨234, true, (138727/1000000)⟩⟩, ⟨.polynomial 104, [105, 53, 32, 98, 37, 47, 78], ⟨268, true, (114399/1000000)⟩⟩]
def state52 : List Endpoint := [⟨268, true, (114399/1000000)⟩, ⟨234, true, (138727/1000000)⟩, ⟨147, true, (161897/1000000)⟩, ⟨47, true, (181681/1000000)⟩, ⟨146, true, (112273/1000000)⟩, ⟨346, true, (112843/1000000)⟩, ⟨356, true, (158877/1000000)⟩, ⟨269, true, (33843/250000)⟩] ++ kept52
theorem checked52 : replayWithCorners facts clauses kept52 steps52 = some state52 := by
  decide +kernel

def steps53 : List Step := [⟨.polynomial 35, [14, 56, 27, 88, 92, 25, 58], ⟨469, true, (215317/1000000)⟩⟩, ⟨.polynomial 38, [32, 56, 63, 87, 98, 83, 72], ⟨279, true, (4461/20000)⟩⟩, ⟨.polynomial 39, [16, 57, 92, 88, 94, 84, 73], ⟨379, true, (3254/15625)⟩⟩, ⟨.polynomial 105, [69, 41, 82], ⟨235, false, (671519/1000000)⟩⟩, ⟨.polynomial 41, [27, 107, 9], ⟨34, true, (64401/200000)⟩⟩, ⟨.polynomial 43, [28, 13, 93], ⟨39, true, (432639/1000000)⟩⟩, ⟨.polynomial 44, [9, 108, 22], ⟨45, true, (374239/1000000)⟩⟩, ⟨.polynomial 47, [106, 15, 16], ⟨89, true, (462751/1000000)⟩⟩]
def state53 : List Endpoint := [⟨89, true, (462751/1000000)⟩, ⟨45, true, (374239/1000000)⟩, ⟨39, true, (432639/1000000)⟩, ⟨34, true, (64401/200000)⟩, ⟨235, false, (671519/1000000)⟩, ⟨379, true, (3254/15625)⟩, ⟨279, true, (4461/20000)⟩, ⟨469, true, (215317/1000000)⟩] ++ state52
theorem checked53 : replayWithCorners facts clauses state52 steps53 = some state53 := by
  decide +kernel

def steps54 : List Step := [⟨.polynomial 48, [58, 103, 14], ⟨235, true, (9499/25000)⟩⟩, ⟨.polynomial 51, [103, 19, 94], ⟨125, true, (119351/250000)⟩⟩, ⟨.polynomial 52, [104, 8, 92], ⟨259, true, (8181/20000)⟩⟩, ⟨.polynomial 106, [69, 40, 76], ⟨139, false, (84789/125000)⟩⟩, ⟨.polynomial 106, [70, 40, 77], ⟨359, false, (362839/500000)⟩⟩, ⟨.polynomial 55, [29, 15, 98], ⟨145, true, (70891/200000)⟩⟩, ⟨.polynomial 107, [30, 100, 96], ⟨459, true, (142779/500000)⟩⟩, ⟨.polynomial 93, [100, 30, 56], ⟨158, true, (267631/500000)⟩⟩]
def state54 : List Endpoint := [⟨158, true, (267631/500000)⟩, ⟨459, true, (142779/500000)⟩, ⟨145, true, (70891/200000)⟩, ⟨359, false, (362839/500000)⟩, ⟨139, false, (84789/125000)⟩, ⟨259, true, (8181/20000)⟩, ⟨125, true, (119351/250000)⟩, ⟨235, true, (9499/25000)⟩] ++ state53
theorem checked54 : replayWithCorners facts clauses state53 steps54 = some state54 := by
  decide +kernel

def steps55 : List Step := [⟨.polynomial 108, [41, 67], ⟨59, true, (137381/1000000)⟩⟩, ⟨.polynomial 95, [18], ⟨123, true, (138727/1000000)⟩⟩, ⟨.polynomial 59, [30], ⟨13, true, (109503/1000000)⟩⟩, ⟨.polynomial 60, [5], ⟨134, false, (129109/200000)⟩⟩, ⟨.polynomial 61, [34], ⟨135, false, (872601/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 0,8, true⟩, [102, 115, 123, 67, 45, 98], ⟨78, false, (124591/200000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 3,5, false⟩, [103, 116, 124, 68, 126, 13], ⟨357, true, (144751/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 4,5, false⟩, [104, 117, 125, 69, 16, 54], ⟨457, true, (12511/125000)⟩⟩]
def state55 : List Endpoint := [⟨457, true, (12511/125000)⟩, ⟨357, true, (144751/1000000)⟩, ⟨78, false, (124591/200000)⟩, ⟨135, false, (872601/1000000)⟩, ⟨134, false, (129109/200000)⟩, ⟨13, true, (109503/1000000)⟩, ⟨123, true, (138727/1000000)⟩, ⟨59, true, (137381/1000000)⟩] ++ state54
theorem checked55 : replayWithCorners facts clauses state54 steps55 = some state55 := by
  decide +kernel

def kept56 : List Endpoint := [⟨457, true, (12511/125000)⟩, ⟨357, true, (144751/1000000)⟩, ⟨78, false, (124591/200000)⟩, ⟨135, false, (872601/1000000)⟩, ⟨134, false, (129109/200000)⟩, ⟨13, true, (109503/1000000)⟩, ⟨123, true, (138727/1000000)⟩, ⟨59, true, (137381/1000000)⟩, ⟨158, true, (267631/500000)⟩, ⟨459, true, (142779/500000)⟩, ⟨359, false, (362839/500000)⟩, ⟨139, false, (84789/125000)⟩, ⟨259, true, (8181/20000)⟩, ⟨125, true, (119351/250000)⟩, ⟨89, true, (462751/1000000)⟩, ⟨39, true, (432639/1000000)⟩, ⟨34, true, (64401/200000)⟩, ⟨235, false, (671519/1000000)⟩, ⟨379, true, (3254/15625)⟩, ⟨469, true, (215317/1000000)⟩, ⟨268, true, (114399/1000000)⟩, ⟨234, true, (138727/1000000)⟩, ⟨147, true, (161897/1000000)⟩, ⟨47, true, (181681/1000000)⟩, ⟨146, true, (112273/1000000)⟩, ⟨346, true, (112843/1000000)⟩, ⟨356, true, (158877/1000000)⟩, ⟨269, true, (33843/250000)⟩, ⟨69, true, (223477/1000000)⟩, ⟨689, true, (73137/500000)⟩, ⟨189, true, (511/2000)⟩, ⟨15, true, (109503/1000000)⟩, ⟨345, true, (127399/1000000)⟩, ⟨578, true, (152321/1000000)⟩, ⟨148, true, (117489/500000)⟩, ⟨389, true, (35547/250000)⟩, ⟨358, true, (30387/250000)⟩, ⟨38, true, (5483/50000)⟩, ⟨36, true, (58081/500000)⟩, ⟨156, true, (365399/1000000)⟩, ⟨139, true, (39763/100000)⟩, ⟨247, true, (323131/1000000)⟩, ⟨245, true, (7367/20000)⟩, ⟨237, true, (329789/1000000)⟩, ⟨568, false, (42911/100000)⟩, ⟨56, true, (70877/200000)⟩, ⟨48, true, (326927/1000000)⟩, ⟨25, true, (56747/125000)⟩, ⟨678, true, (157327/1000000)⟩, ⟨367, true, (54353/500000)⟩, ⟨137, true, (227533/500000)⟩, ⟨67, true, (33677/200000)⟩, ⟨37, true, (411719/1000000)⟩, ⟨56, false, (560109/1000000)⟩, ⟨478, true, (4351/31250)⟩, ⟨37, false, (627687/1000000)⟩, ⟨159, false, (249/1000)⟩, ⟨23, false, (249/1000)⟩, ⟨345, false, (153/500)⟩, ⟨589, false, (44601930313/63001000000)⟩, ⟨158, false, (2908323117/3465055000)⟩, ⟨459, false, (1329069793/2761000000)⟩, ⟨145, false, (31657/55000)⟩, ⟨289, false, (220/251)⟩, ⟨129, false, (65273183/125500000)⟩, ⟨125, false, (26215380153/31500500000)⟩, ⟨249, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨45, false, (69/100)⟩, ⟨35, false, (220/251)⟩, ⟨29, false, (7141630101/13750000000)⟩, ⟨25, false, (69/100)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (23343/55000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked56 : references state55 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 14, 16, 18, 19, 20, 21, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 35, 36, 38, 39, 42, 44, 45, 46, 47, 50, 52, 54, 55, 56, 58, 59, 60, 62, 64, 66, 67, 68, 69, 75, 77, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130] = some kept56 := by decide +kernel

def steps56 : List Step := [⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [70, 26, 45, 38, 91, 40, 75], ⟨169, true, (27021/125000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [71, 2, 94, 53, 92, 41, 76], ⟨179, true, (62661/500000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 4,8, true⟩, [57, 51, 53, 40, 48, 84, 56], ⟨468, true, (35517/250000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 5,8, true⟩, [58, 52, 54, 41, 95, 39, 36], ⟨568, true, (226383/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 4,8, true⟩, [57, 78, 55, 97, 50, 82, 1], ⟨478, true, (34997/250000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 5,8, true⟩, [58, 79, 56, 98, 97, 1], ⟨578, true, (152819/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 6,8, true⟩, [59, 80, 57, 99, 96, 50], ⟨678, false, (271171/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 0,5, false⟩, [75, 3, 97, 52, 75], ⟨56, false, (69639/125000)⟩⟩]
def state56 : List Endpoint := [⟨56, false, (69639/125000)⟩, ⟨678, false, (271171/1000000)⟩, ⟨578, true, (152819/1000000)⟩, ⟨478, true, (34997/250000)⟩, ⟨568, true, (226383/1000000)⟩, ⟨468, true, (35517/250000)⟩, ⟨179, true, (62661/500000)⟩, ⟨169, true, (27021/125000)⟩] ++ kept56
theorem checked56 : replayWithCorners facts clauses kept56 steps56 = some state56 := by
  decide +kernel

def steps57 : List Step := [⟨.barycentric ⟨(0,8,5), 6, 3,5, true⟩, [76, 4, 98, 53, 78, 44], ⟨356, false, (75993/200000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 2,3, false⟩, [11, 57, 99, 60, 106, 52, 98], ⟨236, true, (128349/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 0,1, true⟩, [27, 36, 96, 0, 106, 15, 41], ⟨16, true, (98439/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 6, 4,5, false⟩, [78, 90, 38, 1, 53, 43, 20], ⟨456, true, (184117/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 3,8, false⟩, [78, 31, 39, 99, 101, 94, 47], ⟨368, true, (98219/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 6, 4,7, false⟩, [76, 42, 40, 33, 54, 8, 90], ⟨467, true, (69331/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 7,9, false⟩, [18, 38, 94, 39, 32, 91, 12], ⟨679, true, (23739/200000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,2, false⟩, [18, 91, 65, 16, 112, 62, 111], ⟨27, true, (9/32)⟩⟩]
def state57 : List Endpoint := [⟨27, true, (9/32)⟩, ⟨679, true, (23739/200000)⟩, ⟨467, true, (69331/500000)⟩, ⟨368, true, (98219/1000000)⟩, ⟨456, true, (184117/1000000)⟩, ⟨16, true, (98439/1000000)⟩, ⟨236, true, (128349/1000000)⟩, ⟨356, false, (75993/200000)⟩] ++ state56
theorem checked57 : replayWithCorners facts clauses state56 steps57 = some state57 := by
  decide +kernel

def steps58 : List Step := [⟨.barycentric ⟨(3,9,1), 6, 5,1, true⟩, [27, 15, 95, 96, 19, 91], ⟨156, false, (24823/40000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 0,3, false⟩, [78, 90, 94, 17, 33, 112, 32], ⟨37, true, (104219/250000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 0,6, false⟩, [79, 91, 95, 18, 112, 63, 46], ⟨67, true, (170627/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 3,1, true⟩, [80, 92, 96, 19, 102, 100, 59], ⟨137, true, (460063/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 3,6, true⟩, [81, 93, 97, 20, 45, 46, 99], ⟨367, true, (2739/25000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 1,6, false⟩, [82, 94, 98, 21, 45, 60, 20], ⟨167, true, (91389/500000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 1,8, false⟩, [83, 95, 99, 22, 56, 30, 52], ⟨178, true, (297259/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 6,8, false⟩, [84, 96, 100, 23, 20, 19, 52], ⟨678, true, (159231/1000000)⟩⟩]
def state58 : List Endpoint := [⟨678, true, (159231/1000000)⟩, ⟨178, true, (297259/1000000)⟩, ⟨167, true, (91389/500000)⟩, ⟨367, true, (2739/25000)⟩, ⟨137, true, (460063/1000000)⟩, ⟨67, true, (170627/1000000)⟩, ⟨37, true, (104219/250000)⟩, ⟨156, false, (24823/40000)⟩] ++ state57
theorem checked58 : replayWithCorners facts clauses state57 steps58 = some state58 := by
  decide +kernel

def kept59 : List Endpoint := [⟨678, true, (159231/1000000)⟩, ⟨178, true, (297259/1000000)⟩, ⟨167, true, (91389/500000)⟩, ⟨367, true, (2739/25000)⟩, ⟨137, true, (460063/1000000)⟩, ⟨67, true, (170627/1000000)⟩, ⟨37, true, (104219/250000)⟩, ⟨156, false, (24823/40000)⟩, ⟨27, true, (9/32)⟩, ⟨679, true, (23739/200000)⟩, ⟨467, true, (69331/500000)⟩, ⟨368, true, (98219/1000000)⟩, ⟨456, true, (184117/1000000)⟩, ⟨16, true, (98439/1000000)⟩, ⟨236, true, (128349/1000000)⟩, ⟨356, false, (75993/200000)⟩, ⟨56, false, (69639/125000)⟩, ⟨678, false, (271171/1000000)⟩, ⟨578, true, (152819/1000000)⟩, ⟨478, true, (34997/250000)⟩, ⟨568, true, (226383/1000000)⟩, ⟨468, true, (35517/250000)⟩, ⟨179, true, (62661/500000)⟩, ⟨169, true, (27021/125000)⟩, ⟨457, true, (12511/125000)⟩, ⟨357, true, (144751/1000000)⟩, ⟨78, false, (124591/200000)⟩, ⟨135, false, (872601/1000000)⟩, ⟨134, false, (129109/200000)⟩, ⟨13, true, (109503/1000000)⟩, ⟨123, true, (138727/1000000)⟩, ⟨59, true, (137381/1000000)⟩, ⟨359, false, (362839/500000)⟩, ⟨139, false, (84789/125000)⟩, ⟨259, true, (8181/20000)⟩, ⟨125, true, (119351/250000)⟩, ⟨89, true, (462751/1000000)⟩, ⟨235, false, (671519/1000000)⟩, ⟨379, true, (3254/15625)⟩, ⟨234, true, (138727/1000000)⟩, ⟨147, true, (161897/1000000)⟩, ⟨47, true, (181681/1000000)⟩, ⟨346, true, (112843/1000000)⟩, ⟨356, true, (158877/1000000)⟩, ⟨345, true, (127399/1000000)⟩, ⟨358, true, (30387/250000)⟩, ⟨38, true, (5483/50000)⟩, ⟨139, true, (39763/100000)⟩, ⟨37, false, (627687/1000000)⟩, ⟨159, false, (249/1000)⟩, ⟨23, false, (249/1000)⟩, ⟨345, false, (153/500)⟩, ⟨589, false, (44601930313/63001000000)⟩, ⟨158, false, (2908323117/3465055000)⟩, ⟨459, false, (1329069793/2761000000)⟩, ⟨145, false, (31657/55000)⟩, ⟨289, false, (220/251)⟩, ⟨129, false, (65273183/125500000)⟩, ⟨125, false, (26215380153/31500500000)⟩, ⟨249, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨45, false, (69/100)⟩, ⟨35, false, (220/251)⟩, ⟨29, false, (7141630101/13750000000)⟩, ⟨25, false, (69/100)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (23343/55000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked59 : references state58 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 34, 35, 36, 37, 38, 41, 42, 45, 46, 47, 49, 50, 56, 60, 61, 64, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121] = some kept59 := by decide +kernel

def steps59 : List Step := [⟨.barycentric ⟨(5,1,6), 7, 3,4, false⟩, [7, 2, 67, 69, 44, 75, 42], ⟨347, true, (163823/1000000)⟩⟩, ⟨.polynomial 109, [48, 29], ⟨149, true, (107107/500000)⟩⟩, ⟨.polynomial 64, [10, 87, 79], ⟨25, true, (1869/4000)⟩⟩, ⟨.polynomial 96, [44, 88, 27], ⟨45, true, (374769/1000000)⟩⟩, ⟨.polynomial 65, [90, 86, 25], ⟨48, true, (82017/250000)⟩⟩, ⟨.polynomial 66, [90, 10, 72], ⟨56, true, (356627/1000000)⟩⟩, ⟨.polynomial 110, [67, 0, 88], ⟨568, false, (106717/250000)⟩⟩, ⟨.polynomial 67, [21, 85, 50], ⟨235, true, (190113/500000)⟩⟩]
def state59 : List Endpoint := [⟨235, true, (190113/500000)⟩, ⟨568, false, (106717/250000)⟩, ⟨56, true, (356627/1000000)⟩, ⟨48, true, (82017/250000)⟩, ⟨45, true, (374769/1000000)⟩, ⟨25, true, (1869/4000)⟩, ⟨149, true, (107107/500000)⟩, ⟨347, true, (163823/1000000)⟩] ++ kept59
theorem checked59 : replayWithCorners facts clauses kept59 steps59 = some state59 := by
  decide +kernel

def steps60 : List Step := [⟨.polynomial 68, [22, 84, 11], ⟨237, true, (330909/1000000)⟩⟩, ⟨.polynomial 69, [88, 87, 21], ⟨245, true, (370117/1000000)⟩⟩, ⟨.polynomial 70, [89, 86, 20], ⟨247, true, (162331/500000)⟩⟩, ⟨.polynomial 117, [36, 15, 80], ⟨135, true, (348907/500000)⟩⟩, ⟨.polynomial 73, [37, 50, 78], ⟨359, true, (446007/1000000)⟩⟩, ⟨.polynomial 74, [86, 85, 36], ⟨139, true, (50271/125000)⟩⟩, ⟨.polynomial 97, [38, 54, 83], ⟨145, true, (70997/200000)⟩⟩, ⟨.polynomial 75, [84, 82, 17], ⟨156, true, (184389/500000)⟩⟩]
def state60 : List Endpoint := [⟨156, true, (184389/500000)⟩, ⟨145, true, (70997/200000)⟩, ⟨139, true, (50271/125000)⟩, ⟨359, true, (446007/1000000)⟩, ⟨135, true, (348907/500000)⟩, ⟨247, true, (162331/500000)⟩, ⟨245, true, (370117/1000000)⟩, ⟨237, true, (330909/1000000)⟩] ++ state59
theorem checked60 : replayWithCorners facts clauses state59 steps60 = some state60 := by
  decide +kernel

def steps61 : List Step := [⟨.polynomial 98, [85, 34, 17], ⟨158, true, (271539/500000)⟩⟩, ⟨.polynomial 76, [84, 83, 26], ⟨569, true, (60939/200000)⟩⟩, ⟨.polynomial 1, [107, 102, 15, 64, 81], ⟨28, true, (26419/200000)⟩⟩, ⟨.polynomial 2, [106, 101, 65, 13, 80], ⟨36, true, (59127/500000)⟩⟩, ⟨.polynomial 4, [109, 65, 107, 101, 57], ⟨38, true, (56473/500000)⟩⟩, ⟨.polynomial 5, [51, 66, 102, 9, 58], ⟨138, true, (121751/1000000)⟩⟩, ⟨.polynomial 78, [66, 0, 96, 10, 50], ⟨358, true, (124557/1000000)⟩⟩, ⟨.polynomial 79, [0, 95, 10, 34, 38], ⟨389, true, (145777/1000000)⟩⟩]
def state61 : List Endpoint := [⟨389, true, (145777/1000000)⟩, ⟨358, true, (124557/1000000)⟩, ⟨138, true, (121751/1000000)⟩, ⟨38, true, (56473/500000)⟩, ⟨36, true, (59127/500000)⟩, ⟨28, true, (26419/200000)⟩, ⟨569, true, (60939/200000)⟩, ⟨158, true, (271539/500000)⟩] ++ state60
theorem checked61 : replayWithCorners facts clauses state60 steps61 = some state61 := by
  decide +kernel

def steps62 : List Step := [⟨.polynomial 80, [63, 95, 14, 98, 75], ⟨248, true, (19331/125000)⟩⟩, ⟨.polynomial 81, [100, 96, 99, 10, 76], ⟨148, true, (236877/1000000)⟩⟩, ⟨.polynomial 6, [113, 103, 111, 18, 91], ⟨357, true, (72393/500000)⟩⟩, ⟨.polynomial 99, [23, 104, 112, 17, 92], ⟨457, true, (100397/1000000)⟩⟩, ⟨.polynomial 100, [113, 48, 112, 95, 44], ⟨578, true, (153641/1000000)⟩⟩, ⟨.polynomial 111, [17, 100, 6, 14, 82], ⟨345, true, (129999/1000000)⟩⟩, ⟨.polynomial 112, [118, 28, 113, 110, 87], ⟨14, true, (114193/1000000)⟩⟩, ⟨.polynomial 13, [60, 99, 114, 19, 64], ⟨15, true, (110687/1000000)⟩⟩]
def state62 : List Endpoint := [⟨15, true, (110687/1000000)⟩, ⟨14, true, (114193/1000000)⟩, ⟨345, true, (129999/1000000)⟩, ⟨578, true, (153641/1000000)⟩, ⟨457, true, (100397/1000000)⟩, ⟨357, true, (72393/500000)⟩, ⟨148, true, (236877/1000000)⟩, ⟨248, true, (19331/125000)⟩] ++ state61
theorem checked62 : replayWithCorners facts clauses state61 steps62 = some state62 := by
  decide +kernel

def steps63 : List Step := [⟨.polynomial 101, [10, 100, 18, 15, 59], ⟨189, true, (32909/125000)⟩⟩, ⟨.polynomial 84, [63, 118, 37, 30, 24, 1, 96], ⟨127, true, (150881/500000)⟩⟩, ⟨.polynomial 102, [45, 65, 10, 28, 106, 118, 97], ⟨689, true, (18543/125000)⟩⟩, ⟨.polynomial 17, [103, 15, 21, 29, 22, 48, 62], ⟨69, true, (227281/1000000)⟩⟩, ⟨.polynomial 113, [114, 72, 18, 17, 70, 118, 97], ⟨269, true, (69211/500000)⟩⟩, ⟨.polynomial 115, [104, 16, 40, 121, 10, 119, 63], ⟨356, true, (160531/1000000)⟩⟩, ⟨.polynomial 88, [34, 49, 109, 18, 33, 0, 99], ⟨346, true, (114629/1000000)⟩⟩, ⟨.polynomial 114, [8, 42, 52, 38, 125, 43, 87], ⟨146, true, (28447/250000)⟩⟩]
def state63 : List Endpoint := [⟨146, true, (28447/250000)⟩, ⟨346, true, (114629/1000000)⟩, ⟨356, true, (160531/1000000)⟩, ⟨269, true, (69211/500000)⟩, ⟨69, true, (227281/1000000)⟩, ⟨689, true, (18543/125000)⟩, ⟨127, true, (150881/500000)⟩, ⟨189, true, (32909/125000)⟩] ++ state62
theorem checked63 : replayWithCorners facts clauses state62 steps63 = some state63 := by
  decide +kernel

def kept64 : List Endpoint := [⟨146, true, (28447/250000)⟩, ⟨346, true, (114629/1000000)⟩, ⟨356, true, (160531/1000000)⟩, ⟨269, true, (69211/500000)⟩, ⟨69, true, (227281/1000000)⟩, ⟨689, true, (18543/125000)⟩, ⟨127, true, (150881/500000)⟩, ⟨189, true, (32909/125000)⟩, ⟨15, true, (110687/1000000)⟩, ⟨345, true, (129999/1000000)⟩, ⟨578, true, (153641/1000000)⟩, ⟨457, true, (100397/1000000)⟩, ⟨357, true, (72393/500000)⟩, ⟨148, true, (236877/1000000)⟩, ⟨248, true, (19331/125000)⟩, ⟨389, true, (145777/1000000)⟩, ⟨358, true, (124557/1000000)⟩, ⟨38, true, (56473/500000)⟩, ⟨36, true, (59127/500000)⟩, ⟨28, true, (26419/200000)⟩, ⟨569, true, (60939/200000)⟩, ⟨156, true, (184389/500000)⟩, ⟨145, true, (70997/200000)⟩, ⟨139, true, (50271/125000)⟩, ⟨359, true, (446007/1000000)⟩, ⟨135, true, (348907/500000)⟩, ⟨247, true, (162331/500000)⟩, ⟨245, true, (370117/1000000)⟩, ⟨237, true, (330909/1000000)⟩, ⟨235, true, (190113/500000)⟩, ⟨568, false, (106717/250000)⟩, ⟨56, true, (356627/1000000)⟩, ⟨48, true, (82017/250000)⟩, ⟨25, true, (1869/4000)⟩, ⟨347, true, (163823/1000000)⟩, ⟨678, true, (159231/1000000)⟩, ⟨178, true, (297259/1000000)⟩, ⟨367, true, (2739/25000)⟩, ⟨137, true, (460063/1000000)⟩, ⟨67, true, (170627/1000000)⟩, ⟨37, true, (104219/250000)⟩, ⟨27, true, (9/32)⟩, ⟨467, true, (69331/500000)⟩, ⟨368, true, (98219/1000000)⟩, ⟨236, true, (128349/1000000)⟩, ⟨56, false, (69639/125000)⟩, ⟨678, false, (271171/1000000)⟩, ⟨478, true, (34997/250000)⟩, ⟨568, true, (226383/1000000)⟩, ⟨179, true, (62661/500000)⟩, ⟨169, true, (27021/125000)⟩, ⟨135, false, (872601/1000000)⟩, ⟨59, true, (137381/1000000)⟩, ⟨359, false, (362839/500000)⟩, ⟨125, true, (119351/250000)⟩, ⟨89, true, (462751/1000000)⟩, ⟨37, false, (627687/1000000)⟩, ⟨159, false, (249/1000)⟩, ⟨23, false, (249/1000)⟩, ⟨589, false, (44601930313/63001000000)⟩, ⟨158, false, (2908323117/3465055000)⟩, ⟨459, false, (1329069793/2761000000)⟩, ⟨145, false, (31657/55000)⟩, ⟨289, false, (220/251)⟩, ⟨129, false, (65273183/125500000)⟩, ⟨125, false, (26215380153/31500500000)⟩, ⟨249, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨45, false, (69/100)⟩, ⟨35, false, (220/251)⟩, ⟨29, false, (7141630101/13750000000)⟩, ⟨25, false, (69/100)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (23343/55000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked64 : references state63 [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 12, 13, 14, 15, 16, 17, 19, 20, 21, 22, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 37, 39, 40, 41, 43, 44, 45, 46, 48, 50, 51, 54, 56, 57, 59, 60, 62, 63, 67, 71, 72, 75, 76, 88, 89, 90, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129] = some kept64 := by decide +kernel

def steps64 : List Step := [⟨.polynomial 26, [91, 77, 55, 11, 52, 47, 59], ⟨47, true, (36791/200000)⟩⟩, ⟨.polynomial 28, [26, 78, 76, 35, 24, 12, 54], ⟨147, true, (166063/1000000)⟩⟩, ⟨.polynomial 116, [83, 85, 16, 39, 90, 44, 48], ⟨234, true, (141931/1000000)⟩⟩, ⟨.polynomial 104, [99, 51, 32, 92, 36, 46, 73], ⟨268, true, (116723/1000000)⟩⟩, ⟨.polynomial 35, [13, 54, 26, 83, 86, 24, 55], ⟨469, true, (54559/250000)⟩⟩, ⟨.polynomial 38, [32, 54, 59, 82, 92, 78, 67], ⟨279, true, (113149/500000)⟩⟩, ⟨.polynomial 39, [15, 55, 31, 83, 88, 79, 68], ⟨379, true, (20963/100000)⟩⟩, ⟨.polynomial 105, [65, 40, 77], ⟨235, false, (131649/200000)⟩⟩]
def state64 : List Endpoint := [⟨235, false, (131649/200000)⟩, ⟨379, true, (20963/100000)⟩, ⟨279, true, (113149/500000)⟩, ⟨469, true, (54559/250000)⟩, ⟨268, true, (116723/1000000)⟩, ⟨234, true, (141931/1000000)⟩, ⟨147, true, (166063/1000000)⟩, ⟨47, true, (36791/200000)⟩] ++ kept64
theorem checked64 : replayWithCorners facts clauses kept64 steps64 = some state64 := by
  decide +kernel

def steps65 : List Step := [⟨.polynomial 41, [26, 101, 9], ⟨34, true, (325883/1000000)⟩⟩, ⟨.polynomial 43, [27, 13, 88], ⟨39, true, (87707/200000)⟩⟩, ⟨.polynomial 44, [9, 102, 21], ⟨45, true, (47169/125000)⟩⟩, ⟨.polynomial 47, [100, 15, 16], ⟨89, true, (3749/8000)⟩⟩, ⟨.polynomial 48, [56, 97, 14], ⟨235, true, (9547/25000)⟩⟩, ⟨.polynomial 51, [97, 19, 89], ⟨125, true, (243881/500000)⟩⟩, ⟨.polynomial 52, [98, 8, 87], ⟨259, true, (206149/500000)⟩⟩, ⟨.polynomial 118, [27, 53, 91], ⟨135, true, (697849/1000000)⟩⟩]
def state65 : List Endpoint := [⟨135, true, (697849/1000000)⟩, ⟨259, true, (206149/500000)⟩, ⟨125, true, (243881/500000)⟩, ⟨235, true, (9547/25000)⟩, ⟨89, true, (3749/8000)⟩, ⟨45, true, (47169/125000)⟩, ⟨39, true, (87707/200000)⟩, ⟨34, true, (325883/1000000)⟩] ++ state64
theorem checked65 : replayWithCorners facts clauses state64 steps65 = some state65 := by
  decide +kernel

def steps66 : List Step := [⟨.polynomial 106, [67, 40, 73], ⟨139, false, (337797/500000)⟩⟩, ⟨.polynomial 106, [68, 40, 74], ⟨359, false, (719433/1000000)⟩⟩, ⟨.polynomial 55, [29, 16, 94], ⟨145, true, (17973/50000)⟩⟩, ⟨.polynomial 107, [30, 96, 92], ⟨459, true, (286397/1000000)⟩⟩, ⟨.polynomial 93, [96, 30, 56], ⟨158, true, (5439/10000)⟩⟩, ⟨.polynomial 108, [41, 66], ⟨59, true, (69381/500000)⟩⟩, ⟨.polynomial 119, [49, 14], ⟨345, true, (65983/500000)⟩⟩, ⟨.polynomial 95, [20], ⟨123, true, (141931/1000000)⟩⟩]
def state66 : List Endpoint := [⟨123, true, (141931/1000000)⟩, ⟨345, true, (65983/500000)⟩, ⟨59, true, (69381/500000)⟩, ⟨158, true, (5439/10000)⟩, ⟨459, true, (286397/1000000)⟩, ⟨145, true, (17973/50000)⟩, ⟨359, false, (719433/1000000)⟩, ⟨139, false, (337797/500000)⟩] ++ state65
theorem checked66 : replayWithCorners facts clauses state65 steps66 = some state66 := by
  decide +kernel

def steps67 : List Step := [⟨.polynomial 59, [32], ⟨13, true, (110687/1000000)⟩⟩, ⟨.polynomial 60, [6], ⟨134, false, (32027/50000)⟩⟩, ⟨.polynomial 61, [3], ⟨135, false, (434017/500000)⟩⟩, ⟨.polynomial 61, [11], ⟨345, false, (302151/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 0,8, true⟩, [100, 112, 120, 69, 47, 96], ⟨78, false, (311209/500000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 3,5, false⟩, [101, 113, 121, 70, 123, 16], ⟨357, true, (145009/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 4,5, false⟩, [102, 114, 122, 71, 19, 57], ⟨457, true, (20149/200000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [101, 33, 62, 49, 121, 54, 106], ⟨169, true, (218793/1000000)⟩⟩]
def state67 : List Endpoint := [⟨169, true, (218793/1000000)⟩, ⟨457, true, (20149/200000)⟩, ⟨357, true, (145009/1000000)⟩, ⟨78, false, (311209/500000)⟩, ⟨345, false, (302151/1000000)⟩, ⟨135, false, (434017/500000)⟩, ⟨134, false, (32027/50000)⟩, ⟨13, true, (110687/1000000)⟩] ++ state66
theorem checked67 : replayWithCorners facts clauses state66 steps67 = some state67 := by
  decide +kernel

def steps68 : List Step := [⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [102, 2, 124, 72, 122, 55, 107], ⟨179, true, (31451/250000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 4,8, true⟩, [89, 70, 72, 51, 65, 114, 80], ⟨468, true, (71441/500000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 5,8, true⟩, [90, 71, 73, 52, 125, 50, 44], ⟨568, true, (22943/100000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 4,8, true⟩, [80, 109, 74, 127, 67, 113, 1], ⟨478, true, (140567/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 5,8, true⟩, [81, 110, 75, 128, 127, 1], ⟨578, true, (3083/20000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 6,8, true⟩, [82, 111, 76, 129, 126, 67], ⟨678, false, (67207/250000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 0,3, false⟩, [106, 3, 127, 69, 132, 55], ⟨36, true, (119591/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 0,5, false⟩, [107, 4, 128, 70, 107], ⟨56, false, (110813/200000)⟩⟩]
def state68 : List Endpoint := [⟨56, false, (110813/200000)⟩, ⟨36, true, (119591/1000000)⟩, ⟨678, false, (67207/250000)⟩, ⟨578, true, (3083/20000)⟩, ⟨478, true, (140567/1000000)⟩, ⟨568, true, (22943/100000)⟩, ⟨468, true, (71441/500000)⟩, ⟨179, true, (31451/250000)⟩] ++ state67
theorem checked68 : replayWithCorners facts clauses state67 steps68 = some state68 := by
  decide +kernel

def kept69 : List Endpoint := [⟨56, false, (110813/200000)⟩, ⟨36, true, (119591/1000000)⟩, ⟨678, false, (67207/250000)⟩, ⟨578, true, (3083/20000)⟩, ⟨478, true, (140567/1000000)⟩, ⟨568, true, (22943/100000)⟩, ⟨468, true, (71441/500000)⟩, ⟨179, true, (31451/250000)⟩, ⟨169, true, (218793/1000000)⟩, ⟨457, true, (20149/200000)⟩, ⟨357, true, (145009/1000000)⟩, ⟨78, false, (311209/500000)⟩, ⟨345, false, (302151/1000000)⟩, ⟨135, false, (434017/500000)⟩, ⟨134, false, (32027/50000)⟩, ⟨13, true, (110687/1000000)⟩, ⟨123, true, (141931/1000000)⟩, ⟨345, true, (65983/500000)⟩, ⟨59, true, (69381/500000)⟩, ⟨158, true, (5439/10000)⟩, ⟨459, true, (286397/1000000)⟩, ⟨359, false, (719433/1000000)⟩, ⟨139, false, (337797/500000)⟩, ⟨135, true, (697849/1000000)⟩, ⟨259, true, (206149/500000)⟩, ⟨125, true, (243881/500000)⟩, ⟨89, true, (3749/8000)⟩, ⟨39, true, (87707/200000)⟩, ⟨34, true, (325883/1000000)⟩, ⟨235, false, (131649/200000)⟩, ⟨379, true, (20963/100000)⟩, ⟨469, true, (54559/250000)⟩, ⟨268, true, (116723/1000000)⟩, ⟨234, true, (141931/1000000)⟩, ⟨147, true, (166063/1000000)⟩, ⟨47, true, (36791/200000)⟩, ⟨146, true, (28447/250000)⟩, ⟨346, true, (114629/1000000)⟩, ⟨356, true, (160531/1000000)⟩, ⟨269, true, (69211/500000)⟩, ⟨69, true, (227281/1000000)⟩, ⟨689, true, (18543/125000)⟩, ⟨189, true, (32909/125000)⟩, ⟨15, true, (110687/1000000)⟩, ⟨148, true, (236877/1000000)⟩, ⟨389, true, (145777/1000000)⟩, ⟨358, true, (124557/1000000)⟩, ⟨38, true, (56473/500000)⟩, ⟨156, true, (184389/500000)⟩, ⟨139, true, (50271/125000)⟩, ⟨247, true, (162331/500000)⟩, ⟨245, true, (370117/1000000)⟩, ⟨237, true, (330909/1000000)⟩, ⟨56, true, (356627/1000000)⟩, ⟨25, true, (1869/4000)⟩, ⟨678, true, (159231/1000000)⟩, ⟨137, true, (460063/1000000)⟩, ⟨67, true, (170627/1000000)⟩, ⟨37, false, (627687/1000000)⟩, ⟨159, false, (249/1000)⟩, ⟨23, false, (249/1000)⟩, ⟨589, false, (44601930313/63001000000)⟩, ⟨158, false, (2908323117/3465055000)⟩, ⟨459, false, (1329069793/2761000000)⟩, ⟨145, false, (31657/55000)⟩, ⟨289, false, (220/251)⟩, ⟨129, false, (65273183/125500000)⟩, ⟨125, false, (26215380153/31500500000)⟩, ⟨249, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨45, false, (69/100)⟩, ⟨35, false, (220/251)⟩, ⟨29, false, (7141630101/13750000000)⟩, ⟨25, false, (69/100)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (23343/55000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked69 : references state68 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 22, 23, 24, 25, 26, 28, 30, 31, 32, 33, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 47, 48, 53, 55, 56, 57, 61, 63, 66, 67, 68, 71, 73, 75, 78, 79, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134, 135, 136] = some kept69 := by decide +kernel

def steps69 : List Step := [⟨.barycentric ⟨(0,8,5), 6, 3,5, true⟩, [70, 5, 91, 53, 72, 46], ⟨356, false, (94047/250000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 2,3, false⟩, [12, 56, 92, 58, 99, 53, 91], ⟨236, true, (128547/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 0,1, true⟩, [31, 40, 89, 0, 99, 17, 45], ⟨16, true, (12369/125000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 6, 4,5, false⟩, [72, 84, 42, 1, 54, 20, 23], ⟨456, true, (187743/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 3,8, false⟩, [72, 35, 43, 92, 94, 87, 49], ⟨368, true, (98599/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 6, 4,7, false⟩, [70, 46, 44, 37, 55, 9, 84], ⟨467, true, (3493/25000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 7,9, false⟩, [20, 42, 88, 43, 36, 85, 13], ⟨679, true, (119589/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 5,1, true⟩, [20, 55, 89, 45, 20], ⟨156, false, (614503/1000000)⟩⟩]
def state69 : List Endpoint := [⟨156, false, (614503/1000000)⟩, ⟨679, true, (119589/1000000)⟩, ⟨467, true, (3493/25000)⟩, ⟨368, true, (98599/1000000)⟩, ⟨456, true, (187743/1000000)⟩, ⟨16, true, (12369/125000)⟩, ⟨236, true, (128547/1000000)⟩, ⟨356, false, (94047/250000)⟩] ++ kept69
theorem checked69 : replayWithCorners facts clauses kept69 steps69 = some state69 := by
  decide +kernel

def steps70 : List Step := [⟨.barycentric ⟨(3,5,1), 7, 0,2, false⟩, [21, 86, 64, 18, 106, 62, 105], ⟨27, true, (145677/500000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 0,3, false⟩, [72, 84, 88, 18, 37, 105, 36], ⟨37, true, (210289/500000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 0,6, false⟩, [73, 85, 89, 19, 105, 63, 50], ⟨67, true, (34407/200000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 3,1, true⟩, [74, 86, 90, 20, 95, 34, 60], ⟨137, true, (463591/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 3,6, true⟩, [75, 87, 91, 21, 49, 50, 93], ⟨367, true, (4409/40000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 1,6, false⟩, [76, 88, 92, 22, 49, 61, 21], ⟨167, true, (185027/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 1,8, false⟩, [77, 89, 93, 23, 58, 33, 56], ⟨178, true, (301717/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 6,8, false⟩, [78, 90, 94, 24, 21, 20, 56], ⟨678, true, (32149/200000)⟩⟩]
def state70 : List Endpoint := [⟨678, true, (32149/200000)⟩, ⟨178, true, (301717/1000000)⟩, ⟨167, true, (185027/1000000)⟩, ⟨367, true, (4409/40000)⟩, ⟨137, true, (463591/1000000)⟩, ⟨67, true, (34407/200000)⟩, ⟨37, true, (210289/500000)⟩, ⟨27, true, (145677/500000)⟩] ++ state69
theorem checked70 : replayWithCorners facts clauses state69 steps70 = some state70 := by
  decide +kernel

def steps71 : List Step := [⟨.barycentric ⟨(5,1,6), 7, 3,4, false⟩, [8, 2, 92, 94, 33, 100, 53], ⟨347, true, (166733/1000000)⟩⟩, ⟨.polynomial 109, [66, 31], ⟨149, true, (218097/1000000)⟩⟩, ⟨.polynomial 64, [9, 112, 104], ⟨25, true, (238677/500000)⟩⟩, ⟨.polynomial 120, [20, 59, 100], ⟨39, true, (6873/15625)⟩⟩, ⟨.polynomial 96, [55, 114, 29], ⟨45, true, (3777/10000)⟩⟩, ⟨.polynomial 65, [116, 112, 27], ⟨48, true, (164441/500000)⟩⟩, ⟨.polynomial 66, [116, 11, 98], ⟨56, true, (71607/200000)⟩⟩, ⟨.polynomial 67, [21, 110, 61], ⟨235, true, (191039/500000)⟩⟩]
def state71 : List Endpoint := [⟨235, true, (191039/500000)⟩, ⟨56, true, (71607/200000)⟩, ⟨48, true, (164441/500000)⟩, ⟨45, true, (3777/10000)⟩, ⟨39, true, (6873/15625)⟩, ⟨25, true, (238677/500000)⟩, ⟨149, true, (218097/1000000)⟩, ⟨347, true, (166733/1000000)⟩] ++ state70
theorem checked71 : replayWithCorners facts clauses state70 steps71 = some state71 := by
  decide +kernel

def kept72 : List Endpoint := [⟨235, true, (191039/500000)⟩, ⟨56, true, (71607/200000)⟩, ⟨48, true, (164441/500000)⟩, ⟨45, true, (3777/10000)⟩, ⟨39, true, (6873/15625)⟩, ⟨25, true, (238677/500000)⟩, ⟨149, true, (218097/1000000)⟩, ⟨347, true, (166733/1000000)⟩, ⟨678, true, (32149/200000)⟩, ⟨178, true, (301717/1000000)⟩, ⟨167, true, (185027/1000000)⟩, ⟨367, true, (4409/40000)⟩, ⟨137, true, (463591/1000000)⟩, ⟨37, true, (210289/500000)⟩, ⟨27, true, (145677/500000)⟩, ⟨679, true, (119589/1000000)⟩, ⟨467, true, (3493/25000)⟩, ⟨368, true, (98599/1000000)⟩, ⟨456, true, (187743/1000000)⟩, ⟨16, true, (12369/125000)⟩, ⟨236, true, (128547/1000000)⟩, ⟨356, false, (94047/250000)⟩, ⟨56, false, (110813/200000)⟩, ⟨678, false, (67207/250000)⟩, ⟨578, true, (3083/20000)⟩, ⟨478, true, (140567/1000000)⟩, ⟨568, true, (22943/100000)⟩, ⟨179, true, (31451/250000)⟩, ⟨169, true, (218793/1000000)⟩, ⟨457, true, (20149/200000)⟩, ⟨357, true, (145009/1000000)⟩, ⟨78, false, (311209/500000)⟩, ⟨345, false, (302151/1000000)⟩, ⟨135, false, (434017/500000)⟩, ⟨134, false, (32027/50000)⟩, ⟨13, true, (110687/1000000)⟩, ⟨123, true, (141931/1000000)⟩, ⟨345, true, (65983/500000)⟩, ⟨59, true, (69381/500000)⟩, ⟨359, false, (719433/1000000)⟩, ⟨139, false, (337797/500000)⟩, ⟨259, true, (206149/500000)⟩, ⟨125, true, (243881/500000)⟩, ⟨89, true, (3749/8000)⟩, ⟨235, false, (131649/200000)⟩, ⟨379, true, (20963/100000)⟩, ⟨234, true, (141931/1000000)⟩, ⟨147, true, (166063/1000000)⟩, ⟨358, true, (124557/1000000)⟩, ⟨38, true, (56473/500000)⟩, ⟨37, false, (627687/1000000)⟩, ⟨159, false, (249/1000)⟩, ⟨23, false, (249/1000)⟩, ⟨589, false, (44601930313/63001000000)⟩, ⟨158, false, (2908323117/3465055000)⟩, ⟨459, false, (1329069793/2761000000)⟩, ⟨145, false, (31657/55000)⟩, ⟨289, false, (220/251)⟩, ⟨129, false, (65273183/125500000)⟩, ⟨125, false, (26215380153/31500500000)⟩, ⟨249, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨45, false, (69/100)⟩, ⟨35, false, (220/251)⟩, ⟨29, false, (7141630101/13750000000)⟩, ⟨25, false, (69/100)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (23343/55000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked72 : references state71 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15, 17, 18, 19, 20, 21, 22, 23, 24, 26, 27, 28, 29, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 45, 46, 48, 49, 50, 53, 54, 57, 58, 70, 71, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122] = some kept72 := by decide +kernel

def steps72 : List Step := [⟨.polynomial 68, [20, 77, 11], ⟨237, true, (82943/250000)⟩⟩, ⟨.polynomial 69, [81, 80, 19], ⟨245, true, (373743/1000000)⟩⟩, ⟨.polynomial 70, [82, 79, 18], ⟨247, true, (8143/25000)⟩⟩, ⟨.polynomial 117, [33, 15, 73], ⟨135, true, (877/1250)⟩⟩, ⟨.polynomial 73, [34, 49, 71], ⟨359, true, (447639/1000000)⟩⟩, ⟨.polynomial 74, [79, 78, 33], ⟨139, true, (404793/1000000)⟩⟩, ⟨.polynomial 97, [35, 53, 76], ⟨145, true, (5622/15625)⟩⟩, ⟨.polynomial 75, [77, 75, 17], ⟨156, true, (371027/1000000)⟩⟩]
def state72 : List Endpoint := [⟨156, true, (371027/1000000)⟩, ⟨145, true, (5622/15625)⟩, ⟨139, true, (404793/1000000)⟩, ⟨359, true, (447639/1000000)⟩, ⟨135, true, (877/1250)⟩, ⟨247, true, (8143/25000)⟩, ⟨245, true, (373743/1000000)⟩, ⟨237, true, (82943/250000)⟩] ++ kept72
theorem checked72 : replayWithCorners facts clauses kept72 steps72 = some state72 := by
  decide +kernel

def steps73 : List Step := [⟨.polynomial 98, [78, 32, 17], ⟨158, true, (548867/1000000)⟩⟩, ⟨.polynomial 76, [77, 76, 24], ⟨569, true, (305589/1000000)⟩⟩, ⟨.polynomial 1, [100, 95, 15, 59, 74], ⟨28, true, (33787/250000)⟩⟩, ⟨.polynomial 2, [99, 94, 60, 12, 73], ⟨36, true, (119773/1000000)⟩⟩, ⟨.polynomial 4, [102, 60, 100, 94, 56], ⟨38, true, (115649/1000000)⟩⟩, ⟨.polynomial 5, [49, 61, 95, 9, 57], ⟨138, true, (62991/500000)⟩⟩, ⟨.polynomial 78, [51, 0, 89, 10, 48], ⟨358, true, (6391/50000)⟩⟩, ⟨.polynomial 79, [0, 88, 10, 32, 36], ⟨389, true, (5957/40000)⟩⟩]
def state73 : List Endpoint := [⟨389, true, (5957/40000)⟩, ⟨358, true, (6391/50000)⟩, ⟨138, true, (62991/500000)⟩, ⟨38, true, (115649/1000000)⟩, ⟨36, true, (119773/1000000)⟩, ⟨28, true, (33787/250000)⟩, ⟨569, true, (305589/1000000)⟩, ⟨158, true, (548867/1000000)⟩] ++ state72
theorem checked73 : replayWithCorners facts clauses state72 steps73 = some state73 := by
  decide +kernel

def steps74 : List Step := [⟨.polynomial 80, [62, 88, 14, 91, 48], ⟨248, true, (496/3125)⟩⟩, ⟨.polynomial 81, [93, 89, 92, 10, 49], ⟨148, true, (241379/1000000)⟩⟩, ⟨.polynomial 6, [106, 96, 104, 18, 84], ⟨357, true, (36259/250000)⟩⟩, ⟨.polynomial 99, [22, 97, 105, 17, 85], ⟨457, true, (101281/1000000)⟩⟩, ⟨.polynomial 100, [106, 46, 105, 88, 42], ⟨578, true, (77499/500000)⟩⟩, ⟨.polynomial 111, [17, 93, 6, 14, 75], ⟨345, true, (132533/1000000)⟩⟩, ⟨.polynomial 112, [111, 28, 106, 103, 80], ⟨14, true, (14361/125000)⟩⟩, ⟨.polynomial 13, [58, 92, 107, 19, 63], ⟨15, true, (13977/125000)⟩⟩]
def state74 : List Endpoint := [⟨15, true, (13977/125000)⟩, ⟨14, true, (14361/125000)⟩, ⟨345, true, (132533/1000000)⟩, ⟨578, true, (77499/500000)⟩, ⟨457, true, (101281/1000000)⟩, ⟨357, true, (36259/250000)⟩, ⟨148, true, (241379/1000000)⟩, ⟨248, true, (496/3125)⟩] ++ state73
theorem checked74 : replayWithCorners facts clauses state73 steps74 = some state74 := by
  decide +kernel

def steps75 : List Step := [⟨.polynomial 101, [10, 93, 18, 15, 57], ⟨189, true, (67363/250000)⟩⟩, ⟨.polynomial 84, [61, 111, 37, 30, 24, 1, 89], ⟨127, true, (38733/125000)⟩⟩, ⟨.polynomial 102, [43, 64, 10, 27, 99, 111, 90], ⟨689, true, (150079/1000000)⟩⟩, ⟨.polynomial 17, [96, 15, 21, 28, 22, 46, 60], ⟨69, true, (28853/125000)⟩⟩, ⟨.polynomial 113, [107, 71, 18, 17, 69, 111, 90], ⟨269, true, (140589/1000000)⟩⟩, ⟨.polynomial 115, [97, 16, 40, 114, 10, 112, 60], ⟨356, true, (40463/250000)⟩⟩, ⟨.polynomial 88, [33, 47, 102, 18, 32, 0, 92], ⟨346, true, (115927/1000000)⟩⟩, ⟨.polynomial 114, [8, 42, 50, 38, 118, 43, 81], ⟨146, true, (57573/500000)⟩⟩]
def state75 : List Endpoint := [⟨146, true, (57573/500000)⟩, ⟨346, true, (115927/1000000)⟩, ⟨356, true, (40463/250000)⟩, ⟨269, true, (140589/1000000)⟩, ⟨69, true, (28853/125000)⟩, ⟨689, true, (150079/1000000)⟩, ⟨127, true, (38733/125000)⟩, ⟨189, true, (67363/250000)⟩] ++ state74
theorem checked75 : replayWithCorners facts clauses state74 steps75 = some state75 := by
  decide +kernel

def steps76 : List Step := [⟨.polynomial 121, [33, 77, 100, 36, 118, 105, 71], ⟨67, true, (21651/125000)⟩⟩, ⟨.polynomial 26, [118, 104, 76, 13, 71, 58, 86], ⟨47, true, (1161/6250)⟩⟩, ⟨.polynomial 28, [30, 105, 103, 41, 28, 14, 73], ⟨147, true, (84617/500000)⟩⟩, ⟨.polynomial 116, [110, 112, 18, 46, 117, 51, 58], ⟨234, true, (145587/1000000)⟩⟩, ⟨.polynomial 122, [126, 44, 35, 119, 50, 53, 86], ⟨268, true, (118739/1000000)⟩⟩, ⟨.polynomial 35, [15, 65, 30, 110, 113, 27, 70], ⟨469, true, (22137/100000)⟩⟩, ⟨.polynomial 38, [36, 65, 80, 109, 119, 105, 94], ⟨279, true, (114537/500000)⟩⟩, ⟨.polynomial 39, [17, 66, 35, 110, 115, 106, 95], ⟨379, true, (26363/125000)⟩⟩]
def state76 : List Endpoint := [⟨379, true, (26363/125000)⟩, ⟨279, true, (114537/500000)⟩, ⟨469, true, (22137/100000)⟩, ⟨268, true, (118739/1000000)⟩, ⟨234, true, (145587/1000000)⟩, ⟨147, true, (84617/500000)⟩, ⟨47, true, (1161/6250)⟩, ⟨67, true, (21651/125000)⟩] ++ state75
theorem checked76 : replayWithCorners facts clauses state75 steps76 = some state76 := by
  decide +kernel

def kept77 : List Endpoint := [⟨379, true, (26363/125000)⟩, ⟨279, true, (114537/500000)⟩, ⟨469, true, (22137/100000)⟩, ⟨268, true, (118739/1000000)⟩, ⟨234, true, (145587/1000000)⟩, ⟨147, true, (84617/500000)⟩, ⟨47, true, (1161/6250)⟩, ⟨67, true, (21651/125000)⟩, ⟨146, true, (57573/500000)⟩, ⟨346, true, (115927/1000000)⟩, ⟨356, true, (40463/250000)⟩, ⟨269, true, (140589/1000000)⟩, ⟨69, true, (28853/125000)⟩, ⟨689, true, (150079/1000000)⟩, ⟨127, true, (38733/125000)⟩, ⟨189, true, (67363/250000)⟩, ⟨15, true, (13977/125000)⟩, ⟨578, true, (77499/500000)⟩, ⟨457, true, (101281/1000000)⟩, ⟨357, true, (36259/250000)⟩, ⟨148, true, (241379/1000000)⟩, ⟨389, true, (5957/40000)⟩, ⟨358, true, (6391/50000)⟩, ⟨38, true, (115649/1000000)⟩, ⟨36, true, (119773/1000000)⟩, ⟨28, true, (33787/250000)⟩, ⟨569, true, (305589/1000000)⟩, ⟨156, true, (371027/1000000)⟩, ⟨139, true, (404793/1000000)⟩, ⟨359, true, (447639/1000000)⟩, ⟨247, true, (8143/25000)⟩, ⟨245, true, (373743/1000000)⟩, ⟨237, true, (82943/250000)⟩, ⟨48, true, (164441/500000)⟩, ⟨25, true, (238677/500000)⟩, ⟨678, true, (32149/200000)⟩, ⟨178, true, (301717/1000000)⟩, ⟨367, true, (4409/40000)⟩, ⟨137, true, (463591/1000000)⟩, ⟨37, true, (210289/500000)⟩, ⟨27, true, (145677/500000)⟩, ⟨236, true, (128547/1000000)⟩, ⟨56, false, (110813/200000)⟩, ⟨478, true, (140567/1000000)⟩, ⟨135, false, (434017/500000)⟩, ⟨37, false, (627687/1000000)⟩, ⟨159, false, (249/1000)⟩, ⟨23, false, (249/1000)⟩, ⟨459, false, (1329069793/2761000000)⟩, ⟨145, false, (31657/55000)⟩, ⟨289, false, (220/251)⟩, ⟨129, false, (65273183/125500000)⟩, ⟨125, false, (26215380153/31500500000)⟩, ⟨249, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨45, false, (69/100)⟩, ⟨35, false, (220/251)⟩, ⟨29, false, (7141630101/13750000000)⟩, ⟨25, false, (69/100)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (23343/55000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked77 : references state76 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 19, 20, 21, 22, 24, 25, 27, 28, 29, 30, 32, 34, 35, 37, 38, 39, 42, 45, 48, 49, 51, 52, 53, 54, 60, 62, 65, 73, 90, 91, 92, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130] = some kept77 := by decide +kernel

def steps77 : List Step := [⟨.polynomial 105, [47, 34, 57], ⟨235, false, (648141/1000000)⟩⟩, ⟨.polynomial 41, [25, 81, 10], ⟨34, true, (3287/10000)⟩⟩, ⟨.polynomial 43, [26, 14, 68], ⟨39, true, (443597/1000000)⟩⟩, ⟨.polynomial 44, [9, 82, 21], ⟨45, true, (380041/1000000)⟩⟩, ⟨.polynomial 45, [83, 11, 65], ⟨56, true, (44901/125000)⟩⟩, ⟨.polynomial 123, [0, 60, 81], ⟨568, false, (424287/1000000)⟩⟩, ⟨.polynomial 47, [82, 18, 19], ⟨89, true, (473903/1000000)⟩⟩, ⟨.polynomial 48, [48, 79, 17], ⟨235, true, (383399/1000000)⟩⟩]
def state77 : List Endpoint := [⟨235, true, (383399/1000000)⟩, ⟨89, true, (473903/1000000)⟩, ⟨568, false, (424287/1000000)⟩, ⟨56, true, (44901/125000)⟩, ⟨45, true, (380041/1000000)⟩, ⟨39, true, (443597/1000000)⟩, ⟨34, true, (3287/10000)⟩, ⟨235, false, (648141/1000000)⟩] ++ kept77
theorem checked77 : replayWithCorners facts clauses kept77 steps77 = some state77 := by
  decide +kernel

def steps78 : List Step := [⟨.polynomial 51, [79, 22, 71], ⟨125, true, (61983/125000)⟩⟩, ⟨.polynomial 52, [80, 10, 69], ⟨259, true, (207537/500000)⟩⟩, ⟨.polynomial 118, [29, 48, 73], ⟨135, true, (701627/1000000)⟩⟩, ⟨.polynomial 106, [55, 40, 57], ⟨139, false, (133879/200000)⟩⟩, ⟨.polynomial 106, [56, 40, 58], ⟨359, false, (712241/1000000)⟩⟩, ⟨.polynomial 55, [31, 18, 76], ⟨145, true, (72703/200000)⟩⟩, ⟨.polynomial 107, [32, 78, 74], ⟨459, true, (287281/1000000)⟩⟩, ⟨.polynomial 93, [78, 32, 51], ⟨158, true, (109943/200000)⟩⟩]
def state78 : List Endpoint := [⟨158, true, (109943/200000)⟩, ⟨459, true, (287281/1000000)⟩, ⟨145, true, (72703/200000)⟩, ⟨359, false, (712241/1000000)⟩, ⟨139, false, (133879/200000)⟩, ⟨135, true, (701627/1000000)⟩, ⟨259, true, (207537/500000)⟩, ⟨125, true, (61983/125000)⟩] ++ state77
theorem checked78 : replayWithCorners facts clauses state77 steps78 = some state78 := by
  decide +kernel

def steps79 : List Step := [⟨.polynomial 108, [42, 58], ⟨59, true, (140079/1000000)⟩⟩, ⟨.polynomial 119, [48, 16], ⟨345, true, (136951/1000000)⟩⟩, ⟨.polynomial 95, [22], ⟨123, true, (145587/1000000)⟩⟩, ⟨.polynomial 59, [35], ⟨13, true, (13977/125000)⟩⟩, ⟨.polynomial 60, [6], ⟨134, false, (127297/200000)⟩⟩, ⟨.polynomial 61, [3], ⟨135, false, (863049/1000000)⟩⟩, ⟨.polynomial 61, [11], ⟨345, false, (298373/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 0,8, true⟩, [82, 94, 102, 63, 48, 78], ⟨78, false, (622007/1000000)⟩⟩]
def state79 : List Endpoint := [⟨78, false, (622007/1000000)⟩, ⟨345, false, (298373/1000000)⟩, ⟨135, false, (863049/1000000)⟩, ⟨134, false, (127297/200000)⟩, ⟨13, true, (13977/125000)⟩, ⟨123, true, (145587/1000000)⟩, ⟨345, true, (136951/1000000)⟩, ⟨59, true, (140079/1000000)⟩] ++ state78
theorem checked79 : replayWithCorners facts clauses state78 steps79 = some state79 := by
  decide +kernel

def steps80 : List Step := [⟨.barycentric ⟨(0,2,5), 7, 3,5, false⟩, [83, 95, 103, 64, 105, 16], ⟨357, true, (72607/500000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 4,5, false⟩, [84, 96, 104, 65, 21, 56], ⟨457, true, (25399/250000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [83, 36, 21, 50, 103, 54, 88], ⟨169, true, (11039/50000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [84, 2, 106, 66, 104, 55, 89], ⟨179, true, (63041/500000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 4,8, true⟩, [73, 65, 35, 52, 61, 96, 71], ⟨468, true, (71749/500000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 5,8, true⟩, [74, 66, 36, 53, 107, 51, 46], ⟨568, true, (23243/100000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 4,8, true⟩, [72, 91, 37, 109, 63, 95, 1], ⟨478, true, (35267/250000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 5,8, true⟩, [73, 92, 38, 110, 109, 1], ⟨578, true, (155501/1000000)⟩⟩]
def state80 : List Endpoint := [⟨578, true, (155501/1000000)⟩, ⟨478, true, (35267/250000)⟩, ⟨568, true, (23243/100000)⟩, ⟨468, true, (71749/500000)⟩, ⟨179, true, (63041/500000)⟩, ⟨169, true, (11039/50000)⟩, ⟨457, true, (25399/250000)⟩, ⟨357, true, (72607/500000)⟩] ++ state79
theorem checked80 : replayWithCorners facts clauses state79 steps80 = some state80 := by
  decide +kernel

def steps81 : List Step := [⟨.barycentric ⟨(0,6,5), 7, 6,8, true⟩, [74, 93, 39, 111, 108, 26], ⟨678, false, (66561/250000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 0,3, false⟩, [88, 3, 109, 28, 114, 56], ⟨36, true, (15129/125000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 0,5, false⟩, [89, 4, 110, 29, 89], ⟨56, false, (110213/200000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 3,5, true⟩, [90, 5, 111, 30, 92, 57], ⟨356, false, (371903/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 2,3, false⟩, [12, 71, 112, 43, 119, 68, 111], ⟨236, true, (1287/10000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 0,1, true⟩, [36, 47, 109, 0, 119, 17, 53], ⟨16, true, (24859/250000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 6, 4,5, false⟩, [92, 104, 49, 1, 69, 20, 23], ⟨456, true, (19189/100000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 3,8, false⟩, [92, 41, 50, 112, 114, 107, 60], ⟨368, true, (98933/1000000)⟩⟩]
def state81 : List Endpoint := [⟨368, true, (98933/1000000)⟩, ⟨456, true, (19189/100000)⟩, ⟨16, true, (24859/250000)⟩, ⟨236, true, (1287/10000)⟩, ⟨356, false, (371903/1000000)⟩, ⟨56, false, (110213/200000)⟩, ⟨36, true, (15129/125000)⟩, ⟨678, false, (66561/250000)⟩] ++ state80
theorem checked81 : replayWithCorners facts clauses state80 steps81 = some state81 := by
  decide +kernel

def steps82 : List Step := [⟨.barycentric ⟨(2,5,1), 7, 3,4, false⟩, [92, 103, 54, 111, 44, 22, 109], ⟨347, true, (4251/25000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 6, 4,7, false⟩, [91, 54, 52, 44, 71, 10, 105], ⟨467, true, (140557/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 7,9, false⟩, [21, 50, 109, 51, 42, 106, 14], ⟨679, true, (24071/200000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,2, false⟩, [21, 106, 81, 18, 126, 77, 125], ⟨27, true, (299457/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 0,3, false⟩, [92, 104, 108, 18, 42, 125, 41], ⟨37, true, (105881/250000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 0,6, false⟩, [93, 105, 109, 19, 125, 40, 57], ⟨67, true, (173519/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 3,1, true⟩, [94, 106, 110, 20, 115, 35, 74], ⟨137, true, (116483/250000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 3,6, true⟩, [95, 107, 111, 21, 56, 57, 113], ⟨367, true, (110731/1000000)⟩⟩]
def state82 : List Endpoint := [⟨367, true, (110731/1000000)⟩, ⟨137, true, (116483/250000)⟩, ⟨67, true, (173519/1000000)⟩, ⟨37, true, (105881/250000)⟩, ⟨27, true, (299457/1000000)⟩, ⟨679, true, (24071/200000)⟩, ⟨467, true, (140557/1000000)⟩, ⟨347, true, (4251/25000)⟩] ++ state81
theorem checked82 : replayWithCorners facts clauses state81 steps82 = some state82 := by
  decide +kernel

def kept83 : List Endpoint := [⟨367, true, (110731/1000000)⟩, ⟨137, true, (116483/250000)⟩, ⟨67, true, (173519/1000000)⟩, ⟨37, true, (105881/250000)⟩, ⟨27, true, (299457/1000000)⟩, ⟨679, true, (24071/200000)⟩, ⟨467, true, (140557/1000000)⟩, ⟨347, true, (4251/25000)⟩, ⟨368, true, (98933/1000000)⟩, ⟨456, true, (19189/100000)⟩, ⟨16, true, (24859/250000)⟩, ⟨236, true, (1287/10000)⟩, ⟨356, false, (371903/1000000)⟩, ⟨56, false, (110213/200000)⟩, ⟨36, true, (15129/125000)⟩, ⟨678, false, (66561/250000)⟩, ⟨578, true, (155501/1000000)⟩, ⟨478, true, (35267/250000)⟩, ⟨568, true, (23243/100000)⟩, ⟨468, true, (71749/500000)⟩, ⟨179, true, (63041/500000)⟩, ⟨169, true, (11039/50000)⟩, ⟨457, true, (25399/250000)⟩, ⟨357, true, (72607/500000)⟩, ⟨78, false, (622007/1000000)⟩, ⟨345, false, (298373/1000000)⟩, ⟨135, false, (863049/1000000)⟩, ⟨134, false, (127297/200000)⟩, ⟨13, true, (13977/125000)⟩, ⟨123, true, (145587/1000000)⟩, ⟨345, true, (136951/1000000)⟩, ⟨59, true, (140079/1000000)⟩, ⟨158, true, (109943/200000)⟩, ⟨359, false, (712241/1000000)⟩, ⟨139, false, (133879/200000)⟩, ⟨259, true, (207537/500000)⟩, ⟨125, true, (61983/125000)⟩, ⟨89, true, (473903/1000000)⟩, ⟨235, false, (648141/1000000)⟩, ⟨379, true, (26363/125000)⟩, ⟨234, true, (145587/1000000)⟩, ⟨147, true, (84617/500000)⟩, ⟨47, true, (1161/6250)⟩, ⟨146, true, (57573/500000)⟩, ⟨356, true, (40463/250000)⟩, ⟨69, true, (28853/125000)⟩, ⟨689, true, (150079/1000000)⟩, ⟨189, true, (67363/250000)⟩, ⟨148, true, (241379/1000000)⟩, ⟨358, true, (6391/50000)⟩, ⟨38, true, (115649/1000000)⟩, ⟨156, true, (371027/1000000)⟩, ⟨139, true, (404793/1000000)⟩, ⟨37, false, (627687/1000000)⟩, ⟨159, false, (249/1000)⟩, ⟨23, false, (249/1000)⟩, ⟨459, false, (1329069793/2761000000)⟩, ⟨145, false, (31657/55000)⟩, ⟨289, false, (220/251)⟩, ⟨129, false, (65273183/125500000)⟩, ⟨125, false, (26215380153/31500500000)⟩, ⟨249, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨45, false, (69/100)⟩, ⟨35, false, (220/251)⟩, ⟨29, false, (7141630101/13750000000)⟩, ⟨25, false, (69/100)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (23343/55000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked83 : references state82 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 35, 36, 38, 39, 41, 47, 48, 52, 53, 54, 56, 58, 60, 61, 63, 68, 70, 71, 75, 76, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131] = some kept83 := by decide +kernel

def steps83 : List Step := [⟨.barycentric ⟨(4,5,9), 7, 1,6, false⟩, [56, 68, 72, 22, 43, 51, 21], ⟨167, true, (46719/250000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 1,8, false⟩, [57, 69, 73, 23, 49, 33, 48], ⟨178, true, (306873/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 6,8, false⟩, [58, 70, 74, 24, 21, 20, 48], ⟨678, true, (40517/250000)⟩⟩, ⟨.polynomial 109, [55, 30], ⟨149, true, (220693/1000000)⟩⟩, ⟨.polynomial 64, [8, 91, 83], ⟨25, true, (485457/1000000)⟩⟩, ⟨.polynomial 120, [19, 50, 79], ⟨39, true, (55607/125000)⟩⟩, ⟨.polynomial 96, [48, 93, 28], ⟨45, true, (95089/250000)⟩⟩, ⟨.polynomial 65, [95, 91, 26], ⟨48, true, (164749/500000)⟩⟩]
def state83 : List Endpoint := [⟨48, true, (164749/500000)⟩, ⟨45, true, (95089/250000)⟩, ⟨39, true, (55607/125000)⟩, ⟨25, true, (485457/1000000)⟩, ⟨149, true, (220693/1000000)⟩, ⟨678, true, (40517/250000)⟩, ⟨178, true, (306873/1000000)⟩, ⟨167, true, (46719/250000)⟩] ++ kept83
theorem checked83 : replayWithCorners facts clauses kept83 steps83 = some state83 := by
  decide +kernel

def steps84 : List Step := [⟨.polynomial 66, [95, 10, 77], ⟨56, true, (359519/1000000)⟩⟩, ⟨.polynomial 67, [20, 89, 53], ⟨235, true, (5993/15625)⟩⟩, ⟨.polynomial 68, [21, 88, 10], ⟨237, true, (332431/1000000)⟩⟩, ⟨.polynomial 69, [92, 91, 20], ⟨245, true, (37789/100000)⟩⟩, ⟨.polynomial 70, [93, 90, 18], ⟨247, true, (326557/1000000)⟩⟩, ⟨.polynomial 117, [36, 14, 84], ⟨135, true, (352073/500000)⟩⟩, ⟨.polynomial 73, [37, 53, 82], ⟨359, true, (224559/500000)⟩⟩, ⟨.polynomial 74, [90, 89, 36], ⟨139, true, (20339/50000)⟩⟩]
def state84 : List Endpoint := [⟨139, true, (20339/50000)⟩, ⟨359, true, (224559/500000)⟩, ⟨135, true, (352073/500000)⟩, ⟨247, true, (326557/1000000)⟩, ⟨245, true, (37789/100000)⟩, ⟨237, true, (332431/1000000)⟩, ⟨235, true, (5993/15625)⟩, ⟨56, true, (359519/1000000)⟩] ++ state83
theorem checked84 : replayWithCorners facts clauses state83 steps84 = some state84 := by
  decide +kernel

def steps85 : List Step := [⟨.polynomial 97, [38, 57, 87], ⟨145, true, (36383/100000)⟩⟩, ⟨.polynomial 75, [88, 86, 16], ⟨156, true, (93219/250000)⟩⟩, ⟨.polynomial 98, [89, 34, 16], ⟨158, true, (277687/500000)⟩⟩, ⟨.polynomial 76, [88, 87, 24], ⟨569, true, (61271/200000)⟩⟩, ⟨.polynomial 1, [111, 106, 15, 70, 85], ⟨28, true, (13769/100000)⟩⟩, ⟨.polynomial 124, [16, 106, 111, 52, 87], ⟨15, true, (22401/200000)⟩⟩, ⟨.polynomial 2, [111, 106, 72, 13, 85], ⟨36, true, (121073/1000000)⟩⟩, ⟨.polynomial 4, [114, 72, 112, 106, 61], ⟨38, true, (737/6250)⟩⟩]
def state85 : List Endpoint := [⟨38, true, (737/6250)⟩, ⟨36, true, (121073/1000000)⟩, ⟨15, true, (22401/200000)⟩, ⟨28, true, (13769/100000)⟩, ⟨569, true, (61271/200000)⟩, ⟨158, true, (277687/500000)⟩, ⟨156, true, (93219/250000)⟩, ⟨145, true, (36383/100000)⟩] ++ state84
theorem checked85 : replayWithCorners facts clauses state84 steps85 = some state85 := by
  decide +kernel

def steps86 : List Step := [⟨.polynomial 5, [53, 73, 107, 10, 62], ⟨138, true, (129747/1000000)⟩⟩, ⟨.polynomial 78, [55, 0, 101, 11, 52], ⟨358, true, (130803/1000000)⟩⟩, ⟨.polynomial 79, [0, 100, 11, 34, 38], ⟨389, true, (76091/500000)⟩⟩, ⟨.polynomial 80, [67, 100, 15, 103, 52], ⟨248, true, (81581/500000)⟩⟩, ⟨.polynomial 81, [105, 101, 104, 11, 53], ⟨148, true, (245689/1000000)⟩⟩, ⟨.polynomial 6, [118, 108, 116, 19, 96], ⟨357, true, (29047/200000)⟩⟩, ⟨.polynomial 99, [23, 109, 117, 18, 97], ⟨457, true, (51099/500000)⟩⟩, ⟨.polynomial 125, [9, 1, 118, 17, 96], ⟨157, true, (11659/125000)⟩⟩]
def state86 : List Endpoint := [⟨157, true, (11659/125000)⟩, ⟨457, true, (51099/500000)⟩, ⟨357, true, (29047/200000)⟩, ⟨148, true, (245689/1000000)⟩, ⟨248, true, (81581/500000)⟩, ⟨389, true, (76091/500000)⟩, ⟨358, true, (130803/1000000)⟩, ⟨138, true, (129747/1000000)⟩] ++ state85
theorem checked86 : replayWithCorners facts clauses state85 steps86 = some state86 := by
  decide +kernel

def steps87 : List Step := [⟨.polynomial 100, [119, 50, 118, 101, 45], ⟨578, true, (39087/250000)⟩⟩, ⟨.polynomial 112, [123, 29, 118, 115, 92], ⟨14, true, (14419/125000)⟩⟩, ⟨.polynomial 13, [62, 104, 119, 20, 68], ⟨15, true, (56681/500000)⟩⟩, ⟨.polynomial 101, [10, 105, 19, 16, 61], ⟨189, true, (55149/200000)⟩⟩, ⟨.polynomial 84, [65, 123, 37, 31, 25, 1, 101], ⟨127, true, (39563/125000)⟩⟩, ⟨.polynomial 102, [45, 68, 10, 28, 111, 123, 102], ⟨689, true, (151869/1000000)⟩⟩, ⟨.polynomial 17, [108, 15, 22, 29, 23, 48, 64], ⟨69, true, (234243/1000000)⟩⟩, ⟨.polynomial 113, [119, 76, 19, 18, 74, 123, 102], ⟨269, true, (2849/20000)⟩⟩]
def state87 : List Endpoint := [⟨269, true, (2849/20000)⟩, ⟨69, true, (234243/1000000)⟩, ⟨689, true, (151869/1000000)⟩, ⟨127, true, (39563/125000)⟩, ⟨189, true, (55149/200000)⟩, ⟨15, true, (56681/500000)⟩, ⟨14, true, (14419/125000)⟩, ⟨578, true, (39087/250000)⟩] ++ state86
theorem checked87 : replayWithCorners facts clauses state86 steps87 = some state87 := by
  decide +kernel

def kept88 : List Endpoint := [⟨269, true, (2849/20000)⟩, ⟨69, true, (234243/1000000)⟩, ⟨689, true, (151869/1000000)⟩, ⟨127, true, (39563/125000)⟩, ⟨189, true, (55149/200000)⟩, ⟨15, true, (56681/500000)⟩, ⟨14, true, (14419/125000)⟩, ⟨578, true, (39087/250000)⟩, ⟨157, true, (11659/125000)⟩, ⟨457, true, (51099/500000)⟩, ⟨357, true, (29047/200000)⟩, ⟨148, true, (245689/1000000)⟩, ⟨248, true, (81581/500000)⟩, ⟨389, true, (76091/500000)⟩, ⟨358, true, (130803/1000000)⟩, ⟨38, true, (737/6250)⟩, ⟨36, true, (121073/1000000)⟩, ⟨28, true, (13769/100000)⟩, ⟨569, true, (61271/200000)⟩, ⟨156, true, (93219/250000)⟩, ⟨145, true, (36383/100000)⟩, ⟨139, true, (20339/50000)⟩, ⟨359, true, (224559/500000)⟩, ⟨135, true, (352073/500000)⟩, ⟨247, true, (326557/1000000)⟩, ⟨245, true, (37789/100000)⟩, ⟨237, true, (332431/1000000)⟩, ⟨56, true, (359519/1000000)⟩, ⟨48, true, (164749/500000)⟩, ⟨45, true, (95089/250000)⟩, ⟨39, true, (55607/125000)⟩, ⟨25, true, (485457/1000000)⟩, ⟨678, true, (40517/250000)⟩, ⟨178, true, (306873/1000000)⟩, ⟨167, true, (46719/250000)⟩, ⟨367, true, (110731/1000000)⟩, ⟨137, true, (116483/250000)⟩, ⟨37, true, (105881/250000)⟩, ⟨27, true, (299457/1000000)⟩, ⟨467, true, (140557/1000000)⟩, ⟨347, true, (4251/25000)⟩, ⟨368, true, (98933/1000000)⟩, ⟨456, true, (19189/100000)⟩, ⟨16, true, (24859/250000)⟩, ⟨236, true, (1287/10000)⟩, ⟨56, false, (110213/200000)⟩, ⟨678, false, (66561/250000)⟩, ⟨478, true, (35267/250000)⟩, ⟨179, true, (63041/500000)⟩, ⟨169, true, (11039/50000)⟩, ⟨78, false, (622007/1000000)⟩, ⟨135, false, (863049/1000000)⟩, ⟨345, true, (136951/1000000)⟩, ⟨59, true, (140079/1000000)⟩, ⟨359, false, (712241/1000000)⟩, ⟨125, true, (61983/125000)⟩, ⟨379, true, (26363/125000)⟩, ⟨37, false, (627687/1000000)⟩, ⟨159, false, (249/1000)⟩, ⟨23, false, (249/1000)⟩, ⟨459, false, (1329069793/2761000000)⟩, ⟨145, false, (31657/55000)⟩, ⟨289, false, (220/251)⟩, ⟨129, false, (65273183/125500000)⟩, ⟨125, false, (26215380153/31500500000)⟩, ⟨249, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨45, false, (69/100)⟩, ⟨35, false, (220/251)⟩, ⟨29, false, (7141630101/13750000000)⟩, ⟨25, false, (69/100)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (23343/55000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked88 : references state87 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 17, 19, 20, 22, 23, 24, 25, 26, 27, 28, 29, 31, 32, 33, 34, 35, 37, 38, 39, 40, 41, 43, 44, 46, 47, 48, 49, 50, 51, 53, 55, 57, 60, 61, 64, 66, 70, 71, 73, 76, 79, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131] = some kept88 := by decide +kernel

def steps88 : List Step := [⟨.polynomial 115, [73, 15, 35, 89, 10, 87, 50], ⟨356, true, (162893/1000000)⟩⟩, ⟨.polynomial 88, [30, 42, 77, 17, 29, 0, 68], ⟨346, true, (58507/500000)⟩⟩, ⟨.polynomial 114, [8, 37, 45, 42, 93, 38, 59], ⟨146, true, (727/6250)⟩⟩, ⟨.polynomial 121, [30, 59, 76, 33, 93, 80, 57], ⟨67, true, (11043/62500)⟩⟩, ⟨.polynomial 126, [96, 79, 57, 44, 34, 13, 58], ⟨47, true, (46973/250000)⟩⟩, ⟨.polynomial 28, [28, 80, 79, 45, 26, 14, 59], ⟨147, true, (172513/1000000)⟩⟩, ⟨.polynomial 116, [85, 87, 18, 41, 92, 45, 52], ⟨234, true, (149441/1000000)⟩⟩, ⟨.polynomial 122, [101, 39, 33, 94, 45, 48, 64], ⟨268, true, (24093/200000)⟩⟩]
def state88 : List Endpoint := [⟨268, true, (24093/200000)⟩, ⟨234, true, (149441/1000000)⟩, ⟨147, true, (172513/1000000)⟩, ⟨47, true, (46973/250000)⟩, ⟨67, true, (11043/62500)⟩, ⟨146, true, (727/6250)⟩, ⟨346, true, (58507/500000)⟩, ⟨356, true, (162893/1000000)⟩] ++ kept88
theorem checked88 : replayWithCorners facts clauses kept88 steps88 = some state88 := by
  decide +kernel

def steps89 : List Step := [⟨.polynomial 35, [60, 57, 28, 85, 88, 26, 59], ⟨469, true, (112447/500000)⟩⟩, ⟨.polynomial 38, [34, 57, 64, 84, 94, 81, 70], ⟨279, true, (14467/62500)⟩⟩, ⟨.polynomial 39, [62, 58, 33, 85, 90, 82, 71], ⟨379, true, (212347/1000000)⟩⟩, ⟨.polynomial 127, [30, 86, 8, 83, 53, 59, 72], ⟨679, true, (4843/40000)⟩⟩, ⟨.polynomial 105, [71, 43, 81], ⟨235, false, (320019/500000)⟩⟩, ⟨.polynomial 41, [29, 104, 11], ⟨34, true, (331087/1000000)⟩⟩, ⟨.polynomial 43, [30, 15, 91], ⟨39, true, (112079/250000)⟩⟩, ⟨.polynomial 44, [10, 105, 24], ⟨45, true, (38309/100000)⟩⟩]
def state89 : List Endpoint := [⟨45, true, (38309/100000)⟩, ⟨39, true, (112079/250000)⟩, ⟨34, true, (331087/1000000)⟩, ⟨235, false, (320019/500000)⟩, ⟨679, true, (4843/40000)⟩, ⟨379, true, (212347/1000000)⟩, ⟨279, true, (14467/62500)⟩, ⟨469, true, (112447/500000)⟩] ++ state88
theorem checked89 : replayWithCorners facts clauses state88 steps89 = some state89 := by
  decide +kernel

def steps90 : List Step := [⟨.polynomial 45, [106, 12, 89], ⟨56, true, (5667/15625)⟩⟩, ⟨.polynomial 123, [0, 84, 104], ⟨568, false, (420807/1000000)⟩⟩, ⟨.polynomial 47, [105, 19, 20], ⟨89, true, (59889/125000)⟩⟩, ⟨.polynomial 48, [63, 102, 18], ⟨235, true, (384593/1000000)⟩⟩, ⟨.polynomial 52, [102, 10, 92], ⟨259, true, (6523/15625)⟩⟩, ⟨.polynomial 118, [31, 57, 29], ⟨135, true, (704439/1000000)⟩⟩, ⟨.polynomial 106, [73, 44, 80], ⟨139, false, (662931/1000000)⟩⟩, ⟨.polynomial 106, [74, 44, 81], ⟨359, false, (705269/1000000)⟩⟩]
def state90 : List Endpoint := [⟨359, false, (705269/1000000)⟩, ⟨139, false, (662931/1000000)⟩, ⟨135, true, (704439/1000000)⟩, ⟨259, true, (6523/15625)⟩, ⟨235, true, (384593/1000000)⟩, ⟨89, true, (59889/125000)⟩, ⟨568, false, (420807/1000000)⟩, ⟨56, true, (5667/15625)⟩] ++ state89
theorem checked90 : replayWithCorners facts clauses state89 steps90 = some state90 := by
  decide +kernel

def steps91 : List Step := [⟨.polynomial 55, [33, 18, 32], ⟨145, true, (367983/1000000)⟩⟩, ⟨.polynomial 107, [34, 100, 97], ⟨459, true, (144099/500000)⟩⟩, ⟨.polynomial 56, [34, 99, 60], ⟨156, true, (93287/250000)⟩⟩, ⟨.polynomial 93, [35, 34, 60], ⟨158, true, (556493/1000000)⟩⟩, ⟨.polynomial 128, [101, 100, 16], ⟨569, true, (12283/40000)⟩⟩, ⟨.polynomial 108, [0, 74], ⟨59, true, (141661/1000000)⟩⟩, ⟨.polynomial 119, [55, 17], ⟨345, true, (141463/1000000)⟩⟩, ⟨.polynomial 95, [24], ⟨123, true, (149441/1000000)⟩⟩]
def state91 : List Endpoint := [⟨123, true, (149441/1000000)⟩, ⟨345, true, (141463/1000000)⟩, ⟨59, true, (141661/1000000)⟩, ⟨569, true, (12283/40000)⟩, ⟨158, true, (556493/1000000)⟩, ⟨156, true, (93287/250000)⟩, ⟨459, true, (144099/500000)⟩, ⟨145, true, (367983/1000000)⟩] ++ state90
theorem checked91 : replayWithCorners facts clauses state90 steps91 = some state91 := by
  decide +kernel

def kept92 : List Endpoint := [⟨123, true, (149441/1000000)⟩, ⟨345, true, (141463/1000000)⟩, ⟨59, true, (141661/1000000)⟩, ⟨158, true, (556493/1000000)⟩, ⟨156, true, (93287/250000)⟩, ⟨459, true, (144099/500000)⟩, ⟨145, true, (367983/1000000)⟩, ⟨359, false, (705269/1000000)⟩, ⟨139, false, (662931/1000000)⟩, ⟨135, true, (704439/1000000)⟩, ⟨259, true, (6523/15625)⟩, ⟨235, true, (384593/1000000)⟩, ⟨89, true, (59889/125000)⟩, ⟨568, false, (420807/1000000)⟩, ⟨56, true, (5667/15625)⟩, ⟨45, true, (38309/100000)⟩, ⟨39, true, (112079/250000)⟩, ⟨34, true, (331087/1000000)⟩, ⟨235, false, (320019/500000)⟩, ⟨379, true, (212347/1000000)⟩, ⟨469, true, (112447/500000)⟩, ⟨268, true, (24093/200000)⟩, ⟨234, true, (149441/1000000)⟩, ⟨147, true, (172513/1000000)⟩, ⟨47, true, (46973/250000)⟩, ⟨67, true, (11043/62500)⟩, ⟨146, true, (727/6250)⟩, ⟨346, true, (58507/500000)⟩, ⟨356, true, (162893/1000000)⟩, ⟨269, true, (2849/20000)⟩, ⟨69, true, (234243/1000000)⟩, ⟨689, true, (151869/1000000)⟩, ⟨127, true, (39563/125000)⟩, ⟨189, true, (55149/200000)⟩, ⟨15, true, (56681/500000)⟩, ⟨578, true, (39087/250000)⟩, ⟨148, true, (245689/1000000)⟩, ⟨389, true, (76091/500000)⟩, ⟨358, true, (130803/1000000)⟩, ⟨38, true, (737/6250)⟩, ⟨36, true, (121073/1000000)⟩, ⟨28, true, (13769/100000)⟩, ⟨139, true, (20339/50000)⟩, ⟨247, true, (326557/1000000)⟩, ⟨245, true, (37789/100000)⟩, ⟨237, true, (332431/1000000)⟩, ⟨48, true, (164749/500000)⟩, ⟨25, true, (485457/1000000)⟩, ⟨678, true, (40517/250000)⟩, ⟨367, true, (110731/1000000)⟩, ⟨137, true, (116483/250000)⟩, ⟨37, true, (105881/250000)⟩, ⟨27, true, (299457/1000000)⟩, ⟨56, false, (110213/200000)⟩, ⟨478, true, (35267/250000)⟩, ⟨37, false, (627687/1000000)⟩, ⟨159, false, (249/1000)⟩, ⟨23, false, (249/1000)⟩, ⟨459, false, (1329069793/2761000000)⟩, ⟨145, false, (31657/55000)⟩, ⟨289, false, (220/251)⟩, ⟨129, false, (65273183/125500000)⟩, ⟨125, false, (26215380153/31500500000)⟩, ⟨249, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨45, false, (69/100)⟩, ⟨35, false, (220/251)⟩, ⟨29, false, (7141630101/13750000000)⟩, ⟨25, false, (69/100)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (23343/55000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked92 : references state91 [0, 1, 2, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 21, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 39, 43, 45, 46, 47, 48, 49, 53, 56, 57, 58, 60, 63, 64, 67, 68, 69, 70, 77, 79, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126] = some kept92 := by decide +kernel

def steps92 : List Step := [⟨.polynomial 59, [34], ⟨13, true, (56681/500000)⟩⟩, ⟨.polynomial 60, [7], ⟨134, false, (632017/1000000)⟩⟩, ⟨.polynomial 61, [3], ⟨135, false, (858537/1000000)⟩⟩, ⟨.polynomial 61, [12], ⟨345, false, (295561/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 0,8, true⟩, [73, 84, 92, 56, 45, 69], ⟨78, false, (19427/31250)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 3,5, false⟩, [74, 85, 93, 57, 95, 16], ⟨357, true, (1163/8000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 4,5, false⟩, [75, 86, 94, 58, 21, 50], ⟨457, true, (51283/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [74, 35, 21, 47, 93, 49, 79], ⟨169, true, (5571/25000)⟩⟩]
def state92 : List Endpoint := [⟨169, true, (5571/25000)⟩, ⟨457, true, (51283/500000)⟩, ⟨357, true, (1163/8000)⟩, ⟨78, false, (19427/31250)⟩, ⟨345, false, (295561/1000000)⟩, ⟨135, false, (858537/1000000)⟩, ⟨134, false, (632017/1000000)⟩, ⟨13, true, (56681/500000)⟩] ++ kept92
theorem checked92 : replayWithCorners facts clauses kept92 steps92 = some state92 := by
  decide +kernel

def steps93 : List Step := [⟨.barycentric ⟨(0,3,5), 7, 5,1, false⟩, [75, 2, 96, 59, 42, 17], ⟨157, true, (46773/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [76, 3, 97, 60, 95, 51, 81], ⟨179, true, (126293/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 4,8, true⟩, [65, 59, 35, 50, 56, 87, 64], ⟨468, true, (17999/125000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 5,8, true⟩, [66, 60, 36, 51, 98, 49, 46], ⟨568, true, (58771/250000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 4,8, true⟩, [65, 83, 37, 100, 58, 86, 1], ⟨478, true, (141517/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 5,8, true⟩, [66, 84, 38, 101, 100, 1], ⟨578, true, (39199/250000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 6,8, true⟩, [67, 85, 39, 102, 99, 27], ⟨678, false, (131539/500000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 0,3, false⟩, [80, 3, 100, 29, 105, 54], ⟨36, true, (122431/1000000)⟩⟩]
def state93 : List Endpoint := [⟨36, true, (122431/1000000)⟩, ⟨678, false, (131539/500000)⟩, ⟨578, true, (39199/250000)⟩, ⟨478, true, (141517/1000000)⟩, ⟨568, true, (58771/250000)⟩, ⟨468, true, (17999/125000)⟩, ⟨179, true, (126293/1000000)⟩, ⟨157, true, (46773/500000)⟩] ++ state92
theorem checked93 : replayWithCorners facts clauses state92 steps93 = some state93 := by
  decide +kernel

def steps94 : List Step := [⟨.barycentric ⟨(0,8,5), 6, 0,5, false⟩, [81, 4, 101, 30, 81], ⟨56, false, (548411/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 3,5, true⟩, [82, 5, 102, 31, 84, 55], ⟨356, false, (366681/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 2,3, false⟩, [13, 66, 103, 43, 110, 63, 102], ⟨236, true, (64409/500000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 0,1, true⟩, [37, 47, 100, 0, 110, 18, 53], ⟨16, true, (12507/125000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 6, 4,5, false⟩, [84, 95, 49, 1, 64, 21, 25], ⟨456, true, (97883/500000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 3,8, false⟩, [84, 41, 50, 103, 105, 98, 58], ⟨368, true, (99279/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 3,4, false⟩, [84, 13, 54, 102, 44, 23, 100], ⟨347, true, (173979/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 6, 4,7, false⟩, [83, 54, 52, 44, 66, 10, 96], ⟨467, true, (141353/1000000)⟩⟩]
def state94 : List Endpoint := [⟨467, true, (141353/1000000)⟩, ⟨347, true, (173979/1000000)⟩, ⟨368, true, (99279/1000000)⟩, ⟨456, true, (97883/500000)⟩, ⟨16, true, (12507/125000)⟩, ⟨236, true, (64409/500000)⟩, ⟨356, false, (366681/1000000)⟩, ⟨56, false, (548411/1000000)⟩] ++ state93
theorem checked94 : replayWithCorners facts clauses state93 steps94 = some state94 := by
  decide +kernel

def steps95 : List Step := [⟨.barycentric ⟨(3,4,1), 6, 7,9, false⟩, [22, 50, 100, 51, 43, 97, 14], ⟨679, true, (121129/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,2, false⟩, [22, 16, 75, 19, 117, 72, 116], ⟨27, true, (76497/250000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 0,3, false⟩, [84, 96, 99, 19, 43, 116, 42], ⟨37, true, (213089/500000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 3,1, true⟩, [85, 97, 100, 20, 105, 36, 69], ⟨137, true, (233847/500000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 3,6, true⟩, [86, 98, 101, 21, 55, 56, 103], ⟨367, true, (55571/500000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 1,6, false⟩, [87, 99, 102, 22, 55, 33, 21], ⟨167, true, (94317/500000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 1,8, false⟩, [88, 100, 103, 23, 66, 33, 63], ⟨178, true, (312139/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 6,8, false⟩, [89, 101, 104, 24, 20, 19, 62], ⟨678, true, (163269/1000000)⟩⟩]
def state95 : List Endpoint := [⟨678, true, (163269/1000000)⟩, ⟨178, true, (312139/1000000)⟩, ⟨167, true, (94317/500000)⟩, ⟨367, true, (55571/500000)⟩, ⟨137, true, (233847/500000)⟩, ⟨37, true, (213089/500000)⟩, ⟨27, true, (76497/250000)⟩, ⟨679, true, (121129/1000000)⟩] ++ state94
theorem checked95 : replayWithCorners facts clauses state94 steps95 = some state95 := by
  decide +kernel

def kept96 : List Endpoint := [⟨678, true, (163269/1000000)⟩, ⟨178, true, (312139/1000000)⟩, ⟨167, true, (94317/500000)⟩, ⟨367, true, (55571/500000)⟩, ⟨137, true, (233847/500000)⟩, ⟨37, true, (213089/500000)⟩, ⟨27, true, (76497/250000)⟩, ⟨679, true, (121129/1000000)⟩, ⟨467, true, (141353/1000000)⟩, ⟨347, true, (173979/1000000)⟩, ⟨368, true, (99279/1000000)⟩, ⟨456, true, (97883/500000)⟩, ⟨16, true, (12507/125000)⟩, ⟨236, true, (64409/500000)⟩, ⟨356, false, (366681/1000000)⟩, ⟨56, false, (548411/1000000)⟩, ⟨36, true, (122431/1000000)⟩, ⟨678, false, (131539/500000)⟩, ⟨578, true, (39199/250000)⟩, ⟨478, true, (141517/1000000)⟩, ⟨568, true, (58771/250000)⟩, ⟨468, true, (17999/125000)⟩, ⟨179, true, (126293/1000000)⟩, ⟨157, true, (46773/500000)⟩, ⟨169, true, (5571/25000)⟩, ⟨457, true, (51283/500000)⟩, ⟨357, true, (1163/8000)⟩, ⟨78, false, (19427/31250)⟩, ⟨345, false, (295561/1000000)⟩, ⟨135, false, (858537/1000000)⟩, ⟨134, false, (632017/1000000)⟩, ⟨13, true, (56681/500000)⟩, ⟨123, true, (149441/1000000)⟩, ⟨345, true, (141463/1000000)⟩, ⟨59, true, (141661/1000000)⟩, ⟨359, false, (705269/1000000)⟩, ⟨139, false, (662931/1000000)⟩, ⟨259, true, (6523/15625)⟩, ⟨89, true, (59889/125000)⟩, ⟨56, true, (5667/15625)⟩, ⟨235, false, (320019/500000)⟩, ⟨379, true, (212347/1000000)⟩, ⟨234, true, (149441/1000000)⟩, ⟨147, true, (172513/1000000)⟩, ⟨47, true, (46973/250000)⟩, ⟨356, true, (162893/1000000)⟩, ⟨69, true, (234243/1000000)⟩, ⟨358, true, (130803/1000000)⟩, ⟨38, true, (737/6250)⟩, ⟨139, true, (20339/50000)⟩, ⟨37, false, (627687/1000000)⟩, ⟨159, false, (249/1000)⟩, ⟨23, false, (249/1000)⟩, ⟨459, false, (1329069793/2761000000)⟩, ⟨145, false, (31657/55000)⟩, ⟨129, false, (65273183/125500000)⟩, ⟨125, false, (26215380153/31500500000)⟩, ⟨249, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨45, false, (69/100)⟩, ⟨35, false, (220/251)⟩, ⟨29, false, (7141630101/13750000000)⟩, ⟨25, false, (69/100)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (23343/55000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked96 : references state95 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 39, 40, 42, 44, 46, 50, 51, 54, 55, 56, 60, 62, 70, 71, 74, 87, 88, 89, 90, 91, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124] = some kept96 := by decide +kernel

def steps96 : List Step := [⟨.polynomial 109, [49, 30], ⟨149, true, (8923/40000)⟩⟩, ⟨.polynomial 64, [7, 83, 75], ⟨25, true, (122997/250000)⟩⟩, ⟨.polynomial 120, [18, 48, 71], ⟨39, true, (224837/500000)⟩⟩, ⟨.polynomial 96, [47, 85, 28], ⟨45, true, (191729/500000)⟩⟩, ⟨.polynomial 65, [87, 83, 25], ⟨48, true, (41249/125000)⟩⟩, ⟨.polynomial 67, [18, 80, 50], ⟨235, true, (384711/1000000)⟩⟩, ⟨.polynomial 68, [19, 79, 9], ⟨237, true, (2081/6250)⟩⟩, ⟨.polynomial 69, [83, 82, 18], ⟨245, true, (190883/500000)⟩⟩]
def state96 : List Endpoint := [⟨245, true, (190883/500000)⟩, ⟨237, true, (2081/6250)⟩, ⟨235, true, (384711/1000000)⟩, ⟨48, true, (41249/125000)⟩, ⟨45, true, (191729/500000)⟩, ⟨39, true, (224837/500000)⟩, ⟨25, true, (122997/250000)⟩, ⟨149, true, (8923/40000)⟩] ++ kept96
theorem checked96 : replayWithCorners facts clauses kept96 steps96 = some state96 := by
  decide +kernel

def steps97 : List Step := [⟨.polynomial 117, [34, 12, 31], ⟨135, true, (141323/200000)⟩⟩, ⟨.polynomial 73, [35, 50, 73], ⟨359, true, (225361/500000)⟩⟩, ⟨.polynomial 74, [80, 79, 34], ⟨139, true, (10221/25000)⟩⟩, ⟨.polynomial 97, [36, 54, 34], ⟨145, true, (2949/8000)⟩⟩, ⟨.polynomial 75, [35, 77, 14], ⟨156, true, (18759/50000)⟩⟩, ⟨.polynomial 98, [36, 31, 14], ⟨158, true, (562481/1000000)⟩⟩, ⟨.polynomial 76, [79, 78, 21], ⟨569, true, (307129/1000000)⟩⟩, ⟨.polynomial 1, [101, 96, 13, 63, 76], ⟨28, true, (69913/500000)⟩⟩]
def state97 : List Endpoint := [⟨28, true, (69913/500000)⟩, ⟨569, true, (307129/1000000)⟩, ⟨158, true, (562481/1000000)⟩, ⟨156, true, (18759/50000)⟩, ⟨145, true, (2949/8000)⟩, ⟨139, true, (10221/25000)⟩, ⟨359, true, (225361/500000)⟩, ⟨135, true, (141323/200000)⟩] ++ state96
theorem checked97 : replayWithCorners facts clauses state96 steps97 = some state97 := by
  decide +kernel

def steps98 : List Step := [⟨.polynomial 124, [14, 96, 101, 50, 78], ⟨15, true, (56729/500000)⟩⟩, ⟨.polynomial 4, [103, 64, 101, 95, 57], ⟨38, true, (119847/1000000)⟩⟩, ⟨.polynomial 5, [50, 65, 96, 9, 58], ⟨138, true, (66607/500000)⟩⟩, ⟨.polynomial 78, [52, 0, 90, 10, 49], ⟨358, true, (133793/1000000)⟩⟩, ⟨.polynomial 79, [0, 89, 10, 30, 34], ⟨389, true, (77983/500000)⟩⟩, ⟨.polynomial 80, [63, 89, 13, 92, 49], ⟨248, true, (167147/1000000)⟩⟩, ⟨.polynomial 81, [94, 90, 93, 10, 50], ⟨148, true, (49907/200000)⟩⟩, ⟨.polynomial 6, [107, 97, 105, 17, 86], ⟨357, true, (145391/1000000)⟩⟩]
def state98 : List Endpoint := [⟨357, true, (145391/1000000)⟩, ⟨148, true, (49907/200000)⟩, ⟨248, true, (167147/1000000)⟩, ⟨389, true, (77983/500000)⟩, ⟨358, true, (133793/1000000)⟩, ⟨138, true, (66607/500000)⟩, ⟨38, true, (119847/1000000)⟩, ⟨15, true, (56729/500000)⟩] ++ state97
theorem checked98 : replayWithCorners facts clauses state97 steps98 = some state98 := by
  decide +kernel

def steps99 : List Step := [⟨.polynomial 99, [20, 98, 106, 16, 87], ⟨457, true, (51569/500000)⟩⟩, ⟨.polynomial 125, [8, 1, 107, 16, 86], ⟨157, true, (18759/200000)⟩⟩, ⟨.polynomial 100, [108, 46, 107, 91, 41], ⟨578, true, (78777/500000)⟩⟩, ⟨.polynomial 112, [112, 26, 107, 104, 82], ⟨14, true, (57889/500000)⟩⟩, ⟨.polynomial 13, [59, 94, 108, 19, 64], ⟨15, true, (115031/1000000)⟩⟩, ⟨.polynomial 101, [10, 95, 18, 15, 58], ⟨189, true, (141143/500000)⟩⟩, ⟨.polynomial 84, [62, 112, 34, 28, 23, 1, 91], ⟨127, true, (322077/1000000)⟩⟩, ⟨.polynomial 17, [97, 47, 20, 70, 21, 43, 60], ⟨69, true, (29813/125000)⟩⟩]
def state99 : List Endpoint := [⟨69, true, (29813/125000)⟩, ⟨127, true, (322077/1000000)⟩, ⟨189, true, (141143/500000)⟩, ⟨15, true, (115031/1000000)⟩, ⟨14, true, (57889/500000)⟩, ⟨578, true, (78777/500000)⟩, ⟨157, true, (18759/200000)⟩, ⟨457, true, (51569/500000)⟩] ++ state98
theorem checked99 : replayWithCorners facts clauses state98 steps99 = some state99 := by
  decide +kernel

def steps100 : List Step := [⟨.polynomial 113, [107, 70, 17, 16, 69, 111, 91], ⟨269, true, (144127/1000000)⟩⟩, ⟨.polynomial 115, [98, 15, 36, 114, 9, 112, 60], ⟨356, true, (163753/1000000)⟩⟩, ⟨.polynomial 88, [30, 44, 102, 50, 29, 0, 93], ⟨346, true, (4723/40000)⟩⟩, ⟨.polynomial 114, [7, 38, 47, 44, 118, 39, 85], ⟨146, true, (14691/125000)⟩⟩, ⟨.polynomial 121, [75, 77, 101, 33, 118, 105, 71], ⟨67, true, (180759/1000000)⟩⟩, ⟨.polynomial 126, [121, 104, 71, 46, 34, 12, 72], ⟨47, true, (192219/1000000)⟩⟩, ⟨.polynomial 28, [29, 105, 104, 47, 27, 13, 73], ⟨147, true, (175907/1000000)⟩⟩, ⟨.polynomial 116, [110, 112, 17, 42, 117, 47, 56], ⟨234, true, (153459/1000000)⟩⟩]
def state100 : List Endpoint := [⟨234, true, (153459/1000000)⟩, ⟨147, true, (175907/1000000)⟩, ⟨47, true, (192219/1000000)⟩, ⟨67, true, (180759/1000000)⟩, ⟨146, true, (14691/125000)⟩, ⟨346, true, (4723/40000)⟩, ⟨356, true, (163753/1000000)⟩, ⟨269, true, (144127/1000000)⟩] ++ state99
theorem checked100 : replayWithCorners facts clauses state99 steps100 = some state100 := by
  decide +kernel

def kept101 : List Endpoint := [⟨234, true, (153459/1000000)⟩, ⟨147, true, (175907/1000000)⟩, ⟨47, true, (192219/1000000)⟩, ⟨67, true, (180759/1000000)⟩, ⟨146, true, (14691/125000)⟩, ⟨346, true, (4723/40000)⟩, ⟨356, true, (163753/1000000)⟩, ⟨269, true, (144127/1000000)⟩, ⟨69, true, (29813/125000)⟩, ⟨127, true, (322077/1000000)⟩, ⟨189, true, (141143/500000)⟩, ⟨15, true, (115031/1000000)⟩, ⟨578, true, (78777/500000)⟩, ⟨157, true, (18759/200000)⟩, ⟨457, true, (51569/500000)⟩, ⟨357, true, (145391/1000000)⟩, ⟨148, true, (49907/200000)⟩, ⟨389, true, (77983/500000)⟩, ⟨358, true, (133793/1000000)⟩, ⟨38, true, (119847/1000000)⟩, ⟨28, true, (69913/500000)⟩, ⟨569, true, (307129/1000000)⟩, ⟨156, true, (18759/50000)⟩, ⟨145, true, (2949/8000)⟩, ⟨139, true, (10221/25000)⟩, ⟨359, true, (225361/500000)⟩, ⟨135, true, (141323/200000)⟩, ⟨245, true, (190883/500000)⟩, ⟨237, true, (2081/6250)⟩, ⟨48, true, (41249/125000)⟩, ⟨25, true, (122997/250000)⟩, ⟨678, true, (163269/1000000)⟩, ⟨178, true, (312139/1000000)⟩, ⟨167, true, (94317/500000)⟩, ⟨367, true, (55571/500000)⟩, ⟨137, true, (233847/500000)⟩, ⟨37, true, (213089/500000)⟩, ⟨27, true, (76497/250000)⟩, ⟨456, true, (97883/500000)⟩, ⟨236, true, (64409/500000)⟩, ⟨56, false, (548411/1000000)⟩, ⟨36, true, (122431/1000000)⟩, ⟨478, true, (141517/1000000)⟩, ⟨568, true, (58771/250000)⟩, ⟨179, true, (126293/1000000)⟩, ⟨169, true, (5571/25000)⟩, ⟨135, false, (858537/1000000)⟩, ⟨345, true, (141463/1000000)⟩, ⟨37, false, (627687/1000000)⟩, ⟨159, false, (249/1000)⟩, ⟨23, false, (249/1000)⟩, ⟨459, false, (1329069793/2761000000)⟩, ⟨145, false, (31657/55000)⟩, ⟨129, false, (65273183/125500000)⟩, ⟨125, false, (26215380153/31500500000)⟩, ⟨249, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨45, false, (69/100)⟩, ⟨35, false, (220/251)⟩, ⟨25, false, (69/100)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (23343/55000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked101 : references state100 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 14, 15, 16, 17, 19, 20, 22, 24, 25, 27, 28, 29, 30, 31, 32, 33, 35, 38, 40, 41, 42, 43, 44, 45, 46, 51, 53, 55, 56, 59, 60, 62, 64, 69, 73, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 114, 115, 116, 117, 118, 119, 120, 122, 123, 124, 125, 126] = some kept101 := by decide +kernel

def steps101 : List Step := [⟨.polynomial 35, [47, 45, 23, 66, 69, 21, 46], ⟨469, true, (114239/500000)⟩⟩, ⟨.polynomial 39, [48, 45, 27, 65, 70, 62, 53], ⟨379, true, (106893/500000)⟩⟩, ⟨.polynomial 127, [24, 66, 6, 63, 40, 46, 54], ⟨679, true, (30641/250000)⟩⟩, ⟨.polynomial 105, [53, 33, 62], ⟨235, false, (633507/1000000)⟩⟩, ⟨.polynomial 41, [45, 82, 9], ⟨34, true, (166753/500000)⟩⟩, ⟨.polynomial 43, [46, 13, 71], ⟨39, true, (90787/200000)⟩⟩, ⟨.polynomial 44, [8, 83, 20], ⟨45, true, (388357/1000000)⟩⟩, ⟨.polynomial 45, [84, 10, 69], ⟨56, true, (366759/1000000)⟩⟩]
def state101 : List Endpoint := [⟨56, true, (366759/1000000)⟩, ⟨45, true, (388357/1000000)⟩, ⟨39, true, (90787/200000)⟩, ⟨34, true, (166753/500000)⟩, ⟨235, false, (633507/1000000)⟩, ⟨679, true, (30641/250000)⟩, ⟨379, true, (106893/500000)⟩, ⟨469, true, (114239/500000)⟩] ++ kept101
theorem checked101 : replayWithCorners facts clauses kept101 steps101 = some state101 := by
  decide +kernel

def steps102 : List Step := [⟨.polynomial 123, [0, 83, 51], ⟨58, true, (694843/1000000)⟩⟩, ⟨.polynomial 123, [1, 66, 84], ⟨568, false, (13023/31250)⟩⟩, ⟨.polynomial 48, [49, 81, 16], ⟨235, true, (385571/1000000)⟩⟩, ⟨.polynomial 118, [26, 46, 24], ⟨135, true, (2209/3125)⟩⟩, ⟨.polynomial 106, [58, 37, 61], ⟨139, false, (131363/200000)⟩⟩, ⟨.polynomial 106, [59, 37, 62], ⟨359, false, (698697/1000000)⟩⟩, ⟨.polynomial 53, [29, 12, 75], ⟨359, true, (452177/1000000)⟩⟩, ⟨.polynomial 55, [29, 16, 28], ⟨145, true, (9321/25000)⟩⟩]
def state102 : List Endpoint := [⟨145, true, (9321/25000)⟩, ⟨359, true, (452177/1000000)⟩, ⟨359, false, (698697/1000000)⟩, ⟨139, false, (131363/200000)⟩, ⟨135, true, (2209/3125)⟩, ⟨235, true, (385571/1000000)⟩, ⟨568, false, (13023/31250)⟩, ⟨58, true, (694843/1000000)⟩] ++ state101
theorem checked102 : replayWithCorners facts clauses state101 steps102 = some state102 := by
  decide +kernel

def steps103 : List Step := [⟨.polynomial 107, [30, 80, 77], ⟨459, true, (144569/500000)⟩⟩, ⟨.polynomial 56, [30, 79, 50], ⟨156, true, (375429/1000000)⟩⟩, ⟨.polynomial 93, [31, 30, 50], ⟨158, true, (17609/31250)⟩⟩, ⟨.polynomial 128, [81, 80, 16], ⟨569, true, (77141/250000)⟩⟩, ⟨.polynomial 108, [0, 60], ⟨59, true, (35787/250000)⟩⟩, ⟨.polynomial 119, [48, 17], ⟨345, true, (18169/125000)⟩⟩, ⟨.polynomial 95, [22], ⟨123, true, (153459/1000000)⟩⟩, ⟨.polynomial 59, [34], ⟨13, true, (115031/1000000)⟩⟩]
def state103 : List Endpoint := [⟨13, true, (115031/1000000)⟩, ⟨123, true, (153459/1000000)⟩, ⟨345, true, (18169/125000)⟩, ⟨59, true, (35787/250000)⟩, ⟨569, true, (77141/250000)⟩, ⟨158, true, (17609/31250)⟩, ⟨156, true, (375429/1000000)⟩, ⟨459, true, (144569/500000)⟩] ++ state102
theorem checked103 : replayWithCorners facts clauses state102 steps103 = some state103 := by
  decide +kernel

def steps104 : List Step := [⟨.polynomial 60, [8], ⟨134, false, (15679/25000)⟩⟩, ⟨.polynomial 61, [3], ⟨135, false, (106831/125000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 0,8, true⟩, [86, 96, 103, 63, 46, 83], ⟨78, false, (9709/15625)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 3,5, false⟩, [87, 97, 104, 64, 106, 16], ⟨357, true, (145507/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 4,5, false⟩, [88, 98, 105, 65, 21, 55], ⟨457, true, (103799/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [88, 35, 21, 70, 105, 53, 92], ⟨169, true, (225159/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 5,1, false⟩, [89, 2, 107, 66, 41, 18], ⟨157, true, (94099/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [90, 3, 108, 67, 107, 55, 94], ⟨179, true, (7907/62500)⟩⟩]
def state104 : List Endpoint := [⟨179, true, (7907/62500)⟩, ⟨157, true, (94099/1000000)⟩, ⟨169, true, (225159/1000000)⟩, ⟨457, true, (103799/1000000)⟩, ⟨357, true, (145507/1000000)⟩, ⟨78, false, (9709/15625)⟩, ⟨135, false, (106831/125000)⟩, ⟨134, false, (15679/25000)⟩] ++ state103
theorem checked104 : replayWithCorners facts clauses state103 steps104 = some state104 := by
  decide +kernel

def steps105 : List Step := [⟨.barycentric ⟨(0,3,7), 6, 4,8, true⟩, [80, 66, 35, 73, 61, 100, 74], ⟨468, true, (72213/500000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 5,8, true⟩, [81, 67, 36, 74, 24, 51, 45], ⟨568, true, (23777/100000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 0,3, false⟩, [91, 0, 109, 26, 113, 53], ⟨36, true, (24757/200000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 0,5, false⟩, [92, 1, 110, 27, 92], ⟨56, false, (21829/40000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 3,5, true⟩, [93, 2, 111, 28, 95, 54], ⟨356, false, (360751/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 2,3, false⟩, [10, 68, 112, 40, 118, 65, 111], ⟨236, true, (64457/500000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 0,1, true⟩, [34, 44, 109, 0, 118, 14, 49], ⟨16, true, (100717/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 6, 4,5, false⟩, [95, 105, 46, 1, 66, 17, 22], ⟨456, true, (199167/1000000)⟩⟩]
def state105 : List Endpoint := [⟨456, true, (199167/1000000)⟩, ⟨16, true, (100717/1000000)⟩, ⟨236, true, (64457/500000)⟩, ⟨356, false, (360751/1000000)⟩, ⟨56, false, (21829/40000)⟩, ⟨36, true, (24757/200000)⟩, ⟨568, true, (23777/100000)⟩, ⟨468, true, (72213/500000)⟩] ++ state104
theorem checked105 : replayWithCorners facts clauses state104 steps105 = some state105 := by
  decide +kernel

def kept106 : List Endpoint := [⟨456, true, (199167/1000000)⟩, ⟨16, true, (100717/1000000)⟩, ⟨236, true, (64457/500000)⟩, ⟨356, false, (360751/1000000)⟩, ⟨56, false, (21829/40000)⟩, ⟨36, true, (24757/200000)⟩, ⟨568, true, (23777/100000)⟩, ⟨468, true, (72213/500000)⟩, ⟨179, true, (7907/62500)⟩, ⟨157, true, (94099/1000000)⟩, ⟨169, true, (225159/1000000)⟩, ⟨457, true, (103799/1000000)⟩, ⟨357, true, (145507/1000000)⟩, ⟨78, false, (9709/15625)⟩, ⟨135, false, (106831/125000)⟩, ⟨134, false, (15679/25000)⟩, ⟨13, true, (115031/1000000)⟩, ⟨123, true, (153459/1000000)⟩, ⟨345, true, (18169/125000)⟩, ⟨59, true, (35787/250000)⟩, ⟨158, true, (17609/31250)⟩, ⟨156, true, (375429/1000000)⟩, ⟨359, true, (452177/1000000)⟩, ⟨359, false, (698697/1000000)⟩, ⟨139, false, (131363/200000)⟩, ⟨135, true, (2209/3125)⟩, ⟨568, false, (13023/31250)⟩, ⟨56, true, (366759/1000000)⟩, ⟨39, true, (90787/200000)⟩, ⟨34, true, (166753/500000)⟩, ⟨235, false, (633507/1000000)⟩, ⟨379, true, (106893/500000)⟩, ⟨469, true, (114239/500000)⟩, ⟨234, true, (153459/1000000)⟩, ⟨47, true, (192219/1000000)⟩, ⟨146, true, (14691/125000)⟩, ⟨346, true, (4723/40000)⟩, ⟨269, true, (144127/1000000)⟩, ⟨69, true, (29813/125000)⟩, ⟨127, true, (322077/1000000)⟩, ⟨189, true, (141143/500000)⟩, ⟨15, true, (115031/1000000)⟩, ⟨148, true, (49907/200000)⟩, ⟨389, true, (77983/500000)⟩, ⟨358, true, (133793/1000000)⟩, ⟨139, true, (10221/25000)⟩, ⟨25, true, (122997/250000)⟩, ⟨137, true, (233847/500000)⟩, ⟨37, false, (627687/1000000)⟩, ⟨159, false, (249/1000)⟩, ⟨23, false, (249/1000)⟩, ⟨459, false, (1329069793/2761000000)⟩, ⟨145, false, (31657/55000)⟩, ⟨129, false, (65273183/125500000)⟩, ⟨125, false, (26215380153/31500500000)⟩, ⟨249, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨45, false, (69/100)⟩, ⟨35, false, (220/251)⟩, ⟨25, false, (69/100)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (23343/55000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked106 : references state105 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 21, 22, 25, 26, 27, 28, 30, 32, 34, 35, 36, 38, 39, 40, 42, 44, 45, 47, 48, 49, 50, 51, 56, 57, 58, 64, 70, 75, 88, 89, 90, 91, 92, 93, 94, 95, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121] = some kept106 := by decide +kernel

def steps106 : List Step := [⟨.barycentric ⟨(2,4,9), 6, 3,8, false⟩, [55, 32, 37, 71, 73, 67, 43], ⟨368, true, (623/6250)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 3,4, false⟩, [55, 10, 40, 70, 34, 19, 69], ⟨347, true, (88727/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,2, false⟩, [16, 11, 49, 14, 82, 48, 81], ⟨27, true, (15567/50000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 0,1, true⟩, [26, 63, 34, 15, 19, 44, 78], ⟨17, true, (102673/1000000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 3,5, false⟩, [28, 14, 69, 70, 29, 26], ⟨356, true, (164113/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 0,3, false⟩, [56, 65, 68, 16, 34, 83, 33], ⟨37, true, (1341/3125)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 3,1, true⟩, [57, 66, 69, 17, 74, 31, 51], ⟨137, true, (46943/100000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 3,6, true⟩, [58, 67, 70, 18, 43, 2, 72], ⟨367, true, (111583/1000000)⟩⟩]
def state106 : List Endpoint := [⟨367, true, (111583/1000000)⟩, ⟨137, true, (46943/100000)⟩, ⟨37, true, (1341/3125)⟩, ⟨356, true, (164113/1000000)⟩, ⟨17, true, (102673/1000000)⟩, ⟨27, true, (15567/50000)⟩, ⟨347, true, (88727/500000)⟩, ⟨368, true, (623/6250)⟩] ++ kept106
theorem checked106 : replayWithCorners facts clauses kept106 steps106 = some state106 := by
  decide +kernel

def steps107 : List Step := [⟨.barycentric ⟨(4,5,9), 7, 1,6, false⟩, [59, 68, 71, 19, 43, 29, 18], ⟨167, true, (95281/500000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 1,8, false⟩, [60, 69, 72, 20, 51, 29, 49], ⟨178, true, (79313/250000)⟩⟩, ⟨.polynomial 109, [55, 25], ⟨149, true, (28203/125000)⟩⟩, ⟨.polynomial 64, [8, 87, 80], ⟨25, true, (24867/50000)⟩⟩, ⟨.polynomial 120, [17, 50, 77], ⟨39, true, (455289/1000000)⟩⟩, ⟨.polynomial 96, [47, 89, 24], ⟨45, true, (194509/500000)⟩⟩, ⟨.polynomial 65, [91, 88, 21], ⟨48, true, (165213/500000)⟩⟩, ⟨.polynomial 110, [42, 89, 21], ⟨58, true, (697529/1000000)⟩⟩]
def state107 : List Endpoint := [⟨58, true, (697529/1000000)⟩, ⟨48, true, (165213/500000)⟩, ⟨45, true, (194509/500000)⟩, ⟨39, true, (455289/1000000)⟩, ⟨25, true, (24867/50000)⟩, ⟨149, true, (28203/125000)⟩, ⟨178, true, (79313/250000)⟩, ⟨167, true, (95281/500000)⟩] ++ state106
theorem checked107 : replayWithCorners facts clauses state106 steps107 = some state107 := by
  decide +kernel

def steps108 : List Step := [⟨.polynomial 67, [18, 86, 11], ⟨235, true, (386027/1000000)⟩⟩, ⟨.polynomial 69, [88, 87, 17], ⟨245, true, (385167/1000000)⟩⟩, ⟨.polynomial 71, [87, 57, 27], ⟨125, true, (63647/125000)⟩⟩, ⟨.polynomial 117, [31, 12, 28], ⟨135, true, (177259/250000)⟩⟩, ⟨.polynomial 73, [32, 51, 80], ⟨359, true, (452293/1000000)⟩⟩, ⟨.polynomial 74, [87, 86, 31], ⟨139, true, (411159/1000000)⟩⟩, ⟨.polynomial 75, [31, 83, 13], ⟨156, true, (377661/1000000)⟩⟩, ⟨.polynomial 4, [103, 67, 101, 96, 53], ⟨38, true, (121521/1000000)⟩⟩]
def state108 : List Endpoint := [⟨38, true, (121521/1000000)⟩, ⟨156, true, (377661/1000000)⟩, ⟨139, true, (411159/1000000)⟩, ⟨359, true, (452293/1000000)⟩, ⟨135, true, (177259/250000)⟩, ⟨125, true, (63647/125000)⟩, ⟨245, true, (385167/1000000)⟩, ⟨235, true, (386027/1000000)⟩] ++ state107
theorem checked108 : replayWithCorners facts clauses state107 steps108 = some state108 := by
  decide +kernel

def steps109 : List Step := [⟨.polynomial 5, [41, 68, 97, 4, 54], ⟨138, true, (136497/1000000)⟩⟩, ⟨.polynomial 78, [43, 0, 92, 5, 40], ⟨358, true, (17097/125000)⟩⟩, ⟨.polynomial 129, [6, 91, 5, 92, 50], ⟨356, true, (32887/200000)⟩⟩, ⟨.polynomial 79, [1, 92, 6, 26, 30], ⟨389, true, (80117/500000)⟩⟩, ⟨.polynomial 6, [106, 97, 104, 11, 87], ⟨357, true, (4549/31250)⟩⟩, ⟨.polynomial 99, [15, 98, 105, 11, 88], ⟨457, true, (52173/500000)⟩⟩, ⟨.polynomial 125, [71, 1, 106, 10, 88], ⟨157, true, (1474/15625)⟩⟩, ⟨.polynomial 130, [109, 92, 107, 4, 35], ⟨357, true, (14629/100000)⟩⟩]
def state109 : List Endpoint := [⟨357, true, (14629/100000)⟩, ⟨157, true, (1474/15625)⟩, ⟨457, true, (52173/500000)⟩, ⟨357, true, (4549/31250)⟩, ⟨389, true, (80117/500000)⟩, ⟨356, true, (32887/200000)⟩, ⟨358, true, (17097/125000)⟩, ⟨138, true, (136497/1000000)⟩] ++ state108
theorem checked109 : replayWithCorners facts clauses state108 steps109 = some state109 := by
  decide +kernel

def kept110 : List Endpoint := [⟨357, true, (14629/100000)⟩, ⟨157, true, (1474/15625)⟩, ⟨457, true, (52173/500000)⟩, ⟨389, true, (80117/500000)⟩, ⟨356, true, (32887/200000)⟩, ⟨38, true, (121521/1000000)⟩, ⟨156, true, (377661/1000000)⟩, ⟨139, true, (411159/1000000)⟩, ⟨359, true, (452293/1000000)⟩, ⟨135, true, (177259/250000)⟩, ⟨125, true, (63647/125000)⟩, ⟨245, true, (385167/1000000)⟩, ⟨58, true, (697529/1000000)⟩, ⟨48, true, (165213/500000)⟩, ⟨45, true, (194509/500000)⟩, ⟨39, true, (455289/1000000)⟩, ⟨25, true, (24867/50000)⟩, ⟨149, true, (28203/125000)⟩, ⟨178, true, (79313/250000)⟩, ⟨167, true, (95281/500000)⟩, ⟨367, true, (111583/1000000)⟩, ⟨137, true, (46943/100000)⟩, ⟨37, true, (1341/3125)⟩, ⟨17, true, (102673/1000000)⟩, ⟨27, true, (15567/50000)⟩, ⟨347, true, (88727/500000)⟩, ⟨368, true, (623/6250)⟩, ⟨456, true, (199167/1000000)⟩, ⟨16, true, (100717/1000000)⟩, ⟨236, true, (64457/500000)⟩, ⟨56, false, (21829/40000)⟩, ⟨568, true, (23777/100000)⟩, ⟨179, true, (7907/62500)⟩, ⟨78, false, (9709/15625)⟩, ⟨135, false, (106831/125000)⟩, ⟨13, true, (115031/1000000)⟩, ⟨345, true, (18169/125000)⟩, ⟨59, true, (35787/250000)⟩, ⟨359, false, (698697/1000000)⟩, ⟨139, false, (131363/200000)⟩, ⟨568, false, (13023/31250)⟩, ⟨56, true, (366759/1000000)⟩, ⟨379, true, (106893/500000)⟩, ⟨37, false, (627687/1000000)⟩, ⟨159, false, (249/1000)⟩, ⟨23, false, (249/1000)⟩, ⟨459, false, (1329069793/2761000000)⟩, ⟨145, false, (31657/55000)⟩, ⟨129, false, (65273183/125500000)⟩, ⟨58, false, (220/251)⟩, ⟨45, false, (69/100)⟩, ⟨35, false, (220/251)⟩, ⟨25, false, (69/100)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨124, true, (23343/55000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked110 : references state109 [0, 1, 2, 4, 5, 8, 9, 10, 11, 12, 13, 14, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 28, 29, 30, 31, 32, 33, 34, 36, 38, 40, 45, 46, 48, 50, 51, 55, 56, 58, 59, 63, 80, 81, 82, 83, 84, 85, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 104, 105, 106, 107, 108, 109, 110, 111, 112] = some kept110 := by decide +kernel

def steps110 : List Step := [⟨.polynomial 100, [68, 31, 12, 54, 30], ⟨578, true, (159389/1000000)⟩⟩, ⟨.polynomial 112, [72, 18, 68, 65, 49], ⟨14, true, (58117/500000)⟩⟩, ⟨.polynomial 13, [37, 57, 69, 11, 41], ⟨15, true, (116681/1000000)⟩⟩, ⟨.polynomial 131, [44, 29, 69, 7, 43], ⟨36, true, (124421/1000000)⟩⟩, ⟨.polynomial 102, [30, 41, 7, 45, 62, 16, 55], ⟨689, true, (78669/500000)⟩⟩, ⟨.polynomial 17, [60, 1, 12, 46, 13, 33, 39], ⟨69, true, (121641/500000)⟩⟩, ⟨.polynomial 132, [61, 28, 13, 74, 14, 29, 40], ⟨79, true, (36443/250000)⟩⟩, ⟨.polynomial 115, [61, 12, 27, 19, 7, 73, 40], ⟨356, true, (8267/50000)⟩⟩]
def state110 : List Endpoint := [⟨356, true, (8267/50000)⟩, ⟨79, true, (36443/250000)⟩, ⟨69, true, (121641/500000)⟩, ⟨689, true, (78669/500000)⟩, ⟨36, true, (124421/1000000)⟩, ⟨15, true, (116681/1000000)⟩, ⟨14, true, (58117/500000)⟩, ⟨578, true, (159389/1000000)⟩] ++ kept110
theorem checked110 : replayWithCorners facts clauses kept110 steps110 = some state110 := by
  decide +kernel

def steps111 : List Step := [⟨.polynomial 88, [22, 34, 65, 4, 21, 0, 57], ⟨346, true, (119773/1000000)⟩⟩, ⟨.polynomial 114, [7, 29, 37, 34, 78, 30, 52], ⟨146, true, (3709/31250)⟩⟩, ⟨.polynomial 121, [51, 52, 64, 25, 78, 68, 48], ⟨67, true, (463/2500)⟩⟩, ⟨.polynomial 126, [81, 67, 48, 36, 26, 13, 49], ⟨47, true, (7869/40000)⟩⟩, ⟨.polynomial 28, [21, 68, 67, 37, 19, 14, 50], ⟨147, true, (897/5000)⟩⟩, ⟨.polynomial 37, [70, 6, 25, 69, 26, 66, 63], ⟨789, true, (158197/1000000)⟩⟩, ⟨.polynomial 38, [25, 46, 24, 70, 78, 67, 61], ⟨279, true, (47101/200000)⟩⟩, ⟨.polynomial 39, [51, 47, 24, 71, 76, 68, 62], ⟨379, true, (107543/500000)⟩⟩]
def state111 : List Endpoint := [⟨379, true, (107543/500000)⟩, ⟨279, true, (47101/200000)⟩, ⟨789, true, (158197/1000000)⟩, ⟨147, true, (897/5000)⟩, ⟨47, true, (7869/40000)⟩, ⟨67, true, (463/2500)⟩, ⟨146, true, (3709/31250)⟩, ⟨346, true, (119773/1000000)⟩] ++ state110
theorem checked111 : replayWithCorners facts clauses state110 steps111 = some state111 := by
  decide +kernel

def steps112 : List Step := [⟨.polynomial 127, [22, 72, 6, 69, 43, 48, 63], ⟨679, true, (61987/500000)⟩⟩, ⟨.polynomial 105, [62, 33, 68], ⟨235, false, (125631/200000)⟩⟩, ⟨.polynomial 44, [6, 86, 20], ⟨45, true, (394071/1000000)⟩⟩, ⟨.polynomial 45, [87, 8, 73], ⟨56, true, (232/625)⟩⟩, ⟨.polynomial 123, [0, 86, 51], ⟨58, true, (70197/100000)⟩⟩, ⟨.polynomial 47, [87, 15, 16], ⟨89, true, (24681/50000)⟩⟩, ⟨.polynomial 48, [51, 85, 14], ⟨235, true, (193627/500000)⟩⟩, ⟨.polynomial 52, [85, 8, 76], ⟨259, true, (84301/200000)⟩⟩]
def state112 : List Endpoint := [⟨259, true, (84301/200000)⟩, ⟨235, true, (193627/500000)⟩, ⟨89, true, (24681/50000)⟩, ⟨58, true, (70197/100000)⟩, ⟨56, true, (232/625)⟩, ⟨45, true, (394071/1000000)⟩, ⟨235, false, (125631/200000)⟩, ⟨679, true, (61987/500000)⟩] ++ state111
theorem checked112 : replayWithCorners facts clauses state111 steps112 = some state112 := by
  decide +kernel

def kept113 : List Endpoint := [⟨259, true, (84301/200000)⟩, ⟨235, true, (193627/500000)⟩, ⟨89, true, (24681/50000)⟩, ⟨58, true, (70197/100000)⟩, ⟨56, true, (232/625)⟩, ⟨45, true, (394071/1000000)⟩, ⟨235, false, (125631/200000)⟩, ⟨679, true, (61987/500000)⟩, ⟨379, true, (107543/500000)⟩, ⟨279, true, (47101/200000)⟩, ⟨789, true, (158197/1000000)⟩, ⟨147, true, (897/5000)⟩, ⟨67, true, (463/2500)⟩, ⟨346, true, (119773/1000000)⟩, ⟨356, true, (8267/50000)⟩, ⟨36, true, (124421/1000000)⟩, ⟨15, true, (116681/1000000)⟩, ⟨578, true, (159389/1000000)⟩, ⟨357, true, (14629/100000)⟩, ⟨157, true, (1474/15625)⟩, ⟨457, true, (52173/500000)⟩, ⟨139, true, (411159/1000000)⟩, ⟨359, true, (452293/1000000)⟩, ⟨245, true, (385167/1000000)⟩, ⟨48, true, (165213/500000)⟩, ⟨25, true, (24867/50000)⟩, ⟨178, true, (79313/250000)⟩, ⟨167, true, (95281/500000)⟩, ⟨137, true, (46943/100000)⟩, ⟨37, true, (1341/3125)⟩, ⟨27, true, (15567/50000)⟩, ⟨56, false, (21829/40000)⟩, ⟨135, false, (106831/125000)⟩, ⟨159, false, (249/1000)⟩, ⟨459, false, (1329069793/2761000000)⟩, ⟨35, false, (220/251)⟩, ⟨25, false, (69/100)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked113 : references state112 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 15, 16, 20, 21, 23, 24, 25, 26, 31, 32, 35, 37, 40, 42, 43, 45, 46, 48, 54, 58, 68, 70, 75, 76, 77, 78, 79, 80, 82, 83, 84, 85, 86, 87, 89, 90, 91, 92, 93, 94, 95, 96] = some kept113 := by decide +kernel

def steps113 : List Step := [⟨.polynomial 118, [18, 28, 19], ⟨135, true, (88757/125000)⟩⟩, ⟨.polynomial 106, [33, 23, 34], ⟨139, false, (130271/200000)⟩⟩, ⟨.polynomial 53, [20, 10, 39], ⟨359, true, (56797/125000)⟩⟩, ⟨.polynomial 55, [23, 14, 22], ⟨145, true, (189041/500000)⟩⟩, ⟨.polynomial 107, [24, 44, 41], ⟨459, true, (145173/500000)⟩⟩, ⟨.polynomial 56, [24, 43, 32], ⟨156, true, (188949/500000)⟩⟩, ⟨.polynomial 93, [25, 23, 32], ⟨158, true, (570977/1000000)⟩⟩, ⟨.polynomial 128, [45, 44, 14], ⟨569, true, (154987/500000)⟩⟩]
def state113 : List Endpoint := [⟨569, true, (154987/500000)⟩, ⟨158, true, (570977/1000000)⟩, ⟨156, true, (188949/500000)⟩, ⟨459, true, (145173/500000)⟩, ⟨145, true, (189041/500000)⟩, ⟨359, true, (56797/125000)⟩, ⟨139, false, (130271/200000)⟩, ⟨135, true, (88757/125000)⟩] ++ kept113
theorem checked113 : replayWithCorners facts clauses kept113 steps113 = some state113 := by
  decide +kernel

def steps114 : List Step := [⟨.polynomial 57, [25, 45, 18], ⟨589, true, (205293/500000)⟩⟩, ⟨.polynomial 119, [32, 15], ⟨345, true, (74331/500000)⟩⟩, ⟨.polynomial 60, [6], ⟨134, false, (310959/500000)⟩⟩, ⟨.polynomial 61, [1], ⟨135, false, (425669/500000)⟩⟩, ⟨.polynomial 61, [11], ⟨345, false, (36243/125000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 4,5, false⟩, [49, 58, 63, 43, 18, 36], ⟨457, true, (105027/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [49, 28, 18, 29, 63, 35, 53], ⟨169, true, (113871/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 5,1, false⟩, [50, 33, 65, 44, 31, 14], ⟨157, true, (47407/500000)⟩⟩]
def state114 : List Endpoint := [⟨157, true, (47407/500000)⟩, ⟨169, true, (113871/500000)⟩, ⟨457, true, (105027/1000000)⟩, ⟨345, false, (36243/125000)⟩, ⟨135, false, (425669/500000)⟩, ⟨134, false, (310959/500000)⟩, ⟨345, true, (74331/500000)⟩, ⟨589, true, (205293/500000)⟩] ++ state113
theorem checked114 : replayWithCorners facts clauses state113 steps114 = some state114 := by
  decide +kernel

def steps115 : List Step := [⟨.barycentric ⟨(0,6,5), 7, 3,5, false⟩, [47, 54, 28, 66, 68, 30], ⟨357, true, (36611/250000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 3,5, true⟩, [5, 1, 45, 0, 5], ⟨357, false, (143547/500000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 3,5, false⟩, [16, 3, 59, 60, 17, 15], ⟨356, true, (10391/62500)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 3,1, true⟩, [53, 56, 59, 5, 63, 18, 40], ⟨137, true, (235733/500000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 3,6, true⟩, [54, 57, 60, 6, 33, 1, 61], ⟨367, true, (4493/40000)⟩⟩]
def state115 : List Endpoint := [⟨367, true, (4493/40000)⟩, ⟨137, true, (235733/500000)⟩, ⟨356, true, (10391/62500)⟩, ⟨357, false, (143547/500000)⟩, ⟨357, true, (36611/250000)⟩] ++ state114
theorem checked115 : replayWithCorners facts clauses state114 steps115 = some state115 := by
  decide +kernel

def factor0 : Polynomial := [(-1,[4, 11]), (1,[0, 4]), (1,[10]), (-1,[0, 10]), ((-70197/100000),[])]
def factor1 : Polynomial := [(1,[10, 13]), (-1,[0, 10]), (-1,[11, 12]), (1,[0, 12]), ((-24681/50000),[])]
def factor2 : Polynomial := [(1,[2]), (-1,[1]), ((-193627/500000),[])]
def factor3 : Polynomial := [(1,[4, 13]), (-1,[1, 13]), (-1,[12]), (1,[1]), ((-84301/200000),[])]
def factor4 : Polynomial := [(-1,[5]), (1,[2, 5]), (-1,[2, 3]), ((310959/500000),[])]
def factor5 : Polynomial := [(1,[4, 13]), (-1,[2, 13]), (-1,[12]), (1,[2]), ((-56797/125000),[])]
def factor6 : Polynomial := [(1,[2, 13]), (1,[5, 12]), (-1,[2, 5]), ((-411159/1000000),[])]
def factor7 : Polynomial := [(-1,[10, 13]), (1,[10]), (1,[4, 13]), (1,[11, 12]), (-1,[4, 11]), (-1,[12]), ((-205293/500000),[])]
def factor8 : Polynomial := [(-1,[4, 11]), (-1,[5, 10]), (1,[4, 5]), (1,[10]), ((-570977/1000000),[])]
def factor9 : Polynomial := [(1,[4, 13]), (-1,[3, 4]), (-1,[13]), (-1,[12]), ((354827/500000),[]), (1,[3, 12])]
def factor10 : Polynomial := [(-1,[6, 13]), (1,[6]), (1,[4, 13]), (1,[7, 12]), (-1,[4, 7]), (-1,[12]), ((-154987/500000),[])]
def factor11 : Polynomial := [(-1,[4, 7]), (-1,[5, 6]), (1,[4, 5]), (1,[6]), ((-188949/500000),[])]
def factor12 : Polynomial := [(1,[2, 9]), (1,[5, 8]), (-1,[2, 5]), ((-235733/500000),[])]
def factor13 : Polynomial := [(1,[4, 9]), (-1,[2, 9]), (-1,[8]), (1,[2]), ((-36611/250000),[])]
def factor14 : Polynomial := [(-1,[4, 9]), (1,[2, 9]), (1,[8]), (-1,[2]), ((143547/500000),[])]
def factor15 : Polynomial := [(1,[8, 13]), (-1,[1, 13]), (-1,[9, 12]), (1,[1, 9]), ((-47101/200000),[])]
def factor16 : Polynomial := [(1,[9]), (1,[5, 8]), (-1,[5]), (-1,[3, 8]), ((-897/5000),[])]
def factor17 : Polynomial := [(-1,[4, 7]), (1,[1, 7]), (1,[6]), (-1,[1]), ((-93/1000),[])]
def factor18 : Polynomial := [(-1,[6, 13]), (1,[2, 13]), (1,[7, 12]), (-1,[2, 7]), ((-93/1000),[])]
def factor19 : Polynomial := [(1,[8, 13]), (-1,[3, 8]), (-1,[13]), (-1,[9, 12]), (1,[9]), (1,[3, 12]), ((-93/1000),[])]
def factor20 : Polynomial := [(-1,[7]), (1,[0]), (1,[3, 6]), (-1,[0, 6]), ((-93/1000),[])]
def factor21 : Polynomial := [(1,[2]),(-1,[4])]
def factor22 : Polynomial := [(1,[3]), (-1,[11]), (-1,[2, 3]), (1,[2, 11]), ((-93/1000),[])]
def factor23 : Polynomial := [(1,[3]), (-1,[11]), (-1,[3, 4]), (1,[4, 11]), ((-93/1000),[])]
def factor24 : Polynomial := [(1,[4]), (-1,[12]), (-1,[4, 5]), (1,[5, 12]), ((-93/1000),[])]
def factor25 : Polynomial := [(1,[5, 12]), (-1,[0, 12]), ((-93/1000),[])]
def factor26 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor27 : Polynomial := [(1,[3]),(-1,[3,1]),(-93/250,[])]
def factor28 : Polynomial := [(1,[4]),(-1,[4,0]),(-93/250,[])]
namespace CoordinateRelation29
def terms : SignedPoly := [(1,[(2,3,1)]),(-1,[(2,3,4)])]
end CoordinateRelation29
def factor29 : Polynomial := [(1,[2, 5]), (-1,[1, 5]), (-1,[2, 3]), (1,[1, 3])]
def factor30 : Polynomial := [(-1,[0, 1]), (1,[0, 2]), ((-93/1000),[])]
def factor31 : Polynomial := [(1,[1]), (-1,[0, 1]), (1,[0, 4]), ((-24867/50000),[])]
def factor32 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor33 : Polynomial := [(-1,[11]), (1,[0]), (1,[3, 10]), (-1,[0, 10]), ((-165213/500000),[])]
def factor34 : Polynomial := [(1,[5, 12]), (-1,[0, 12]), ((-93/1000),[])]
def factor35 : Polynomial := [(1,[2, 11]), (-1,[1, 11]), ((-93/1000),[])]
def factor36 : Polynomial := [(-1,[11]), (1,[2, 11]), (1,[3, 10]), (-1,[2, 3]), ((-93/1000),[])]
def factor37 : Polynomial := [((-88757/125000),[]), (1,[2]), (1,[3, 4]), (-1,[2, 3])]
def factor38 : Polynomial := [(1,[4, 13]), (1,[5, 12]), (-1,[4, 5]), (-1,[12]), ((-93/1000),[])]
def factor39 : Polynomial := [(-1,[6, 9]), (1,[2, 9]), (1,[7, 8]), (-1,[2, 7]), ((-4493/40000),[])]
def factor40 : Polynomial := [(-1,[6, 9]), (1,[6]), (1,[4, 9]), (1,[7, 8]), (-1,[4, 7]), (-1,[8]), ((-93/1000),[])]
def factor41 : Polynomial := [(1,[4, 7]), (-1,[2, 7]), (-1,[6]), (1,[2]), ((-10391/62500),[])]
def factor42 : Polynomial := [(-1,[4, 7]), (1,[0, 4]), (1,[6]), (-1,[0, 6]), ((-232/625),[])]
def factor43 : Polynomial := [(-1,[6, 11]), (1,[0, 6]), (1,[7, 10]), (-1,[0, 10]), ((-93/1000),[])]
def factor44 : Polynomial := [(1,[2, 11]), (-1,[1, 11]), ((-93/1000),[])]
def factor45 : Polynomial := [(-1,[8, 13]), (1,[8]), (1,[4, 13]), (1,[9, 12]), (-1,[4, 9]), (-1,[12]), ((-93/1000),[])]
def factor46 : Polynomial := [(1,[5]),(-1,[3])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13, factor14, factor15, factor16, factor17, factor18, factor19, factor20, factor21, factor22, factor23, factor24, factor25, factor26, factor27, factor28, factor29, factor30, factor31, factor32, factor33, factor34, factor35, factor36, factor37, factor38, factor39, factor40, factor41, factor42, factor43, factor44, factor45, factor46]
theorem coordinateFactors_hold (p : UpperPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state115, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
  · have he := hb (⟨58, true, (70197/100000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,5,8) false hs (by decide) (by decide +kernel)
    change (((70197/100000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,5,8)) at he
    rw [← hsg] at he
    unfold factor0
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨89, true, (24681/50000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,8,9) true hs (by decide) (by decide +kernel)
    change (((24681/50000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,8,9)) at he
    rw [← hsg] at he
    unfold factor1
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨235, true, (193627/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,5) true hs (by decide) (by decide +kernel)
    change (((193627/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,5)) at he
    rw [← hsg] at he
    unfold factor2
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨259, true, (84301/200000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,5,9) true hs (by decide) (by decide +kernel)
    change (((84301/200000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,5,9)) at he
    rw [← hsg] at he
    unfold factor3
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨134, false, (310959/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,1) true hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (3,4,1)) ≤ (((310959/500000):ℚ):ℝ) at he
    rw [← hsg] at he
    unfold factor4
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨359, true, (56797/125000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,5,9) true hs (by decide) (by decide +kernel)
    change (((56797/125000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,5,9)) at he
    rw [← hsg] at he
    unfold factor5
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨139, true, (411159/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,1,9) false hs (by decide) (by decide +kernel)
    change (((411159/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,1,9)) at he
    rw [← hsg] at he
    unfold factor6
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨589, true, (205293/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,8,9) false hs (by decide) (by decide +kernel)
    change (((205293/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,8,9)) at he
    rw [← hsg] at he
    unfold factor7
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨158, true, (570977/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,1,8) true hs (by decide) (by decide +kernel)
    change (((570977/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,1,8)) at he
    rw [← hsg] at he
    unfold factor8
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨459, true, (145173/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,5,9) true hs (by decide) (by decide +kernel)
    change (((145173/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,5,9)) at he
    rw [← hsg] at he
    unfold factor9
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨569, true, (154987/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,6,9) false hs (by decide) (by decide +kernel)
    change (((154987/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,6,9)) at he
    rw [← hsg] at he
    unfold factor10
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨156, true, (188949/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,1,6) true hs (by decide) (by decide +kernel)
    change (((188949/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,1,6)) at he
    rw [← hsg] at he
    unfold factor11
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨137, true, (235733/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,1,7) false hs (by decide) (by decide +kernel)
    change (((235733/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,1,7)) at he
    rw [← hsg] at he
    unfold factor12
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨357, true, (36611/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,5,7) true hs (by decide) (by decide +kernel)
    change (((36611/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,5,7)) at he
    rw [← hsg] at he
    unfold factor13
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨357, false, (143547/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,5,7) true hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (3,5,7)) ≤ (((143547/500000):ℚ):ℝ) at he
    rw [← hsg] at he
    unfold factor14
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨279, true, (47101/200000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,7,9) true hs (by decide) (by decide +kernel)
    change (((47101/200000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,7,9)) at he
    rw [← hsg] at he
    unfold factor15
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨147, true, (897/5000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,7) false hs (by decide) (by decide +kernel)
    change (((897/5000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,7)) at he
    rw [← hsg] at he
    unfold factor16
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨256, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,5,6) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,5,6)) at he
    rw [← hsg] at he
    unfold factor17
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨369, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,6,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,6,9)) at he
    rw [← hsg] at he
    unfold factor18
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨479, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,7,9) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,7,9)) at he
    rw [← hsg] at he
    unfold factor19
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨46, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,6) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,6)) at he
    rw [← hsg] at he
    unfold factor20
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.2.2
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
  · have he := p.projected_budgets.2.t7
    unfold factor24
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t8
    unfold factor25
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t1
    unfold factor26
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.simple_cap_costs.1
    unfold factor27
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    nlinarith only [he]
  · have he := p.simple_cap_costs.2
    unfold factor28
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    nlinarith only [he]
  · have hr := signed_clause hs CoordinateRelation29.terms (by simpa [CoordinateRelation29.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.1) (by decide +kernel)
    have hrel := nonneg_of_index_clause (p := CoordinateRelation29.terms) hs (by decide +kernel) hr
    unfold factor29
    norm_num [CoordinateRelation29.terms,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]
  · have he := hb (⟨23, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,3) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,3)) at he
    rw [← hsg] at he
    unfold factor30
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨25, true, (24867/50000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,5) true hs (by decide) (by decide +kernel)
    change (((24867/50000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,5)) at he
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
  · have he := hb (⟨48, true, (165213/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,8) false hs (by decide) (by decide +kernel)
    change (((165213/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,8)) at he
    rw [← hsg] at he
    unfold factor33
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨19, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,9)) at he
    rw [← hsg] at he
    unfold factor34
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨238, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,8) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,8)) at he
    rw [← hsg] at he
    unfold factor35
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨348, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,8) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,8)) at he
    rw [← hsg] at he
    unfold factor36
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨345, false, (36243/125000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,5) true hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (3,4,5)) ≤ (((36243/125000):ℚ):ℝ) at he
    rw [← hsg] at he
    unfold factor37
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨159, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,1,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,1,9)) at he
    rw [← hsg] at he
    unfold factor38
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨367, true, (4493/40000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,6,7) false hs (by decide) (by decide +kernel)
    change (((4493/40000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,6,7)) at he
    rw [← hsg] at he
    unfold factor39
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨567, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,6,7) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,6,7)) at he
    rw [← hsg] at he
    unfold factor40
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨356, true, (10391/62500)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,5,6) true hs (by decide) (by decide +kernel)
    change (((10391/62500):ℚ):ℝ) ≤ areaVars W (areaIndex (3,5,6)) at he
    rw [← hsg] at he
    unfold factor41
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨56, true, (232/625)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,5,6) false hs (by decide) (by decide +kernel)
    change (((232/625):ℚ):ℝ) ≤ areaVars W (areaIndex (0,5,6)) at he
    rw [← hsg] at he
    unfold factor42
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨68, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,6,8) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,6,8)) at he
    rw [← hsg] at he
    unfold factor43
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.projected_budgets.2.t3
    unfold factor44
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := hb (⟨579, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,7,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,7,9)) at he
    rw [← hsg] at he
    unfold factor45
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.1
    unfold factor46
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]

def terminalBox : Box := [((17537/100000),(272451/500000)), ((16887/125000),(42337/100000)), ((570693/1000000),(408703/500000)), ((220019/500000),(645127/1000000)), ((570693/1000000),(408703/500000)), ((220019/500000),(107971/125000)), ((333863/1000000),(123231/200000)), ((24341/100000),(441423/1000000)), ((23141/62500),(20803/31250)), ((20709/31250),(864347/1000000)), ((80083/100000),1), ((135801/1000000),(160333/500000)), ((16887/125000),(182973/500000)), ((147623/200000),1)]

def box0 : Box := [((31/251),(31657/55000)), ((31/251),(489241/1000000)), ((510759/1000000),(220/251)), ((23343/55000),(405549/500000)), ((54501/100000),(220/251)), ((23343/55000),(220/251)), ((286437/1000000),(353199/500000)), ((43301/200000),(629477/1000000)), ((12097/62500),(730983/1000000)), ((258709/500000),(220/251)), ((360173/500000),1), ((31/251),(128593/250000)), ((31/251),(45499/100000)), ((4937/8000),1)]
def cutGroup0 : List Cut := [⟨0,10,true,(360173/500000)⟩, ⟨0,11,false,(128593/250000)⟩, ⟨1,13,true,(4937/8000)⟩, ⟨2,1,false,(489241/1000000)⟩, ⟨2,2,true,(510759/1000000)⟩, ⟨3,4,true,(54501/100000)⟩, ⟨3,12,false,(45499/100000)⟩, ⟨4,3,false,(405549/500000)⟩]
theorem cutCheck0 : refineBox coordinateFactors BoundsRpmmmmpmm.Stage0.terminalBox cutGroup0 = some box0 := by
  decide +kernel

def box1 : Box := [((31/251),(31657/55000)), ((31/251),(489241/1000000)), ((510759/1000000),(220/251)), ((23343/55000),(665401/1000000)), ((54501/100000),(220/251)), ((23343/55000),(220/251)), ((286437/1000000),(353199/500000)), ((43301/200000),(108977/200000)), ((12097/62500),(730983/1000000)), ((545151/1000000),(220/251)), ((360173/500000),1), ((31/251),(108217/250000)), ((31/251),(422119/1000000)), ((689113/1000000),1)]
def cutGroup1 : List Cut := [⟨5,12,false,(422119/1000000)⟩, ⟨6,13,true,(689113/1000000)⟩, ⟨7,11,false,(505717/1000000)⟩, ⟨8,11,false,(108217/250000)⟩, ⟨9,3,false,(665401/1000000)⟩, ⟨10,7,false,(294171/500000)⟩, ⟨11,7,false,(108977/200000)⟩, ⟨12,9,true,(545151/1000000)⟩]
theorem cutCheck1 : refineBox coordinateFactors box0 cutGroup1 = some box1 := by
  decide +kernel

def box2 : Box := [((31/251),(31657/55000)), ((31/251),(489241/1000000)), ((510759/1000000),(220/251)), ((23343/55000),(665401/1000000)), ((54501/100000),(220/251)), ((23343/55000),(220/251)), ((307763/1000000),(2141/3125)), ((43301/200000),(544119/1000000)), ((35901/100000),(730051/1000000)), ((122409/200000),(220/251)), ((360173/500000),1), ((31/251),(108217/250000)), ((31/251),(422119/1000000)), ((689113/1000000),1)]
def cutGroup2 : List Cut := [⟨13,8,false,(730051/1000000)⟩, ⟨14,8,true,(7573/31250)⟩, ⟨15,8,true,(35901/100000)⟩, ⟨16,9,true,(301909/500000)⟩, ⟨17,6,true,(307763/1000000)⟩, ⟨18,6,false,(2141/3125)⟩, ⟨19,9,true,(122409/200000)⟩, ⟨20,7,false,(544119/1000000)⟩]
theorem cutCheck2 : refineBox coordinateFactors box1 cutGroup2 = some box2 := by
  decide +kernel

def box3 : Box := [((31/251),(31657/55000)), ((62453/500000),(440939/1000000)), ((54501/100000),(828381/1000000)), ((425097/1000000),(665401/1000000)), ((54501/100000),(828381/1000000)), ((23343/55000),(434031/500000)), ((307763/1000000),(2141/3125)), ((43301/200000),(544119/1000000)), ((35901/100000),(730051/1000000)), ((122409/200000),(220/251)), ((360173/500000),1), ((31/251),(108217/250000)), ((62453/500000),(422119/1000000)), ((689113/1000000),1)]
def cutGroup3 : List Cut := [⟨21,2,true,(54501/100000)⟩, ⟨22,2,false,(828381/1000000)⟩, ⟨23,4,false,(828381/1000000)⟩, ⟨24,5,false,(434031/500000)⟩, ⟨25,12,true,(62453/500000)⟩, ⟨26,1,true,(62453/500000)⟩, ⟨27,1,false,(440939/1000000)⟩, ⟨27,3,true,(425097/1000000)⟩]
theorem cutCheck3 : refineBox coordinateFactors box2 cutGroup3 = some box3 := by
  decide +kernel

def box4 : Box := [((36393/250000),(137733/250000)), ((128721/1000000),(440939/1000000)), ((54501/100000),(828381/1000000)), ((425097/1000000),(665401/1000000)), ((54501/100000),(828381/1000000)), ((425097/1000000),(434031/500000)), ((307763/1000000),(2141/3125)), ((43301/200000),(544119/1000000)), ((35901/100000),(730051/1000000)), ((122409/200000),(220/251)), ((96839/125000),1), ((31/251),(13399/40000)), ((128721/1000000),(422119/1000000)), ((689113/1000000),1)]
def cutGroup4 : List Cut := [⟨28,0,false,(137733/250000)⟩, ⟨29,5,true,(425097/1000000)⟩, ⟨30,0,true,(661/5000)⟩, ⟨31,0,true,(36393/250000)⟩, ⟨32,1,true,(128721/1000000)⟩, ⟨33,11,false,(13399/40000)⟩, ⟨0,10,true,(96839/125000)⟩, ⟨34,12,true,(128721/1000000)⟩]
theorem cutCheck4 : refineBox coordinateFactors box3 cutGroup4 = some box4 := by
  decide +kernel

def box5 : Box := [((36393/250000),(137733/250000)), ((128721/1000000),(440939/1000000)), ((54501/100000),(412673/500000)), ((425097/1000000),(665401/1000000)), ((554137/1000000),(828381/1000000)), ((425097/1000000),(434031/500000)), ((307763/1000000),(2141/3125)), ((43301/200000),(544119/1000000)), ((35901/100000),(730051/1000000)), ((122409/200000),(220/251)), ((48479/62500),1), ((132921/1000000),(13399/40000)), ((128721/1000000),(74801/200000)), ((73063/100000),1)]
def cutGroup5 : List Cut := [⟨35,11,true,(132921/1000000)⟩, ⟨3,4,true,(275113/500000)⟩, ⟨3,12,false,(101719/250000)⟩, ⟨36,2,false,(412673/500000)⟩, ⟨36,10,true,(48479/62500)⟩, ⟨37,4,true,(554137/1000000)⟩, ⟨5,12,false,(74801/200000)⟩, ⟨6,13,true,(73063/100000)⟩]
theorem cutCheck5 : refineBox coordinateFactors box4 cutGroup5 = some box5 := by
  decide +kernel

def box6 : Box := [((36393/250000),(137733/250000)), ((128721/1000000),(440939/1000000)), ((54501/100000),(412673/500000)), ((425097/1000000),(162773/250000)), ((554137/1000000),(828381/1000000)), ((425097/1000000),(867079/1000000)), ((307763/1000000),(660671/1000000)), ((43301/200000),(65103/125000)), ((182113/500000),(681563/1000000)), ((122409/200000),(220/251)), ((48479/62500),1), ((132921/1000000),(13399/40000)), ((128721/1000000),(74801/200000)), ((73063/100000),1)]
def cutGroup6 : List Cut := [⟨9,3,false,(162773/250000)⟩, ⟨38,5,false,(867079/1000000)⟩, ⟨11,7,false,(65103/125000)⟩, ⟨39,6,false,(134731/200000)⟩, ⟨40,8,false,(171323/250000)⟩, ⟨41,6,false,(660671/1000000)⟩, ⟨13,8,false,(681563/1000000)⟩, ⟨15,8,true,(182113/500000)⟩]
theorem cutCheck6 : refineBox coordinateFactors box5 cutGroup6 = some box6 := by
  decide +kernel

def box7 : Box := [((36393/250000),(137733/250000)), ((128721/1000000),(440939/1000000)), ((554137/1000000),(412673/500000)), ((425097/1000000),(162773/250000)), ((554137/1000000),(412673/500000)), ((425097/1000000),(867079/1000000)), ((319657/1000000),(314221/500000)), ((230213/1000000),(123599/250000)), ((182113/500000),(681563/1000000)), ((643503/1000000),(220/251)), ((48479/62500),1), ((267/2000),(13399/40000)), ((128721/1000000),(74801/200000)), ((73063/100000),1)]
def cutGroup7 : List Cut := [⟨42,7,false,(123599/250000)⟩, ⟨43,7,true,(230213/1000000)⟩, ⟨17,6,true,(319657/1000000)⟩, ⟨18,6,false,(314221/500000)⟩, ⟨19,9,true,(643503/1000000)⟩, ⟨21,2,true,(554137/1000000)⟩, ⟨21,4,false,(412673/500000)⟩, ⟨44,11,true,(267/2000)⟩]
theorem cutCheck7 : refineBox coordinateFactors box6 cutGroup7 = some box7 := by
  decide +kernel

def box8 : Box := [((36393/250000),(13663/25000)), ((64587/500000),(428653/1000000)), ((554137/1000000),(410161/500000)), ((21359/50000),(162773/250000)), ((554137/1000000),(410161/500000)), ((425097/1000000),(86553/100000)), ((319657/1000000),(314221/500000)), ((230213/1000000),(123599/250000)), ((182113/500000),(681563/1000000)), ((643503/1000000),(220/251)), ((48479/62500),1), ((267/2000),(13399/40000)), ((64587/500000),(74801/200000)), ((73063/100000),1)]
def cutGroup8 : List Cut := [⟨22,2,false,(410161/500000)⟩, ⟨23,4,false,(410161/500000)⟩, ⟨24,5,false,(86553/100000)⟩, ⟨25,12,true,(64587/500000)⟩, ⟨26,1,true,(64587/500000)⟩, ⟨27,1,false,(428653/1000000)⟩, ⟨27,3,true,(21359/50000)⟩, ⟨28,0,false,(13663/25000)⟩]
theorem cutCheck8 : refineBox coordinateFactors box7 cutGroup8 = some box8 := by
  decide +kernel

def box9 : Box := [((17537/100000),(13663/25000)), ((134751/1000000),(428653/1000000)), ((554137/1000000),(410161/500000)), ((220019/500000),(162773/250000)), ((554333/1000000),(410161/500000)), ((21359/50000),(86553/100000)), ((319657/1000000),(314221/500000)), ((230213/1000000),(123599/250000)), ((182113/500000),(681563/1000000)), ((643503/1000000),(220/251)), ((80083/100000),1), ((267/2000),(160333/500000)), ((134751/1000000),(74801/200000)), ((73063/100000),1)]
def cutGroup9 : List Cut := [⟨29,5,true,(21359/50000)⟩, ⟨31,0,true,(17537/100000)⟩, ⟨31,4,true,(554333/1000000)⟩, ⟨32,1,true,(134751/1000000)⟩, ⟨33,3,true,(220019/500000)⟩, ⟨33,11,false,(160333/500000)⟩, ⟨0,10,true,(80083/100000)⟩, ⟨34,12,true,(134751/1000000)⟩]
theorem cutCheck9 : refineBox coordinateFactors box8 cutGroup9 = some box9 := by
  decide +kernel

def box10 : Box := [((17537/100000),(13663/25000)), ((134751/1000000),(428653/1000000)), ((554137/1000000),(204893/250000)), ((220019/500000),(645127/1000000)), ((570693/1000000),(410161/500000)), ((21359/50000),(864347/1000000)), ((319657/1000000),(314221/500000)), ((230213/1000000),(123599/250000)), ((182113/500000),(681563/1000000)), ((643503/1000000),(220/251)), ((80083/100000),1), ((135653/1000000),(160333/500000)), ((134751/1000000),(182973/500000)), ((147623/200000),1)]
def cutGroup10 : List Cut := [⟨35,11,true,(135653/1000000)⟩, ⟨3,4,true,(17383/31250)⟩, ⟨36,2,false,(204893/250000)⟩, ⟨37,4,true,(570693/1000000)⟩, ⟨5,12,false,(182973/500000)⟩, ⟨6,13,true,(147623/200000)⟩, ⟨9,3,false,(645127/1000000)⟩, ⟨38,5,false,(864347/1000000)⟩]
theorem cutCheck10 : refineBox coordinateFactors box9 cutGroup10 = some box10 := by
  decide +kernel

def box11 : Box := [((17537/100000),(13663/25000)), ((134751/1000000),(428653/1000000)), ((554137/1000000),(204893/250000)), ((220019/500000),(645127/1000000)), ((570693/1000000),(410161/500000)), ((21359/50000),(864347/1000000)), ((333863/1000000),(123231/200000)), ((24341/100000),(441423/1000000)), ((23141/62500),(20803/31250)), ((80899/125000),(864347/1000000)), ((80083/100000),1), ((135653/1000000),(160333/500000)), ((134751/1000000),(182973/500000)), ((147623/200000),1)]
def cutGroup11 : List Cut := [⟨45,9,false,(864347/1000000)⟩, ⟨12,9,true,(80899/125000)⟩, ⟨40,8,false,(20803/31250)⟩, ⟨15,8,true,(23141/62500)⟩, ⟨42,7,false,(441423/1000000)⟩, ⟨43,7,true,(24341/100000)⟩, ⟨17,6,true,(333863/1000000)⟩, ⟨18,6,false,(123231/200000)⟩]
theorem cutCheck11 : refineBox coordinateFactors box10 cutGroup11 = some box11 := by
  decide +kernel

def box12 : Box := [((17537/100000),(13663/25000)), ((134751/1000000),(428653/1000000)), ((570693/1000000),(408703/500000)), ((220019/500000),(645127/1000000)), ((570693/1000000),(408703/500000)), ((220019/500000),(107971/125000)), ((333863/1000000),(123231/200000)), ((24341/100000),(441423/1000000)), ((23141/62500),(20803/31250)), ((20709/31250),(864347/1000000)), ((80083/100000),1), ((135801/1000000),(160333/500000)), ((134751/1000000),(182973/500000)), ((147623/200000),1)]
def cutGroup12 : List Cut := [⟨19,9,true,(20709/31250)⟩, ⟨46,5,true,(220019/500000)⟩, ⟨21,2,true,(570693/1000000)⟩, ⟨21,4,false,(204893/250000)⟩, ⟨44,11,true,(135801/1000000)⟩, ⟨22,2,false,(408703/500000)⟩, ⟨23,4,false,(408703/500000)⟩, ⟨24,5,false,(107971/125000)⟩]
theorem cutCheck12 : refineBox coordinateFactors box11 cutGroup12 = some box12 := by
  decide +kernel

def cutGroup13 : List Cut := [⟨25,12,true,(16887/125000)⟩, ⟨26,1,true,(16887/125000)⟩, ⟨27,1,false,(42337/100000)⟩, ⟨28,0,false,(272451/500000)⟩]
theorem cutCheck13 : refineBox coordinateFactors box12 cutGroup13 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : UpperPlacement a h b c e f X) (hbox : BoundsRpmmmmpmm.Stage0.terminalBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state115, e.Holds (areaVars W)) :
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
  have hbox := refineBox_sound hbox hf cutCheck13
  exact hbox

theorem phaseOne_box (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 1 5)
    (hbox : BoundsRpmmmmpmm.Stage0.terminalBox.Holds (coords a h b c e f X))
    (hEHP : OrientHolds true (Bracket.eval W (4,1,6)))
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds false (Bracket.eval W (0,5,7)))
    (hAPR : OrientHolds false (Bracket.eval W (0,6,8)))
    (hBEP : OrientHolds true (Bracket.eval W (2,4,6)))
    (hBFP : OrientHolds false (Bracket.eval W (2,5,6)))
    (hCPS : OrientHolds false (Bracket.eval W (3,6,9)))
    (hEQS : OrientHolds true (Bracket.eval W (4,7,9))) : terminalBox.Holds (coords a h b c e f X) := by
  have hs := signs_hold p hc hbox hEHP hEHQ hAFP hAFQ hAPR hBEP hBFP hCPS hEQS
  have hx := p.domain.area_vars
  have hr := clauses_hold p hbox hs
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
  have hstate31 := replayWithCorners_sound hs hx hr hstate30 checked31
  have hstate32 := replayWithCorners_sound hs hx hr hstate31 checked32
  have hkept33 := retain_endpoints hstate32 retainChecked33
  have hstate33 := replayWithCorners_sound hs hx hr hkept33 checked33
  have hstate34 := replayWithCorners_sound hs hx hr hstate33 checked34
  have hstate35 := replayWithCorners_sound hs hx hr hstate34 checked35
  have hstate36 := replayWithCorners_sound hs hx hr hstate35 checked36
  have hkept37 := retain_endpoints hstate36 retainChecked37
  have hstate37 := replayWithCorners_sound hs hx hr hkept37 checked37
  have hstate38 := replayWithCorners_sound hs hx hr hstate37 checked38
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
  have hkept59 := retain_endpoints hstate58 retainChecked59
  have hstate59 := replayWithCorners_sound hs hx hr hkept59 checked59
  have hstate60 := replayWithCorners_sound hs hx hr hstate59 checked60
  have hstate61 := replayWithCorners_sound hs hx hr hstate60 checked61
  have hstate62 := replayWithCorners_sound hs hx hr hstate61 checked62
  have hstate63 := replayWithCorners_sound hs hx hr hstate62 checked63
  have hkept64 := retain_endpoints hstate63 retainChecked64
  have hstate64 := replayWithCorners_sound hs hx hr hkept64 checked64
  have hstate65 := replayWithCorners_sound hs hx hr hstate64 checked65
  have hstate66 := replayWithCorners_sound hs hx hr hstate65 checked66
  have hstate67 := replayWithCorners_sound hs hx hr hstate66 checked67
  have hstate68 := replayWithCorners_sound hs hx hr hstate67 checked68
  have hkept69 := retain_endpoints hstate68 retainChecked69
  have hstate69 := replayWithCorners_sound hs hx hr hkept69 checked69
  have hstate70 := replayWithCorners_sound hs hx hr hstate69 checked70
  have hstate71 := replayWithCorners_sound hs hx hr hstate70 checked71
  have hkept72 := retain_endpoints hstate71 retainChecked72
  have hstate72 := replayWithCorners_sound hs hx hr hkept72 checked72
  have hstate73 := replayWithCorners_sound hs hx hr hstate72 checked73
  have hstate74 := replayWithCorners_sound hs hx hr hstate73 checked74
  have hstate75 := replayWithCorners_sound hs hx hr hstate74 checked75
  have hstate76 := replayWithCorners_sound hs hx hr hstate75 checked76
  have hkept77 := retain_endpoints hstate76 retainChecked77
  have hstate77 := replayWithCorners_sound hs hx hr hkept77 checked77
  have hstate78 := replayWithCorners_sound hs hx hr hstate77 checked78
  have hstate79 := replayWithCorners_sound hs hx hr hstate78 checked79
  have hstate80 := replayWithCorners_sound hs hx hr hstate79 checked80
  have hstate81 := replayWithCorners_sound hs hx hr hstate80 checked81
  have hstate82 := replayWithCorners_sound hs hx hr hstate81 checked82
  have hkept83 := retain_endpoints hstate82 retainChecked83
  have hstate83 := replayWithCorners_sound hs hx hr hkept83 checked83
  have hstate84 := replayWithCorners_sound hs hx hr hstate83 checked84
  have hstate85 := replayWithCorners_sound hs hx hr hstate84 checked85
  have hstate86 := replayWithCorners_sound hs hx hr hstate85 checked86
  have hstate87 := replayWithCorners_sound hs hx hr hstate86 checked87
  have hkept88 := retain_endpoints hstate87 retainChecked88
  have hstate88 := replayWithCorners_sound hs hx hr hkept88 checked88
  have hstate89 := replayWithCorners_sound hs hx hr hstate88 checked89
  have hstate90 := replayWithCorners_sound hs hx hr hstate89 checked90
  have hstate91 := replayWithCorners_sound hs hx hr hstate90 checked91
  have hkept92 := retain_endpoints hstate91 retainChecked92
  have hstate92 := replayWithCorners_sound hs hx hr hkept92 checked92
  have hstate93 := replayWithCorners_sound hs hx hr hstate92 checked93
  have hstate94 := replayWithCorners_sound hs hx hr hstate93 checked94
  have hstate95 := replayWithCorners_sound hs hx hr hstate94 checked95
  have hkept96 := retain_endpoints hstate95 retainChecked96
  have hstate96 := replayWithCorners_sound hs hx hr hkept96 checked96
  have hstate97 := replayWithCorners_sound hs hx hr hstate96 checked97
  have hstate98 := replayWithCorners_sound hs hx hr hstate97 checked98
  have hstate99 := replayWithCorners_sound hs hx hr hstate98 checked99
  have hstate100 := replayWithCorners_sound hs hx hr hstate99 checked100
  have hkept101 := retain_endpoints hstate100 retainChecked101
  have hstate101 := replayWithCorners_sound hs hx hr hkept101 checked101
  have hstate102 := replayWithCorners_sound hs hx hr hstate101 checked102
  have hstate103 := replayWithCorners_sound hs hx hr hstate102 checked103
  have hstate104 := replayWithCorners_sound hs hx hr hstate103 checked104
  have hstate105 := replayWithCorners_sound hs hx hr hstate104 checked105
  have hkept106 := retain_endpoints hstate105 retainChecked106
  have hstate106 := replayWithCorners_sound hs hx hr hkept106 checked106
  have hstate107 := replayWithCorners_sound hs hx hr hstate106 checked107
  have hstate108 := replayWithCorners_sound hs hx hr hstate107 checked108
  have hstate109 := replayWithCorners_sound hs hx hr hstate108 checked109
  have hkept110 := retain_endpoints hstate109 retainChecked110
  have hstate110 := replayWithCorners_sound hs hx hr hkept110 checked110
  have hstate111 := replayWithCorners_sound hs hx hr hstate110 checked111
  have hstate112 := replayWithCorners_sound hs hx hr hstate111 checked112
  have hkept113 := retain_endpoints hstate112 retainChecked113
  have hstate113 := replayWithCorners_sound hs hx hr hkept113 checked113
  have hstate114 := replayWithCorners_sound hs hx hr hstate113 checked114
  have hstate115 := replayWithCorners_sound hs hx hr hstate114 checked115
  exact coordinate_bounds p hbox hs hstate115


end Stage0

namespace Stage1

def facts : List SFact := [Bracket.fact (5,2,7) false, Bracket.fact (0,4,6) false, Bracket.fact (7,8,9) false, Bracket.fact (7,3,9) false, Bracket.fact (6,8,9) true, Bracket.fact (1,7,8) false, Bracket.fact (5,7,8) true, Bracket.fact (5,6,8) true, Bracket.fact (4,6,9) false, Bracket.fact (2,7,8) false, Bracket.fact (2,6,8) false, Bracket.fact (2,1,7) false, Bracket.fact (2,1,6) false, Bracket.fact (2,4,7) true, Bracket.fact (0,7,9) true, Bracket.fact (0,7,8) false, Bracket.fact (0,6,9) true, Bracket.fact (0,4,7) true, Bracket.fact (0,3,7) true, Bracket.fact (0,3,6) true, Bracket.fact (4,1,6) true, Bracket.fact (4,1,7) false, Bracket.fact (0,5,6) false, Bracket.fact (0,5,7) false, Bracket.fact (0,6,8) false, Bracket.fact (2,4,6) true, Bracket.fact (2,5,6) false, Bracket.fact (3,6,9) false, Bracket.fact (4,7,9) true] ++ base

theorem signs_hold (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 1 5)
    (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
    (hEHP : OrientHolds true (Bracket.eval W (4,1,6)))
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds false (Bracket.eval W (0,5,7)))
    (hAPR : OrientHolds false (Bracket.eval W (0,6,8)))
    (hBEP : OrientHolds true (Bracket.eval W (2,4,6)))
    (hBFP : OrientHolds false (Bracket.eval W (2,5,6)))
    (hCPS : OrientHolds false (Bracket.eval W (3,6,9)))
    (hEQS : OrientHolds true (Bracket.eval W (4,7,9))) : AllHold (SFact.Holds W) facts := by
  have hP := p.upper_in_radial_octagon 0 p.upperP
  have hQ := p.upper_in_radial_octagon 1 p.upperQ
  let tb0 := Bracket.fact (4,1,6) true :: Bracket.fact (4,1,7) false :: Bracket.fact (0,5,6) false :: Bracket.fact (0,5,7) false :: Bracket.fact (0,6,8) false :: Bracket.fact (2,4,6) true :: Bracket.fact (2,5,6) false :: Bracket.fact (3,6,9) false :: Bracket.fact (4,7,9) true :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,6) true hEHP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) false hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) false hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,7) false hAFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,8) false hAPR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,4,6) true hBEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,5,6) false hBFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,6,9) false hCPS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,7,9) true hEQS, base_holds p hc⟩⟩⟩⟩⟩⟩⟩⟩⟩
  have hf0 : SFact.Holds W (Bracket.fact (0,3,6) true) := by
    apply Bracket.fact_intro (0,3,6) true
    have hl := p.domain.abs_clearance (a := 0) (b := 3) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 6 false
            [(-1,[2, 7]), (1,[0, 2]), (-1,[0, 6])] ((32259376663/500000000000))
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
            [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((-26897288061/100000000000))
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
            [(-1,[9]), (1,[0]), (1,[3, 8]), (-1,[0, 8])] ((-63833273/1250000000))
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
            [(-1,[6, 13]), (1,[0, 6]), (1,[7, 12]), (-1,[0, 12])] ((-78486270803/1000000000000))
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
            [(1,[8, 11]), (-1,[0, 8]), (-1,[9, 10]), (1,[0, 10])] ((-44337821699/250000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb5 := (Bracket.fact (0,7,8) false) :: tb4
  have ht5 : AllHold (SFact.Holds W) tb5 :=
    List.forall_mem_cons.mpr ⟨hf4,ht4⟩
  have hf5 : SFact.Holds W (Bracket.fact (0,7,9) true) := by
    apply Bracket.fact_intro (0,7,9) true
    have hl := p.domain.abs_clearance (a := 0) (b := 7) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 7 9 false
            [(-1,[8, 13]), (1,[0, 8]), (1,[9, 12]), (-1,[0, 12])] ((22680673721/500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb6 := (Bracket.fact (0,7,9) true) :: tb5
  have ht6 : AllHold (SFact.Holds W) tb6 :=
    List.forall_mem_cons.mpr ⟨hf5,ht5⟩
  have hf6 : SFact.Holds W (Bracket.fact (2,4,7) true) := by
    apply Bracket.fact_intro (2,4,7) true
    have hl := p.domain.abs_clearance (a := 2) (b := 4) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 7 false
            [(-1,[9]), (1,[1, 9]), (1,[3, 8]), (-1,[1, 3])] ((-112897368019/500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb7 := (Bracket.fact (2,4,7) true) :: tb6
  have ht7 : AllHold (SFact.Holds W) tb7 :=
    List.forall_mem_cons.mpr ⟨hf6,ht6⟩
  have hf7 : SFact.Holds W (Bracket.fact (2,1,6) false) := by
    apply Bracket.fact_intro (2,1,6) false
    have hl := p.domain.abs_clearance (a := 2) (b := 1) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 1 6 true
            [(-1,[1, 7]), (-1,[5, 6]), (1,[1, 5])] ((-6434802331/250000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb8 := (Bracket.fact (2,1,6) false) :: tb7
  have ht8 : AllHold (SFact.Holds W) tb8 :=
    List.forall_mem_cons.mpr ⟨hf7,ht7⟩
  have hf8 : SFact.Holds W (Bracket.fact (2,1,7) false) := by
    apply Bracket.fact_intro (2,1,7) false
    have hl := p.domain.abs_clearance (a := 2) (b := 1) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 1 7 true
            [(-1,[1, 9]), (-1,[5, 8]), (1,[1, 5])] ((-12062864633/62500000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb9 := (Bracket.fact (2,1,7) false) :: tb8
  have ht9 : AllHold (SFact.Holds W) tb9 :=
    List.forall_mem_cons.mpr ⟨hf8,ht8⟩
  have hf9 : SFact.Holds W (Bracket.fact (2,6,8) false) := by
    apply Bracket.fact_intro (2,6,8) false
    have hl := p.domain.abs_clearance (a := 2) (b := 6) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 6 8 true
            [(1,[6, 11]), (-1,[1, 11]), (-1,[7, 10]), (1,[1, 7])] ((-3893523823/500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb10 := (Bracket.fact (2,6,8) false) :: tb9
  have ht10 : AllHold (SFact.Holds W) tb10 :=
    List.forall_mem_cons.mpr ⟨hf9,ht9⟩
  have hf10 : SFact.Holds W (Bracket.fact (2,7,8) false) := by
    apply Bracket.fact_intro (2,7,8) false
    have hl := p.domain.abs_clearance (a := 2) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 7 8 true
            [(1,[8, 11]), (-1,[1, 11]), (-1,[9, 10]), (1,[1, 9])] ((-43108125841/250000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb11 := (Bracket.fact (2,7,8) false) :: tb10
  have ht11 : AllHold (SFact.Holds W) tb11 :=
    List.forall_mem_cons.mpr ⟨hf10,ht10⟩
  have hf11 : SFact.Holds W (Bracket.fact (4,6,9) false) := by
    apply Bracket.fact_intro (4,6,9) false
    have hl := p.domain.abs_clearance (a := 4) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 6 9 true
            [(1,[6, 13]), (-1,[3, 6]), (-1,[13]), (-1,[7, 12]), (1,[7]), (1,[3, 12])] ((-4528698961/40000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb12 := (Bracket.fact (4,6,9) false) :: tb11
  have ht12 : AllHold (SFact.Holds W) tb12 :=
    List.forall_mem_cons.mpr ⟨hf11,ht11⟩
  have hf12 : SFact.Holds W (Bracket.fact (5,6,8) true) := by
    apply Bracket.fact_intro (5,6,8) true
    have hl := p.domain.abs_clearance (a := 5) (b := 6) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 6 8 false
            [(-1,[6, 11]), (1,[6]), (1,[4, 11]), (1,[7, 10]), (-1,[4, 7]), (-1,[10])] ((-89261020111/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb13 := (Bracket.fact (5,6,8) true) :: tb12
  have ht13 : AllHold (SFact.Holds W) tb13 :=
    List.forall_mem_cons.mpr ⟨hf12,ht12⟩
  have hf13 : SFact.Holds W (Bracket.fact (5,7,8) true) := by
    apply Bracket.fact_intro (5,7,8) true
    have hl := p.domain.abs_clearance (a := 5) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 7 8 false
            [(-1,[8, 11]), (1,[8]), (1,[4, 11]), (1,[9, 10]), (-1,[4, 9]), (-1,[10])] ((795042549/15625000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb14 := (Bracket.fact (5,7,8) true) :: tb13
  have ht14 : AllHold (SFact.Holds W) tb14 :=
    List.forall_mem_cons.mpr ⟨hf13,ht13⟩
  have hf14 : SFact.Holds W (Bracket.fact (1,7,8) false) := by
    apply Bracket.fact_intro (1,7,8) false
    have hl := p.domain.abs_clearance (a := 1) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 1 7 8 true
            [(1,[8, 11]), (-1,[5, 8]), (-1,[9, 10]), (1,[5, 10])] ((-211691/31250000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb15 := (Bracket.fact (1,7,8) false) :: tb14
  have ht15 : AllHold (SFact.Holds W) tb15 :=
    List.forall_mem_cons.mpr ⟨hf14,ht14⟩
  have hf15 : SFact.Holds W (Bracket.fact (6,8,9) true) := by
    apply Bracket.fact_intro (6,8,9) true
    have hl := p.domain.abs_clearance (a := 6) (b := 8) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 6 8 9 false
            [(-1,[10, 13]), (1,[7, 10]), (1,[6, 13]), (1,[11, 12]), (-1,[6, 11]), (-1,[7, 12])] ((46115309299/500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb16 := (Bracket.fact (6,8,9) true) :: tb15
  have ht16 : AllHold (SFact.Holds W) tb16 :=
    List.forall_mem_cons.mpr ⟨hf15,ht15⟩
  let tb18 := (Bracket.fact (7,8,9) false) :: (Bracket.fact (7,3,9) false) :: tb16
  have ht18 : AllHold (SFact.Holds W) tb18 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨6, .central true, .hull 4, .hull 6, false, false⟩, ⟨6, .central true, .hull 5, .hull 6, false, false⟩]) ht16 (by rfl)
  have hf18 : SFact.Holds W (Bracket.fact (0,4,6) false) := by
    apply Bracket.fact_intro (0,4,6) false
    change sarea (W 0) (W 4) (W 6) < 0
    by_contra! hn
    have hne := p.actual_noncollinear 0 4 6 (by decide) (by decide) (by decide)
    have hp : OrientHolds true (Bracket.eval W (0,4,6)) :=
      lt_of_le_of_ne hn hne.symm
    let ts := (Bracket.fact (0,4,6) true) :: tb18
    have hts : AllHold (SFact.Holds W) ts :=
      List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,6) true hp,ht18⟩
    have hl := p.domain.triangle_checked (t := (0,4,5)) (sg := true) (ps := [7, 6]) hts (by decide +kernel)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 4 5 true
          [(1,[]), (-1,[0]), (-1,[3, 4]), (1,[0, 4])] ((168396456269/250000000000))
          (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
          (by decide +kernel) (by decide +kernel) hbox
    norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,sgArea,quadArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hl hu
    nlinarith only [hl,hu]
  let tb19 := (Bracket.fact (0,4,6) false) :: tb18
  have ht19 : AllHold (SFact.Holds W) tb19 :=
    List.forall_mem_cons.mpr ⟨hf18,ht18⟩
  have hf19 : SFact.Holds W (Bracket.fact (5,2,7) false) := by
    apply Bracket.fact_intro (5,2,7) false
    change sarea (W 5) (W 2) (W 7) < 0
    by_contra! hn
    have hne := p.actual_noncollinear 5 2 7 (by decide) (by decide) (by decide)
    have hp : OrientHolds true (Bracket.eval W (5,2,7)) :=
      lt_of_le_of_ne hn hne.symm
    let ts := (Bracket.fact (5,2,7) true) :: tb19
    have hts : AllHold (SFact.Holds W) ts :=
      List.forall_mem_cons.mpr ⟨Bracket.fact_intro (5,2,7) true hp,ht19⟩
    have hl := p.domain.triangle_checked (t := (2,3,5)) (sg := true) (ps := [6, 7]) hts (by decide +kernel)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 3 5 true
          [(1,[2]), (-1,[1])] ((68231/100000))
          (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
          (by decide +kernel) (by decide +kernel) hbox
    norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,sgArea,quadArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hl hu
    nlinarith only [hl,hu]
  let tb20 := (Bracket.fact (5,2,7) false) :: tb19
  have ht20 : AllHold (SFact.Holds W) tb20 :=
    List.forall_mem_cons.mpr ⟨hf19,ht19⟩
  exact ht20

def seeds : List Endpoint := [⟨589, false, (31873512469/50000000000)⟩, ⟨569, false, (5162289229/10000000000)⟩, ⟨158, false, (404323574611/500000000000)⟩, ⟨459, false, (42988630191/100000000000)⟩, ⟨145, false, (279981/500000)⟩, ⟨139, false, (15468661113/25000000000)⟩, ⟨359, false, (68231/100000)⟩, ⟨358, false, (429307/1000000)⟩, ⟨135, false, (408703/500000)⟩, ⟨129, false, (12440664309/31250000000)⟩, ⟨259, false, (68231/100000)⟩, ⟨125, false, (23866427739/31250000000)⟩, ⟨249, false, (108113/125000)⟩, ⟨245, false, (336612383657/500000000000)⟩, ⟨239, false, (68231/100000)⟩, ⟨235, false, (68231/100000)⟩, ⟨234, false, (44017660337/100000000000)⟩, ⟨89, false, (419555058637/500000000000)⟩, ⟨58, false, (428486969007/500000000000)⟩, ⟨56, false, (263426138971/500000000000)⟩, ⟨48, false, (254663/500000)⟩, ⟨45, false, (168396456269/250000000000)⟩, ⟨39, false, (3691167299/5000000000)⟩, ⟨38, false, (104233021113/250000000000)⟩, ⟨35, false, (408703/500000)⟩, ⟨34, false, (12536530327/20000000000)⟩, ⟨29, false, (2583122207/6250000000)⟩, ⟨25, false, (79760125559/125000000000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨156, true, (279/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨459, true, (279/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨456, true, (173411354861/1000000000000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨139, true, (279/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨359, true, (279/1000)⟩, ⟨358, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨349, true, (33343492579/100000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (46940254413/250000000000)⟩, ⟨134, true, (220019/500000)⟩, ⟨345, true, (91297/500000)⟩, ⟨267, true, (93/1000)⟩, ⟨127, true, (12062864633/62500000000)⟩, ⟨259, true, (279/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (225443997281/500000000000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (220019/500000)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (279/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨235, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨59, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨56, true, (279/1000)⟩, ⟨15, true, (93/1000)⟩, ⟨48, true, (279/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨45, true, (7463469673/20000000000)⟩, ⟨38, true, (50986128327/500000000000)⟩, ⟨35, true, (347/500)⟩, ⟨34, true, (81603543731/250000000000)⟩, ⟨27, true, (8172906703/62500000000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : UpperPlacement a h b c e f X) (hbox : Stage0.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (5,8,9) false (31873512469/50000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 8 9 false
              [(-1,[10, 13]), (1,[10]), (1,[4, 13]), (1,[11, 12]), (-1,[4, 11]), (-1,[12])] ((31873512469/50000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (5,6,9) false (5162289229/10000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 6 9 false
              [(-1,[6, 13]), (1,[6]), (1,[4, 13]), (1,[7, 12]), (-1,[4, 7]), (-1,[12])] ((5162289229/10000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (5,1,8) true (404323574611/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 1 8 true
              [(-1,[4, 11]), (-1,[5, 10]), (1,[4, 5]), (1,[10])] ((404323574611/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,5,9) true (42988630191/100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 5 9 true
              [(1,[4, 13]), (-1,[3, 4]), (-1,[13]), (-1,[12]), (1,[]), (1,[3, 12])] ((42988630191/100000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,5,1) true (279981/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 5 1 true
              [(1,[4, 5]), (-1,[3, 4]), (-1,[5]), (1,[])] ((279981/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,1,9) false (15468661113/25000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 1 9 false
              [(1,[2, 13]), (1,[5, 12]), (-1,[2, 5])] ((15468661113/25000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,9) true (68231/100000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 9 true
              [(1,[4, 13]), (-1,[2, 13]), (-1,[12]), (1,[2])] ((68231/100000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,8) false (429307/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 8 false
              [(-1,[4, 11]), (1,[2, 11]), (1,[10]), (-1,[2])] ((429307/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,1) true (408703/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 1 true
              [(1,[4, 5]), (-1,[2, 5]), (1,[2])] ((408703/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,1,9) false (12440664309/31250000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 1 9 false
              [(1,[1, 13]), (1,[5, 12]), (-1,[1, 5])] ((12440664309/31250000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,9) true (68231/100000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 5 9 true
              [(1,[4, 13]), (-1,[1, 13]), (-1,[12]), (1,[1])] ((68231/100000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,1) true (23866427739/31250000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 5 1 true
              [(1,[4, 5]), (-1,[1, 5]), (1,[1])] ((23866427739/31250000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,9) true (108113/125000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 9 true
              [(1,[13]), (-1,[1, 13]), (-1,[3, 12]), (1,[1, 3])] ((108113/125000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,5) true (336612383657/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 5 true
              [(1,[]), (-1,[1]), (-1,[3, 4]), (1,[1, 3])] ((336612383657/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,9) true (68231/100000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 3 9 true
              [(1,[2, 13]), (-1,[1, 13])] ((68231/100000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,5) true (68231/100000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 3 5 true
              [(1,[2]), (-1,[1])] ((68231/100000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,4) true (44017660337/100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 3 4 true
              [(1,[2, 3]), (-1,[1, 3])] ((44017660337/100000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,8,9) true (419555058637/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 8 9 true
              [(1,[10, 13]), (-1,[0, 10]), (-1,[11, 12]), (1,[0, 12])] ((419555058637/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,8) false (428486969007/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 5 8 false
              [(-1,[4, 11]), (1,[0, 4]), (1,[10]), (-1,[0, 10])] ((428486969007/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,6) false (263426138971/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 5 6 false
              [(-1,[4, 7]), (1,[0, 4]), (1,[6]), (-1,[0, 6])] ((263426138971/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,8) false (254663/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 4 8 false
              [(-1,[11]), (1,[0]), (1,[3, 10]), (-1,[0, 10])] ((254663/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,5) true (168396456269/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 4 5 true
              [(1,[]), (-1,[0]), (-1,[3, 4]), (1,[0, 4])] ((168396456269/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,9) true (3691167299/5000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 9 true
              [(1,[2, 13]), (-1,[0, 2]), (1,[0, 12])] ((3691167299/5000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,8) true (104233021113/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 8 true
              [(1,[2, 11]), (-1,[0, 2]), (1,[0, 10])] ((104233021113/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,5) true (408703/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 5 true
              [(1,[2]), (-1,[0, 2]), (1,[0, 4])] ((408703/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,4) true (12536530327/20000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 4 true
              [(1,[2, 3]), (-1,[0, 2]), (1,[0])] ((12536530327/20000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,9) true (2583122207/6250000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 9 true
              [(1,[1, 13]), (-1,[0, 1]), (1,[0, 12])] ((2583122207/6250000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,5) true (79760125559/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 5 true
              [(1,[1]), (-1,[0, 1]), (1,[0, 4])] ((79760125559/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cost_seed p.domain hs (1,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,6) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (4,5,6) true (173411354861/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 5 6 false
              [(-1,[4, 7]), (1,[3, 4]), (1,[7]), (1,[6]), (-1,[]), (-1,[3, 6])] ((-173411354861/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,6,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,9) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,1) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,4,9) true (33343492579/100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 9 false
              [(-1,[13]), (1,[2, 13]), (1,[3, 12]), (-1,[2, 3])] ((-33343492579/100000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,4,7) true (46940254413/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 7 false
              [(-1,[9]), (1,[2, 9]), (1,[3, 8]), (-1,[2, 3])] ((-46940254413/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,4,1) true (220019/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 1 false
              [(-1,[5]), (1,[2, 5]), (-1,[2, 3])] ((-220019/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,4,5) true (91297/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 5 false
              [(-1,[]), (1,[2]), (1,[3, 4]), (-1,[2, 3])] ((-91297/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,1,7) false (12062864633/62500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 1 7 true
              [(-1,[1, 9]), (-1,[5, 8]), (1,[1, 5])] ((-12062864633/62500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,5,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,4,9) true (225443997281/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 9 false
              [(-1,[13]), (1,[1, 13]), (1,[3, 12]), (-1,[1, 3])] ((-225443997281/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,4,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,4,1) true (220019/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 1 false
              [(-1,[5]), (1,[1, 5]), (-1,[1, 3])] ((-220019/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,5) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,8) false [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,6) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,4,5) true (7463469673/20000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 4 5 false
              [(-1,[]), (1,[0]), (1,[3, 4]), (-1,[0, 4])] ((-7463469673/20000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,3,8) true (50986128327/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 8 false
              [(-1,[2, 11]), (1,[0, 2]), (-1,[0, 10])] ((-50986128327/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,3,5) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,3,4) true (81603543731/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 4 false
              [(-1,[2, 3]), (1,[0, 2]), (-1,[0])] ((-81603543731/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,2,7) true (8172906703/62500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 7 false
              [(-1,[1, 9]), (1,[0, 1]), (-1,[0, 8])] ((-8172906703/62500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,4) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def rel : Relation := Relation.fan (0,2,5) 7
def clause : Clause := [[(1,[25]), (-1,[27]), (-1,[257]), (-1,[57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C0

namespace C1
def rel : Relation := Relation.fan (2,4,5) 6
def clause : Clause := [[(1,[245]), (-1,[246]), (-1,[456]), (-1,[256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.fan (2,5,1) 7
def clause : Clause := [[(1,[125]), (-1,[257]), (-1,[157]), (-1,[127])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.plucker ⟨0,2,3,5,1⟩
def clause : Clause := [[(-1,[23, 15]), (1,[25, 13]), (-1,[12, 35])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨0,3,5,1,9⟩
def clause : Clause := [[(-1,[35, 19]), (-1,[13, 59]), (1,[39, 15])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨0,3,5,6,8⟩
def clause : Clause := [[(-1,[35, 68]), (1,[36, 58]), (-1,[38, 56])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨3,0,2,5,1⟩
def clause : Clause := [[(-1,[23, 135]), (1,[35, 123]), (-1,[13, 235])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨3,0,2,5,8⟩
def clause : Clause := [[(-1,[23, 358]), (-1,[35, 238]), (1,[38, 235])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨3,0,4,5,8⟩
def clause : Clause := [[(1,[34, 358]), (-1,[35, 348]), (-1,[38, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨3,2,4,1,8⟩
def clause : Clause := [[(1,[234, 138]), (-1,[123, 348]), (-1,[238, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨3,4,1,6,9⟩
def clause : Clause := [[(-1,[134, 369]), (1,[346, 139]), (-1,[349, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.plucker ⟨3,5,1,6,9⟩
def clause : Clause := [[(-1,[135, 369]), (1,[356, 139]), (-1,[359, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.plucker ⟨5,0,2,3,7⟩
def clause : Clause := [[(1,[25, 357]), (-1,[35, 257]), (-1,[57, 235])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.plucker ⟨5,0,2,4,7⟩
def clause : Clause := [[(1,[25, 457]), (-1,[45, 257]), (-1,[57, 245])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.plucker ⟨5,0,3,4,9⟩
def clause : Clause := [[(-1,[35, 459]), (1,[45, 359]), (-1,[59, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.plucker ⟨5,0,3,1,7⟩
def clause : Clause := [[(1,[35, 157]), (-1,[15, 357]), (-1,[57, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.plucker ⟨5,0,3,1,9⟩
def clause : Clause := [[(-1,[35, 159]), (-1,[15, 359]), (1,[59, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.plucker ⟨5,0,3,6,7⟩
def clause : Clause := [[(-1,[35, 567]), (1,[56, 357]), (-1,[57, 356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.plucker ⟨5,0,3,6,8⟩
def clause : Clause := [[(1,[35, 568]), (-1,[56, 358]), (-1,[58, 356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.plucker ⟨5,0,4,8,9⟩
def clause : Clause := [[(1,[45, 589]), (-1,[58, 459]), (-1,[59, 458])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.plucker ⟨5,0,1,8,9⟩
def clause : Clause := [[(-1,[15, 589]), (-1,[58, 159]), (1,[59, 158])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.plucker ⟨5,0,6,7,8⟩
def clause : Clause := [[(1,[56, 578]), (-1,[57, 568]), (-1,[58, 567])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.plucker ⟨5,3,4,1,9⟩
def clause : Clause := [[(-1,[345, 159]), (-1,[135, 459]), (1,[359, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.plucker ⟨1,0,2,4,9⟩
def clause : Clause := [[(-1,[12, 149]), (1,[14, 129]), (-1,[19, 124])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.plucker ⟨1,0,3,5,9⟩
def clause : Clause := [[(-1,[13, 159]), (1,[15, 139]), (-1,[19, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.plucker ⟨8,0,3,4,5⟩
def clause : Clause := [[(-1,[38, 458]), (1,[48, 358]), (-1,[58, 348])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.plucker ⟨9,3,4,5,1⟩
def clause : Clause := [[(-1,[349, 159]), (1,[359, 149]), (-1,[139, 459])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.plucker ⟨9,3,4,5,6⟩
def clause : Clause := [[(-1,[349, 569]), (1,[359, 469]), (-1,[369, 459])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.six 0 6 3 5 1 9
def clause : Clause := [[(1,[135, 69]), (-1,[159, 36]), (-1,[139, 56]), (-1,[359, 16])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.six 0 8 3 5 6 9
def clause : Clause := [[(1,[356, 89]), (-1,[569, 38]), (-1,[369, 58]), (-1,[359, 68])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.six 2 5 3 1 6 9
def clause : Clause := [[(-1,[136, 259]), (1,[169, 235]), (-1,[369, 125]), (-1,[139, 256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.six 3 5 0 4 1 6
def clause : Clause := [[(-1,[14, 356]), (1,[146, 35]), (-1,[16, 345]), (-1,[46, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.six 3 1 0 4 5 9
def clause : Clause := [[(-1,[45, 139]), (-1,[459, 13]), (-1,[59, 134]), (1,[49, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.six 3 1 2 5 6 9
def clause : Clause := [[(-1,[256, 139]), (-1,[569, 123]), (1,[269, 135]), (-1,[259, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.six 4 7 3 5 1 9
def clause : Clause := [[(-1,[135, 479]), (-1,[159, 347]), (-1,[139, 457]), (1,[359, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.six 4 8 0 3 5 6
def clause : Clause := [[(1,[35, 468]), (-1,[356, 48]), (-1,[56, 348]), (-1,[36, 458])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.six 4 9 0 2 5 7
def clause : Clause := [[(-1,[25, 479]), (-1,[257, 49]), (-1,[57, 249]), (1,[27, 459])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.six 4 9 0 5 6 7
def clause : Clause := [[(-1,[56, 479]), (-1,[567, 49]), (1,[67, 459]), (-1,[57, 469])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C37

namespace C38
def rel : Relation := Relation.six 4 9 5 1 6 7
def clause : Clause := [[(-1,[156, 479]), (1,[167, 459]), (-1,[567, 149]), (-1,[157, 469])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C38

namespace C39
def rel : Relation := Relation.six 5 1 3 4 7 9
def clause : Clause := [[(-1,[347, 159]), (-1,[479, 135]), (1,[379, 145]), (-1,[349, 157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C39

namespace C40
def rel : Relation := Relation.six 5 8 0 4 1 7
def clause : Clause := [[(-1,[14, 578]), (-1,[147, 58]), (-1,[17, 458]), (1,[47, 158])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C40

namespace C41
def rel : Relation := Relation.six 6 7 0 3 5 8
def clause : Clause := [[(1,[35, 678]), (-1,[358, 67]), (-1,[58, 367]), (-1,[38, 567])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C41

namespace C42
def rel : Relation := Relation.six 6 7 3 4 5 1
def clause : Clause := [[(-1,[345, 167]), (-1,[145, 367]), (1,[135, 467]), (-1,[134, 567])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C42

namespace C43
def rel : Relation := Relation.six 6 9 0 3 5 8
def clause : Clause := [[(1,[35, 689]), (-1,[358, 69]), (-1,[58, 369]), (-1,[38, 569])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C43

namespace C44
def rel : Relation := Relation.six 6 9 3 4 5 1
def clause : Clause := [[(-1,[345, 169]), (-1,[145, 369]), (1,[135, 469]), (-1,[134, 569])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C44

namespace C45
def rel : Relation := Relation.six 7 9 0 3 5 1
def clause : Clause := [[(-1,[35, 179]), (1,[135, 79]), (-1,[15, 379]), (-1,[13, 579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C45

namespace C46
def rel : Relation := Relation.six 7 9 0 4 5 8
def clause : Clause := [[(1,[45, 789]), (-1,[458, 79]), (-1,[58, 479]), (-1,[48, 579])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C46

namespace C47
def rel : Relation := Relation.six 7 9 2 4 5 1
def clause : Clause := [[(-1,[245, 179]), (1,[145, 279]), (-1,[125, 479]), (-1,[124, 579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C47

namespace C48
def rel : Relation := Relation.six 7 9 3 4 5 1
def clause : Clause := [[(-1,[345, 179]), (1,[145, 379]), (-1,[135, 479]), (-1,[134, 579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C48

namespace C49
def rel : Relation := Relation.affine (0,2,5,7)
def clause : Clause := [[(1,[25]), (-1,[57]), (-1,[27]), (-1,[257])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C49

namespace C50
def rel : Relation := Relation.affine (0,3,6,7)
def clause : Clause := [[(-1,[36]), (-1,[67]), (1,[37]), (-1,[367])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C50

namespace C51
def rel : Relation := Relation.affine (0,3,6,9)
def clause : Clause := [[(-1,[36]), (-1,[69]), (1,[39]), (-1,[369])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C51

namespace C52
def rel : Relation := Relation.affine (0,4,5,7)
def clause : Clause := [[(1,[45]), (-1,[57]), (-1,[47]), (-1,[457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C52

namespace C53
def rel : Relation := Relation.affine (0,4,6,8)
def clause : Clause := [[(-1,[46]), (-1,[68]), (1,[48]), (-1,[468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C53

namespace C54
def rel : Relation := Relation.affine (0,5,6,7)
def clause : Clause := [[(1,[56]), (-1,[67]), (-1,[57]), (-1,[567])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C54

namespace C55
def rel : Relation := Relation.affine (0,5,6,8)
def clause : Clause := [[(-1,[56]), (-1,[68]), (1,[58]), (-1,[568])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C55

namespace C56
def rel : Relation := Relation.affine (0,6,7,8)
def clause : Clause := [[(-1,[67]), (1,[78]), (-1,[68]), (-1,[678])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C56

namespace C57
def rel : Relation := Relation.affine (2,3,5,6)
def clause : Clause := [[(1,[235]), (-1,[256]), (-1,[236]), (-1,[356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C57

namespace C58
def rel : Relation := Relation.affine (2,3,6,9)
def clause : Clause := [[(-1,[236]), (-1,[269]), (1,[239]), (-1,[369])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C58

namespace C59
def rel : Relation := Relation.affine (2,4,6,7)
def clause : Clause := [[(-1,[246]), (-1,[267]), (1,[247]), (-1,[467])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C59

namespace C60
def rel : Relation := Relation.affine (2,5,7,9)
def clause : Clause := [[(-1,[257]), (-1,[279]), (1,[259]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C60

namespace C61
def rel : Relation := Relation.affine (3,5,1,7)
def clause : Clause := [[(1,[135]), (-1,[137]), (-1,[357]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C61

namespace C62
def rel : Relation := Relation.affine (3,5,7,9)
def clause : Clause := [[(-1,[357]), (-1,[379]), (1,[359]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C62

namespace C63
def rel : Relation := Relation.affine (3,1,6,9)
def clause : Clause := [[(-1,[136]), (-1,[369]), (1,[139]), (-1,[169])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C63

namespace C64
def rel : Relation := Relation.affine (4,5,1,7)
def clause : Clause := [[(1,[145]), (-1,[147]), (-1,[457]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C64

namespace C65
def rel : Relation := Relation.affine (4,5,7,9)
def clause : Clause := [[(-1,[457]), (-1,[479]), (1,[459]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C65

namespace C66
def rel : Relation := Relation.affine (5,1,6,7)
def clause : Clause := [[(1,[156]), (-1,[567]), (-1,[157]), (-1,[167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C66

namespace C67
def rel : Relation := Relation.affine (5,7,8,9)
def clause : Clause := [[(-1,[578]), (1,[589]), (-1,[579]), (-1,[789])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C67

namespace C68
def rel : Relation := Relation.supportPent (0,2,3,8,4) true
def clause : Clause := [(rel.index facts true).getD []]
end C68

namespace C69
def rel : Relation := Relation.supportPent (3,2,0,1,7) false
def clause : Clause := [(rel.index facts true).getD []]
end C69

namespace C70
def rel : Relation := Relation.supportPent (5,9,1,0,2) true
def clause : Clause := [(rel.index facts true).getD []]
end C70

namespace C71
def rel : Relation := Relation.supportPent (2,0,1,9,5) false
def clause : Clause := [(rel.index facts true).getD []]
end C71

namespace C72
def rel : Relation := Relation.supportPent (6,0,1,9,5) false
def clause : Clause := [(rel.index facts true).getD []]
end C72

namespace C73
def terms : SignedPoly := [(1,[(0,3,1)]),(-1,[(0,5,1)])]
def clause : Clause := [(terms.index facts).getD []]
end C73

namespace C74
def terms : SignedPoly := [(1,[]),(-1,[(1,3,4)]),(-1,[(1,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C74

namespace C75
def terms : SignedPoly := [(1,[]),(-1,[(1,3,5)]),(-1,[(3,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C75

namespace C76
def terms : SignedPoly := [((249/1000),[]), (-1,[(0,2,3)])]
def clause : Clause := [(terms.index facts).getD []]
end C76

namespace C77
def terms : SignedPoly := [((249/1000),[]), (-1,[(5,9,1)])]
def clause : Clause := [(terms.index facts).getD []]
end C77

namespace C78
def terms : SignedPoly := earSupportTerms (1,9,5,4,3) false (1585081/1000000)
def clause : Clause := [(terms.index facts).getD []]
end C78

namespace C79
def rel : Relation := Relation.fan (0,4,5) 7
def clause : Clause := [[(1,[45]), (-1,[47]), (-1,[457]), (-1,[57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C79

namespace C80
def rel : Relation := Relation.fan (0,4,8) 6
def clause : Clause := [[(1,[48]), (-1,[46]), (-1,[468]), (-1,[68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C80

namespace C81
def rel : Relation := Relation.fan (0,5,6) 7
def clause : Clause := [[(1,[56]), (-1,[57]), (-1,[567]), (-1,[67])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C81

namespace C82
def rel : Relation := Relation.fan (0,5,8) 6
def clause : Clause := [[(1,[58]), (-1,[56]), (-1,[568]), (-1,[68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C82

namespace C83
def rel : Relation := Relation.fan (2,3,5) 6
def clause : Clause := [[(1,[235]), (-1,[236]), (-1,[356]), (-1,[256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C83

namespace C84
def rel : Relation := Relation.fan (2,3,7) 6
def clause : Clause := [[(1,[237]), (-1,[236]), (-1,[367]), (-1,[267])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C84

namespace C85
def rel : Relation := Relation.fan (3,5,9) 7
def clause : Clause := [[(1,[359]), (-1,[357]), (-1,[579]), (-1,[379])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C85

namespace C86
def rel : Relation := Relation.fan (3,1,9) 6
def clause : Clause := [[(1,[139]), (-1,[136]), (-1,[169]), (-1,[369])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C86

namespace C87
def rel : Relation := Relation.fan (4,5,1) 7
def clause : Clause := [[(1,[145]), (-1,[457]), (-1,[157]), (-1,[147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C87

namespace C88
def rel : Relation := Relation.fan (4,5,9) 7
def clause : Clause := [[(1,[459]), (-1,[457]), (-1,[579]), (-1,[479])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C88

namespace C89
def rel : Relation := Relation.fan (5,1,6) 7
def clause : Clause := [[(1,[156]), (-1,[157]), (-1,[167]), (-1,[567])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C89

namespace C90
def rel : Relation := Relation.fan (5,6,9) 7
def clause : Clause := [[(1,[569]), (-1,[567]), (-1,[679]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C90

namespace C91
def rel : Relation := Relation.plucker ⟨0,2,5,1,9⟩
def clause : Clause := [[(-1,[25, 19]), (-1,[12, 59]), (1,[29, 15])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C91

namespace C92
def rel : Relation := Relation.plucker ⟨3,0,2,1,7⟩
def clause : Clause := [[(-1,[23, 137]), (-1,[13, 237]), (1,[37, 123])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C92

namespace C93
def rel : Relation := Relation.plucker ⟨3,2,4,7,8⟩
def clause : Clause := [[(1,[234, 378]), (-1,[237, 348]), (-1,[238, 347])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C93

namespace C94
def rel : Relation := Relation.plucker ⟨3,4,1,6,7⟩
def clause : Clause := [[(-1,[134, 367]), (1,[346, 137]), (-1,[347, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C94

namespace C95
def rel : Relation := Relation.plucker ⟨3,5,6,8,9⟩
def clause : Clause := [[(1,[356, 389]), (-1,[358, 369]), (-1,[359, 368])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C95

namespace C96
def rel : Relation := Relation.plucker ⟨4,2,3,5,8⟩
def clause : Clause := [[(-1,[234, 458]), (-1,[245, 348]), (1,[248, 345])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C96

namespace C97
def rel : Relation := Relation.plucker ⟨6,0,3,5,8⟩
def clause : Clause := [[(1,[36, 568]), (-1,[56, 368]), (-1,[68, 356])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C97

namespace C98
def rel : Relation := Relation.six 0 5 2 3 1 7
def clause : Clause := [[(-1,[123, 57]), (-1,[137, 25]), (1,[127, 35]), (-1,[237, 15])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C98

namespace C99
def rel : Relation := Relation.six 0 5 3 6 8 9
def clause : Clause := [[(-1,[368, 59]), (1,[689, 35]), (-1,[389, 56]), (-1,[369, 58])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C99

namespace C100
def rel : Relation := Relation.six 0 7 3 5 1 9
def clause : Clause := [[(1,[135, 79]), (-1,[159, 37]), (-1,[139, 57]), (-1,[359, 17])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C100

namespace C101
def rel : Relation := Relation.six 0 8 3 5 6 7
def clause : Clause := [[(1,[356, 78]), (-1,[567, 38]), (-1,[367, 58]), (-1,[357, 68])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C101

namespace C102
def rel : Relation := Relation.six 2 6 0 3 5 1
def clause : Clause := [[(1,[35, 126]), (-1,[135, 26]), (-1,[15, 236]), (-1,[13, 256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C102

namespace C103
def rel : Relation := Relation.six 2 6 3 1 7 9
def clause : Clause := [[(1,[137, 269]), (-1,[179, 236]), (-1,[379, 126]), (-1,[139, 267])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C103

namespace C104
def rel : Relation := Relation.six 3 7 0 4 1 6
def clause : Clause := [[(-1,[14, 367]), (1,[146, 37]), (-1,[16, 347]), (-1,[46, 137])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C104

namespace C105
def rel : Relation := Relation.six 3 9 5 1 6 7
def clause : Clause := [[(-1,[156, 379]), (1,[167, 359]), (-1,[567, 139]), (-1,[157, 369])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C105

namespace C106
def rel : Relation := Relation.six 4 7 0 5 8 9
def clause : Clause := [[(-1,[58, 479]), (1,[589, 47]), (-1,[89, 457]), (-1,[59, 478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C106

namespace C107
def rel : Relation := Relation.six 1 9 0 3 5 6
def clause : Clause := [[(1,[35, 169]), (-1,[356, 19]), (-1,[56, 139]), (-1,[36, 159])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C107

namespace C108
def rel : Relation := Relation.six 6 7 2 3 4 8
def clause : Clause := [[(1,[234, 678]), (-1,[348, 267]), (-1,[248, 367]), (-1,[238, 467])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C108

namespace C109
def rel : Relation := Relation.six 6 8 0 2 3 7
def clause : Clause := [[(-1,[23, 678]), (-1,[237, 68]), (1,[37, 268]), (-1,[27, 368])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C109

namespace C110
def rel : Relation := Relation.six 7 9 4 5 1 6
def clause : Clause := [[(1,[145, 679]), (-1,[156, 479]), (-1,[146, 579]), (-1,[456, 179])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C110

namespace C111
def rel : Relation := Relation.affine (0,2,3,5)
def clause : Clause := [[(1,[23]), (1,[35]), (-1,[25]), (-1,[235])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C111

namespace C112
def rel : Relation := Relation.affine (0,3,4,6)
def clause : Clause := [[(1,[34]), (-1,[46]), (-1,[36]), (-1,[346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C112

namespace C113
def rel : Relation := Relation.affine (0,6,8,9)
def clause : Clause := [[(-1,[68]), (1,[89]), (-1,[69]), (-1,[689])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C113

namespace C114
def rel : Relation := Relation.affine (2,5,6,8)
def clause : Clause := [[(-1,[256]), (-1,[268]), (1,[258]), (-1,[568])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C114

namespace C115
def rel : Relation := Relation.affine (3,5,1,9)
def clause : Clause := [[(1,[135]), (-1,[139]), (-1,[359]), (1,[159])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C115

namespace C116
def rel : Relation := Relation.affine (5,6,7,9)
def clause : Clause := [[(-1,[567]), (-1,[579]), (1,[569]), (-1,[679])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C116

namespace C117
def rel : Relation := Relation.supportPent (5,9,1,0,6) true
def clause : Clause := [(rel.index facts true).getD []]
end C117

namespace C118
def rel : Relation := Relation.fan (0,3,5) 7
def clause : Clause := [[(1,[35]), (-1,[37]), (-1,[357]), (-1,[57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C118

namespace C119
def rel : Relation := Relation.fan (0,7,8) 6
def clause : Clause := [[(1,[78]), (-1,[67]), (-1,[678]), (-1,[68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C119

namespace C120
def rel : Relation := Relation.fan (0,8,9) 6
def clause : Clause := [[(1,[89]), (-1,[68]), (-1,[689]), (-1,[69])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C120

namespace C121
def rel : Relation := Relation.fan (3,5,1) 7
def clause : Clause := [[(1,[135]), (-1,[357]), (-1,[157]), (-1,[137])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C121

namespace C122
def rel : Relation := Relation.plucker ⟨3,2,5,1,8⟩
def clause : Clause := [[(1,[235, 138]), (-1,[123, 358]), (-1,[238, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C122

namespace C123
def rel : Relation := Relation.plucker ⟨3,4,5,1,8⟩
def clause : Clause := [[(-1,[345, 138]), (1,[134, 358]), (-1,[348, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C123

namespace C124
def rel : Relation := Relation.plucker ⟨3,5,1,6,7⟩
def clause : Clause := [[(-1,[135, 367]), (1,[356, 137]), (-1,[357, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C124

namespace C125
def rel : Relation := Relation.plucker ⟨5,0,4,6,7⟩
def clause : Clause := [[(-1,[45, 567]), (1,[56, 457]), (-1,[57, 456])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C125

namespace C126
def rel : Relation := Relation.plucker ⟨1,0,2,3,9⟩
def clause : Clause := [[(-1,[12, 139]), (1,[13, 129]), (-1,[19, 123])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C126

namespace C127
def rel : Relation := Relation.plucker ⟨7,0,3,5,6⟩
def clause : Clause := [[(-1,[37, 567]), (-1,[57, 367]), (1,[67, 357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C127

namespace C128
def rel : Relation := Relation.plucker ⟨7,0,5,6,8⟩
def clause : Clause := [[(-1,[57, 678]), (1,[67, 578]), (-1,[78, 567])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C128

namespace C129
def rel : Relation := Relation.plucker ⟨7,3,4,1,9⟩
def clause : Clause := [[(-1,[347, 179]), (-1,[137, 479]), (1,[379, 147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C129

namespace C130
def rel : Relation := Relation.plucker ⟨7,3,5,1,6⟩
def clause : Clause := [[(1,[357, 167]), (-1,[137, 567]), (-1,[367, 157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C130

namespace C131
def rel : Relation := Relation.six 3 5 0 4 1 7
def clause : Clause := [[(-1,[14, 357]), (-1,[147, 35]), (-1,[17, 345]), (1,[47, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C131

namespace C132
def rel : Relation := Relation.six 3 6 0 4 7 8
def clause : Clause := [[(-1,[47, 368]), (-1,[478, 36]), (1,[78, 346]), (-1,[48, 367])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C132

namespace C133
def rel : Relation := Relation.six 3 7 0 5 1 9
def clause : Clause := [[(-1,[15, 379]), (-1,[159, 37]), (-1,[19, 357]), (1,[59, 137])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C133

namespace C134
def rel : Relation := Relation.six 3 7 0 5 6 8
def clause : Clause := [[(-1,[56, 378]), (1,[568, 37]), (-1,[68, 357]), (-1,[58, 367])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C134

namespace C135
def rel : Relation := Relation.six 3 9 0 5 6 8
def clause : Clause := [[(-1,[56, 389]), (1,[568, 39]), (-1,[68, 359]), (-1,[58, 369])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C135

namespace C136
def rel : Relation := Relation.six 4 7 5 6 8 9
def clause : Clause := [[(-1,[568, 479]), (-1,[689, 457]), (1,[589, 467]), (-1,[569, 478])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C136

namespace C137
def rel : Relation := Relation.six 5 7 0 3 6 9
def clause : Clause := [[(-1,[36, 579]), (-1,[369, 57]), (1,[69, 357]), (-1,[39, 567])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C137

namespace C138
def rel : Relation := Relation.affine (0,3,5,6)
def clause : Clause := [[(1,[35]), (-1,[56]), (-1,[36]), (-1,[356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C138

namespace C139
def rel : Relation := Relation.affine (0,3,5,7)
def clause : Clause := [[(1,[35]), (-1,[57]), (-1,[37]), (-1,[357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C139

namespace C140
def rel : Relation := Relation.supportPent (3,8,4,7,9) true
def clause : Clause := [(rel.index facts true).getD []]
end C140

namespace C141
def terms : SignedPoly := [(1,[(2,3,1)]),(-1,[(2,3,4)])]
def clause : Clause := [(terms.index facts).getD []]
end C141

namespace C142
def rel : Relation := Relation.fan (0,5,8) 7
def clause : Clause := [[(1,[58]), (-1,[57]), (-1,[578]), (-1,[78])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C142

namespace C143
def rel : Relation := Relation.plucker ⟨3,0,4,5,1⟩
def clause : Clause := [[(-1,[34, 135]), (1,[35, 134]), (-1,[13, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C143

namespace C144
def rel : Relation := Relation.plucker ⟨5,3,6,7,8⟩
def clause : Clause := [[(-1,[356, 578]), (1,[357, 568]), (-1,[358, 567])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C144

namespace C145
def rel : Relation := Relation.plucker ⟨6,0,3,5,7⟩
def clause : Clause := [[(-1,[36, 567]), (-1,[56, 367]), (1,[67, 356])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C145

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause, C63.clause, C64.clause, C65.clause, C66.clause, C67.clause, C68.clause, C69.clause, C70.clause, C71.clause, C72.clause, C73.clause, C74.clause, C75.clause, C76.clause, C77.clause, C78.clause, C79.clause, C80.clause, C81.clause, C82.clause, C83.clause, C84.clause, C85.clause, C86.clause, C87.clause, C88.clause, C89.clause, C90.clause, C91.clause, C92.clause, C93.clause, C94.clause, C95.clause, C96.clause, C97.clause, C98.clause, C99.clause, C100.clause, C101.clause, C102.clause, C103.clause, C104.clause, C105.clause, C106.clause, C107.clause, C108.clause, C109.clause, C110.clause, C111.clause, C112.clause, C113.clause, C114.clause, C115.clause, C116.clause, C117.clause, C118.clause, C119.clause, C120.clause, C121.clause, C122.clause, C123.clause, C124.clause, C125.clause, C126.clause, C127.clause, C128.clause, C129.clause, C130.clause, C131.clause, C132.clause, C133.clause, C134.clause, C135.clause, C136.clause, C137.clause, C138.clause, C139.clause, C140.clause, C141.clause, C142.clause, C143.clause, C144.clause, C145.clause]
theorem clauses_hold (p : UpperPlacement a h b c e f X) (hbox : Stage0.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel true (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel true (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel true (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel false (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel true (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel true (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel false (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel true (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel true (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel true (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel true (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel true (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel false (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel false (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel true (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel true (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel true (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel true (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel true (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel false (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel false (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel true (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel true (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel false (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel false (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel false (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel true (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel true (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel true (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel true (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel true (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel false (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel true (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel false (by decide) (by decide +kernel)),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel false (by decide) (by decide +kernel)),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel false (by decide) (by decide +kernel)),
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel true (by decide) (by decide +kernel)),
    (by rw [← C37.index_eq]; exact equation_clause hs C37.rel false (by decide) (by decide +kernel)),
    (by rw [← C38.index_eq]; exact equation_clause hs C38.rel true (by decide) (by decide +kernel)),
    (by rw [← C39.index_eq]; exact equation_clause hs C39.rel true (by decide) (by decide +kernel)),
    (by rw [← C40.index_eq]; exact equation_clause hs C40.rel true (by decide) (by decide +kernel)),
    (by rw [← C41.index_eq]; exact equation_clause hs C41.rel false (by decide) (by decide +kernel)),
    (by rw [← C42.index_eq]; exact equation_clause hs C42.rel false (by decide) (by decide +kernel)),
    (by rw [← C43.index_eq]; exact equation_clause hs C43.rel false (by decide) (by decide +kernel)),
    (by rw [← C44.index_eq]; exact equation_clause hs C44.rel false (by decide) (by decide +kernel)),
    (by rw [← C45.index_eq]; exact equation_clause hs C45.rel false (by decide) (by decide +kernel)),
    (by rw [← C46.index_eq]; exact equation_clause hs C46.rel true (by decide) (by decide +kernel)),
    (by rw [← C47.index_eq]; exact equation_clause hs C47.rel false (by decide) (by decide +kernel)),
    (by rw [← C48.index_eq]; exact equation_clause hs C48.rel false (by decide) (by decide +kernel)),
    (by rw [← C49.index_eq]; exact equation_clause hs C49.rel true (by decide) (by decide +kernel)),
    (by rw [← C50.index_eq]; exact equation_clause hs C50.rel false (by decide) (by decide +kernel)),
    (by rw [← C51.index_eq]; exact equation_clause hs C51.rel false (by decide) (by decide +kernel)),
    (by rw [← C52.index_eq]; exact equation_clause hs C52.rel true (by decide) (by decide +kernel)),
    (by rw [← C53.index_eq]; exact equation_clause hs C53.rel true (by decide) (by decide +kernel)),
    (by rw [← C54.index_eq]; exact equation_clause hs C54.rel false (by decide) (by decide +kernel)),
    (by rw [← C55.index_eq]; exact equation_clause hs C55.rel true (by decide) (by decide +kernel)),
    (by rw [← C56.index_eq]; exact equation_clause hs C56.rel false (by decide) (by decide +kernel)),
    (by rw [← C57.index_eq]; exact equation_clause hs C57.rel true (by decide) (by decide +kernel)),
    (by rw [← C58.index_eq]; exact equation_clause hs C58.rel false (by decide) (by decide +kernel)),
    (by rw [← C59.index_eq]; exact equation_clause hs C59.rel false (by decide) (by decide +kernel)),
    (by rw [← C60.index_eq]; exact equation_clause hs C60.rel false (by decide) (by decide +kernel)),
    (by rw [← C61.index_eq]; exact equation_clause hs C61.rel true (by decide) (by decide +kernel)),
    (by rw [← C62.index_eq]; exact equation_clause hs C62.rel false (by decide) (by decide +kernel)),
    (by rw [← C63.index_eq]; exact equation_clause hs C63.rel true (by decide) (by decide +kernel)),
    (by rw [← C64.index_eq]; exact equation_clause hs C64.rel true (by decide) (by decide +kernel)),
    (by rw [← C65.index_eq]; exact equation_clause hs C65.rel false (by decide) (by decide +kernel)),
    (by rw [← C66.index_eq]; exact equation_clause hs C66.rel true (by decide) (by decide +kernel)),
    (by rw [← C67.index_eq]; exact equation_clause hs C67.rel false (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (0,2,3,8,4) true (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (3,2,0,1,7) false (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (5,9,1,0,2) true (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (2,0,1,9,5) false (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (6,0,1,9,5) false (by decide +kernel) (by decide +kernel),
    signed_clause hs C73.terms (by simpa [C73.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.2.2) (by decide +kernel),
    signed_clause hs C74.terms (by
      have h := p.upper_area.1
      norm_num [C74.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    signed_clause hs C75.terms (by
      have h := p.upper_area.2
      norm_num [C75.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    signed_clause hs C76.terms (by
      have hO := p.occupied_ear 4 1 (by decide) (triangleTests_sound (a := 4) (b := 5) (c := 9) (x := 7) hs (by decide +kernel))
      have hcap := p.other_ear_area_lt (p.interior 2).2.1 (p.interior 3).2.2.2 (i := 4) (j := 0) (by decide) hO
      change sarea (W 0) (W 2) (W 3) < 249/1000 at hcap
      norm_num [C76.terms,SignedPoly.evaluate,Bracket.eval]
      linarith only [hcap]) (by decide +kernel),
    signed_clause hs C77.terms (by
      have hO := p.occupied_ear 4 1 (by decide) (triangleTests_sound (a := 4) (b := 5) (c := 9) (x := 7) hs (by decide +kernel))
      have hcap := p.other_ear_area_lt (p.interior 2).2.1 (p.interior 3).2.2.2 (i := 4) (j := 5) (by decide) hO
      change sarea (W 5) (W 9) (W 1) < 249/1000 at hcap
      norm_num [C77.terms,SignedPoly.evaluate,Bracket.eval]
      linarith only [hcap]) (by decide +kernel),
    ear_support_clause hs 1 9 5 4 3 false (38/125) (66/125) (427/1000) (1585081/1000000) (by decide +kernel) (by norm_num)
      (square_floor hs (1,9,5) false (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (1,9,5) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (9,5,4) false (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (9,5,4) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (5,4,3) false (427/1000) (91297/500000) (by decide) (by decide +kernel) (by norm_num) (floor_seed hs (5,4,3) false (91297/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 4 3 true
              [(-1,[]), (-1,[2, 3]), (1,[3, 4]), (1,[2])] ((-91297/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]))) (by decide +kernel),
    (by rw [← C79.index_eq]; exact equation_clause hs C79.rel true (by decide) (by decide +kernel)),
    (by rw [← C80.index_eq]; exact equation_clause hs C80.rel false (by decide) (by decide +kernel)),
    (by rw [← C81.index_eq]; exact equation_clause hs C81.rel false (by decide) (by decide +kernel)),
    (by rw [← C82.index_eq]; exact equation_clause hs C82.rel false (by decide) (by decide +kernel)),
    (by rw [← C83.index_eq]; exact equation_clause hs C83.rel true (by decide) (by decide +kernel)),
    (by rw [← C84.index_eq]; exact equation_clause hs C84.rel true (by decide) (by decide +kernel)),
    (by rw [← C85.index_eq]; exact equation_clause hs C85.rel true (by decide) (by decide +kernel)),
    (by rw [← C86.index_eq]; exact equation_clause hs C86.rel false (by decide) (by decide +kernel)),
    (by rw [← C87.index_eq]; exact equation_clause hs C87.rel true (by decide) (by decide +kernel)),
    (by rw [← C88.index_eq]; exact equation_clause hs C88.rel true (by decide) (by decide +kernel)),
    (by rw [← C89.index_eq]; exact equation_clause hs C89.rel true (by decide) (by decide +kernel)),
    (by rw [← C90.index_eq]; exact equation_clause hs C90.rel false (by decide) (by decide +kernel)),
    (by rw [← C91.index_eq]; exact equation_clause hs C91.rel true (by decide) (by decide +kernel)),
    (by rw [← C92.index_eq]; exact equation_clause hs C92.rel true (by decide) (by decide +kernel)),
    (by rw [← C93.index_eq]; exact equation_clause hs C93.rel true (by decide) (by decide +kernel)),
    (by rw [← C94.index_eq]; exact equation_clause hs C94.rel true (by decide) (by decide +kernel)),
    (by rw [← C95.index_eq]; exact equation_clause hs C95.rel true (by decide) (by decide +kernel)),
    (by rw [← C96.index_eq]; exact equation_clause hs C96.rel false (by decide) (by decide +kernel)),
    (by rw [← C97.index_eq]; exact equation_clause hs C97.rel false (by decide) (by decide +kernel)),
    (by rw [← C98.index_eq]; exact equation_clause hs C98.rel true (by decide) (by decide +kernel)),
    (by rw [← C99.index_eq]; exact equation_clause hs C99.rel true (by decide) (by decide +kernel)),
    (by rw [← C100.index_eq]; exact equation_clause hs C100.rel true (by decide) (by decide +kernel)),
    (by rw [← C101.index_eq]; exact equation_clause hs C101.rel true (by decide) (by decide +kernel)),
    (by rw [← C102.index_eq]; exact equation_clause hs C102.rel true (by decide) (by decide +kernel)),
    (by rw [← C103.index_eq]; exact equation_clause hs C103.rel false (by decide) (by decide +kernel)),
    (by rw [← C104.index_eq]; exact equation_clause hs C104.rel false (by decide) (by decide +kernel)),
    (by rw [← C105.index_eq]; exact equation_clause hs C105.rel true (by decide) (by decide +kernel)),
    (by rw [← C106.index_eq]; exact equation_clause hs C106.rel true (by decide) (by decide +kernel)),
    (by rw [← C107.index_eq]; exact equation_clause hs C107.rel false (by decide) (by decide +kernel)),
    (by rw [← C108.index_eq]; exact equation_clause hs C108.rel false (by decide) (by decide +kernel)),
    (by rw [← C109.index_eq]; exact equation_clause hs C109.rel false (by decide) (by decide +kernel)),
    (by rw [← C110.index_eq]; exact equation_clause hs C110.rel true (by decide) (by decide +kernel)),
    (by rw [← C111.index_eq]; exact equation_clause hs C111.rel true (by decide) (by decide +kernel)),
    (by rw [← C112.index_eq]; exact equation_clause hs C112.rel true (by decide) (by decide +kernel)),
    (by rw [← C113.index_eq]; exact equation_clause hs C113.rel true (by decide) (by decide +kernel)),
    (by rw [← C114.index_eq]; exact equation_clause hs C114.rel true (by decide) (by decide +kernel)),
    (by rw [← C115.index_eq]; exact equation_clause hs C115.rel true (by decide) (by decide +kernel)),
    (by rw [← C116.index_eq]; exact equation_clause hs C116.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (5,9,1,0,6) true (by decide +kernel) (by decide +kernel),
    (by rw [← C118.index_eq]; exact equation_clause hs C118.rel true (by decide) (by decide +kernel)),
    (by rw [← C119.index_eq]; exact equation_clause hs C119.rel false (by decide) (by decide +kernel)),
    (by rw [← C120.index_eq]; exact equation_clause hs C120.rel true (by decide) (by decide +kernel)),
    (by rw [← C121.index_eq]; exact equation_clause hs C121.rel true (by decide) (by decide +kernel)),
    (by rw [← C122.index_eq]; exact equation_clause hs C122.rel true (by decide) (by decide +kernel)),
    (by rw [← C123.index_eq]; exact equation_clause hs C123.rel true (by decide) (by decide +kernel)),
    (by rw [← C124.index_eq]; exact equation_clause hs C124.rel true (by decide) (by decide +kernel)),
    (by rw [← C125.index_eq]; exact equation_clause hs C125.rel true (by decide) (by decide +kernel)),
    (by rw [← C126.index_eq]; exact equation_clause hs C126.rel false (by decide) (by decide +kernel)),
    (by rw [← C127.index_eq]; exact equation_clause hs C127.rel true (by decide) (by decide +kernel)),
    (by rw [← C128.index_eq]; exact equation_clause hs C128.rel true (by decide) (by decide +kernel)),
    (by rw [← C129.index_eq]; exact equation_clause hs C129.rel true (by decide) (by decide +kernel)),
    (by rw [← C130.index_eq]; exact equation_clause hs C130.rel true (by decide) (by decide +kernel)),
    (by rw [← C131.index_eq]; exact equation_clause hs C131.rel false (by decide) (by decide +kernel)),
    (by rw [← C132.index_eq]; exact equation_clause hs C132.rel true (by decide) (by decide +kernel)),
    (by rw [← C133.index_eq]; exact equation_clause hs C133.rel false (by decide) (by decide +kernel)),
    (by rw [← C134.index_eq]; exact equation_clause hs C134.rel false (by decide) (by decide +kernel)),
    (by rw [← C135.index_eq]; exact equation_clause hs C135.rel false (by decide) (by decide +kernel)),
    (by rw [← C136.index_eq]; exact equation_clause hs C136.rel false (by decide) (by decide +kernel)),
    (by rw [← C137.index_eq]; exact equation_clause hs C137.rel true (by decide) (by decide +kernel)),
    (by rw [← C138.index_eq]; exact equation_clause hs C138.rel true (by decide) (by decide +kernel)),
    (by rw [← C139.index_eq]; exact equation_clause hs C139.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (3,8,4,7,9) true (by decide +kernel) (by decide +kernel),
    signed_clause hs C141.terms (by simpa [C141.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.1) (by decide +kernel),
    (by rw [← C142.index_eq]; exact equation_clause hs C142.rel false (by decide) (by decide +kernel)),
    (by rw [← C143.index_eq]; exact equation_clause hs C143.rel true (by decide) (by decide +kernel)),
    (by rw [← C144.index_eq]; exact equation_clause hs C144.rel true (by decide) (by decide +kernel)),
    (by rw [← C145.index_eq]; exact equation_clause hs C145.rel false (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [79, 70, 55], ⟨25, true, (158383/500000)⟩⟩, ⟨.polynomial 1, [59, 57, 40], ⟨245, true, (359411/1000000)⟩⟩, ⟨.polynomial 2, [57, 55, 35], ⟨125, true, (75801/200000)⟩⟩, ⟨.polynomial 3, [85, 75, 83, 80, 30], ⟨13, true, (7169/62500)⟩⟩, ⟨.polynomial 4, [81, 69, 0, 72, 26], ⟨15, true, (101877/1000000)⟩⟩, ⟨.polynomial 5, [82, 69, 81, 76, 23], ⟨36, true, (3391/31250)⟩⟩, ⟨.polynomial 6, [88, 52, 2, 69, 30], ⟨123, true, (11811/100000)⟩⟩, ⟨.polynomial 7, [89, 52, 84, 67, 22], ⟨38, true, (107269/1000000)⟩⟩]
def state0 : List Endpoint := [⟨38, true, (107269/1000000)⟩, ⟨123, true, (11811/100000)⟩, ⟨36, true, (3391/31250)⟩, ⟨15, true, (101877/1000000)⟩, ⟨13, true, (7169/62500)⟩, ⟨125, true, (75801/200000)⟩, ⟨245, true, (359411/1000000)⟩, ⟨25, true, (158383/500000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [85, 56, 0, 59, 33], ⟨358, true, (134213/1000000)⟩⟩, ⟨.polynomial 9, [2, 57, 69, 59, 25], ⟨138, true, (29481/250000)⟩⟩, ⟨.polynomial 10, [60, 50, 57, 53, 15], ⟨346, true, (23251/200000)⟩⟩, ⟨.polynomial 11, [57, 51, 55, 54, 16], ⟨356, true, (29249/200000)⟩⟩, ⟨.polynomial 12, [89, 67, 82, 75, 39], ⟨357, true, (70907/500000)⟩⟩, ⟨.polynomial 13, [88, 68, 83, 11, 40], ⟨457, true, (106773/1000000)⟩⟩, ⟨.polynomial 14, [91, 51, 82, 65, 35], ⟨359, true, (62533/200000)⟩⟩, ⟨.polynomial 15, [10, 2, 85, 61, 39], ⟨157, true, (48317/500000)⟩⟩]
def state1 : List Endpoint := [⟨157, true, (48317/500000)⟩, ⟨359, true, (62533/200000)⟩, ⟨457, true, (106773/1000000)⟩, ⟨357, true, (70907/500000)⟩, ⟨356, true, (29249/200000)⟩, ⟨346, true, (23251/200000)⟩, ⟨138, true, (29481/250000)⟩, ⟨358, true, (134213/1000000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 16, [93, 48, 11, 1, 24], ⟨59, true, (14741/125000)⟩⟩, ⟨.polynomial 17, [94, 48, 87, 5, 36], ⟨357, true, (927/6250)⟩⟩, ⟨.polynomial 18, [89, 9, 87, 6, 42], ⟨568, true, (21247/125000)⟩⟩, ⟨.polynomial 19, [88, 56, 2, 57, 40], ⟨589, true, (303737/1000000)⟩⟩, ⟨.polynomial 20, [15, 0, 89, 52, 22], ⟨59, true, (369/3125)⟩⟩, ⟨.polynomial 21, [91, 2, 90, 52, 40], ⟨578, true, (152509/1000000)⟩⟩, ⟨.polynomial 22, [73, 54, 68, 59, 26], ⟨359, true, (376109/1000000)⟩⟩, ⟨.polynomial 22, [74, 55, 69, 60, 29], ⟨145, true, (308667/1000000)⟩⟩]
def state2 : List Endpoint := [⟨145, true, (308667/1000000)⟩, ⟨359, true, (376109/1000000)⟩, ⟨578, true, (152509/1000000)⟩, ⟨59, true, (369/3125)⟩, ⟨589, true, (303737/1000000)⟩, ⟨568, true, (21247/125000)⟩, ⟨357, true, (927/6250)⟩, ⟨59, true, (14741/125000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 23, [104, 60, 89, 83, 33], ⟨14, true, (62261/500000)⟩⟩, ⟨.polynomial 24, [21, 57, 90, 71, 30], ⟨15, true, (121551/1000000)⟩⟩, ⟨.polynomial 25, [18, 64, 95, 74, 46], ⟨358, true, (146307/1000000)⟩⟩, ⟨.polynomial 26, [74, 59, 69, 64, 33], ⟨149, true, (39883/250000)⟩⟩, ⟨.polynomial 27, [75, 58, 68, 65, 34], ⟨469, true, (174371/1000000)⟩⟩, ⟨.polynomial 28, [61, 23, 71, 100, 6, 96, 37], ⟨69, true, (75183/500000)⟩⟩, ⟨.polynomial 29, [60, 22, 70, 99, 7, 94, 47], ⟨356, true, (38567/250000)⟩⟩, ⟨.polynomial 30, [74, 85, 71, 28, 73, 87, 46], ⟨169, true, (25543/200000)⟩⟩]
def state3 : List Endpoint := [⟨169, true, (25543/200000)⟩, ⟨356, true, (38567/250000)⟩, ⟨69, true, (75183/500000)⟩, ⟨469, true, (174371/1000000)⟩, ⟨149, true, (39883/250000)⟩, ⟨358, true, (146307/1000000)⟩, ⟨15, true, (121551/1000000)⟩, ⟨14, true, (62261/500000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.polynomial 31, [7, 1, 99, 83, 106, 78, 56], ⟨146, true, (61617/500000)⟩⟩, ⟨.polynomial 32, [108, 75, 70, 29, 12, 83, 41], ⟨49, true, (23009/100000)⟩⟩, ⟨.polynomial 33, [90, 76, 64, 27, 88, 77, 42], ⟨269, true, (103799/1000000)⟩⟩, ⟨.polynomial 34, [81, 70, 67, 84, 77, 21, 41], ⟨147, true, (32769/200000)⟩⟩, ⟨.polynomial 35, [5, 109, 107, 84, 30, 74, 60], ⟨468, true, (12093/125000)⟩⟩, ⟨.polynomial 36, [36, 72, 92, 3, 107, 94, 40], ⟨27, true, (26981/125000)⟩⟩, ⟨.polynomial 37, [109, 73, 69, 4, 108, 9, 41], ⟨67, true, (147857/1000000)⟩⟩, ⟨.polynomial 38, [73, 74, 70, 11, 23, 10, 42], ⟨167, true, (134067/1000000)⟩⟩]
def state4 : List Endpoint := [⟨167, true, (134067/1000000)⟩, ⟨67, true, (147857/1000000)⟩, ⟨27, true, (26981/125000)⟩, ⟨468, true, (12093/125000)⟩, ⟨147, true, (32769/200000)⟩, ⟨269, true, (103799/1000000)⟩, ⟨49, true, (23009/100000)⟩, ⟨146, true, (61617/500000)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def kept5 : List Endpoint := [⟨167, true, (134067/1000000)⟩, ⟨67, true, (147857/1000000)⟩, ⟨27, true, (26981/125000)⟩, ⟨468, true, (12093/125000)⟩, ⟨147, true, (32769/200000)⟩, ⟨269, true, (103799/1000000)⟩, ⟨146, true, (61617/500000)⟩, ⟨169, true, (25543/200000)⟩, ⟨356, true, (38567/250000)⟩, ⟨69, true, (75183/500000)⟩, ⟨358, true, (146307/1000000)⟩, ⟨15, true, (121551/1000000)⟩, ⟨14, true, (62261/500000)⟩, ⟨145, true, (308667/1000000)⟩, ⟨578, true, (152509/1000000)⟩, ⟨357, true, (927/6250)⟩, ⟨157, true, (48317/500000)⟩, ⟨457, true, (106773/1000000)⟩, ⟨346, true, (23251/200000)⟩, ⟨138, true, (29481/250000)⟩, ⟨38, true, (107269/1000000)⟩, ⟨36, true, (3391/31250)⟩, ⟨13, true, (7169/62500)⟩, ⟨125, true, (75801/200000)⟩, ⟨245, true, (359411/1000000)⟩, ⟨589, false, (31873512469/50000000000)⟩, ⟨569, false, (5162289229/10000000000)⟩, ⟨158, false, (404323574611/500000000000)⟩, ⟨459, false, (42988630191/100000000000)⟩, ⟨145, false, (279981/500000)⟩, ⟨139, false, (15468661113/25000000000)⟩, ⟨359, false, (68231/100000)⟩, ⟨358, false, (429307/1000000)⟩, ⟨135, false, (408703/500000)⟩, ⟨129, false, (12440664309/31250000000)⟩, ⟨259, false, (68231/100000)⟩, ⟨125, false, (23866427739/31250000000)⟩, ⟨249, false, (108113/125000)⟩, ⟨245, false, (336612383657/500000000000)⟩, ⟨239, false, (68231/100000)⟩, ⟨235, false, (68231/100000)⟩, ⟨58, false, (428486969007/500000000000)⟩, ⟨56, false, (263426138971/500000000000)⟩, ⟨48, false, (254663/500000)⟩, ⟨45, false, (168396456269/250000000000)⟩, ⟨39, false, (3691167299/5000000000)⟩, ⟨38, false, (104233021113/250000000000)⟩, ⟨35, false, (408703/500000)⟩, ⟨29, false, (2583122207/6250000000)⟩, ⟨25, false, (79760125559/125000000000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨349, true, (33343492579/100000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (46940254413/250000000000)⟩, ⟨134, true, (220019/500000)⟩, ⟨345, true, (91297/500000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (225443997281/500000000000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (220019/500000)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (279/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨48, true, (279/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨34, true, (81603543731/250000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked5 : references state4 [0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 13, 14, 15, 16, 18, 22, 24, 26, 29, 30, 32, 34, 36, 37, 38, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 58, 59, 60, 61, 62, 63, 64, 66, 67, 68, 69, 70, 71, 72, 75, 78, 80, 81, 83, 86, 87, 88, 89, 90, 91, 92, 95, 96, 97, 98, 99, 100, 101, 102, 104, 105, 106, 109, 110, 113, 114, 117, 118, 120, 121, 122] = some kept5 := by decide +kernel

def steps5 : List Step := [⟨.polynomial 39, [63, 54, 55, 60, 61, 16, 29], ⟨379, true, (101993/500000)⟩⟩, ⟨.polynomial 40, [13, 15, 5, 79, 78, 57, 28], ⟨47, true, (34959/200000)⟩⟩, ⟨.polynomial 41, [12, 3, 80, 60, 22, 55, 49], ⟨678, true, (29407/250000)⟩⟩, ⟨.polynomial 42, [68, 3, 16, 61, 67, 56, 36], ⟨467, true, (115131/1000000)⟩⟩, ⟨.polynomial 43, [14, 13, 82, 61, 24, 56, 51], ⟨689, true, (71243/500000)⟩⟩, ⟨.polynomial 44, [70, 12, 18, 62, 69, 57, 38], ⟨469, true, (213843/1000000)⟩⟩, ⟨.polynomial 45, [88, 56, 17, 5, 28, 57, 39], ⟨79, true, (122343/1000000)⟩⟩, ⟨.polynomial 46, [63, 0, 85, 62, 87, 58, 51], ⟨789, true, (15123/100000)⟩⟩]
def state5 : List Endpoint := [⟨789, true, (15123/100000)⟩, ⟨79, true, (122343/1000000)⟩, ⟨469, true, (213843/1000000)⟩, ⟨689, true, (71243/500000)⟩, ⟨467, true, (115131/1000000)⟩, ⟨678, true, (29407/250000)⟩, ⟨47, true, (34959/200000)⟩, ⟨379, true, (101993/500000)⟩] ++ kept5
theorem checked5 : replayWithCorners facts clauses kept5 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.polynomial 47, [32, 58, 31, 63, 79, 59, 37], ⟨279, true, (4893/25000)⟩⟩, ⟨.polynomial 48, [74, 59, 69, 64, 73, 60, 38], ⟨379, true, (218669/1000000)⟩⟩, ⟨.polynomial 49, [12, 89, 77], ⟨25, true, (50231/125000)⟩⟩, ⟨.polynomial 50, [32, 12, 69], ⟨37, true, (349369/1000000)⟩⟩, ⟨.polynomial 51, [33, 21, 69], ⟨39, true, (175939/500000)⟩⟩, ⟨.polynomial 52, [11, 92, 30], ⟨45, true, (46821/125000)⟩⟩, ⟨.polynomial 53, [95, 89, 17], ⟨48, true, (35343/125000)⟩⟩, ⟨.polynomial 54, [94, 16, 68], ⟨56, true, (333857/1000000)⟩⟩]
def state6 : List Endpoint := [⟨56, true, (333857/1000000)⟩, ⟨48, true, (35343/125000)⟩, ⟨45, true, (46821/125000)⟩, ⟨39, true, (175939/500000)⟩, ⟨37, true, (349369/1000000)⟩, ⟨25, true, (50231/125000)⟩, ⟨379, true, (218669/1000000)⟩, ⟨279, true, (4893/25000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.polynomial 55, [0, 57, 91], ⟨568, false, (430117/1000000)⟩⟩, ⟨.polynomial 56, [18, 92, 14], ⟨78, true, (71697/200000)⟩⟩, ⟨.polynomial 57, [92, 86, 26], ⟨235, true, (85067/250000)⟩⟩, ⟨.polynomial 58, [93, 24, 76], ⟨239, true, (289799/1000000)⟩⟩, ⟨.polynomial 59, [90, 86, 16], ⟨247, true, (301131/1000000)⟩⟩, ⟨.polynomial 60, [88, 12, 72], ⟨259, true, (9543/25000)⟩⟩, ⟨.polynomial 61, [55, 37, 38], ⟨137, false, (143113/250000)⟩⟩, ⟨.polynomial 62, [38, 13, 74], ⟨359, true, (459989/1000000)⟩⟩]
def state7 : List Endpoint := [⟨359, true, (459989/1000000)⟩, ⟨137, false, (143113/250000)⟩, ⟨259, true, (9543/25000)⟩, ⟨247, true, (301131/1000000)⟩, ⟨239, true, (289799/1000000)⟩, ⟨235, true, (85067/250000)⟩, ⟨78, true, (71697/200000)⟩, ⟨568, false, (430117/1000000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.polynomial 63, [83, 81, 31], ⟨139, true, (62743/200000)⟩⟩, ⟨.polynomial 64, [42, 29, 41], ⟨145, true, (91813/250000)⟩⟩, ⟨.polynomial 65, [43, 81, 77], ⟨459, true, (292773/1000000)⟩⟩, ⟨.polynomial 66, [43, 80, 27], ⟨156, true, (323701/1000000)⟩⟩, ⟨.polynomial 67, [42, 79, 20], ⟨589, true, (396739/1000000)⟩⟩, ⟨.polynomial 68, [114, 72], ⟨28, true, (35023/250000)⟩⟩, ⟨.polynomial 69, [103, 7], ⟨123, true, (30719/250000)⟩⟩, ⟨.polynomial 70, [9, 80], ⟨59, true, (143627/1000000)⟩⟩]
def state8 : List Endpoint := [⟨59, true, (143627/1000000)⟩, ⟨123, true, (30719/250000)⟩, ⟨28, true, (35023/250000)⟩, ⟨589, true, (396739/1000000)⟩, ⟨156, true, (323701/1000000)⟩, ⟨459, true, (292773/1000000)⟩, ⟨145, true, (91813/250000)⟩, ⟨139, true, (62743/200000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def steps9 : List Step := [⟨.polynomial 71, [21, 67], ⟨29, true, (133827/1000000)⟩⟩, ⟨.polynomial 72, [17, 59], ⟨69, true, (33077/200000)⟩⟩, ⟨.polynomial 73, [45], ⟨13, true, (121551/1000000)⟩⟩, ⟨.polynomial 74, [9], ⟨134, false, (158187/250000)⟩⟩, ⟨.polynomial 75, [96], ⟨345, false, (153/500)⟩⟩, ⟨.polynomial 76, [], ⟨23, false, (249/1000)⟩⟩, ⟨.polynomial 77, [], ⟨159, false, (249/1000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 0,3, true⟩, [88, 106, 118, 41, 125, 86], ⟨37, false, (565579/1000000)⟩⟩]
def state9 : List Endpoint := [⟨37, false, (565579/1000000)⟩, ⟨159, false, (249/1000)⟩, ⟨23, false, (249/1000)⟩, ⟨345, false, (153/500)⟩, ⟨134, false, (158187/250000)⟩, ⟨13, true, (121551/1000000)⟩, ⟨69, true, (33077/200000)⟩, ⟨29, true, (133827/1000000)⟩] ++ state8
theorem checked9 : replayWithCorners facts clauses state8 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.barycentric ⟨(0,2,5), 7, 0,8, true⟩, [89, 107, 119, 42, 10, 81], ⟨78, false, (586749/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 3,5, false⟩, [90, 108, 120, 43, 123, 22], ⟨357, true, (18843/125000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 3,1, false⟩, [91, 109, 121, 44, 7, 11, 75], ⟨137, false, (135877/250000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 3,8, false⟩, [92, 110, 122, 45, 63, 115, 53], ⟨378, true, (14139/125000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 4,5, false⟩, [93, 111, 123, 46, 30, 68], ⟨457, true, (106977/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [92, 53, 29, 66, 121, 20, 99], ⟨169, true, (183147/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 3,8, true⟩, [93, 4, 125, 34, 92, 78], ⟨378, false, (378181/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 4,8, true⟩, [94, 5, 126, 35, 32, 109, 103], ⟨478, true, (15999/125000)⟩⟩]
def state10 : List Endpoint := [⟨478, true, (15999/125000)⟩, ⟨378, false, (378181/1000000)⟩, ⟨169, true, (183147/1000000)⟩, ⟨457, true, (106977/1000000)⟩, ⟨378, true, (14139/125000)⟩, ⟨137, false, (135877/250000)⟩, ⟨357, true, (18843/125000)⟩, ⟨78, false, (586749/1000000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def kept11 : List Endpoint := [⟨478, true, (15999/125000)⟩, ⟨378, false, (378181/1000000)⟩, ⟨169, true, (183147/1000000)⟩, ⟨457, true, (106977/1000000)⟩, ⟨378, true, (14139/125000)⟩, ⟨137, false, (135877/250000)⟩, ⟨357, true, (18843/125000)⟩, ⟨78, false, (586749/1000000)⟩, ⟨37, false, (565579/1000000)⟩, ⟨159, false, (249/1000)⟩, ⟨23, false, (249/1000)⟩, ⟨345, false, (153/500)⟩, ⟨134, false, (158187/250000)⟩, ⟨13, true, (121551/1000000)⟩, ⟨69, true, (33077/200000)⟩, ⟨29, true, (133827/1000000)⟩, ⟨59, true, (143627/1000000)⟩, ⟨589, true, (396739/1000000)⟩, ⟨156, true, (323701/1000000)⟩, ⟨459, true, (292773/1000000)⟩, ⟨145, true, (91813/250000)⟩, ⟨139, true, (62743/200000)⟩, ⟨359, true, (459989/1000000)⟩, ⟨259, true, (9543/25000)⟩, ⟨247, true, (301131/1000000)⟩, ⟨239, true, (289799/1000000)⟩, ⟨78, true, (71697/200000)⟩, ⟨568, false, (430117/1000000)⟩, ⟨56, true, (333857/1000000)⟩, ⟨48, true, (35343/125000)⟩, ⟨39, true, (175939/500000)⟩, ⟨37, true, (349369/1000000)⟩, ⟨25, true, (50231/125000)⟩, ⟨379, true, (218669/1000000)⟩, ⟨789, true, (15123/100000)⟩, ⟨469, true, (213843/1000000)⟩, ⟨689, true, (71243/500000)⟩, ⟨47, true, (34959/200000)⟩, ⟨67, true, (147857/1000000)⟩, ⟨147, true, (32769/200000)⟩, ⟨146, true, (61617/500000)⟩, ⟨358, true, (146307/1000000)⟩, ⟨15, true, (121551/1000000)⟩, ⟨346, true, (23251/200000)⟩, ⟨138, true, (29481/250000)⟩, ⟨36, true, (3391/31250)⟩, ⟨245, true, (359411/1000000)⟩, ⟨589, false, (31873512469/50000000000)⟩, ⟨459, false, (42988630191/100000000000)⟩, ⟨145, false, (279981/500000)⟩, ⟨139, false, (15468661113/25000000000)⟩, ⟨359, false, (68231/100000)⟩, ⟨135, false, (408703/500000)⟩, ⟨129, false, (12440664309/31250000000)⟩, ⟨125, false, (23866427739/31250000000)⟩, ⟨249, false, (108113/125000)⟩, ⟨245, false, (336612383657/500000000000)⟩, ⟨239, false, (68231/100000)⟩, ⟨235, false, (68231/100000)⟩, ⟨58, false, (428486969007/500000000000)⟩, ⟨56, false, (263426138971/500000000000)⟩, ⟨48, false, (254663/500000)⟩, ⟨45, false, (168396456269/250000000000)⟩, ⟨39, false, (3691167299/5000000000)⟩, ⟨35, false, (408703/500000)⟩, ⟨29, false, (2583122207/6250000000)⟩, ⟨25, false, (79760125559/125000000000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (46940254413/250000000000)⟩, ⟨134, true, (220019/500000)⟩, ⟨345, true, (91297/500000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (225443997281/500000000000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (220019/500000)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨34, true, (81603543731/250000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked11 : references state10 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 19, 20, 21, 22, 23, 24, 26, 27, 28, 30, 31, 32, 33, 35, 36, 37, 38, 40, 42, 43, 46, 49, 52, 54, 58, 59, 66, 67, 69, 72, 73, 76, 77, 78, 79, 81, 82, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 95, 96, 97, 99, 101, 102, 103, 104, 105, 106, 107, 108, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 123, 124, 126, 127, 129, 130, 131, 132, 133, 134] = some kept11 := by decide +kernel

def steps11 : List Step := [⟨.barycentric ⟨(0,3,5), 7, 5,1, false⟩, [64, 6, 91, 31, 42, 75], ⟨157, true, (811/8000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [65, 7, 92, 32, 90, 22, 70], ⟨179, true, (118111/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 4,8, true⟩, [10, 75, 40, 47, 31, 78, 2], ⟨468, true, (130913/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 3,5, false⟩, [66, 75, 17, 48, 96, 25], ⟨356, true, (969/6250)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 5,8, true⟩, [67, 76, 18, 49, 94, 45, 21], ⟨568, true, (126057/500000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 7,8, true⟩, [68, 77, 19, 50, 31, 9, 39], ⟨678, true, (74813/500000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 4,8, true⟩, [66, 74, 44, 97, 35, 77, 3], ⟨478, true, (66593/500000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 6,8, true⟩, [67, 75, 45, 98, 95, 34], ⟨678, false, (261853/1000000)⟩⟩]
def state11 : List Endpoint := [⟨678, false, (261853/1000000)⟩, ⟨478, true, (66593/500000)⟩, ⟨678, true, (74813/500000)⟩, ⟨568, true, (126057/500000)⟩, ⟨356, true, (969/6250)⟩, ⟨468, true, (130913/1000000)⟩, ⟨179, true, (118111/1000000)⟩, ⟨157, true, (811/8000)⟩] ++ kept11
theorem checked11 : replayWithCorners facts clauses kept11 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.barycentric ⟨(0,8,5), 6, 0,5, false⟩, [67, 3, 96, 36, 67], ⟨56, false, (25593/50000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 3,5, true⟩, [68, 4, 97, 37, 73, 50], ⟨356, false, (17663/50000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 2,3, false⟩, [17, 4, 98, 48, 107, 97, 96], ⟨236, true, (122481/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 0,1, true⟩, [69, 7, 93, 0, 106, 24, 53], ⟨16, true, (1594/15625)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 2,9, true⟩, [70, 8, 94, 1, 37, 35], ⟨269, true, (54011/500000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 6, 4,5, false⟩, [70, 85, 0, 2, 59, 92, 32], ⟨456, true, (28309/125000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 6, 4,7, false⟩, [71, 86, 1, 3, 38, 91, 84], ⟨467, true, (13637/100000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 3,8, false⟩, [71, 1, 97, 99, 101, 91, 56], ⟨368, true, (100363/1000000)⟩⟩]
def state12 : List Endpoint := [⟨368, true, (100363/1000000)⟩, ⟨467, true, (13637/100000)⟩, ⟨456, true, (28309/125000)⟩, ⟨269, true, (54011/500000)⟩, ⟨16, true, (1594/15625)⟩, ⟨236, true, (122481/1000000)⟩, ⟨356, false, (17663/50000)⟩, ⟨56, false, (25593/50000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.barycentric ⟨(3,4,1), 6, 7,9, false⟩, [28, 56, 90, 59, 49, 86, 14], ⟨679, true, (15261/125000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 0,2, false⟩, [69, 35, 91, 13, 114, 49, 112], ⟨26, true, (128139/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 0,1, true⟩, [69, 85, 51, 24, 31, 60, 107], ⟨17, true, (106041/1000000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 3,5, false⟩, [69, 21, 91, 93, 94, 41], ⟨356, true, (173449/1000000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 4,5, false⟩, [70, 22, 92, 94, 99, 40, 39], ⟨456, true, (226909/1000000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 5,1, true⟩, [71, 23, 93, 95, 73, 90], ⟨156, false, (55771/100000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [71, 21, 61, 25, 114, 50, 10], ⟨67, true, (165197/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 0,2, false⟩, [71, 90, 93, 26, 119, 55, 38], ⟨27, true, (44643/200000)⟩⟩]
def state13 : List Endpoint := [⟨27, true, (44643/200000)⟩, ⟨67, true, (165197/1000000)⟩, ⟨156, false, (55771/100000)⟩, ⟨456, true, (226909/1000000)⟩, ⟨356, true, (173449/1000000)⟩, ⟨17, true, (106041/1000000)⟩, ⟨26, true, (128139/1000000)⟩, ⟨679, true, (15261/125000)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def kept14 : List Endpoint := [⟨27, true, (44643/200000)⟩, ⟨67, true, (165197/1000000)⟩, ⟨156, false, (55771/100000)⟩, ⟨456, true, (226909/1000000)⟩, ⟨356, true, (173449/1000000)⟩, ⟨17, true, (106041/1000000)⟩, ⟨26, true, (128139/1000000)⟩, ⟨679, true, (15261/125000)⟩, ⟨368, true, (100363/1000000)⟩, ⟨467, true, (13637/100000)⟩, ⟨16, true, (1594/15625)⟩, ⟨236, true, (122481/1000000)⟩, ⟨356, false, (17663/50000)⟩, ⟨56, false, (25593/50000)⟩, ⟨678, false, (261853/1000000)⟩, ⟨478, true, (66593/500000)⟩, ⟨568, true, (126057/500000)⟩, ⟨468, true, (130913/1000000)⟩, ⟨179, true, (118111/1000000)⟩, ⟨157, true, (811/8000)⟩, ⟨378, false, (378181/1000000)⟩, ⟨169, true, (183147/1000000)⟩, ⟨457, true, (106977/1000000)⟩, ⟨137, false, (135877/250000)⟩, ⟨357, true, (18843/125000)⟩, ⟨78, false, (586749/1000000)⟩, ⟨37, false, (565579/1000000)⟩, ⟨159, false, (249/1000)⟩, ⟨23, false, (249/1000)⟩, ⟨345, false, (153/500)⟩, ⟨134, false, (158187/250000)⟩, ⟨13, true, (121551/1000000)⟩, ⟨59, true, (143627/1000000)⟩, ⟨156, true, (323701/1000000)⟩, ⟨139, true, (62743/200000)⟩, ⟨39, true, (175939/500000)⟩, ⟨379, true, (218669/1000000)⟩, ⟨469, true, (213843/1000000)⟩, ⟨689, true, (71243/500000)⟩, ⟨47, true, (34959/200000)⟩, ⟨147, true, (32769/200000)⟩, ⟨146, true, (61617/500000)⟩, ⟨358, true, (146307/1000000)⟩, ⟨346, true, (23251/200000)⟩, ⟨138, true, (29481/250000)⟩, ⟨589, false, (31873512469/50000000000)⟩, ⟨459, false, (42988630191/100000000000)⟩, ⟨145, false, (279981/500000)⟩, ⟨139, false, (15468661113/25000000000)⟩, ⟨359, false, (68231/100000)⟩, ⟨135, false, (408703/500000)⟩, ⟨129, false, (12440664309/31250000000)⟩, ⟨125, false, (23866427739/31250000000)⟩, ⟨249, false, (108113/125000)⟩, ⟨245, false, (336612383657/500000000000)⟩, ⟨239, false, (68231/100000)⟩, ⟨235, false, (68231/100000)⟩, ⟨58, false, (428486969007/500000000000)⟩, ⟨48, false, (254663/500000)⟩, ⟨45, false, (168396456269/250000000000)⟩, ⟨39, false, (3691167299/5000000000)⟩, ⟨35, false, (408703/500000)⟩, ⟨29, false, (2583122207/6250000000)⟩, ⟨25, false, (79760125559/125000000000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (220019/500000)⟩, ⟨345, true, (91297/500000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (225443997281/500000000000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (220019/500000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨34, true, (81603543731/250000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked14 : references state13 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 12, 13, 14, 15, 16, 17, 19, 21, 22, 23, 25, 26, 27, 29, 30, 31, 32, 33, 34, 35, 36, 37, 40, 42, 45, 54, 57, 59, 60, 61, 63, 64, 65, 67, 68, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 98, 99, 100, 102, 103, 104, 105, 106, 107, 108, 109, 110, 112, 113, 115, 116, 117, 118, 119, 121] = some kept14 := by decide +kernel

def steps14 : List Step := [⟨.barycentric ⟨(4,5,9), 7, 0,3, false⟩, [46, 64, 67, 22, 87, 86, 35], ⟨37, true, (25767/62500)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 3,1, true⟩, [47, 65, 68, 23, 74, 72, 35], ⟨137, true, (26457/62500)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 3,6, true⟩, [48, 66, 69, 24, 45, 6, 71], ⟨367, true, (57717/500000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 1,6, false⟩, [49, 67, 70, 25, 44, 36, 24], ⟨167, true, (181511/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 6,8, false⟩, [50, 68, 71, 26, 21, 20, 42], ⟨678, true, (160013/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 3,4, false⟩, [7, 1, 70, 24, 79, 78, 48], ⟨347, true, (191837/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 3,8, false⟩, [8, 2, 71, 25, 48, 50, 14], ⟨378, true, (29561/250000)⟩⟩, ⟨.polynomial 78, [41, 37], ⟨149, true, (188483/1000000)⟩⟩]
def state14 : List Endpoint := [⟨149, true, (188483/1000000)⟩, ⟨378, true, (29561/250000)⟩, ⟨347, true, (191837/1000000)⟩, ⟨678, true, (160013/1000000)⟩, ⟨167, true, (181511/1000000)⟩, ⟨367, true, (57717/500000)⟩, ⟨137, true, (26457/62500)⟩, ⟨37, true, (25767/62500)⟩] ++ kept14
theorem checked14 : replayWithCorners facts clauses kept14 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.polynomial 0, [8, 92, 84], ⟨25, true, (81843/200000)⟩⟩, ⟨.polynomial 79, [48, 93, 31], ⟨45, true, (93693/250000)⟩⟩, ⟨.polynomial 80, [95, 92, 27], ⟨48, true, (316913/1000000)⟩⟩, ⟨.polynomial 81, [95, 12, 76], ⟨56, true, (351197/1000000)⟩⟩, ⟨.polynomial 82, [0, 94, 28], ⟨58, true, (696311/1000000)⟩⟩, ⟨.polynomial 82, [70, 1, 95], ⟨568, false, (412777/1000000)⟩⟩, ⟨.polynomial 83, [25, 91, 18], ⟨235, true, (38893/100000)⟩⟩, ⟨.polynomial 84, [26, 90, 12], ⟨237, true, (66183/200000)⟩⟩]
def state15 : List Endpoint := [⟨237, true, (66183/200000)⟩, ⟨235, true, (38893/100000)⟩, ⟨568, false, (412777/1000000)⟩, ⟨58, true, (696311/1000000)⟩, ⟨56, true, (351197/1000000)⟩, ⟨48, true, (316913/1000000)⟩, ⟨45, true, (93693/250000)⟩, ⟨25, true, (81843/200000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.polynomial 1, [95, 93, 19], ⟨245, true, (412909/1000000)⟩⟩, ⟨.polynomial 85, [41, 53, 81], ⟨359, true, (462413/1000000)⟩⟩, ⟨.polynomial 86, [88, 87, 39], ⟨139, true, (369147/1000000)⟩⟩, ⟨.polynomial 87, [41, 59, 38], ⟨145, true, (372197/1000000)⟩⟩, ⟨.polynomial 88, [42, 87, 84], ⟨459, true, (292977/1000000)⟩⟩, ⟨.polynomial 89, [40, 86, 17], ⟨156, true, (187943/500000)⟩⟩, ⟨.polynomial 90, [87, 86, 29], ⟨569, true, (38511/125000)⟩⟩, ⟨.polynomial 91, [14, 106, 111, 55, 85], ⟨15, true, (124399/1000000)⟩⟩]
def state16 : List Endpoint := [⟨15, true, (124399/1000000)⟩, ⟨569, true, (38511/125000)⟩, ⟨156, true, (187943/500000)⟩, ⟨459, true, (292977/1000000)⟩, ⟨145, true, (372197/1000000)⟩, ⟨139, true, (369147/1000000)⟩, ⟨359, true, (462413/1000000)⟩, ⟨245, true, (412909/1000000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.polynomial 7, [113, 66, 110, 105, 80], ⟨38, true, (22907/200000)⟩⟩, ⟨.polynomial 92, [114, 23, 56, 9, 51], ⟨123, true, (35181/250000)⟩⟩, ⟨.polynomial 93, [10, 98, 107, 20, 46], ⟨234, true, (16069/125000)⟩⟩, ⟨.polynomial 94, [100, 24, 21, 97, 50], ⟨346, true, (126283/1000000)⟩⟩, ⟨.polynomial 11, [99, 97, 10, 98, 76], ⟨356, true, (173813/1000000)⟩⟩, ⟨.polynomial 95, [71, 98, 11, 37, 41], ⟨389, true, (169891/1000000)⟩⟩, ⟨.polynomial 96, [3, 98, 13, 102, 59], ⟨248, true, (164561/1000000)⟩⟩, ⟨.polynomial 12, [117, 107, 115, 16, 94], ⟨357, true, (39459/250000)⟩⟩]
def state17 : List Endpoint := [⟨357, true, (39459/250000)⟩, ⟨248, true, (164561/1000000)⟩, ⟨389, true, (169891/1000000)⟩, ⟨356, true, (173813/1000000)⟩, ⟨346, true, (126283/1000000)⟩, ⟨234, true, (16069/125000)⟩, ⟨123, true, (35181/250000)⟩, ⟨38, true, (22907/200000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def steps18 : List Step := [⟨.polynomial 13, [22, 108, 116, 15, 95], ⟨457, true, (28701/250000)⟩⟩, ⟨.polynomial 15, [9, 1, 117, 104, 94], ⟨157, true, (5149/50000)⟩⟩, ⟨.polynomial 16, [120, 100, 10, 16, 84], ⟨59, true, (149333/1000000)⟩⟩, ⟨.polynomial 23, [123, 27, 118, 115, 86], ⟨14, true, (36707/250000)⟩⟩, ⟨.polynomial 97, [24, 44, 118, 7, 22], ⟨36, true, (124551/1000000)⟩⟩, ⟨.polynomial 25, [12, 105, 24, 109, 95], ⟨358, true, (29611/200000)⟩⟩, ⟨.polynomial 98, [12, 122, 36, 29, 22, 14, 99], ⟨127, true, (278293/1000000)⟩⟩, ⟨.polynomial 99, [47, 4, 9, 27, 108, 26, 100], ⟨689, true, (170551/1000000)⟩⟩]
def state18 : List Endpoint := [⟨689, true, (170551/1000000)⟩, ⟨127, true, (278293/1000000)⟩, ⟨358, true, (29611/200000)⟩, ⟨36, true, (124551/1000000)⟩, ⟨14, true, (36707/250000)⟩, ⟨59, true, (149333/1000000)⟩, ⟨157, true, (5149/50000)⟩, ⟨457, true, (28701/250000)⟩] ++ state17
theorem checked18 : replayWithCorners facts clauses state17 steps18 = some state18 := by
  decide +kernel

def kept19 : List Endpoint := [⟨689, true, (170551/1000000)⟩, ⟨127, true, (278293/1000000)⟩, ⟨358, true, (29611/200000)⟩, ⟨36, true, (124551/1000000)⟩, ⟨14, true, (36707/250000)⟩, ⟨59, true, (149333/1000000)⟩, ⟨157, true, (5149/50000)⟩, ⟨457, true, (28701/250000)⟩, ⟨357, true, (39459/250000)⟩, ⟨248, true, (164561/1000000)⟩, ⟨389, true, (169891/1000000)⟩, ⟨346, true, (126283/1000000)⟩, ⟨38, true, (22907/200000)⟩, ⟨15, true, (124399/1000000)⟩, ⟨569, true, (38511/125000)⟩, ⟨156, true, (187943/500000)⟩, ⟨459, true, (292977/1000000)⟩, ⟨145, true, (372197/1000000)⟩, ⟨139, true, (369147/1000000)⟩, ⟨359, true, (462413/1000000)⟩, ⟨245, true, (412909/1000000)⟩, ⟨237, true, (66183/200000)⟩, ⟨58, true, (696311/1000000)⟩, ⟨56, true, (351197/1000000)⟩, ⟨48, true, (316913/1000000)⟩, ⟨45, true, (93693/250000)⟩, ⟨25, true, (81843/200000)⟩, ⟨378, true, (29561/250000)⟩, ⟨347, true, (191837/1000000)⟩, ⟨678, true, (160013/1000000)⟩, ⟨367, true, (57717/500000)⟩, ⟨137, true, (26457/62500)⟩, ⟨37, true, (25767/62500)⟩, ⟨456, true, (226909/1000000)⟩, ⟨17, true, (106041/1000000)⟩, ⟨26, true, (128139/1000000)⟩, ⟨368, true, (100363/1000000)⟩, ⟨467, true, (13637/100000)⟩, ⟨16, true, (1594/15625)⟩, ⟨236, true, (122481/1000000)⟩, ⟨356, false, (17663/50000)⟩, ⟨56, false, (25593/50000)⟩, ⟨678, false, (261853/1000000)⟩, ⟨478, true, (66593/500000)⟩, ⟨568, true, (126057/500000)⟩, ⟨179, true, (118111/1000000)⟩, ⟨137, false, (135877/250000)⟩, ⟨78, false, (586749/1000000)⟩, ⟨37, false, (565579/1000000)⟩, ⟨159, false, (249/1000)⟩, ⟨23, false, (249/1000)⟩, ⟨345, false, (153/500)⟩, ⟨13, true, (121551/1000000)⟩, ⟨379, true, (218669/1000000)⟩, ⟨469, true, (213843/1000000)⟩, ⟨589, false, (31873512469/50000000000)⟩, ⟨459, false, (42988630191/100000000000)⟩, ⟨145, false, (279981/500000)⟩, ⟨359, false, (68231/100000)⟩, ⟨135, false, (408703/500000)⟩, ⟨129, false, (12440664309/31250000000)⟩, ⟨125, false, (23866427739/31250000000)⟩, ⟨249, false, (108113/125000)⟩, ⟨245, false, (336612383657/500000000000)⟩, ⟨239, false, (68231/100000)⟩, ⟨58, false, (428486969007/500000000000)⟩, ⟨48, false, (254663/500000)⟩, ⟨45, false, (168396456269/250000000000)⟩, ⟨39, false, (3691167299/5000000000)⟩, ⟨35, false, (408703/500000)⟩, ⟨29, false, (2583122207/6250000000)⟩, ⟨25, false, (79760125559/125000000000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (220019/500000)⟩, ⟨345, true, (91297/500000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (225443997281/500000000000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (220019/500000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked19 : references state18 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 27, 28, 29, 30, 31, 33, 34, 35, 37, 38, 39, 43, 45, 46, 48, 49, 50, 51, 52, 53, 54, 55, 56, 58, 63, 65, 66, 67, 68, 69, 71, 76, 77, 85, 86, 87, 89, 90, 91, 92, 93, 94, 95, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 128, 129] = some kept19 := by decide +kernel

def steps19 : List Step := [⟨.polynomial 28, [74, 3, 18, 23, 19, 38, 59], ⟨69, true, (46097/200000)⟩⟩, ⟨.polynomial 100, [75, 33, 19, 93, 20, 35, 60], ⟨79, true, (148893/1000000)⟩⟩, ⟨.polynomial 101, [75, 14, 32, 24, 10, 92, 49], ⟨356, true, (180159/1000000)⟩⟩, ⟨.polynomial 29, [17, 15, 80, 25, 22, 93, 43], ⟨89, true, (404937/1000000)⟩⟩, ⟨.polynomial 102, [83, 39, 17, 43, 56, 89, 73], ⟨126, true, (70631/500000)⟩⟩, ⟨.polynomial 103, [50, 44, 58, 0, 23, 88, 51], ⟨269, true, (29323/200000)⟩⟩, ⟨.polynomial 32, [31, 24, 22, 58, 11, 87, 65], ⟨49, true, (293207/1000000)⟩⟩, ⟨.polynomial 104, [11, 37, 45, 35, 100, 38, 55], ⟨146, true, (4193/31250)⟩⟩]
def state19 : List Endpoint := [⟨146, true, (4193/31250)⟩, ⟨49, true, (293207/1000000)⟩, ⟨269, true, (29323/200000)⟩, ⟨126, true, (70631/500000)⟩, ⟨89, true, (404937/1000000)⟩, ⟨356, true, (180159/1000000)⟩, ⟨79, true, (148893/1000000)⟩, ⟨69, true, (46097/200000)⟩] ++ kept19
theorem checked19 : replayWithCorners facts clauses kept19 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.polynomial 105, [23, 61, 81, 26, 14, 85, 66], ⟨167, true, (11551/62500)⟩⟩, ⟨.polynomial 106, [31, 84, 5, 16, 14, 52, 64], ⟨47, true, (20571/100000)⟩⟩, ⟨.polynomial 34, [89, 85, 84, 38, 28, 17, 68], ⟨147, true, (45713/250000)⟩⟩, ⟨.polynomial 36, [37, 86, 95, 4, 103, 97, 67], ⟨27, true, (124751/500000)⟩⟩, ⟨.polynomial 37, [35, 87, 85, 5, 104, 66, 68], ⟨67, true, (185669/1000000)⟩⟩, ⟨.polynomial 107, [10, 104, 36, 31, 16, 87, 82], ⟨169, true, (193271/1000000)⟩⟩, ⟨.polynomial 108, [94, 97, 23, 44, 103, 51, 56], ⟨234, true, (154007/1000000)⟩⟩, ⟨.polynomial 109, [111, 44, 36, 105, 3, 51, 63], ⟨268, true, (124999/1000000)⟩⟩]
def state20 : List Endpoint := [⟨268, true, (124999/1000000)⟩, ⟨234, true, (154007/1000000)⟩, ⟨169, true, (193271/1000000)⟩, ⟨67, true, (185669/1000000)⟩, ⟨27, true, (124751/500000)⟩, ⟨147, true, (45713/250000)⟩, ⟨47, true, (20571/100000)⟩, ⟨167, true, (11551/62500)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.polynomial 44, [98, 2, 33, 93, 97, 30, 75], ⟨469, true, (125687/500000)⟩⟩, ⟨.polynomial 46, [93, 15, 39, 92, 41, 89, 84], ⟨789, true, (3209/20000)⟩⟩, ⟨.polynomial 48, [100, 63, 97, 93, 99, 90, 75], ⟨379, true, (113429/500000)⟩⟩, ⟨.polynomial 110, [34, 94, 11, 91, 52, 64, 76], ⟨679, true, (132573/1000000)⟩⟩, ⟨.polynomial 111, [70, 46, 89], ⟨235, false, (657191/1000000)⟩⟩, ⟨.polynomial 49, [9, 113, 105], ⟨25, true, (217751/500000)⟩⟩, ⟨.polynomial 112, [25, 115, 33], ⟨34, true, (171917/500000)⟩⟩, ⟨.polynomial 50, [26, 10, 53], ⟨37, true, (212827/500000)⟩⟩]
def state21 : List Endpoint := [⟨37, true, (212827/500000)⟩, ⟨34, true, (171917/500000)⟩, ⟨25, true, (217751/500000)⟩, ⟨235, false, (657191/1000000)⟩, ⟨679, true, (132573/1000000)⟩, ⟨379, true, (113429/500000)⟩, ⟨789, true, (3209/20000)⟩, ⟨469, true, (125687/500000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def kept22 : List Endpoint := [⟨37, true, (212827/500000)⟩, ⟨34, true, (171917/500000)⟩, ⟨25, true, (217751/500000)⟩, ⟨235, false, (657191/1000000)⟩, ⟨679, true, (132573/1000000)⟩, ⟨379, true, (113429/500000)⟩, ⟨789, true, (3209/20000)⟩, ⟨469, true, (125687/500000)⟩, ⟨268, true, (124999/1000000)⟩, ⟨234, true, (154007/1000000)⟩, ⟨169, true, (193271/1000000)⟩, ⟨67, true, (185669/1000000)⟩, ⟨27, true, (124751/500000)⟩, ⟨147, true, (45713/250000)⟩, ⟨47, true, (20571/100000)⟩, ⟨167, true, (11551/62500)⟩, ⟨146, true, (4193/31250)⟩, ⟨269, true, (29323/200000)⟩, ⟨356, true, (180159/1000000)⟩, ⟨69, true, (46097/200000)⟩, ⟨689, true, (170551/1000000)⟩, ⟨127, true, (278293/1000000)⟩, ⟨358, true, (29611/200000)⟩, ⟨36, true, (124551/1000000)⟩, ⟨14, true, (36707/250000)⟩, ⟨157, true, (5149/50000)⟩, ⟨457, true, (28701/250000)⟩, ⟨357, true, (39459/250000)⟩, ⟨389, true, (169891/1000000)⟩, ⟨38, true, (22907/200000)⟩, ⟨15, true, (124399/1000000)⟩, ⟨359, true, (462413/1000000)⟩, ⟨245, true, (412909/1000000)⟩, ⟨237, true, (66183/200000)⟩, ⟨48, true, (316913/1000000)⟩, ⟨378, true, (29561/250000)⟩, ⟨678, true, (160013/1000000)⟩, ⟨367, true, (57717/500000)⟩, ⟨137, true, (26457/62500)⟩, ⟨236, true, (122481/1000000)⟩, ⟨56, false, (25593/50000)⟩, ⟨568, true, (126057/500000)⟩, ⟨137, false, (135877/250000)⟩, ⟨37, false, (565579/1000000)⟩, ⟨159, false, (249/1000)⟩, ⟨23, false, (249/1000)⟩, ⟨345, false, (153/500)⟩, ⟨589, false, (31873512469/50000000000)⟩, ⟨459, false, (42988630191/100000000000)⟩, ⟨145, false, (279981/500000)⟩, ⟨359, false, (68231/100000)⟩, ⟨135, false, (408703/500000)⟩, ⟨129, false, (12440664309/31250000000)⟩, ⟨125, false, (23866427739/31250000000)⟩, ⟨249, false, (108113/125000)⟩, ⟨245, false, (336612383657/500000000000)⟩, ⟨239, false, (68231/100000)⟩, ⟨58, false, (428486969007/500000000000)⟩, ⟨48, false, (254663/500000)⟩, ⟨45, false, (168396456269/250000000000)⟩, ⟨39, false, (3691167299/5000000000)⟩, ⟨35, false, (408703/500000)⟩, ⟨29, false, (2583122207/6250000000)⟩, ⟨25, false, (79760125559/125000000000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (220019/500000)⟩, ⟨345, true, (91297/500000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (220019/500000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked22 : references state21 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 18, 21, 23, 24, 25, 26, 27, 28, 30, 31, 32, 34, 36, 37, 43, 44, 45, 48, 51, 53, 54, 55, 63, 65, 68, 70, 72, 73, 74, 75, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120] = some kept22 := by decide +kernel

def steps22 : List Step := [⟨.polynomial 51, [23, 19, 69], ⟨39, true, (112009/250000)⟩⟩, ⟨.polynomial 52, [15, 84, 27], ⟨45, true, (206757/500000)⟩⟩, ⟨.polynomial 54, [85, 13, 67], ⟨56, true, (371669/1000000)⟩⟩, ⟨.polynomial 55, [0, 84, 44], ⟨58, true, (716783/1000000)⟩⟩, ⟨.polynomial 55, [1, 61, 85], ⟨568, false, (78461/200000)⟩⟩, ⟨.polynomial 56, [16, 86, 41], ⟨78, true, (219341/500000)⟩⟩, ⟨.polynomial 113, [87, 25, 26], ⟨89, true, (123509/250000)⟩⟩, ⟨.polynomial 57, [46, 84, 25], ⟨235, true, (9891/25000)⟩⟩]
def state22 : List Endpoint := [⟨235, true, (9891/25000)⟩, ⟨89, true, (123509/250000)⟩, ⟨78, true, (219341/500000)⟩, ⟨568, false, (78461/200000)⟩, ⟨58, true, (716783/1000000)⟩, ⟨56, true, (371669/1000000)⟩, ⟨45, true, (206757/500000)⟩, ⟨39, true, (112009/250000)⟩] ++ kept22
theorem checked22 : replayWithCorners facts clauses kept22 steps22 = some state22 := by
  decide +kernel

def steps23 : List Step := [⟨.polynomial 114, [85, 16, 49], ⟨258, true, (470113/1000000)⟩⟩, ⟨.polynomial 115, [60, 40, 53], ⟨139, false, (603993/1000000)⟩⟩, ⟨.polynomial 62, [37, 15, 74], ⟨359, true, (238847/500000)⟩⟩, ⟨.polynomial 63, [81, 80, 21], ⟨139, true, (379271/1000000)⟩⟩, ⟨.polynomial 64, [38, 25, 37], ⟨145, true, (100159/250000)⟩⟩, ⟨.polynomial 65, [39, 80, 77], ⟨459, true, (75201/250000)⟩⟩, ⟨.polynomial 66, [39, 79, 29], ⟨156, true, (95199/250000)⟩⟩, ⟨.polynomial 116, [80, 79, 19], ⟨569, true, (318573/1000000)⟩⟩]
def state23 : List Endpoint := [⟨569, true, (318573/1000000)⟩, ⟨156, true, (95199/250000)⟩, ⟨459, true, (75201/250000)⟩, ⟨145, true, (100159/250000)⟩, ⟨139, true, (379271/1000000)⟩, ⟨359, true, (238847/500000)⟩, ⟨139, false, (603993/1000000)⟩, ⟨258, true, (470113/1000000)⟩] ++ state22
theorem checked23 : replayWithCorners facts clauses state22 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.polynomial 69, [49, 58], ⟨123, true, (155103/1000000)⟩⟩, ⟨.polynomial 117, [1, 57], ⟨59, true, (79587/500000)⟩⟩, ⟨.polynomial 73, [48], ⟨13, true, (124399/1000000)⟩⟩, ⟨.polynomial 74, [6], ⟨134, false, (149841/250000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 3,5, false⟩, [83, 96, 103, 32, 105, 12], ⟨357, true, (79407/500000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 3,1, false⟩, [84, 97, 104, 33, 2, 4, 72], ⟨137, false, (134599/250000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 4,5, false⟩, [85, 98, 105, 34, 20, 54], ⟨457, true, (2409/20000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 5,8, true⟩, [86, 99, 106, 35, 19, 14], ⟨578, true, (172989/1000000)⟩⟩]
def state24 : List Endpoint := [⟨578, true, (172989/1000000)⟩, ⟨457, true, (2409/20000)⟩, ⟨137, false, (134599/250000)⟩, ⟨357, true, (79407/500000)⟩, ⟨134, false, (149841/250000)⟩, ⟨13, true, (124399/1000000)⟩, ⟨59, true, (79587/500000)⟩, ⟨123, true, (155103/1000000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [85, 42, 21, 47, 106, 12, 90], ⟨169, true, (44633/200000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 0,8, true⟩, [86, 4, 108, 25, 54, 82], ⟨78, false, (28997/50000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 4,8, true⟩, [87, 5, 109, 26, 60, 98, 94], ⟨478, true, (17063/125000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 5,1, false⟩, [88, 6, 110, 27, 57, 98], ⟨157, true, (103129/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [89, 7, 111, 28, 110, 16, 94], ⟨179, true, (12557/100000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 4,8, true⟩, [72, 66, 40, 52, 63, 101, 2], ⟨468, true, (3707/25000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 5,8, true⟩, [73, 67, 41, 53, 26, 52, 6], ⟨568, true, (134811/500000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 7,8, true⟩, [91, 100, 50, 54, 25, 66, 37], ⟨678, true, (41433/250000)⟩⟩]
def state25 : List Endpoint := [⟨678, true, (41433/250000)⟩, ⟨568, true, (134811/500000)⟩, ⟨468, true, (3707/25000)⟩, ⟨179, true, (12557/100000)⟩, ⟨157, true, (103129/1000000)⟩, ⟨478, true, (17063/125000)⟩, ⟨78, false, (28997/50000)⟩, ⟨169, true, (44633/200000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def steps26 : List Step := [⟨.barycentric ⟨(0,6,5), 7, 3,5, false⟩, [72, 97, 43, 115, 117, 50], ⟨357, true, (79413/500000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 3,9, false⟩, [73, 98, 44, 116, 32, 83, 102], ⟨379, false, (336071/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 4,8, true⟩, [74, 99, 45, 117, 68, 102, 4], ⟨478, true, (71863/500000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 6,8, true⟩, [75, 100, 46, 118, 116, 30], ⟨678, false, (58213/250000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 0,5, false⟩, [93, 5, 117, 33, 93], ⟨56, false, (30897/62500)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 0,9, true⟩, [94, 6, 118, 34, 19, 30], ⟨69, true, (14471/62500)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 3,5, true⟩, [95, 7, 119, 35, 99, 60], ⟨356, false, (309981/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 2,3, false⟩, [13, 7, 120, 50, 126, 72, 119], ⟨236, true, (8197/62500)⟩⟩]
def state26 : List Endpoint := [⟨236, true, (8197/62500)⟩, ⟨356, false, (309981/1000000)⟩, ⟨69, true, (14471/62500)⟩, ⟨56, false, (30897/62500)⟩, ⟨678, false, (58213/250000)⟩, ⟨478, true, (71863/500000)⟩, ⟨379, false, (336071/1000000)⟩, ⟨357, true, (79413/500000)⟩] ++ state25
theorem checked26 : replayWithCorners facts clauses state25 steps26 = some state26 := by
  decide +kernel

def kept27 : List Endpoint := [⟨236, true, (8197/62500)⟩, ⟨356, false, (309981/1000000)⟩, ⟨69, true, (14471/62500)⟩, ⟨56, false, (30897/62500)⟩, ⟨678, false, (58213/250000)⟩, ⟨478, true, (71863/500000)⟩, ⟨379, false, (336071/1000000)⟩, ⟨357, true, (79413/500000)⟩, ⟨568, true, (134811/500000)⟩, ⟨468, true, (3707/25000)⟩, ⟨179, true, (12557/100000)⟩, ⟨157, true, (103129/1000000)⟩, ⟨78, false, (28997/50000)⟩, ⟨169, true, (44633/200000)⟩, ⟨457, true, (2409/20000)⟩, ⟨137, false, (134599/250000)⟩, ⟨134, false, (149841/250000)⟩, ⟨59, true, (79587/500000)⟩, ⟨123, true, (155103/1000000)⟩, ⟨569, true, (318573/1000000)⟩, ⟨156, true, (95199/250000)⟩, ⟨459, true, (75201/250000)⟩, ⟨139, true, (379271/1000000)⟩, ⟨359, true, (238847/500000)⟩, ⟨139, false, (603993/1000000)⟩, ⟨56, true, (371669/1000000)⟩, ⟨39, true, (112009/250000)⟩, ⟨34, true, (171917/500000)⟩, ⟨25, true, (217751/500000)⟩, ⟨235, false, (657191/1000000)⟩, ⟨379, true, (113429/500000)⟩, ⟨469, true, (125687/500000)⟩, ⟨234, true, (154007/1000000)⟩, ⟨47, true, (20571/100000)⟩, ⟨167, true, (11551/62500)⟩, ⟨146, true, (4193/31250)⟩, ⟨269, true, (29323/200000)⟩, ⟨689, true, (170551/1000000)⟩, ⟨127, true, (278293/1000000)⟩, ⟨358, true, (29611/200000)⟩, ⟨14, true, (36707/250000)⟩, ⟨389, true, (169891/1000000)⟩, ⟨15, true, (124399/1000000)⟩, ⟨245, true, (412909/1000000)⟩, ⟨367, true, (57717/500000)⟩, ⟨137, true, (26457/62500)⟩, ⟨37, false, (565579/1000000)⟩, ⟨23, false, (249/1000)⟩, ⟨345, false, (153/500)⟩, ⟨589, false, (31873512469/50000000000)⟩, ⟨459, false, (42988630191/100000000000)⟩, ⟨145, false, (279981/500000)⟩, ⟨135, false, (408703/500000)⟩, ⟨129, false, (12440664309/31250000000)⟩, ⟨125, false, (23866427739/31250000000)⟩, ⟨249, false, (108113/125000)⟩, ⟨245, false, (336612383657/500000000000)⟩, ⟨239, false, (68231/100000)⟩, ⟨58, false, (428486969007/500000000000)⟩, ⟨48, false, (254663/500000)⟩, ⟨45, false, (168396456269/250000000000)⟩, ⟨39, false, (3691167299/5000000000)⟩, ⟨35, false, (408703/500000)⟩, ⟨29, false, (2583122207/6250000000)⟩, ⟨25, false, (79760125559/125000000000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (220019/500000)⟩, ⟨345, true, (91297/500000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (220019/500000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked27 : references state26 [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 12, 14, 15, 17, 18, 20, 22, 23, 24, 25, 26, 28, 29, 30, 37, 39, 41, 42, 43, 45, 47, 49, 54, 55, 56, 57, 60, 61, 62, 64, 68, 70, 72, 77, 78, 83, 85, 86, 87, 88, 89, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127] = some kept27 := by decide +kernel

def steps27 : List Step := [⟨.barycentric ⟨(2,3,9), 6, 4,5, false⟩, [57, 70, 36, 0, 43, 75, 21], ⟨456, true, (59177/250000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 0,1, true⟩, [57, 0, 79, 80, 88, 41, 43], ⟨16, true, (104773/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 3,8, false⟩, [57, 33, 38, 81, 83, 75, 43], ⟨368, true, (101267/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 3,4, false⟩, [57, 14, 41, 80, 35, 78, 77], ⟨347, true, (99627/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,2, false⟩, [56, 15, 49, 11, 92, 32, 91], ⟨27, true, (67593/250000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 5,1, true⟩, [57, 16, 50, 12, 57], ⟨157, false, (58817/250000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 3,4, false⟩, [21, 40, 50, 77, 80, 2], ⟨346, true, (128763/1000000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 5,1, true⟩, [22, 41, 51, 78, 59, 1], ⟨156, false, (135399/250000)⟩⟩]
def state27 : List Endpoint := [⟨156, false, (135399/250000)⟩, ⟨346, true, (128763/1000000)⟩, ⟨157, false, (58817/250000)⟩, ⟨27, true, (67593/250000)⟩, ⟨347, true, (99627/500000)⟩, ⟨368, true, (101267/1000000)⟩, ⟨16, true, (104773/1000000)⟩, ⟨456, true, (59177/250000)⟩] ++ kept27
theorem checked27 : replayWithCorners facts clauses kept27 steps27 = some state27 := by
  decide +kernel

def steps28 : List Step := [⟨.barycentric ⟨(3,9,1), 6, 3,5, false⟩, [32, 21, 78, 79, 80, 31], ⟨356, true, (180411/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 0,3, false⟩, [59, 74, 77, 23, 36, 95, 35], ⟨37, true, (28049/62500)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 0,1, true⟩, [60, 75, 78, 24, 50, 52, 93], ⟨17, true, (111437/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 0,6, false⟩, [61, 76, 79, 25, 96, 36, 13], ⟨67, true, (96051/500000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 3,1, true⟩, [62, 77, 80, 26, 86, 84, 34], ⟨137, true, (57563/125000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 3,6, true⟩, [63, 78, 81, 27, 6, 4, 83], ⟨367, true, (119647/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 3,8, false⟩, [64, 79, 82, 28, 87, 53, 55], ⟨378, true, (63227/500000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 1,6, false⟩, [65, 80, 83, 29, 50, 35, 28], ⟨167, true, (106231/500000)⟩⟩]
def state28 : List Endpoint := [⟨167, true, (106231/500000)⟩, ⟨378, true, (63227/500000)⟩, ⟨367, true, (119647/1000000)⟩, ⟨137, true, (57563/125000)⟩, ⟨67, true, (96051/500000)⟩, ⟨17, true, (111437/1000000)⟩, ⟨37, true, (28049/62500)⟩, ⟨356, true, (180411/1000000)⟩] ++ state27
theorem checked28 : replayWithCorners facts clauses state27 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.barycentric ⟨(4,5,9), 7, 6,8, false⟩, [66, 81, 84, 30, 25, 24, 53], ⟨678, true, (18077/100000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 3,4, false⟩, [9, 1, 83, 28, 92, 91, 10], ⟨347, true, (20333/100000)⟩⟩, ⟨.polynomial 78, [40, 34], ⟨149, true, (235857/1000000)⟩⟩, ⟨.polynomial 0, [14, 103, 96], ⟨25, true, (114093/250000)⟩⟩, ⟨.polynomial 118, [10, 104, 27], ⟨35, true, (70061/100000)⟩⟩, ⟨.polynomial 79, [54, 105, 35], ⟨45, true, (10479/25000)⟩⟩, ⟨.polynomial 80, [107, 104, 31], ⟨48, true, (8357/25000)⟩⟩, ⟨.polynomial 81, [107, 11, 89], ⟨56, true, (189051/500000)⟩⟩]
def state29 : List Endpoint := [⟨56, true, (189051/500000)⟩, ⟨48, true, (8357/25000)⟩, ⟨45, true, (10479/25000)⟩, ⟨35, true, (70061/100000)⟩, ⟨25, true, (114093/250000)⟩, ⟨149, true, (235857/1000000)⟩, ⟨347, true, (20333/100000)⟩, ⟨678, true, (18077/100000)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def kept30 : List Endpoint := [⟨56, true, (189051/500000)⟩, ⟨48, true, (8357/25000)⟩, ⟨45, true, (10479/25000)⟩, ⟨35, true, (70061/100000)⟩, ⟨25, true, (114093/250000)⟩, ⟨149, true, (235857/1000000)⟩, ⟨347, true, (20333/100000)⟩, ⟨678, true, (18077/100000)⟩, ⟨167, true, (106231/500000)⟩, ⟨378, true, (63227/500000)⟩, ⟨367, true, (119647/1000000)⟩, ⟨137, true, (57563/125000)⟩, ⟨67, true, (96051/500000)⟩, ⟨17, true, (111437/1000000)⟩, ⟨37, true, (28049/62500)⟩, ⟨356, true, (180411/1000000)⟩, ⟨368, true, (101267/1000000)⟩, ⟨16, true, (104773/1000000)⟩, ⟨456, true, (59177/250000)⟩, ⟨236, true, (8197/62500)⟩, ⟨356, false, (309981/1000000)⟩, ⟨69, true, (14471/62500)⟩, ⟨56, false, (30897/62500)⟩, ⟨678, false, (58213/250000)⟩, ⟨478, true, (71863/500000)⟩, ⟨379, false, (336071/1000000)⟩, ⟨357, true, (79413/500000)⟩, ⟨568, true, (134811/500000)⟩, ⟨179, true, (12557/100000)⟩, ⟨157, true, (103129/1000000)⟩, ⟨78, false, (28997/50000)⟩, ⟨169, true, (44633/200000)⟩, ⟨457, true, (2409/20000)⟩, ⟨137, false, (134599/250000)⟩, ⟨134, false, (149841/250000)⟩, ⟨59, true, (79587/500000)⟩, ⟨123, true, (155103/1000000)⟩, ⟨569, true, (318573/1000000)⟩, ⟨235, false, (657191/1000000)⟩, ⟨379, true, (113429/500000)⟩, ⟨469, true, (125687/500000)⟩, ⟨234, true, (154007/1000000)⟩, ⟨689, true, (170551/1000000)⟩, ⟨358, true, (29611/200000)⟩, ⟨37, false, (565579/1000000)⟩, ⟨23, false, (249/1000)⟩, ⟨345, false, (153/500)⟩, ⟨589, false, (31873512469/50000000000)⟩, ⟨459, false, (42988630191/100000000000)⟩, ⟨145, false, (279981/500000)⟩, ⟨135, false, (408703/500000)⟩, ⟨129, false, (12440664309/31250000000)⟩, ⟨58, false, (428486969007/500000000000)⟩, ⟨48, false, (254663/500000)⟩, ⟨45, false, (168396456269/250000000000)⟩, ⟨39, false, (3691167299/5000000000)⟩, ⟨35, false, (408703/500000)⟩, ⟨29, false, (2583122207/6250000000)⟩, ⟨25, false, (79760125559/125000000000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (220019/500000)⟩, ⟨345, true, (91297/500000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (220019/500000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked30 : references state29 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 53, 54, 55, 56, 61, 63, 70, 71, 72, 73, 74, 75, 76, 77, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 111, 112] = some kept30 := by decide +kernel

def steps30 : List Step := [⟨.polynomial 82, [0, 75, 27], ⟨58, true, (185181/250000)⟩⟩, ⟨.polynomial 82, [53, 1, 76], ⟨568, false, (24117/62500)⟩⟩, ⟨.polynomial 119, [14, 77, 9], ⟨78, true, (29117/62500)⟩⟩, ⟨.polynomial 119, [33, 78, 10], ⟨67, false, (30617/100000)⟩⟩, ⟨.polynomial 120, [79, 25, 46], ⟨89, true, (495087/1000000)⟩⟩, ⟨.polynomial 83, [24, 76, 20], ⟨235, true, (404563/1000000)⟩⟩, ⟨.polynomial 1, [78, 77, 24], ⟨245, true, (105677/250000)⟩⟩, ⟨.polynomial 121, [33, 18, 36], ⟨135, true, (722459/1000000)⟩⟩]
def state30 : List Endpoint := [⟨135, true, (722459/1000000)⟩, ⟨245, true, (105677/250000)⟩, ⟨235, true, (404563/1000000)⟩, ⟨89, true, (495087/1000000)⟩, ⟨67, false, (30617/100000)⟩, ⟨78, true, (29117/62500)⟩, ⟨568, false, (24117/62500)⟩, ⟨58, true, (185181/250000)⟩] ++ kept30
theorem checked30 : replayWithCorners facts clauses kept30 steps30 = some state30 := by
  decide +kernel

def steps31 : List Step := [⟨.polynomial 121, [58, 19, 37], ⟨357, false, (253773/1000000)⟩⟩, ⟨.polynomial 85, [35, 48, 68], ⟨359, true, (119671/250000)⟩⟩, ⟨.polynomial 86, [75, 74, 41], ⟨139, true, (81833/200000)⟩⟩, ⟨.polynomial 88, [43, 73, 70], ⟨459, true, (6129/20000)⟩⟩, ⟨.polynomial 89, [41, 72, 20], ⟨156, true, (408591/1000000)⟩⟩, ⟨.polynomial 91, [17, 89, 92, 48, 70], ⟨15, true, (138509/1000000)⟩⟩, ⟨.polynomial 7, [94, 57, 17, 88, 52], ⟨38, true, (24019/200000)⟩⟩, ⟨.polynomial 122, [51, 58, 89, 7, 53], ⟨138, true, (68589/500000)⟩⟩]
def state31 : List Endpoint := [⟨138, true, (68589/500000)⟩, ⟨38, true, (24019/200000)⟩, ⟨15, true, (138509/1000000)⟩, ⟨156, true, (408591/1000000)⟩, ⟨459, true, (6129/20000)⟩, ⟨139, true, (81833/200000)⟩, ⟨359, true, (119671/250000)⟩, ⟨357, false, (253773/1000000)⟩] ++ state30
theorem checked31 : replayWithCorners facts clauses state30 steps31 = some state31 := by
  decide +kernel

def steps32 : List Step := [⟨.polynomial 123, [84, 0, 82, 8, 50], ⟨358, true, (15389/100000)⟩⟩, ⟨.polynomial 124, [9, 27, 43, 82, 50], ⟨356, true, (37597/200000)⟩⟩, ⟨.polynomial 95, [1, 82, 8, 34, 38], ⟨389, true, (4051/20000)⟩⟩, ⟨.polynomial 96, [60, 82, 12, 85, 65], ⟨248, true, (43819/250000)⟩⟩, ⟨.polynomial 12, [23, 90, 97, 14, 78], ⟨357, true, (80539/500000)⟩⟩, ⟨.polynomial 15, [7, 0, 98, 13, 77], ⟨157, true, (27373/250000)⟩⟩, ⟨.polynomial 16, [25, 83, 8, 12, 72], ⟨59, true, (20103/125000)⟩⟩, ⟨.polynomial 125, [25, 83, 100, 41, 45], ⟨457, true, (24677/200000)⟩⟩]
def state32 : List Endpoint := [⟨457, true, (24677/200000)⟩, ⟨59, true, (20103/125000)⟩, ⟨157, true, (27373/250000)⟩, ⟨357, true, (80539/500000)⟩, ⟨248, true, (43819/250000)⟩, ⟨389, true, (4051/20000)⟩, ⟨356, true, (37597/200000)⟩, ⟨358, true, (15389/100000)⟩] ++ state31
theorem checked32 : replayWithCorners facts clauses state31 steps32 = some state32 := by
  decide +kernel

def steps33 : List Step := [⟨.polynomial 126, [103, 13, 100, 60, 75], ⟨13, true, (65909/500000)⟩⟩, ⟨.polynomial 23, [104, 30, 101, 98, 76], ⟨14, true, (31579/200000)⟩⟩, ⟨.polynomial 97, [26, 42, 101, 8, 24], ⟨36, true, (72267/500000)⟩⟩, ⟨.polynomial 127, [41, 87, 104, 37, 23], ⟨357, true, (86331/500000)⟩⟩, ⟨.polynomial 128, [105, 35, 25, 88, 24], ⟨578, true, (196419/1000000)⟩⟩, ⟨.polynomial 129, [35, 57, 40, 91, 54], ⟨147, true, (101703/500000)⟩⟩, ⟨.polynomial 130, [41, 90, 40, 8, 21], ⟨167, true, (220383/1000000)⟩⟩, ⟨.polynomial 25, [16, 94, 30, 97, 84], ⟨358, true, (7859/50000)⟩⟩]
def state33 : List Endpoint := [⟨358, true, (7859/50000)⟩, ⟨167, true, (220383/1000000)⟩, ⟨147, true, (101703/500000)⟩, ⟨578, true, (196419/1000000)⟩, ⟨357, true, (86331/500000)⟩, ⟨36, true, (72267/500000)⟩, ⟨14, true, (31579/200000)⟩, ⟨13, true, (65909/500000)⟩] ++ state32
theorem checked33 : replayWithCorners facts clauses state32 steps33 = some state33 := by
  decide +kernel

def kept34 : List Endpoint := [⟨358, true, (7859/50000)⟩, ⟨167, true, (220383/1000000)⟩, ⟨147, true, (101703/500000)⟩, ⟨578, true, (196419/1000000)⟩, ⟨357, true, (86331/500000)⟩, ⟨36, true, (72267/500000)⟩, ⟨14, true, (31579/200000)⟩, ⟨13, true, (65909/500000)⟩, ⟨457, true, (24677/200000)⟩, ⟨59, true, (20103/125000)⟩, ⟨157, true, (27373/250000)⟩, ⟨248, true, (43819/250000)⟩, ⟨389, true, (4051/20000)⟩, ⟨38, true, (24019/200000)⟩, ⟨15, true, (138509/1000000)⟩, ⟨156, true, (408591/1000000)⟩, ⟨459, true, (6129/20000)⟩, ⟨139, true, (81833/200000)⟩, ⟨359, true, (119671/250000)⟩, ⟨357, false, (253773/1000000)⟩, ⟨89, true, (495087/1000000)⟩, ⟨568, false, (24117/62500)⟩, ⟨58, true, (185181/250000)⟩, ⟨56, true, (189051/500000)⟩, ⟨48, true, (8357/25000)⟩, ⟨45, true, (10479/25000)⟩, ⟨35, true, (70061/100000)⟩, ⟨25, true, (114093/250000)⟩, ⟨347, true, (20333/100000)⟩, ⟨678, true, (18077/100000)⟩, ⟨378, true, (63227/500000)⟩, ⟨367, true, (119647/1000000)⟩, ⟨137, true, (57563/125000)⟩, ⟨17, true, (111437/1000000)⟩, ⟨37, true, (28049/62500)⟩, ⟨368, true, (101267/1000000)⟩, ⟨16, true, (104773/1000000)⟩, ⟨456, true, (59177/250000)⟩, ⟨678, false, (58213/250000)⟩, ⟨478, true, (71863/500000)⟩, ⟨379, false, (336071/1000000)⟩, ⟨179, true, (12557/100000)⟩, ⟨78, false, (28997/50000)⟩, ⟨137, false, (134599/250000)⟩, ⟨569, true, (318573/1000000)⟩, ⟨379, true, (113429/500000)⟩, ⟨469, true, (125687/500000)⟩, ⟨37, false, (565579/1000000)⟩, ⟨23, false, (249/1000)⟩, ⟨589, false, (31873512469/50000000000)⟩, ⟨459, false, (42988630191/100000000000)⟩, ⟨145, false, (279981/500000)⟩, ⟨135, false, (408703/500000)⟩, ⟨58, false, (428486969007/500000000000)⟩, ⟨45, false, (168396456269/250000000000)⟩, ⟨39, false, (3691167299/5000000000)⟩, ⟨35, false, (408703/500000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (220019/500000)⟩, ⟨345, true, (91297/500000)⟩, ⟨267, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked34 : references state33 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 17, 18, 19, 20, 21, 22, 23, 27, 30, 31, 32, 33, 34, 35, 36, 38, 39, 41, 42, 43, 45, 46, 48, 49, 50, 55, 56, 57, 60, 62, 65, 69, 71, 72, 76, 77, 79, 80, 81, 82, 84, 86, 87, 88, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 106, 107, 108, 109, 110, 112] = some kept34 := by decide +kernel

def steps34 : List Step := [⟨.polynomial 99, [35, 9, 12, 23, 62, 22, 56], ⟨689, true, (197891/1000000)⟩⟩, ⟨.polynomial 100, [60, 35, 18, 72, 19, 34, 53], ⟨79, true, (162871/1000000)⟩⟩, ⟨.polynomial 101, [60, 15, 33, 24, 6, 71, 44], ⟨356, true, (39953/200000)⟩⟩, ⟨.polynomial 131, [9, 7, 5, 29, 36, 69, 55], ⟨47, true, (232587/1000000)⟩⟩, ⟨.polynomial 32, [29, 21, 20, 11, 13, 69, 56], ⟨49, true, (345813/1000000)⟩⟩, ⟨.polynomial 132, [1, 40, 44, 10, 29, 36, 47], ⟨346, true, (72699/500000)⟩⟩, ⟨.polynomial 104, [12, 37, 42, 34, 78, 38, 53], ⟨146, true, (146791/1000000)⟩⟩, ⟨.polynomial 133, [21, 52, 66, 41, 77, 11, 50], ⟨59, true, (165707/1000000)⟩⟩]
def state34 : List Endpoint := [⟨59, true, (165707/1000000)⟩, ⟨146, true, (146791/1000000)⟩, ⟨346, true, (72699/500000)⟩, ⟨49, true, (345813/1000000)⟩, ⟨47, true, (232587/1000000)⟩, ⟨356, true, (39953/200000)⟩, ⟨79, true, (162871/1000000)⟩, ⟨689, true, (197891/1000000)⟩] ++ kept34
theorem checked34 : replayWithCorners facts clauses kept34 steps34 = some state34 := by
  decide +kernel

def steps35 : List Step := [⟨.polynomial 134, [31, 38, 77, 12, 30, 39, 55], ⟨568, true, (269627/1000000)⟩⟩, ⟨.polynomial 135, [32, 21, 78, 27, 31, 71, 30], ⟨39, true, (123091/250000)⟩⟩, ⟨.polynomial 106, [32, 70, 30, 18, 2, 49, 59], ⟨47, true, (193/800)⟩⟩, ⟨.polynomial 136, [2, 71, 10, 19, 55, 50, 60], ⟨467, true, (18683/125000)⟩⟩, ⟨.polynomial 37, [35, 72, 70, 7, 83, 58, 62], ⟨67, true, (21099/100000)⟩⟩, ⟨.polynomial 137, [18, 70, 75, 84, 3, 71, 32], ⟨69, true, (53497/200000)⟩⟩, ⟨.polynomial 107, [11, 84, 37, 31, 19, 73, 70], ⟨169, true, (228437/1000000)⟩⟩, ⟨.polynomial 108, [79, 82, 26, 46, 83, 3, 53], ⟨234, true, (186901/1000000)⟩⟩]
def state35 : List Endpoint := [⟨234, true, (186901/1000000)⟩, ⟨169, true, (228437/1000000)⟩, ⟨69, true, (53497/200000)⟩, ⟨67, true, (21099/100000)⟩, ⟨467, true, (18683/125000)⟩, ⟨47, true, (193/800)⟩, ⟨39, true, (123091/250000)⟩, ⟨568, true, (269627/1000000)⟩] ++ state34
theorem checked35 : replayWithCorners facts clauses state34 steps35 = some state35 := by
  decide +kernel

def kept36 : List Endpoint := [⟨234, true, (186901/1000000)⟩, ⟨169, true, (228437/1000000)⟩, ⟨69, true, (53497/200000)⟩, ⟨67, true, (21099/100000)⟩, ⟨47, true, (193/800)⟩, ⟨568, true, (269627/1000000)⟩, ⟨146, true, (146791/1000000)⟩, ⟨346, true, (72699/500000)⟩, ⟨356, true, (39953/200000)⟩, ⟨79, true, (162871/1000000)⟩, ⟨689, true, (197891/1000000)⟩, ⟨358, true, (7859/50000)⟩, ⟨167, true, (220383/1000000)⟩, ⟨147, true, (101703/500000)⟩, ⟨578, true, (196419/1000000)⟩, ⟨357, true, (86331/500000)⟩, ⟨36, true, (72267/500000)⟩, ⟨457, true, (24677/200000)⟩, ⟨157, true, (27373/250000)⟩, ⟨389, true, (4051/20000)⟩, ⟨38, true, (24019/200000)⟩, ⟨15, true, (138509/1000000)⟩, ⟨156, true, (408591/1000000)⟩, ⟨58, true, (185181/250000)⟩, ⟨56, true, (189051/500000)⟩, ⟨48, true, (8357/25000)⟩, ⟨25, true, (114093/250000)⟩, ⟨678, true, (18077/100000)⟩, ⟨367, true, (119647/1000000)⟩, ⟨137, true, (57563/125000)⟩, ⟨456, true, (59177/250000)⟩, ⟨379, false, (336071/1000000)⟩, ⟨179, true, (12557/100000)⟩, ⟨23, false, (249/1000)⟩, ⟨459, false, (42988630191/100000000000)⟩, ⟨145, false, (279981/500000)⟩, ⟨135, false, (408703/500000)⟩, ⟨58, false, (428486969007/500000000000)⟩, ⟨45, false, (168396456269/250000000000)⟩, ⟨39, false, (3691167299/5000000000)⟩, ⟨35, false, (408703/500000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (220019/500000)⟩, ⟨345, true, (91297/500000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked36 : references state35 [0, 1, 2, 3, 5, 7, 9, 10, 13, 14, 15, 16, 17, 18, 19, 20, 21, 24, 26, 28, 29, 30, 31, 38, 39, 40, 43, 45, 47, 48, 53, 56, 57, 64, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 84, 85, 86, 87, 88, 89] = some kept36 := by decide +kernel

def steps36 : List Step := [⟨.polynomial 46, [45, 9, 23, 44, 25, 41, 38], ⟨789, true, (170909/1000000)⟩⟩, ⟨.polynomial 110, [23, 45, 7, 42, 31, 33, 36], ⟨679, true, (3633/25000)⟩⟩, ⟨.polynomial 111, [35, 28, 42], ⟨235, false, (305017/500000)⟩⟩, ⟨.polynomial 112, [19, 58, 10], ⟨34, true, (95733/250000)⟩⟩, ⟨.polynomial 138, [20, 28, 12], ⟨35, true, (722401/1000000)⟩⟩, ⟨.polynomial 138, [45, 21, 13], ⟨56, false, (473107/1000000)⟩⟩, ⟨.polynomial 139, [46, 60, 21], ⟨37, false, (8621/15625)⟩⟩, ⟨.polynomial 50, [23, 10, 35], ⟨37, true, (475171/1000000)⟩⟩]
def state36 : List Endpoint := [⟨37, true, (475171/1000000)⟩, ⟨37, false, (8621/15625)⟩, ⟨56, false, (473107/1000000)⟩, ⟨35, true, (722401/1000000)⟩, ⟨34, true, (95733/250000)⟩, ⟨235, false, (305017/500000)⟩, ⟨679, true, (3633/25000)⟩, ⟨789, true, (170909/1000000)⟩] ++ kept36
theorem checked36 : replayWithCorners facts clauses kept36 steps36 = some state36 := by
  decide +kernel

def steps37 : List Step := [⟨.polynomial 51, [24, 10, 54], ⟨39, true, (505019/1000000)⟩⟩, ⟨.polynomial 52, [13, 63, 26], ⟨45, true, (91527/200000)⟩⟩, ⟨.polynomial 54, [64, 13, 52], ⟨56, true, (39699/100000)⟩⟩, ⟨.polynomial 54, [5, 14, 53], ⟨57, false, (169117/1000000)⟩⟩, ⟨.polynomial 55, [1, 64, 17], ⟨58, true, (759617/1000000)⟩⟩, ⟨.polynomial 56, [16, 65, 40], ⟨78, true, (12119/25000)⟩⟩, ⟨.polynomial 113, [66, 16, 24], ⟨89, true, (69797/125000)⟩⟩, ⟨.polynomial 61, [30, 44, 33], ⟨135, true, (371329/500000)⟩⟩]
def state37 : List Endpoint := [⟨135, true, (371329/500000)⟩, ⟨89, true, (69797/125000)⟩, ⟨78, true, (12119/25000)⟩, ⟨58, true, (759617/1000000)⟩, ⟨57, false, (169117/1000000)⟩, ⟨56, true, (39699/100000)⟩, ⟨45, true, (91527/200000)⟩, ⟨39, true, (505019/1000000)⟩] ++ state36
theorem checked37 : replayWithCorners facts clauses state36 steps37 = some state37 := by
  decide +kernel

def steps38 : List Step := [⟨.polynomial 63, [63, 62, 17], ⟨139, true, (414437/1000000)⟩⟩, ⟨.polynomial 64, [34, 30, 35], ⟨145, true, (436283/1000000)⟩⟩, ⟨.polynomial 65, [35, 62, 59], ⟨459, true, (61877/200000)⟩⟩, ⟨.polynomial 66, [37, 61, 31], ⟨156, true, (3383/8000)⟩⟩, ⟨.polynomial 116, [62, 61, 18], ⟨569, true, (8283/25000)⟩⟩, ⟨.polynomial 117, [0, 15], ⟨59, true, (89047/500000)⟩⟩, ⟨.polynomial 140, [41, 53], ⟨378, true, (136009/1000000)⟩⟩, ⟨.polynomial 141, [23], ⟨123, true, (186901/1000000)⟩⟩]
def state38 : List Endpoint := [⟨123, true, (186901/1000000)⟩, ⟨378, true, (136009/1000000)⟩, ⟨59, true, (89047/500000)⟩, ⟨569, true, (8283/25000)⟩, ⟨156, true, (3383/8000)⟩, ⟨459, true, (61877/200000)⟩, ⟨145, true, (436283/1000000)⟩, ⟨139, true, (414437/1000000)⟩] ++ state37
theorem checked38 : replayWithCorners facts clauses state37 steps38 = some state38 := by
  decide +kernel

def steps39 : List Step := [⟨.polynomial 73, [45], ⟨13, true, (138509/1000000)⟩⟩, ⟨.polynomial 74, [7], ⟨134, false, (563717/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 0,8, true⟩, [66, 34, 15, 42, 46, 63], ⟨68, false, (86503/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 0,9, true⟩, [67, 35, 16, 43, 18, 5], ⟨69, true, (276763/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [68, 36, 17, 44, 81, 11, 71], ⟨169, true, (31139/125000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 3,1, false⟩, [69, 44, 83, 21, 4, 65], ⟨137, false, (522487/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 4,8, true⟩, [70, 45, 84, 22, 55, 78, 75], ⟨478, true, (28793/200000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 5,1, false⟩, [71, 46, 85, 23, 52, 15], ⟨157, true, (113753/1000000)⟩⟩]
def state39 : List Endpoint := [⟨157, true, (113753/1000000)⟩, ⟨478, true, (28793/200000)⟩, ⟨137, false, (522487/1000000)⟩, ⟨169, true, (31139/125000)⟩, ⟨69, true, (276763/1000000)⟩, ⟨68, false, (86503/500000)⟩, ⟨134, false, (563717/1000000)⟩, ⟨13, true, (138509/1000000)⟩] ++ state38
theorem checked39 : replayWithCorners facts clauses state38 steps39 = some state39 := by
  decide +kernel

def kept40 : List Endpoint := [⟨157, true, (113753/1000000)⟩, ⟨478, true, (28793/200000)⟩, ⟨137, false, (522487/1000000)⟩, ⟨169, true, (31139/125000)⟩, ⟨69, true, (276763/1000000)⟩, ⟨68, false, (86503/500000)⟩, ⟨134, false, (563717/1000000)⟩, ⟨13, true, (138509/1000000)⟩, ⟨123, true, (186901/1000000)⟩, ⟨378, true, (136009/1000000)⟩, ⟨59, true, (89047/500000)⟩, ⟨569, true, (8283/25000)⟩, ⟨156, true, (3383/8000)⟩, ⟨459, true, (61877/200000)⟩, ⟨139, true, (414437/1000000)⟩, ⟨135, true, (371329/500000)⟩, ⟨89, true, (69797/125000)⟩, ⟨78, true, (12119/25000)⟩, ⟨58, true, (759617/1000000)⟩, ⟨57, false, (169117/1000000)⟩, ⟨56, true, (39699/100000)⟩, ⟨45, true, (91527/200000)⟩, ⟨39, true, (505019/1000000)⟩, ⟨37, false, (8621/15625)⟩, ⟨35, true, (722401/1000000)⟩, ⟨34, true, (95733/250000)⟩, ⟨235, false, (305017/500000)⟩, ⟨789, true, (170909/1000000)⟩, ⟨67, true, (21099/100000)⟩, ⟨146, true, (146791/1000000)⟩, ⟨346, true, (72699/500000)⟩, ⟨689, true, (197891/1000000)⟩, ⟨358, true, (7859/50000)⟩, ⟨167, true, (220383/1000000)⟩, ⟨578, true, (196419/1000000)⟩, ⟨357, true, (86331/500000)⟩, ⟨36, true, (72267/500000)⟩, ⟨48, true, (8357/25000)⟩, ⟨367, true, (119647/1000000)⟩, ⟨137, true, (57563/125000)⟩, ⟨459, false, (42988630191/100000000000)⟩, ⟨135, false, (408703/500000)⟩, ⟨58, false, (428486969007/500000000000)⟩, ⟨39, false, (3691167299/5000000000)⟩, ⟨35, false, (408703/500000)⟩, ⟨567, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (220019/500000)⟩, ⟨345, true, (91297/500000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked40 : references state39 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 16, 17, 18, 19, 20, 21, 22, 23, 25, 27, 28, 29, 31, 35, 38, 39, 42, 43, 44, 46, 47, 48, 57, 60, 61, 66, 68, 69, 71, 72, 74, 76, 78, 79, 80, 81, 82, 83, 84, 86, 87, 88] = some kept40 := by decide +kernel

def steps40 : List Step := [⟨.barycentric ⟨(0,3,7), 6, 0,5, false⟩, [23, 38, 28, 36, 44, 19], ⟨56, false, (18813/40000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 3,5, false⟩, [24, 39, 29, 37, 25, 36], ⟨356, true, (50471/250000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 3,1, false⟩, [25, 40, 30, 38, 9, 4], ⟨136, false, (179347/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 4,8, true⟩, [26, 41, 31, 39, 40, 52, 4], ⟨468, true, (9917/62500)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 5,8, true⟩, [27, 42, 32, 40, 22, 36, 38], ⟨568, true, (149049/500000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 4,5, false⟩, [48, 52, 9, 41, 26, 56, 18], ⟨456, true, (121033/500000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 7,8, true⟩, [49, 53, 10, 42, 23, 15, 33], ⟨678, true, (23347/125000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 0,8, true⟩, [6, 52, 35, 61, 49, 12], ⟨78, false, (22091/40000)⟩⟩]
def state40 : List Endpoint := [⟨78, false, (22091/40000)⟩, ⟨678, true, (23347/125000)⟩, ⟨456, true, (121033/500000)⟩, ⟨568, true, (149049/500000)⟩, ⟨468, true, (9917/62500)⟩, ⟨136, false, (179347/1000000)⟩, ⟨356, true, (50471/250000)⟩, ⟨56, false, (18813/40000)⟩] ++ kept40
theorem checked40 : replayWithCorners facts clauses kept40 steps40 = some state40 := by
  decide +kernel

def steps41 : List Step := [⟨.barycentric ⟨(0,6,5), 7, 3,5, false⟩, [7, 53, 36, 62, 32, 6], ⟨357, true, (45691/250000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 3,1, false⟩, [8, 54, 37, 63, 16, 50, 6], ⟨137, false, (502221/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 4,5, false⟩, [9, 55, 38, 64, 31, 4], ⟨457, true, (27671/200000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 5,8, true⟩, [10, 56, 39, 65, 29, 6], ⟨578, true, (209147/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 5,9, false⟩, [11, 57, 40, 66, 22, 23], ⟨579, true, (100729/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 0,9, true⟩, [55, 8, 66, 33, 23, 29], ⟨69, true, (34749/125000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 0,5, false⟩, [56, 2, 31, 68, 56], ⟨57, false, (163067/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 0,5, false⟩, [7, 8, 68, 43, 0, 57], ⟨56, false, (450301/1000000)⟩⟩]
def state41 : List Endpoint := [⟨56, false, (450301/1000000)⟩, ⟨57, false, (163067/1000000)⟩, ⟨69, true, (34749/125000)⟩, ⟨579, true, (100729/1000000)⟩, ⟨578, true, (209147/1000000)⟩, ⟨457, true, (27671/200000)⟩, ⟨137, false, (502221/1000000)⟩, ⟨357, true, (45691/250000)⟩] ++ state40
theorem checked41 : replayWithCorners facts clauses state40 steps41 = some state41 := by
  decide +kernel

def steps42 : List Step := [⟨.barycentric ⟨(3,5,1), 7, 5,1, true⟩, [57, 16, 55, 7, 57], ⟨157, false, (87069/500000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 3,5, false⟩, [7, 50, 55, 65, 32, 8], ⟨356, true, (210771/1000000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 5,1, true⟩, [8, 51, 56, 66, 59, 1], ⟨156, false, (7868/15625)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 0,3, false⟩, [59, 6, 65, 8, 44, 43, 41], ⟨37, true, (30979/62500)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 0,6, false⟩, [60, 7, 66, 9, 75, 40, 6], ⟨67, true, (109151/500000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 0,8, false⟩, [61, 8, 67, 10, 58, 39, 37], ⟨78, true, (498419/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 3,1, true⟩, [62, 9, 68, 11, 72, 37, 36], ⟨137, true, (491441/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 3,6, true⟩, [63, 10, 69, 12, 53, 5, 70], ⟨367, true, (26151/200000)⟩⟩]
def state42 : List Endpoint := [⟨367, true, (26151/200000)⟩, ⟨137, true, (491441/1000000)⟩, ⟨78, true, (498419/1000000)⟩, ⟨67, true, (109151/500000)⟩, ⟨37, true, (30979/62500)⟩, ⟨156, false, (7868/15625)⟩, ⟨356, true, (210771/1000000)⟩, ⟨157, false, (87069/500000)⟩] ++ state41
theorem checked42 : replayWithCorners facts clauses state41 steps42 = some state42 := by
  decide +kernel

def kept43 : List Endpoint := [⟨367, true, (26151/200000)⟩, ⟨137, true, (491441/1000000)⟩, ⟨78, true, (498419/1000000)⟩, ⟨67, true, (109151/500000)⟩, ⟨37, true, (30979/62500)⟩, ⟨156, false, (7868/15625)⟩, ⟨356, true, (210771/1000000)⟩, ⟨56, false, (450301/1000000)⟩, ⟨579, true, (100729/1000000)⟩, ⟨578, true, (209147/1000000)⟩, ⟨457, true, (27671/200000)⟩, ⟨137, false, (502221/1000000)⟩, ⟨78, false, (22091/40000)⟩, ⟨568, true, (149049/500000)⟩, ⟨468, true, (9917/62500)⟩, ⟨157, true, (113753/1000000)⟩, ⟨169, true, (31139/125000)⟩, ⟨134, false, (563717/1000000)⟩, ⟨13, true, (138509/1000000)⟩, ⟨123, true, (186901/1000000)⟩, ⟨156, true, (3383/8000)⟩, ⟨135, true, (371329/500000)⟩, ⟨235, false, (305017/500000)⟩, ⟨146, true, (146791/1000000)⟩, ⟨689, true, (197891/1000000)⟩, ⟨358, true, (7859/50000)⟩, ⟨36, true, (72267/500000)⟩, ⟨459, false, (42988630191/100000000000)⟩, ⟨135, false, (408703/500000)⟩, ⟨58, false, (428486969007/500000000000)⟩, ⟨35, false, (408703/500000)⟩, ⟨567, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (91297/500000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked43 : references state42 [0, 1, 2, 3, 4, 5, 6, 8, 11, 12, 13, 14, 16, 19, 20, 24, 27, 30, 31, 32, 36, 39, 50, 53, 55, 56, 60, 64, 65, 66, 68, 69, 70, 72, 73, 75, 76, 77, 78, 80] = some kept43 := by decide +kernel

def steps43 : List Step := [⟨.barycentric ⟨(4,5,9), 7, 1,6, false⟩, [27, 8, 32, 10, 23, 20, 16], ⟨167, true, (239449/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 6,8, false⟩, [28, 9, 33, 11, 15, 14, 25], ⟨678, true, (201457/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 3,5, false⟩, [7, 1, 33, 17, 23, 8], ⟨357, true, (184773/1000000)⟩⟩, ⟨.polynomial 118, [7, 41, 0], ⟨35, true, (773437/1000000)⟩⟩, ⟨.polynomial 81, [42, 7, 35], ⟨56, true, (202151/500000)⟩⟩, ⟨.polynomial 82, [34, 0, 42], ⟨568, false, (44959/125000)⟩⟩, ⟨.polynomial 142, [44, 8, 15], ⟨58, true, (400283/500000)⟩⟩, ⟨.polynomial 119, [19, 44, 5], ⟨67, false, (128909/500000)⟩⟩]
def state43 : List Endpoint := [⟨67, false, (128909/500000)⟩, ⟨58, true, (400283/500000)⟩, ⟨568, false, (44959/125000)⟩, ⟨56, true, (202151/500000)⟩, ⟨35, true, (773437/1000000)⟩, ⟨357, true, (184773/1000000)⟩, ⟨678, true, (201457/1000000)⟩, ⟨167, true, (239449/1000000)⟩] ++ kept43
theorem checked43 : replayWithCorners facts clauses kept43 steps43 = some state43 := by
  decide +kernel

def steps44 : List Step := [⟨.polynomial 121, [5, 9, 23], ⟨135, true, (789967/1000000)⟩⟩, ⟨.polynomial 121, [37, 10, 24], ⟨357, false, (53053/250000)⟩⟩, ⟨.polynomial 7, [49, 35, 6, 46, 32], ⟨38, true, (141873/1000000)⟩⟩, ⟨.polynomial 143, [41, 28, 29, 46, 2], ⟨34, false, (551283/1000000)⟩⟩, ⟨.polynomial 8, [8, 46, 1, 47, 0], ⟨358, true, (177467/1000000)⟩⟩, ⟨.polynomial 122, [32, 0, 49, 4, 35], ⟨138, true, (87401/500000)⟩⟩, ⟨.polynomial 123, [49, 0, 48, 5, 31], ⟨358, true, (93473/500000)⟩⟩, ⟨.polynomial 124, [6, 15, 12, 48, 26], ⟨356, true, (119943/500000)⟩⟩]
def state44 : List Endpoint := [⟨356, true, (119943/500000)⟩, ⟨358, true, (93473/500000)⟩, ⟨138, true, (87401/500000)⟩, ⟨358, true, (177467/1000000)⟩, ⟨34, false, (551283/1000000)⟩, ⟨38, true, (141873/1000000)⟩, ⟨357, false, (53053/250000)⟩, ⟨135, true, (789967/1000000)⟩] ++ state43
theorem checked44 : replayWithCorners facts clauses state43 steps44 = some state44 := by
  decide +kernel

def kept45 : List Endpoint := [⟨356, true, (119943/500000)⟩, ⟨358, true, (93473/500000)⟩, ⟨357, false, (53053/250000)⟩, ⟨67, false, (128909/500000)⟩, ⟨58, true, (400283/500000)⟩, ⟨568, false, (44959/125000)⟩, ⟨35, true, (773437/1000000)⟩, ⟨367, true, (26151/200000)⟩, ⟨56, false, (450301/1000000)⟩, ⟨36, true, (72267/500000)⟩, ⟨567, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩]
theorem retainChecked45 : references state44 [0, 1, 6, 8, 9, 10, 12, 16, 23, 42, 47, 54] = some kept45 := by decide +kernel

def steps45 : List Step := [⟨.polynomial 17, [6, 10, 11, 0, 2], ⟨56, true, (444079/1000000)⟩⟩, ⟨.polynomial 17, [9, 3, 12, 1, 11], ⟨35, false, (393817/500000)⟩⟩, ⟨.polynomial 18, [1, 3, 6, 2, 0], ⟨568, true, (349227/1000000)⟩⟩, ⟨.polynomial 21, [14, 0, 7, 13, 11], ⟨578, true, (47493/200000)⟩⟩, ⟨.polynomial 144, [6, 9, 5, 14, 0], ⟨356, false, (248209/1000000)⟩⟩, ⟨.polynomial 145, [14, 15, 4, 12, 0], ⟨67, true, (72023/250000)⟩⟩]
def state45 : List Endpoint := [⟨67, true, (72023/250000)⟩, ⟨356, false, (248209/1000000)⟩, ⟨578, true, (47493/200000)⟩, ⟨568, true, (349227/1000000)⟩, ⟨35, false, (393817/500000)⟩, ⟨56, true, (444079/1000000)⟩] ++ kept45
theorem checked45 : replayWithCorners facts clauses kept45 steps45 = some state45 := by
  decide +kernel

theorem excluded (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 1 5)
    (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
    (hEHP : OrientHolds true (Bracket.eval W (4,1,6)))
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds false (Bracket.eval W (0,5,7)))
    (hAPR : OrientHolds false (Bracket.eval W (0,6,8)))
    (hBEP : OrientHolds true (Bracket.eval W (2,4,6)))
    (hBFP : OrientHolds false (Bracket.eval W (2,5,6)))
    (hCPS : OrientHolds false (Bracket.eval W (3,6,9)))
    (hEQS : OrientHolds true (Bracket.eval W (4,7,9))) : False := by
  have hs := signs_hold p hc hbox hEHP hEHQ hAFP hAFQ hAPR hBEP hBFP hCPS hEQS
  have hx := p.domain.area_vars
  have hr := clauses_hold p hbox hs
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
  have hstate10 := replayWithCorners_sound hs hx hr hstate9 checked10
  have hkept11 := retain_endpoints hstate10 retainChecked11
  have hstate11 := replayWithCorners_sound hs hx hr hkept11 checked11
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
  have hkept30 := retain_endpoints hstate29 retainChecked30
  have hstate30 := replayWithCorners_sound hs hx hr hkept30 checked30
  have hstate31 := replayWithCorners_sound hs hx hr hstate30 checked31
  have hstate32 := replayWithCorners_sound hs hx hr hstate31 checked32
  have hstate33 := replayWithCorners_sound hs hx hr hstate32 checked33
  have hkept34 := retain_endpoints hstate33 retainChecked34
  have hstate34 := replayWithCorners_sound hs hx hr hkept34 checked34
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
  have hkept43 := retain_endpoints hstate42 retainChecked43
  have hstate43 := replayWithCorners_sound hs hx hr hkept43 checked43
  have hstate44 := replayWithCorners_sound hs hx hr hstate43 checked44
  have hkept45 := retain_endpoints hstate44 retainChecked45
  have hstate45 := replayWithCorners_sound hs hx hr hkept45 checked45
  exact false_of_endpoints (index := areaIndex (0,6,7))
    (l := 0) (u := 9) (low := (72023/250000)) (high := (128909/500000))
    hstate45 (by decide +kernel) (by decide +kernel) (by norm_num)


end Stage1

theorem excluded (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 1 5)
    (hEHP : OrientHolds true (Bracket.eval W (4,1,6)))
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds false (Bracket.eval W (0,5,7)))
    (hAPR : OrientHolds false (Bracket.eval W (0,6,8)))
    (hBEP : OrientHolds true (Bracket.eval W (2,4,6)))
    (hBFP : OrientHolds false (Bracket.eval W (2,5,6)))
    (hCPS : OrientHolds false (Bracket.eval W (3,6,9)))
    (hEQS : OrientHolds true (Bracket.eval W (4,7,9))) : False := by
  have hbox := BoundsRpmmmmpmm.bounds_hold p hc  hEHP hEHQ hAFP hAFQ hAPR hBEP hBFP hCPS
  have hbox := Stage0.phaseOne_box p hc hbox hEHP hEHQ hAFP hAFQ hAPR hBEP hBFP hCPS hEQS
  exact Stage1.excluded p hc hbox hEHP hEHQ hAFP hAFQ hAPR hBEP hBFP hCPS hEQS

end Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.BC_FS.Rpmmmmpmmp
