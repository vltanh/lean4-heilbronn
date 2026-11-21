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
public import Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.REHABoundsRpmppm

/-! The scalar contradiction of the HA/RE route Rpmppmpmp. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.RE_HA.Rpmppmpmp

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

def facts : List SFact := [Bracket.fact (6,9,8) false, Bracket.fact (6,9,3) false, Bracket.fact (6,9,2) false, Bracket.fact (7,9,3) true, Bracket.fact (7,9,2) true, Bracket.fact (6,4,0) false, Bracket.fact (6,8,1) true, Bracket.fact (7,9,4) false, Bracket.fact (7,0,5) false, Bracket.fact (2,7,8) false, Bracket.fact (2,6,5) false, Bracket.fact (5,6,8) true, Bracket.fact (4,6,9) false, Bracket.fact (3,5,6) true, Bracket.fact (2,6,8) false, Bracket.fact (2,1,7) false, Bracket.fact (2,4,6) true, Bracket.fact (0,7,9) true, Bracket.fact (0,3,7) true, Bracket.fact (0,5,6) true, Bracket.fact (0,4,7) false, Bracket.fact (0,6,9) true, Bracket.fact (2,4,7) true, Bracket.fact (2,5,7) false, Bracket.fact (2,1,6) true, Bracket.fact (3,5,7) false, Bracket.fact (5,7,8) true] ++ base

theorem signs_hold (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 7 3)
    (hbox : BoundsRpmppm.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hAFP : OrientHolds true (Bracket.eval W (0,5,6)))
    (hAEQ : OrientHolds false (Bracket.eval W (0,4,7)))
    (hAPS : OrientHolds true (Bracket.eval W (0,6,9)))
    (hBEQ : OrientHolds true (Bracket.eval W (2,4,7)))
    (hBFQ : OrientHolds false (Bracket.eval W (2,5,7)))
    (hBHP : OrientHolds true (Bracket.eval W (2,1,6)))
    (hCFQ : OrientHolds false (Bracket.eval W (3,5,7)))
    (hFQR : OrientHolds true (Bracket.eval W (5,7,8))) : AllHold (SFact.Holds W) facts := by
  have hP := p.lower_in_radial_octagon
  have hQ := p.upper_in_radial_octagon
  let tb0 := Bracket.fact (0,5,6) true :: Bracket.fact (0,4,7) false :: Bracket.fact (0,6,9) true :: Bracket.fact (2,4,7) true :: Bracket.fact (2,5,7) false :: Bracket.fact (2,1,6) true :: Bracket.fact (3,5,7) false :: Bracket.fact (5,7,8) true :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) true hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,7) false hAEQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,9) true hAPS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,4,7) true hBEQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,5,7) false hBFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,1,6) true hBHP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,5,7) false hCFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (5,7,8) true hFQR, base_holds p hc⟩⟩⟩⟩⟩⟩⟩⟩
  have hf0 : SFact.Holds W (Bracket.fact (0,3,7) true) := by
    apply Bracket.fact_intro (0,3,7) true
    have hl := p.domain.abs_clearance (a := 0) (b := 3) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppm.Stage1.terminalBox 0 3 7 false
            [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((5345332535351/62750000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb1 := (Bracket.fact (0,3,7) true) :: tb0
  have ht1 : AllHold (SFact.Holds W) tb1 :=
    List.forall_mem_cons.mpr ⟨hf0,ht0⟩
  have hf1 : SFact.Holds W (Bracket.fact (0,7,9) true) := by
    apply Bracket.fact_intro (0,7,9) true
    have hl := p.domain.abs_clearance (a := 0) (b := 7) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppm.Stage1.terminalBox 0 7 9 false
            [(-1,[8, 13]), (1,[0, 8]), (1,[9, 12]), (-1,[0, 12])] ((20706750450057/251000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb2 := (Bracket.fact (0,7,9) true) :: tb1
  have ht2 : AllHold (SFact.Holds W) tb2 :=
    List.forall_mem_cons.mpr ⟨hf1,ht1⟩
  have hf2 : SFact.Holds W (Bracket.fact (2,4,6) true) := by
    apply Bracket.fact_intro (2,4,6) true
    have hl := p.domain.abs_clearance (a := 2) (b := 4) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppm.Stage1.terminalBox 2 4 6 false
            [(-1,[7]), (1,[1, 7]), (1,[3, 6]), (-1,[1, 3])] ((-81929881/1575025000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb3 := (Bracket.fact (2,4,6) true) :: tb2
  have ht3 : AllHold (SFact.Holds W) tb3 :=
    List.forall_mem_cons.mpr ⟨hf2,ht2⟩
  have hf3 : SFact.Holds W (Bracket.fact (2,1,7) false) := by
    apply Bracket.fact_intro (2,1,7) false
    have hl := p.domain.abs_clearance (a := 2) (b := 1) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppm.Stage1.terminalBox 2 1 7 true
            [(-1,[1, 9]), (-1,[5, 8]), (1,[1, 5])] ((1111044081651/13805000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb4 := (Bracket.fact (2,1,7) false) :: tb3
  have ht4 : AllHold (SFact.Holds W) tb4 :=
    List.forall_mem_cons.mpr ⟨hf3,ht3⟩
  have hf4 : SFact.Holds W (Bracket.fact (2,6,8) false) := by
    apply Bracket.fact_intro (2,6,8) false
    have hl := p.domain.abs_clearance (a := 2) (b := 6) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppm.Stage1.terminalBox 2 6 8 true
            [(1,[6, 11]), (-1,[1, 11]), (-1,[7, 10]), (1,[1, 7])] ((-2615226809109/62750000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb5 := (Bracket.fact (2,6,8) false) :: tb4
  have ht5 : AllHold (SFact.Holds W) tb5 :=
    List.forall_mem_cons.mpr ⟨hf4,ht4⟩
  have hf5 : SFact.Holds W (Bracket.fact (3,5,6) true) := by
    apply Bracket.fact_intro (3,5,6) true
    have hl := p.domain.abs_clearance (a := 3) (b := 5) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppm.Stage1.terminalBox 3 5 6 false
            [(-1,[4, 7]), (1,[2, 7]), (1,[6]), (-1,[2])] ((-112397/1000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb6 := (Bracket.fact (3,5,6) true) :: tb5
  have ht6 : AllHold (SFact.Holds W) tb6 :=
    List.forall_mem_cons.mpr ⟨hf5,ht5⟩
  have hf6 : SFact.Holds W (Bracket.fact (4,6,9) false) := by
    apply Bracket.fact_intro (4,6,9) false
    have hl := p.domain.abs_clearance (a := 4) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppm.Stage1.terminalBox 4 6 9 true
            [(1,[6, 13]), (-1,[3, 6]), (-1,[13]), (-1,[7, 12]), (1,[7]), (1,[3, 12])] ((21202225123803/1380500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb7 := (Bracket.fact (4,6,9) false) :: tb6
  have ht7 : AllHold (SFact.Holds W) tb7 :=
    List.forall_mem_cons.mpr ⟨hf6,ht6⟩
  have hf7 : SFact.Holds W (Bracket.fact (5,6,8) true) := by
    apply Bracket.fact_intro (5,6,8) true
    have hl := p.domain.abs_clearance (a := 5) (b := 6) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppm.Stage1.terminalBox 5 6 8 false
            [(-1,[6, 11]), (1,[6]), (1,[4, 11]), (1,[7, 10]), (-1,[4, 7]), (-1,[10])] ((-5783803440891/62750000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb8 := (Bracket.fact (5,6,8) true) :: tb7
  have ht8 : AllHold (SFact.Holds W) tb8 :=
    List.forall_mem_cons.mpr ⟨hf7,ht7⟩
  let tb16 := (Bracket.fact (7,9,3) true) :: (Bracket.fact (7,9,2) true) :: (Bracket.fact (6,4,0) false) :: (Bracket.fact (6,8,1) true) :: (Bracket.fact (7,9,4) false) :: (Bracket.fact (7,0,5) false) :: (Bracket.fact (2,7,8) false) :: (Bracket.fact (2,6,5) false) :: tb8
  have ht16 : AllHold (SFact.Holds W) tb16 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨5, .hull 4, .central false, .hull 3, false, false⟩, ⟨3, .hull 6, .central true, .hull 5, false, false⟩, ⟨5, .central true, .hull 3, .hull 4, false, false⟩, ⟨4, .central true, .hull 2, .hull 4, false, false⟩, ⟨7, .hull 4, .central false, .hull 2, false, true⟩, ⟨0, .central false, .hull 4, .hull 5, false, false⟩, ⟨1, .hull 5, .central true, .hull 4, false, true⟩, ⟨2, .hull 4, .central true, .hull 3, false, true⟩]) ht8 (by rfl)
  let tb19 := (Bracket.fact (6,9,8) false) :: (Bracket.fact (6,9,3) false) :: (Bracket.fact (6,9,2) false) :: tb16
  have ht19 : AllHold (SFact.Holds W) tb19 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨1, .central false, .hull 5, .hull 6, false, false⟩, ⟨2, .central false, .hull 4, .hull 5, false, false⟩, ⟨3, .central false, .hull 3, .hull 4, false, false⟩]) ht16 (by rfl)
  exact ht19

def seeds : List Endpoint := [⟨589, false, (43660024701/63001000000)⟩, ⟨146, false, (32841971/62750000)⟩, ⟨134, false, (220/251)⟩, ⟨345, false, (470329/1000000)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨245, false, (69/100)⟩, ⟨59, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨38, false, (68105319/125500000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (26010864349/31500500000)⟩, ⟨29, false, (28468039/50200000)⟩, ⟨12, false, (5983173/13805000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨678, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (279/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (4435883/10040000)⟩, ⟨345, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨125, true, (3545337031073/10040000000000)⟩, ⟨249, true, (482263837/1575025000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (11718162657/24200000000)⟩, ⟨245, true, (279/1000)⟩, ⟨239, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨234, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨59, true, (279/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨15, true, (279/1000)⟩, ⟨49, true, (279/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨34, true, (3905302593403/13805000000000)⟩, ⟨29, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (279/1000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : MixedPlacement a h b c e f X) (hbox : BoundsRpmppm.Stage1.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (5,8,9) false (43660024701/63001000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppm.Stage1.terminalBox 5 8 9 false
              [(-1,[10, 13]), (1,[10]), (1,[4, 13]), (1,[11, 12]), (-1,[4, 11]), (-1,[12])] ((43660024701/63001000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,1,6) true (32841971/62750000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppm.Stage1.terminalBox 4 1 6 true
              [(-1,[7]), (-1,[5, 6]), (1,[5]), (1,[3, 6])] ((32841971/62750000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,1) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppm.Stage1.terminalBox 3 4 1 true
              [(1,[5]), (-1,[2, 5]), (1,[2, 3])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,5) true (470329/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppm.Stage1.terminalBox 3 4 5 true
              [(1,[]), (-1,[2]), (-1,[3, 4]), (1,[2, 3])] ((470329/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,1) true (2908323117/3465055000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppm.Stage1.terminalBox 2 5 1 true
              [(1,[4, 5]), (-1,[1, 5]), (1,[1])] ((2908323117/3465055000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,5) true (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cap_seed hs (0,5,9) true (41580/63001) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppm.Stage1.terminalBox 0 5 9 true
              [(1,[4, 13]), (-1,[0, 4]), (-1,[12]), (1,[0, 12])] ((41580/63001))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,8) false (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppm.Stage1.terminalBox 0 5 8 false
              [(-1,[4, 11]), (1,[0, 4]), (1,[10]), (-1,[0, 10])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,1) true (41580/63001) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppm.Stage1.terminalBox 0 5 1 true
              [(1,[4, 5]), (-1,[0, 4])] ((41580/63001))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,1) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppm.Stage1.terminalBox 0 4 1 true
              [(1,[5]), (-1,[0])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,5) true (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cap_seed hs (0,3,8) true (68105319/125500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppm.Stage1.terminalBox 0 3 8 true
              [(1,[2, 11]), (-1,[0, 2]), (1,[0, 10])] ((68105319/125500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,1) true (41580/63001) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppm.Stage1.terminalBox 0 3 1 true
              [(1,[2, 5]), (-1,[0, 2])] ((41580/63001))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,5) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppm.Stage1.terminalBox 0 3 5 true
              [(1,[2]), (-1,[0, 2]), (1,[0, 4])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,4) true (26010864349/31500500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppm.Stage1.terminalBox 0 3 4 true
              [(1,[2, 3]), (-1,[0, 2]), (1,[0])] ((26010864349/31500500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,9) true (28468039/50200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppm.Stage1.terminalBox 0 2 9 true
              [(1,[1, 13]), (-1,[0, 1]), (1,[0, 12])] ((28468039/50200000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,1) true (5983173/13805000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppm.Stage1.terminalBox 0 2 1 true
              [(1,[1, 5]), (-1,[0, 1])] ((5983173/13805000))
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
    cost_seed p.domain hs (5,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (4,5,1) true (31/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppm.Stage1.terminalBox 4 5 1 false
              [(-1,[4, 5]), (1,[3, 4]), (1,[5]), (-1,[])] ((-31/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,1,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,5,1) true (529671/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppm.Stage1.terminalBox 3 5 1 false
              [(-1,[4, 5]), (1,[2, 5]), (-1,[2])] ((-529671/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,4,1) true (4435883/10040000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppm.Stage1.terminalBox 3 4 1 false
              [(-1,[5]), (1,[2, 5]), (-1,[2, 3])] ((-4435883/10040000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,5,1) true (3545337031073/10040000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppm.Stage1.terminalBox 2 5 1 false
              [(-1,[4, 5]), (1,[1, 5]), (-1,[1])] ((-3545337031073/10040000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (2,4,9) true (482263837/1575025000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppm.Stage1.terminalBox 2 4 9 false
              [(-1,[13]), (1,[1, 13]), (1,[3, 12]), (-1,[1, 3])] ((-482263837/1575025000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,4,1) true (11718162657/24200000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppm.Stage1.terminalBox 2 4 1 false
              [(-1,[5]), (1,[1, 5]), (-1,[1, 3])] ((-11718162657/24200000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,4) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,1) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,1) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,3,5) true (529671/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppm.Stage1.terminalBox 0 3 5 false
              [(-1,[2]), (1,[0, 2]), (-1,[0, 4])] ((-529671/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,3,4) true (3905302593403/13805000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppm.Stage1.terminalBox 0 3 4 false
              [(-1,[2, 3]), (1,[0, 2]), (-1,[0])] ((-3905302593403/13805000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,1) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def rel : Relation := Relation.fan (0,5,1) 6
def clause : Clause := [[(1,[15]), (-1,[56]), (-1,[156]), (-1,[16])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C0

namespace C1
def rel : Relation := Relation.plucker ⟨0,2,3,5,1⟩
def clause : Clause := [[(-1,[23, 15]), (1,[25, 13]), (-1,[12, 35])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.plucker ⟨0,3,5,1,6⟩
def clause : Clause := [[(-1,[35, 16]), (-1,[13, 56]), (1,[36, 15])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.plucker ⟨2,0,3,4,1⟩
def clause : Clause := [[(-1,[23, 124]), (1,[24, 123]), (-1,[12, 234])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨3,0,2,5,8⟩
def clause : Clause := [[(-1,[23, 358]), (-1,[35, 238]), (1,[38, 235])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨3,0,4,5,7⟩
def clause : Clause := [[(-1,[34, 357]), (-1,[35, 347]), (1,[37, 345])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨5,0,2,4,9⟩
def clause : Clause := [[(-1,[25, 459]), (1,[45, 259]), (-1,[59, 245])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨5,0,3,4,9⟩
def clause : Clause := [[(-1,[35, 459]), (1,[45, 359]), (-1,[59, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨1,0,2,5,6⟩
def clause : Clause := [[(1,[12, 156]), (-1,[15, 126]), (-1,[16, 125])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨1,2,4,6,9⟩
def clause : Clause := [[(-1,[124, 169]), (-1,[126, 149]), (1,[129, 146])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨1,3,5,6,9⟩
def clause : Clause := [[(-1,[135, 169]), (-1,[136, 159]), (1,[139, 156])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.six 0 5 3 1 6 9
def clause : Clause := [[(-1,[136, 59]), (-1,[169, 35]), (1,[369, 15]), (-1,[139, 56])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.six 0 6 2 4 5 1
def clause : Clause := [[(-1,[245, 16]), (-1,[145, 26]), (1,[125, 46]), (-1,[124, 56])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.six 2 1 0 4 6 9
def clause : Clause := [[(-1,[46, 129]), (1,[469, 12]), (-1,[69, 124]), (-1,[49, 126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.six 2 1 0 5 6 9
def clause : Clause := [[(-1,[56, 129]), (1,[569, 12]), (-1,[69, 125]), (-1,[59, 126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.six 2 6 0 3 5 1
def clause : Clause := [[(-1,[35, 126]), (-1,[135, 26]), (-1,[15, 236]), (1,[13, 256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.six 3 5 0 2 4 7
def clause : Clause := [[(-1,[24, 357]), (-1,[247, 35]), (-1,[47, 235]), (1,[27, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.six 3 5 2 4 7 9
def clause : Clause := [[(-1,[247, 359]), (-1,[479, 235]), (1,[279, 345]), (-1,[249, 357])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.six 4 7 0 2 5 1
def clause : Clause := [[(1,[25, 147]), (-1,[125, 47]), (-1,[15, 247]), (-1,[12, 457])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.six 4 7 0 2 5 9
def clause : Clause := [[(1,[25, 479]), (-1,[259, 47]), (-1,[59, 247]), (-1,[29, 457])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.six 1 6 0 2 3 5
def clause : Clause := [[(-1,[23, 156]), (-1,[235, 16]), (-1,[35, 126]), (1,[25, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.affine (0,2,4,7)
def clause : Clause := [[(1,[24]), (-1,[47]), (-1,[27]), (-1,[247])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.affine (0,3,4,7)
def clause : Clause := [[(1,[34]), (-1,[47]), (-1,[37]), (-1,[347])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.affine (0,3,6,9)
def clause : Clause := [[(-1,[36]), (-1,[69]), (1,[39]), (-1,[369])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.affine (0,4,6,9)
def clause : Clause := [[(-1,[46]), (-1,[69]), (1,[49]), (-1,[469])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.affine (0,5,1,6)
def clause : Clause := [[(1,[15]), (-1,[16]), (-1,[56]), (-1,[156])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.affine (0,5,6,9)
def clause : Clause := [[(-1,[56]), (-1,[69]), (1,[59]), (-1,[569])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.affine (2,4,7,9)
def clause : Clause := [[(-1,[247]), (-1,[279]), (1,[249]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.supportPent (9,5,3,2,0) false
def clause : Clause := [(rel.index facts true).getD []]
end C28

namespace C29
def terms : SignedPoly := [(1,[]),(-1,[(1,3,5)]),(-1,[(3,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C29

namespace C30
def terms : SignedPoly := [((249/1000),[]), (-1,[(4,5,9)])]
def clause : Clause := [(terms.index facts).getD []]
end C30

namespace C31
def rel : Relation := Relation.fan (0,3,4) 7
def clause : Clause := [[(1,[34]), (-1,[37]), (-1,[347]), (-1,[47])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.fan (0,3,1) 6
def clause : Clause := [[(1,[13]), (-1,[36]), (-1,[136]), (-1,[16])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.fan (0,3,9) 6
def clause : Clause := [[(1,[39]), (-1,[36]), (-1,[369]), (-1,[69])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.fan (0,4,9) 6
def clause : Clause := [[(1,[49]), (-1,[46]), (-1,[469]), (-1,[69])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.fan (0,5,9) 6
def clause : Clause := [[(1,[59]), (-1,[56]), (-1,[569]), (-1,[69])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.fan (2,4,6) 7
def clause : Clause := [[(1,[246]), (-1,[247]), (-1,[467]), (-1,[267])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.fan (2,4,9) 7
def clause : Clause := [[(1,[249]), (-1,[247]), (-1,[479]), (-1,[279])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C37

namespace C38
def rel : Relation := Relation.fan (3,5,8) 7
def clause : Clause := [[(1,[358]), (-1,[357]), (-1,[578]), (-1,[378])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C38

namespace C39
def rel : Relation := Relation.plucker ⟨0,3,5,6,9⟩
def clause : Clause := [[(-1,[35, 69]), (1,[36, 59]), (-1,[39, 56])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C39

namespace C40
def rel : Relation := Relation.plucker ⟨3,0,2,5,1⟩
def clause : Clause := [[(-1,[23, 135]), (1,[35, 123]), (-1,[13, 235])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C40

namespace C41
def rel : Relation := Relation.plucker ⟨5,0,3,4,1⟩
def clause : Clause := [[(-1,[35, 145]), (1,[45, 135]), (-1,[15, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C41

namespace C42
def rel : Relation := Relation.six 0 4 2 1 6 9
def clause : Clause := [[(-1,[126, 49]), (-1,[169, 24]), (1,[269, 14]), (-1,[129, 46])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C42

namespace C43
def rel : Relation := Relation.six 0 6 2 4 5 9
def clause : Clause := [[(-1,[245, 69]), (-1,[459, 26]), (1,[259, 46]), (-1,[249, 56])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C43

namespace C44
def rel : Relation := Relation.six 0 6 3 4 5 1
def clause : Clause := [[(-1,[345, 16]), (-1,[145, 36]), (1,[135, 46]), (-1,[134, 56])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C44

namespace C45
def rel : Relation := Relation.affine (0,2,6,9)
def clause : Clause := [[(-1,[26]), (-1,[69]), (1,[29]), (-1,[269])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C45

namespace C46
def terms : SignedPoly := [(1,[(0,3,1)]),(-1,[(0,5,1)])]
def clause : Clause := [(terms.index facts).getD []]
end C46

namespace C47
def terms : SignedPoly := earSupportTerms (8,3,0,9,5) false (1156/625)
def clause : Clause := [(terms.index facts).getD []]
end C47

namespace C48
def rel : Relation := Relation.plucker ⟨3,0,2,8,9⟩
def clause : Clause := [[(-1,[23, 389]), (1,[38, 239]), (-1,[39, 238])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C48

namespace C49
def rel : Relation := Relation.six 0 9 2 5 1 6
def clause : Clause := [[(-1,[125, 69]), (1,[156, 29]), (-1,[126, 59]), (-1,[256, 19])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C49

namespace C50
def rel : Relation := Relation.six 5 6 0 2 4 1
def clause : Clause := [[(-1,[24, 156]), (-1,[124, 56]), (1,[14, 256]), (-1,[12, 456])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C50

namespace C51
def rel : Relation := Relation.six 2 6 0 4 5 1
def clause : Clause := [[(-1,[45, 126]), (-1,[145, 26]), (-1,[15, 246]), (1,[14, 256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C51

namespace C52
def rel : Relation := Relation.six 0 9 2 4 1 6
def clause : Clause := [[(-1,[124, 69]), (1,[146, 29]), (-1,[126, 49]), (-1,[246, 19])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C52

namespace C53
def rel : Relation := Relation.affine (0,4,1,6)
def clause : Clause := [[(1,[14]), (-1,[16]), (-1,[46]), (-1,[146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C53

namespace C54
def rel : Relation := Relation.six 0 7 3 4 5 1
def clause : Clause := [[(-1,[345, 17]), (-1,[145, 37]), (-1,[135, 47]), (1,[134, 57])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C54

namespace C55
def rel : Relation := Relation.fan (4,6,8) 7
def clause : Clause := [[(1,[468]), (-1,[467]), (-1,[678]), (-1,[478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C55

namespace C56
def rel : Relation := Relation.six 7 8 0 3 5 6
def clause : Clause := [[(-1,[35, 678]), (1,[356, 78]), (-1,[56, 378]), (-1,[36, 578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C56

namespace C57
def rel : Relation := Relation.affine (0,4,7,8)
def clause : Clause := [[(-1,[47]), (-1,[78]), (1,[48]), (-1,[478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C57

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause]
theorem clauses_hold (p : MixedPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel true (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel false (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel true (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel true (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel true (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel false (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel true (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel true (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel false (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel false (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel false (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel false (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel false (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel true (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel true (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel true (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel true (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel false (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel false (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel false (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel false (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel true (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel true (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel false (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel false (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel true (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel false (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel false (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (9,5,3,2,0) false (by decide +kernel) (by decide +kernel),
    signed_clause hs C29.terms (by
      have h := p.upper_area.2
      norm_num [C29.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    signed_clause hs C30.terms (by
      have hO := p.occupied_ear 7 0 (by decide) (triangleTests_sound (a := 1) (b := 0) (c := 2) (x := 6) hs (by decide +kernel))
      have hcap := p.other_ear_area_lt (p.interior 2).2.1 (p.interior 3).2.2.2 (i := 7) (j := 4) (by decide) hO
      change sarea (W 4) (W 5) (W 9) < 249/1000 at hcap
      norm_num [C30.terms,SignedPoly.evaluate,Bracket.eval]
      linarith only [hcap]) (by decide +kernel),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel true (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel true (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel true (by decide) (by decide +kernel)),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel true (by decide) (by decide +kernel)),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel true (by decide) (by decide +kernel)),
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel true (by decide) (by decide +kernel)),
    (by rw [← C37.index_eq]; exact equation_clause hs C37.rel true (by decide) (by decide +kernel)),
    (by rw [← C38.index_eq]; exact equation_clause hs C38.rel false (by decide) (by decide +kernel)),
    (by rw [← C39.index_eq]; exact equation_clause hs C39.rel false (by decide) (by decide +kernel)),
    (by rw [← C40.index_eq]; exact equation_clause hs C40.rel false (by decide) (by decide +kernel)),
    (by rw [← C41.index_eq]; exact equation_clause hs C41.rel true (by decide) (by decide +kernel)),
    (by rw [← C42.index_eq]; exact equation_clause hs C42.rel false (by decide) (by decide +kernel)),
    (by rw [← C43.index_eq]; exact equation_clause hs C43.rel false (by decide) (by decide +kernel)),
    (by rw [← C44.index_eq]; exact equation_clause hs C44.rel false (by decide) (by decide +kernel)),
    (by rw [← C45.index_eq]; exact equation_clause hs C45.rel false (by decide) (by decide +kernel)),
    signed_clause hs C46.terms (by simpa [C46.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.2.2) (by decide +kernel),
    ear_support_clause hs 8 3 0 9 5 false (38/125) (66/125) (66/125) (1156/625) (by decide +kernel) (by norm_num)
      (square_floor hs (8,3,0) false (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (8,3,0) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (3,0,9) false (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (3,0,9) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (0,9,5) false (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (0,9,5) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]))) (by decide +kernel),
    (by rw [← C48.index_eq]; exact equation_clause hs C48.rel false (by decide) (by decide +kernel)),
    (by rw [← C49.index_eq]; exact equation_clause hs C49.rel true (by decide) (by decide +kernel)),
    (by rw [← C50.index_eq]; exact equation_clause hs C50.rel true (by decide) (by decide +kernel)),
    (by rw [← C51.index_eq]; exact equation_clause hs C51.rel true (by decide) (by decide +kernel)),
    (by rw [← C52.index_eq]; exact equation_clause hs C52.rel true (by decide) (by decide +kernel)),
    (by rw [← C53.index_eq]; exact equation_clause hs C53.rel true (by decide) (by decide +kernel)),
    (by rw [← C54.index_eq]; exact equation_clause hs C54.rel false (by decide) (by decide +kernel)),
    (by rw [← C55.index_eq]; exact equation_clause hs C55.rel true (by decide) (by decide +kernel)),
    (by rw [← C56.index_eq]; exact equation_clause hs C56.rel true (by decide) (by decide +kernel)),
    (by rw [← C57.index_eq]; exact equation_clause hs C57.rel true (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [8, 52, 50], ⟨156, false, (47399/100000)⟩⟩, ⟨.polynomial 1, [64, 54, 62, 58, 13], ⟨25, true, (32903/125000)⟩⟩, ⟨.polynomial 2, [59, 52, 58, 54, 10], ⟨36, true, (2279/20000)⟩⟩, ⟨.polynomial 3, [66, 45, 64, 50, 21], ⟨123, true, (25717/250000)⟩⟩, ⟨.polynomial 4, [67, 34, 61, 49, 15], ⟨235, true, (27717/200000)⟩⟩, ⟨.polynomial 5, [63, 36, 62, 39, 8], ⟨37, true, (16067/100000)⟩⟩, ⟨.polynomial 6, [4, 32, 57, 49, 16], ⟨259, true, (148291/1000000)⟩⟩, ⟨.polynomial 7, [64, 33, 58, 43, 17], ⟨359, true, (184203/1000000)⟩⟩]
def state0 : List Endpoint := [⟨359, true, (184203/1000000)⟩, ⟨259, true, (148291/1000000)⟩, ⟨37, true, (16067/100000)⟩, ⟨235, true, (27717/200000)⟩, ⟨123, true, (25717/250000)⟩, ⟨36, true, (2279/20000)⟩, ⟨25, true, (32903/125000)⟩, ⟨156, false, (47399/100000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [61, 45, 58, 47, 24], ⟨156, true, (3391/25000)⟩⟩, ⟨.polynomial 9, [51, 29, 46, 34, 10], ⟨129, true, (102567/1000000)⟩⟩, ⟨.polynomial 10, [42, 30, 39, 32, 9], ⟨139, true, (30543/250000)⟩⟩, ⟨.polynomial 11, [40, 62, 31, 68, 0, 63, 19], ⟨369, true, (65583/500000)⟩⟩, ⟨.polynomial 12, [55, 62, 40, 72, 54, 64, 16], ⟨46, true, (98251/1000000)⟩⟩, ⟨.polynomial 13, [0, 3, 61, 55, 67, 50, 29], ⟨469, true, (93511/500000)⟩⟩, ⟨.polynomial 14, [66, 4, 62, 53, 65, 51, 30], ⟨569, true, (9853/62500)⟩⟩, ⟨.polynomial 15, [72, 52, 47, 75, 68, 61, 27], ⟨256, true, (188587/1000000)⟩⟩]
def state1 : List Endpoint := [⟨256, true, (188587/1000000)⟩, ⟨569, true, (9853/62500)⟩, ⟨469, true, (93511/500000)⟩, ⟨46, true, (98251/1000000)⟩, ⟨369, true, (65583/500000)⟩, ⟨139, true, (30543/250000)⟩, ⟨129, true, (102567/1000000)⟩, ⟨156, true, (3391/25000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 16, [78, 47, 57, 73, 71, 11, 19], ⟨27, true, (23413/125000)⟩⟩, ⟨.polynomial 17, [58, 9, 40, 12, 57, 48, 20], ⟨279, true, (124371/1000000)⟩⟩, ⟨.polynomial 18, [57, 73, 71, 59, 79, 45, 35], ⟨147, true, (122803/1000000)⟩⟩, ⟨.polynomial 19, [12, 74, 70, 60, 78, 46, 36], ⟨479, true, (19039/200000)⟩⟩, ⟨.polynomial 20, [83, 11, 15, 70, 77, 57, 37], ⟨136, true, (108351/1000000)⟩⟩, ⟨.polynomial 21, [4, 76, 62], ⟨24, true, (46663/125000)⟩⟩, ⟨.polynomial 22, [16, 77, 56], ⟨34, true, (34667/100000)⟩⟩, ⟨.polynomial 23, [20, 71, 11], ⟨39, true, (84529/250000)⟩⟩]
def state2 : List Endpoint := [⟨39, true, (84529/250000)⟩, ⟨34, true, (34667/100000)⟩, ⟨24, true, (46663/125000)⟩, ⟨136, true, (108351/1000000)⟩, ⟨479, true, (19039/200000)⟩, ⟨147, true, (122803/1000000)⟩, ⟨279, true, (124371/1000000)⟩, ⟨27, true, (23413/125000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 24, [11, 72, 10], ⟨49, true, (378273/1000000)⟩⟩, ⟨.polynomial 25, [77, 75, 16], ⟨15, true, (8041/25000)⟩⟩, ⟨.polynomial 26, [78, 74, 11], ⟨59, true, (10739/31250)⟩⟩, ⟨.polynomial 27, [68, 9, 7], ⟨249, true, (156283/500000)⟩⟩, ⟨.polynomial 28, [1, 43], ⟨259, true, (153149/1000000)⟩⟩, ⟨.polynomial 29, [65], ⟨135, false, (721/1000)⟩⟩, ⟨.polynomial 30, [], ⟨459, false, (249/1000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 7, 0,1, false⟩, [49, 72, 86, 14, 47, 40], ⟨17, false, (24337/40000)⟩⟩]
def state3 : List Endpoint := [⟨17, false, (24337/40000)⟩, ⟨459, false, (249/1000)⟩, ⟨135, false, (721/1000)⟩, ⟨259, true, (153149/1000000)⟩, ⟨249, true, (156283/500000)⟩, ⟨59, true, (10739/31250)⟩, ⟨15, true, (8041/25000)⟩, ⟨49, true, (378273/1000000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.barycentric ⟨(0,2,1), 6, 0,4, true⟩, [48, 69, 82, 92, 10, 41], ⟨46, false, (174867/500000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 3,9, false⟩, [49, 70, 83, 93, 9, 77, 22], ⟨369, true, (9491/62500)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 4,9, false⟩, [50, 71, 84, 94, 9, 6, 59], ⟨469, true, (201327/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 5,1, false⟩, [51, 72, 85, 95, 9, 74], ⟨156, true, (144789/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 5,9, false⟩, [52, 73, 86, 96, 9, 7, 58], ⟨569, true, (15969/100000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 2,3, false⟩, [45, 1, 87, 89, 100, 32, 33], ⟨236, true, (100813/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 2,4, false⟩, [46, 2, 88, 90, 16, 81, 80], ⟨246, true, (164303/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 4,7, true⟩, [47, 3, 89, 91, 94, 66, 20], ⟨467, true, (97199/1000000)⟩⟩]
def state4 : List Endpoint := [⟨467, true, (97199/1000000)⟩, ⟨246, true, (164303/500000)⟩, ⟨236, true, (100813/1000000)⟩, ⟨569, true, (15969/100000)⟩, ⟨156, true, (144789/1000000)⟩, ⟨469, true, (201327/1000000)⟩, ⟨369, true, (9491/62500)⟩, ⟨46, false, (174867/500000)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def kept5 : List Endpoint := [⟨467, true, (97199/1000000)⟩, ⟨246, true, (164303/500000)⟩, ⟨236, true, (100813/1000000)⟩, ⟨569, true, (15969/100000)⟩, ⟨156, true, (144789/1000000)⟩, ⟨469, true, (201327/1000000)⟩, ⟨369, true, (9491/62500)⟩, ⟨46, false, (174867/500000)⟩, ⟨17, false, (24337/40000)⟩, ⟨459, false, (249/1000)⟩, ⟨135, false, (721/1000)⟩, ⟨259, true, (153149/1000000)⟩, ⟨249, true, (156283/500000)⟩, ⟨39, true, (84529/250000)⟩, ⟨34, true, (34667/100000)⟩, ⟨24, true, (46663/125000)⟩, ⟨136, true, (108351/1000000)⟩, ⟨479, true, (19039/200000)⟩, ⟨256, true, (188587/1000000)⟩, ⟨46, true, (98251/1000000)⟩, ⟨235, true, (27717/200000)⟩, ⟨589, false, (43660024701/63001000000)⟩, ⟨134, false, (220/251)⟩, ⟨345, false, (470329/1000000)⟩, ⟨245, false, (69/100)⟩, ⟨59, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨38, false, (68105319/125500000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (26010864349/31500500000)⟩, ⟨29, false, (28468039/50200000)⟩, ⟨12, false, (5983173/13805000)⟩, ⟨25, false, (69/100)⟩, ⟨678, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨358, true, (279/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (4435883/10040000)⟩, ⟨345, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨125, true, (3545337031073/10040000000000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (11718162657/24200000000)⟩, ⟨245, true, (279/1000)⟩, ⟨239, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨29, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked5 : references state4 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 16, 17, 18, 19, 20, 24, 27, 35, 40, 42, 43, 45, 46, 47, 48, 49, 51, 52, 53, 54, 55, 56, 57, 59, 60, 61, 62, 64, 65, 66, 67, 68, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 81, 82, 83, 84, 85, 88, 89, 90, 92, 95, 97, 99, 100, 101, 103] = some kept5 := by decide +kernel

def steps5 : List Step := [⟨.barycentric ⟨(0,5,9), 6, 0,3, false⟩, [25, 3, 60, 63, 65, 13], ⟨36, true, (122281/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 6, 4,1, true⟩, [26, 4, 61, 64, 29, 45, 42], ⟨146, false, (510271/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 6, 5,1, true⟩, [27, 5, 62, 65, 29, 41], ⟨156, false, (92177/200000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 6, 5,8, false⟩, [28, 6, 63, 66, 29, 24], ⟨568, false, (727131/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 3,8, false⟩, [28, 47, 57, 59, 63, 52, 49], ⟨378, true, (118069/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 0,3, false⟩, [28, 48, 51, 54, 19, 70], ⟨37, true, (86641/500000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,6, true⟩, [29, 49, 52, 55, 8, 7, 24], ⟨267, true, (163211/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,9, true⟩, [30, 50, 53, 56, 65, 19, 18], ⟨279, true, (148309/1000000)⟩⟩]
def state5 : List Endpoint := [⟨279, true, (148309/1000000)⟩, ⟨267, true, (163211/1000000)⟩, ⟨37, true, (86641/500000)⟩, ⟨378, true, (118069/1000000)⟩, ⟨568, false, (727131/1000000)⟩, ⟨156, false, (92177/200000)⟩, ⟨146, false, (510271/1000000)⟩, ⟨36, true, (122281/1000000)⟩] ++ kept5
theorem checked5 : replayWithCorners facts clauses kept5 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.polynomial 31, [2, 72, 57], ⟨34, true, (179641/500000)⟩⟩, ⟨.polynomial 32, [8, 71, 25], ⟨13, true, (20227/62500)⟩⟩, ⟨.polynomial 33, [9, 70, 16], ⟨39, true, (367137/1000000)⟩⟩, ⟨.polynomial 34, [30, 71, 16], ⟨49, true, (196289/500000)⟩⟩, ⟨.polynomial 0, [75, 74, 16], ⟨15, true, (330789/1000000)⟩⟩, ⟨.polynomial 35, [76, 73, 16], ⟨59, true, (34569/100000)⟩⟩, ⟨.polynomial 36, [69, 7, 14], ⟨246, true, (35341/100000)⟩⟩, ⟨.polynomial 37, [70, 7, 32], ⟨249, true, (42063/125000)⟩⟩]
def state6 : List Endpoint := [⟨249, true, (42063/125000)⟩, ⟨246, true, (35341/100000)⟩, ⟨59, true, (34569/100000)⟩, ⟨15, true, (330789/1000000)⟩, ⟨49, true, (196289/500000)⟩, ⟨39, true, (367137/1000000)⟩, ⟨13, true, (20227/62500)⟩, ⟨34, true, (179641/500000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.polynomial 38, [62, 11, 54], ⟨358, true, (304069/1000000)⟩⟩, ⟨.polynomial 39, [82, 77, 6, 80, 42], ⟨36, true, (12637/100000)⟩⟩, ⟨.polynomial 40, [87, 65, 8, 38, 49], ⟨123, true, (10737/100000)⟩⟩, ⟨.polynomial 4, [88, 2, 84, 78, 48], ⟨235, true, (142881/1000000)⟩⟩, ⟨.polynomial 5, [11, 66, 85, 69, 43], ⟨37, true, (5493/31250)⟩⟩, ⟨.polynomial 41, [86, 65, 8, 72, 31], ⟨45, true, (109367/500000)⟩⟩, ⟨.polynomial 8, [9, 74, 84, 76, 56], ⟨156, true, (2293/15625)⟩⟩, ⟨.polynomial 9, [79, 60, 75, 64, 21], ⟨129, true, (52601/500000)⟩⟩]
def state7 : List Endpoint := [⟨129, true, (52601/500000)⟩, ⟨156, true, (2293/15625)⟩, ⟨45, true, (109367/500000)⟩, ⟨37, true, (5493/31250)⟩, ⟨235, true, (142881/1000000)⟩, ⟨123, true, (10737/100000)⟩, ⟨36, true, (12637/100000)⟩, ⟨358, true, (304069/1000000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.polynomial 10, [71, 61, 40, 63, 21], ⟨139, true, (128743/1000000)⟩⟩, ⟨.polynomial 42, [77, 13, 62, 40, 1, 44, 53], ⟨269, true, (108319/1000000)⟩⟩, ⟨.polynomial 43, [83, 86, 68, 93, 10, 89, 33], ⟨259, true, (94201/500000)⟩⟩, ⟨.polynomial 44, [78, 89, 71, 9, 77, 90, 37], ⟨46, true, (114623/1000000)⟩⟩, ⟨.polynomial 13, [0, 4, 88, 84, 16, 80, 62], ⟨469, true, (43193/200000)⟩⟩, ⟨.polynomial 14, [92, 5, 89, 83, 15, 81, 63], ⟨569, true, (43131/250000)⟩⟩, ⟨.polynomial 15, [95, 82, 77, 97, 17, 32, 60], ⟨256, true, (199801/1000000)⟩⟩, ⟨.polynomial 16, [46, 77, 86, 96, 95, 11, 54], ⟨27, true, (206801/1000000)⟩⟩]
def state8 : List Endpoint := [⟨27, true, (206801/1000000)⟩, ⟨256, true, (199801/1000000)⟩, ⟨569, true, (43131/250000)⟩, ⟨469, true, (43193/200000)⟩, ⟨46, true, (114623/1000000)⟩, ⟨259, true, (94201/500000)⟩, ⟨269, true, (108319/1000000)⟩, ⟨139, true, (128743/1000000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def steps9 : List Step := [⟨.polynomial 18, [86, 96, 19, 87, 100, 75, 67], ⟨147, true, (129783/1000000)⟩⟩, ⟨.polynomial 19, [6, 97, 19, 88, 99, 76, 68], ⟨479, true, (10959/100000)⟩⟩, ⟨.polynomial 20, [103, 11, 14, 96, 99, 86, 69], ⟨136, true, (110427/1000000)⟩⟩, ⟨.polynomial 21, [3, 99, 90], ⟨24, true, (392801/1000000)⟩⟩, ⟨.polynomial 45, [103, 96, 10], ⟨29, true, (294319/1000000)⟩⟩, ⟨.polynomial 22, [16, 101, 86], ⟨34, true, (22611/62500)⟩⟩, ⟨.polynomial 23, [20, 98, 44], ⟨39, true, (185613/500000)⟩⟩, ⟨.polynomial 24, [11, 99, 10], ⟨49, true, (105897/250000)⟩⟩]
def state9 : List Endpoint := [⟨49, true, (105897/250000)⟩, ⟨39, true, (185613/500000)⟩, ⟨34, true, (22611/62500)⟩, ⟨29, true, (294319/1000000)⟩, ⟨24, true, (392801/1000000)⟩, ⟨136, true, (110427/1000000)⟩, ⟨479, true, (10959/100000)⟩, ⟨147, true, (129783/1000000)⟩] ++ state8
theorem checked9 : replayWithCorners facts clauses state8 steps9 = some state9 := by
  decide +kernel

def kept10 : List Endpoint := [⟨49, true, (105897/250000)⟩, ⟨39, true, (185613/500000)⟩, ⟨34, true, (22611/62500)⟩, ⟨29, true, (294319/1000000)⟩, ⟨24, true, (392801/1000000)⟩, ⟨136, true, (110427/1000000)⟩, ⟨479, true, (10959/100000)⟩, ⟨147, true, (129783/1000000)⟩, ⟨256, true, (199801/1000000)⟩, ⟨569, true, (43131/250000)⟩, ⟨46, true, (114623/1000000)⟩, ⟨259, true, (94201/500000)⟩, ⟨139, true, (128743/1000000)⟩, ⟨129, true, (52601/500000)⟩, ⟨156, true, (2293/15625)⟩, ⟨45, true, (109367/500000)⟩, ⟨235, true, (142881/1000000)⟩, ⟨123, true, (10737/100000)⟩, ⟨358, true, (304069/1000000)⟩, ⟨246, true, (35341/100000)⟩, ⟨279, true, (148309/1000000)⟩, ⟨568, false, (727131/1000000)⟩, ⟨156, false, (92177/200000)⟩, ⟨17, false, (24337/40000)⟩, ⟨459, false, (249/1000)⟩, ⟨135, false, (721/1000)⟩, ⟨589, false, (43660024701/63001000000)⟩, ⟨134, false, (220/251)⟩, ⟨345, false, (470329/1000000)⟩, ⟨245, false, (69/100)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨38, false, (68105319/125500000)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (26010864349/31500500000)⟩, ⟨29, false, (28468039/50200000)⟩, ⟨12, false, (5983173/13805000)⟩, ⟨25, false, (69/100)⟩, ⟨678, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (4435883/10040000)⟩, ⟨345, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨125, true, (3545337031073/10040000000000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (11718162657/24200000000)⟩, ⟨245, true, (279/1000)⟩, ⟨239, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked10 : references state9 [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 12, 13, 15, 16, 17, 18, 20, 21, 23, 25, 32, 36, 37, 48, 49, 50, 61, 62, 63, 64, 65, 67, 68, 69, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 107, 108, 109] = some kept10 := by decide +kernel

def steps10 : List Step := [⟨.polynomial 25, [65, 64, 14], ⟨15, true, (20797/62500)⟩⟩, ⟨.polynomial 26, [66, 63, 10], ⟨59, true, (89631/250000)⟩⟩, ⟨.polynomial 27, [59, 22, 8], ⟨249, true, (350899/1000000)⟩⟩, ⟨.polynomial 46, [2], ⟨13, true, (20797/62500)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 0,4, true⟩, [41, 58, 68, 72, 8, 36], ⟨46, false, (6911/20000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 3,9, false⟩, [42, 59, 69, 73, 6, 65, 17], ⟨369, true, (160371/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 4,5, false⟩, [43, 60, 70, 74, 21, 65, 53], ⟨456, true, (35461/200000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 4,9, false⟩, [44, 61, 71, 75, 7, 4, 51], ⟨469, true, (219277/1000000)⟩⟩]
def state10 : List Endpoint := [⟨469, true, (219277/1000000)⟩, ⟨456, true, (35461/200000)⟩, ⟨369, true, (160371/1000000)⟩, ⟨46, false, (6911/20000)⟩, ⟨13, true, (20797/62500)⟩, ⟨249, true, (350899/1000000)⟩, ⟨59, true, (89631/250000)⟩, ⟨15, true, (20797/62500)⟩] ++ kept10
theorem checked10 : replayWithCorners facts clauses kept10 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.barycentric ⟨(0,2,1), 6, 5,1, false⟩, [45, 62, 72, 76, 7, 64], ⟨156, true, (73587/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 2,3, false⟩, [40, 0, 73, 74, 79, 25, 26], ⟨236, true, (102053/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 4,7, true⟩, [41, 1, 74, 75, 76, 56, 17], ⟨467, true, (98183/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 6, 0,3, false⟩, [41, 20, 73, 76, 78, 12], ⟨36, true, (63473/500000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 3,8, false⟩, [41, 58, 67, 69, 73, 62, 30], ⟨378, true, (15181/125000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 0,3, false⟩, [41, 59, 61, 64, 15, 80], ⟨37, true, (176269/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,6, true⟩, [42, 60, 62, 65, 4, 33, 22], ⟨267, true, (85541/500000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,9, true⟩, [43, 61, 63, 66, 75, 12, 26], ⟨279, true, (162859/1000000)⟩⟩]
def state11 : List Endpoint := [⟨279, true, (162859/1000000)⟩, ⟨267, true, (85541/500000)⟩, ⟨37, true, (176269/1000000)⟩, ⟨378, true, (15181/125000)⟩, ⟨36, true, (63473/500000)⟩, ⟨467, true, (98183/1000000)⟩, ⟨236, true, (102053/1000000)⟩, ⟨156, true, (73587/500000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.polynomial 47, [34, 42], ⟨389, true, (9507/50000)⟩⟩, ⟨.polynomial 31, [3, 83, 68], ⟨34, true, (362269/1000000)⟩⟩, ⟨.polynomial 33, [6, 80, 12], ⟨39, true, (380317/1000000)⟩⟩, ⟨.polynomial 34, [29, 81, 11], ⟨49, true, (4269/10000)⟩⟩, ⟨.polynomial 0, [85, 84, 11], ⟨15, true, (166587/500000)⟩⟩, ⟨.polynomial 36, [78, 6, 10], ⟨246, true, (72453/200000)⟩⟩, ⟨.polynomial 37, [79, 6, 28], ⟨249, true, (365449/1000000)⟩⟩, ⟨.polynomial 38, [71, 10, 64], ⟨358, true, (38431/125000)⟩⟩]
def state12 : List Endpoint := [⟨358, true, (38431/125000)⟩, ⟨249, true, (365449/1000000)⟩, ⟨246, true, (72453/200000)⟩, ⟨15, true, (166587/500000)⟩, ⟨49, true, (4269/10000)⟩, ⟨39, true, (380317/1000000)⟩, ⟨34, true, (362269/1000000)⟩, ⟨389, true, (9507/50000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.polynomial 39, [91, 86, 5, 89, 54], ⟨36, true, (128227/1000000)⟩⟩, ⟨.polynomial 40, [95, 74, 21, 41, 59], ⟨123, true, (110443/1000000)⟩⟩, ⟨.polynomial 4, [96, 2, 93, 87, 59], ⟨235, true, (7173/50000)⟩⟩, ⟨.polynomial 48, [97, 10, 8, 88, 60], ⟨239, true, (97761/1000000)⟩⟩, ⟨.polynomial 5, [10, 76, 95, 79, 56], ⟨37, true, (88183/500000)⟩⟩, ⟨.polynomial 10, [78, 69, 34, 71, 51], ⟨139, true, (64581/500000)⟩⟩, ⟨.polynomial 42, [84, 10, 70, 34, 43, 40, 62], ⟨269, true, (117253/1000000)⟩⟩, ⟨.polynomial 43, [90, 93, 76, 99, 8, 96, 26], ⟨259, true, (99237/500000)⟩⟩]
def state13 : List Endpoint := [⟨259, true, (99237/500000)⟩, ⟨269, true, (117253/1000000)⟩, ⟨139, true, (64581/500000)⟩, ⟨37, true, (88183/500000)⟩, ⟨239, true, (97761/1000000)⟩, ⟨235, true, (7173/50000)⟩, ⟨123, true, (110443/1000000)⟩, ⟨36, true, (128227/1000000)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def kept14 : List Endpoint := [⟨259, true, (99237/500000)⟩, ⟨269, true, (117253/1000000)⟩, ⟨139, true, (64581/500000)⟩, ⟨37, true, (88183/500000)⟩, ⟨239, true, (97761/1000000)⟩, ⟨235, true, (7173/50000)⟩, ⟨123, true, (110443/1000000)⟩, ⟨36, true, (128227/1000000)⟩, ⟨358, true, (38431/125000)⟩, ⟨246, true, (72453/200000)⟩, ⟨15, true, (166587/500000)⟩, ⟨49, true, (4269/10000)⟩, ⟨279, true, (162859/1000000)⟩, ⟨456, true, (35461/200000)⟩, ⟨369, true, (160371/1000000)⟩, ⟨59, true, (89631/250000)⟩, ⟨29, true, (294319/1000000)⟩, ⟨24, true, (392801/1000000)⟩, ⟨256, true, (199801/1000000)⟩, ⟨129, true, (52601/500000)⟩, ⟨568, false, (727131/1000000)⟩, ⟨156, false, (92177/200000)⟩, ⟨17, false, (24337/40000)⟩, ⟨459, false, (249/1000)⟩, ⟨135, false, (721/1000)⟩, ⟨589, false, (43660024701/63001000000)⟩, ⟨134, false, (220/251)⟩, ⟨345, false, (470329/1000000)⟩, ⟨245, false, (69/100)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨38, false, (68105319/125500000)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (26010864349/31500500000)⟩, ⟨29, false, (28468039/50200000)⟩, ⟨12, false, (5983173/13805000)⟩, ⟨25, false, (69/100)⟩, ⟨678, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (4435883/10040000)⟩, ⟨345, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨125, true, (3545337031073/10040000000000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (11718162657/24200000000)⟩, ⟨245, true, (279/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked14 : references state13 [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 12, 16, 25, 26, 30, 35, 36, 40, 45, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102] = some kept14 := by decide +kernel

def steps14 : List Step := [⟨.polynomial 44, [52, 62, 46, 7, 51, 63, 24], ⟨46, true, (114941/1000000)⟩⟩, ⟨.polynomial 49, [56, 61, 54, 16, 19, 62, 36], ⟨156, true, (4671/31250)⟩⟩, ⟨.polynomial 13, [1, 21, 62, 59, 13, 55, 38], ⟨469, true, (223407/1000000)⟩⟩, ⟨.polynomial 14, [66, 22, 63, 58, 18, 56, 39], ⟨569, true, (87639/500000)⟩⟩, ⟨.polynomial 16, [21, 51, 60, 69, 68, 9, 31], ⟨27, true, (21077/100000)⟩⟩, ⟨.polynomial 18, [60, 69, 15, 61, 72, 50, 42], ⟨147, true, (26021/200000)⟩⟩, ⟨.polynomial 19, [6, 70, 21, 62, 22, 51, 43], ⟨479, true, (57371/500000)⟩⟩, ⟨.polynomial 50, [24, 5, 64, 70, 74, 20, 38], ⟨256, true, (203473/1000000)⟩⟩]
def state14 : List Endpoint := [⟨256, true, (203473/1000000)⟩, ⟨479, true, (57371/500000)⟩, ⟨147, true, (26021/200000)⟩, ⟨27, true, (21077/100000)⟩, ⟨569, true, (87639/500000)⟩, ⟨469, true, (223407/1000000)⟩, ⟨156, true, (4671/31250)⟩, ⟨46, true, (114941/1000000)⟩] ++ kept14
theorem checked14 : replayWithCorners facts clauses kept14 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.polynomial 20, [76, 6, 13, 70, 73, 61, 45], ⟨136, true, (13859/125000)⟩⟩, ⟨.polynomial 21, [4, 73, 65], ⟨24, true, (39677/100000)⟩⟩, ⟨.polynomial 45, [76, 70, 11], ⟨29, true, (303253/1000000)⟩⟩, ⟨.polynomial 22, [14, 75, 61], ⟨34, true, (181183/500000)⟩⟩, ⟨.polynomial 23, [19, 72, 26], ⟨39, true, (190799/500000)⟩⟩, ⟨.polynomial 24, [12, 73, 10], ⟨49, true, (107837/250000)⟩⟩, ⟨.polynomial 25, [77, 76, 12], ⟨15, true, (20967/62500)⟩⟩, ⟨.polynomial 26, [78, 75, 11], ⟨59, true, (180639/500000)⟩⟩]
def state15 : List Endpoint := [⟨59, true, (180639/500000)⟩, ⟨15, true, (20967/62500)⟩, ⟨49, true, (107837/250000)⟩, ⟨39, true, (190799/500000)⟩, ⟨34, true, (181183/500000)⟩, ⟨29, true, (303253/1000000)⟩, ⟨24, true, (39677/100000)⟩, ⟨136, true, (13859/125000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.polynomial 27, [72, 28, 9], ⟨249, true, (370601/1000000)⟩⟩, ⟨.polynomial 46, [2], ⟨13, true, (20967/62500)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 0,4, true⟩, [54, 71, 80, 84, 8, 49], ⟨46, false, (344699/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 3,9, false⟩, [55, 72, 81, 85, 6, 23, 21], ⟨369, true, (41351/250000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 4,9, false⟩, [56, 73, 82, 86, 6, 3, 63], ⟨469, true, (225169/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 2,3, false⟩, [51, 19, 83, 84, 89, 26, 27], ⟨236, true, (12821/125000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 4,7, true⟩, [52, 20, 84, 85, 86, 67, 16], ⟨467, true, (24557/250000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 6, 0,3, false⟩, [52, 19, 83, 86, 88, 10], ⟨36, true, (16051/125000)⟩⟩]
def state16 : List Endpoint := [⟨36, true, (16051/125000)⟩, ⟨467, true, (24557/250000)⟩, ⟨236, true, (12821/125000)⟩, ⟨469, true, (225169/1000000)⟩, ⟨369, true, (41351/250000)⟩, ⟨46, false, (344699/1000000)⟩, ⟨13, true, (20967/62500)⟩, ⟨249, true, (370601/1000000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.barycentric ⟨(2,4,5), 7, 3,8, false⟩, [52, 69, 78, 80, 83, 73, 32], ⟨378, true, (121903/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 0,3, false⟩, [52, 70, 72, 75, 13, 90], ⟨37, true, (35277/200000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,6, true⟩, [53, 71, 73, 76, 4, 35, 18], ⟨267, true, (173871/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,9, true⟩, [54, 72, 74, 77, 31, 10, 27], ⟨279, true, (1373/8000)⟩⟩, ⟨.polynomial 47, [36, 53], ⟨389, true, (192253/1000000)⟩⟩, ⟨.polynomial 31, [3, 93, 79], ⟨34, true, (72477/200000)⟩⟩, ⟨.polynomial 33, [6, 90, 10], ⟨39, true, (96703/250000)⟩⟩, ⟨.polynomial 34, [30, 91, 10], ⟨49, true, (43311/100000)⟩⟩]
def state17 : List Endpoint := [⟨49, true, (43311/100000)⟩, ⟨39, true, (96703/250000)⟩, ⟨34, true, (72477/200000)⟩, ⟨389, true, (192253/1000000)⟩, ⟨279, true, (1373/8000)⟩, ⟨267, true, (173871/1000000)⟩, ⟨37, true, (35277/200000)⟩, ⟨378, true, (121903/1000000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def steps18 : List Step := [⟨.polynomial 36, [88, 5, 9], ⟨246, true, (365099/1000000)⟩⟩, ⟨.polynomial 37, [89, 5, 26], ⟨249, true, (379367/1000000)⟩⟩, ⟨.polynomial 38, [81, 9, 74], ⟨358, true, (307903/1000000)⟩⟩, ⟨.polynomial 39, [100, 95, 4, 98, 64], ⟨36, true, (64571/500000)⟩⟩, ⟨.polynomial 40, [104, 84, 18, 41, 69], ⟨123, true, (27777/250000)⟩⟩, ⟨.polynomial 4, [105, 2, 102, 96, 69], ⟨235, true, (71769/500000)⟩⟩, ⟨.polynomial 48, [106, 9, 7, 97, 70], ⟨239, true, (24809/250000)⟩⟩, ⟨.polynomial 5, [9, 86, 104, 89, 66], ⟨37, true, (176389/1000000)⟩⟩]
def state18 : List Endpoint := [⟨37, true, (176389/1000000)⟩, ⟨239, true, (24809/250000)⟩, ⟨235, true, (71769/500000)⟩, ⟨123, true, (27777/250000)⟩, ⟨36, true, (64571/500000)⟩, ⟨358, true, (307903/1000000)⟩, ⟨249, true, (379367/1000000)⟩, ⟨246, true, (365099/1000000)⟩] ++ state17
theorem checked18 : replayWithCorners facts clauses state17 steps18 = some state18 := by
  decide +kernel

def kept19 : List Endpoint := [⟨37, true, (176389/1000000)⟩, ⟨239, true, (24809/250000)⟩, ⟨235, true, (71769/500000)⟩, ⟨123, true, (27777/250000)⟩, ⟨36, true, (64571/500000)⟩, ⟨358, true, (307903/1000000)⟩, ⟨249, true, (379367/1000000)⟩, ⟨246, true, (365099/1000000)⟩, ⟨49, true, (43311/100000)⟩, ⟨279, true, (1373/8000)⟩, ⟨469, true, (225169/1000000)⟩, ⟨369, true, (41351/250000)⟩, ⟨46, false, (344699/1000000)⟩, ⟨59, true, (180639/500000)⟩, ⟨15, true, (20967/62500)⟩, ⟨29, true, (303253/1000000)⟩, ⟨24, true, (39677/100000)⟩, ⟨136, true, (13859/125000)⟩, ⟨256, true, (203473/1000000)⟩, ⟨46, true, (114941/1000000)⟩, ⟨129, true, (52601/500000)⟩, ⟨568, false, (727131/1000000)⟩, ⟨156, false, (92177/200000)⟩, ⟨17, false, (24337/40000)⟩, ⟨459, false, (249/1000)⟩, ⟨135, false, (721/1000)⟩, ⟨589, false, (43660024701/63001000000)⟩, ⟨134, false, (220/251)⟩, ⟨345, false, (470329/1000000)⟩, ⟨245, false, (69/100)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨38, false, (68105319/125500000)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (26010864349/31500500000)⟩, ⟨29, false, (28468039/50200000)⟩, ⟨12, false, (5983173/13805000)⟩, ⟨25, false, (69/100)⟩, ⟨678, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (4435883/10040000)⟩, ⟨345, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨125, true, (3545337031073/10040000000000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (11718162657/24200000000)⟩, ⟨245, true, (279/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked19 : references state18 [0, 1, 2, 3, 4, 5, 6, 7, 8, 12, 19, 20, 21, 24, 25, 29, 30, 31, 32, 39, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108] = some kept19 := by decide +kernel

def steps19 : List Step := [⟨.polynomial 41, [66, 47, 14, 53, 25], ⟨45, true, (110273/500000)⟩⟩, ⟨.polynomial 10, [50, 41, 18, 43, 23], ⟨139, true, (32313/250000)⟩⟩, ⟨.polynomial 42, [56, 10, 42, 18, 22, 21, 34], ⟨269, true, (23711/200000)⟩⟩, ⟨.polynomial 43, [62, 64, 48, 70, 9, 67, 15], ⟨259, true, (202719/1000000)⟩⟩, ⟨.polynomial 44, [57, 67, 51, 8, 56, 68, 29], ⟨46, true, (57549/500000)⟩⟩, ⟨.polynomial 49, [61, 66, 59, 18, 23, 67, 41], ⟨156, true, (6021/40000)⟩⟩, ⟨.polynomial 14, [70, 26, 67, 62, 19, 60, 43], ⟨569, true, (175869/1000000)⟩⟩, ⟨.polynomial 51, [6, 61, 54, 74, 21, 14, 39], ⟨256, true, (6411/31250)⟩⟩]
def state19 : List Endpoint := [⟨256, true, (6411/31250)⟩, ⟨569, true, (175869/1000000)⟩, ⟨156, true, (6021/40000)⟩, ⟨46, true, (57549/500000)⟩, ⟨259, true, (202719/1000000)⟩, ⟨269, true, (23711/200000)⟩, ⟨139, true, (32313/250000)⟩, ⟨45, true, (110273/500000)⟩] ++ kept19
theorem checked19 : replayWithCorners facts clauses kept19 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.polynomial 16, [24, 56, 65, 74, 73, 10, 36], ⟨27, true, (211571/1000000)⟩⟩, ⟨.polynomial 18, [65, 74, 23, 66, 77, 55, 47], ⟨147, true, (65207/500000)⟩⟩, ⟨.polynomial 19, [6, 75, 23, 67, 25, 56, 48], ⟨479, true, (11689/100000)⟩⟩, ⟨.polynomial 20, [80, 5, 13, 74, 77, 65, 49], ⟨136, true, (4441/40000)⟩⟩, ⟨.polynomial 21, [3, 77, 69], ⟨24, true, (397571/1000000)⟩⟩, ⟨.polynomial 45, [80, 74, 10], ⟨29, true, (60911/200000)⟩⟩, ⟨.polynomial 22, [14, 79, 65], ⟨34, true, (362389/1000000)⟩⟩, ⟨.polynomial 23, [19, 76, 26], ⟨39, true, (193773/500000)⟩⟩]
def state20 : List Endpoint := [⟨39, true, (193773/500000)⟩, ⟨34, true, (362389/1000000)⟩, ⟨29, true, (60911/200000)⟩, ⟨24, true, (397571/1000000)⟩, ⟨136, true, (4441/40000)⟩, ⟨479, true, (11689/100000)⟩, ⟨147, true, (65207/500000)⟩, ⟨27, true, (211571/1000000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.polynomial 24, [11, 77, 26], ⟨49, true, (433267/1000000)⟩⟩, ⟨.polynomial 25, [81, 80, 11], ⟨15, true, (13461/40000)⟩⟩, ⟨.polynomial 26, [82, 79, 11], ⟨59, true, (361869/1000000)⟩⟩, ⟨.polynomial 27, [76, 28, 8], ⟨249, true, (76303/200000)⟩⟩, ⟨.polynomial 46, [2], ⟨13, true, (13461/40000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 0,4, true⟩, [58, 75, 84, 88, 8, 53], ⟨46, false, (344527/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 3,9, false⟩, [59, 76, 85, 89, 6, 23, 20], ⟨369, true, (83771/500000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 4,9, false⟩, [60, 77, 86, 90, 6, 3, 67], ⟨469, true, (227923/1000000)⟩⟩]
def state21 : List Endpoint := [⟨469, true, (227923/1000000)⟩, ⟨369, true, (83771/500000)⟩, ⟨46, false, (344527/1000000)⟩, ⟨13, true, (13461/40000)⟩, ⟨249, true, (76303/200000)⟩, ⟨59, true, (361869/1000000)⟩, ⟨15, true, (13461/40000)⟩, ⟨49, true, (433267/1000000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def steps22 : List Step := [⟨.barycentric ⟨(0,5,1), 6, 2,3, false⟩, [55, 18, 87, 88, 93, 26, 27], ⟨236, true, (6417/62500)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 4,7, true⟩, [56, 19, 88, 89, 90, 71, 15], ⟨467, true, (3071/31250)⟩⟩, ⟨.barycentric ⟨(0,5,9), 6, 0,3, false⟩, [56, 19, 87, 90, 92, 10], ⟨36, true, (64623/500000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 3,8, false⟩, [56, 73, 82, 84, 87, 77, 32], ⟨378, true, (24393/200000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 0,3, false⟩, [56, 74, 76, 79, 13, 94], ⟨37, true, (17639/100000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,6, true⟩, [57, 75, 77, 80, 4, 36, 21], ⟨267, true, (87413/500000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,9, true⟩, [58, 76, 78, 81, 31, 10, 26], ⟨279, true, (87757/500000)⟩⟩, ⟨.polynomial 47, [36, 57], ⟨389, true, (96269/500000)⟩⟩]
def state22 : List Endpoint := [⟨389, true, (96269/500000)⟩, ⟨279, true, (87757/500000)⟩, ⟨267, true, (87413/500000)⟩, ⟨37, true, (17639/100000)⟩, ⟨378, true, (24393/200000)⟩, ⟨36, true, (64623/500000)⟩, ⟨467, true, (3071/31250)⟩, ⟨236, true, (6417/62500)⟩] ++ state21
theorem checked22 : replayWithCorners facts clauses state21 steps22 = some state22 := by
  decide +kernel

def kept23 : List Endpoint := [⟨389, true, (96269/500000)⟩, ⟨279, true, (87757/500000)⟩, ⟨267, true, (87413/500000)⟩, ⟨37, true, (17639/100000)⟩, ⟨378, true, (24393/200000)⟩, ⟨36, true, (64623/500000)⟩, ⟨467, true, (3071/31250)⟩, ⟨469, true, (227923/1000000)⟩, ⟨369, true, (83771/500000)⟩, ⟨46, false, (344527/1000000)⟩, ⟨13, true, (13461/40000)⟩, ⟨59, true, (361869/1000000)⟩, ⟨15, true, (13461/40000)⟩, ⟨29, true, (60911/200000)⟩, ⟨24, true, (397571/1000000)⟩, ⟨136, true, (4441/40000)⟩, ⟨479, true, (11689/100000)⟩, ⟨256, true, (6411/31250)⟩, ⟨46, true, (57549/500000)⟩, ⟨235, true, (71769/500000)⟩, ⟨129, true, (52601/500000)⟩, ⟨568, false, (727131/1000000)⟩, ⟨156, false, (92177/200000)⟩, ⟨17, false, (24337/40000)⟩, ⟨459, false, (249/1000)⟩, ⟨135, false, (721/1000)⟩, ⟨589, false, (43660024701/63001000000)⟩, ⟨134, false, (220/251)⟩, ⟨345, false, (470329/1000000)⟩, ⟨245, false, (69/100)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨38, false, (68105319/125500000)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (26010864349/31500500000)⟩, ⟨29, false, (28468039/50200000)⟩, ⟨12, false, (5983173/13805000)⟩, ⟨25, false, (69/100)⟩, ⟨678, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (4435883/10040000)⟩, ⟨345, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨125, true, (3545337031073/10040000000000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (11718162657/24200000000)⟩, ⟨245, true, (279/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked23 : references state22 [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 13, 14, 18, 19, 20, 21, 24, 27, 34, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101] = some kept23 := by decide +kernel

def steps23 : List Step := [⟨.polynomial 33, [5, 61, 8], ⟨39, true, (97447/250000)⟩⟩, ⟨.polynomial 34, [19, 62, 8], ⟨49, true, (436021/1000000)⟩⟩, ⟨.polynomial 36, [59, 4, 8], ⟨246, true, (183049/500000)⟩⟩, ⟨.polynomial 37, [60, 4, 19], ⟨249, true, (96351/250000)⟩⟩, ⟨.polynomial 38, [52, 8, 45], ⟨358, true, (61593/200000)⟩⟩, ⟨.polynomial 39, [71, 66, 4, 69, 35], ⟨36, true, (64781/500000)⟩⟩, ⟨.polynomial 40, [75, 55, 16, 25, 40], ⟨123, true, (111311/1000000)⟩⟩, ⟨.polynomial 4, [76, 2, 73, 67, 40], ⟨235, true, (143549/1000000)⟩⟩]
def state23 : List Endpoint := [⟨235, true, (143549/1000000)⟩, ⟨123, true, (111311/1000000)⟩, ⟨36, true, (64781/500000)⟩, ⟨358, true, (61593/200000)⟩, ⟨249, true, (96351/250000)⟩, ⟨246, true, (183049/500000)⟩, ⟨49, true, (436021/1000000)⟩, ⟨39, true, (97447/250000)⟩] ++ kept23
theorem checked23 : replayWithCorners facts clauses kept23 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.polynomial 48, [77, 8, 7, 68, 41], ⟨239, true, (19959/200000)⟩⟩, ⟨.polynomial 41, [75, 56, 21, 62, 34], ⟨45, true, (110477/500000)⟩⟩, ⟨.polynomial 10, [59, 50, 25, 52, 32], ⟨139, true, (129283/1000000)⟩⟩, ⟨.polynomial 42, [65, 9, 51, 25, 31, 29, 43], ⟨269, true, (23807/200000)⟩⟩, ⟨.polynomial 43, [71, 73, 57, 79, 8, 76, 21], ⟨259, true, (4089/20000)⟩⟩, ⟨.polynomial 44, [66, 76, 60, 7, 65, 77, 38], ⟨46, true, (11517/100000)⟩⟩, ⟨.polynomial 49, [70, 75, 68, 25, 31, 76, 50], ⟨156, true, (75449/500000)⟩⟩, ⟨.polynomial 14, [79, 35, 76, 71, 26, 69, 52], ⟨569, true, (43999/250000)⟩⟩]
def state24 : List Endpoint := [⟨569, true, (43999/250000)⟩, ⟨156, true, (75449/500000)⟩, ⟨46, true, (11517/100000)⟩, ⟨259, true, (4089/20000)⟩, ⟨269, true, (23807/200000)⟩, ⟨139, true, (129283/1000000)⟩, ⟨45, true, (110477/500000)⟩, ⟨239, true, (19959/200000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.polynomial 51, [6, 70, 63, 83, 28, 13, 48], ⟨256, true, (206159/1000000)⟩⟩, ⟨.polynomial 16, [31, 65, 74, 83, 82, 9, 45], ⟨27, true, (211731/1000000)⟩⟩, ⟨.polynomial 18, [74, 83, 30, 75, 86, 64, 56], ⟨147, true, (32639/250000)⟩⟩, ⟨.polynomial 19, [6, 84, 30, 76, 32, 65, 57], ⟨479, true, (58689/500000)⟩⟩, ⟨.polynomial 20, [89, 5, 12, 83, 86, 74, 58], ⟨136, true, (27769/250000)⟩⟩, ⟨.polynomial 21, [3, 86, 78], ⟨24, true, (397731/1000000)⟩⟩, ⟨.polynomial 45, [89, 83, 10], ⟨29, true, (61007/200000)⟩⟩, ⟨.polynomial 23, [17, 84, 31], ⟨39, true, (48763/125000)⟩⟩]
def state25 : List Endpoint := [⟨39, true, (48763/125000)⟩, ⟨29, true, (61007/200000)⟩, ⟨24, true, (397731/1000000)⟩, ⟨136, true, (27769/250000)⟩, ⟨479, true, (58689/500000)⟩, ⟨147, true, (32639/250000)⟩, ⟨27, true, (211731/1000000)⟩, ⟨256, true, (206159/1000000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def steps26 : List Step := [⟨.polynomial 24, [10, 85, 31], ⟨49, true, (436093/1000000)⟩⟩, ⟨.polynomial 25, [89, 88, 10], ⟨15, true, (168449/500000)⟩⟩, ⟨.polynomial 26, [90, 87, 10], ⟨59, true, (90499/250000)⟩⟩, ⟨.polynomial 27, [84, 28, 7], ⟨249, true, (96473/250000)⟩⟩, ⟨.polynomial 46, [2], ⟨13, true, (168449/500000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 0,4, true⟩, [66, 83, 92, 96, 7, 61], ⟨46, false, (86123/250000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 3,9, false⟩, [67, 84, 93, 97, 6, 21, 19], ⟨369, true, (5263/31250)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 4,9, false⟩, [68, 85, 94, 98, 6, 3, 75], ⟨469, true, (229469/1000000)⟩⟩]
def state26 : List Endpoint := [⟨469, true, (229469/1000000)⟩, ⟨369, true, (5263/31250)⟩, ⟨46, false, (86123/250000)⟩, ⟨13, true, (168449/500000)⟩, ⟨249, true, (96473/250000)⟩, ⟨59, true, (90499/250000)⟩, ⟨15, true, (168449/500000)⟩, ⟨49, true, (436093/1000000)⟩] ++ state25
theorem checked26 : replayWithCorners facts clauses state25 steps26 = some state26 := by
  decide +kernel

def steps27 : List Step := [⟨.barycentric ⟨(0,5,1), 6, 2,3, false⟩, [63, 17, 95, 96, 101, 24, 25], ⟨236, true, (102703/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 4,7, true⟩, [64, 18, 96, 97, 98, 79, 14], ⟨467, true, (24573/250000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 6, 0,3, false⟩, [64, 18, 95, 98, 100, 10], ⟨36, true, (64803/500000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 3,8, false⟩, [64, 81, 90, 92, 95, 85, 30], ⟨378, true, (121973/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,6, true⟩, [64, 82, 84, 87, 3, 33, 19], ⟨267, true, (175241/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,9, true⟩, [65, 83, 85, 88, 28, 9, 24], ⟨279, true, (177059/1000000)⟩⟩, ⟨.polynomial 47, [33, 64], ⟨389, true, (192577/1000000)⟩⟩, ⟨.polynomial 33, [4, 100, 8], ⟨39, true, (195511/500000)⟩⟩]
def state27 : List Endpoint := [⟨39, true, (195511/500000)⟩, ⟨389, true, (192577/1000000)⟩, ⟨279, true, (177059/1000000)⟩, ⟨267, true, (175241/1000000)⟩, ⟨378, true, (121973/1000000)⟩, ⟨36, true, (64803/500000)⟩, ⟨467, true, (24573/250000)⟩, ⟨236, true, (102703/1000000)⟩] ++ state26
theorem checked27 : replayWithCorners facts clauses state26 steps27 = some state27 := by
  decide +kernel

def kept28 : List Endpoint := [⟨39, true, (195511/500000)⟩, ⟨389, true, (192577/1000000)⟩, ⟨279, true, (177059/1000000)⟩, ⟨267, true, (175241/1000000)⟩, ⟨378, true, (121973/1000000)⟩, ⟨467, true, (24573/250000)⟩, ⟨469, true, (229469/1000000)⟩, ⟨369, true, (5263/31250)⟩, ⟨46, false, (86123/250000)⟩, ⟨13, true, (168449/500000)⟩, ⟨59, true, (90499/250000)⟩, ⟨15, true, (168449/500000)⟩, ⟨29, true, (61007/200000)⟩, ⟨24, true, (397731/1000000)⟩, ⟨136, true, (27769/250000)⟩, ⟨479, true, (58689/500000)⟩, ⟨256, true, (206159/1000000)⟩, ⟨46, true, (11517/100000)⟩, ⟨235, true, (143549/1000000)⟩, ⟨37, true, (17639/100000)⟩, ⟨129, true, (52601/500000)⟩, ⟨568, false, (727131/1000000)⟩, ⟨156, false, (92177/200000)⟩, ⟨17, false, (24337/40000)⟩, ⟨459, false, (249/1000)⟩, ⟨135, false, (721/1000)⟩, ⟨589, false, (43660024701/63001000000)⟩, ⟨134, false, (220/251)⟩, ⟨345, false, (470329/1000000)⟩, ⟨245, false, (69/100)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨38, false, (68105319/125500000)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (26010864349/31500500000)⟩, ⟨29, false, (28468039/50200000)⟩, ⟨12, false, (5983173/13805000)⟩, ⟨25, false, (69/100)⟩, ⟨678, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (4435883/10040000)⟩, ⟨345, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨125, true, (3545337031073/10040000000000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (11718162657/24200000000)⟩, ⟨245, true, (279/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked28 : references state27 [0, 1, 2, 3, 4, 6, 8, 9, 10, 11, 13, 14, 17, 18, 19, 20, 23, 26, 32, 43, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109] = some kept28 := by decide +kernel

def steps28 : List Step := [⟨.polynomial 34, [17, 61, 6], ⟨49, true, (437639/1000000)⟩⟩, ⟨.polynomial 36, [58, 4, 6], ⟨246, true, (366533/1000000)⟩⟩, ⟨.polynomial 37, [59, 4, 17], ⟨249, true, (387437/1000000)⟩⟩, ⟨.polynomial 38, [51, 7, 44], ⟨358, true, (307973/1000000)⟩⟩, ⟨.polynomial 39, [70, 65, 4, 68, 34], ⟨36, true, (16217/125000)⟩⟩, ⟨.polynomial 40, [74, 54, 14, 23, 39], ⟨123, true, (6961/62500)⟩⟩, ⟨.polynomial 4, [75, 2, 72, 66, 39], ⟨235, true, (2871/20000)⟩⟩, ⟨.polynomial 48, [76, 8, 7, 67, 40], ⟨239, true, (100013/1000000)⟩⟩]
def state28 : List Endpoint := [⟨239, true, (100013/1000000)⟩, ⟨235, true, (2871/20000)⟩, ⟨123, true, (6961/62500)⟩, ⟨36, true, (16217/125000)⟩, ⟨358, true, (307973/1000000)⟩, ⟨249, true, (387437/1000000)⟩, ⟨246, true, (366533/1000000)⟩, ⟨49, true, (437639/1000000)⟩] ++ kept28
theorem checked28 : replayWithCorners facts clauses kept28 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.polynomial 41, [74, 55, 19, 61, 33], ⟨45, true, (110549/500000)⟩⟩, ⟨.polynomial 10, [58, 49, 23, 51, 31], ⟨139, true, (129293/1000000)⟩⟩, ⟨.polynomial 42, [64, 9, 50, 23, 30, 27, 42], ⟨269, true, (23853/200000)⟩⟩, ⟨.polynomial 43, [70, 72, 56, 78, 8, 75, 19], ⟨259, true, (205019/1000000)⟩⟩, ⟨.polynomial 44, [65, 75, 59, 7, 64, 76, 37], ⟨46, true, (72/625)⟩⟩, ⟨.polynomial 52, [71, 74, 67, 12, 11, 75, 49], ⟨146, true, (211289/1000000)⟩⟩, ⟨.polynomial 49, [70, 75, 68, 24, 30, 76, 50], ⟨156, true, (37771/250000)⟩⟩, ⟨.polynomial 14, [79, 35, 76, 71, 25, 69, 52], ⟨569, true, (176023/1000000)⟩⟩]
def state29 : List Endpoint := [⟨569, true, (176023/1000000)⟩, ⟨156, true, (37771/250000)⟩, ⟨146, true, (211289/1000000)⟩, ⟨46, true, (72/625)⟩, ⟨259, true, (205019/1000000)⟩, ⟨269, true, (23853/200000)⟩, ⟨139, true, (129293/1000000)⟩, ⟨45, true, (110549/500000)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.polynomial 51, [7, 70, 63, 83, 27, 14, 48], ⟨256, true, (206553/1000000)⟩⟩, ⟨.polynomial 16, [30, 65, 74, 83, 82, 10, 45], ⟨27, true, (211763/1000000)⟩⟩, ⟨.polynomial 18, [74, 83, 29, 75, 86, 64, 56], ⟨147, true, (65303/500000)⟩⟩, ⟨.polynomial 19, [7, 84, 29, 76, 31, 65, 57], ⟨479, true, (117537/1000000)⟩⟩, ⟨.polynomial 20, [89, 5, 13, 83, 86, 74, 58], ⟨136, true, (111101/1000000)⟩⟩, ⟨.polynomial 21, [3, 86, 78], ⟨24, true, (397763/1000000)⟩⟩, ⟨.polynomial 45, [89, 83, 11], ⟨29, true, (61053/200000)⟩⟩, ⟨.polynomial 23, [18, 84, 30], ⟨39, true, (24447/62500)⟩⟩]
def state30 : List Endpoint := [⟨39, true, (24447/62500)⟩, ⟨29, true, (61053/200000)⟩, ⟨24, true, (397763/1000000)⟩, ⟨136, true, (111101/1000000)⟩, ⟨479, true, (117537/1000000)⟩, ⟨147, true, (65303/500000)⟩, ⟨27, true, (211763/1000000)⟩, ⟨256, true, (206553/1000000)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

def steps31 : List Step := [⟨.polynomial 53, [11, 87, 10], ⟨14, true, (419489/1000000)⟩⟩, ⟨.polynomial 24, [12, 86, 31], ⟨49, true, (437669/1000000)⟩⟩, ⟨.polynomial 25, [90, 89, 11], ⟨15, true, (84271/250000)⟩⟩, ⟨.polynomial 26, [91, 88, 11], ⟨59, true, (362023/1000000)⟩⟩, ⟨.polynomial 27, [85, 30, 8], ⟨249, true, (96899/250000)⟩⟩, ⟨.polynomial 46, [2], ⟨13, true, (84271/250000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 0,4, true⟩, [67, 84, 93, 97, 8, 62], ⟨46, false, (172243/500000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 3,9, false⟩, [68, 85, 94, 98, 7, 23, 21], ⟨369, true, (2637/15625)⟩⟩]
def state31 : List Endpoint := [⟨369, true, (2637/15625)⟩, ⟨46, false, (172243/500000)⟩, ⟨13, true, (84271/250000)⟩, ⟨249, true, (96899/250000)⟩, ⟨59, true, (362023/1000000)⟩, ⟨15, true, (84271/250000)⟩, ⟨49, true, (437669/1000000)⟩, ⟨14, true, (419489/1000000)⟩] ++ state30
theorem checked31 : replayWithCorners facts clauses state30 steps31 = some state31 := by
  decide +kernel

def steps32 : List Step := [⟨.barycentric ⟨(0,2,1), 6, 4,9, false⟩, [69, 86, 95, 99, 6, 3, 76], ⟨469, true, (230173/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 7, 5,1, false⟩, [68, 84, 98, 52, 6, 82, 80], ⟨157, true, (96653/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 2,3, false⟩, [65, 19, 97, 98, 103, 27, 28], ⟨236, true, (12839/125000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 4,7, true⟩, [66, 20, 98, 99, 100, 81, 16], ⟨467, true, (98299/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 6, 0,3, false⟩, [66, 20, 97, 100, 102, 12], ⟨36, true, (64877/500000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 3,8, false⟩, [66, 83, 92, 94, 97, 87, 33], ⟨378, true, (60987/500000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 0,1, true⟩, [66, 84, 86, 89, 8, 13, 11], ⟨17, true, (176689/500000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,6, true⟩, [67, 85, 87, 90, 4, 37, 22], ⟨267, true, (175411/1000000)⟩⟩]
def state32 : List Endpoint := [⟨267, true, (175411/1000000)⟩, ⟨17, true, (176689/500000)⟩, ⟨378, true, (60987/500000)⟩, ⟨36, true, (64877/500000)⟩, ⟨467, true, (98299/1000000)⟩, ⟨236, true, (12839/125000)⟩, ⟨157, true, (96653/500000)⟩, ⟨469, true, (230173/1000000)⟩] ++ state31
theorem checked32 : replayWithCorners facts clauses state31 steps32 = some state32 := by
  decide +kernel

def kept33 : List Endpoint := [⟨267, true, (175411/1000000)⟩, ⟨17, true, (176689/500000)⟩, ⟨378, true, (60987/500000)⟩, ⟨36, true, (64877/500000)⟩, ⟨467, true, (98299/1000000)⟩, ⟨157, true, (96653/500000)⟩, ⟨469, true, (230173/1000000)⟩, ⟨369, true, (2637/15625)⟩, ⟨46, false, (172243/500000)⟩, ⟨13, true, (84271/250000)⟩, ⟨249, true, (96899/250000)⟩, ⟨59, true, (362023/1000000)⟩, ⟨15, true, (84271/250000)⟩, ⟨29, true, (61053/200000)⟩, ⟨24, true, (397763/1000000)⟩, ⟨136, true, (111101/1000000)⟩, ⟨479, true, (117537/1000000)⟩, ⟨256, true, (206553/1000000)⟩, ⟨46, true, (72/625)⟩, ⟨259, true, (205019/1000000)⟩, ⟨239, true, (100013/1000000)⟩, ⟨235, true, (2871/20000)⟩, ⟨358, true, (307973/1000000)⟩, ⟨37, true, (17639/100000)⟩, ⟨129, true, (52601/500000)⟩, ⟨568, false, (727131/1000000)⟩, ⟨156, false, (92177/200000)⟩, ⟨17, false, (24337/40000)⟩, ⟨459, false, (249/1000)⟩, ⟨135, false, (721/1000)⟩, ⟨589, false, (43660024701/63001000000)⟩, ⟨134, false, (220/251)⟩, ⟨345, false, (470329/1000000)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨38, false, (68105319/125500000)⟩, ⟨35, false, (220/251)⟩, ⟨29, false, (28468039/50200000)⟩, ⟨12, false, (5983173/13805000)⟩, ⟨25, false, (69/100)⟩, ⟨678, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (4435883/10040000)⟩, ⟨345, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨125, true, (3545337031073/10040000000000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (11718162657/24200000000)⟩, ⟨245, true, (279/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked33 : references state32 [0, 1, 2, 3, 4, 6, 7, 8, 9, 10, 11, 12, 13, 17, 18, 19, 20, 23, 27, 28, 32, 33, 36, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 70, 71, 72, 73, 74, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109] = some kept33 := by decide +kernel

def steps33 : List Step := [⟨.barycentric ⟨(3,4,5), 7, 2,9, true⟩, [32, 48, 50, 53, 20, 10, 19], ⟨279, true, (177641/1000000)⟩⟩, ⟨.polynomial 47, [23, 31], ⟨389, true, (96291/500000)⟩⟩, ⟨.polynomial 33, [5, 65, 9], ⟨39, true, (195761/500000)⟩⟩, ⟨.polynomial 34, [21, 66, 9], ⟨49, true, (438373/1000000)⟩⟩, ⟨.polynomial 36, [63, 4, 8], ⟨246, true, (36671/100000)⟩⟩, ⟨.polynomial 37, [64, 4, 21], ⟨249, true, (194089/500000)⟩⟩, ⟨.polynomial 38, [56, 8, 49], ⟨358, true, (153987/500000)⟩⟩, ⟨.polynomial 39, [75, 70, 4, 73, 40], ⟨36, true, (64903/500000)⟩⟩]
def state33 : List Endpoint := [⟨36, true, (64903/500000)⟩, ⟨358, true, (153987/500000)⟩, ⟨249, true, (194089/500000)⟩, ⟨246, true, (36671/100000)⟩, ⟨49, true, (438373/1000000)⟩, ⟨39, true, (195761/500000)⟩, ⟨389, true, (96291/500000)⟩, ⟨279, true, (177641/1000000)⟩] ++ kept33
theorem checked33 : replayWithCorners facts clauses kept33 steps33 = some state33 := by
  decide +kernel

def steps34 : List Step := [⟨.polynomial 40, [79, 59, 17, 29, 45], ⟨123, true, (111407/1000000)⟩⟩, ⟨.polynomial 48, [80, 7, 6, 71, 45], ⟨239, true, (1001/10000)⟩⟩, ⟨.polynomial 41, [78, 59, 22, 65, 39], ⟨45, true, (22117/100000)⟩⟩, ⟨.polynomial 10, [62, 53, 26, 55, 37], ⟨139, true, (64649/500000)⟩⟩, ⟨.polynomial 42, [68, 8, 54, 26, 36, 30, 47], ⟨269, true, (29841/250000)⟩⟩, ⟨.polynomial 43, [74, 76, 60, 82, 7, 79, 21], ⟨259, true, (205223/1000000)⟩⟩, ⟨.polynomial 44, [69, 79, 63, 6, 68, 80, 43], ⟨46, true, (28803/250000)⟩⟩, ⟨.polynomial 54, [70, 16, 64, 38, 66, 82, 46], ⟨57, true, (9677/50000)⟩⟩]
def state34 : List Endpoint := [⟨57, true, (9677/50000)⟩, ⟨46, true, (28803/250000)⟩, ⟨259, true, (205223/1000000)⟩, ⟨269, true, (29841/250000)⟩, ⟨139, true, (64649/500000)⟩, ⟨45, true, (22117/100000)⟩, ⟨239, true, (1001/10000)⟩, ⟨123, true, (111407/1000000)⟩] ++ state33
theorem checked34 : replayWithCorners facts clauses state33 steps34 = some state34 := by
  decide +kernel

def steps35 : List Step := [⟨.polynomial 49, [74, 79, 72, 27, 33, 80, 54], ⟨156, true, (151153/1000000)⟩⟩, ⟨.polynomial 14, [83, 41, 80, 75, 28, 73, 56], ⟨569, true, (176029/1000000)⟩⟩, ⟨.polynomial 51, [7, 74, 67, 87, 30, 13, 53], ⟨256, true, (51683/250000)⟩⟩, ⟨.polynomial 16, [33, 69, 78, 87, 86, 40, 51], ⟨27, true, (211769/1000000)⟩⟩, ⟨.polynomial 18, [78, 87, 32, 79, 90, 68, 60], ⟨147, true, (16329/125000)⟩⟩, ⟨.polynomial 19, [7, 88, 32, 80, 34, 69, 61], ⟨479, true, (117599/1000000)⟩⟩, ⟨.polynomial 20, [93, 5, 43, 87, 90, 78, 62], ⟨136, true, (111111/1000000)⟩⟩, ⟨.polynomial 21, [3, 90, 82], ⟨24, true, (397769/1000000)⟩⟩]
def state35 : List Endpoint := [⟨24, true, (397769/1000000)⟩, ⟨136, true, (111111/1000000)⟩, ⟨479, true, (117599/1000000)⟩, ⟨147, true, (16329/125000)⟩, ⟨27, true, (211769/1000000)⟩, ⟨256, true, (51683/250000)⟩, ⟨569, true, (176029/1000000)⟩, ⟨156, true, (151153/1000000)⟩] ++ state34
theorem checked35 : replayWithCorners facts clauses state34 steps35 = some state35 := by
  decide +kernel

def steps36 : List Step := [⟨.polynomial 45, [93, 87, 11], ⟨29, true, (76341/250000)⟩⟩, ⟨.polynomial 23, [17, 88, 32], ⟨39, true, (195787/500000)⟩⟩, ⟨.polynomial 24, [11, 89, 32], ⟨49, true, (87677/200000)⟩⟩, ⟨.polynomial 25, [93, 92, 10], ⟨15, true, (337153/1000000)⟩⟩, ⟨.polynomial 26, [94, 91, 10], ⟨59, true, (362029/1000000)⟩⟩, ⟨.polynomial 27, [88, 28, 7], ⟨249, true, (4853/12500)⟩⟩, ⟨.polynomial 46, [2], ⟨13, true, (337153/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 0,4, true⟩, [70, 87, 96, 100, 7, 66], ⟨46, false, (86121/250000)⟩⟩]
def state36 : List Endpoint := [⟨46, false, (86121/250000)⟩, ⟨13, true, (337153/1000000)⟩, ⟨249, true, (4853/12500)⟩, ⟨59, true, (362029/1000000)⟩, ⟨15, true, (337153/1000000)⟩, ⟨49, true, (87677/200000)⟩, ⟨39, true, (195787/500000)⟩, ⟨29, true, (76341/250000)⟩] ++ state35
theorem checked36 : replayWithCorners facts clauses state35 steps36 = some state36 := by
  decide +kernel

def steps37 : List Step := [⟨.barycentric ⟨(0,2,1), 6, 3,9, false⟩, [71, 88, 97, 101, 6, 22, 20], ⟨369, true, (168909/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 4,9, false⟩, [72, 89, 98, 102, 6, 3, 79], ⟨469, true, (3601/15625)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 5,7, true⟩, [73, 90, 99, 103, 18, 91, 39], ⟨567, true, (136097/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 2,3, false⟩, [69, 18, 100, 101, 106, 56, 26], ⟨236, true, (25679/250000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 4,7, true⟩, [70, 19, 101, 102, 103, 84, 15], ⟨467, true, (49151/500000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 6, 0,3, false⟩, [70, 19, 100, 103, 105, 11], ⟨36, true, (129813/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,6, true⟩, [70, 86, 88, 91, 2, 33, 19], ⟨267, true, (43871/250000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,9, true⟩, [71, 87, 89, 92, 29, 9, 25], ⟨279, true, (177861/1000000)⟩⟩]
def state37 : List Endpoint := [⟨279, true, (177861/1000000)⟩, ⟨267, true, (43871/250000)⟩, ⟨36, true, (129813/1000000)⟩, ⟨467, true, (49151/500000)⟩, ⟨236, true, (25679/250000)⟩, ⟨567, true, (136097/1000000)⟩, ⟨469, true, (3601/15625)⟩, ⟨369, true, (168909/1000000)⟩] ++ state36
theorem checked37 : replayWithCorners facts clauses state36 steps37 = some state37 := by
  decide +kernel

def kept38 : List Endpoint := [⟨279, true, (177861/1000000)⟩, ⟨267, true, (43871/250000)⟩, ⟨36, true, (129813/1000000)⟩, ⟨467, true, (49151/500000)⟩, ⟨236, true, (25679/250000)⟩, ⟨567, true, (136097/1000000)⟩, ⟨469, true, (3601/15625)⟩, ⟨369, true, (168909/1000000)⟩, ⟨46, false, (86121/250000)⟩, ⟨13, true, (337153/1000000)⟩, ⟨59, true, (362029/1000000)⟩, ⟨15, true, (337153/1000000)⟩, ⟨29, true, (76341/250000)⟩, ⟨24, true, (397769/1000000)⟩, ⟨136, true, (111111/1000000)⟩, ⟨479, true, (117599/1000000)⟩, ⟨256, true, (51683/250000)⟩, ⟨46, true, (28803/250000)⟩, ⟨358, true, (153987/500000)⟩, ⟨389, true, (96291/500000)⟩, ⟨378, true, (60987/500000)⟩, ⟨235, true, (2871/20000)⟩, ⟨129, true, (52601/500000)⟩, ⟨568, false, (727131/1000000)⟩, ⟨156, false, (92177/200000)⟩, ⟨17, false, (24337/40000)⟩, ⟨459, false, (249/1000)⟩, ⟨135, false, (721/1000)⟩, ⟨345, false, (470329/1000000)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨38, false, (68105319/125500000)⟩, ⟨35, false, (220/251)⟩, ⟨29, false, (28468039/50200000)⟩, ⟨12, false, (5983173/13805000)⟩, ⟨25, false, (69/100)⟩, ⟨678, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (4435883/10040000)⟩, ⟨345, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨125, true, (3545337031073/10040000000000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (11718162657/24200000000)⟩, ⟨245, true, (279/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked38 : references state37 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 15, 16, 17, 18, 21, 25, 33, 38, 42, 61, 64, 65, 66, 67, 68, 69, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111] = some kept38 := by decide +kernel

def steps38 : List Step := [⟨.barycentric ⟨(5,6,8), 7, 2,3, false⟩, [23, 37, 39, 5, 21, 4, 58], ⟨237, true, (25177/250000)⟩⟩, ⟨.polynomial 33, [3, 60, 8], ⟨39, true, (195861/500000)⟩⟩, ⟨.polynomial 34, [19, 61, 8], ⟨49, true, (109669/250000)⟩⟩, ⟨.polynomial 36, [58, 4, 6], ⟨246, true, (183393/500000)⟩⟩, ⟨.polynomial 37, [59, 4, 19], ⟨249, true, (19423/50000)⟩⟩, ⟨.polynomial 39, [69, 64, 3, 67, 34], ⟨36, true, (64917/500000)⟩⟩, ⟨.polynomial 40, [73, 53, 15, 27, 39], ⟨123, true, (55709/500000)⟩⟩, ⟨.polynomial 48, [74, 26, 5, 65, 39], ⟨239, true, (50067/500000)⟩⟩]
def state38 : List Endpoint := [⟨239, true, (50067/500000)⟩, ⟨123, true, (55709/500000)⟩, ⟨36, true, (64917/500000)⟩, ⟨249, true, (19423/50000)⟩, ⟨246, true, (183393/500000)⟩, ⟨49, true, (109669/250000)⟩, ⟨39, true, (195861/500000)⟩, ⟨237, true, (25177/250000)⟩] ++ kept38
theorem checked38 : replayWithCorners facts clauses kept38 steps38 = some state38 := by
  decide +kernel

def steps39 : List Step := [⟨.polynomial 41, [72, 53, 19, 59, 35], ⟨45, true, (221197/1000000)⟩⟩, ⟨.polynomial 10, [56, 47, 23, 49, 33], ⟨139, true, (1293/10000)⟩⟩, ⟨.polynomial 42, [62, 7, 48, 23, 32, 27, 41], ⟨269, true, (29851/250000)⟩⟩, ⟨.polynomial 43, [68, 70, 54, 76, 6, 73, 19], ⟨259, true, (2053/10000)⟩⟩, ⟨.polynomial 44, [63, 73, 57, 6, 62, 74, 39], ⟨46, true, (115217/1000000)⟩⟩, ⟨.polynomial 52, [69, 72, 65, 10, 9, 73, 47], ⟨146, true, (423/2000)⟩⟩, ⟨.polynomial 49, [68, 73, 66, 24, 30, 74, 48], ⟨156, true, (151183/1000000)⟩⟩, ⟨.polynomial 14, [77, 37, 74, 69, 25, 67, 50], ⟨569, true, (17603/100000)⟩⟩]
def state39 : List Endpoint := [⟨569, true, (17603/100000)⟩, ⟨156, true, (151183/1000000)⟩, ⟨146, true, (423/2000)⟩, ⟨46, true, (115217/1000000)⟩, ⟨259, true, (2053/10000)⟩, ⟨269, true, (29851/250000)⟩, ⟨139, true, (1293/10000)⟩, ⟨45, true, (221197/1000000)⟩] ++ state38
theorem checked39 : replayWithCorners facts clauses state38 steps39 = some state39 := by
  decide +kernel

def steps40 : List Step := [⟨.polynomial 51, [7, 68, 61, 81, 27, 12, 47], ⟨256, true, (206803/1000000)⟩⟩, ⟨.polynomial 16, [30, 63, 72, 81, 80, 38, 45], ⟨27, true, (211771/1000000)⟩⟩, ⟨.polynomial 18, [72, 81, 29, 73, 84, 62, 54], ⟨147, true, (130641/1000000)⟩⟩, ⟨.polynomial 19, [7, 82, 29, 74, 31, 63, 55], ⟨479, true, (117623/1000000)⟩⟩, ⟨.polynomial 20, [87, 5, 41, 81, 84, 72, 56], ⟨136, true, (22223/200000)⟩⟩, ⟨.polynomial 21, [3, 84, 76], ⟨24, true, (397771/1000000)⟩⟩, ⟨.polynomial 45, [87, 81, 11], ⟨29, true, (76351/250000)⟩⟩, ⟨.polynomial 23, [17, 82, 30], ⟨39, true, (391743/1000000)⟩⟩]
def state40 : List Endpoint := [⟨39, true, (391743/1000000)⟩, ⟨29, true, (76351/250000)⟩, ⟨24, true, (397771/1000000)⟩, ⟨136, true, (22223/200000)⟩, ⟨479, true, (117623/1000000)⟩, ⟨147, true, (130641/1000000)⟩, ⟨27, true, (211771/1000000)⟩, ⟨256, true, (206803/1000000)⟩] ++ state39
theorem checked40 : replayWithCorners facts clauses state39 steps40 = some state40 := by
  decide +kernel

def steps41 : List Step := [⟨.polynomial 24, [11, 83, 30], ⟨49, true, (438681/1000000)⟩⟩, ⟨.polynomial 25, [87, 86, 10], ⟨15, true, (337183/1000000)⟩⟩, ⟨.polynomial 26, [88, 85, 10], ⟨59, true, (36203/100000)⟩⟩, ⟨.polynomial 27, [82, 27, 7], ⟨249, true, (97121/250000)⟩⟩, ⟨.polynomial 46, [2], ⟨13, true, (337183/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 3,9, false⟩, [64, 81, 90, 94, 5, 21, 19], ⟨369, true, (33793/200000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 4,9, false⟩, [65, 82, 91, 95, 5, 2, 72], ⟨469, true, (11529/50000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 2,3, false⟩, [61, 16, 92, 93, 98, 52, 24], ⟨236, true, (51359/500000)⟩⟩]
def state41 : List Endpoint := [⟨236, true, (51359/500000)⟩, ⟨469, true, (11529/50000)⟩, ⟨369, true, (33793/200000)⟩, ⟨13, true, (337183/1000000)⟩, ⟨249, true, (97121/250000)⟩, ⟨59, true, (36203/100000)⟩, ⟨15, true, (337183/1000000)⟩, ⟨49, true, (438681/1000000)⟩] ++ state40
theorem checked41 : replayWithCorners facts clauses state40 steps41 = some state41 := by
  decide +kernel

def steps42 : List Step := [⟨.barycentric ⟨(0,5,1), 6, 4,7, true⟩, [62, 17, 93, 94, 95, 76, 13], ⟨467, true, (1536/15625)⟩⟩, ⟨.barycentric ⟨(0,5,9), 6, 0,3, false⟩, [62, 17, 92, 95, 97, 9], ⟨36, true, (129837/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 0,6, true⟩, [62, 78, 80, 83, 0, 21, 96], ⟨67, true, (26169/250000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,6, true⟩, [63, 79, 81, 84, 3, 31, 18], ⟨267, true, (87757/500000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,9, true⟩, [64, 80, 82, 85, 28, 8, 24], ⟨279, true, (35589/200000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 1,6, false⟩, [65, 81, 83, 86, 16, 23, 22], ⟨167, true, (138887/1000000)⟩⟩, ⟨.polynomial 33, [4, 97, 8], ⟨39, true, (195901/500000)⟩⟩, ⟨.polynomial 36, [94, 3, 6], ⟨246, true, (183409/500000)⟩⟩]
def state42 : List Endpoint := [⟨246, true, (183409/500000)⟩, ⟨39, true, (195901/500000)⟩, ⟨167, true, (138887/1000000)⟩, ⟨279, true, (35589/200000)⟩, ⟨267, true, (87757/500000)⟩, ⟨67, true, (26169/250000)⟩, ⟨36, true, (129837/1000000)⟩, ⟨467, true, (1536/15625)⟩] ++ state41
theorem checked42 : replayWithCorners facts clauses state41 steps42 = some state42 := by
  decide +kernel

def kept43 : List Endpoint := [⟨246, true, (183409/500000)⟩, ⟨39, true, (195901/500000)⟩, ⟨167, true, (138887/1000000)⟩, ⟨279, true, (35589/200000)⟩, ⟨67, true, (26169/250000)⟩, ⟨467, true, (1536/15625)⟩, ⟨469, true, (11529/50000)⟩, ⟨369, true, (33793/200000)⟩, ⟨13, true, (337183/1000000)⟩, ⟨59, true, (36203/100000)⟩, ⟨15, true, (337183/1000000)⟩, ⟨29, true, (76351/250000)⟩, ⟨24, true, (397771/1000000)⟩, ⟨136, true, (22223/200000)⟩, ⟨479, true, (117623/1000000)⟩, ⟨256, true, (206803/1000000)⟩, ⟨569, true, (17603/100000)⟩, ⟨237, true, (25177/250000)⟩, ⟨46, false, (86121/250000)⟩, ⟨358, true, (153987/500000)⟩, ⟨389, true, (96291/500000)⟩, ⟨378, true, (60987/500000)⟩, ⟨235, true, (2871/20000)⟩, ⟨129, true, (52601/500000)⟩, ⟨156, false, (92177/200000)⟩, ⟨17, false, (24337/40000)⟩, ⟨459, false, (249/1000)⟩, ⟨135, false, (721/1000)⟩, ⟨345, false, (470329/1000000)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨38, false, (68105319/125500000)⟩, ⟨35, false, (220/251)⟩, ⟨29, false, (28468039/50200000)⟩, ⟨12, false, (5983173/13805000)⟩, ⟨25, false, (69/100)⟩, ⟨678, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (4435883/10040000)⟩, ⟨345, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨125, true, (3545337031073/10040000000000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (11718162657/24200000000)⟩, ⟨245, true, (279/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked43 : references state42 [0, 1, 2, 3, 5, 7, 9, 10, 11, 13, 14, 17, 18, 19, 20, 23, 24, 39, 48, 58, 59, 60, 61, 62, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107] = some kept43 := by decide +kernel

def steps43 : List Step := [⟨.polynomial 37, [55, 3, 14], ⟨249, true, (48571/125000)⟩⟩, ⟨.polynomial 55, [6, 42, 38], ⟨468, true, (17769/62500)⟩⟩, ⟨.polynomial 39, [66, 61, 3, 64, 31], ⟨36, true, (25969/200000)⟩⟩, ⟨.polynomial 40, [70, 50, 11, 25, 36], ⟨123, true, (111423/1000000)⟩⟩, ⟨.polynomial 48, [71, 24, 5, 62, 36], ⟨239, true, (25037/250000)⟩⟩, ⟨.polynomial 41, [69, 50, 15, 56, 32], ⟨45, true, (27651/125000)⟩⟩, ⟨.polynomial 10, [53, 44, 19, 46, 30], ⟨139, true, (129301/1000000)⟩⟩, ⟨.polynomial 43, [64, 66, 50, 72, 6, 69, 25], ⟨259, true, (205329/1000000)⟩⟩]
def state43 : List Endpoint := [⟨259, true, (205329/1000000)⟩, ⟨139, true, (129301/1000000)⟩, ⟨45, true, (27651/125000)⟩, ⟨239, true, (25037/250000)⟩, ⟨123, true, (111423/1000000)⟩, ⟨36, true, (25969/200000)⟩, ⟨468, true, (17769/62500)⟩, ⟨249, true, (48571/125000)⟩] ++ kept43
theorem checked43 : replayWithCorners facts clauses kept43 steps43 = some state43 := by
  decide +kernel

def steps44 : List Step := [⟨.polynomial 44, [59, 69, 53, 5, 58, 70, 35], ⟨46, true, (115219/1000000)⟩⟩, ⟨.polynomial 49, [63, 68, 61, 18, 24, 69, 43], ⟨156, true, (30239/200000)⟩⟩, ⟨.polynomial 51, [4, 62, 55, 75, 20, 10, 41], ⟨256, true, (206833/1000000)⟩⟩, ⟨.polynomial 19, [3, 74, 20, 66, 22, 55, 47], ⟨479, true, (117633/1000000)⟩⟩, ⟨.polynomial 23, [9, 71, 19], ⟨39, true, (39181/100000)⟩⟩, ⟨.polynomial 24, [4, 72, 19], ⟨49, true, (438799/1000000)⟩⟩, ⟨.polynomial 25, [76, 75, 4], ⟨15, true, (67439/200000)⟩⟩, ⟨.polynomial 27, [70, 18, 3], ⟨249, true, (194289/500000)⟩⟩]
def state44 : List Endpoint := [⟨249, true, (194289/500000)⟩, ⟨15, true, (67439/200000)⟩, ⟨49, true, (438799/1000000)⟩, ⟨39, true, (39181/100000)⟩, ⟨479, true, (117633/1000000)⟩, ⟨256, true, (206833/1000000)⟩, ⟨156, true, (30239/200000)⟩, ⟨46, true, (115219/1000000)⟩] ++ state43
theorem checked44 : replayWithCorners facts clauses state43 steps44 = some state44 := by
  decide +kernel

def steps45 : List Step := [⟨.barycentric ⟨(0,2,1), 6, 3,9, false⟩, [51, 68, 77, 81, 3, 11, 9], ⟨369, true, (42247/250000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 4,9, false⟩, [52, 69, 78, 82, 3, 1, 59], ⟨469, true, (115313/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 2,3, false⟩, [48, 8, 79, 80, 85, 40, 14], ⟨236, true, (102719/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 6, 0,3, false⟩, [48, 35, 78, 81, 83, 6], ⟨36, true, (129847/1000000)⟩⟩, ⟨.barycentric ⟨(0,7,1), 6, 3,5, true⟩, [45, 22, 24, 81, 53, 47, 66], ⟨356, false, (43847/62500)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,6, true⟩, [49, 65, 67, 70, 2, 21, 10], ⟨267, true, (175527/1000000)⟩⟩, ⟨.polynomial 33, [2, 81, 5], ⟨39, true, (78367/200000)⟩⟩, ⟨.polynomial 34, [14, 82, 5], ⟨49, true, (87769/200000)⟩⟩]
def state45 : List Endpoint := [⟨49, true, (87769/200000)⟩, ⟨39, true, (78367/200000)⟩, ⟨267, true, (175527/1000000)⟩, ⟨356, false, (43847/62500)⟩, ⟨36, true, (129847/1000000)⟩, ⟨236, true, (102719/1000000)⟩, ⟨469, true, (115313/500000)⟩, ⟨369, true, (42247/250000)⟩] ++ state44
theorem checked45 : replayWithCorners facts clauses state44 steps45 = some state45 := by
  decide +kernel

def kept46 : List Endpoint := [⟨49, true, (87769/200000)⟩, ⟨39, true, (78367/200000)⟩, ⟨267, true, (175527/1000000)⟩, ⟨356, false, (43847/62500)⟩, ⟨369, true, (42247/250000)⟩, ⟨15, true, (67439/200000)⟩, ⟨256, true, (206833/1000000)⟩, ⟨46, true, (115219/1000000)⟩, ⟨468, true, (17769/62500)⟩, ⟨467, true, (1536/15625)⟩, ⟨59, true, (36203/100000)⟩, ⟨24, true, (397771/1000000)⟩, ⟨569, true, (17603/100000)⟩, ⟨237, true, (25177/250000)⟩, ⟨358, true, (153987/500000)⟩, ⟨378, true, (60987/500000)⟩, ⟨235, true, (2871/20000)⟩, ⟨129, true, (52601/500000)⟩, ⟨459, false, (249/1000)⟩, ⟨135, false, (721/1000)⟩, ⟨345, false, (470329/1000000)⟩, ⟨59, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨29, false, (28468039/50200000)⟩, ⟨25, false, (69/100)⟩, ⟨678, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨345, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨125, true, (3545337031073/10040000000000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (11718162657/24200000000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked46 : references state45 [0, 1, 2, 3, 7, 9, 13, 15, 22, 29, 33, 36, 40, 41, 43, 45, 46, 47, 50, 51, 52, 53, 55, 58, 60, 61, 62, 63, 64, 65, 68, 70, 72, 73, 75, 76, 77, 78, 79, 80, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91] = some kept46 := by decide +kernel

def steps46 : List Step := [⟨.polynomial 36, [38, 2, 9], ⟨246, true, (366831/1000000)⟩⟩, ⟨.polynomial 39, [47, 42, 2, 45, 22], ⟨36, true, (2597/20000)⟩⟩, ⟨.polynomial 42, [37, 2, 28, 13, 19, 9, 24], ⟨269, true, (59713/500000)⟩⟩, ⟨.polynomial 52, [42, 44, 38, 3, 2, 45, 26], ⟨146, true, (13221/62500)⟩⟩, ⟨.polynomial 49, [41, 45, 39, 14, 10, 46, 27], ⟨156, true, (189/1250)⟩⟩, ⟨.polynomial 18, [42, 50, 10, 43, 53, 35, 29], ⟨147, true, (65323/500000)⟩⟩, ⟨.polynomial 20, [55, 1, 22, 49, 52, 41, 30], ⟨136, true, (111117/1000000)⟩⟩, ⟨.polynomial 56, [53, 32, 51, 22, 5, 34, 10], ⟨78, true, (103597/1000000)⟩⟩]
def state46 : List Endpoint := [⟨78, true, (103597/1000000)⟩, ⟨136, true, (111117/1000000)⟩, ⟨147, true, (65323/500000)⟩, ⟨156, true, (189/1250)⟩, ⟨146, true, (13221/62500)⟩, ⟨269, true, (59713/500000)⟩, ⟨36, true, (2597/20000)⟩, ⟨246, true, (366831/1000000)⟩] ++ kept46
theorem checked46 : replayWithCorners facts clauses kept46 steps46 = some state46 := by
  decide +kernel

def steps47 : List Step := [⟨.polynomial 45, [55, 49, 5], ⟨29, true, (152713/500000)⟩⟩, ⟨.polynomial 23, [7, 50, 13], ⟨39, true, (195919/500000)⟩⟩, ⟨.polynomial 53, [17, 53, 6], ⟨14, true, (83951/200000)⟩⟩, ⟨.polynomial 57, [56, 3, 40], ⟨48, true, (289597/1000000)⟩⟩, ⟨.polynomial 25, [56, 55, 7], ⟨15, true, (843/2500)⟩⟩, ⟨.polynomial 46, [0], ⟨13, true, (843/2500)⟩⟩, ⟨.barycentric ⟨(0,5,9), 6, 0,3, false⟩, [35, 26, 55, 58, 60, 4], ⟨36, true, (129851/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 0,1, true⟩, [35, 45, 46, 48, 1, 4, 2], ⟨17, true, (353523/1000000)⟩⟩]
def state47 : List Endpoint := [⟨17, true, (353523/1000000)⟩, ⟨36, true, (129851/1000000)⟩, ⟨13, true, (843/2500)⟩, ⟨15, true, (843/2500)⟩, ⟨48, true, (289597/1000000)⟩, ⟨14, true, (83951/200000)⟩, ⟨39, true, (195919/500000)⟩, ⟨29, true, (152713/500000)⟩] ++ state46
theorem checked47 : replayWithCorners facts clauses state46 steps47 = some state47 := by
  decide +kernel

def kept48 : List Endpoint := [⟨17, true, (353523/1000000)⟩, ⟨36, true, (129851/1000000)⟩, ⟨48, true, (289597/1000000)⟩, ⟨29, true, (152713/500000)⟩, ⟨78, true, (103597/1000000)⟩, ⟨136, true, (111117/1000000)⟩, ⟨147, true, (65323/500000)⟩, ⟨46, true, (115219/1000000)⟩, ⟨468, true, (17769/62500)⟩, ⟨467, true, (1536/15625)⟩, ⟨59, true, (36203/100000)⟩, ⟨237, true, (25177/250000)⟩, ⟨358, true, (153987/500000)⟩, ⟨459, false, (249/1000)⟩, ⟨135, false, (721/1000)⟩, ⟨345, false, (470329/1000000)⟩, ⟨678, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨345, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨12, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked48 : references state47 [0, 1, 4, 7, 8, 9, 10, 23, 24, 25, 26, 29, 30, 34, 35, 36, 41, 44, 45, 46, 47, 48, 49, 50, 51, 52, 56, 57, 58, 59, 60, 61, 64, 65] = some kept48 := by decide +kernel

def steps48 : List Step := [⟨.barycentric ⟨(3,4,5), 7, 0,6, true⟩, [15, 19, 20, 22, 1, 7, 30], ⟨67, true, (2617/25000)⟩⟩]
def state48 : List Endpoint := [⟨67, true, (2617/25000)⟩] ++ kept48
theorem checked48 : replayWithCorners facts clauses kept48 steps48 = some state48 := by
  decide +kernel

def factor0 : Polynomial := [(1,[1, 13]), (-1,[0, 1]), (1,[0, 12]), ((-152713/500000),[])]
def factor1 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-279/1000),[])]
def factor2 : Polynomial := [(1,[4, 13]), (-1,[0, 4]), (-1,[12]), (1,[0, 12]), ((-36203/100000),[])]
def factor3 : Polynomial := [(1,[2, 11]), (-1,[1, 11]), ((-93/1000),[])]
def factor4 : Polynomial := [(-1,[11]), (1,[2, 11]), (1,[3, 10]), (-1,[2, 3]), ((-93/1000),[])]
def factor5 : Polynomial := [(-1,[4, 11]), (1,[2, 11]), (1,[10]), (-1,[2]), ((-153987/500000),[])]
def factor6 : Polynomial := [(-1,[4, 5]), (1,[2, 5]), (-1,[2]), ((721/1000),[])]
def factor7 : Polynomial := [(1,[4, 13]), (1,[5, 12]), (-1,[4, 5]), (-1,[12]), ((-93/1000),[])]
def factor8 : Polynomial := [(1,[6, 11]), (-1,[3, 6]), (-1,[11]), (-1,[7, 10]), (1,[7]), (1,[3, 10]), ((-17769/62500),[])]
def factor9 : Polynomial := [(1,[5, 6]), (-1,[0, 6]), ((-93/1000),[])]
def factor10 : Polynomial := [(-1,[2, 7]), (-1,[5, 6]), (1,[2, 5]), ((-111117/1000000),[])]
def factor11 : Polynomial := [(1,[2, 9]), (-1,[1, 9]), ((-25177/250000),[])]
def factor12 : Polynomial := [(1,[8, 11]), (-1,[3, 8]), (-1,[11]), (-1,[9, 10]), (1,[9]), (1,[3, 10]), ((-93/1000),[])]
def factor13 : Polynomial := [(1,[5, 8]), (-1,[0, 8]), ((-353523/1000000),[])]
def factor14 : Polynomial := [(-1,[8, 11]), (1,[0, 8]), (1,[9, 10]), (-1,[0, 10]), ((-103597/1000000),[])]
def factor15 : Polynomial := [(-1,[8, 11]), (1,[7, 8]), (1,[6, 11]), (1,[9, 10]), (-1,[6, 9]), (-1,[7, 10]), ((-93/1000),[])]
def factor16 : Polynomial := [(1,[6, 9]), (-1,[3, 6]), (-1,[9]), (-1,[7, 8]), (1,[7]), (1,[3, 8]), ((-1536/15625),[])]
def factor17 : Polynomial := [(1,[4, 7]), (-1,[0, 4]), (-1,[6]), (1,[0, 6]), ((-93/1000),[])]
def factor18 : Polynomial := [(-1,[9]), (1,[0]), (1,[3, 8]), (-1,[0, 8]), ((-93/1000),[])]
def factor19 : Polynomial := [(1,[6, 13]), (-1,[0, 6]), (-1,[7, 12]), (1,[0, 12]), ((-93/1000),[])]
def factor20 : Polynomial := [(-1,[4, 9]), (1,[1, 9]), (1,[8]), (-1,[1]), ((-93/1000),[])]
def factor21 : Polynomial := [(-1,[1, 7]), (-1,[5, 6]), (1,[1, 5]), ((-93/1000),[])]
def factor22 : Polynomial := [(-1,[4, 9]), (1,[2, 9]), (1,[8]), (-1,[2]), ((-93/1000),[])]
def factor23 : Polynomial := [(1,[7]), (-1,[0]), (-1,[3, 6]), (1,[0, 6]), ((-115219/1000000),[])]
def factor24 : Polynomial := [(1,[5]),(-1,[3])]
def factor25 : Polynomial := [(1,[3, 10]), (-1,[1, 3]), ((-93/250),[])]
def factor26 : Polynomial := [(1,[3, 10]), (-1,[1, 3]), ((-93/250),[]), (-1,[11]), (1,[10, 11])]
def factor27 : Polynomial := [(1,[13]), ((-211/250),[])]
def factor28 : Polynomial := [(1,[0, 2]), (-1,[0, 1]), ((-93/1000),[])]
def factor29 : Polynomial := [(1,[2, 11]), (-1,[1, 11]), ((-93/1000),[])]
def factor30 : Polynomial := [(1,[3]), (-1,[11]), (-1,[2, 3]), (1,[2, 11]), ((-93/1000),[])]
def factor31 : Polynomial := [(1,[5, 12]), (-1,[0, 12]), ((-93/1000),[])]
def factor32 : Polynomial := [(1,[4]),(-1,[3])]
def factor33 : Polynomial := [(1,[3]),(-1,[3,1]),(-93/250,[])]
namespace CoordinateRelation34
def rel : Relation := Relation.quad (3,8,4,5) [7] false
end CoordinateRelation34
def factor34 : Polynomial := [((551/1000),[]), (-1,[2]), (-1,[3, 4]), (-1,[11]), (1,[2, 11]), (1,[3, 10])]
def factor35 : Polynomial := [(-1,[0, 1]), (1,[0, 2]), ((-93/1000),[])]
def factor36 : Polynomial := [(-1,[11]), (1,[0]), (1,[3, 10]), (-1,[0, 10]), ((-289597/1000000),[])]
def factor37 : Polynomial := [(1,[5, 12]), (-1,[0, 12]), ((-93/1000),[])]
def factor38 : Polynomial := [((721/1000),[]), (-1,[2]), (-1,[3, 4]), (1,[2, 3])]
def factor39 : Polynomial := [(-1,[9]), (-1,[5, 8]), (1,[5]), (1,[3, 8]), ((-65323/500000),[])]
def factor40 : Polynomial := [(-1,[6, 9]), (1,[0, 6]), (1,[7, 8]), (-1,[0, 8]), ((-2617/25000),[])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13, factor14, factor15, factor16, factor17, factor18, factor19, factor20, factor21, factor22, factor23, factor24, factor25, factor26, factor27, factor28, factor29, factor30, factor31, factor32, factor33, factor34, factor35, factor36, factor37, factor38, factor39, factor40]
theorem coordinateFactors_hold (p : MixedPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state48, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
  · have he := hb (⟨29, true, (152713/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,9) true hs (by decide) (by decide +kernel)
    change (((152713/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,9)) at he
    rw [← hsg] at he
    unfold factor0
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨12, true, (279/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,1) true hs (by decide) (by decide +kernel)
    change (((279/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,1)) at he
    rw [← hsg] at he
    unfold factor1
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨59, true, (36203/100000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,5,9) true hs (by decide) (by decide +kernel)
    change (((36203/100000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,5,9)) at he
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
  · have he := hb (⟨348, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,8) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,8)) at he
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
  · have he := hb (⟨468, true, (17769/62500)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,6,8) true hs (by decide) (by decide +kernel)
    change (((17769/62500):ℚ):ℝ) ≤ areaVars W (areaIndex (4,6,8)) at he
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
  · have he := hb (⟨136, true, (111117/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,1,6) true hs (by decide) (by decide +kernel)
    change (((111117/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,1,6)) at he
    rw [← hsg] at he
    unfold factor10
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨237, true, (25177/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,7) true hs (by decide) (by decide +kernel)
    change (((25177/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,7)) at he
    rw [← hsg] at he
    unfold factor11
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨478, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,7,8) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,7,8)) at he
    rw [← hsg] at he
    unfold factor12
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨17, true, (353523/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,7) false hs (by decide) (by decide +kernel)
    change (((353523/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,7)) at he
    rw [← hsg] at he
    unfold factor13
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨78, true, (103597/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,7,8) false hs (by decide) (by decide +kernel)
    change (((103597/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,7,8)) at he
    rw [← hsg] at he
    unfold factor14
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨678, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (6,7,8) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (6,7,8)) at he
    rw [← hsg] at he
    unfold factor15
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨467, true, (1536/15625)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,6,7) true hs (by decide) (by decide +kernel)
    change (((1536/15625):ℚ):ℝ) ≤ areaVars W (areaIndex (4,6,7)) at he
    rw [← hsg] at he
    unfold factor16
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨56, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,5,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,5,6)) at he
    rw [← hsg] at he
    unfold factor17
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨47, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,7) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,7)) at he
    rw [← hsg] at he
    unfold factor18
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨69, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,6,9) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,6,9)) at he
    rw [← hsg] at he
    unfold factor19
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨257, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,5,7) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,5,7)) at he
    rw [← hsg] at he
    unfold factor20
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨126, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,1,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,1,6)) at he
    rw [← hsg] at he
    unfold factor21
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨357, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,5,7) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,5,7)) at he
    rw [← hsg] at he
    unfold factor22
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨46, true, (115219/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,6) true hs (by decide) (by decide +kernel)
    change (((115219/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,6)) at he
    rw [← hsg] at he
    unfold factor23
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.1
    unfold factor24
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.depth_factors.1
    have hExtra := mul_nonneg (sub_nonneg.mpr (p.square 2).2.1) (p.square 2).2.2.1
    change 0 ≤ (1-(X 2).1)*(X 2).2 at hExtra
    unfold factor25
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical] at he ⊢
    nlinarith only [he,hExtra]
  · have he := p.depth_factors.1
    unfold factor26
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical] at he ⊢
    nlinarith only [he]
  · have he := p.radial_depth.2
    have hu := hb (⟨459, false, (249/1000)⟩) (by decide +kernel)
    change areaVars W (areaIndex (4,5,9)) ≤ (((249/1000):ℚ):ℝ) at hu
    rw [← signed_areaVars_index (4,5,9) true hs (by decide) (by decide +kernel)] at hu
    have hl := hb (⟨159, true, (93/1000)⟩) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,9,1)) at hl
    rw [← signed_areaVars_index (5,9,1) true hs (by decide) (by decide +kernel)] at hl
    unfold factor27
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he hu hl ⊢
    nlinarith only [he,hu,hl]
  · have he := p.projected_budgets.2.t2
    unfold factor28
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t3
    unfold factor29
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t4
    unfold factor30
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t8
    unfold factor31
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.contact_order
    unfold factor32
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.simple_cap_costs.1
    unfold factor33
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    nlinarith only [he]
  · have hr := quad_cost_clause p.domain hs (3,8,4,5) [7] false (by decide +kernel)
    change Clause.Holds (areaVars W) [(CoordinateRelation34.rel.index facts true).getD []] at hr
    have hel : (CoordinateRelation34.rel.index facts true).getD [] = (CoordinateRelation34.rel.terms.index facts).getD [] := by decide +kernel
    rw [hel] at hr
    have hrel := nonneg_of_index_clause (p := CoordinateRelation34.rel.terms) hs (by decide +kernel) hr
    unfold factor34
    norm_num [CoordinateRelation34.rel,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]
  · have he := hb (⟨23, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,3) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,3)) at he
    rw [← hsg] at he
    unfold factor35
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨48, true, (289597/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,8) false hs (by decide) (by decide +kernel)
    change (((289597/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,8)) at he
    rw [← hsg] at he
    unfold factor36
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨19, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,9)) at he
    rw [← hsg] at he
    unfold factor37
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨345, true, (279/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,5) true hs (by decide) (by decide +kernel)
    change (((279/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,5)) at he
    rw [← hsg] at he
    unfold factor38
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨147, true, (65323/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,7) true hs (by decide) (by decide +kernel)
    change (((65323/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,7)) at he
    rw [← hsg] at he
    unfold factor39
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨67, true, (2617/25000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,6,7) false hs (by decide) (by decide +kernel)
    change (((2617/25000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,6,7)) at he
    rw [← hsg] at he
    unfold factor40
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]

def terminalBox : Box := [((226101/1000000),(5703/25000)), ((433341/1000000),(34773/62500)), ((656263/1000000),(764651/1000000)), ((12647/20000),(209633/250000)), ((740987/1000000),(745241/1000000)), ((727567/1000000),(169041/200000)), ((150217/1000000),(151769/1000000)), ((253443/500000),(254249/500000)), ((315053/500000),(844971/1000000)), ((186007/500000),(650901/1000000)), ((95111/100000),1), ((119323/500000),(63863/125000)), ((144447/1000000),(322701/1000000)), ((905163/1000000),1)]

def box0 : Box := [((31/251),(48971/125000)), ((370523/1000000),(31657/55000)), ((16829/31250),(220/251)), ((23343/55000),(220/251)), ((536549/1000000),(220/251)), ((76029/125000),(220/251)), ((31/251),(208637/500000)), ((88279/250000),(161721/250000)), ((185731/500000),(220/251)), ((171007/1000000),(732729/1000000)), ((702049/1000000),1), ((45951/250000),(34597/62500)), ((31/251),(463451/1000000)), ((732679/1000000),1)]
def cutGroup0 : List Cut := [⟨0,1,true,(65019/500000)⟩, ⟨1,0,false,(48971/125000)⟩, ⟨1,1,true,(370523/1000000)⟩, ⟨1,5,true,(76029/125000)⟩, ⟨2,4,true,(536549/1000000)⟩, ⟨2,12,false,(463451/1000000)⟩, ⟨3,2,true,(16829/31250)⟩, ⟨3,11,true,(45951/250000)⟩]
theorem cutCheck0 : refineBox coordinateFactors BoundsRpmppm.Stage1.terminalBox cutGroup0 = some box0 := by
  decide +kernel

def box1 : Box := [((31/251),(48971/125000)), ((370523/1000000),(31657/55000)), ((16829/31250),(865741/1000000)), ((478463/1000000),(220/251)), ((536549/1000000),(209633/250000)), ((76029/125000),(173987/200000)), ((31/251),(208637/500000)), ((88279/250000),(161721/250000)), ((185731/500000),(220/251)), ((171007/1000000),(732729/1000000)), ((422703/500000),1), ((45951/250000),(55213/100000)), ((31/251),(463451/1000000)), ((388421/500000),1)]
def cutGroup1 : List Cut := [⟨4,2,false,(865741/1000000)⟩, ⟨4,10,true,(185351/250000)⟩, ⟨5,10,true,(422703/500000)⟩, ⟨6,4,false,(209633/250000)⟩, ⟨7,5,false,(173987/200000)⟩, ⟨7,13,true,(388421/500000)⟩, ⟨8,3,true,(478463/1000000)⟩, ⟨8,11,false,(55213/100000)⟩]
theorem cutCheck1 : refineBox coordinateFactors box0 cutGroup1 = some box1 := by
  decide +kernel

def box2 : Box := [((31/251),(48971/125000)), ((370523/1000000),(31657/55000)), ((16829/31250),(865741/1000000)), ((478463/1000000),(220/251)), ((536549/1000000),(209633/250000)), ((76029/125000),(173987/200000)), ((124593/1000000),(193299/500000)), ((88279/250000),(61639/100000)), ((473619/1000000),(865741/1000000)), ((300621/1000000),(732729/1000000)), ((422703/500000),1), ((45951/250000),(55213/100000)), ((31/251),(463451/1000000)), ((388421/500000),1)]
def cutGroup2 : List Cut := [⟨9,6,true,(124593/1000000)⟩, ⟨10,6,false,(193299/500000)⟩, ⟨10,7,false,(61639/100000)⟩, ⟨11,9,true,(1271/6250)⟩, ⟨12,8,false,(865741/1000000)⟩, ⟨13,8,true,(473619/1000000)⟩, ⟨14,9,true,(255661/1000000)⟩, ⟨15,9,true,(300621/1000000)⟩]
theorem cutCheck2 : refineBox coordinateFactors box1 cutGroup2 = some box2 := by
  decide +kernel

def box3 : Box := [((31/251),(48971/125000)), ((411719/1000000),(31657/55000)), ((16829/31250),(865741/1000000)), ((478463/1000000),(220/251)), ((536549/1000000),(209633/250000)), ((341589/500000),(173987/200000)), ((33059/250000),(365433/1000000)), ((364647/1000000),(61639/100000)), ((513433/1000000),(865741/1000000)), ((300621/1000000),(44901/62500)), ((422703/500000),1), ((45951/250000),(55213/100000)), ((31/251),(463451/1000000)), ((388421/500000),1)]
def cutGroup3 : List Cut := [⟨16,9,false,(181077/250000)⟩, ⟨17,6,false,(365433/1000000)⟩, ⟨17,7,true,(364647/1000000)⟩, ⟨18,9,false,(44901/62500)⟩, ⟨19,6,true,(33059/250000)⟩, ⟨20,8,true,(513433/1000000)⟩, ⟨21,1,true,(411719/1000000)⟩, ⟨21,5,true,(341589/500000)⟩]
theorem cutCheck3 : refineBox coordinateFactors box2 cutGroup3 = some box3 := by
  decide +kernel

def box4 : Box := [((31/251),(380299/1000000)), ((411719/1000000),(286191/500000)), ((16829/31250),(865741/1000000)), ((12647/20000),(173987/200000)), ((536549/1000000),(209633/250000)), ((341589/500000),(173987/200000)), ((33059/250000),(113707/500000)), ((364647/1000000),(254249/500000)), ((315053/500000),(865741/1000000)), ((300621/1000000),(44901/62500)), ((867361/1000000),1), ((45951/250000),(55213/100000)), ((31/251),(463451/1000000)), ((388421/500000),1)]
def cutGroup4 : List Cut := [⟨21,6,false,(113707/500000)⟩, ⟨21,7,false,(254249/500000)⟩, ⟨22,8,true,(315053/500000)⟩, ⟨23,0,false,(380299/1000000)⟩, ⟨24,3,false,(173987/200000)⟩, ⟨25,1,false,(286191/500000)⟩, ⟨25,3,true,(12647/20000)⟩, ⟨26,10,true,(867361/1000000)⟩]
theorem cutCheck4 : refineBox coordinateFactors box3 cutGroup4 = some box4 := by
  decide +kernel

def box5 : Box := [((40967/200000),(380299/1000000)), ((411719/1000000),(286191/500000)), ((656263/1000000),(215043/250000)), ((12647/20000),(209633/250000)), ((12647/20000),(209633/250000)), ((341589/500000),(173987/200000)), ((33059/250000),(113707/500000)), ((364647/1000000),(254249/500000)), ((315053/500000),(865741/1000000)), ((300621/1000000),(44901/62500)), ((867361/1000000),1), ((40967/200000),(55213/100000)), ((34957/250000),(463451/1000000)), ((211/250),1)]
def cutGroup5 : List Cut := [⟨27,13,true,(211/250)⟩, ⟨28,0,true,(40967/200000)⟩, ⟨28,2,true,(656263/1000000)⟩, ⟨29,11,true,(40967/200000)⟩, ⟨30,2,false,(215043/250000)⟩, ⟨31,12,true,(34957/250000)⟩, ⟨32,3,false,(209633/250000)⟩, ⟨32,4,true,(12647/20000)⟩]
theorem cutCheck5 : refineBox coordinateFactors box4 cutGroup5 = some box5 := by
  decide +kernel

def box6 : Box := [((226101/1000000),(368469/1000000)), ((433341/1000000),(34773/62500)), ((656263/1000000),(823039/1000000)), ((12647/20000),(209633/250000)), ((12647/20000),(790501/1000000)), ((727567/1000000),(173987/200000)), ((33059/250000),(113707/500000)), ((364647/1000000),(254249/500000)), ((315053/500000),(865741/1000000)), ((300621/1000000),(44901/62500)), ((867361/1000000),1), ((40967/200000),(109787/200000)), ((34957/250000),(463451/1000000)), ((211/250),1)]
def cutGroup6 : List Cut := [⟨33,1,false,(34773/62500)⟩, ⟨34,2,false,(823039/1000000)⟩, ⟨34,4,false,(790501/1000000)⟩, ⟨35,0,true,(226101/1000000)⟩, ⟨1,0,false,(368469/1000000)⟩, ⟨1,1,true,(433341/1000000)⟩, ⟨1,5,true,(727567/1000000)⟩, ⟨36,11,false,(109787/200000)⟩]
theorem cutCheck6 : refineBox coordinateFactors box5 cutGroup6 = some box6 := by
  decide +kernel

def box7 : Box := [((226101/1000000),(368469/1000000)), ((433341/1000000),(34773/62500)), ((656263/1000000),(764651/1000000)), ((12647/20000),(209633/250000)), ((12647/20000),(745241/1000000)), ((727567/1000000),(169041/200000)), ((33059/250000),(113707/500000)), ((364647/1000000),(254249/500000)), ((315053/500000),(865741/1000000)), ((300621/1000000),(44901/62500)), ((95111/100000),1), ((119323/500000),(109787/200000)), ((144447/1000000),(322701/1000000)), ((211/250),1)]
def cutGroup7 : List Cut := [⟨2,12,false,(322701/1000000)⟩, ⟨37,12,true,(144447/1000000)⟩, ⟨3,11,true,(119323/500000)⟩, ⟨5,2,false,(764651/1000000)⟩, ⟨5,10,true,(95111/100000)⟩, ⟨38,4,false,(758639/1000000)⟩, ⟨6,4,false,(745241/1000000)⟩, ⟨7,5,false,(169041/200000)⟩]
theorem cutCheck7 : refineBox coordinateFactors box6 cutGroup7 = some box7 := by
  decide +kernel

def box8 : Box := [((226101/1000000),(368469/1000000)), ((433341/1000000),(34773/62500)), ((656263/1000000),(764651/1000000)), ((12647/20000),(209633/250000)), ((12647/20000),(745241/1000000)), ((727567/1000000),(169041/200000)), ((150217/1000000),(113707/500000)), ((369809/1000000),(254249/500000)), ((315053/500000),(844971/1000000)), ((168801/500000),(142071/200000)), ((95111/100000),1), ((119323/500000),(63863/125000)), ((144447/1000000),(322701/1000000)), ((905163/1000000),1)]
def cutGroup8 : List Cut := [⟨7,13,true,(905163/1000000)⟩, ⟨8,11,false,(63863/125000)⟩, ⟨9,6,true,(150217/1000000)⟩, ⟨11,9,true,(303969/1000000)⟩, ⟨12,8,false,(844971/1000000)⟩, ⟨39,9,false,(142071/200000)⟩, ⟨14,9,true,(168801/500000)⟩, ⟨40,7,true,(369809/1000000)⟩]
theorem cutCheck8 : refineBox coordinateFactors box7 cutGroup8 = some box8 := by
  decide +kernel

def cutGroup9 : List Cut := [⟨15,9,true,(186007/500000)⟩, ⟨16,9,false,(331321/500000)⟩, ⟨17,0,false,(5703/25000)⟩, ⟨17,4,true,(740987/1000000)⟩, ⟨17,6,false,(151769/1000000)⟩, ⟨17,7,true,(253443/500000)⟩, ⟨18,9,false,(650901/1000000)⟩]
theorem cutCheck9 : refineBox coordinateFactors box8 cutGroup9 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : MixedPlacement a h b c e f X) (hbox : BoundsRpmppm.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state48, e.Holds (areaVars W)) :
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
  exact hbox

theorem coordinate_false (p : MixedPlacement a h b c e f X) (hbox : BoundsRpmppm.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state48, e.Holds (areaVars W)) : False := by
  have hf := coordinateFactors_hold p hs hb
  have hbox := coordinate_bounds p hbox hs hb
  exact factor19.false_of_corners (by decide +kernel) terminalBox.lower terminalBox.upper
    (coords a h b c e f X) (fun i _ => hbox i)
    (hf factor19 (by simp [coordinateFactors])) (by decide +kernel)

theorem excluded (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 7 3)
    (hbox : BoundsRpmppm.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hAFP : OrientHolds true (Bracket.eval W (0,5,6)))
    (hAEQ : OrientHolds false (Bracket.eval W (0,4,7)))
    (hAPS : OrientHolds true (Bracket.eval W (0,6,9)))
    (hBEQ : OrientHolds true (Bracket.eval W (2,4,7)))
    (hBFQ : OrientHolds false (Bracket.eval W (2,5,7)))
    (hBHP : OrientHolds true (Bracket.eval W (2,1,6)))
    (hCFQ : OrientHolds false (Bracket.eval W (3,5,7)))
    (hFQR : OrientHolds true (Bracket.eval W (5,7,8))) : False := by
  have hs := signs_hold p hc hbox hAFP hAEQ hAPS hBEQ hBFQ hBHP hCFQ hFQR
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
  have hstate42 := replayWithCorners_sound hs hx hr hstate41 checked42
  have hkept43 := retain_endpoints hstate42 retainChecked43
  have hstate43 := replayWithCorners_sound hs hx hr hkept43 checked43
  have hstate44 := replayWithCorners_sound hs hx hr hstate43 checked44
  have hstate45 := replayWithCorners_sound hs hx hr hstate44 checked45
  have hkept46 := retain_endpoints hstate45 retainChecked46
  have hstate46 := replayWithCorners_sound hs hx hr hkept46 checked46
  have hstate47 := replayWithCorners_sound hs hx hr hstate46 checked47
  have hkept48 := retain_endpoints hstate47 retainChecked48
  have hstate48 := replayWithCorners_sound hs hx hr hkept48 checked48
  exact coordinate_false p hbox hs hstate48


end Stage0

theorem excluded (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 7 3)
    (hAFP : OrientHolds true (Bracket.eval W (0,5,6)))
    (hAEQ : OrientHolds false (Bracket.eval W (0,4,7)))
    (hAPS : OrientHolds true (Bracket.eval W (0,6,9)))
    (hBEQ : OrientHolds true (Bracket.eval W (2,4,7)))
    (hBFQ : OrientHolds false (Bracket.eval W (2,5,7)))
    (hBHP : OrientHolds true (Bracket.eval W (2,1,6)))
    (hCFQ : OrientHolds false (Bracket.eval W (3,5,7)))
    (hFQR : OrientHolds true (Bracket.eval W (5,7,8))) : False := by
  have hbox := BoundsRpmppm.bounds_hold p hc  hAFP hAEQ hAPS hBEQ hBFQ
  exact Stage0.excluded p hc hbox hAFP hAEQ hAPS hBEQ hBFQ hBHP hCFQ hFQR

end Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.RE_HA.Rpmppmpmp
