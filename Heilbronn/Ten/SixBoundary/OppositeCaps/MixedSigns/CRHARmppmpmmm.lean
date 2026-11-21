module

public import Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.CRHA
public import Heilbronn.Ten.SixBoundary.OppositeCaps.SignGeometry
public import Heilbronn.Ten.SixBoundary.OppositeCaps.ExtremeSigns
public import Heilbronn.Ten.SixBoundary.OppositeCaps.LineOrder
public import Heilbronn.Ten.SixBoundary.OppositeCaps.ScalarModel
public import Heilbronn.Ten.SixBoundary.OppositeCaps.SpreadFactors
public import Heilbronn.Ten.SixBoundary.OppositeCaps.Separation
public import Heilbronn.Ten.SixBoundary.OppositeCaps.CaseTree
public import Heilbronn.Ten.OneCorner.CentralPairThreeCaps.PhysicalTerminal
public import Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.CRHABoundsRmppmp

/-! The scalar contradiction of the HA/CR route Rmppmpmmm. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.CR_HA.Rmppmpmmm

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

open MixedSigns.CR_HA (base)

namespace Stage0

def facts : List SFact := [Bracket.fact (6,9,0) true, Bracket.fact (7,9,2) true, Bracket.fact (6,8,0) false, Bracket.fact (5,7,2) false, Bracket.fact (4,6,1) false, Bracket.fact (6,8,9) true, Bracket.fact (3,6,9) false, Bracket.fact (7,9,8) false, Bracket.fact (5,7,8) true, Bracket.fact (7,0,4) false, Bracket.fact (2,6,4) false, Bracket.fact (5,6,8) true, Bracket.fact (4,7,9) false, Bracket.fact (4,6,9) false, Bracket.fact (4,1,7) true, Bracket.fact (3,5,6) true, Bracket.fact (2,6,8) false, Bracket.fact (2,1,7) false, Bracket.fact (0,7,9) true, Bracket.fact (0,5,7) false, Bracket.fact (0,5,6) false, Bracket.fact (0,4,6) true, Bracket.fact (0,7,8) true, Bracket.fact (2,4,7) false, Bracket.fact (2,5,6) true, Bracket.fact (2,1,6) false, Bracket.fact (2,6,9) false, Bracket.fact (2,7,8) false] ++ base

theorem signs_hold (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 7 2)
    (hbox : BoundsRmppmp.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAEP : OrientHolds true (Bracket.eval W (0,4,6)))
    (hAQR : OrientHolds true (Bracket.eval W (0,7,8)))
    (hBEQ : OrientHolds false (Bracket.eval W (2,4,7)))
    (hBFP : OrientHolds true (Bracket.eval W (2,5,6)))
    (hBHP : OrientHolds false (Bracket.eval W (2,1,6)))
    (hBPS : OrientHolds false (Bracket.eval W (2,6,9)))
    (hBQR : OrientHolds false (Bracket.eval W (2,7,8))) : AllHold (SFact.Holds W) facts := by
  have hP := p.lower_in_radial_octagon
  have hQ := p.upper_in_radial_octagon
  let tb0 := Bracket.fact (0,5,6) false :: Bracket.fact (0,4,6) true :: Bracket.fact (0,7,8) true :: Bracket.fact (2,4,7) false :: Bracket.fact (2,5,6) true :: Bracket.fact (2,1,6) false :: Bracket.fact (2,6,9) false :: Bracket.fact (2,7,8) false :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) false hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,6) true hAEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,7,8) true hAQR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,4,7) false hBEQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,5,6) true hBFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,1,6) false hBHP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,6,9) false hBPS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,7,8) false hBQR, base_holds p hc⟩⟩⟩⟩⟩⟩⟩⟩
  have hf0 : SFact.Holds W (Bracket.fact (0,5,7) false) := by
    apply Bracket.fact_intro (0,5,7) false
    have hl := p.domain.abs_clearance (a := 0) (b := 5) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmppmp.Stage1.terminalBox 0 5 7 true
            [(1,[4, 9]), (-1,[0, 4]), (-1,[8]), (1,[0, 8])] ((25027101/787512500))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb1 := (Bracket.fact (0,5,7) false) :: tb0
  have ht1 : AllHold (SFact.Holds W) tb1 :=
    List.forall_mem_cons.mpr ⟨hf0,ht0⟩
  have hf1 : SFact.Holds W (Bracket.fact (0,7,9) true) := by
    apply Bracket.fact_intro (0,7,9) true
    have hl := p.domain.abs_clearance (a := 0) (b := 7) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmppmp.Stage1.terminalBox 0 7 9 false
            [(-1,[8, 13]), (1,[0, 8]), (1,[9, 12]), (-1,[0, 12])] ((852292258657/43140625000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb2 := (Bracket.fact (0,7,9) true) :: tb1
  have ht2 : AllHold (SFact.Holds W) tb2 :=
    List.forall_mem_cons.mpr ⟨hf1,ht1⟩
  have hf2 : SFact.Holds W (Bracket.fact (2,1,7) false) := by
    apply Bracket.fact_intro (2,1,7) false
    have hl := p.domain.abs_clearance (a := 2) (b := 1) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmppmp.Stage1.terminalBox 2 1 7 true
            [(-1,[1, 9]), (-1,[5, 8]), (1,[1, 5])] ((6179221/251000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb3 := (Bracket.fact (2,1,7) false) :: tb2
  have ht3 : AllHold (SFact.Holds W) tb3 :=
    List.forall_mem_cons.mpr ⟨hf2,ht2⟩
  have hf3 : SFact.Holds W (Bracket.fact (2,6,8) false) := by
    apply Bracket.fact_intro (2,6,8) false
    have hl := p.domain.abs_clearance (a := 2) (b := 6) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmppmp.Stage1.terminalBox 2 6 8 true
            [(1,[6, 11]), (-1,[1, 11]), (-1,[7, 10]), (1,[1, 7])] ((178264973089059/2761000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb4 := (Bracket.fact (2,6,8) false) :: tb3
  have ht4 : AllHold (SFact.Holds W) tb4 :=
    List.forall_mem_cons.mpr ⟨hf3,ht3⟩
  have hf4 : SFact.Holds W (Bracket.fact (3,5,6) true) := by
    apply Bracket.fact_intro (3,5,6) true
    have hl := p.domain.abs_clearance (a := 3) (b := 5) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmppmp.Stage1.terminalBox 3 5 6 false
            [(-1,[4, 7]), (1,[2, 7]), (1,[6]), (-1,[2])] ((-519/20000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb5 := (Bracket.fact (3,5,6) true) :: tb4
  have ht5 : AllHold (SFact.Holds W) tb5 :=
    List.forall_mem_cons.mpr ⟨hf4,ht4⟩
  have hf5 : SFact.Holds W (Bracket.fact (4,1,7) true) := by
    apply Bracket.fact_intro (4,1,7) true
    have hl := p.domain.abs_clearance (a := 4) (b := 1) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmppmp.Stage1.terminalBox 4 1 7 false
            [(1,[9]), (1,[5, 8]), (-1,[5]), (-1,[3, 8])] ((6061/1000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb6 := (Bracket.fact (4,1,7) true) :: tb5
  have ht6 : AllHold (SFact.Holds W) tb6 :=
    List.forall_mem_cons.mpr ⟨hf5,ht5⟩
  have hf6 : SFact.Holds W (Bracket.fact (4,6,9) false) := by
    apply Bracket.fact_intro (4,6,9) false
    have hl := p.domain.abs_clearance (a := 4) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmppmp.Stage1.terminalBox 4 6 9 true
            [(1,[6, 13]), (-1,[3, 6]), (-1,[13]), (-1,[7, 12]), (1,[7]), (1,[3, 12])] ((48033763667303/866263750000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb7 := (Bracket.fact (4,6,9) false) :: tb6
  have ht7 : AllHold (SFact.Holds W) tb7 :=
    List.forall_mem_cons.mpr ⟨hf6,ht6⟩
  have hf7 : SFact.Holds W (Bracket.fact (4,7,9) false) := by
    apply Bracket.fact_intro (4,7,9) false
    have hl := p.domain.abs_clearance (a := 4) (b := 7) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmppmp.Stage1.terminalBox 4 7 9 true
            [(1,[8, 13]), (-1,[3, 8]), (-1,[13]), (-1,[9, 12]), (1,[9]), (1,[3, 12])] ((-2667413985241/125500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb8 := (Bracket.fact (4,7,9) false) :: tb7
  have ht8 : AllHold (SFact.Holds W) tb8 :=
    List.forall_mem_cons.mpr ⟨hf7,ht7⟩
  have hf8 : SFact.Holds W (Bracket.fact (5,6,8) true) := by
    apply Bracket.fact_intro (5,6,8) true
    have hl := p.domain.abs_clearance (a := 5) (b := 6) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmppmp.Stage1.terminalBox 5 6 8 false
            [(-1,[6, 11]), (1,[6]), (1,[4, 11]), (1,[7, 10]), (-1,[4, 7]), (-1,[10])] ((-83618832089059/2761000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb9 := (Bracket.fact (5,6,8) true) :: tb8
  have ht9 : AllHold (SFact.Holds W) tb9 :=
    List.forall_mem_cons.mpr ⟨hf8,ht8⟩
  let tb17 := (Bracket.fact (5,7,2) false) :: (Bracket.fact (4,6,1) false) :: (Bracket.fact (6,8,9) true) :: (Bracket.fact (3,6,9) false) :: (Bracket.fact (7,9,8) false) :: (Bracket.fact (5,7,8) true) :: (Bracket.fact (7,0,4) false) :: (Bracket.fact (2,6,4) false) :: tb9
  have ht17 : AllHold (SFact.Holds W) tb17 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨4, .hull 5, .central false, .hull 4, false, false⟩, ⟨4, .central true, .hull 4, .hull 5, false, false⟩, ⟨3, .central true, .hull 2, .hull 5, false, true⟩, ⟨3, .central true, .hull 3, .hull 5, false, false⟩, ⟨6, .hull 4, .central false, .hull 3, false, false⟩, ⟨6, .hull 5, .central false, .hull 3, false, true⟩, ⟨7, .hull 5, .central false, .hull 3, false, false⟩, ⟨1, .hull 4, .central true, .hull 3, false, false⟩]) ht9 (by rfl)
  let tb20 := (Bracket.fact (6,9,0) true) :: (Bracket.fact (7,9,2) true) :: (Bracket.fact (6,8,0) false) :: tb17
  have ht20 : AllHold (SFact.Holds W) tb20 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨0, .central false, .hull 3, .hull 4, false, false⟩, ⟨1, .hull 5, .central true, .hull 3, false, true⟩, ⟨0, .hull 6, .central false, .hull 5, false, true⟩]) ht17 (by rfl)
  exact ht20

def seeds : List Endpoint := [⟨148, false, (189/251)⟩, ⟨145, false, (470329/1000000)⟩, ⟨139, false, (69/100)⟩, ⟨138, false, (69/100)⟩, ⟨358, false, (470329/1000000)⟩, ⟨134, false, (220/251)⟩, ⟨128, false, (2908323117/3465055000)⟩, ⟨258, false, (52059629949/63001000000)⟩, ⟨125, false, (52059629949/63001000000)⟩, ⟨124, false, (220/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨234, false, (41580/63001)⟩, ⟨18, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (166001407571509/251000000000000)⟩, ⟨38, false, (142902349/251000000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (52484861599/63001000000)⟩, ⟨28, false, (6036568701599/11000000000000)⟩, ⟨25, false, (171572834129159/251000000000000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (3397296138403/13805000000000)⟩, ⟨478, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨378, true, (93/1000)⟩, ⟨368, true, (279/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨138, true, (279/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (529671/1000000)⟩, ⟨345, true, (31/251)⟩, ⟨278, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (279/1000)⟩, ⟨128, true, (347/500)⟩, ⟨127, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨125, true, (84998592428491/251000000000000)⟩, ⟨248, true, (279/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (529671/1000000)⟩, ⟨245, true, (10941370051/63001000000)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨234, true, (279/1000)⟩, ⟨78, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (279/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨45, true, (279/1000)⟩, ⟨38, true, (279/1000)⟩, ⟨37, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨34, true, (84998592428491/251000000000000)⟩, ⟨28, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : MixedPlacement a h b c e f X) (hbox : BoundsRmppmp.Stage1.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (4,1,8) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmppmp.Stage1.terminalBox 4 1 8 true
              [(-1,[11]), (-1,[5, 10]), (1,[5]), (1,[3, 10])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,5,1) true (470329/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmppmp.Stage1.terminalBox 4 5 1 true
              [(1,[4, 5]), (-1,[3, 4]), (-1,[5]), (1,[])] ((470329/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,1,9) false (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.2.2.2.2.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cap_seed hs (3,1,8) false (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.2.2.2.2.2.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cap_seed hs (3,5,8) false (470329/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmppmp.Stage1.terminalBox 3 5 8 false
              [(-1,[4, 11]), (1,[2, 11]), (1,[10]), (-1,[2])] ((470329/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,1) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmppmp.Stage1.terminalBox 3 4 1 true
              [(1,[5]), (-1,[2, 5]), (1,[2, 3])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,1,8) false (2908323117/3465055000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmppmp.Stage1.terminalBox 2 1 8 false
              [(1,[1, 11]), (1,[5, 10]), (-1,[1, 5])] ((2908323117/3465055000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,8) false (52059629949/63001000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmppmp.Stage1.terminalBox 2 5 8 false
              [(-1,[4, 11]), (1,[1, 11]), (1,[10]), (-1,[1])] ((52059629949/63001000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,1) true (52059629949/63001000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmppmp.Stage1.terminalBox 2 5 1 true
              [(1,[4, 5]), (-1,[1, 5]), (1,[1])] ((52059629949/63001000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,1) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmppmp.Stage1.terminalBox 2 4 1 true
              [(1,[5]), (-1,[1, 5]), (1,[1, 3])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,1) true (41580/63001) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmppmp.Stage1.terminalBox 2 3 1 true
              [(1,[2, 5]), (-1,[1, 5])] ((41580/63001))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,4) true (41580/63001) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmppmp.Stage1.terminalBox 2 3 4 true
              [(1,[2, 3]), (-1,[1, 3])] ((41580/63001))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,1,8) false (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmppmp.Stage1.terminalBox 0 1 8 false
              [(1,[5, 10]), (-1,[0, 10])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,1) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmppmp.Stage1.terminalBox 0 4 1 true
              [(1,[5]), (-1,[0])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,5) true (166001407571509/251000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmppmp.Stage1.terminalBox 0 4 5 true
              [(1,[]), (-1,[0]), (-1,[3, 4]), (1,[0, 4])] ((166001407571509/251000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,8) true (142902349/251000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmppmp.Stage1.terminalBox 0 3 8 true
              [(1,[2, 11]), (-1,[0, 2]), (1,[0, 10])] ((142902349/251000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,1) true (41580/63001) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmppmp.Stage1.terminalBox 0 3 1 true
              [(1,[2, 5]), (-1,[0, 2])] ((41580/63001))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,5) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmppmp.Stage1.terminalBox 0 3 5 true
              [(1,[2]), (-1,[0, 2]), (1,[0, 4])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,4) true (52484861599/63001000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmppmp.Stage1.terminalBox 0 3 4 true
              [(1,[2, 3]), (-1,[0, 2]), (1,[0])] ((52484861599/63001000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,8) true (6036568701599/11000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmppmp.Stage1.terminalBox 0 2 8 true
              [(1,[1, 11]), (-1,[0, 1]), (1,[0, 10])] ((6036568701599/11000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,5) true (171572834129159/251000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmppmp.Stage1.terminalBox 0 2 5 true
              [(1,[1]), (-1,[0, 1]), (1,[0, 4])] ((171572834129159/251000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cost_seed p.domain hs (1,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (5,1,8) true (3397296138403/13805000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmppmp.Stage1.terminalBox 5 1 8 false
              [(1,[4, 11]), (1,[5, 10]), (-1,[4, 5]), (-1,[10])] ((-3397296138403/13805000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (4,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (4,5,1) true (31/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmppmp.Stage1.terminalBox 4 5 1 false
              [(-1,[4, 5]), (1,[3, 4]), (1,[5]), (-1,[])] ((-31/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,5,1) true (529671/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmppmp.Stage1.terminalBox 3 5 1 false
              [(-1,[4, 5]), (1,[2, 5]), (-1,[2])] ((-529671/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,4,1) true (529671/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmppmp.Stage1.terminalBox 3 4 1 false
              [(-1,[5]), (1,[2, 5]), (-1,[2, 3])] ((-529671/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,4,5) true (31/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmppmp.Stage1.terminalBox 3 4 5 false
              [(-1,[]), (1,[2]), (1,[3, 4]), (-1,[2, 3])] ((-31/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,9) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,8) false [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,7) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,5,1) true (84998592428491/251000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmppmp.Stage1.terminalBox 2 5 1 false
              [(-1,[4, 5]), (1,[1, 5]), (-1,[1])] ((-84998592428491/251000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,4,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,4,1) true (529671/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmppmp.Stage1.terminalBox 2 4 1 false
              [(-1,[5]), (1,[1, 5]), (-1,[1, 3])] ((-529671/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (2,4,5) true (10941370051/63001000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmppmp.Stage1.terminalBox 2 4 5 false
              [(-1,[]), (1,[1]), (1,[3, 4]), (-1,[1, 3])] ((-10941370051/63001000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,1) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,7) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,5) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,1) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,3,5) true (529671/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmppmp.Stage1.terminalBox 0 3 5 false
              [(-1,[2]), (1,[0, 2]), (-1,[0, 4])] ((-529671/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,3,4) true (84998592428491/251000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmppmp.Stage1.terminalBox 0 3 4 false
              [(-1,[2, 3]), (1,[0, 2]), (-1,[0])] ((-84998592428491/251000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def rel : Relation := Relation.fan (2,1,8) 7
def clause : Clause := [[(1,[128]), (-1,[127]), (-1,[178]), (-1,[278])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C0

namespace C1
def rel : Relation := Relation.plucker ⟨0,3,4,5,6⟩
def clause : Clause := [[(-1,[34, 56]), (-1,[35, 46]), (1,[36, 45])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.plucker ⟨3,0,4,5,8⟩
def clause : Clause := [[(1,[34, 358]), (-1,[35, 348]), (-1,[38, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.plucker ⟨3,5,1,6,8⟩
def clause : Clause := [[(-1,[135, 368]), (1,[356, 138]), (-1,[358, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨5,3,4,1,9⟩
def clause : Clause := [[(-1,[345, 159]), (-1,[135, 459]), (1,[359, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨1,2,3,4,6⟩
def clause : Clause := [[(1,[123, 146]), (-1,[124, 136]), (-1,[126, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨1,2,3,5,6⟩
def clause : Clause := [[(1,[123, 156]), (-1,[125, 136]), (-1,[126, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨1,2,3,6,8⟩
def clause : Clause := [[(1,[123, 168]), (-1,[126, 138]), (-1,[128, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨7,0,2,1,8⟩
def clause : Clause := [[(1,[27, 178]), (-1,[17, 278]), (-1,[78, 127])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨8,2,4,5,1⟩
def clause : Clause := [[(-1,[248, 158]), (1,[258, 148]), (-1,[128, 458])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.six 0 6 2 4 1 8
def clause : Clause := [[(1,[124, 68]), (-1,[148, 26]), (-1,[128, 46]), (-1,[248, 16])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.six 0 7 2 4 1 8
def clause : Clause := [[(-1,[124, 78]), (-1,[148, 27]), (1,[128, 47]), (-1,[248, 17])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.six 0 8 2 3 1 6
def clause : Clause := [[(-1,[123, 68]), (-1,[136, 28]), (-1,[126, 38]), (1,[236, 18])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.six 2 6 3 5 1 9
def clause : Clause := [[(-1,[135, 269]), (-1,[159, 236]), (1,[139, 256]), (-1,[359, 126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.six 2 7 3 4 5 1
def clause : Clause := [[(-1,[345, 127]), (-1,[145, 237]), (-1,[135, 247]), (1,[134, 257])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.six 3 1 0 2 7 8
def clause : Clause := [[(1,[27, 138]), (-1,[278, 13]), (-1,[78, 123]), (-1,[28, 137])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.six 3 1 0 4 5 6
def clause : Clause := [[(-1,[45, 136]), (1,[456, 13]), (-1,[56, 134]), (-1,[46, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.six 5 6 2 4 1 8
def clause : Clause := [[(1,[124, 568]), (-1,[148, 256]), (-1,[128, 456]), (-1,[248, 156])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.six 7 8 0 3 4 5
def clause : Clause := [[(1,[34, 578]), (-1,[345, 78]), (-1,[45, 378]), (-1,[35, 478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.affine (0,2,7,8)
def clause : Clause := [[(-1,[27]), (-1,[78]), (1,[28]), (-1,[278])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.affine (0,3,4,7)
def clause : Clause := [[(1,[34]), (-1,[47]), (-1,[37]), (-1,[347])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.affine (0,4,5,6)
def clause : Clause := [[(1,[45]), (-1,[56]), (-1,[46]), (-1,[456])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.affine (0,5,6,8)
def clause : Clause := [[(-1,[56]), (-1,[68]), (1,[58]), (-1,[568])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.affine (0,1,6,8)
def clause : Clause := [[(-1,[16]), (-1,[68]), (1,[18]), (-1,[168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.affine (2,3,1,6)
def clause : Clause := [[(1,[123]), (-1,[126]), (-1,[236]), (-1,[136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.affine (2,5,7,8)
def clause : Clause := [[(-1,[257]), (-1,[278]), (1,[258]), (-1,[578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def terms : SignedPoly := earSupportTerms (5,4,3,2,0) false (1399489/1000000)
def clause : Clause := [(terms.index facts).getD []]
end C26

namespace C27
def terms : SignedPoly := [((-10137/20000),[]), (1,[(2,8,1)]), (-1,[(8,6,7)]), (-1,[(1,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C27

namespace C28
def rel : Relation := Relation.fan (0,2,8) 7
def clause : Clause := [[(1,[28]), (-1,[27]), (-1,[278]), (-1,[78])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.fan (0,3,1) 6
def clause : Clause := [[(1,[13]), (-1,[36]), (-1,[136]), (-1,[16])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.fan (0,1,7) 6
def clause : Clause := [[(1,[17]), (-1,[16]), (-1,[167]), (-1,[67])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.fan (2,3,1) 6
def clause : Clause := [[(1,[123]), (-1,[236]), (-1,[136]), (-1,[126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.fan (2,5,8) 7
def clause : Clause := [[(1,[258]), (-1,[257]), (-1,[578]), (-1,[278])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.fan (2,1,7) 6
def clause : Clause := [[(1,[127]), (-1,[126]), (-1,[167]), (-1,[267])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.fan (2,1,9) 6
def clause : Clause := [[(1,[129]), (-1,[126]), (-1,[169]), (-1,[269])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.plucker ⟨1,2,6,7,8⟩
def clause : Clause := [[(-1,[126, 178]), (1,[127, 168]), (-1,[128, 167])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.plucker ⟨8,0,2,5,7⟩
def clause : Clause := [[(1,[28, 578]), (-1,[58, 278]), (-1,[78, 258])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.six 2 8 0 3 1 7
def clause : Clause := [[(-1,[13, 278]), (-1,[137, 28]), (-1,[17, 238]), (1,[37, 128])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C37

namespace C38
def rel : Relation := Relation.six 2 8 3 5 1 6
def clause : Clause := [[(-1,[135, 268]), (-1,[156, 238]), (-1,[136, 258]), (1,[356, 128])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C38

namespace C39
def rel : Relation := Relation.six 3 1 2 4 5 7
def clause : Clause := [[(-1,[245, 137]), (-1,[457, 123]), (1,[257, 134]), (-1,[247, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C39

namespace C40
def terms : SignedPoly := earSupportTerms (5,4,8,3,0) false (20164/15625)
def clause : Clause := [(terms.index facts).getD []]
end C40

namespace C41
def rel : Relation := Relation.fan (3,6,8) 7
def clause : Clause := [[(1,[368]), (-1,[367]), (-1,[678]), (-1,[378])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C41

namespace C42
def rel : Relation := Relation.plucker ⟨1,2,4,5,9⟩
def clause : Clause := [[(-1,[124, 159]), (1,[125, 149]), (-1,[129, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C42

namespace C43
def rel : Relation := Relation.affine (0,3,7,8)
def clause : Clause := [[(-1,[37]), (-1,[78]), (1,[38]), (-1,[378])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C43

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause]
theorem clauses_hold (p : MixedPlacement a h b c e f X) (hbox : BoundsRmppmp.Stage1.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel false (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel true (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel true (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel true (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel true (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel false (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel false (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel true (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel false (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel true (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel false (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel false (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel false (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel true (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel false (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel false (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel false (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel true (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel true (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel false (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel true (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel true (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel true (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel true (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel true (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel true (by decide) (by decide +kernel)),
    ear_support_clause hs 5 4 3 2 0 false (351/1000) (66/125) (38/125) (1399489/1000000) (by decide +kernel) (by norm_num)
      (square_floor hs (5,4,3) false (351/1000) (31/251) (by decide) (by decide +kernel) (by norm_num) (floor_seed hs (5,4,3) false (31/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmppmp.Stage1.terminalBox 5 4 3 true
              [(-1,[]), (-1,[2, 3]), (1,[3, 4]), (1,[2])] ((-31/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh])))
      (square_floor hs (4,3,2) false (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (4,3,2) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (3,2,0) false (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (3,2,0) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]))) (by decide +kernel),
    signed_clause hs C27.terms (by
      have hS := p.triangle_spread (i := 1) (j := 3) (k := 7) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 2) (b := 8) (c := 1) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 2) (b := 8) (c := 1) (x := 7) hs (by decide +kernel)) (Or.inr ⟨Bracket.read_sound (b := (6,7,2)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,8)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,1)) (sg := true) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 8)|+|sarea (W 6) (W 7) (W 1)| ≤ sarea (W 2) (W 8) (W 1) at hS
      have hb : 0 < sarea (W 6) (W 7) (W 8) := Bracket.read_sound (b := (6,7,8)) (sg := true) hs (by decide +kernel)
      have hc : 0 < sarea (W 6) (W 7) (W 1) := Bracket.read_sound (b := (6,7,1)) (sg := true) hs (by decide +kernel)
      rw [abs_of_pos hb,abs_of_pos hc] at hS
      norm_num [C27.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 8) (W 6) (W 7),sarea_cycle (W 1) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel true (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel true (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel false (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel true (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel false (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel false (by decide) (by decide +kernel)),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel false (by decide) (by decide +kernel)),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel false (by decide) (by decide +kernel)),
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel true (by decide) (by decide +kernel)),
    (by rw [← C37.index_eq]; exact equation_clause hs C37.rel false (by decide) (by decide +kernel)),
    (by rw [← C38.index_eq]; exact equation_clause hs C38.rel false (by decide) (by decide +kernel)),
    (by rw [← C39.index_eq]; exact equation_clause hs C39.rel true (by decide) (by decide +kernel)),
    ear_support_clause hs 5 4 8 3 0 false (38/125) (38/125) (66/125) (20164/15625) (by decide +kernel) (by norm_num)
      (square_floor hs (5,4,8) false (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (5,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (4,8,3) false (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (4,8,3) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (8,3,0) false (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (8,3,0) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]))) (by decide +kernel),
    (by rw [← C41.index_eq]; exact equation_clause hs C41.rel false (by decide) (by decide +kernel)),
    (by rw [← C42.index_eq]; exact equation_clause hs C42.rel false (by decide) (by decide +kernel)),
    (by rw [← C43.index_eq]; exact equation_clause hs C43.rel false (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [6, 43, 39], ⟨178, false, (46733/100000)⟩⟩, ⟨.polynomial 1, [66, 59, 65, 60, 15], ⟨36, true, (122101/1000000)⟩⟩, ⟨.polynomial 2, [66, 37, 63, 40, 20], ⟨358, true, (100491/1000000)⟩⟩, ⟨.polynomial 3, [37, 32, 0, 36, 6], ⟨356, true, (45543/200000)⟩⟩, ⟨.polynomial 4, [42, 26, 38, 29, 5], ⟨359, true, (25831/200000)⟩⟩, ⟨.polynomial 5, [53, 38, 49, 42, 15], ⟨146, true, (149273/1000000)⟩⟩, ⟨.polynomial 6, [51, 39, 50, 40, 16], ⟨156, true, (61177/500000)⟩⟩, ⟨.polynomial 7, [51, 38, 49, 40, 17], ⟨168, true, (68553/500000)⟩⟩]
def state0 : List Endpoint := [⟨168, true, (68553/500000)⟩, ⟨156, true, (61177/500000)⟩, ⟨146, true, (149273/1000000)⟩, ⟨359, true, (25831/200000)⟩, ⟨356, true, (45543/200000)⟩, ⟨358, true, (100491/1000000)⟩, ⟨36, true, (122101/1000000)⟩, ⟨178, false, (46733/100000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [64, 47, 62, 51, 7], ⟨27, true, (111043/1000000)⟩⟩, ⟨.polynomial 9, [55, 32, 51, 35, 16], ⟨148, true, (40299/250000)⟩⟩, ⟨.polynomial 10, [0, 77, 52, 69, 56, 67, 19], ⟨68, true, (120343/1000000)⟩⟩, ⟨.polynomial 11, [59, 65, 1, 2, 57, 67, 17], ⟨47, true, (172757/1000000)⟩⟩, ⟨.polynomial 12, [64, 1, 45, 78, 56, 73, 24], ⟨236, true, (113507/1000000)⟩⟩, ⟨.polynomial 13, [47, 53, 35, 0, 8, 57, 15], ⟨256, true, (104097/1000000)⟩⟩, ⟨.polynomial 14, [52, 57, 41, 65, 48, 61, 19], ⟨257, true, (54309/500000)⟩⟩, ⟨.polynomial 15, [54, 78, 69, 67, 81, 47, 18], ⟨27, true, (112813/1000000)⟩⟩]
def state1 : List Endpoint := [⟨27, true, (112813/1000000)⟩, ⟨257, true, (54309/500000)⟩, ⟨256, true, (104097/1000000)⟩, ⟨236, true, (113507/1000000)⟩, ⟨47, true, (172757/1000000)⟩, ⟨68, true, (120343/1000000)⟩, ⟨148, true, (40299/250000)⟩, ⟨27, true, (111043/1000000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 16, [76, 49, 74, 53, 75, 50, 32], ⟨456, true, (188587/1000000)⟩⟩, ⟨.polynomial 17, [7, 3, 59, 0, 63, 10, 26], ⟨568, true, (51853/250000)⟩⟩, ⟨.polynomial 18, [56, 72, 78, 46, 82, 42, 36], ⟨578, true, (52031/500000)⟩⟩, ⟨.polynomial 19, [3, 73, 58], ⟨28, true, (298813/1000000)⟩⟩, ⟨.polynomial 20, [82, 8, 56], ⟨34, true, (358757/1000000)⟩⟩, ⟨.polynomial 21, [80, 79, 4], ⟨45, true, (374587/1000000)⟩⟩, ⟨.polynomial 22, [80, 11, 4], ⟨58, true, (84151/200000)⟩⟩, ⟨.polynomial 23, [80, 12, 15], ⟨18, true, (350449/1000000)⟩⟩]
def state2 : List Endpoint := [⟨18, true, (350449/1000000)⟩, ⟨58, true, (84151/200000)⟩, ⟨45, true, (374587/1000000)⟩, ⟨34, true, (358757/1000000)⟩, ⟨28, true, (298813/1000000)⟩, ⟨578, true, (52031/500000)⟩, ⟨568, true, (51853/250000)⟩, ⟨456, true, (188587/1000000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 24, [11, 68, 57], ⟨123, true, (299507/1000000)⟩⟩, ⟨.polynomial 25, [10, 64, 6], ⟨258, true, (3821/12500)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 1,9, true⟩, [46, 12, 84, 93, 81, 67, 48], ⟨169, true, (23661/200000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 7, 2,1, false⟩, [46, 66, 81, 11, 95, 33], ⟨127, false, (134773/250000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 7, 4,5, false⟩, [47, 67, 82, 12, 6, 77, 54], ⟨457, true, (15439/100000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 7, 5,8, true⟩, [48, 68, 83, 13, 6, 3], ⟨578, true, (61553/500000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 7, 1,8, true⟩, [49, 69, 84, 14, 6, 72], ⟨178, true, (176999/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 3,8, true⟩, [48, 27, 89, 29, 46, 35], ⟨368, false, (123783/250000)⟩⟩]
def state3 : List Endpoint := [⟨368, false, (123783/250000)⟩, ⟨178, true, (176999/1000000)⟩, ⟨578, true, (61553/500000)⟩, ⟨457, true, (15439/100000)⟩, ⟨127, false, (134773/250000)⟩, ⟨169, true, (23661/200000)⟩, ⟨258, true, (3821/12500)⟩, ⟨123, true, (299507/1000000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def kept4 : List Endpoint := [⟨368, false, (123783/250000)⟩, ⟨178, true, (176999/1000000)⟩, ⟨578, true, (61553/500000)⟩, ⟨457, true, (15439/100000)⟩, ⟨127, false, (134773/250000)⟩, ⟨169, true, (23661/200000)⟩, ⟨123, true, (299507/1000000)⟩, ⟨58, true, (84151/200000)⟩, ⟨45, true, (374587/1000000)⟩, ⟨34, true, (358757/1000000)⟩, ⟨28, true, (298813/1000000)⟩, ⟨456, true, (188587/1000000)⟩, ⟨27, true, (112813/1000000)⟩, ⟨257, true, (54309/500000)⟩, ⟨156, true, (61177/500000)⟩, ⟨146, true, (149273/1000000)⟩, ⟨359, true, (25831/200000)⟩, ⟨148, false, (189/251)⟩, ⟨145, false, (470329/1000000)⟩, ⟨139, false, (69/100)⟩, ⟨358, false, (470329/1000000)⟩, ⟨134, false, (220/251)⟩, ⟨128, false, (2908323117/3465055000)⟩, ⟨258, false, (52059629949/63001000000)⟩, ⟨125, false, (52059629949/63001000000)⟩, ⟨124, false, (220/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (166001407571509/251000000000000)⟩, ⟨38, false, (142902349/251000000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨28, false, (6036568701599/11000000000000)⟩, ⟨25, false, (171572834129159/251000000000000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (3397296138403/13805000000000)⟩, ⟨478, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨378, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (529671/1000000)⟩, ⟨278, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨128, true, (347/500)⟩, ⟨127, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨248, true, (279/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (529671/1000000)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (93/1000)⟩, ⟨234, true, (279/1000)⟩, ⟨78, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked4 : references state3 [0, 1, 2, 3, 4, 5, 7, 9, 10, 11, 12, 15, 16, 17, 25, 26, 27, 32, 33, 34, 36, 37, 38, 39, 40, 41, 43, 45, 46, 47, 48, 49, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 62, 64, 65, 66, 67, 68, 69, 71, 72, 74, 75, 76, 78, 79, 80, 82, 83, 85, 86, 87, 89, 90, 91, 96, 99, 100, 101] = some kept4 := by decide +kernel

def steps4 : List Step := [⟨.barycentric ⟨(0,4,5), 6, 0,3, false⟩, [28, 11, 63, 64, 9, 65], ⟨36, true, (12493/100000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 6, 2,3, false⟩, [28, 16, 63, 65, 69, 60, 7], ⟨236, true, (141477/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 6, 2,7, false⟩, [29, 17, 64, 66, 14, 57, 54], ⟨267, true, (1199/10000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 6, 2,8, false⟩, [30, 18, 65, 67, 13, 57, 54], ⟨268, true, (334183/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 6, 7,8, false⟩, [31, 19, 66, 68, 64, 41, 5], ⟨678, true, (51687/500000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 0,6, true⟩, [31, 52, 60, 63, 71, 4, 69], ⟨67, true, (97499/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,6), 7, 0,2, false⟩, [6, 1, 47, 48, 74, 72, 16], ⟨27, true, (131657/1000000)⟩⟩, ⟨.polynomial 26, [15, 40], ⟨245, true, (95813/500000)⟩⟩]
def state4 : List Endpoint := [⟨245, true, (95813/500000)⟩, ⟨27, true, (131657/1000000)⟩, ⟨67, true, (97499/1000000)⟩, ⟨678, true, (51687/500000)⟩, ⟨268, true, (334183/1000000)⟩, ⟨267, true, (1199/10000)⟩, ⟨236, true, (141477/1000000)⟩, ⟨36, true, (12493/100000)⟩] ++ kept4
theorem checked4 : replayWithCorners facts clauses kept4 steps4 = some state4 := by
  decide +kernel

def steps5 : List Step := [⟨.polynomial 27, [42, 3], ⟨128, true, (87903/125000)⟩⟩, ⟨.polynomial 28, [2, 69, 58], ⟨28, true, (317657/1000000)⟩⟩, ⟨.polynomial 29, [9, 72, 54], ⟨13, true, (31093/100000)⟩⟩, ⟨.polynomial 30, [73, 5, 45], ⟨17, true, (283499/1000000)⟩⟩, ⟨.polynomial 31, [10, 65, 56], ⟨123, true, (327477/1000000)⟩⟩, ⟨.polynomial 32, [26, 62, 15], ⟨258, true, (81181/250000)⟩⟩, ⟨.polynomial 33, [67, 11, 48], ⟨127, true, (3059/10000)⟩⟩, ⟨.polynomial 34, [68, 65, 20], ⟨129, true, (60861/200000)⟩⟩]
def state5 : List Endpoint := [⟨129, true, (60861/200000)⟩, ⟨127, true, (3059/10000)⟩, ⟨258, true, (81181/250000)⟩, ⟨123, true, (327477/1000000)⟩, ⟨17, true, (283499/1000000)⟩, ⟨13, true, (31093/100000)⟩, ⟨28, true, (317657/1000000)⟩, ⟨128, true, (87903/125000)⟩] ++ state4
theorem checked5 : replayWithCorners facts clauses state4 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.polynomial 35, [69, 17, 7, 50, 20], ⟨168, true, (151849/1000000)⟩⟩, ⟨.polynomial 36, [24, 66, 77, 3, 49], ⟨578, true, (63167/500000)⟩⟩, ⟨.polynomial 9, [72, 54, 9, 57, 41], ⟨148, true, (81117/500000)⟩⟩, ⟨.polynomial 10, [0, 85, 10, 83, 73, 81, 44], ⟨68, true, (15179/125000)⟩⟩, ⟨.polynomial 11, [76, 80, 1, 13, 74, 8, 42], ⟨47, true, (89187/500000)⟩⟩, ⟨.polynomial 13, [66, 71, 56, 19, 37, 74, 40], ⟨256, true, (53933/500000)⟩⟩, ⟨.polynomial 37, [11, 71, 65, 12, 10, 79, 44], ⟨37, true, (101061/1000000)⟩⟩, ⟨.polynomial 38, [68, 19, 37, 80, 67, 9, 45], ⟨356, true, (65107/250000)⟩⟩]
def state6 : List Endpoint := [⟨356, true, (65107/250000)⟩, ⟨37, true, (101061/1000000)⟩, ⟨256, true, (53933/500000)⟩, ⟨47, true, (89187/500000)⟩, ⟨68, true, (15179/125000)⟩, ⟨148, true, (81117/500000)⟩, ⟨578, true, (63167/500000)⟩, ⟨168, true, (151849/1000000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.polynomial 16, [32, 68, 87, 72, 88, 69, 54], ⟨456, true, (25257/125000)⟩⟩, ⟨.polynomial 39, [17, 68, 28, 12, 80, 70, 46], ⟨257, true, (16777/125000)⟩⟩, ⟨.polynomial 17, [7, 4, 17, 1, 80, 40, 51], ⟨568, true, (6907/31250)⟩⟩, ⟨.polynomial 20, [4, 6, 74], ⟨34, true, (74487/200000)⟩⟩, ⟨.polynomial 21, [92, 91, 3], ⟨45, true, (48507/125000)⟩⟩, ⟨.polynomial 22, [92, 9, 2], ⟨58, true, (6804/15625)⟩⟩, ⟨.polynomial 23, [92, 10, 13], ⟨18, true, (366281/1000000)⟩⟩, ⟨.polynomial 25, [5, 80, 13], ⟨258, true, (7071/20000)⟩⟩]
def state7 : List Endpoint := [⟨258, true, (7071/20000)⟩, ⟨18, true, (366281/1000000)⟩, ⟨58, true, (6804/15625)⟩, ⟨45, true, (48507/125000)⟩, ⟨34, true, (74487/200000)⟩, ⟨568, true, (6907/31250)⟩, ⟨257, true, (16777/125000)⟩, ⟨456, true, (25257/125000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.barycentric ⟨(0,2,5), 6, 1,9, true⟩, [65, 10, 95, 98, 93, 16, 67], ⟨169, true, (30437/250000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 7, 4,5, false⟩, [65, 82, 93, 26, 4, 25, 72], ⟨457, true, (39929/250000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 7, 5,8, true⟩, [66, 83, 94, 27, 4, 2], ⟨578, true, (13371/100000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 7, 1,8, true⟩, [67, 84, 95, 28, 4, 26], ⟨178, true, (36249/200000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 3,8, true⟩, [67, 12, 99, 35, 65, 56], ⟨368, false, (494813/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 0,3, false⟩, [65, 12, 100, 101, 9, 102], ⟨36, true, (126853/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 6, 2,3, false⟩, [65, 53, 100, 102, 106, 97, 25], ⟨236, true, (36233/250000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 6, 2,7, false⟩, [66, 54, 101, 103, 32, 94, 24], ⟨267, true, (63479/500000)⟩⟩]
def state8 : List Endpoint := [⟨267, true, (63479/500000)⟩, ⟨236, true, (36233/250000)⟩, ⟨36, true, (126853/1000000)⟩, ⟨368, false, (494813/1000000)⟩, ⟨178, true, (36249/200000)⟩, ⟨578, true, (13371/100000)⟩, ⟨457, true, (39929/250000)⟩, ⟨169, true, (30437/250000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def kept9 : List Endpoint := [⟨267, true, (63479/500000)⟩, ⟨236, true, (36233/250000)⟩, ⟨36, true, (126853/1000000)⟩, ⟨368, false, (494813/1000000)⟩, ⟨178, true, (36249/200000)⟩, ⟨578, true, (13371/100000)⟩, ⟨457, true, (39929/250000)⟩, ⟨169, true, (30437/250000)⟩, ⟨58, true, (6804/15625)⟩, ⟨45, true, (48507/125000)⟩, ⟨257, true, (16777/125000)⟩, ⟨28, true, (317657/1000000)⟩, ⟨128, true, (87903/125000)⟩, ⟨127, false, (134773/250000)⟩, ⟨156, true, (61177/500000)⟩, ⟨146, true, (149273/1000000)⟩, ⟨148, false, (189/251)⟩, ⟨145, false, (470329/1000000)⟩, ⟨139, false, (69/100)⟩, ⟨358, false, (470329/1000000)⟩, ⟨134, false, (220/251)⟩, ⟨128, false, (2908323117/3465055000)⟩, ⟨258, false, (52059629949/63001000000)⟩, ⟨125, false, (52059629949/63001000000)⟩, ⟨124, false, (220/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (166001407571509/251000000000000)⟩, ⟨38, false, (142902349/251000000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨28, false, (6036568701599/11000000000000)⟩, ⟨25, false, (171572834129159/251000000000000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (3397296138403/13805000000000)⟩, ⟨478, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨378, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (529671/1000000)⟩, ⟨278, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨248, true, (279/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (529671/1000000)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (93/1000)⟩, ⟨234, true, (279/1000)⟩, ⟨78, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked9 : references state8 [0, 1, 2, 3, 4, 5, 6, 7, 10, 11, 14, 30, 31, 44, 54, 55, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108] = some kept9 := by decide +kernel

def steps9 : List Step := [⟨.barycentric ⟨(0,4,1), 6, 2,8, false⟩, [26, 15, 59, 61, 11, 51, 12], ⟨268, true, (169529/500000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 6, 7,8, false⟩, [27, 16, 60, 62, 58, 37, 5], ⟨678, true, (51949/500000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 0,6, true⟩, [27, 48, 54, 57, 65, 4, 63], ⟨67, true, (9777/100000)⟩⟩, ⟨.barycentric ⟨(3,8,6), 7, 0,2, false⟩, [6, 1, 43, 44, 68, 66, 14], ⟨27, true, (16903/125000)⟩⟩, ⟨.polynomial 26, [13, 36], ⟨245, true, (49629/250000)⟩⟩, ⟨.polynomial 40, [14, 35], ⟨345, true, (124491/1000000)⟩⟩, ⟨.polynomial 27, [39, 4], ⟨128, true, (175937/250000)⟩⟩, ⟨.polynomial 28, [3, 64, 55], ⟨28, true, (40153/125000)⟩⟩]
def state9 : List Endpoint := [⟨28, true, (40153/125000)⟩, ⟨128, true, (175937/250000)⟩, ⟨345, true, (124491/1000000)⟩, ⟨245, true, (49629/250000)⟩, ⟨27, true, (16903/125000)⟩, ⟨67, true, (9777/100000)⟩, ⟨678, true, (51949/500000)⟩, ⟨268, true, (169529/500000)⟩] ++ kept9
theorem checked9 : replayWithCorners facts clauses kept9 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.polynomial 29, [10, 67, 51], ⟨13, true, (312853/1000000)⟩⟩, ⟨.polynomial 30, [68, 6, 42], ⟨17, true, (28377/100000)⟩⟩, ⟨.polynomial 31, [11, 60, 53], ⟨123, true, (82733/250000)⟩⟩, ⟨.polynomial 32, [21, 59, 16], ⟨258, true, (180463/500000)⟩⟩, ⟨.polynomial 33, [62, 12, 45], ⟨127, true, (156479/500000)⟩⟩, ⟨.polynomial 34, [63, 62, 20], ⟨129, true, (76937/250000)⟩⟩, ⟨.polynomial 4, [8, 48, 58, 51, 31], ⟨359, true, (2587/20000)⟩⟩, ⟨.polynomial 35, [65, 19, 8, 48, 28], ⟨168, true, (4771/31250)⟩⟩]
def state10 : List Endpoint := [⟨168, true, (4771/31250)⟩, ⟨359, true, (2587/20000)⟩, ⟨129, true, (76937/250000)⟩, ⟨127, true, (156479/500000)⟩, ⟨258, true, (180463/500000)⟩, ⟨123, true, (82733/250000)⟩, ⟨17, true, (28377/100000)⟩, ⟨13, true, (312853/1000000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.polynomial 36, [24, 64, 73, 4, 47], ⟨578, true, (1687/12500)⟩⟩, ⟨.polynomial 9, [68, 52, 10, 55, 39], ⟨148, true, (162293/1000000)⟩⟩, ⟨.polynomial 10, [0, 81, 11, 79, 69, 77, 42], ⟨68, true, (60747/500000)⟩⟩, ⟨.polynomial 11, [72, 76, 1, 15, 70, 9, 40], ⟨47, true, (179163/1000000)⟩⟩, ⟨.polynomial 13, [64, 69, 54, 21, 5, 70, 38], ⟨256, true, (54179/500000)⟩⟩, ⟨.polynomial 37, [12, 69, 63, 13, 11, 75, 42], ⟨37, true, (101699/1000000)⟩⟩, ⟨.polynomial 38, [66, 21, 36, 76, 65, 10, 43], ⟨356, true, (66879/250000)⟩⟩, ⟨.polynomial 16, [32, 66, 83, 70, 84, 67, 52], ⟨456, true, (101977/500000)⟩⟩]
def state11 : List Endpoint := [⟨456, true, (101977/500000)⟩, ⟨356, true, (66879/250000)⟩, ⟨37, true, (101699/1000000)⟩, ⟨256, true, (54179/500000)⟩, ⟨47, true, (179163/1000000)⟩, ⟨68, true, (60747/500000)⟩, ⟨148, true, (162293/1000000)⟩, ⟨578, true, (1687/12500)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.polynomial 39, [19, 66, 30, 13, 76, 68, 44], ⟨257, true, (68783/500000)⟩⟩, ⟨.polynomial 17, [7, 4, 18, 1, 76, 39, 49], ⟨568, true, (222767/1000000)⟩⟩, ⟨.polynomial 20, [4, 6, 72], ⟨34, true, (186931/500000)⟩⟩, ⟨.polynomial 21, [88, 87, 3], ⟨45, true, (194977/500000)⟩⟩, ⟨.polynomial 22, [88, 9, 2], ⟨58, true, (437261/1000000)⟩⟩, ⟨.polynomial 23, [88, 10, 13], ⟨18, true, (183583/500000)⟩⟩, ⟨.polynomial 25, [5, 78, 13], ⟨258, true, (182763/500000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 1,9, true⟩, [63, 10, 91, 94, 89, 17, 65], ⟨169, true, (122217/1000000)⟩⟩]
def state12 : List Endpoint := [⟨169, true, (122217/1000000)⟩, ⟨258, true, (182763/500000)⟩, ⟨18, true, (183583/500000)⟩, ⟨58, true, (437261/1000000)⟩, ⟨45, true, (194977/500000)⟩, ⟨34, true, (186931/500000)⟩, ⟨568, true, (222767/1000000)⟩, ⟨257, true, (68783/500000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.barycentric ⟨(0,2,8), 7, 4,5, false⟩, [63, 80, 89, 28, 4, 27, 70], ⟨457, true, (32241/200000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 7, 5,8, true⟩, [64, 81, 90, 29, 4, 2], ⟨578, true, (68023/500000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 7, 1,8, true⟩, [65, 82, 91, 30, 4, 27], ⟨178, true, (45371/250000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 3,8, true⟩, [65, 12, 95, 37, 63, 54], ⟨368, false, (98919/200000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 0,3, false⟩, [63, 12, 96, 97, 9, 98], ⟨36, true, (63527/500000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 6, 2,3, false⟩, [63, 52, 96, 98, 102, 93, 26], ⟨236, true, (72679/500000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 6, 2,7, false⟩, [64, 53, 97, 99, 34, 90, 25], ⟨267, true, (128537/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 6, 2,8, false⟩, [65, 54, 98, 100, 31, 90, 32], ⟨268, true, (33983/100000)⟩⟩]
def state13 : List Endpoint := [⟨268, true, (33983/100000)⟩, ⟨267, true, (128537/1000000)⟩, ⟨236, true, (72679/500000)⟩, ⟨36, true, (63527/500000)⟩, ⟨368, false, (98919/200000)⟩, ⟨178, true, (45371/250000)⟩, ⟨578, true, (68023/500000)⟩, ⟨457, true, (32241/200000)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def kept14 : List Endpoint := [⟨268, true, (33983/100000)⟩, ⟨267, true, (128537/1000000)⟩, ⟨236, true, (72679/500000)⟩, ⟨36, true, (63527/500000)⟩, ⟨368, false, (98919/200000)⟩, ⟨178, true, (45371/250000)⟩, ⟨578, true, (68023/500000)⟩, ⟨457, true, (32241/200000)⟩, ⟨169, true, (122217/1000000)⟩, ⟨58, true, (437261/1000000)⟩, ⟨45, true, (194977/500000)⟩, ⟨257, true, (68783/500000)⟩, ⟨28, true, (40153/125000)⟩, ⟨127, false, (134773/250000)⟩, ⟨156, true, (61177/500000)⟩, ⟨146, true, (149273/1000000)⟩, ⟨148, false, (189/251)⟩, ⟨145, false, (470329/1000000)⟩, ⟨139, false, (69/100)⟩, ⟨358, false, (470329/1000000)⟩, ⟨134, false, (220/251)⟩, ⟨128, false, (2908323117/3465055000)⟩, ⟨258, false, (52059629949/63001000000)⟩, ⟨125, false, (52059629949/63001000000)⟩, ⟨124, false, (220/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (166001407571509/251000000000000)⟩, ⟨38, false, (142902349/251000000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨28, false, (6036568701599/11000000000000)⟩, ⟨25, false, (171572834129159/251000000000000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (3397296138403/13805000000000)⟩, ⟨478, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨378, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (529671/1000000)⟩, ⟨278, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨248, true, (279/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (529671/1000000)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (93/1000)⟩, ⟨234, true, (279/1000)⟩, ⟨78, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked14 : references state13 [0, 1, 2, 3, 4, 5, 6, 7, 8, 11, 12, 15, 32, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105] = some kept14 := by decide +kernel

def steps14 : List Step := [⟨.barycentric ⟨(0,4,1), 6, 7,8, false⟩, [26, 15, 59, 61, 57, 36, 5], ⟨678, true, (12991/125000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 0,6, true⟩, [26, 47, 53, 56, 64, 4, 62], ⟨67, true, (48899/500000)⟩⟩, ⟨.barycentric ⟨(3,8,6), 7, 0,2, false⟩, [6, 1, 42, 43, 67, 65, 14], ⟨27, true, (135913/1000000)⟩⟩, ⟨.polynomial 26, [13, 35], ⟨245, true, (199487/1000000)⟩⟩, ⟨.polynomial 40, [14, 34], ⟨345, true, (1251/10000)⟩⟩, ⟨.polynomial 27, [38, 4], ⟨128, true, (351889/500000)⟩⟩, ⟨.polynomial 28, [3, 63, 54], ⟨28, true, (321913/1000000)⟩⟩, ⟨.polynomial 29, [10, 66, 50], ⟨13, true, (156527/500000)⟩⟩]
def state14 : List Endpoint := [⟨13, true, (156527/500000)⟩, ⟨28, true, (321913/1000000)⟩, ⟨128, true, (351889/500000)⟩, ⟨345, true, (1251/10000)⟩, ⟨245, true, (199487/1000000)⟩, ⟨27, true, (135913/1000000)⟩, ⟨67, true, (48899/500000)⟩, ⟨678, true, (12991/125000)⟩] ++ kept14
theorem checked14 : replayWithCorners facts clauses kept14 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.polynomial 30, [67, 6, 41], ⟨17, true, (141899/500000)⟩⟩, ⟨.polynomial 31, [11, 59, 52], ⟨123, true, (165679/500000)⟩⟩, ⟨.polynomial 32, [21, 58, 16], ⟨258, true, (91653/250000)⟩⟩, ⟨.polynomial 33, [61, 12, 44], ⟨127, true, (314537/1000000)⟩⟩, ⟨.polynomial 34, [62, 61, 20], ⟨129, true, (308217/1000000)⟩⟩, ⟨.polynomial 4, [8, 47, 57, 50, 30], ⟨359, true, (12947/100000)⟩⟩, ⟨.polynomial 35, [64, 19, 8, 47, 27], ⟨168, true, (76359/500000)⟩⟩, ⟨.polynomial 36, [24, 63, 72, 4, 46], ⟨578, true, (13623/100000)⟩⟩]
def state15 : List Endpoint := [⟨578, true, (13623/100000)⟩, ⟨168, true, (76359/500000)⟩, ⟨359, true, (12947/100000)⟩, ⟨129, true, (308217/1000000)⟩, ⟨127, true, (314537/1000000)⟩, ⟨258, true, (91653/250000)⟩, ⟨123, true, (165679/500000)⟩, ⟨17, true, (141899/500000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.polynomial 9, [67, 51, 10, 54, 38], ⟨148, true, (162297/1000000)⟩⟩, ⟨.polynomial 10, [0, 80, 11, 78, 68, 76, 41], ⟨68, true, (121497/1000000)⟩⟩, ⟨.polynomial 11, [71, 75, 1, 15, 69, 9, 39], ⟨47, true, (89653/500000)⟩⟩, ⟨.polynomial 13, [63, 68, 53, 21, 5, 69, 37], ⟨256, true, (6777/62500)⟩⟩, ⟨.polynomial 37, [12, 68, 62, 13, 11, 74, 41], ⟨37, true, (101801/1000000)⟩⟩, ⟨.polynomial 38, [65, 21, 35, 75, 64, 10, 42], ⟨356, true, (268633/1000000)⟩⟩, ⟨.polynomial 16, [32, 65, 82, 69, 83, 66, 51], ⟨456, true, (102111/500000)⟩⟩, ⟨.polynomial 39, [19, 65, 30, 13, 75, 67, 43], ⟨257, true, (13831/100000)⟩⟩]
def state16 : List Endpoint := [⟨257, true, (13831/100000)⟩, ⟨456, true, (102111/500000)⟩, ⟨356, true, (268633/1000000)⟩, ⟨37, true, (101801/1000000)⟩, ⟨256, true, (6777/62500)⟩, ⟨47, true, (89653/500000)⟩, ⟨68, true, (121497/1000000)⟩, ⟨148, true, (162297/1000000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.polynomial 17, [7, 4, 18, 1, 75, 38, 48], ⟨568, true, (55751/250000)⟩⟩, ⟨.polynomial 20, [4, 6, 71], ⟨34, true, (374107/1000000)⟩⟩, ⟨.polynomial 21, [87, 86, 3], ⟨45, true, (195111/500000)⟩⟩, ⟨.polynomial 22, [87, 9, 2], ⟨58, true, (437501/1000000)⟩⟩, ⟨.polynomial 23, [87, 10, 13], ⟨18, true, (73443/200000)⟩⟩, ⟨.polynomial 25, [5, 77, 13], ⟨258, true, (18377/50000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 1,9, true⟩, [62, 10, 90, 93, 88, 17, 64], ⟨169, true, (3057/25000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 7, 4,5, false⟩, [62, 79, 88, 28, 4, 27, 69], ⟨457, true, (32283/200000)⟩⟩]
def state17 : List Endpoint := [⟨457, true, (32283/200000)⟩, ⟨169, true, (3057/25000)⟩, ⟨258, true, (18377/50000)⟩, ⟨18, true, (73443/200000)⟩, ⟨58, true, (437501/1000000)⟩, ⟨45, true, (195111/500000)⟩, ⟨34, true, (374107/1000000)⟩, ⟨568, true, (55751/250000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def steps18 : List Step := [⟨.barycentric ⟨(0,2,8), 7, 5,8, true⟩, [63, 80, 89, 29, 4, 2], ⟨578, true, (136427/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 7, 1,8, true⟩, [64, 81, 90, 30, 4, 27], ⟨178, true, (90749/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 3,8, true⟩, [64, 12, 94, 37, 62, 53], ⟨368, false, (494573/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 0,3, false⟩, [62, 12, 95, 96, 9, 97], ⟨36, true, (7943/62500)⟩⟩, ⟨.barycentric ⟨(0,4,1), 6, 2,3, false⟩, [62, 51, 95, 97, 101, 92, 26], ⟨236, true, (145411/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 6, 2,7, false⟩, [63, 52, 96, 98, 34, 89, 25], ⟨267, true, (32217/250000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 6, 2,8, false⟩, [64, 53, 97, 99, 31, 89, 32], ⟨268, true, (33997/100000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 6, 7,8, false⟩, [65, 54, 98, 100, 96, 75, 5], ⟨678, true, (10393/100000)⟩⟩]
def state18 : List Endpoint := [⟨678, true, (10393/100000)⟩, ⟨268, true, (33997/100000)⟩, ⟨267, true, (32217/250000)⟩, ⟨236, true, (145411/1000000)⟩, ⟨36, true, (7943/62500)⟩, ⟨368, false, (494573/1000000)⟩, ⟨178, true, (90749/500000)⟩, ⟨578, true, (136427/1000000)⟩] ++ state17
theorem checked18 : replayWithCorners facts clauses state17 steps18 = some state18 := by
  decide +kernel

def kept19 : List Endpoint := [⟨678, true, (10393/100000)⟩, ⟨268, true, (33997/100000)⟩, ⟨267, true, (32217/250000)⟩, ⟨236, true, (145411/1000000)⟩, ⟨36, true, (7943/62500)⟩, ⟨368, false, (494573/1000000)⟩, ⟨178, true, (90749/500000)⟩, ⟨578, true, (136427/1000000)⟩, ⟨457, true, (32283/200000)⟩, ⟨169, true, (3057/25000)⟩, ⟨58, true, (437501/1000000)⟩, ⟨45, true, (195111/500000)⟩, ⟨257, true, (13831/100000)⟩, ⟨68, true, (121497/1000000)⟩, ⟨148, true, (162297/1000000)⟩, ⟨28, true, (321913/1000000)⟩, ⟨127, false, (134773/250000)⟩, ⟨156, true, (61177/500000)⟩, ⟨146, true, (149273/1000000)⟩, ⟨148, false, (189/251)⟩, ⟨145, false, (470329/1000000)⟩, ⟨139, false, (69/100)⟩, ⟨358, false, (470329/1000000)⟩, ⟨134, false, (220/251)⟩, ⟨128, false, (2908323117/3465055000)⟩, ⟨125, false, (52059629949/63001000000)⟩, ⟨124, false, (220/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (166001407571509/251000000000000)⟩, ⟨38, false, (142902349/251000000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨28, false, (6036568701599/11000000000000)⟩, ⟨25, false, (171572834129159/251000000000000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨378, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (529671/1000000)⟩, ⟨278, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨248, true, (279/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (529671/1000000)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (93/1000)⟩, ⟨234, true, (279/1000)⟩, ⟨78, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked19 : references state18 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 12, 13, 16, 22, 23, 33, 53, 54, 55, 56, 57, 58, 59, 60, 61, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 77, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105] = some kept19 := by decide +kernel

def steps19 : List Step := [⟨.barycentric ⟨(2,3,4), 7, 0,6, true⟩, [27, 45, 51, 54, 62, 4, 60], ⟨67, true, (97803/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,6), 7, 0,2, false⟩, [6, 1, 40, 41, 65, 63, 16], ⟨27, true, (27209/200000)⟩⟩, ⟨.polynomial 26, [13, 36], ⟨245, true, (24953/125000)⟩⟩, ⟨.polynomial 40, [14, 35], ⟨345, true, (62593/500000)⟩⟩, ⟨.polynomial 27, [39, 4], ⟨128, true, (35189/50000)⟩⟩, ⟨.polynomial 28, [3, 61, 52], ⟨28, true, (64409/200000)⟩⟩, ⟨.polynomial 29, [10, 64, 48], ⟨13, true, (4892/15625)⟩⟩, ⟨.polynomial 30, [65, 6, 42], ⟨17, true, (283803/1000000)⟩⟩]
def state19 : List Endpoint := [⟨17, true, (283803/1000000)⟩, ⟨13, true, (4892/15625)⟩, ⟨28, true, (64409/200000)⟩, ⟨128, true, (35189/50000)⟩, ⟨345, true, (62593/500000)⟩, ⟨245, true, (24953/125000)⟩, ⟨27, true, (27209/200000)⟩, ⟨67, true, (97803/1000000)⟩] ++ kept19
theorem checked19 : replayWithCorners facts clauses kept19 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.polynomial 31, [11, 57, 50], ⟨123, true, (331411/1000000)⟩⟩, ⟨.polynomial 32, [21, 56, 16], ⟨258, true, (367737/1000000)⟩⟩, ⟨.polynomial 33, [59, 12, 45], ⟨127, true, (78717/250000)⟩⟩, ⟨.polynomial 34, [60, 59, 20], ⟨129, true, (7707/25000)⟩⟩, ⟨.polynomial 41, [52, 51, 12], ⟨368, true, (28993/100000)⟩⟩, ⟨.polynomial 4, [9, 49, 56, 50, 33], ⟨359, true, (129487/1000000)⟩⟩, ⟨.polynomial 35, [63, 20, 9, 49, 30], ⟨168, true, (152721/1000000)⟩⟩, ⟨.polynomial 36, [25, 62, 71, 5, 48], ⟨578, true, (136461/1000000)⟩⟩]
def state20 : List Endpoint := [⟨578, true, (136461/1000000)⟩, ⟨168, true, (152721/1000000)⟩, ⟨359, true, (129487/1000000)⟩, ⟨368, true, (28993/100000)⟩, ⟨129, true, (7707/25000)⟩, ⟨127, true, (78717/250000)⟩, ⟨258, true, (367737/1000000)⟩, ⟨123, true, (331411/1000000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.polynomial 11, [68, 72, 30, 14, 66, 8, 40], ⟨47, true, (179333/1000000)⟩⟩, ⟨.polynomial 13, [60, 65, 53, 20, 3, 66, 38], ⟨256, true, (108441/1000000)⟩⟩, ⟨.polynomial 37, [11, 65, 59, 12, 10, 71, 42], ⟨37, true, (5091/50000)⟩⟩, ⟨.polynomial 38, [62, 20, 36, 72, 61, 9, 43], ⟨356, true, (134423/500000)⟩⟩, ⟨.polynomial 16, [31, 62, 79, 66, 80, 63, 51], ⟨456, true, (204259/1000000)⟩⟩, ⟨.polynomial 39, [18, 62, 29, 12, 72, 64, 44], ⟨257, true, (69207/500000)⟩⟩, ⟨.polynomial 17, [36, 4, 17, 1, 72, 39, 48], ⟨568, true, (55759/250000)⟩⟩, ⟨.polynomial 20, [4, 6, 68], ⟨34, true, (374153/1000000)⟩⟩]
def state21 : List Endpoint := [⟨34, true, (374153/1000000)⟩, ⟨568, true, (55759/250000)⟩, ⟨257, true, (69207/500000)⟩, ⟨456, true, (204259/1000000)⟩, ⟨356, true, (134423/500000)⟩, ⟨37, true, (5091/50000)⟩, ⟨256, true, (108441/1000000)⟩, ⟨47, true, (179333/1000000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def steps22 : List Step := [⟨.polynomial 21, [84, 83, 3], ⟨45, true, (390259/1000000)⟩⟩, ⟨.polynomial 22, [84, 38, 2], ⟨58, true, (437533/1000000)⟩⟩, ⟨.polynomial 23, [84, 39, 11], ⟨18, true, (183609/500000)⟩⟩, ⟨.polynomial 25, [5, 74, 11], ⟨258, true, (2943/8000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 1,9, true⟩, [62, 10, 87, 90, 85, 16, 64], ⟨169, true, (122289/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 7, 5,8, true⟩, [62, 76, 85, 27, 3, 1], ⟨578, true, (13649/100000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 3,8, true⟩, [62, 10, 89, 34, 60, 52], ⟨368, false, (494569/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 0,3, false⟩, [60, 10, 90, 91, 7, 92], ⟨36, true, (25419/200000)⟩⟩]
def state22 : List Endpoint := [⟨36, true, (25419/200000)⟩, ⟨368, false, (494569/1000000)⟩, ⟨578, true, (13649/100000)⟩, ⟨169, true, (122289/1000000)⟩, ⟨258, true, (2943/8000)⟩, ⟨18, true, (183609/500000)⟩, ⟨58, true, (437533/1000000)⟩, ⟨45, true, (390259/1000000)⟩] ++ state21
theorem checked22 : replayWithCorners facts clauses state21 steps22 = some state22 := by
  decide +kernel

def kept23 : List Endpoint := [⟨36, true, (25419/200000)⟩, ⟨368, false, (494569/1000000)⟩, ⟨578, true, (13649/100000)⟩, ⟨169, true, (122289/1000000)⟩, ⟨18, true, (183609/500000)⟩, ⟨45, true, (390259/1000000)⟩, ⟨257, true, (69207/500000)⟩, ⟨168, true, (152721/1000000)⟩, ⟨368, true, (28993/100000)⟩, ⟨127, true, (78717/250000)⟩, ⟨123, true, (331411/1000000)⟩, ⟨28, true, (64409/200000)⟩, ⟨128, true, (35189/50000)⟩, ⟨27, true, (27209/200000)⟩, ⟨678, true, (10393/100000)⟩, ⟨148, true, (162297/1000000)⟩, ⟨156, true, (61177/500000)⟩, ⟨146, true, (149273/1000000)⟩, ⟨148, false, (189/251)⟩, ⟨145, false, (470329/1000000)⟩, ⟨139, false, (69/100)⟩, ⟨358, false, (470329/1000000)⟩, ⟨128, false, (2908323117/3465055000)⟩, ⟨125, false, (52059629949/63001000000)⟩, ⟨124, false, (220/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (166001407571509/251000000000000)⟩, ⟨38, false, (142902349/251000000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨25, false, (171572834129159/251000000000000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨378, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (529671/1000000)⟩, ⟨278, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨248, true, (279/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (529671/1000000)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (93/1000)⟩, ⟨234, true, (279/1000)⟩, ⟨78, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked23 : references state22 [0, 1, 2, 3, 5, 7, 10, 17, 19, 21, 23, 26, 27, 30, 32, 46, 49, 50, 51, 52, 53, 54, 56, 57, 58, 59, 60, 61, 62, 63, 64, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96] = some kept23 := by decide +kernel

def steps23 : List Step := [⟨.barycentric ⟨(0,4,1), 6, 2,3, false⟩, [26, 17, 55, 57, 61, 52, 10], ⟨236, true, (72709/500000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 6, 2,7, false⟩, [27, 18, 56, 58, 14, 49, 10], ⟨267, true, (25787/200000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 6, 2,8, false⟩, [28, 19, 57, 59, 13, 49, 14], ⟨268, true, (84999/250000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 0,6, true⟩, [28, 45, 51, 54, 62, 3, 60], ⟨67, true, (24451/250000)⟩⟩, ⟨.barycentric ⟨(3,8,6), 7, 0,2, false⟩, [5, 18, 40, 41, 65, 63, 15], ⟨27, true, (13607/100000)⟩⟩, ⟨.polynomial 40, [10, 35], ⟨345, true, (62599/500000)⟩⟩, ⟨.polynomial 28, [1, 59, 50], ⟨28, true, (32207/100000)⟩⟩, ⟨.polynomial 29, [7, 62, 46], ⟨13, true, (62619/200000)⟩⟩]
def state23 : List Endpoint := [⟨13, true, (62619/200000)⟩, ⟨28, true, (32207/100000)⟩, ⟨345, true, (62599/500000)⟩, ⟨27, true, (13607/100000)⟩, ⟨67, true, (24451/250000)⟩, ⟨268, true, (84999/250000)⟩, ⟨267, true, (25787/200000)⟩, ⟨236, true, (72709/500000)⟩] ++ kept23
theorem checked23 : replayWithCorners facts clauses kept23 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.polynomial 30, [63, 4, 40], ⟨17, true, (70951/250000)⟩⟩, ⟨.polynomial 32, [15, 53, 11], ⟨258, true, (11497/31250)⟩⟩, ⟨.polynomial 33, [56, 8, 42], ⟨127, true, (62987/200000)⟩⟩, ⟨.polynomial 34, [57, 56, 14], ⟨129, true, (308289/1000000)⟩⟩, ⟨.polynomial 4, [6, 45, 52, 46, 31], ⟨359, true, (129489/1000000)⟩⟩, ⟨.polynomial 42, [62, 46, 1, 48, 36], ⟨149, true, (10569/100000)⟩⟩, ⟨.polynomial 11, [63, 67, 29, 9, 61, 5, 36], ⟨47, true, (89669/500000)⟩⟩, ⟨.polynomial 13, [55, 60, 48, 14, 2, 61, 35], ⟨256, true, (108443/1000000)⟩⟩]
def state24 : List Endpoint := [⟨256, true, (108443/1000000)⟩, ⟨47, true, (89669/500000)⟩, ⟨149, true, (10569/100000)⟩, ⟨359, true, (129489/1000000)⟩, ⟨129, true, (308289/1000000)⟩, ⟨127, true, (62987/200000)⟩, ⟨258, true, (11497/31250)⟩, ⟨17, true, (70951/250000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.polynomial 37, [8, 60, 54, 9, 7, 66, 38], ⟨37, true, (1591/15625)⟩⟩, ⟨.polynomial 38, [57, 14, 33, 67, 56, 7, 39], ⟨356, true, (268881/1000000)⟩⟩, ⟨.polynomial 16, [23, 57, 74, 61, 75, 58, 47], ⟨456, true, (40853/200000)⟩⟩, ⟨.polynomial 20, [2, 4, 61], ⟨34, true, (187081/500000)⟩⟩, ⟨.polynomial 43, [3, 73, 56], ⟨38, true, (17989/62500)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 1,9, true⟩, [52, 5, 77, 80, 75, 9, 54], ⟨169, true, (12229/100000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 3,8, true⟩, [52, 4, 78, 22, 50, 43], ⟨368, false, (61821/125000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 0,3, false⟩, [50, 4, 79, 80, 3, 81], ⟨36, true, (15887/125000)⟩⟩]
def state25 : List Endpoint := [⟨36, true, (15887/125000)⟩, ⟨368, false, (61821/125000)⟩, ⟨169, true, (12229/100000)⟩, ⟨38, true, (17989/62500)⟩, ⟨34, true, (187081/500000)⟩, ⟨456, true, (40853/200000)⟩, ⟨356, true, (268881/1000000)⟩, ⟨37, true, (1591/15625)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def kept26 : List Endpoint := [⟨36, true, (15887/125000)⟩, ⟨368, false, (61821/125000)⟩, ⟨169, true, (12229/100000)⟩, ⟨38, true, (17989/62500)⟩, ⟨149, true, (10569/100000)⟩, ⟨127, true, (62987/200000)⟩, ⟨17, true, (70951/250000)⟩, ⟨28, true, (32207/100000)⟩, ⟨27, true, (13607/100000)⟩, ⟨18, true, (183609/500000)⟩, ⟨168, true, (152721/1000000)⟩, ⟨368, true, (28993/100000)⟩, ⟨128, true, (35189/50000)⟩, ⟨678, true, (10393/100000)⟩, ⟨146, true, (149273/1000000)⟩, ⟨148, false, (189/251)⟩, ⟨128, false, (2908323117/3465055000)⟩, ⟨124, false, (220/251)⟩, ⟨14, false, (189/251)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨378, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨278, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨248, true, (279/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨237, true, (93/1000)⟩, ⟨78, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked26 : references state25 [0, 1, 2, 3, 10, 13, 15, 17, 19, 28, 31, 32, 36, 38, 41, 42, 46, 48, 50, 56, 57, 60, 61, 63, 65, 66, 68, 69, 70, 71, 72, 75, 77, 79, 81, 83, 84, 85] = some kept26 := by decide +kernel

def steps26 : List Step := [⟨.barycentric ⟨(0,4,1), 6, 2,7, false⟩, [18, 14, 33, 34, 8, 30, 5], ⟨267, true, (32237/250000)⟩⟩, ⟨.barycentric ⟨(3,8,6), 7, 0,2, false⟩, [2, 14, 22, 23, 38, 36, 8], ⟨27, true, (68037/500000)⟩⟩, ⟨.polynomial 28, [0, 34, 28], ⟨28, true, (161037/500000)⟩⟩, ⟨.polynomial 29, [3, 36, 26], ⟨13, true, (39137/125000)⟩⟩, ⟨.polynomial 33, [32, 3, 23], ⟨127, true, (78737/250000)⟩⟩, ⟨.polynomial 34, [33, 32, 7], ⟨129, true, (30829/100000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 6, 2,7, false⟩, [24, 20, 39, 40, 4, 36, 1], ⟨267, true, (128951/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 6, 2,8, false⟩, [25, 21, 40, 41, 4, 36, 19], ⟨268, true, (170001/500000)⟩⟩]
def state26 : List Endpoint := [⟨268, true, (170001/500000)⟩, ⟨267, true, (128951/1000000)⟩, ⟨129, true, (30829/100000)⟩, ⟨127, true, (78737/250000)⟩, ⟨13, true, (39137/125000)⟩, ⟨28, true, (161037/500000)⟩, ⟨27, true, (68037/500000)⟩, ⟨267, true, (32237/250000)⟩] ++ kept26
theorem checked26 : replayWithCorners facts clauses kept26 steps26 = some state26 := by
  decide +kernel

def steps27 : List Step := [⟨.barycentric ⟨(2,8,1), 6, 4,1, true⟩, [24, 18, 0, 36, 25, 23], ⟨146, false, (507753/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,6), 7, 0,2, false⟩, [10, 22, 30, 31, 46, 44, 6], ⟨27, true, (5443/40000)⟩⟩, ⟨.polynomial 28, [0, 42, 36], ⟨28, true, (12883/40000)⟩⟩, ⟨.polynomial 33, [39, 4, 30], ⟨127, true, (314951/1000000)⟩⟩]
def state27 : List Endpoint := [⟨127, true, (314951/1000000)⟩, ⟨28, true, (12883/40000)⟩, ⟨27, true, (5443/40000)⟩, ⟨146, false, (507753/1000000)⟩] ++ state26
theorem checked27 : replayWithCorners facts clauses state26 steps27 = some state27 := by
  decide +kernel

def factor0 : Polynomial := [(1,[2, 5]), (-1,[0, 2]), ((-39137/125000),[])]
def factor1 : Polynomial := [(1,[5, 10]), (-1,[0, 10]), ((-183609/500000),[])]
def factor2 : Polynomial := [(-1,[11]), (1,[1, 11]), (1,[3, 10]), (-1,[1, 3]), ((-279/1000),[])]
def factor3 : Polynomial := [(1,[1, 11]), (1,[5, 10]), (-1,[1, 5]), ((-35189/50000),[])]
def factor4 : Polynomial := [(1,[1, 13]), (1,[5, 12]), (-1,[1, 5]), ((-30829/100000),[])]
def factor5 : Polynomial := [(1,[13]), (1,[5, 12]), (-1,[5]), (-1,[3, 12]), ((-10569/100000),[])]
def factor6 : Polynomial := [(1,[4, 13]), (1,[5, 12]), (-1,[4, 5]), (-1,[12]), ((-93/1000),[])]
def factor7 : Polynomial := [(1,[5, 6]), (-1,[0, 6]), ((-93/1000),[])]
def factor8 : Polynomial := [(-1,[2, 7]), (-1,[5, 6]), (1,[2, 5]), ((-93/1000),[])]
def factor9 : Polynomial := [(1,[5, 8]), (-1,[0, 8]), ((-70951/250000),[])]
def factor10 : Polynomial := [(1,[8, 11]), (-1,[7, 8]), (-1,[6, 11]), (-1,[9, 10]), (1,[6, 9]), (1,[7, 10]), ((-10393/100000),[])]
def factor11 : Polynomial := [(1,[7]), (-1,[0]), (-1,[3, 6]), (1,[0, 6]), ((-93/1000),[])]
def factor12 : Polynomial := [(1,[8, 11]), (-1,[0, 8]), (-1,[9, 10]), (1,[0, 10]), ((-93/1000),[])]
def factor13 : Polynomial := [(1,[1, 7]), (1,[5, 6]), (-1,[1, 5]), ((-93/1000),[])]
def factor14 : Polynomial := [(-1,[6, 13]), (1,[1, 13]), (1,[7, 12]), (-1,[1, 7]), ((-93/1000),[])]
def factor15 : Polynomial := [(1,[1, 9]), (1,[5, 8]), (-1,[1, 5]), ((-314951/1000000),[])]
def factor16 : Polynomial := [(-1,[6, 11]), (1,[1, 11]), (1,[7, 10]), (-1,[1, 7]), ((-170001/500000),[])]
def factor17 : Polynomial := [(1,[5]),(-1,[3])]
def factor18 : Polynomial := [(1,[2]),(-1,[4])]
def factor19 : Polynomial := [(1,[3]), (-1,[11]), (-1,[2, 3]), (1,[2, 11]), ((-93/1000),[])]
def factor20 : Polynomial := [(1,[3]), (-1,[11]), (-1,[3, 4]), (1,[4, 11]), ((-93/1000),[])]
def factor21 : Polynomial := [(1,[4]), (-1,[12]), (-1,[3, 4]), (1,[3, 12]), ((-93/1000),[])]
def factor22 : Polynomial := [(1,[4]), (-1,[12]), (-1,[4, 5]), (1,[5, 12]), ((-93/1000),[])]
def factor23 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
namespace CoordinateRelation24
def rel : Relation := Relation.quad (0,2,8,6) [7] false
end CoordinateRelation24
def factor24 : Polynomial := [(1,[1, 11]), (-1,[0, 1]), (-1,[6, 11]), (1,[0, 6]), (1,[7, 10]), ((-449/1000),[])]
namespace CoordinateRelation25
def rel : Relation := Relation.quad (2,3,8,4) [7] false
end CoordinateRelation25
def factor25 : Polynomial := [(1,[2, 11]), (-1,[11]), (1,[3, 10]), (-1,[1, 3]), ((-449/1000),[])]
def factor26 : Polynomial := [(-1,[0, 1]), (1,[0, 2]), ((-93/1000),[])]
def factor27 : Polynomial := [(1,[1, 11]), (-1,[0, 1]), (1,[0, 10]), ((-12883/40000),[])]
def factor28 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor29 : Polynomial := [(1,[2, 11]), (-1,[0, 2]), (1,[0, 10]), ((-17989/62500),[])]
def factor30 : Polynomial := [(-1,[11]), (1,[2, 11]), (1,[3, 10]), (-1,[2, 3]), ((-93/1000),[])]
def factor31 : Polynomial := [(1,[2, 9]), (-1,[1, 9]), ((-93/1000),[])]
def factor32 : Polynomial := [(1,[9]), (-1,[2, 9]), (-1,[3, 8]), (1,[2, 3]), ((-93/1000),[])]
def factor33 : Polynomial := [(-1,[8, 11]), (1,[1, 11]), (1,[9, 10]), (-1,[1, 9]), ((-93/1000),[])]
namespace CoordinateRelation34
def terms : SignedPoly := earSupportTerms (1,6,3,8,4) true (32959081/25000000)
end CoordinateRelation34
def factor34 : Polynomial := [((-507753/1000000),[11]), ((2533157/3125000),[5, 10]), ((-2533157/3125000),[5]), ((507753/1000000),[3, 10]), ((32959081/25000000),[7]), ((-32959081/25000000),[3, 6]), ((32959081/25000000),[6, 11]), ((-32959081/25000000),[7, 10])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13, factor14, factor15, factor16, factor17, factor18, factor19, factor20, factor21, factor22, factor23, factor24, factor25, factor26, factor27, factor28, factor29, factor30, factor31, factor32, factor33, factor34]
theorem coordinateFactors_hold (p : MixedPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state27, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
  · have he := hb (⟨13, true, (39137/125000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,1) true hs (by decide) (by decide +kernel)
    change (((39137/125000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,1)) at he
    rw [← hsg] at he
    unfold factor0
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨18, true, (183609/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,8) false hs (by decide) (by decide +kernel)
    change (((183609/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,8)) at he
    rw [← hsg] at he
    unfold factor1
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨248, true, (279/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,8) false hs (by decide) (by decide +kernel)
    change (((279/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,8)) at he
    rw [← hsg] at he
    unfold factor2
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨128, true, (35189/50000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,1,8) false hs (by decide) (by decide +kernel)
    change (((35189/50000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,1,8)) at he
    rw [← hsg] at he
    unfold factor3
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨129, true, (30829/100000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,1,9) false hs (by decide) (by decide +kernel)
    change (((30829/100000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,1,9)) at he
    rw [← hsg] at he
    unfold factor4
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨149, true, (10569/100000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,9) false hs (by decide) (by decide +kernel)
    change (((10569/100000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,9)) at he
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
  · have he := hb (⟨17, true, (70951/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,7) false hs (by decide) (by decide +kernel)
    change (((70951/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,7)) at he
    rw [← hsg] at he
    unfold factor9
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨678, true, (10393/100000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (6,7,8) true hs (by decide) (by decide +kernel)
    change (((10393/100000):ℚ):ℝ) ≤ areaVars W (areaIndex (6,7,8)) at he
    rw [← hsg] at he
    unfold factor10
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨46, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,6)) at he
    rw [← hsg] at he
    unfold factor11
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨78, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,7,8) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,7,8)) at he
    rw [← hsg] at he
    unfold factor12
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨126, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,1,6) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,1,6)) at he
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
  · have he := hb (⟨127, true, (314951/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,1,7) false hs (by decide) (by decide +kernel)
    change (((314951/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,1,7)) at he
    rw [← hsg] at he
    unfold factor15
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨268, true, (170001/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,6,8) false hs (by decide) (by decide +kernel)
    change (((170001/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,6,8)) at he
    rw [← hsg] at he
    unfold factor16
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.1
    unfold factor17
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.2.2
    unfold factor18
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.projected_budgets.2.t4
    unfold factor19
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t5
    unfold factor20
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t6
    unfold factor21
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t7
    unfold factor22
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t1
    unfold factor23
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have hr := quad_cost_clause p.domain hs (0,2,8,6) [7] false (by decide +kernel)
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
  · have hr := quad_cost_clause p.domain hs (2,3,8,4) [7] false (by decide +kernel)
    change Clause.Holds (areaVars W) [(CoordinateRelation25.rel.index facts true).getD []] at hr
    have hel : (CoordinateRelation25.rel.index facts true).getD [] = (CoordinateRelation25.rel.terms.index facts).getD [] := by decide +kernel
    rw [hel] at hr
    have hrel := nonneg_of_index_clause (p := CoordinateRelation25.rel.terms) hs (by decide +kernel) hr
    unfold factor25
    norm_num [CoordinateRelation25.rel,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]
  · have he := hb (⟨23, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,3) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,3)) at he
    rw [← hsg] at he
    unfold factor26
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨28, true, (12883/40000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,8) true hs (by decide) (by decide +kernel)
    change (((12883/40000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,8)) at he
    rw [← hsg] at he
    unfold factor27
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨12, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,1) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,1)) at he
    rw [← hsg] at he
    unfold factor28
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨38, true, (17989/62500)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,8) true hs (by decide) (by decide +kernel)
    change (((17989/62500):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,8)) at he
    rw [← hsg] at he
    unfold factor29
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨348, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,8) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,8)) at he
    rw [← hsg] at he
    unfold factor30
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨237, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,7)) at he
    rw [← hsg] at he
    unfold factor31
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨347, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,7)) at he
    rw [← hsg] at he
    unfold factor32
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨278, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,7,8) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,7,8)) at he
    rw [← hsg] at he
    unfold factor33
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have hr := ear_support_clause hs 1 6 3 8 4 true (3049/10000) (673/1250) (3049/10000) (32959081/25000000)
      (by decide +kernel) (by norm_num)
      (square_floor hs (1,6,3) true (3049/10000) (93/1000) (by decide) (by decide +kernel) (by norm_num) (hb (⟨136, true, (93/1000)⟩) (by decide +kernel)))
      (square_floor hs (6,3,8) true (673/1250) (28993/100000) (by decide) (by decide +kernel) (by norm_num) (hb (⟨368, true, (28993/100000)⟩) (by decide +kernel)))
      (square_floor hs (3,8,4) true (3049/10000) (93/1000) (by decide) (by decide +kernel) (by norm_num) (hb (⟨348, true, (93/1000)⟩) (by decide +kernel))) (by decide +kernel)
    have hrel := nonneg_of_index_clause (p := CoordinateRelation34.terms) hs (by decide +kernel) hr
    have hU := hb (⟨146, false, (507753/1000000)⟩) (by decide +kernel)
    have hX := signed_areaVars_index (4,1,6) true hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (4,1,6)) ≤ (((507753/1000000):ℚ):ℝ) at hU
    rw [← hX] at hU
    have hY : OrientHolds true (Bracket.eval W (4,1,8)) :=
      Bracket.read_sound (b := (4,1,8)) (sg := true) hs (by decide +kernel)
    have hy : 0 ≤ sgArea true (Bracket.eval W (4,1,8)) := by
      rw [sgArea_eq_abs hY]; exact abs_nonneg _
    have hM := mul_le_mul_of_nonneg_right hU hy
    unfold factor34
    norm_num [CoordinateRelation34.terms,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel hM ⊢
    nlinarith only [hrel,hM]

def terminalBox : Box := [((74903/500000),(240983/500000)), ((133273/1000000),(111417/250000)), ((300533/500000),(865861/1000000)), ((54211/100000),(847617/1000000)), ((300533/500000),(865861/1000000)), ((45677/62500),(847617/1000000)), ((18611/125000),(385139/1000000)), ((334749/1000000),(298899/500000)), ((87443/200000),(824367/1000000)), ((152687/1000000),(26651/62500)), ((879161/1000000),1), ((155521/1000000),(263697/500000)), ((255557/1000000),(16261/31250)), ((916633/1000000),1)]

def box0 : Box := [((31/251),(509277/1000000)), ((31/251),(470329/1000000)), ((529671/1000000),(220/251)), ((529671/1000000),(220/251)), ((583927/1000000),(220/251)), ((90537/125000),(220/251)), ((31/251),(503721/1000000)), ((266669/1000000),(161721/250000)), ((11749/31250),(845881/1000000)), ((31/251),(133933/250000)), ((423901/500000),1), ((31/251),(558181/1000000)), ((246609/1000000),(31657/55000)), ((717963/1000000),1)]
def cutGroup0 : List Cut := [⟨0,0,false,(6491/12500)⟩, ⟨1,0,false,(509277/1000000)⟩, ⟨2,11,false,(558181/1000000)⟩, ⟨3,5,true,(90537/125000)⟩, ⟨3,10,true,(423901/500000)⟩, ⟨4,12,true,(246609/1000000)⟩, ⟨5,13,true,(717963/1000000)⟩, ⟨6,4,true,(583927/1000000)⟩]
theorem cutCheck0 : refineBox coordinateFactors BoundsRmppmp.Stage1.terminalBox cutGroup0 = some box0 := by
  decide +kernel

def box1 : Box := [((31/251),(509277/1000000)), ((31/251),(470329/1000000)), ((529671/1000000),(220/251)), ((529671/1000000),(220/251)), ((583927/1000000),(220/251)), ((90537/125000),(170471/200000)), ((63799/500000),(123291/250000)), ((266669/1000000),(622167/1000000)), ((194693/500000),(845881/1000000)), ((31/251),(103843/200000)), ((423901/500000),1), ((31/251),(558181/1000000)), ((246609/1000000),(67397/125000)), ((226993/250000),1)]
def cutGroup1 : List Cut := [⟨6,5,false,(170471/200000)⟩, ⟨6,12,false,(67397/125000)⟩, ⟨6,13,true,(226993/250000)⟩, ⟨7,6,true,(63799/500000)⟩, ⟨8,6,false,(123291/250000)⟩, ⟨8,7,false,(622167/1000000)⟩, ⟨9,8,true,(194693/500000)⟩, ⟨10,9,false,(103843/200000)⟩]
theorem cutCheck1 : refineBox coordinateFactors box0 cutGroup1 = some box1 := by
  decide +kernel

def box2 : Box := [((31/251),(509277/1000000)), ((31/251),(470329/1000000)), ((583927/1000000),(220/251)), ((529671/1000000),(170471/200000)), ((583927/1000000),(220/251)), ((90537/125000),(170471/200000)), ((142463/1000000),(105041/250000)), ((148199/500000),(622167/1000000)), ((4267/10000),(845881/1000000)), ((31/251),(114411/250000)), ((423901/500000),1), ((31/251),(558181/1000000)), ((246609/1000000),(67397/125000)), ((226993/250000),1)]
def cutGroup2 : List Cut := [⟨11,7,true,(268331/1000000)⟩, ⟨12,9,false,(114411/250000)⟩, ⟨13,6,true,(142463/1000000)⟩, ⟨14,6,false,(105041/250000)⟩, ⟨15,8,true,(4267/10000)⟩, ⟨16,7,true,(148199/500000)⟩, ⟨17,3,false,(170471/200000)⟩, ⟨18,2,true,(583927/1000000)⟩]
theorem cutCheck2 : refineBox coordinateFactors box1 cutGroup2 = some box2 := by
  decide +kernel

def box3 : Box := [((31/251),(509277/1000000)), ((127767/1000000),(454117/1000000)), ((583927/1000000),(436201/500000)), ((529671/1000000),(851389/1000000)), ((583927/1000000),(436201/500000)), ((90537/125000),(851389/1000000)), ((142463/1000000),(105041/250000)), ((76621/250000),(622167/1000000)), ((4267/10000),(845881/1000000)), ((31/251),(114411/250000)), ((423901/500000),1), ((31/251),(558181/1000000)), ((246609/1000000),(133771/250000)), ((226993/250000),1)]
def cutGroup3 : List Cut := [⟨19,2,false,(436201/500000)⟩, ⟨20,4,false,(436201/500000)⟩, ⟨21,3,false,(851389/1000000)⟩, ⟨22,5,false,(851389/1000000)⟩, ⟨22,12,false,(133771/250000)⟩, ⟨23,1,true,(127767/1000000)⟩, ⟨24,7,true,(76621/250000)⟩, ⟨25,1,false,(454117/1000000)⟩]
theorem cutCheck3 : refineBox coordinateFactors box2 cutGroup3 = some box3 := by
  decide +kernel

def box4 : Box := [((125659/1000000),(484171/1000000)), ((64073/500000),(454117/1000000)), ((583927/1000000),(436201/500000)), ((266419/500000),(851389/1000000)), ((583927/1000000),(436201/500000)), ((90537/125000),(851389/1000000)), ((142463/1000000),(105041/250000)), ((76621/250000),(622167/1000000)), ((4267/10000),(845881/1000000)), ((31/251),(114411/250000)), ((423901/500000),1), ((130029/1000000),(265691/500000)), ((246609/1000000),(133771/250000)), ((226993/250000),1)]
def cutGroup4 : List Cut := [⟨25,3,true,(266419/500000)⟩, ⟨26,0,true,(124893/1000000)⟩, ⟨27,0,true,(125659/1000000)⟩, ⟨28,1,true,(64073/500000)⟩, ⟨29,11,true,(130029/1000000)⟩, ⟨0,0,false,(197/400)⟩, ⟨1,0,false,(484171/1000000)⟩, ⟨2,11,false,(265691/500000)⟩]
theorem cutCheck4 : refineBox coordinateFactors box3 cutGroup4 = some box4 := by
  decide +kernel

def box5 : Box := [((125659/1000000),(484171/1000000)), ((64073/500000),(454117/1000000)), ((583927/1000000),(871077/1000000)), ((266419/500000),(851389/1000000)), ((149359/250000),(436201/500000)), ((729119/1000000),(424793/500000)), ((142463/1000000),(105041/250000)), ((76621/250000),(622167/1000000)), ((4267/10000),(845881/1000000)), ((31/251),(114411/250000)), ((874791/1000000),1), ((130029/1000000),(265691/500000)), ((7941/31250),(264539/500000)), ((914623/1000000),1)]
def cutGroup5 : List Cut := [⟨3,5,true,(729119/1000000)⟩, ⟨3,10,true,(874791/1000000)⟩, ⟨4,12,true,(7941/31250)⟩, ⟨30,2,false,(871077/1000000)⟩, ⟨6,4,true,(149359/250000)⟩, ⟨6,5,false,(424793/500000)⟩, ⟨6,12,false,(264539/500000)⟩, ⟨6,13,true,(914623/1000000)⟩]
theorem cutCheck5 : refineBox coordinateFactors box4 cutGroup5 = some box5 := by
  decide +kernel

def box6 : Box := [((125659/1000000),(484171/1000000)), ((64073/500000),(454117/1000000)), ((583927/1000000),(871077/1000000)), ((266419/500000),(851389/1000000)), ((149359/250000),(436201/500000)), ((729119/1000000),(424793/500000)), ((73263/500000),(25399/62500)), ((76621/250000),(301937/500000)), ((27121/62500),(103893/125000)), ((143677/1000000),(430411/1000000)), ((874791/1000000),1), ((130029/1000000),(265691/500000)), ((7941/31250),(264539/500000)), ((914623/1000000),1)]
def cutGroup6 : List Cut := [⟨8,7,false,(301937/500000)⟩, ⟨31,9,true,(125179/1000000)⟩, ⟨32,8,false,(103893/125000)⟩, ⟨12,9,false,(430411/1000000)⟩, ⟨13,6,true,(73263/500000)⟩, ⟨14,6,false,(25399/62500)⟩, ⟨33,9,true,(143677/1000000)⟩, ⟨15,8,true,(27121/62500)⟩]
theorem cutCheck6 : refineBox coordinateFactors box5 cutGroup6 = some box6 := by
  decide +kernel

def box7 : Box := [((125659/1000000),(484171/1000000)), ((64073/500000),(454117/1000000)), ((149359/250000),(435377/500000)), ((266419/500000),(26537/31250)), ((149359/250000),(435377/500000)), ((729119/1000000),(26537/31250)), ((73263/500000),(25399/62500)), ((323427/1000000),(301937/500000)), ((27121/62500),(103893/125000)), ((143677/1000000),(430411/1000000)), ((874791/1000000),1), ((130029/1000000),(265691/500000)), ((7941/31250),(264539/500000)), ((914623/1000000),1)]
def cutGroup7 : List Cut := [⟨16,7,true,(323427/1000000)⟩, ⟨17,3,false,(424793/500000)⟩, ⟨18,2,true,(149359/250000)⟩, ⟨18,4,false,(871077/1000000)⟩, ⟨19,2,false,(435377/500000)⟩, ⟨20,4,false,(435377/500000)⟩, ⟨21,3,false,(26537/31250)⟩, ⟨22,5,false,(26537/31250)⟩]
theorem cutCheck7 : refineBox coordinateFactors box6 cutGroup7 = some box7 := by
  decide +kernel

def box8 : Box := [((74903/500000),(484171/1000000)), ((5319/40000),(451467/1000000)), ((149359/250000),(435377/500000)), ((53451/100000),(26537/31250)), ((149359/250000),(435377/500000)), ((729119/1000000),(26537/31250)), ((73263/500000),(385139/1000000)), ((324203/1000000),(301937/500000)), ((27121/62500),(103893/125000)), ((143677/1000000),(430411/1000000)), ((874791/1000000),1), ((130029/1000000),(265691/500000)), ((7941/31250),(52743/100000)), ((914623/1000000),1)]
def cutGroup8 : List Cut := [⟨22,12,false,(52743/100000)⟩, ⟨23,1,true,(128537/1000000)⟩, ⟨24,7,true,(324203/1000000)⟩, ⟨25,1,false,(451467/1000000)⟩, ⟨25,3,true,(53451/100000)⟩, ⟨34,6,false,(385139/1000000)⟩, ⟨27,0,true,(74903/500000)⟩, ⟨28,1,true,(5319/40000)⟩]
theorem cutCheck8 : refineBox coordinateFactors box7 cutGroup8 = some box8 := by
  decide +kernel

def box9 : Box := [((74903/500000),(240983/500000)), ((5319/40000),(451467/1000000)), ((149359/250000),(86593/100000)), ((53451/100000),(26537/31250)), ((300533/500000),(435377/500000)), ((45677/62500),(26537/31250)), ((73263/500000),(385139/1000000)), ((324203/1000000),(301937/500000)), ((27121/62500),(103893/125000)), ((143677/1000000),(430411/1000000)), ((879161/1000000),1), ((155521/1000000),(263697/500000)), ((255557/1000000),(52743/100000)), ((914623/1000000),1)]
def cutGroup9 : List Cut := [⟨29,11,true,(155521/1000000)⟩, ⟨1,0,false,(240983/500000)⟩, ⟨2,11,false,(263697/500000)⟩, ⟨3,5,true,(45677/62500)⟩, ⟨3,10,true,(879161/1000000)⟩, ⟨4,12,true,(255557/1000000)⟩, ⟨30,2,false,(86593/100000)⟩, ⟨6,4,true,(300533/500000)⟩]
theorem cutCheck9 : refineBox coordinateFactors box8 cutGroup9 = some box9 := by
  decide +kernel

def box10 : Box := [((74903/500000),(240983/500000)), ((5319/40000),(451467/1000000)), ((149359/250000),(86593/100000)), ((53451/100000),(26537/31250)), ((300533/500000),(435377/500000)), ((45677/62500),(848829/1000000)), ((18611/125000),(385139/1000000)), ((324203/1000000),(298899/500000)), ((27121/62500),(824367/1000000)), ((152687/1000000),(26651/62500)), ((879161/1000000),1), ((155521/1000000),(263697/500000)), ((255557/1000000),(105049/200000)), ((916633/1000000),1)]
def cutGroup10 : List Cut := [⟨6,5,false,(848829/1000000)⟩, ⟨6,12,false,(105049/200000)⟩, ⟨6,13,true,(916633/1000000)⟩, ⟨8,7,false,(298899/500000)⟩, ⟨32,8,false,(824367/1000000)⟩, ⟨12,9,false,(26651/62500)⟩, ⟨13,6,true,(18611/125000)⟩, ⟨33,9,true,(152687/1000000)⟩]
theorem cutCheck10 : refineBox coordinateFactors box9 cutGroup10 = some box10 := by
  decide +kernel

def box11 : Box := [((74903/500000),(240983/500000)), ((5319/40000),(451467/1000000)), ((300533/500000),(865861/1000000)), ((53451/100000),(847617/1000000)), ((300533/500000),(865861/1000000)), ((45677/62500),(848829/1000000)), ((18611/125000),(385139/1000000)), ((8223/25000),(298899/500000)), ((87443/200000),(824367/1000000)), ((152687/1000000),(26651/62500)), ((879161/1000000),1), ((155521/1000000),(263697/500000)), ((255557/1000000),(105049/200000)), ((916633/1000000),1)]
def cutGroup11 : List Cut := [⟨15,8,true,(87443/200000)⟩, ⟨16,7,true,(8223/25000)⟩, ⟨17,3,false,(848829/1000000)⟩, ⟨18,2,true,(300533/500000)⟩, ⟨18,4,false,(86593/100000)⟩, ⟨19,2,false,(865861/1000000)⟩, ⟨20,4,false,(865861/1000000)⟩, ⟨21,3,false,(847617/1000000)⟩]
theorem cutCheck11 : refineBox coordinateFactors box10 cutGroup11 = some box11 := by
  decide +kernel

def cutGroup12 : List Cut := [⟨22,5,false,(847617/1000000)⟩, ⟨22,12,false,(16261/31250)⟩, ⟨23,1,true,(133273/1000000)⟩, ⟨24,7,true,(334749/1000000)⟩, ⟨25,1,false,(111417/250000)⟩, ⟨25,3,true,(54211/100000)⟩]
theorem cutCheck12 : refineBox coordinateFactors box11 cutGroup12 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : MixedPlacement a h b c e f X) (hbox : BoundsRmppmp.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state27, e.Holds (areaVars W)) :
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
    (hc : Crossings V (X 0) (X 1) 7 2)
    (hbox : BoundsRmppmp.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAEP : OrientHolds true (Bracket.eval W (0,4,6)))
    (hAQR : OrientHolds true (Bracket.eval W (0,7,8)))
    (hBEQ : OrientHolds false (Bracket.eval W (2,4,7)))
    (hBFP : OrientHolds true (Bracket.eval W (2,5,6)))
    (hBHP : OrientHolds false (Bracket.eval W (2,1,6)))
    (hBPS : OrientHolds false (Bracket.eval W (2,6,9)))
    (hBQR : OrientHolds false (Bracket.eval W (2,7,8))) : terminalBox.Holds (coords a h b c e f X) := by
  have hs := signs_hold p hc hbox hAFP hAEP hAQR hBEQ hBFP hBHP hBPS hBQR
  have hx := p.domain.area_vars
  have hr := clauses_hold p hbox hs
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
  have hkept23 := retain_endpoints hstate22 retainChecked23
  have hstate23 := replayWithCorners_sound hs hx hr hkept23 checked23
  have hstate24 := replayWithCorners_sound hs hx hr hstate23 checked24
  have hstate25 := replayWithCorners_sound hs hx hr hstate24 checked25
  have hkept26 := retain_endpoints hstate25 retainChecked26
  have hstate26 := replayWithCorners_sound hs hx hr hkept26 checked26
  have hstate27 := replayWithCorners_sound hs hx hr hstate26 checked27
  exact coordinate_bounds p hbox hs hstate27


end Stage0

namespace Stage1

def facts : List SFact := [Bracket.fact (6,9,0) true, Bracket.fact (6,8,0) false, Bracket.fact (5,7,2) false, Bracket.fact (7,9,8) false, Bracket.fact (7,0,4) false, Bracket.fact (6,8,9) true, Bracket.fact (5,7,8) true, Bracket.fact (5,6,8) true, Bracket.fact (4,7,9) false, Bracket.fact (4,6,9) false, Bracket.fact (4,1,7) true, Bracket.fact (4,1,6) true, Bracket.fact (3,6,9) false, Bracket.fact (3,5,6) true, Bracket.fact (2,7,9) true, Bracket.fact (2,6,8) false, Bracket.fact (2,1,7) false, Bracket.fact (2,4,6) true, Bracket.fact (0,7,9) true, Bracket.fact (0,5,7) false, Bracket.fact (0,5,6) false, Bracket.fact (0,4,6) true, Bracket.fact (0,7,8) true, Bracket.fact (2,4,7) false, Bracket.fact (2,5,6) true, Bracket.fact (2,1,6) false, Bracket.fact (2,6,9) false, Bracket.fact (2,7,8) false] ++ base

theorem signs_hold (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 7 2)
    (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAEP : OrientHolds true (Bracket.eval W (0,4,6)))
    (hAQR : OrientHolds true (Bracket.eval W (0,7,8)))
    (hBEQ : OrientHolds false (Bracket.eval W (2,4,7)))
    (hBFP : OrientHolds true (Bracket.eval W (2,5,6)))
    (hBHP : OrientHolds false (Bracket.eval W (2,1,6)))
    (hBPS : OrientHolds false (Bracket.eval W (2,6,9)))
    (hBQR : OrientHolds false (Bracket.eval W (2,7,8))) : AllHold (SFact.Holds W) facts := by
  have hP := p.lower_in_radial_octagon
  have hQ := p.upper_in_radial_octagon
  let tb0 := Bracket.fact (0,5,6) false :: Bracket.fact (0,4,6) true :: Bracket.fact (0,7,8) true :: Bracket.fact (2,4,7) false :: Bracket.fact (2,5,6) true :: Bracket.fact (2,1,6) false :: Bracket.fact (2,6,9) false :: Bracket.fact (2,7,8) false :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) false hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,6) true hAEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,7,8) true hAQR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,4,7) false hBEQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,5,6) true hBFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,1,6) false hBHP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,6,9) false hBPS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,7,8) false hBQR, base_holds p hc⟩⟩⟩⟩⟩⟩⟩⟩
  have hf0 : SFact.Holds W (Bracket.fact (0,5,7) false) := by
    apply Bracket.fact_intro (0,5,7) false
    have hl := p.domain.abs_clearance (a := 0) (b := 5) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 5 7 true
            [(1,[4, 9]), (-1,[0, 4]), (-1,[8]), (1,[0, 8])] ((-264423517/2000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb1 := (Bracket.fact (0,5,7) false) :: tb0
  have ht1 : AllHold (SFact.Holds W) tb1 :=
    List.forall_mem_cons.mpr ⟨hf0,ht0⟩
  have hf1 : SFact.Holds W (Bracket.fact (0,7,9) true) := by
    apply Bracket.fact_intro (0,7,9) true
    have hl := p.domain.abs_clearance (a := 0) (b := 7) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 7 9 false
            [(-1,[8, 13]), (1,[0, 8]), (1,[9, 12]), (-1,[0, 12])] ((-38266740017/200000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 6 false
            [(-1,[7]), (1,[1, 7]), (1,[3, 6]), (-1,[1, 3])] ((-76650093201/1000000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 1 7 true
            [(-1,[1, 9]), (-1,[5, 8]), (1,[1, 5])] ((-12176560683/200000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 6 8 true
            [(1,[6, 11]), (-1,[1, 11]), (-1,[7, 10]), (1,[1, 7])] ((-29213161227/250000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb5 := (Bracket.fact (2,6,8) false) :: tb4
  have ht5 : AllHold (SFact.Holds W) tb5 :=
    List.forall_mem_cons.mpr ⟨hf4,ht4⟩
  have hf5 : SFact.Holds W (Bracket.fact (2,7,9) true) := by
    apply Bracket.fact_intro (2,7,9) true
    have hl := p.domain.abs_clearance (a := 2) (b := 7) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 7 9 false
            [(-1,[8, 13]), (1,[1, 13]), (1,[9, 12]), (-1,[1, 9])] ((314839473/7812500000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb6 := (Bracket.fact (2,7,9) true) :: tb5
  have ht6 : AllHold (SFact.Holds W) tb6 :=
    List.forall_mem_cons.mpr ⟨hf5,ht5⟩
  have hf6 : SFact.Holds W (Bracket.fact (3,5,6) true) := by
    apply Bracket.fact_intro (3,5,6) true
    have hl := p.domain.abs_clearance (a := 3) (b := 5) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 6 false
            [(-1,[4, 7]), (1,[2, 7]), (1,[6]), (-1,[2])] ((-215927/1000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb7 := (Bracket.fact (3,5,6) true) :: tb6
  have ht7 : AllHold (SFact.Holds W) tb7 :=
    List.forall_mem_cons.mpr ⟨hf6,ht6⟩
  have hf7 : SFact.Holds W (Bracket.fact (3,6,9) false) := by
    apply Bracket.fact_intro (3,6,9) false
    have hl := p.domain.abs_clearance (a := 3) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 6 9 true
            [(1,[6, 13]), (-1,[2, 13]), (-1,[7, 12]), (1,[2, 7])] ((8618775391/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb8 := (Bracket.fact (3,6,9) false) :: tb7
  have ht8 : AllHold (SFact.Holds W) tb8 :=
    List.forall_mem_cons.mpr ⟨hf7,ht7⟩
  have hf8 : SFact.Holds W (Bracket.fact (4,1,6) true) := by
    apply Bracket.fact_intro (4,1,6) true
    have hl := p.domain.abs_clearance (a := 4) (b := 1) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 1 6 false
            [(1,[7]), (1,[5, 6]), (-1,[5]), (-1,[3, 6])] ((-30174898821/500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb9 := (Bracket.fact (4,1,6) true) :: tb8
  have ht9 : AllHold (SFact.Holds W) tb9 :=
    List.forall_mem_cons.mpr ⟨hf8,ht8⟩
  have hf9 : SFact.Holds W (Bracket.fact (4,1,7) true) := by
    apply Bracket.fact_intro (4,1,7) true
    have hl := p.domain.abs_clearance (a := 4) (b := 1) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 1 7 false
            [(1,[9]), (1,[5, 8]), (-1,[5]), (-1,[3, 8])] ((-74419905513/500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb10 := (Bracket.fact (4,1,7) true) :: tb9
  have ht10 : AllHold (SFact.Holds W) tb10 :=
    List.forall_mem_cons.mpr ⟨hf9,ht9⟩
  have hf10 : SFact.Holds W (Bracket.fact (4,6,9) false) := by
    apply Bracket.fact_intro (4,6,9) false
    have hl := p.domain.abs_clearance (a := 4) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 6 9 true
            [(1,[6, 13]), (-1,[3, 6]), (-1,[13]), (-1,[7, 12]), (1,[7]), (1,[3, 12])] ((-20282553811/125000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb11 := (Bracket.fact (4,6,9) false) :: tb10
  have ht11 : AllHold (SFact.Holds W) tb11 :=
    List.forall_mem_cons.mpr ⟨hf10,ht10⟩
  have hf11 : SFact.Holds W (Bracket.fact (4,7,9) false) := by
    apply Bracket.fact_intro (4,7,9) false
    have hl := p.domain.abs_clearance (a := 4) (b := 7) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 7 9 true
            [(1,[8, 13]), (-1,[3, 8]), (-1,[13]), (-1,[9, 12]), (1,[9]), (1,[3, 12])] ((-121270993771/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb12 := (Bracket.fact (4,7,9) false) :: tb11
  have ht12 : AllHold (SFact.Holds W) tb12 :=
    List.forall_mem_cons.mpr ⟨hf11,ht11⟩
  have hf12 : SFact.Holds W (Bracket.fact (5,6,8) true) := by
    apply Bracket.fact_intro (5,6,8) true
    have hl := p.domain.abs_clearance (a := 5) (b := 6) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 6 8 false
            [(-1,[6, 11]), (1,[6]), (1,[4, 11]), (1,[7, 10]), (-1,[4, 7]), (-1,[10])] ((-26737345119/125000000000))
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
            [(-1,[8, 11]), (1,[8]), (1,[4, 11]), (1,[9, 10]), (-1,[4, 9]), (-1,[10])] ((29062162699/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb14 := (Bracket.fact (5,7,8) true) :: tb13
  have ht14 : AllHold (SFact.Holds W) tb14 :=
    List.forall_mem_cons.mpr ⟨hf13,ht13⟩
  have hf14 : SFact.Holds W (Bracket.fact (6,8,9) true) := by
    apply Bracket.fact_intro (6,8,9) true
    have hl := p.domain.abs_clearance (a := 6) (b := 8) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 6 8 9 false
            [(-1,[10, 13]), (1,[7, 10]), (1,[6, 13]), (1,[11, 12]), (-1,[6, 11]), (-1,[7, 12])] ((-25050091539/250000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb15 := (Bracket.fact (6,8,9) true) :: tb14
  have ht15 : AllHold (SFact.Holds W) tb15 :=
    List.forall_mem_cons.mpr ⟨hf14,ht14⟩
  let tb20 := (Bracket.fact (6,9,0) true) :: (Bracket.fact (6,8,0) false) :: (Bracket.fact (5,7,2) false) :: (Bracket.fact (7,9,8) false) :: (Bracket.fact (7,0,4) false) :: tb15
  have ht20 : AllHold (SFact.Holds W) tb20 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨4, .central true, .hull 4, .hull 5, false, false⟩, ⟨3, .central true, .hull 3, .hull 5, false, false⟩, ⟨1, .hull 4, .central true, .hull 3, false, false⟩, ⟨0, .central false, .hull 3, .hull 4, false, false⟩, ⟨0, .hull 6, .central false, .hull 5, false, true⟩]) ht15 (by rfl)
  exact ht20

def seeds : List Endpoint := [⟨148, false, (10814/15625)⟩, ⟨145, false, (216287509821/500000000000)⟩, ⟨139, false, (38334497907/62500000000)⟩, ⟨138, false, (327570921141/500000000000)⟩, ⟨358, false, (199467/500000)⟩, ⟨134, false, (847617/1000000)⟩, ⟨128, false, (804939920121/1000000000000)⟩, ⟨258, false, (793975364847/1000000000000)⟩, ⟨124, false, (847617/1000000)⟩, ⟨123, false, (155238510699/250000000000)⟩, ⟨234, false, (155238510699/250000000000)⟩, ⟨18, false, (697811/1000000)⟩, ⟨14, false, (697811/1000000)⟩, ⟨45, false, (19199793873/31250000000)⟩, ⟨38, false, (130325083377/250000000000)⟩, ⟨13, false, (604207330271/1000000000000)⟩, ⟨35, false, (865861/1000000)⟩, ⟨34, false, (798568940511/1000000000000)⟩, ⟨28, false, (31388237869/62500000000)⟩, ⟨25, false, (324093369719/500000000000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (326444348381/1000000000000)⟩, ⟨478, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨456, true, (31801208651/250000000000)⟩, ⟨145, true, (152383/1000000)⟩, ⟨378, true, (93/1000)⟩, ⟨368, true, (279/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨138, true, (279/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (300533/500000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (283712490179/500000000000)⟩, ⟨345, true, (134139/1000000)⟩, ⟨278, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (279/1000)⟩, ⟨128, true, (347/500)⟩, ⟨127, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨125, true, (29696943361/62500000000)⟩, ⟨248, true, (279/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (80840580463/125000000000)⟩, ⟨245, true, (198169269919/1000000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨234, true, (279/1000)⟩, ⟨78, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (279/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨58, true, (208050477983/500000000000)⟩, ⟨56, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (279/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨35, true, (300533/500000)⟩, ⟨34, true, (12050206127/31250000000)⟩, ⟨28, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : MixedPlacement a h b c e f X) (hbox : Stage0.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (4,1,8) true (10814/15625) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 1 8 true
              [(-1,[11]), (-1,[5, 10]), (1,[5]), (1,[3, 10])] ((10814/15625))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,5,1) true (216287509821/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 5 1 true
              [(1,[4, 5]), (-1,[3, 4]), (-1,[5]), (1,[])] ((216287509821/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,1,9) false (38334497907/62500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 1 9 false
              [(1,[2, 13]), (1,[5, 12]), (-1,[2, 5])] ((38334497907/62500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,1,8) false (327570921141/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 1 8 false
              [(1,[2, 11]), (1,[5, 10]), (-1,[2, 5])] ((327570921141/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,8) false (199467/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 8 false
              [(-1,[4, 11]), (1,[2, 11]), (1,[10]), (-1,[2])] ((199467/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,1) true (847617/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 1 true
              [(1,[5]), (-1,[2, 5]), (1,[2, 3])] ((847617/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,1,8) false (804939920121/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 1 8 false
              [(1,[1, 11]), (1,[5, 10]), (-1,[1, 5])] ((804939920121/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,8) false (793975364847/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 5 8 false
              [(-1,[4, 11]), (1,[1, 11]), (1,[10]), (-1,[1])] ((793975364847/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,1) true (847617/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 1 true
              [(1,[5]), (-1,[1, 5]), (1,[1, 3])] ((847617/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,1) true (155238510699/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 3 1 true
              [(1,[2, 5]), (-1,[1, 5])] ((155238510699/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,4) true (155238510699/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 3 4 true
              [(1,[2, 3]), (-1,[1, 3])] ((155238510699/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,1,8) false (697811/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 1 8 false
              [(1,[5, 10]), (-1,[0, 10])] ((697811/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,1) true (697811/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 4 1 true
              [(1,[5]), (-1,[0])] ((697811/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,5) true (19199793873/31250000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 4 5 true
              [(1,[]), (-1,[0]), (-1,[3, 4]), (1,[0, 4])] ((19199793873/31250000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,8) true (130325083377/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 8 true
              [(1,[2, 11]), (-1,[0, 2]), (1,[0, 10])] ((130325083377/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,1) true (604207330271/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 1 true
              [(1,[2, 5]), (-1,[0, 2])] ((604207330271/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,5) true (865861/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 5 true
              [(1,[2]), (-1,[0, 2]), (1,[0, 4])] ((865861/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,4) true (798568940511/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 4 true
              [(1,[2, 3]), (-1,[0, 2]), (1,[0])] ((798568940511/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,8) true (31388237869/62500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 8 true
              [(1,[1, 11]), (-1,[0, 1]), (1,[0, 10])] ((31388237869/62500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,5) true (324093369719/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 5 true
              [(1,[1]), (-1,[0, 1]), (1,[0, 4])] ((324093369719/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cost_seed p.domain hs (1,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (5,1,8) true (326444348381/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 1 8 false
              [(1,[4, 11]), (1,[5, 10]), (-1,[4, 5]), (-1,[10])] ((-326444348381/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (4,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (4,5,6) true (31801208651/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 5 6 false
              [(-1,[4, 7]), (1,[3, 4]), (1,[7]), (1,[6]), (-1,[]), (-1,[3, 6])] ((-31801208651/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (4,5,1) true (152383/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 5 1 false
              [(-1,[4, 5]), (1,[3, 4]), (1,[5]), (-1,[])] ((-152383/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,5,1) true (300533/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 1 false
              [(-1,[4, 5]), (1,[2, 5]), (-1,[2])] ((-300533/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,4,1) true (283712490179/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 1 false
              [(-1,[5]), (1,[2, 5]), (-1,[2, 3])] ((-283712490179/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,4,5) true (134139/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 5 false
              [(-1,[]), (1,[2]), (1,[3, 4]), (-1,[2, 3])] ((-134139/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,9) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,8) false [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,7) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,5,1) true (29696943361/62500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 5 1 false
              [(-1,[4, 5]), (1,[1, 5]), (-1,[1])] ((-29696943361/62500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,4,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,4,1) true (80840580463/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 1 false
              [(-1,[5]), (1,[1, 5]), (-1,[1, 3])] ((-80840580463/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (2,4,5) true (198169269919/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 5 false
              [(-1,[]), (1,[1]), (1,[3, 4]), (-1,[1, 3])] ((-198169269919/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,1) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,7) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,5,8) false (208050477983/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 5 8 true
              [(1,[4, 11]), (-1,[0, 4]), (-1,[10]), (1,[0, 10])] ((-208050477983/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,5,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,1) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,3,5) true (300533/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 5 false
              [(-1,[2]), (1,[0, 2]), (-1,[0, 4])] ((-300533/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,3,4) true (12050206127/31250000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 4 false
              [(-1,[2, 3]), (1,[0, 2]), (-1,[0])] ((-12050206127/31250000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def rel : Relation := Relation.fan (0,4,5) 6
def clause : Clause := [[(1,[45]), (-1,[46]), (-1,[456]), (-1,[56])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C0

namespace C1
def rel : Relation := Relation.fan (2,1,8) 7
def clause : Clause := [[(1,[128]), (-1,[127]), (-1,[178]), (-1,[278])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.plucker ⟨0,3,4,5,6⟩
def clause : Clause := [[(-1,[34, 56]), (-1,[35, 46]), (1,[36, 45])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.plucker ⟨2,4,5,1,8⟩
def clause : Clause := [[(-1,[245, 128]), (1,[124, 258]), (-1,[248, 125])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨3,0,4,5,8⟩
def clause : Clause := [[(1,[34, 358]), (-1,[35, 348]), (-1,[38, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨3,5,1,6,8⟩
def clause : Clause := [[(-1,[135, 368]), (1,[356, 138]), (-1,[358, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨5,3,4,1,9⟩
def clause : Clause := [[(-1,[345, 159]), (-1,[135, 459]), (1,[359, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨1,2,3,4,6⟩
def clause : Clause := [[(1,[123, 146]), (-1,[124, 136]), (-1,[126, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨1,2,3,5,6⟩
def clause : Clause := [[(1,[123, 156]), (-1,[125, 136]), (-1,[126, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨1,2,3,6,8⟩
def clause : Clause := [[(1,[123, 168]), (-1,[126, 138]), (-1,[128, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨7,0,2,1,8⟩
def clause : Clause := [[(1,[27, 178]), (-1,[17, 278]), (-1,[78, 127])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.plucker ⟨8,0,2,5,7⟩
def clause : Clause := [[(1,[28, 578]), (-1,[58, 278]), (-1,[78, 258])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.plucker ⟨8,2,4,5,1⟩
def clause : Clause := [[(-1,[248, 158]), (1,[258, 148]), (-1,[128, 458])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.six 0 6 2 4 1 8
def clause : Clause := [[(1,[124, 68]), (-1,[148, 26]), (-1,[128, 46]), (-1,[248, 16])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.six 0 7 2 4 1 8
def clause : Clause := [[(-1,[124, 78]), (-1,[148, 27]), (1,[128, 47]), (-1,[248, 17])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.six 0 8 2 3 1 6
def clause : Clause := [[(-1,[123, 68]), (-1,[136, 28]), (-1,[126, 38]), (1,[236, 18])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.six 0 8 2 1 6 7
def clause : Clause := [[(-1,[126, 78]), (-1,[167, 28]), (1,[267, 18]), (-1,[127, 68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.six 2 6 3 5 1 9
def clause : Clause := [[(-1,[135, 269]), (-1,[159, 236]), (1,[139, 256]), (-1,[359, 126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.six 2 7 3 4 5 1
def clause : Clause := [[(-1,[345, 127]), (-1,[145, 237]), (-1,[135, 247]), (1,[134, 257])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.six 2 8 0 3 1 7
def clause : Clause := [[(-1,[13, 278]), (-1,[137, 28]), (-1,[17, 238]), (1,[37, 128])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.six 3 1 0 4 5 6
def clause : Clause := [[(-1,[45, 136]), (1,[456, 13]), (-1,[56, 134]), (-1,[46, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.six 5 6 2 4 1 8
def clause : Clause := [[(1,[124, 568]), (-1,[148, 256]), (-1,[128, 456]), (-1,[248, 156])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.affine (0,2,7,8)
def clause : Clause := [[(-1,[27]), (-1,[78]), (1,[28]), (-1,[278])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.affine (0,3,4,7)
def clause : Clause := [[(1,[34]), (-1,[47]), (-1,[37]), (-1,[347])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.affine (0,4,5,6)
def clause : Clause := [[(1,[45]), (-1,[56]), (-1,[46]), (-1,[456])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.affine (0,4,1,6)
def clause : Clause := [[(1,[14]), (-1,[16]), (-1,[46]), (-1,[146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.affine (0,5,6,8)
def clause : Clause := [[(-1,[56]), (-1,[68]), (1,[58]), (-1,[568])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.affine (0,1,6,8)
def clause : Clause := [[(-1,[16]), (-1,[68]), (1,[18]), (-1,[168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.affine (2,3,1,6)
def clause : Clause := [[(1,[123]), (-1,[126]), (-1,[236]), (-1,[136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.affine (2,5,7,8)
def clause : Clause := [[(-1,[257]), (-1,[278]), (1,[258]), (-1,[578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.affine (2,1,6,7)
def clause : Clause := [[(-1,[126]), (-1,[267]), (1,[127]), (-1,[167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def terms : SignedPoly := earSupportTerms (5,4,8,3,0) false (20164/15625)
def clause : Clause := [(terms.index facts).getD []]
end C31

namespace C32
def terms : SignedPoly := [((-10137/20000),[]), (1,[(2,8,1)]), (-1,[(8,6,7)]), (-1,[(1,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C32

namespace C33
def rel : Relation := Relation.fan (0,2,8) 7
def clause : Clause := [[(1,[28]), (-1,[27]), (-1,[278]), (-1,[78])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.fan (0,3,1) 6
def clause : Clause := [[(1,[13]), (-1,[36]), (-1,[136]), (-1,[16])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.fan (0,4,1) 6
def clause : Clause := [[(1,[14]), (-1,[46]), (-1,[146]), (-1,[16])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.fan (0,1,7) 6
def clause : Clause := [[(1,[17]), (-1,[16]), (-1,[167]), (-1,[67])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.fan (2,3,1) 6
def clause : Clause := [[(1,[123]), (-1,[236]), (-1,[136]), (-1,[126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C37

namespace C38
def rel : Relation := Relation.fan (2,5,8) 7
def clause : Clause := [[(1,[258]), (-1,[257]), (-1,[578]), (-1,[278])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C38

namespace C39
def rel : Relation := Relation.fan (2,1,7) 6
def clause : Clause := [[(1,[127]), (-1,[126]), (-1,[167]), (-1,[267])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C39

namespace C40
def rel : Relation := Relation.fan (2,1,9) 6
def clause : Clause := [[(1,[129]), (-1,[126]), (-1,[169]), (-1,[269])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C40

namespace C41
def rel : Relation := Relation.fan (3,6,8) 7
def clause : Clause := [[(1,[368]), (-1,[367]), (-1,[678]), (-1,[378])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C41

namespace C42
def rel : Relation := Relation.plucker ⟨2,0,4,1,8⟩
def clause : Clause := [[(1,[24, 128]), (-1,[12, 248]), (-1,[28, 124])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C42

namespace C43
def rel : Relation := Relation.plucker ⟨1,2,6,7,8⟩
def clause : Clause := [[(-1,[126, 178]), (1,[127, 168]), (-1,[128, 167])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C43

namespace C44
def rel : Relation := Relation.plucker ⟨6,2,3,1,8⟩
def clause : Clause := [[(1,[236, 168]), (-1,[126, 368]), (-1,[268, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C44

namespace C45
def rel : Relation := Relation.plucker ⟨7,2,4,1,8⟩
def clause : Clause := [[(-1,[247, 178]), (1,[127, 478]), (-1,[278, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C45

namespace C46
def rel : Relation := Relation.six 2 8 3 5 1 6
def clause : Clause := [[(-1,[135, 268]), (-1,[156, 238]), (-1,[136, 258]), (1,[356, 128])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C46

namespace C47
def rel : Relation := Relation.six 3 1 0 2 7 8
def clause : Clause := [[(1,[27, 138]), (-1,[278, 13]), (-1,[78, 123]), (-1,[28, 137])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C47

namespace C48
def rel : Relation := Relation.affine (0,2,5,6)
def clause : Clause := [[(1,[25]), (-1,[56]), (-1,[26]), (-1,[256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C48

namespace C49
def rel : Relation := Relation.affine (2,4,7,8)
def clause : Clause := [[(-1,[247]), (-1,[278]), (1,[248]), (-1,[478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C49

namespace C50
def rel : Relation := Relation.fan (0,2,5) 6
def clause : Clause := [[(1,[25]), (-1,[26]), (-1,[256]), (-1,[56])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C50

namespace C51
def rel : Relation := Relation.plucker ⟨0,2,4,5,6⟩
def clause : Clause := [[(-1,[24, 56]), (-1,[25, 46]), (1,[26, 45])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C51

namespace C52
def rel : Relation := Relation.affine (0,3,7,8)
def clause : Clause := [[(-1,[37]), (-1,[78]), (1,[38]), (-1,[378])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C52

namespace C53
def rel : Relation := Relation.fan (0,2,9) 6
def clause : Clause := [[(1,[29]), (-1,[26]), (-1,[269]), (-1,[69])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C53

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause]
theorem clauses_hold (p : MixedPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel true (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel false (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel true (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel true (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel true (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel true (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel true (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel false (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel false (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel true (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel false (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel true (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel true (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel false (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel false (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel false (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel false (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel true (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel false (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel false (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel false (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel true (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel false (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel true (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel true (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel true (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel true (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel true (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel true (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel true (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel true (by decide) (by decide +kernel)),
    ear_support_clause hs 5 4 8 3 0 false (38/125) (38/125) (66/125) (20164/15625) (by decide +kernel) (by norm_num)
      (square_floor hs (5,4,8) false (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (5,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (4,8,3) false (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (4,8,3) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (8,3,0) false (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (8,3,0) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]))) (by decide +kernel),
    signed_clause hs C32.terms (by
      have hS := p.triangle_spread (i := 1) (j := 3) (k := 7) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 2) (b := 8) (c := 1) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 2) (b := 8) (c := 1) (x := 7) hs (by decide +kernel)) (Or.inr ⟨Bracket.read_sound (b := (6,7,2)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,8)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,1)) (sg := true) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 8)|+|sarea (W 6) (W 7) (W 1)| ≤ sarea (W 2) (W 8) (W 1) at hS
      have hb : 0 < sarea (W 6) (W 7) (W 8) := Bracket.read_sound (b := (6,7,8)) (sg := true) hs (by decide +kernel)
      have hc : 0 < sarea (W 6) (W 7) (W 1) := Bracket.read_sound (b := (6,7,1)) (sg := true) hs (by decide +kernel)
      rw [abs_of_pos hb,abs_of_pos hc] at hS
      norm_num [C32.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 8) (W 6) (W 7),sarea_cycle (W 1) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel true (by decide) (by decide +kernel)),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel true (by decide) (by decide +kernel)),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel true (by decide) (by decide +kernel)),
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel false (by decide) (by decide +kernel)),
    (by rw [← C37.index_eq]; exact equation_clause hs C37.rel true (by decide) (by decide +kernel)),
    (by rw [← C38.index_eq]; exact equation_clause hs C38.rel false (by decide) (by decide +kernel)),
    (by rw [← C39.index_eq]; exact equation_clause hs C39.rel false (by decide) (by decide +kernel)),
    (by rw [← C40.index_eq]; exact equation_clause hs C40.rel false (by decide) (by decide +kernel)),
    (by rw [← C41.index_eq]; exact equation_clause hs C41.rel false (by decide) (by decide +kernel)),
    (by rw [← C42.index_eq]; exact equation_clause hs C42.rel true (by decide) (by decide +kernel)),
    (by rw [← C43.index_eq]; exact equation_clause hs C43.rel false (by decide) (by decide +kernel)),
    (by rw [← C44.index_eq]; exact equation_clause hs C44.rel false (by decide) (by decide +kernel)),
    (by rw [← C45.index_eq]; exact equation_clause hs C45.rel false (by decide) (by decide +kernel)),
    (by rw [← C46.index_eq]; exact equation_clause hs C46.rel false (by decide) (by decide +kernel)),
    (by rw [← C47.index_eq]; exact equation_clause hs C47.rel false (by decide) (by decide +kernel)),
    (by rw [← C48.index_eq]; exact equation_clause hs C48.rel true (by decide) (by decide +kernel)),
    (by rw [← C49.index_eq]; exact equation_clause hs C49.rel true (by decide) (by decide +kernel)),
    (by rw [← C50.index_eq]; exact equation_clause hs C50.rel true (by decide) (by decide +kernel)),
    (by rw [← C51.index_eq]; exact equation_clause hs C51.rel true (by decide) (by decide +kernel)),
    (by rw [← C52.index_eq]; exact equation_clause hs C52.rel false (by decide) (by decide +kernel)),
    (by rw [← C53.index_eq]; exact equation_clause hs C53.rel true (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [61, 60, 26], ⟨45, true, (78301/250000)⟩⟩, ⟨.polynomial 0, [14, 62, 61], ⟨456, false, (214197/500000)⟩⟩, ⟨.polynomial 1, [8, 45, 41], ⟨178, false, (21647/50000)⟩⟩, ⟨.polynomial 2, [68, 63, 67, 64, 16], ⟨36, true, (149351/1000000)⟩⟩, ⟨.polynomial 3, [53, 46, 50, 49, 12], ⟨258, true, (159327/500000)⟩⟩, ⟨.polynomial 4, [69, 40, 67, 43, 22], ⟨358, true, (116863/1000000)⟩⟩, ⟨.polynomial 5, [40, 35, 0, 39, 9], ⟨356, true, (3407/12500)⟩⟩, ⟨.polynomial 6, [45, 28, 41, 31, 8], ⟨359, true, (79031/500000)⟩⟩]
def state0 : List Endpoint := [⟨359, true, (79031/500000)⟩, ⟨356, true, (3407/12500)⟩, ⟨358, true, (116863/1000000)⟩, ⟨258, true, (159327/500000)⟩, ⟨36, true, (149351/1000000)⟩, ⟨178, false, (21647/50000)⟩, ⟨456, false, (214197/500000)⟩, ⟨45, true, (78301/250000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 7, [56, 41, 52, 45, 17], ⟨146, true, (90921/500000)⟩⟩, ⟨.polynomial 8, [54, 42, 53, 43, 18], ⟨156, true, (5037/31250)⟩⟩, ⟨.polynomial 9, [54, 41, 52, 43, 19], ⟨168, true, (5829/40000)⟩⟩, ⟨.polynomial 10, [68, 50, 65, 54, 8], ⟨27, true, (14983/125000)⟩⟩, ⟨.polynomial 11, [71, 51, 66, 7, 30], ⟨578, true, (68031/500000)⟩⟩, ⟨.polynomial 12, [59, 35, 55, 38, 20], ⟨148, true, (196001/1000000)⟩⟩, ⟨.polynomial 13, [0, 81, 56, 75, 60, 72, 22], ⟨68, true, (64131/500000)⟩⟩, ⟨.polynomial 14, [63, 69, 1, 3, 61, 72, 21], ⟨47, true, (200611/1000000)⟩⟩]
def state1 : List Endpoint := [⟨47, true, (200611/1000000)⟩, ⟨68, true, (64131/500000)⟩, ⟨148, true, (196001/1000000)⟩, ⟨578, true, (68031/500000)⟩, ⟨27, true, (14983/125000)⟩, ⟨168, true, (5829/40000)⟩, ⟨156, true, (5037/31250)⟩, ⟨146, true, (90921/500000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 15, [68, 1, 49, 82, 60, 78, 27], ⟨236, true, (7853/62500)⟩⟩, ⟨.polynomial 16, [61, 71, 37, 83, 60, 2, 28], ⟨267, true, (100859/1000000)⟩⟩, ⟨.polynomial 17, [52, 58, 39, 1, 10, 62, 20], ⟨256, true, (67077/500000)⟩⟩, ⟨.polynomial 18, [57, 62, 46, 70, 53, 66, 24], ⟨257, true, (6341/50000)⟩⟩, ⟨.polynomial 19, [83, 59, 52, 86, 77, 70, 26], ⟨37, true, (1511/15625)⟩⟩, ⟨.polynomial 20, [20, 54, 81, 58, 82, 55, 36], ⟨456, true, (228063/1000000)⟩⟩, ⟨.polynomial 21, [8, 3, 64, 0, 68, 12, 30], ⟨568, true, (135403/500000)⟩⟩, ⟨.polynomial 22, [11, 77, 62], ⟨28, true, (38233/125000)⟩⟩]
def state2 : List Endpoint := [⟨28, true, (38233/125000)⟩, ⟨568, true, (135403/500000)⟩, ⟨456, true, (228063/1000000)⟩, ⟨37, true, (1511/15625)⟩, ⟨257, true, (6341/50000)⟩, ⟨256, true, (67077/500000)⟩, ⟨267, true, (100859/1000000)⟩, ⟨236, true, (7853/62500)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 23, [3, 8, 60], ⟨34, true, (78063/200000)⟩⟩, ⟨.polynomial 24, [86, 85, 3], ⟨45, true, (414063/1000000)⟩⟩, ⟨.polynomial 25, [87, 84, 17], ⟨14, true, (183921/500000)⟩⟩, ⟨.polynomial 26, [87, 12, 4], ⟨58, true, (123017/250000)⟩⟩, ⟨.polynomial 27, [86, 13, 17], ⟨18, true, (366987/1000000)⟩⟩, ⟨.polynomial 28, [12, 73, 62], ⟨123, true, (9739/31250)⟩⟩, ⟨.polynomial 29, [10, 69, 17], ⟨258, true, (177941/500000)⟩⟩, ⟨.polynomial 30, [75, 13, 51], ⟨127, true, (286859/1000000)⟩⟩]
def state3 : List Endpoint := [⟨127, true, (286859/1000000)⟩, ⟨258, true, (177941/500000)⟩, ⟨123, true, (9739/31250)⟩, ⟨18, true, (366987/1000000)⟩, ⟨58, true, (123017/250000)⟩, ⟨14, true, (183921/500000)⟩, ⟨45, true, (414063/1000000)⟩, ⟨34, true, (78063/200000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def kept4 : List Endpoint := [⟨127, true, (286859/1000000)⟩, ⟨258, true, (177941/500000)⟩, ⟨123, true, (9739/31250)⟩, ⟨18, true, (366987/1000000)⟩, ⟨58, true, (123017/250000)⟩, ⟨14, true, (183921/500000)⟩, ⟨45, true, (414063/1000000)⟩, ⟨34, true, (78063/200000)⟩, ⟨28, true, (38233/125000)⟩, ⟨456, true, (228063/1000000)⟩, ⟨257, true, (6341/50000)⟩, ⟨256, true, (67077/500000)⟩, ⟨148, true, (196001/1000000)⟩, ⟨27, true, (14983/125000)⟩, ⟨156, true, (5037/31250)⟩, ⟨146, true, (90921/500000)⟩, ⟨356, true, (3407/12500)⟩, ⟨36, true, (149351/1000000)⟩, ⟨456, false, (214197/500000)⟩, ⟨148, false, (10814/15625)⟩, ⟨145, false, (216287509821/500000000000)⟩, ⟨139, false, (38334497907/62500000000)⟩, ⟨138, false, (327570921141/500000000000)⟩, ⟨358, false, (199467/500000)⟩, ⟨128, false, (804939920121/1000000000000)⟩, ⟨258, false, (793975364847/1000000000000)⟩, ⟨124, false, (847617/1000000)⟩, ⟨234, false, (155238510699/250000000000)⟩, ⟨14, false, (697811/1000000)⟩, ⟨45, false, (19199793873/31250000000)⟩, ⟨38, false, (130325083377/250000000000)⟩, ⟨13, false, (604207330271/1000000000000)⟩, ⟨35, false, (865861/1000000)⟩, ⟨28, false, (31388237869/62500000000)⟩, ⟨25, false, (324093369719/500000000000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (326444348381/1000000000000)⟩, ⟨478, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨378, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (300533/500000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (283712490179/500000000000)⟩, ⟨278, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (279/1000)⟩, ⟨128, true, (347/500)⟩, ⟨126, true, (93/1000)⟩, ⟨248, true, (279/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (80840580463/125000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (93/1000)⟩, ⟨234, true, (279/1000)⟩, ⟨78, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (300533/500000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked4 : references state3 [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 12, 13, 18, 20, 22, 23, 25, 28, 30, 32, 33, 34, 35, 36, 38, 39, 40, 42, 44, 45, 46, 47, 48, 50, 51, 52, 53, 54, 55, 56, 57, 60, 62, 64, 65, 66, 67, 68, 69, 71, 72, 73, 74, 76, 78, 79, 80, 82, 83, 85, 86, 87, 88, 90, 92, 93, 96, 99, 100, 101] = some kept4 := by decide +kernel

def steps4 : List Step := [⟨.barycentric ⟨(0,2,5), 6, 1,9, true⟩, [34, 11, 64, 67, 62, 51, 36], ⟨169, true, (59843/500000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 7, 2,1, false⟩, [34, 50, 61, 14, 69, 25], ⟨127, false, (306/625)⟩⟩, ⟨.barycentric ⟨(0,2,8), 7, 4,1, false⟩, [35, 51, 62, 15, 7, 58, 14], ⟨147, true, (38911/125000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 7, 5,8, true⟩, [36, 52, 63, 16, 7, 4], ⟨578, true, (4907/31250)⟩⟩, ⟨.barycentric ⟨(0,2,8), 7, 1,8, true⟩, [37, 53, 64, 17, 7, 56], ⟨178, true, (98237/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 3,8, true⟩, [37, 21, 69, 22, 35, 28], ⟨368, false, (222101/500000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 0,3, false⟩, [35, 15, 70, 71, 13, 72], ⟨36, true, (9379/62500)⟩⟩, ⟨.barycentric ⟨(0,4,1), 6, 2,3, false⟩, [35, 22, 70, 72, 76, 66, 9], ⟨236, true, (146929/1000000)⟩⟩]
def state4 : List Endpoint := [⟨236, true, (146929/1000000)⟩, ⟨36, true, (9379/62500)⟩, ⟨368, false, (222101/500000)⟩, ⟨178, true, (98237/500000)⟩, ⟨578, true, (4907/31250)⟩, ⟨147, true, (38911/125000)⟩, ⟨127, false, (306/625)⟩, ⟨169, true, (59843/500000)⟩] ++ kept4
theorem checked4 : replayWithCorners facts clauses kept4 steps4 = some state4 := by
  decide +kernel

def steps5 : List Step := [⟨.barycentric ⟨(0,4,1), 6, 2,7, false⟩, [36, 23, 71, 73, 21, 63, 8], ⟨267, true, (31459/250000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 6, 2,8, false⟩, [37, 24, 72, 74, 17, 63, 61], ⟨268, true, (341309/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 6, 7,8, false⟩, [38, 25, 73, 75, 70, 48, 5], ⟨678, true, (10679/100000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 0,6, true⟩, [38, 58, 66, 69, 78, 4, 76], ⟨67, true, (50773/500000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 4,1, false⟩, [10, 47, 3, 65, 68, 9], ⟨146, true, (7279/40000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 1,8, true⟩, [11, 48, 4, 66, 65, 8], ⟨168, true, (84573/500000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 6, 1,8, false⟩, [38, 0, 4, 67, 38], ⟨168, false, (370631/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,6), 7, 0,2, false⟩, [9, 4, 56, 57, 84, 82, 23], ⟨27, true, (68783/500000)⟩⟩]
def state5 : List Endpoint := [⟨27, true, (68783/500000)⟩, ⟨168, false, (370631/1000000)⟩, ⟨168, true, (84573/500000)⟩, ⟨146, true, (7279/40000)⟩, ⟨67, true, (50773/500000)⟩, ⟨678, true, (10679/100000)⟩, ⟨268, true, (341309/1000000)⟩, ⟨267, true, (31459/250000)⟩] ++ state4
theorem checked5 : replayWithCorners facts clauses state4 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.polynomial 31, [22, 48], ⟨345, true, (68123/500000)⟩⟩, ⟨.polynomial 32, [52, 6], ⟨128, true, (8833/12500)⟩⟩, ⟨.polynomial 33, [2, 78, 67], ⟨28, true, (161783/500000)⟩⟩, ⟨.polynomial 34, [12, 82, 63], ⟨13, true, (5251/15625)⟩⟩, ⟨.polynomial 35, [85, 83, 7], ⟨14, true, (14719/40000)⟩⟩, ⟨.polynomial 36, [84, 9, 56], ⟨17, true, (143773/500000)⟩⟩, ⟨.polynomial 37, [14, 75, 66], ⟨123, true, (332929/1000000)⟩⟩, ⟨.polynomial 38, [33, 72, 19], ⟨258, true, (94211/250000)⟩⟩]
def state6 : List Endpoint := [⟨258, true, (94211/250000)⟩, ⟨123, true, (332929/1000000)⟩, ⟨17, true, (143773/500000)⟩, ⟨14, true, (14719/40000)⟩, ⟨13, true, (5251/15625)⟩, ⟨28, true, (161783/500000)⟩, ⟨128, true, (8833/12500)⟩, ⟨345, true, (68123/500000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.polynomial 39, [77, 15, 59], ⟨127, true, (77959/250000)⟩⟩, ⟨.polynomial 1, [49, 0, 74], ⟨178, false, (50013/125000)⟩⟩, ⟨.polynomial 40, [79, 76, 25], ⟨129, true, (152843/500000)⟩⟩, ⟨.polynomial 41, [69, 68, 16], ⟨368, true, (29279/100000)⟩⟩, ⟨.polynomial 42, [96, 82, 9, 84, 52], ⟨24, true, (146101/500000)⟩⟩, ⟨.polynomial 6, [12, 65, 74, 68, 49], ⟨359, true, (31703/200000)⟩⟩, ⟨.polynomial 43, [83, 25, 12, 65, 28], ⟨168, true, (171547/1000000)⟩⟩, ⟨.polynomial 44, [84, 3, 21, 75, 16], ⟨236, true, (15911/100000)⟩⟩]
def state7 : List Endpoint := [⟨236, true, (15911/100000)⟩, ⟨168, true, (171547/1000000)⟩, ⟨359, true, (31703/200000)⟩, ⟨24, true, (146101/500000)⟩, ⟨368, true, (29279/100000)⟩, ⟨129, true, (152843/500000)⟩, ⟨178, false, (50013/125000)⟩, ⟨127, true, (77959/250000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def kept8 : List Endpoint := [⟨236, true, (15911/100000)⟩, ⟨168, true, (171547/1000000)⟩, ⟨359, true, (31703/200000)⟩, ⟨24, true, (146101/500000)⟩, ⟨129, true, (152843/500000)⟩, ⟨178, false, (50013/125000)⟩, ⟨127, true, (77959/250000)⟩, ⟨258, true, (94211/250000)⟩, ⟨123, true, (332929/1000000)⟩, ⟨17, true, (143773/500000)⟩, ⟨14, true, (14719/40000)⟩, ⟨13, true, (5251/15625)⟩, ⟨28, true, (161783/500000)⟩, ⟨128, true, (8833/12500)⟩, ⟨146, true, (7279/40000)⟩, ⟨268, true, (341309/1000000)⟩, ⟨36, true, (9379/62500)⟩, ⟨178, true, (98237/500000)⟩, ⟨147, true, (38911/125000)⟩, ⟨127, false, (306/625)⟩, ⟨45, true, (414063/1000000)⟩, ⟨156, true, (5037/31250)⟩, ⟨456, false, (214197/500000)⟩, ⟨148, false, (10814/15625)⟩, ⟨145, false, (216287509821/500000000000)⟩, ⟨139, false, (38334497907/62500000000)⟩, ⟨138, false, (327570921141/500000000000)⟩, ⟨358, false, (199467/500000)⟩, ⟨128, false, (804939920121/1000000000000)⟩, ⟨258, false, (793975364847/1000000000000)⟩, ⟨124, false, (847617/1000000)⟩, ⟨234, false, (155238510699/250000000000)⟩, ⟨14, false, (697811/1000000)⟩, ⟨45, false, (19199793873/31250000000)⟩, ⟨38, false, (130325083377/250000000000)⟩, ⟨13, false, (604207330271/1000000000000)⟩, ⟨35, false, (865861/1000000)⟩, ⟨28, false, (31388237869/62500000000)⟩, ⟨25, false, (324093369719/500000000000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (326444348381/1000000000000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨378, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (300533/500000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (283712490179/500000000000)⟩, ⟨278, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨248, true, (279/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (80840580463/125000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (93/1000)⟩, ⟨78, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (300533/500000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked8 : references state7 [0, 1, 2, 3, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 19, 22, 25, 27, 29, 30, 38, 46, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 85, 86, 87, 88, 89, 90, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101] = some kept8 := by decide +kernel

def steps8 : List Step := [⟨.polynomial 10, [9, 52, 60, 6, 5], ⟨27, true, (3483/25000)⟩⟩, ⟨.polynomial 45, [57, 18, 53, 19, 20], ⟨478, true, (96449/1000000)⟩⟩, ⟨.polynomial 12, [57, 43, 15, 45, 31], ⟨148, true, (197481/1000000)⟩⟩, ⟨.polynomial 13, [0, 70, 16, 68, 58, 66, 33], ⟨68, true, (129811/1000000)⟩⟩, ⟨.polynomial 14, [61, 64, 1, 3, 59, 13, 32], ⟨47, true, (104283/500000)⟩⟩, ⟨.polynomial 17, [53, 58, 45, 5, 7, 59, 30], ⟨256, true, (139297/1000000)⟩⟩, ⟨.polynomial 19, [17, 58, 52, 18, 15, 64, 34], ⟨37, true, (109433/1000000)⟩⟩, ⟨.polynomial 46, [55, 22, 28, 65, 54, 14, 35], ⟨356, true, (9907/31250)⟩⟩]
def state8 : List Endpoint := [⟨356, true, (9907/31250)⟩, ⟨37, true, (109433/1000000)⟩, ⟨256, true, (139297/1000000)⟩, ⟨47, true, (104283/500000)⟩, ⟨68, true, (129811/1000000)⟩, ⟨148, true, (197481/1000000)⟩, ⟨478, true, (96449/1000000)⟩, ⟨27, true, (3483/25000)⟩] ++ kept8
theorem checked8 : replayWithCorners facts clauses kept8 steps8 = some state8 := by
  decide +kernel

def steps9 : List Step := [⟨.polynomial 47, [60, 19, 68, 16, 20, 54, 34], ⟨27, true, (140897/1000000)⟩⟩, ⟨.polynomial 20, [29, 56, 73, 60, 74, 57, 44], ⟨456, true, (243587/1000000)⟩⟩, ⟨.polynomial 20, [30, 57, 74, 61, 75, 58, 32], ⟨13, true, (85889/250000)⟩⟩, ⟨.polynomial 48, [78, 75, 5], ⟨25, true, (325297/1000000)⟩⟩, ⟨.polynomial 22, [3, 72, 64], ⟨28, true, (326897/1000000)⟩⟩, ⟨.polynomial 23, [6, 8, 63], ⟨34, true, (410999/1000000)⟩⟩, ⟨.polynomial 24, [79, 78, 4], ⟨45, true, (429587/1000000)⟩⟩, ⟨.polynomial 27, [78, 11, 16], ⟨18, true, (197179/500000)⟩⟩]
def state9 : List Endpoint := [⟨18, true, (197179/500000)⟩, ⟨45, true, (429587/1000000)⟩, ⟨34, true, (410999/1000000)⟩, ⟨28, true, (326897/1000000)⟩, ⟨25, true, (325297/1000000)⟩, ⟨13, true, (85889/250000)⟩, ⟨456, true, (243587/1000000)⟩, ⟨27, true, (140897/1000000)⟩] ++ state8
theorem checked9 : replayWithCorners facts clauses state8 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.polynomial 49, [72, 68, 14], ⟨248, true, (282449/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 1,9, true⟩, [55, 11, 81, 84, 79, 21, 57], ⟨169, true, (24703/200000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 7, 4,1, false⟩, [55, 70, 78, 9, 28, 75, 15], ⟨147, true, (78061/250000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 7, 1,8, true⟩, [56, 71, 79, 10, 3, 32], ⟨178, true, (203883/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 3,8, true⟩, [56, 12, 84, 36, 54, 47], ⟨368, false, (222051/500000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 0,2, false⟩, [54, 11, 85, 86, 24, 9], ⟨26, true, (9347/100000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 0,3, false⟩, [55, 12, 86, 87, 8, 88], ⟨36, true, (30639/200000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 6, 2,7, false⟩, [55, 37, 86, 88, 14, 79, 29], ⟨267, true, (26931/200000)⟩⟩]
def state10 : List Endpoint := [⟨267, true, (26931/200000)⟩, ⟨36, true, (30639/200000)⟩, ⟨26, true, (9347/100000)⟩, ⟨368, false, (222051/500000)⟩, ⟨178, true, (203883/1000000)⟩, ⟨147, true, (78061/250000)⟩, ⟨169, true, (24703/200000)⟩, ⟨248, true, (282449/1000000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def kept11 : List Endpoint := [⟨267, true, (26931/200000)⟩, ⟨36, true, (30639/200000)⟩, ⟨26, true, (9347/100000)⟩, ⟨368, false, (222051/500000)⟩, ⟨178, true, (203883/1000000)⟩, ⟨147, true, (78061/250000)⟩, ⟨169, true, (24703/200000)⟩, ⟨248, true, (282449/1000000)⟩, ⟨45, true, (429587/1000000)⟩, ⟨28, true, (326897/1000000)⟩, ⟨13, true, (85889/250000)⟩, ⟨256, true, (139297/1000000)⟩, ⟨478, true, (96449/1000000)⟩, ⟨24, true, (146101/500000)⟩, ⟨128, true, (8833/12500)⟩, ⟨146, true, (7279/40000)⟩, ⟨127, false, (306/625)⟩, ⟨456, false, (214197/500000)⟩, ⟨148, false, (10814/15625)⟩, ⟨145, false, (216287509821/500000000000)⟩, ⟨139, false, (38334497907/62500000000)⟩, ⟨138, false, (327570921141/500000000000)⟩, ⟨128, false, (804939920121/1000000000000)⟩, ⟨258, false, (793975364847/1000000000000)⟩, ⟨124, false, (847617/1000000)⟩, ⟨234, false, (155238510699/250000000000)⟩, ⟨14, false, (697811/1000000)⟩, ⟨45, false, (19199793873/31250000000)⟩, ⟨13, false, (604207330271/1000000000000)⟩, ⟨35, false, (865861/1000000)⟩, ⟨28, false, (31388237869/62500000000)⟩, ⟨25, false, (324093369719/500000000000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (326444348381/1000000000000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨378, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (300533/500000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (283712490179/500000000000)⟩, ⟨278, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (80840580463/125000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (93/1000)⟩, ⟨78, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (300533/500000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked11 : references state10 [0, 1, 2, 3, 4, 5, 6, 7, 9, 11, 13, 18, 22, 27, 37, 38, 43, 46, 47, 48, 49, 50, 52, 53, 54, 55, 56, 57, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 92, 93] = some kept11 := by decide +kernel

def steps11 : List Step := [⟨.barycentric ⟨(0,4,1), 6, 2,8, false⟩, [26, 15, 55, 57, 9, 7, 14], ⟨268, true, (350573/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 6, 7,8, false⟩, [27, 16, 56, 58, 53, 13, 5], ⟨678, true, (108237/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 0,6, true⟩, [27, 45, 50, 53, 4, 3, 59], ⟨67, true, (20417/200000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 4,1, false⟩, [19, 35, 3, 50, 52, 8], ⟨146, true, (182157/1000000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 1,8, true⟩, [20, 36, 4, 51, 18, 8], ⟨168, true, (86477/500000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 6, 1,8, false⟩, [27, 0, 4, 52, 27], ⟨168, false, (361367/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,6), 7, 0,2, false⟩, [9, 4, 43, 44, 66, 8, 15], ⟨27, true, (142079/1000000)⟩⟩, ⟨.polynomial 31, [15, 36], ⟨345, true, (70677/500000)⟩⟩]
def state11 : List Endpoint := [⟨345, true, (70677/500000)⟩, ⟨27, true, (142079/1000000)⟩, ⟨168, false, (361367/1000000)⟩, ⟨168, true, (86477/500000)⟩, ⟨146, true, (182157/1000000)⟩, ⟨67, true, (20417/200000)⟩, ⟨678, true, (108237/1000000)⟩, ⟨268, true, (350573/1000000)⟩] ++ kept11
theorem checked11 : replayWithCorners facts clauses kept11 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.polynomial 32, [40, 6], ⟨128, true, (708087/1000000)⟩⟩, ⟨.polynomial 50, [11, 65, 20], ⟨25, true, (325767/1000000)⟩⟩, ⟨.polynomial 33, [3, 62, 55], ⟨28, true, (328079/1000000)⟩⟩, ⟨.polynomial 35, [68, 66, 7], ⟨14, true, (368157/1000000)⟩⟩, ⟨.polynomial 36, [67, 9, 44], ⟨17, true, (57617/200000)⟩⟩, ⟨.polynomial 39, [60, 13, 45], ⟨127, true, (64131/200000)⟩⟩, ⟨.polynomial 1, [36, 0, 59], ⟨178, false, (78257/200000)⟩⟩, ⟨.polynomial 40, [62, 61, 21], ⟨129, true, (61903/200000)⟩⟩]
def state12 : List Endpoint := [⟨129, true, (61903/200000)⟩, ⟨178, false, (78257/200000)⟩, ⟨127, true, (64131/200000)⟩, ⟨17, true, (57617/200000)⟩, ⟨14, true, (368157/1000000)⟩, ⟨28, true, (328079/1000000)⟩, ⟨25, true, (325767/1000000)⟩, ⟨128, true, (708087/1000000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.polynomial 41, [54, 53, 14], ⟨368, true, (294237/1000000)⟩⟩, ⟨.polynomial 51, [30, 73, 7, 74, 44], ⟨26, true, (93541/1000000)⟩⟩, ⟨.polynomial 42, [77, 25, 7, 67, 40], ⟨24, true, (148113/500000)⟩⟩, ⟨.polynomial 6, [11, 52, 60, 54, 38], ⟨359, true, (79807/500000)⟩⟩, ⟨.polynomial 43, [67, 24, 11, 52, 36], ⟨168, true, (173229/1000000)⟩⟩, ⟨.polynomial 44, [68, 4, 20, 61, 15], ⟨236, true, (33189/200000)⟩⟩, ⟨.polynomial 10, [9, 67, 74, 8, 7], ⟨27, true, (36171/250000)⟩⟩, ⟨.polynomial 45, [71, 27, 68, 28, 39], ⟨478, true, (49019/500000)⟩⟩]
def state13 : List Endpoint := [⟨478, true, (49019/500000)⟩, ⟨27, true, (36171/250000)⟩, ⟨236, true, (33189/200000)⟩, ⟨168, true, (173229/1000000)⟩, ⟨359, true, (79807/500000)⟩, ⟨24, true, (148113/500000)⟩, ⟨26, true, (93541/1000000)⟩, ⟨368, true, (294237/1000000)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def steps14 : List Step := [⟨.polynomial 12, [31, 58, 15, 60, 47], ⟨148, true, (199069/1000000)⟩⟩, ⟨.polynomial 13, [0, 7, 16, 82, 32, 80, 49], ⟨68, true, (130649/1000000)⟩⟩, ⟨.polynomial 14, [75, 78, 1, 3, 33, 13, 48], ⟨47, true, (211589/1000000)⟩⟩, ⟨.polynomial 17, [68, 73, 60, 5, 7, 74, 47], ⟨256, true, (281/2000)⟩⟩, ⟨.polynomial 19, [38, 73, 67, 17, 15, 78, 50], ⟨37, true, (55441/500000)⟩⟩, ⟨.polynomial 20, [37, 69, 85, 73, 86, 70, 57], ⟨456, true, (245977/1000000)⟩⟩, ⟨.polynomial 20, [38, 70, 86, 74, 87, 71, 47], ⟨13, true, (173463/500000)⟩⟩, ⟨.polynomial 48, [13, 87, 3], ⟨25, true, (327041/1000000)⟩⟩]
def state14 : List Endpoint := [⟨25, true, (327041/1000000)⟩, ⟨13, true, (173463/500000)⟩, ⟨456, true, (245977/1000000)⟩, ⟨37, true, (55441/500000)⟩, ⟨256, true, (281/2000)⟩, ⟨47, true, (211589/1000000)⟩, ⟨68, true, (130649/1000000)⟩, ⟨148, true, (199069/1000000)⟩] ++ state13
theorem checked14 : replayWithCorners facts clauses state13 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.polynomial 22, [9, 84, 77], ⟨28, true, (82671/250000)⟩⟩, ⟨.polynomial 23, [4, 6, 76], ⟨34, true, (415471/1000000)⟩⟩, ⟨.polynomial 24, [91, 90, 4], ⟨45, true, (431977/1000000)⟩⟩, ⟨.polynomial 27, [90, 9, 14], ⟨18, true, (198439/500000)⟩⟩, ⟨.polynomial 28, [14, 83, 76], ⟨123, true, (70389/200000)⟩⟩, ⟨.polynomial 49, [85, 82, 13], ⟨248, true, (142019/500000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 1,9, true⟩, [69, 10, 94, 20, 92, 22, 71], ⟨169, true, (3877/31250)⟩⟩, ⟨.barycentric ⟨(0,2,8), 7, 4,1, false⟩, [69, 84, 91, 16, 27, 88, 14], ⟨147, true, (156639/500000)⟩⟩]
def state15 : List Endpoint := [⟨147, true, (156639/500000)⟩, ⟨169, true, (3877/31250)⟩, ⟨248, true, (142019/500000)⟩, ⟨123, true, (70389/200000)⟩, ⟨18, true, (198439/500000)⟩, ⟨45, true, (431977/1000000)⟩, ⟨34, true, (415471/1000000)⟩, ⟨28, true, (82671/250000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def kept16 : List Endpoint := [⟨147, true, (156639/500000)⟩, ⟨169, true, (3877/31250)⟩, ⟨248, true, (142019/500000)⟩, ⟨123, true, (70389/200000)⟩, ⟨18, true, (198439/500000)⟩, ⟨45, true, (431977/1000000)⟩, ⟨34, true, (415471/1000000)⟩, ⟨28, true, (82671/250000)⟩, ⟨25, true, (327041/1000000)⟩, ⟨13, true, (173463/500000)⟩, ⟨456, true, (245977/1000000)⟩, ⟨256, true, (281/2000)⟩, ⟨478, true, (49019/500000)⟩, ⟨27, true, (36171/250000)⟩, ⟨24, true, (148113/500000)⟩, ⟨127, true, (64131/200000)⟩, ⟨128, true, (708087/1000000)⟩, ⟨146, true, (182157/1000000)⟩, ⟨127, false, (306/625)⟩, ⟨456, false, (214197/500000)⟩, ⟨148, false, (10814/15625)⟩, ⟨145, false, (216287509821/500000000000)⟩, ⟨139, false, (38334497907/62500000000)⟩, ⟨138, false, (327570921141/500000000000)⟩, ⟨128, false, (804939920121/1000000000000)⟩, ⟨258, false, (793975364847/1000000000000)⟩, ⟨124, false, (847617/1000000)⟩, ⟨234, false, (155238510699/250000000000)⟩, ⟨14, false, (697811/1000000)⟩, ⟨45, false, (19199793873/31250000000)⟩, ⟨13, false, (604207330271/1000000000000)⟩, ⟨35, false, (865861/1000000)⟩, ⟨28, false, (31388237869/62500000000)⟩, ⟨25, false, (324093369719/500000000000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (326444348381/1000000000000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨378, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (300533/500000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (283712490179/500000000000)⟩, ⟨278, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (80840580463/125000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (93/1000)⟩, ⟨78, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (300533/500000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked16 : references state15 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 16, 17, 21, 26, 31, 36, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99] = some kept16 := by decide +kernel

def steps16 : List Step := [⟨.barycentric ⟨(0,2,8), 7, 1,8, true⟩, [32, 47, 54, 13, 4, 16], ⟨178, true, (102309/500000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 0,2, false⟩, [30, 11, 59, 60, 15, 9], ⟨26, true, (94343/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 0,3, false⟩, [31, 12, 60, 61, 8, 62], ⟨36, true, (153871/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 6, 2,7, false⟩, [31, 20, 60, 62, 16, 53, 18], ⟨267, true, (2138/15625)⟩⟩, ⟨.barycentric ⟨(0,4,1), 6, 2,8, false⟩, [32, 21, 61, 63, 11, 6, 20], ⟨268, true, (352729/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 6, 7,8, false⟩, [33, 22, 62, 64, 59, 17, 4], ⟨678, true, (108547/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 0,6, true⟩, [33, 51, 56, 59, 4, 3, 65], ⟨67, true, (102317/1000000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 4,1, false⟩, [25, 41, 3, 56, 58, 7], ⟨146, true, (182353/1000000)⟩⟩]
def state16 : List Endpoint := [⟨146, true, (182353/1000000)⟩, ⟨67, true, (102317/1000000)⟩, ⟨678, true, (108547/1000000)⟩, ⟨268, true, (352729/1000000)⟩, ⟨267, true, (2138/15625)⟩, ⟨36, true, (153871/1000000)⟩, ⟨26, true, (94343/1000000)⟩, ⟨178, true, (102309/500000)⟩] ++ kept16
theorem checked16 : replayWithCorners facts clauses kept16 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.barycentric ⟨(2,7,1), 6, 1,8, true⟩, [26, 42, 4, 57, 24, 7], ⟨168, true, (173369/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 6, 1,8, false⟩, [33, 0, 4, 58, 33], ⟨168, false, (359211/1000000)⟩⟩, ⟨.polynomial 31, [15, 41], ⟨345, true, (142141/1000000)⟩⟩, ⟨.polynomial 32, [45, 5], ⟨128, true, (708397/1000000)⟩⟩, ⟨.polynomial 50, [10, 70, 23], ⟨25, true, (327843/1000000)⟩⟩, ⟨.polynomial 35, [72, 70, 5], ⟨14, true, (368353/1000000)⟩⟩, ⟨.polynomial 36, [71, 7, 48], ⟨17, true, (288317/1000000)⟩⟩, ⟨.polynomial 39, [64, 11, 49], ⟨127, true, (20177/62500)⟩⟩]
def state17 : List Endpoint := [⟨127, true, (20177/62500)⟩, ⟨17, true, (288317/1000000)⟩, ⟨14, true, (368353/1000000)⟩, ⟨25, true, (327843/1000000)⟩, ⟨128, true, (708397/1000000)⟩, ⟨345, true, (142141/1000000)⟩, ⟨168, false, (359211/1000000)⟩, ⟨168, true, (173369/1000000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def steps18 : List Step := [⟨.polynomial 1, [40, 0, 63], ⟨178, false, (97277/250000)⟩⟩, ⟨.polynomial 40, [66, 65, 18], ⟨129, true, (19379/62500)⟩⟩, ⟨.polynomial 41, [58, 57, 12], ⟨368, true, (294547/1000000)⟩⟩, ⟨.polynomial 51, [33, 77, 6, 78, 48], ⟨26, true, (1476/15625)⟩⟩, ⟨.polynomial 42, [81, 22, 27, 71, 44], ⟨24, true, (298503/1000000)⟩⟩, ⟨.polynomial 6, [10, 56, 64, 58, 42], ⟨359, true, (159783/1000000)⟩⟩, ⟨.polynomial 43, [71, 21, 10, 56, 40], ⟨168, true, (43357/250000)⟩⟩, ⟨.polynomial 44, [72, 4, 18, 65, 13], ⟨236, true, (8379/50000)⟩⟩]
def state18 : List Endpoint := [⟨236, true, (8379/50000)⟩, ⟨168, true, (43357/250000)⟩, ⟨359, true, (159783/1000000)⟩, ⟨24, true, (298503/1000000)⟩, ⟨26, true, (1476/15625)⟩, ⟨368, true, (294547/1000000)⟩, ⟨129, true, (19379/62500)⟩, ⟨178, false, (97277/250000)⟩] ++ state17
theorem checked18 : replayWithCorners facts clauses state17 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.polynomial 10, [9, 71, 78, 8, 7], ⟨27, true, (146069/1000000)⟩⟩, ⟨.polynomial 45, [75, 24, 72, 25, 43], ⟨478, true, (49187/500000)⟩⟩, ⟨.polynomial 12, [28, 62, 14, 64, 51], ⟨148, true, (99879/500000)⟩⟩, ⟨.polynomial 13, [0, 7, 15, 86, 29, 84, 53], ⟨68, true, (131151/1000000)⟩⟩, ⟨.polynomial 14, [79, 82, 1, 3, 30, 13, 52], ⟨47, true, (212707/1000000)⟩⟩, ⟨.polynomial 17, [72, 77, 64, 5, 7, 78, 51], ⟨256, true, (140773/1000000)⟩⟩, ⟨.polynomial 19, [39, 77, 71, 37, 15, 82, 54], ⟨37, true, (111599/1000000)⟩⟩, ⟨.polynomial 47, [78, 40, 85, 34, 38, 72, 54], ⟨27, true, (146149/1000000)⟩⟩]
def state19 : List Endpoint := [⟨27, true, (146149/1000000)⟩, ⟨37, true, (111599/1000000)⟩, ⟨256, true, (140773/1000000)⟩, ⟨47, true, (212707/1000000)⟩, ⟨68, true, (131151/1000000)⟩, ⟨148, true, (99879/500000)⟩, ⟨478, true, (49187/500000)⟩, ⟨27, true, (146069/1000000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def kept20 : List Endpoint := [⟨27, true, (146149/1000000)⟩, ⟨37, true, (111599/1000000)⟩, ⟨256, true, (140773/1000000)⟩, ⟨47, true, (212707/1000000)⟩, ⟨68, true, (131151/1000000)⟩, ⟨148, true, (99879/500000)⟩, ⟨478, true, (49187/500000)⟩, ⟨236, true, (8379/50000)⟩, ⟨168, true, (43357/250000)⟩, ⟨24, true, (298503/1000000)⟩, ⟨26, true, (1476/15625)⟩, ⟨129, true, (19379/62500)⟩, ⟨127, true, (20177/62500)⟩, ⟨14, true, (368353/1000000)⟩, ⟨128, true, (708397/1000000)⟩, ⟨146, true, (182353/1000000)⟩, ⟨45, true, (431977/1000000)⟩, ⟨127, false, (306/625)⟩, ⟨456, false, (214197/500000)⟩, ⟨148, false, (10814/15625)⟩, ⟨145, false, (216287509821/500000000000)⟩, ⟨139, false, (38334497907/62500000000)⟩, ⟨138, false, (327570921141/500000000000)⟩, ⟨128, false, (804939920121/1000000000000)⟩, ⟨258, false, (793975364847/1000000000000)⟩, ⟨124, false, (847617/1000000)⟩, ⟨234, false, (155238510699/250000000000)⟩, ⟨14, false, (697811/1000000)⟩, ⟨45, false, (19199793873/31250000000)⟩, ⟨13, false, (604207330271/1000000000000)⟩, ⟨35, false, (865861/1000000)⟩, ⟨28, false, (31388237869/62500000000)⟩, ⟨25, false, (324093369719/500000000000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (326444348381/1000000000000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨378, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (300533/500000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (283712490179/500000000000)⟩, ⟨278, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (80840580463/125000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (93/1000)⟩, ⟨78, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (300533/500000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked20 : references state19 [0, 1, 2, 3, 4, 5, 6, 8, 9, 11, 12, 14, 16, 18, 20, 24, 37, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93] = some kept20 := by decide +kernel

def steps20 : List Step := [⟨.polynomial 20, [16, 41, 57, 45, 58, 42, 29], ⟨456, true, (49269/200000)⟩⟩, ⟨.polynomial 20, [17, 42, 58, 46, 59, 43, 19], ⟨13, true, (69489/200000)⟩⟩, ⟨.polynomial 48, [12, 59, 4], ⟨25, true, (328237/1000000)⟩⟩, ⟨.polynomial 22, [3, 56, 49], ⟨28, true, (332149/1000000)⟩⟩, ⟨.polynomial 23, [5, 7, 48], ⟨34, true, (208653/500000)⟩⟩, ⟨.polynomial 24, [63, 62, 4], ⟨45, true, (86469/200000)⟩⟩, ⟨.polynomial 27, [62, 10, 14], ⟨18, true, (397579/1000000)⟩⟩, ⟨.polynomial 28, [14, 55, 48], ⟨123, true, (17679/50000)⟩⟩]
def state20 : List Endpoint := [⟨123, true, (17679/50000)⟩, ⟨18, true, (397579/1000000)⟩, ⟨45, true, (86469/200000)⟩, ⟨34, true, (208653/500000)⟩, ⟨28, true, (332149/1000000)⟩, ⟨25, true, (328237/1000000)⟩, ⟨13, true, (69489/200000)⟩, ⟨456, true, (49269/200000)⟩] ++ kept20
theorem checked20 : replayWithCorners facts clauses kept20 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.polynomial 49, [57, 54, 14], ⟨248, true, (142187/500000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 1,9, true⟩, [41, 11, 66, 19, 64, 20, 43], ⟨169, true, (124143/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 7, 4,1, false⟩, [41, 56, 63, 10, 23, 60, 15], ⟨147, true, (78437/250000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 7, 1,8, true⟩, [42, 57, 64, 11, 4, 25], ⟨178, true, (40961/200000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 0,2, false⟩, [40, 11, 69, 70, 21, 9], ⟨26, true, (23717/250000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 0,3, false⟩, [41, 12, 70, 71, 8, 72], ⟨36, true, (154149/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 6, 2,7, false⟩, [41, 29, 70, 72, 14, 63, 26], ⟨267, true, (137519/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 6, 2,8, false⟩, [42, 30, 71, 73, 11, 6, 29], ⟨268, true, (353369/1000000)⟩⟩]
def state21 : List Endpoint := [⟨268, true, (353369/1000000)⟩, ⟨267, true, (137519/1000000)⟩, ⟨36, true, (154149/1000000)⟩, ⟨26, true, (23717/250000)⟩, ⟨178, true, (40961/200000)⟩, ⟨147, true, (78437/250000)⟩, ⟨169, true, (124143/1000000)⟩, ⟨248, true, (142187/500000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def steps22 : List Step := [⟨.barycentric ⟨(0,4,1), 6, 7,8, false⟩, [43, 31, 72, 74, 69, 22, 4], ⟨678, true, (13577/125000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 0,6, true⟩, [43, 61, 66, 69, 4, 3, 75], ⟨67, true, (51219/500000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 4,1, false⟩, [35, 51, 3, 66, 68, 7], ⟨146, true, (91221/500000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 1,8, true⟩, [36, 52, 4, 67, 33, 7], ⟨168, true, (173463/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 6, 1,8, false⟩, [43, 0, 4, 68, 43], ⟨168, false, (358571/1000000)⟩⟩, ⟨.polynomial 31, [15, 51], ⟨345, true, (71131/500000)⟩⟩, ⟨.polynomial 32, [55, 5], ⟨128, true, (354233/500000)⟩⟩, ⟨.polynomial 50, [10, 80, 25], ⟨25, true, (328641/1000000)⟩⟩]
def state22 : List Endpoint := [⟨25, true, (328641/1000000)⟩, ⟨128, true, (354233/500000)⟩, ⟨345, true, (71131/500000)⟩, ⟨168, false, (358571/1000000)⟩, ⟨168, true, (173463/1000000)⟩, ⟨146, true, (91221/500000)⟩, ⟨67, true, (51219/500000)⟩, ⟨678, true, (13577/125000)⟩] ++ state21
theorem checked22 : replayWithCorners facts clauses state21 steps22 = some state22 := by
  decide +kernel

def steps23 : List Step := [⟨.polynomial 35, [82, 80, 5], ⟨14, true, (184221/500000)⟩⟩, ⟨.polynomial 36, [81, 7, 58], ⟨17, true, (144219/500000)⟩⟩, ⟨.polynomial 39, [74, 11, 59], ⟨127, true, (323519/1000000)⟩⟩, ⟨.polynomial 1, [50, 0, 73], ⟨178, false, (388421/1000000)⟩⟩, ⟨.polynomial 40, [76, 75, 18], ⟨129, true, (310143/1000000)⟩⟩, ⟨.polynomial 41, [68, 67, 12], ⟨368, true, (36827/125000)⟩⟩, ⟨.polynomial 51, [39, 87, 6, 88, 58], ⟨26, true, (9493/100000)⟩⟩, ⟨.polynomial 42, [91, 22, 27, 81, 54], ⟨24, true, (149859/500000)⟩⟩]
def state23 : List Endpoint := [⟨24, true, (149859/500000)⟩, ⟨26, true, (9493/100000)⟩, ⟨368, true, (36827/125000)⟩, ⟨129, true, (310143/1000000)⟩, ⟨178, false, (388421/1000000)⟩, ⟨127, true, (323519/1000000)⟩, ⟨17, true, (144219/500000)⟩, ⟨14, true, (184221/500000)⟩] ++ state22
theorem checked23 : replayWithCorners facts clauses state22 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.polynomial 6, [10, 66, 74, 68, 52], ⟨359, true, (159809/1000000)⟩⟩, ⟨.polynomial 43, [81, 21, 10, 66, 50], ⟨168, true, (43369/250000)⟩⟩, ⟨.polynomial 44, [82, 4, 18, 75, 13], ⟨236, true, (168063/1000000)⟩⟩, ⟨.polynomial 10, [9, 81, 88, 8, 7], ⟨27, true, (146521/1000000)⟩⟩, ⟨.polynomial 45, [85, 24, 82, 25, 53], ⟨478, true, (98499/1000000)⟩⟩, ⟨.polynomial 12, [28, 72, 14, 74, 61], ⟨148, true, (6247/31250)⟩⟩, ⟨.polynomial 13, [0, 7, 15, 96, 29, 94, 63], ⟨68, true, (65661/500000)⟩⟩, ⟨.polynomial 14, [89, 92, 1, 3, 30, 13, 62], ⟨47, true, (213009/1000000)⟩⟩]
def state24 : List Endpoint := [⟨47, true, (213009/1000000)⟩, ⟨68, true, (65661/500000)⟩, ⟨148, true, (6247/31250)⟩, ⟨478, true, (98499/1000000)⟩, ⟨27, true, (146521/1000000)⟩, ⟨236, true, (168063/1000000)⟩, ⟨168, true, (43369/250000)⟩, ⟨359, true, (159809/1000000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def kept25 : List Endpoint := [⟨47, true, (213009/1000000)⟩, ⟨68, true, (65661/500000)⟩, ⟨148, true, (6247/31250)⟩, ⟨478, true, (98499/1000000)⟩, ⟨236, true, (168063/1000000)⟩, ⟨168, true, (43369/250000)⟩, ⟨359, true, (159809/1000000)⟩, ⟨24, true, (149859/500000)⟩, ⟨26, true, (9493/100000)⟩, ⟨129, true, (310143/1000000)⟩, ⟨127, true, (323519/1000000)⟩, ⟨17, true, (144219/500000)⟩, ⟨14, true, (184221/500000)⟩, ⟨128, true, (354233/500000)⟩, ⟨146, true, (91221/500000)⟩, ⟨123, true, (17679/50000)⟩, ⟨45, true, (86469/200000)⟩, ⟨28, true, (332149/1000000)⟩, ⟨13, true, (69489/200000)⟩, ⟨127, false, (306/625)⟩, ⟨456, false, (214197/500000)⟩, ⟨148, false, (10814/15625)⟩, ⟨145, false, (216287509821/500000000000)⟩, ⟨139, false, (38334497907/62500000000)⟩, ⟨138, false, (327570921141/500000000000)⟩, ⟨128, false, (804939920121/1000000000000)⟩, ⟨258, false, (793975364847/1000000000000)⟩, ⟨124, false, (847617/1000000)⟩, ⟨234, false, (155238510699/250000000000)⟩, ⟨14, false, (697811/1000000)⟩, ⟨45, false, (19199793873/31250000000)⟩, ⟨13, false, (604207330271/1000000000000)⟩, ⟨35, false, (865861/1000000)⟩, ⟨28, false, (31388237869/62500000000)⟩, ⟨25, false, (324093369719/500000000000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (326444348381/1000000000000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨378, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (300533/500000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (283712490179/500000000000)⟩, ⟨278, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (80840580463/125000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (93/1000)⟩, ⟨78, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (300533/500000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked25 : references state24 [0, 1, 2, 3, 5, 6, 7, 8, 9, 11, 13, 14, 15, 17, 21, 32, 34, 36, 38, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100] = some kept25 := by decide +kernel

def steps25 : List Step := [⟨.polynomial 17, [44, 49, 36, 4, 6, 50, 23], ⟨256, true, (2817/20000)⟩⟩, ⟨.polynomial 19, [19, 49, 43, 18, 12, 54, 26], ⟨37, true, (111843/1000000)⟩⟩, ⟨.polynomial 47, [50, 20, 57, 17, 19, 44, 26], ⟨27, true, (146663/1000000)⟩⟩, ⟨.polynomial 20, [19, 46, 62, 50, 63, 47, 34], ⟨456, true, (246401/1000000)⟩⟩, ⟨.polynomial 20, [20, 47, 63, 51, 64, 48, 24], ⟨13, true, (13901/40000)⟩⟩, ⟨.polynomial 48, [13, 64, 4], ⟨25, true, (16439/50000)⟩⟩, ⟨.polynomial 22, [3, 61, 54], ⟨28, true, (332663/1000000)⟩⟩, ⟨.polynomial 23, [5, 7, 53], ⟨34, true, (104463/250000)⟩⟩]
def state25 : List Endpoint := [⟨34, true, (104463/250000)⟩, ⟨28, true, (332663/1000000)⟩, ⟨25, true, (16439/50000)⟩, ⟨13, true, (13901/40000)⟩, ⟨456, true, (246401/1000000)⟩, ⟨27, true, (146663/1000000)⟩, ⟨37, true, (111843/1000000)⟩, ⟨256, true, (2817/20000)⟩] ++ kept25
theorem checked25 : replayWithCorners facts clauses kept25 steps25 = some state25 := by
  decide +kernel

def steps26 : List Step := [⟨.polynomial 24, [68, 67, 4], ⟨45, true, (432401/1000000)⟩⟩, ⟨.polynomial 27, [67, 10, 14], ⟨18, true, (198899/500000)⟩⟩, ⟨.polynomial 28, [14, 60, 53], ⟨123, true, (354063/1000000)⟩⟩, ⟨.polynomial 49, [62, 59, 14], ⟨248, true, (284499/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 1,9, true⟩, [46, 11, 71, 20, 69, 21, 48], ⟨169, true, (24831/200000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 7, 4,1, false⟩, [46, 61, 68, 10, 25, 65, 15], ⟨147, true, (4904/15625)⟩⟩, ⟨.barycentric ⟨(0,2,8), 7, 1,8, true⟩, [47, 62, 69, 11, 4, 27], ⟨178, true, (102429/500000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 0,2, false⟩, [45, 11, 74, 75, 22, 9], ⟨26, true, (47567/500000)⟩⟩]
def state26 : List Endpoint := [⟨26, true, (47567/500000)⟩, ⟨178, true, (102429/500000)⟩, ⟨147, true, (4904/15625)⟩, ⟨169, true, (24831/200000)⟩, ⟨248, true, (284499/1000000)⟩, ⟨123, true, (354063/1000000)⟩, ⟨18, true, (198899/500000)⟩, ⟨45, true, (432401/1000000)⟩] ++ state25
theorem checked26 : replayWithCorners facts clauses state25 steps26 = some state26 := by
  decide +kernel

def steps27 : List Step := [⟨.barycentric ⟨(0,4,5), 6, 0,3, false⟩, [46, 12, 75, 76, 8, 77], ⟨36, true, (19279/125000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 6, 2,7, false⟩, [46, 31, 75, 77, 14, 68, 27], ⟨267, true, (17219/125000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 6, 2,8, false⟩, [47, 32, 76, 78, 11, 6, 31], ⟨268, true, (70719/200000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 6, 7,8, false⟩, [48, 33, 77, 79, 74, 22, 4], ⟨678, true, (679/6250)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 0,6, true⟩, [48, 66, 71, 74, 4, 3, 80], ⟨67, true, (10249/100000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 4,1, false⟩, [40, 56, 3, 71, 73, 7], ⟨146, true, (182463/1000000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 1,8, true⟩, [41, 57, 4, 72, 35, 7], ⟨168, true, (86743/500000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 6, 1,8, false⟩, [48, 0, 4, 73, 48], ⟨168, false, (71669/200000)⟩⟩]
def state27 : List Endpoint := [⟨168, false, (71669/200000)⟩, ⟨168, true, (86743/500000)⟩, ⟨146, true, (182463/1000000)⟩, ⟨67, true, (10249/100000)⟩, ⟨678, true, (679/6250)⟩, ⟨268, true, (70719/200000)⟩, ⟨267, true, (17219/125000)⟩, ⟨36, true, (19279/125000)⟩] ++ state26
theorem checked27 : replayWithCorners facts clauses state26 steps27 = some state27 := by
  decide +kernel

def steps28 : List Step := [⟨.polynomial 31, [15, 56], ⟨345, true, (3557/25000)⟩⟩, ⟨.polynomial 32, [60, 5], ⟨128, true, (70849/100000)⟩⟩, ⟨.polynomial 50, [10, 85, 25], ⟨25, true, (41123/125000)⟩⟩, ⟨.polynomial 35, [87, 85, 5], ⟨14, true, (368463/1000000)⟩⟩, ⟨.polynomial 36, [86, 7, 63], ⟨17, true, (28849/100000)⟩⟩, ⟨.polynomial 39, [79, 11, 64], ⟨127, true, (40469/125000)⟩⟩, ⟨.polynomial 1, [55, 0, 78], ⟨178, false, (97047/250000)⟩⟩, ⟨.polynomial 40, [81, 80, 18], ⟨129, true, (62031/200000)⟩⟩]
def state28 : List Endpoint := [⟨129, true, (62031/200000)⟩, ⟨178, false, (97047/250000)⟩, ⟨127, true, (40469/125000)⟩, ⟨17, true, (28849/100000)⟩, ⟨14, true, (368463/1000000)⟩, ⟨25, true, (41123/125000)⟩, ⟨128, true, (70849/100000)⟩, ⟨345, true, (3557/25000)⟩] ++ state27
theorem checked28 : replayWithCorners facts clauses state27 steps28 = some state28 := by
  decide +kernel

def kept29 : List Endpoint := [⟨129, true, (62031/200000)⟩, ⟨178, false, (97047/250000)⟩, ⟨127, true, (40469/125000)⟩, ⟨17, true, (28849/100000)⟩, ⟨14, true, (368463/1000000)⟩, ⟨25, true, (41123/125000)⟩, ⟨128, true, (70849/100000)⟩, ⟨345, true, (3557/25000)⟩, ⟨168, false, (71669/200000)⟩, ⟨146, true, (182463/1000000)⟩, ⟨678, true, (679/6250)⟩, ⟨268, true, (70719/200000)⟩, ⟨178, true, (102429/500000)⟩, ⟨147, true, (4904/15625)⟩, ⟨248, true, (284499/1000000)⟩, ⟨123, true, (354063/1000000)⟩, ⟨45, true, (432401/1000000)⟩, ⟨28, true, (332663/1000000)⟩, ⟨13, true, (13901/40000)⟩, ⟨24, true, (149859/500000)⟩, ⟨127, false, (306/625)⟩, ⟨456, false, (214197/500000)⟩, ⟨148, false, (10814/15625)⟩, ⟨145, false, (216287509821/500000000000)⟩, ⟨139, false, (38334497907/62500000000)⟩, ⟨138, false, (327570921141/500000000000)⟩, ⟨128, false, (804939920121/1000000000000)⟩, ⟨258, false, (793975364847/1000000000000)⟩, ⟨124, false, (847617/1000000)⟩, ⟨234, false, (155238510699/250000000000)⟩, ⟨14, false, (697811/1000000)⟩, ⟨45, false, (19199793873/31250000000)⟩, ⟨13, false, (604207330271/1000000000000)⟩, ⟨28, false, (31388237869/62500000000)⟩, ⟨25, false, (324093369719/500000000000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (326444348381/1000000000000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨378, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (300533/500000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (283712490179/500000000000)⟩, ⟨278, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (80840580463/125000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (93/1000)⟩, ⟨78, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (300533/500000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked29 : references state28 [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 12, 13, 17, 18, 20, 21, 23, 25, 27, 39, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94] = some kept29 := by decide +kernel

def steps29 : List Step := [⟨.polynomial 41, [41, 40, 10], ⟨368, true, (3683/12500)⟩⟩, ⟨.polynomial 51, [20, 60, 6, 61, 32], ⟨26, true, (19033/200000)⟩⟩, ⟨.polynomial 42, [64, 16, 19, 54, 28], ⟨24, true, (150073/500000)⟩⟩, ⟨.polynomial 6, [10, 39, 47, 41, 26], ⟨359, true, (159813/1000000)⟩⟩, ⟨.polynomial 43, [54, 16, 10, 39, 24], ⟨168, true, (173491/1000000)⟩⟩, ⟨.polynomial 44, [55, 4, 16, 48, 13], ⟨236, true, (84117/500000)⟩⟩, ⟨.polynomial 10, [9, 54, 61, 8, 7], ⟨27, true, (146677/1000000)⟩⟩, ⟨.polynomial 45, [58, 19, 55, 20, 27], ⟨478, true, (9853/100000)⟩⟩]
def state29 : List Endpoint := [⟨478, true, (9853/100000)⟩, ⟨27, true, (146677/1000000)⟩, ⟨236, true, (84117/500000)⟩, ⟨168, true, (173491/1000000)⟩, ⟨359, true, (159813/1000000)⟩, ⟨24, true, (150073/500000)⟩, ⟨26, true, (19033/200000)⟩, ⟨368, true, (3683/12500)⟩] ++ kept29
theorem checked29 : replayWithCorners facts clauses kept29 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.polynomial 12, [22, 45, 14, 47, 35], ⟨148, true, (199959/1000000)⟩⟩, ⟨.polynomial 13, [0, 7, 15, 69, 23, 67, 37], ⟨68, true, (657/5000)⟩⟩, ⟨.polynomial 14, [62, 65, 1, 3, 24, 13, 36], ⟨47, true, (213121/1000000)⟩⟩, ⟨.polynomial 17, [55, 60, 47, 5, 7, 61, 35], ⟨256, true, (140877/1000000)⟩⟩, ⟨.polynomial 19, [30, 60, 54, 29, 15, 65, 38], ⟨37, true, (111917/1000000)⟩⟩, ⟨.polynomial 47, [61, 31, 68, 28, 30, 55, 38], ⟨27, true, (2294/15625)⟩⟩, ⟨.polynomial 20, [30, 57, 73, 61, 74, 58, 46], ⟨456, true, (24641/100000)⟩⟩, ⟨.polynomial 20, [31, 58, 74, 62, 75, 59, 36], ⟨13, true, (347537/1000000)⟩⟩]
def state30 : List Endpoint := [⟨13, true, (347537/1000000)⟩, ⟨456, true, (24641/100000)⟩, ⟨27, true, (2294/15625)⟩, ⟨37, true, (111917/1000000)⟩, ⟨256, true, (140877/1000000)⟩, ⟨47, true, (213121/1000000)⟩, ⟨68, true, (657/5000)⟩, ⟨148, true, (199959/1000000)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

def steps31 : List Step := [⟨.polynomial 48, [14, 75, 4], ⟨25, true, (164521/500000)⟩⟩, ⟨.polynomial 22, [3, 72, 65], ⟨28, true, (20801/62500)⟩⟩, ⟨.polynomial 23, [5, 7, 64], ⟨34, true, (209019/500000)⟩⟩, ⟨.polynomial 24, [79, 78, 4], ⟨45, true, (43241/100000)⟩⟩, ⟨.polynomial 27, [78, 10, 15], ⟨18, true, (397891/1000000)⟩⟩, ⟨.polynomial 28, [15, 71, 64], ⟨123, true, (177117/500000)⟩⟩, ⟨.polynomial 49, [73, 70, 14], ⟨248, true, (28453/100000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 1,9, true⟩, [57, 11, 82, 21, 80, 23, 59], ⟨169, true, (31039/250000)⟩⟩]
def state31 : List Endpoint := [⟨169, true, (31039/250000)⟩, ⟨248, true, (28453/100000)⟩, ⟨123, true, (177117/500000)⟩, ⟨18, true, (397891/1000000)⟩, ⟨45, true, (43241/100000)⟩, ⟨34, true, (209019/500000)⟩, ⟨28, true, (20801/62500)⟩, ⟨25, true, (164521/500000)⟩] ++ state30
theorem checked31 : replayWithCorners facts clauses state30 steps31 = some state31 := by
  decide +kernel

def steps32 : List Step := [⟨.barycentric ⟨(0,2,8), 7, 4,1, false⟩, [57, 72, 79, 10, 28, 76, 15], ⟨147, true, (62779/200000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 7, 1,8, true⟩, [58, 73, 80, 11, 4, 31], ⟨178, true, (2561/12500)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 0,2, false⟩, [57, 11, 85, 86, 23, 9], ⟨26, true, (95239/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 0,3, false⟩, [58, 12, 86, 87, 8, 88], ⟨36, true, (7713/50000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 6, 2,7, false⟩, [58, 37, 86, 88, 14, 79, 30], ⟨267, true, (4307/31250)⟩⟩, ⟨.barycentric ⟨(0,4,1), 6, 2,8, false⟩, [59, 38, 87, 89, 11, 6, 35], ⟨268, true, (176829/500000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 6, 7,8, false⟩, [60, 39, 88, 90, 85, 22, 4], ⟨678, true, (108647/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 0,6, true⟩, [60, 77, 82, 85, 4, 3, 91], ⟨67, true, (10251/100000)⟩⟩]
def state32 : List Endpoint := [⟨67, true, (10251/100000)⟩, ⟨678, true, (108647/1000000)⟩, ⟨268, true, (176829/500000)⟩, ⟨267, true, (4307/31250)⟩, ⟨36, true, (7713/50000)⟩, ⟨26, true, (95239/1000000)⟩, ⟨178, true, (2561/12500)⟩, ⟨147, true, (62779/200000)⟩] ++ state31
theorem checked32 : replayWithCorners facts clauses state31 steps32 = some state32 := by
  decide +kernel

def kept33 : List Endpoint := [⟨67, true, (10251/100000)⟩, ⟨678, true, (108647/1000000)⟩, ⟨268, true, (176829/500000)⟩, ⟨267, true, (4307/31250)⟩, ⟨26, true, (95239/1000000)⟩, ⟨178, true, (2561/12500)⟩, ⟨147, true, (62779/200000)⟩, ⟨169, true, (31039/250000)⟩, ⟨248, true, (28453/100000)⟩, ⟨123, true, (177117/500000)⟩, ⟨45, true, (43241/100000)⟩, ⟨28, true, (20801/62500)⟩, ⟨13, true, (347537/1000000)⟩, ⟨27, true, (2294/15625)⟩, ⟨256, true, (140877/1000000)⟩, ⟨359, true, (159813/1000000)⟩, ⟨24, true, (150073/500000)⟩, ⟨128, true, (70849/100000)⟩, ⟨127, false, (306/625)⟩, ⟨456, false, (214197/500000)⟩, ⟨148, false, (10814/15625)⟩, ⟨139, false, (38334497907/62500000000)⟩, ⟨138, false, (327570921141/500000000000)⟩, ⟨128, false, (804939920121/1000000000000)⟩, ⟨258, false, (793975364847/1000000000000)⟩, ⟨124, false, (847617/1000000)⟩, ⟨234, false, (155238510699/250000000000)⟩, ⟨14, false, (697811/1000000)⟩, ⟨45, false, (19199793873/31250000000)⟩, ⟨13, false, (604207330271/1000000000000)⟩, ⟨28, false, (31388237869/62500000000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (326444348381/1000000000000)⟩, ⟨458, true, (93/1000)⟩, ⟨378, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (300533/500000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (283712490179/500000000000)⟩, ⟨278, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (80840580463/125000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (93/1000)⟩, ⟨78, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (300533/500000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked33 : references state32 [0, 1, 2, 3, 5, 6, 7, 8, 9, 10, 12, 14, 16, 18, 20, 28, 29, 38, 52, 53, 54, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 67, 68, 69, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 90, 91, 92, 93, 94] = some kept33 := by decide +kernel

def steps33 : List Step := [⟨.barycentric ⟨(2,7,1), 6, 4,1, false⟩, [18, 31, 3, 45, 47, 6], ⟨146, true, (18247/100000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 1,8, true⟩, [19, 32, 4, 46, 18, 6], ⟨168, true, (34699/200000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 6, 1,8, false⟩, [25, 0, 4, 47, 25], ⟨168, false, (179141/500000)⟩⟩, ⟨.polynomial 32, [34, 4], ⟨128, true, (708497/1000000)⟩⟩, ⟨.polynomial 50, [8, 57, 18], ⟨25, true, (82279/250000)⟩⟩, ⟨.polynomial 35, [59, 57, 4], ⟨14, true, (36847/100000)⟩⟩, ⟨.polynomial 36, [58, 6, 37], ⟨17, true, (28851/100000)⟩⟩, ⟨.polynomial 39, [52, 10, 38], ⟨127, true, (20239/62500)⟩⟩]
def state33 : List Endpoint := [⟨127, true, (20239/62500)⟩, ⟨17, true, (28851/100000)⟩, ⟨14, true, (36847/100000)⟩, ⟨25, true, (82279/250000)⟩, ⟨128, true, (708497/1000000)⟩, ⟨168, false, (179141/500000)⟩, ⟨168, true, (34699/200000)⟩, ⟨146, true, (18247/100000)⟩] ++ kept33
theorem checked33 : replayWithCorners facts clauses kept33 steps33 = some state33 := by
  decide +kernel

def steps34 : List Step := [⟨.polynomial 40, [53, 52, 15], ⟨129, true, (77539/250000)⟩⟩, ⟨.polynomial 41, [45, 44, 10], ⟨368, true, (294647/1000000)⟩⟩, ⟨.polynomial 51, [26, 63, 5, 64, 38], ⟨26, true, (381/4000)⟩⟩, ⟨.polynomial 42, [67, 19, 22, 58, 34], ⟨24, true, (18767/62500)⟩⟩, ⟨.polynomial 43, [57, 17, 8, 43, 30], ⟨168, true, (21687/125000)⟩⟩, ⟨.polynomial 44, [58, 3, 15, 51, 10], ⟨236, true, (168281/1000000)⟩⟩, ⟨.polynomial 45, [60, 19, 57, 20, 32], ⟨478, true, (98541/1000000)⟩⟩, ⟨.polynomial 12, [23, 48, 11, 49, 39], ⟨148, true, (49993/250000)⟩⟩]
def state34 : List Endpoint := [⟨148, true, (49993/250000)⟩, ⟨478, true, (98541/1000000)⟩, ⟨236, true, (168281/1000000)⟩, ⟨168, true, (21687/125000)⟩, ⟨24, true, (18767/62500)⟩, ⟨26, true, (381/4000)⟩, ⟨368, true, (294647/1000000)⟩, ⟨129, true, (77539/250000)⟩] ++ state33
theorem checked34 : replayWithCorners facts clauses state33 steps34 = some state34 := by
  decide +kernel

def steps35 : List Step := [⟨.polynomial 13, [0, 5, 12, 70, 24, 68, 41], ⟨68, true, (5257/40000)⟩⟩, ⟨.polynomial 14, [64, 67, 1, 30, 25, 10, 40], ⟨47, true, (26647/125000)⟩⟩, ⟨.polynomial 17, [57, 62, 50, 4, 33, 63, 39], ⟨256, true, (35221/250000)⟩⟩, ⟨.polynomial 19, [31, 62, 56, 30, 12, 67, 42], ⟨37, true, (111939/1000000)⟩⟩, ⟨.polynomial 47, [63, 32, 70, 29, 31, 57, 42], ⟨27, true, (146863/1000000)⟩⟩, ⟨.polynomial 20, [31, 59, 74, 63, 75, 60, 50], ⟨456, true, (246411/1000000)⟩⟩, ⟨.polynomial 20, [32, 60, 75, 64, 76, 61, 41], ⟨13, true, (347539/1000000)⟩⟩, ⟨.polynomial 48, [12, 76, 4], ⟨25, true, (164567/500000)⟩⟩]
def state35 : List Endpoint := [⟨25, true, (164567/500000)⟩, ⟨13, true, (347539/1000000)⟩, ⟨456, true, (246411/1000000)⟩, ⟨27, true, (146863/1000000)⟩, ⟨37, true, (111939/1000000)⟩, ⟨256, true, (35221/250000)⟩, ⟨47, true, (26647/125000)⟩, ⟨68, true, (5257/40000)⟩] ++ state34
theorem checked35 : replayWithCorners facts clauses state34 steps35 = some state35 := by
  decide +kernel

def steps36 : List Step := [⟨.polynomial 22, [3, 74, 67], ⟨28, true, (332863/1000000)⟩⟩, ⟨.polynomial 23, [5, 7, 66], ⟨34, true, (83623/200000)⟩⟩, ⟨.polynomial 24, [80, 79, 4], ⟨45, true, (432411/1000000)⟩⟩, ⟨.polynomial 27, [79, 10, 14], ⟨18, true, (397921/1000000)⟩⟩, ⟨.polynomial 28, [14, 73, 66], ⟨123, true, (354281/1000000)⟩⟩, ⟨.polynomial 49, [75, 72, 14], ⟨248, true, (284541/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 7, 4,1, false⟩, [60, 73, 80, 9, 24, 77, 14], ⟨147, true, (19619/62500)⟩⟩, ⟨.barycentric ⟨(0,2,8), 7, 1,8, true⟩, [61, 74, 81, 10, 3, 27], ⟨178, true, (204887/1000000)⟩⟩]
def state36 : List Endpoint := [⟨178, true, (204887/1000000)⟩, ⟨147, true, (19619/62500)⟩, ⟨248, true, (284541/1000000)⟩, ⟨123, true, (354281/1000000)⟩, ⟨18, true, (397921/1000000)⟩, ⟨45, true, (432411/1000000)⟩, ⟨34, true, (83623/200000)⟩, ⟨28, true, (332863/1000000)⟩] ++ state35
theorem checked36 : replayWithCorners facts clauses state35 steps36 = some state36 := by
  decide +kernel

def kept37 : List Endpoint := [⟨178, true, (204887/1000000)⟩, ⟨147, true, (19619/62500)⟩, ⟨248, true, (284541/1000000)⟩, ⟨123, true, (354281/1000000)⟩, ⟨45, true, (432411/1000000)⟩, ⟨34, true, (83623/200000)⟩, ⟨28, true, (332863/1000000)⟩, ⟨25, true, (164567/500000)⟩, ⟨13, true, (347539/1000000)⟩, ⟨456, true, (246411/1000000)⟩, ⟨27, true, (146863/1000000)⟩, ⟨256, true, (35221/250000)⟩, ⟨478, true, (98541/1000000)⟩, ⟨24, true, (18767/62500)⟩, ⟨129, true, (77539/250000)⟩, ⟨127, true, (20239/62500)⟩, ⟨128, true, (708497/1000000)⟩, ⟨146, true, (18247/100000)⟩, ⟨359, true, (159813/1000000)⟩, ⟨127, false, (306/625)⟩, ⟨148, false, (10814/15625)⟩, ⟨139, false, (38334497907/62500000000)⟩, ⟨138, false, (327570921141/500000000000)⟩, ⟨128, false, (804939920121/1000000000000)⟩, ⟨258, false, (793975364847/1000000000000)⟩, ⟨124, false, (847617/1000000)⟩, ⟨234, false, (155238510699/250000000000)⟩, ⟨14, false, (697811/1000000)⟩, ⟨45, false, (19199793873/31250000000)⟩, ⟨28, false, (31388237869/62500000000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (326444348381/1000000000000)⟩, ⟨458, true, (93/1000)⟩, ⟨378, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (300533/500000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨278, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (80840580463/125000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (93/1000)⟩, ⟨78, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (300533/500000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked37 : references state36 [0, 1, 2, 3, 5, 6, 7, 8, 9, 10, 11, 13, 17, 20, 23, 24, 28, 31, 47, 50, 52, 53, 54, 55, 56, 57, 58, 59, 60, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88] = some kept37 := by decide +kernel

def steps37 : List Step := [⟨.barycentric ⟨(0,4,5), 6, 0,2, false⟩, [28, 9, 51, 52, 13, 7], ⟨26, true, (11909/125000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 0,3, false⟩, [29, 10, 52, 53, 6, 54], ⟨36, true, (4821/31250)⟩⟩, ⟨.barycentric ⟨(0,4,1), 6, 2,7, false⟩, [29, 19, 52, 54, 12, 46, 17], ⟨267, true, (137847/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 6, 2,8, false⟩, [30, 20, 53, 55, 9, 5, 19], ⟨268, true, (176839/500000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 6, 7,8, false⟩, [31, 21, 54, 56, 52, 16, 4], ⟨678, true, (2173/20000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 0,6, true⟩, [31, 45, 49, 52, 4, 3, 57], ⟨67, true, (25629/250000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 4,1, false⟩, [25, 36, 3, 49, 51, 7], ⟨146, true, (22809/125000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 1,8, true⟩, [26, 37, 4, 50, 23, 7], ⟨168, true, (86749/500000)⟩⟩]
def state37 : List Endpoint := [⟨168, true, (86749/500000)⟩, ⟨146, true, (22809/125000)⟩, ⟨67, true, (25629/250000)⟩, ⟨678, true, (2173/20000)⟩, ⟨268, true, (176839/500000)⟩, ⟨267, true, (137847/1000000)⟩, ⟨36, true, (4821/31250)⟩, ⟨26, true, (11909/125000)⟩] ++ kept37
theorem checked37 : replayWithCorners facts clauses kept37 steps37 = some state37 := by
  decide +kernel

def steps38 : List Step := [⟨.barycentric ⟨(2,8,1), 6, 1,8, false⟩, [31, 0, 4, 51, 31], ⟨168, false, (179131/500000)⟩⟩, ⟨.polynomial 32, [39, 4], ⟨128, true, (1417/2000)⟩⟩, ⟨.polynomial 50, [9, 61, 21], ⟨25, true, (82289/250000)⟩⟩, ⟨.polynomial 35, [63, 61, 4], ⟨14, true, (46059/125000)⟩⟩, ⟨.polynomial 36, [62, 6, 42], ⟨17, true, (72129/250000)⟩⟩, ⟨.polynomial 39, [56, 10, 43], ⟨127, true, (323847/1000000)⟩⟩, ⟨.polynomial 41, [49, 48, 9], ⟨368, true, (5893/20000)⟩⟩, ⟨.polynomial 51, [28, 66, 4, 67, 43], ⟨26, true, (3811/40000)⟩⟩]
def state38 : List Endpoint := [⟨26, true, (3811/40000)⟩, ⟨368, true, (5893/20000)⟩, ⟨127, true, (323847/1000000)⟩, ⟨17, true, (72129/250000)⟩, ⟨14, true, (46059/125000)⟩, ⟨25, true, (82289/250000)⟩, ⟨128, true, (1417/2000)⟩, ⟨168, false, (179131/500000)⟩] ++ state37
theorem checked38 : replayWithCorners facts clauses state37 steps38 = some state38 := by
  decide +kernel

def steps39 : List Step := [⟨.polynomial 42, [70, 18, 22, 61, 39], ⟨24, true, (300311/1000000)⟩⟩, ⟨.polynomial 44, [60, 2, 13, 54, 8], ⟨236, true, (168297/1000000)⟩⟩, ⟨.polynomial 45, [62, 18, 59, 19, 37], ⟨478, true, (6159/62500)⟩⟩, ⟨.polynomial 12, [21, 51, 9, 52, 43], ⟨148, true, (199977/1000000)⟩⟩, ⟨.polynomial 13, [0, 4, 10, 72, 22, 70, 45], ⟨68, true, (131433/1000000)⟩⟩, ⟨.polynomial 14, [66, 69, 1, 31, 23, 8, 44], ⟨47, true, (42639/200000)⟩⟩, ⟨.polynomial 17, [60, 64, 53, 4, 40, 65, 43], ⟨256, true, (140887/1000000)⟩⟩, ⟨.polynomial 19, [31, 64, 59, 29, 10, 69, 46], ⟨37, true, (22389/200000)⟩⟩]
def state39 : List Endpoint := [⟨37, true, (22389/200000)⟩, ⟨256, true, (140887/1000000)⟩, ⟨47, true, (42639/200000)⟩, ⟨68, true, (131433/1000000)⟩, ⟨148, true, (199977/1000000)⟩, ⟨478, true, (6159/62500)⟩, ⟨236, true, (168297/1000000)⟩, ⟨24, true, (300311/1000000)⟩] ++ state38
theorem checked39 : replayWithCorners facts clauses state38 steps39 = some state39 := by
  decide +kernel

def steps40 : List Step := [⟨.polynomial 47, [65, 32, 72, 27, 30, 60, 46], ⟨27, true, (146877/1000000)⟩⟩, ⟨.polynomial 48, [9, 76, 2], ⟨25, true, (164581/500000)⟩⟩, ⟨.polynomial 22, [1, 74, 67], ⟨28, true, (332877/1000000)⟩⟩, ⟨.polynomial 23, [3, 5, 67], ⟨34, true, (20907/50000)⟩⟩, ⟨.polynomial 27, [78, 7, 20], ⟨18, true, (397931/1000000)⟩⟩, ⟨.polynomial 28, [11, 72, 66], ⟨123, true, (354297/1000000)⟩⟩, ⟨.polynomial 49, [74, 71, 11], ⟨248, true, (4446/15625)⟩⟩, ⟨.barycentric ⟨(0,2,8), 7, 4,1, false⟩, [60, 72, 79, 6, 19, 76, 11], ⟨147, true, (78477/250000)⟩⟩]
def state40 : List Endpoint := [⟨147, true, (78477/250000)⟩, ⟨248, true, (4446/15625)⟩, ⟨123, true, (354297/1000000)⟩, ⟨18, true, (397931/1000000)⟩, ⟨34, true, (20907/50000)⟩, ⟨28, true, (332877/1000000)⟩, ⟨25, true, (164581/500000)⟩, ⟨27, true, (146877/1000000)⟩] ++ state39
theorem checked40 : replayWithCorners facts clauses state39 steps40 = some state40 := by
  decide +kernel

def kept41 : List Endpoint := [⟨147, true, (78477/250000)⟩, ⟨248, true, (4446/15625)⟩, ⟨123, true, (354297/1000000)⟩, ⟨18, true, (397931/1000000)⟩, ⟨34, true, (20907/50000)⟩, ⟨28, true, (332877/1000000)⟩, ⟨25, true, (164581/500000)⟩, ⟨27, true, (146877/1000000)⟩, ⟨256, true, (140887/1000000)⟩, ⟨24, true, (300311/1000000)⟩, ⟨368, true, (5893/20000)⟩, ⟨127, true, (323847/1000000)⟩, ⟨128, true, (1417/2000)⟩, ⟨146, true, (22809/125000)⟩, ⟨45, true, (432411/1000000)⟩, ⟨13, true, (347539/1000000)⟩, ⟨456, true, (246411/1000000)⟩, ⟨129, true, (77539/250000)⟩, ⟨127, false, (306/625)⟩, ⟨148, false, (10814/15625)⟩, ⟨138, false, (327570921141/500000000000)⟩, ⟨128, false, (804939920121/1000000000000)⟩, ⟨258, false, (793975364847/1000000000000)⟩, ⟨124, false, (847617/1000000)⟩, ⟨234, false, (155238510699/250000000000)⟩, ⟨14, false, (697811/1000000)⟩, ⟨45, false, (19199793873/31250000000)⟩, ⟨28, false, (31388237869/62500000000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (326444348381/1000000000000)⟩, ⟨458, true, (93/1000)⟩, ⟨378, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨278, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (80840580463/125000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (93/1000)⟩, ⟨78, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (300533/500000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked41 : references state40 [0, 1, 2, 3, 4, 5, 6, 7, 9, 15, 17, 18, 22, 25, 36, 40, 41, 46, 51, 52, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86] = some kept41 := by decide +kernel

def steps41 : List Step := [⟨.barycentric ⟨(0,2,8), 7, 1,8, true⟩, [27, 38, 45, 7, 3, 12], ⟨178, true, (204889/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 0,2, false⟩, [27, 17, 49, 50, 10, 7], ⟨26, true, (47641/500000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 0,3, false⟩, [28, 18, 50, 51, 6, 52], ⟨36, true, (38569/250000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 6, 2,7, false⟩, [28, 16, 50, 52, 10, 44, 14], ⟨267, true, (68927/500000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 6, 2,8, false⟩, [29, 17, 51, 53, 9, 5, 16], ⟨268, true, (88421/250000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 0,6, true⟩, [29, 42, 46, 49, 3, 2, 54], ⟨67, true, (102519/1000000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 4,1, false⟩, [24, 34, 2, 46, 48, 6], ⟨146, true, (182473/1000000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 1,8, true⟩, [25, 35, 3, 47, 19, 6], ⟨168, true, (173499/1000000)⟩⟩]
def state41 : List Endpoint := [⟨168, true, (173499/1000000)⟩, ⟨146, true, (182473/1000000)⟩, ⟨67, true, (102519/1000000)⟩, ⟨268, true, (88421/250000)⟩, ⟨267, true, (68927/500000)⟩, ⟨36, true, (38569/250000)⟩, ⟨26, true, (47641/500000)⟩, ⟨178, true, (204889/1000000)⟩] ++ kept41
theorem checked41 : replayWithCorners facts clauses kept41 steps41 = some state41 := by
  decide +kernel

def steps42 : List Step := [⟨.barycentric ⟨(2,8,1), 6, 1,8, false⟩, [29, 0, 3, 48, 29], ⟨168, false, (22391/62500)⟩⟩, ⟨.polynomial 50, [7, 57, 17], ⟨25, true, (329169/1000000)⟩⟩, ⟨.polynomial 36, [57, 4, 38], ⟨17, true, (288519/1000000)⟩⟩, ⟨.polynomial 39, [51, 7, 39], ⟨127, true, (161927/500000)⟩⟩, ⟨.polynomial 51, [21, 60, 2, 61, 38], ⟨26, true, (95283/1000000)⟩⟩, ⟨.polynomial 42, [64, 14, 18, 55, 34], ⟨24, true, (300323/1000000)⟩⟩, ⟨.polynomial 44, [54, 24, 9, 49, 5], ⟨236, true, (168301/1000000)⟩⟩, ⟨.polynomial 45, [56, 14, 53, 15, 33], ⟨478, true, (19709/200000)⟩⟩]
def state42 : List Endpoint := [⟨478, true, (19709/200000)⟩, ⟨236, true, (168301/1000000)⟩, ⟨24, true, (300323/1000000)⟩, ⟨26, true, (95283/1000000)⟩, ⟨127, true, (161927/500000)⟩, ⟨17, true, (288519/1000000)⟩, ⟨25, true, (329169/1000000)⟩, ⟨168, false, (22391/62500)⟩] ++ state41
theorem checked42 : replayWithCorners facts clauses state41 steps42 = some state42 := by
  decide +kernel

def steps43 : List Step := [⟨.polynomial 12, [17, 46, 28, 47, 38], ⟨148, true, (99989/500000)⟩⟩, ⟨.polynomial 13, [0, 4, 29, 66, 18, 64, 40], ⟨68, true, (32859/250000)⟩⟩, ⟨.polynomial 19, [33, 56, 52, 23, 7, 61, 39], ⟨37, true, (111947/1000000)⟩⟩, ⟨.polynomial 47, [57, 34, 64, 21, 24, 53, 39], ⟨27, true, (146881/1000000)⟩⟩, ⟨.polynomial 48, [7, 68, 28], ⟨25, true, (32917/100000)⟩⟩, ⟨.polynomial 22, [1, 66, 59], ⟨28, true, (332881/1000000)⟩⟩, ⟨.polynomial 52, [3, 67, 54], ⟨38, true, (297947/1000000)⟩⟩, ⟨.polynomial 27, [70, 5, 15], ⟨18, true, (79587/200000)⟩⟩]
def state43 : List Endpoint := [⟨18, true, (79587/200000)⟩, ⟨38, true, (297947/1000000)⟩, ⟨28, true, (332881/1000000)⟩, ⟨25, true, (32917/100000)⟩, ⟨27, true, (146881/1000000)⟩, ⟨37, true, (111947/1000000)⟩, ⟨68, true, (32859/250000)⟩, ⟨148, true, (99989/500000)⟩] ++ state42
theorem checked43 : replayWithCorners facts clauses state42 steps43 = some state43 := by
  decide +kernel

def steps44 : List Step := [⟨.polynomial 28, [9, 64, 59], ⟨123, true, (354301/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 7, 1,8, true⟩, [52, 63, 70, 5, 1, 37], ⟨178, true, (20489/100000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 0,2, false⟩, [52, 42, 74, 75, 12, 5], ⟨26, true, (19057/200000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 6, 2,7, false⟩, [52, 20, 74, 76, 7, 68, 15], ⟨267, true, (2154/15625)⟩⟩, ⟨.barycentric ⟨(0,4,1), 6, 7,8, false⟩, [53, 21, 75, 77, 73, 12, 2], ⟨678, true, (108651/1000000)⟩⟩, ⟨.polynomial 32, [57, 0], ⟨128, true, (708501/1000000)⟩⟩, ⟨.polynomial 53, [3, 76, 69], ⟨29, true, (56257/200000)⟩⟩, ⟨.polynomial 39, [71, 3, 59], ⟨127, true, (20241/62500)⟩⟩]
def state44 : List Endpoint := [⟨127, true, (20241/62500)⟩, ⟨29, true, (56257/200000)⟩, ⟨128, true, (708501/1000000)⟩, ⟨678, true, (108651/1000000)⟩, ⟨267, true, (2154/15625)⟩, ⟨26, true, (19057/200000)⟩, ⟨178, true, (20489/100000)⟩, ⟨123, true, (354301/1000000)⟩] ++ state43
theorem checked44 : replayWithCorners facts clauses state43 steps44 = some state44 := by
  decide +kernel

def kept45 : List Endpoint := [⟨127, true, (20241/62500)⟩, ⟨29, true, (56257/200000)⟩, ⟨128, true, (708501/1000000)⟩, ⟨678, true, (108651/1000000)⟩, ⟨178, true, (20489/100000)⟩, ⟨123, true, (354301/1000000)⟩, ⟨38, true, (297947/1000000)⟩, ⟨28, true, (332881/1000000)⟩, ⟨17, true, (288519/1000000)⟩, ⟨168, true, (173499/1000000)⟩, ⟨146, true, (182473/1000000)⟩, ⟨147, true, (78477/250000)⟩, ⟨45, true, (432411/1000000)⟩, ⟨13, true, (347539/1000000)⟩, ⟨129, true, (77539/250000)⟩, ⟨127, false, (306/625)⟩, ⟨148, false, (10814/15625)⟩, ⟨138, false, (327570921141/500000000000)⟩, ⟨128, false, (804939920121/1000000000000)⟩, ⟨124, false, (847617/1000000)⟩, ⟨14, false, (697811/1000000)⟩, ⟨159, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨378, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨278, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨78, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked45 : references state44 [0, 1, 2, 3, 6, 7, 9, 10, 21, 24, 25, 32, 46, 47, 49, 50, 51, 52, 53, 55, 57, 61, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 77, 78, 79, 80, 81, 83] = some kept45 := by decide +kernel

def steps45 : List Step := [⟨.polynomial 41, [24, 23, 3], ⟨368, true, (294651/1000000)⟩⟩, ⟨.polynomial 45, [33, 5, 30, 12, 16], ⟨478, true, (49273/500000)⟩⟩, ⟨.polynomial 47, [31, 15, 35, 7, 9, 27, 19], ⟨27, true, (73441/500000)⟩⟩, ⟨.polynomial 22, [0, 36, 32], ⟨28, true, (166441/500000)⟩⟩, ⟨.polynomial 49, [36, 33, 2], ⟨248, true, (142273/500000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 6, 2,8, false⟩, [25, 15, 40, 42, 1, 0, 7], ⟨268, true, (353687/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 6, 4,1, true⟩, [24, 15, 0, 37, 25, 22], ⟨146, false, (45721/100000)⟩⟩]
def state45 : List Endpoint := [⟨146, false, (45721/100000)⟩, ⟨268, true, (353687/1000000)⟩, ⟨248, true, (142273/500000)⟩, ⟨28, true, (166441/500000)⟩, ⟨27, true, (73441/500000)⟩, ⟨478, true, (49273/500000)⟩, ⟨368, true, (294651/1000000)⟩] ++ kept45
theorem checked45 : replayWithCorners facts clauses kept45 steps45 = some state45 := by
  decide +kernel

def factor0 : Polynomial := [(1,[1, 11]), (-1,[0, 1]), (1,[0, 10]), ((-166441/500000),[])]
def factor1 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor2 : Polynomial := [(1,[2, 11]), (-1,[0, 2]), (1,[0, 10]), ((-297947/1000000),[])]
def factor3 : Polynomial := [(1,[2, 5]), (-1,[0, 2]), ((-347539/1000000),[])]
def factor4 : Polynomial := [((567589/1000000),[]), (-1,[0]), (-1,[3, 4]), (1,[0, 4])]
def factor5 : Polynomial := [(-1,[11]), (1,[1, 11]), (1,[3, 10]), (-1,[1, 3]), ((-142273/500000),[])]
def factor6 : Polynomial := [(1,[1, 11]), (1,[5, 10]), (-1,[1, 5]), ((-708501/1000000),[])]
def factor7 : Polynomial := [(1,[1, 13]), (1,[5, 12]), (-1,[1, 5]), ((-77539/250000),[])]
def factor8 : Polynomial := [(-1,[11]), (1,[2, 11]), (1,[3, 10]), (-1,[2, 3]), ((-93/1000),[])]
def factor9 : Polynomial := [(1,[4, 13]), (1,[5, 12]), (-1,[4, 5]), (-1,[12]), ((-93/1000),[])]
def factor10 : Polynomial := [(-1,[2, 7]), (-1,[5, 6]), (1,[2, 5]), ((-93/1000),[])]
def factor11 : Polynomial := [(1,[9]), (-1,[2, 9]), (-1,[3, 8]), (1,[2, 3]), ((-93/1000),[])]
def factor12 : Polynomial := [(1,[8, 11]), (-1,[0, 8]), (-1,[9, 10]), (1,[0, 10]), ((-93/1000),[])]
def factor13 : Polynomial := [(1,[1, 7]), (1,[5, 6]), (-1,[1, 5]), ((-93/1000),[])]
def factor14 : Polynomial := [(-1,[6, 13]), (1,[1, 13]), (1,[7, 12]), (-1,[1, 7]), ((-93/1000),[])]
def factor15 : Polynomial := [(-1,[8, 11]), (1,[1, 11]), (1,[9, 10]), (-1,[1, 9]), ((-93/1000),[])]
def factor16 : Polynomial := [(1,[1, 9]), (1,[5, 8]), (-1,[1, 5]), ((-20241/62500),[])]
def factor17 : Polynomial := [(-1,[6, 11]), (1,[1, 11]), (1,[7, 10]), (-1,[1, 7]), ((-353687/1000000),[])]
def factor18 : Polynomial := [(1,[2]),(-1,[4])]
def factor19 : Polynomial := [(1,[4]), (-1,[12]), (-1,[4, 5]), (1,[5, 12]), ((-93/1000),[])]
def factor20 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
namespace CoordinateRelation21
def rel : Relation := Relation.quad (2,3,8,4) [7] false
end CoordinateRelation21
def factor21 : Polynomial := [(1,[2, 11]), (-1,[11]), (1,[3, 10]), (-1,[1, 3]), ((-449/1000),[])]
namespace CoordinateRelation22
def terms : SignedPoly := earSupportTerms (1,6,3,8,4) true (33212169/25000000)
end CoordinateRelation22
def factor22 : Polynomial := [((-45721/100000),[11]), ((21781919/25000000),[5, 10]), ((-21781919/25000000),[5]), ((45721/100000),[3, 10]), ((33212169/25000000),[7]), ((-33212169/25000000),[3, 6]), ((33212169/25000000),[6, 11]), ((-33212169/25000000),[7, 10])]
def factor23 : Polynomial := [(1,[5, 6]), (-1,[0, 6]), ((-93/1000),[])]
def factor24 : Polynomial := [(1,[5, 8]), (-1,[0, 8]), ((-288519/1000000),[])]
def factor25 : Polynomial := [(1,[8, 11]), (-1,[7, 8]), (-1,[6, 11]), (-1,[9, 10]), (1,[6, 9]), (1,[7, 10]), ((-108651/1000000),[])]
namespace CoordinateRelation26
def rel : Relation := Relation.quad (0,2,7,1) [6] false
end CoordinateRelation26
def factor26 : Polynomial := [(1,[1, 9]), (-1,[0, 1]), (1,[5, 8]), ((-449/1000),[])]
def factor27 : Polynomial := [(1,[1, 13]), (-1,[0, 1]), (1,[0, 12]), ((-56257/200000),[])]
def factor28 : Polynomial := [(1,[4, 11]), (-1,[3, 4]), (-1,[11]), (-1,[10]), ((907/1000),[]), (1,[3, 10])]
def factor29 : Polynomial := [(-1,[8, 11]), (1,[2, 11]), (1,[9, 10]), (-1,[2, 9]), ((-93/1000),[])]
def factor30 : Polynomial := [(-1,[4, 7]), (1,[0, 4]), (1,[6]), (-1,[0, 6]), ((-93/1000),[])]
def factor31 : Polynomial := [(1,[7]), (-1,[0]), (-1,[3, 6]), (1,[0, 6]), ((-93/1000),[])]
def factor32 : Polynomial := [(1,[6, 13]), (-1,[0, 6]), (-1,[7, 12]), (1,[0, 12]), ((-93/1000),[])]
def factor33 : Polynomial := [(1,[3]), (-1,[11]), (-1,[2, 3]), (1,[2, 11]), ((-93/1000),[])]
namespace CoordinateRelation34
def rel : Relation := Relation.quad (0,2,9,1) [6] false
end CoordinateRelation34
def factor34 : Polynomial := [(1,[1, 13]), (-1,[0, 1]), (1,[5, 12]), ((-449/1000),[])]
namespace CoordinateRelation35
def rel : Relation := Relation.quad (0,2,8,6) [7] false
end CoordinateRelation35
def factor35 : Polynomial := [(1,[1, 11]), (-1,[0, 1]), (-1,[6, 11]), (1,[0, 6]), (1,[7, 10]), ((-449/1000),[])]
namespace CoordinateRelation36
def rel : Relation := Relation.quad (0,3,7,1) [6] false
end CoordinateRelation36
def factor36 : Polynomial := [(1,[2, 9]), (-1,[0, 2]), (1,[5, 8]), ((-449/1000),[])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13, factor14, factor15, factor16, factor17, factor18, factor19, factor20, factor21, factor22, factor23, factor24, factor25, factor26, factor27, factor28, factor29, factor30, factor31, factor32, factor33, factor34, factor35, factor36]
theorem coordinateFactors_hold (p : MixedPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state45, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
  · have he := hb (⟨28, true, (166441/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,8) true hs (by decide) (by decide +kernel)
    change (((166441/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,8)) at he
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
  · have he := hb (⟨38, true, (297947/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,8) true hs (by decide) (by decide +kernel)
    change (((297947/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,8)) at he
    rw [← hsg] at he
    unfold factor2
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨13, true, (347539/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,1) true hs (by decide) (by decide +kernel)
    change (((347539/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,1)) at he
    rw [← hsg] at he
    unfold factor3
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨45, true, (432411/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,5) true hs (by decide) (by decide +kernel)
    change (((432411/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,5)) at he
    rw [← hsg] at he
    unfold factor4
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨248, true, (142273/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,8) false hs (by decide) (by decide +kernel)
    change (((142273/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,8)) at he
    rw [← hsg] at he
    unfold factor5
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨128, true, (708501/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,1,8) false hs (by decide) (by decide +kernel)
    change (((708501/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,1,8)) at he
    rw [← hsg] at he
    unfold factor6
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨129, true, (77539/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,1,9) false hs (by decide) (by decide +kernel)
    change (((77539/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,1,9)) at he
    rw [← hsg] at he
    unfold factor7
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨348, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,8) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,8)) at he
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
  · have he := hb (⟨136, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,1,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,1,6)) at he
    rw [← hsg] at he
    unfold factor10
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨347, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,7)) at he
    rw [← hsg] at he
    unfold factor11
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨78, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,7,8) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,7,8)) at he
    rw [← hsg] at he
    unfold factor12
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨126, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,1,6) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,1,6)) at he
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
  · have he := hb (⟨278, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,7,8) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,7,8)) at he
    rw [← hsg] at he
    unfold factor15
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨127, true, (20241/62500)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,1,7) false hs (by decide) (by decide +kernel)
    change (((20241/62500):ℚ):ℝ) ≤ areaVars W (areaIndex (2,1,7)) at he
    rw [← hsg] at he
    unfold factor16
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨268, true, (353687/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,6,8) false hs (by decide) (by decide +kernel)
    change (((353687/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,6,8)) at he
    rw [← hsg] at he
    unfold factor17
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.2.2
    unfold factor18
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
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
  · have hr := quad_cost_clause p.domain hs (2,3,8,4) [7] false (by decide +kernel)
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
  · have hr := ear_support_clause hs 1 6 3 8 4 true (3049/10000) (1357/2500) (3049/10000) (33212169/25000000)
      (by decide +kernel) (by norm_num)
      (square_floor hs (1,6,3) true (3049/10000) (93/1000) (by decide) (by decide +kernel) (by norm_num) (hb (⟨136, true, (93/1000)⟩) (by decide +kernel)))
      (square_floor hs (6,3,8) true (1357/2500) (294651/1000000) (by decide) (by decide +kernel) (by norm_num) (hb (⟨368, true, (294651/1000000)⟩) (by decide +kernel)))
      (square_floor hs (3,8,4) true (3049/10000) (93/1000) (by decide) (by decide +kernel) (by norm_num) (hb (⟨348, true, (93/1000)⟩) (by decide +kernel))) (by decide +kernel)
    have hrel := nonneg_of_index_clause (p := CoordinateRelation22.terms) hs (by decide +kernel) hr
    have hU := hb (⟨146, false, (45721/100000)⟩) (by decide +kernel)
    have hX := signed_areaVars_index (4,1,6) true hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (4,1,6)) ≤ (((45721/100000):ℚ):ℝ) at hU
    rw [← hX] at hU
    have hY : OrientHolds true (Bracket.eval W (4,1,8)) :=
      Bracket.read_sound (b := (4,1,8)) (sg := true) hs (by decide +kernel)
    have hy : 0 ≤ sgArea true (Bracket.eval W (4,1,8)) := by
      rw [sgArea_eq_abs hY]; exact abs_nonneg _
    have hM := mul_le_mul_of_nonneg_right hU hy
    unfold factor22
    norm_num [CoordinateRelation22.terms,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel hM ⊢
    nlinarith only [hrel,hM]
  · have he := hb (⟨16, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,6) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,6)) at he
    rw [← hsg] at he
    unfold factor23
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨17, true, (288519/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,7) false hs (by decide) (by decide +kernel)
    change (((288519/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,7)) at he
    rw [← hsg] at he
    unfold factor24
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨678, true, (108651/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (6,7,8) true hs (by decide) (by decide +kernel)
    change (((108651/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (6,7,8)) at he
    rw [← hsg] at he
    unfold factor25
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have hr := quad_cost_clause p.domain hs (0,2,7,1) [6] false (by decide +kernel)
    change Clause.Holds (areaVars W) [(CoordinateRelation26.rel.index facts true).getD []] at hr
    have hel : (CoordinateRelation26.rel.index facts true).getD [] = (CoordinateRelation26.rel.terms.index facts).getD [] := by decide +kernel
    rw [hel] at hr
    have hrel := nonneg_of_index_clause (p := CoordinateRelation26.rel.terms) hs (by decide +kernel) hr
    unfold factor26
    norm_num [CoordinateRelation26.rel,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]
  · have he := hb (⟨29, true, (56257/200000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,9) true hs (by decide) (by decide +kernel)
    change (((56257/200000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,9)) at he
    rw [← hsg] at he
    unfold factor27
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨458, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,5,8) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,5,8)) at he
    rw [← hsg] at he
    unfold factor28
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨378, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,7,8) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,7,8)) at he
    rw [← hsg] at he
    unfold factor29
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨56, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,5,6) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,5,6)) at he
    rw [← hsg] at he
    unfold factor30
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨46, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,6)) at he
    rw [← hsg] at he
    unfold factor31
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨69, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,6,9) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,6,9)) at he
    rw [← hsg] at he
    unfold factor32
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.projected_budgets.2.t4
    unfold factor33
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have hr := quad_cost_clause p.domain hs (0,2,9,1) [6] false (by decide +kernel)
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
  · have hr := quad_cost_clause p.domain hs (0,2,8,6) [7] false (by decide +kernel)
    change Clause.Holds (areaVars W) [(CoordinateRelation35.rel.index facts true).getD []] at hr
    have hel : (CoordinateRelation35.rel.index facts true).getD [] = (CoordinateRelation35.rel.terms.index facts).getD [] := by decide +kernel
    rw [hel] at hr
    have hrel := nonneg_of_index_clause (p := CoordinateRelation35.rel.terms) hs (by decide +kernel) hr
    unfold factor35
    norm_num [CoordinateRelation35.rel,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]
  · have hr := quad_cost_clause p.domain hs (0,3,7,1) [6] false (by decide +kernel)
    change Clause.Holds (areaVars W) [(CoordinateRelation36.rel.index facts true).getD []] at hr
    have hel : (CoordinateRelation36.rel.index facts true).getD [] = (CoordinateRelation36.rel.terms.index facts).getD [] := by decide +kernel
    rw [hel] at hr
    have hrel := nonneg_of_index_clause (p := CoordinateRelation36.rel.terms) hs (by decide +kernel) hr
    unfold factor36
    norm_num [CoordinateRelation36.rel,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]

def terminalBox : Box := [((145737/500000),(156459/500000)), ((228731/1000000),(23587/100000)), ((190337/250000),(793309/1000000)), ((323053/500000),(688571/1000000)), ((190337/250000),(793309/1000000)), ((78673/100000),(800847/1000000)), ((46279/250000),(107433/500000)), ((448623/1000000),(122671/250000)), ((593889/1000000),(672087/1000000)), ((221529/1000000),(256517/1000000)), ((964891/1000000),1), ((1909/8000),(298883/1000000)), ((351977/1000000),(358293/1000000)), ((123161/125000),1)]

def box0 : Box := [((176499/1000000),(223119/500000)), ((69287/500000),(79319/200000)), ((300533/500000),(865861/1000000)), ((54211/100000),(20679/25000)), ((300533/500000),(865861/1000000)), ((742549/1000000),(847617/1000000)), ((18611/125000),(385139/1000000)), ((334749/1000000),(298899/500000)), ((87443/200000),(824367/1000000)), ((152687/1000000),(26651/62500)), ((879161/1000000),1), ((175811/1000000),(496841/1000000)), ((255557/1000000),(16261/31250)), ((916633/1000000),1)]
def cutGroup0 : List Cut := [⟨0,0,true,(176499/1000000)⟩, ⟨1,1,true,(69287/500000)⟩, ⟨2,11,true,(175811/1000000)⟩, ⟨3,0,false,(223119/500000)⟩, ⟨4,3,false,(20679/25000)⟩, ⟨5,11,false,(496841/1000000)⟩, ⟨6,1,false,(79319/200000)⟩, ⟨6,5,true,(742549/1000000)⟩]
theorem cutCheck0 : refineBox coordinateFactors Stage0.terminalBox cutGroup0 = some box0 := by
  decide +kernel

def box1 : Box := [((176499/1000000),(223119/500000)), ((69287/500000),(79319/200000)), ((300533/500000),(42861/50000)), ((54211/100000),(20679/25000)), ((641419/1000000),(865861/1000000)), ((742549/1000000),(841209/1000000)), ((18611/125000),(385139/1000000)), ((334749/1000000),(146653/250000)), ((87443/200000),(824367/1000000)), ((152687/1000000),(26651/62500)), ((893221/1000000),1), ((175811/1000000),(496841/1000000)), ((140093/500000),(126157/250000)), ((186653/200000),1)]
def cutGroup1 : List Cut := [⟨6,10,true,(893221/1000000)⟩, ⟨7,12,true,(140093/500000)⟩, ⟨8,2,false,(42861/50000)⟩, ⟨9,4,true,(641419/1000000)⟩, ⟨9,5,false,(841209/1000000)⟩, ⟨9,12,false,(126157/250000)⟩, ⟨9,13,true,(186653/200000)⟩, ⟨10,7,false,(146653/250000)⟩]
theorem cutCheck1 : refineBox coordinateFactors box0 cutGroup1 = some box1 := by
  decide +kernel

def box2 : Box := [((176499/1000000),(223119/500000)), ((69287/500000),(79319/200000)), ((641419/1000000),(42861/50000)), ((54211/100000),(20679/25000)), ((641419/1000000),(865861/1000000)), ((742549/1000000),(841209/1000000)), ((30499/200000),(366969/1000000)), ((385161/1000000),(146653/250000)), ((9171/20000),(818393/1000000)), ((4149/25000),(98663/250000)), ((893221/1000000),1), ((175811/1000000),(496841/1000000)), ((140093/500000),(126157/250000)), ((186653/200000),1)]
def cutGroup2 : List Cut := [⟨11,8,false,(818393/1000000)⟩, ⟨12,9,false,(98663/250000)⟩, ⟨13,6,true,(30499/200000)⟩, ⟨14,6,false,(366969/1000000)⟩, ⟨15,9,true,(4149/25000)⟩, ⟨16,8,true,(9171/20000)⟩, ⟨17,7,true,(385161/1000000)⟩, ⟨18,2,true,(641419/1000000)⟩]
theorem cutCheck2 : refineBox coordinateFactors box1 cutGroup2 = some box2 := by
  decide +kernel

def box3 : Box := [((112559/500000),(223119/500000)), ((9471/62500),(79319/200000)), ((641419/1000000),(42861/50000)), ((110309/200000),(20679/25000)), ((641419/1000000),(42861/50000)), ((742549/1000000),(838831/1000000)), ((30499/200000),(344159/1000000)), ((385161/1000000),(146653/250000)), ((9171/20000),(818393/1000000)), ((4149/25000),(98663/250000)), ((893221/1000000),1), ((175811/1000000),(496841/1000000)), ((140093/500000),(495987/1000000)), ((186653/200000),1)]
def cutGroup3 : List Cut := [⟨18,4,false,(42861/50000)⟩, ⟨19,5,false,(838831/1000000)⟩, ⟨19,12,false,(495987/1000000)⟩, ⟨20,1,true,(35103/250000)⟩, ⟨21,3,true,(110309/200000)⟩, ⟨22,6,false,(344159/1000000)⟩, ⟨0,0,true,(112559/500000)⟩, ⟨1,1,true,(9471/62500)⟩]
theorem cutCheck3 : refineBox coordinateFactors box2 cutGroup3 = some box3 := by
  decide +kernel

def box4 : Box := [((112559/500000),(216703/500000)), ((9471/62500),(156967/500000)), ((641419/1000000),(42861/50000)), ((110309/200000),(379523/500000)), ((641419/1000000),(42861/50000)), ((75937/100000),(838831/1000000)), ((30499/200000),(344159/1000000)), ((385161/1000000),(146653/250000)), ((9171/20000),(818393/1000000)), ((4149/25000),(98663/250000)), ((459813/500000),1), ((43009/200000),(1324/3125)), ((154479/500000),(495987/1000000)), ((186653/200000),1)]
def cutGroup4 : List Cut := [⟨2,11,true,(43009/200000)⟩, ⟨3,0,false,(216703/500000)⟩, ⟨4,3,false,(379523/500000)⟩, ⟨5,11,false,(1324/3125)⟩, ⟨6,1,false,(156967/500000)⟩, ⟨6,5,true,(75937/100000)⟩, ⟨6,10,true,(459813/500000)⟩, ⟨7,12,true,(154479/500000)⟩]
theorem cutCheck4 : refineBox coordinateFactors box3 cutGroup4 = some box4 := by
  decide +kernel

def box5 : Box := [((112559/500000),(216703/500000)), ((9471/62500),(156967/500000)), ((641419/1000000),(165809/200000)), ((110309/200000),(379523/500000)), ((695443/1000000),(42861/50000)), ((75937/100000),(415187/500000)), ((153653/1000000),(332503/1000000)), ((385161/1000000),(282149/500000)), ((9171/20000),(818393/1000000)), ((4149/25000),(98663/250000)), ((459813/500000),1), ((43009/200000),(1324/3125)), ((154479/500000),(94147/200000)), ((954587/1000000),1)]
def cutGroup5 : List Cut := [⟨8,2,false,(165809/200000)⟩, ⟨9,4,true,(695443/1000000)⟩, ⟨9,5,false,(415187/500000)⟩, ⟨9,12,false,(94147/200000)⟩, ⟨9,13,true,(954587/1000000)⟩, ⟨23,6,true,(153653/1000000)⟩, ⟨10,6,false,(332503/1000000)⟩, ⟨10,7,false,(282149/500000)⟩]
theorem cutCheck5 : refineBox coordinateFactors box4 cutGroup5 = some box5 := by
  decide +kernel

def box6 : Box := [((112559/500000),(216703/500000)), ((9471/62500),(156967/500000)), ((641419/1000000),(165809/200000)), ((110309/200000),(379523/500000)), ((695443/1000000),(42861/50000)), ((75937/100000),(415187/500000)), ((80277/500000),(309417/1000000)), ((385161/1000000),(282149/500000)), ((480273/1000000),(49713/62500)), ((18657/100000),(33577/100000)), ((459813/500000),1), ((43009/200000),(1324/3125)), ((154479/500000),(94147/200000)), ((954587/1000000),1)]
def cutGroup6 : List Cut := [⟨24,8,true,(476689/1000000)⟩, ⟨11,8,false,(49713/62500)⟩, ⟨25,9,false,(382251/1000000)⟩, ⟨12,9,false,(33577/100000)⟩, ⟨13,6,true,(80277/500000)⟩, ⟨14,6,false,(309417/1000000)⟩, ⟨15,9,true,(18657/100000)⟩, ⟨16,8,true,(480273/1000000)⟩]
theorem cutCheck6 : refineBox coordinateFactors box5 cutGroup6 = some box6 := by
  decide +kernel

def box7 : Box := [((112559/500000),(216703/500000)), ((78011/500000),(156967/500000)), ((695443/1000000),(165809/200000)), ((575563/1000000),(379523/500000)), ((695443/1000000),(165809/200000)), ((75937/100000),(12831/15625)), ((80277/500000),(309417/1000000)), ((419141/1000000),(282149/500000)), ((504469/1000000),(49713/62500)), ((18657/100000),(33577/100000)), ((459813/500000),1), ((43009/200000),(1324/3125)), ((154479/500000),(1383/3125)), ((954587/1000000),1)]
def cutGroup7 : List Cut := [⟨17,7,true,(419141/1000000)⟩, ⟨18,2,true,(695443/1000000)⟩, ⟨18,4,false,(165809/200000)⟩, ⟨19,5,false,(12831/15625)⟩, ⟨19,12,false,(1383/3125)⟩, ⟨20,1,true,(78011/500000)⟩, ⟨26,8,true,(504469/1000000)⟩, ⟨21,3,true,(575563/1000000)⟩]
theorem cutCheck7 : refineBox coordinateFactors box6 cutGroup7 = some box7 := by
  decide +kernel

def box8 : Box := [((145667/500000),(20099/50000)), ((175521/1000000),(156967/500000)), ((695443/1000000),(165809/200000)), ((583747/1000000),(688571/1000000)), ((695443/1000000),(165809/200000)), ((75937/100000),(12831/15625)), ((80277/500000),(309417/1000000)), ((419141/1000000),(282149/500000)), ((504469/1000000),(49713/62500)), ((18657/100000),(33577/100000)), ((459813/500000),1), ((1909/8000),(343449/1000000)), ((154479/500000),(1383/3125)), ((954587/1000000),1)]
def cutGroup8 : List Cut := [⟨0,0,true,(145667/500000)⟩, ⟨27,1,true,(987/6250)⟩, ⟨1,1,true,(175521/1000000)⟩, ⟨2,11,true,(1909/8000)⟩, ⟨3,0,false,(20099/50000)⟩, ⟨4,3,false,(688571/1000000)⟩, ⟨5,3,true,(583747/1000000)⟩, ⟨5,11,false,(343449/1000000)⟩]
theorem cutCheck8 : refineBox coordinateFactors box7 cutGroup8 = some box8 := by
  decide +kernel

def box9 : Box := [((145667/500000),(20099/50000)), ((175521/1000000),(23587/100000)), ((695443/1000000),(793309/1000000)), ((583747/1000000),(688571/1000000)), ((190337/250000),(81761/100000)), ((157243/200000),(405349/500000)), ((80277/500000),(309417/1000000)), ((419141/1000000),(282149/500000)), ((504469/1000000),(49713/62500)), ((18657/100000),(33577/100000)), ((964891/1000000),1), ((1909/8000),(343449/1000000)), ((81583/250000),(1383/3125)), ((954587/1000000),1)]
def cutGroup9 : List Cut := [⟨6,1,false,(23587/100000)⟩, ⟨6,5,true,(157243/200000)⟩, ⟨6,10,true,(964891/1000000)⟩, ⟨7,12,true,(81583/250000)⟩, ⟨8,2,false,(793309/1000000)⟩, ⟨28,4,false,(81761/100000)⟩, ⟨9,4,true,(190337/250000)⟩, ⟨9,5,false,(405349/500000)⟩]
theorem cutCheck9 : refineBox coordinateFactors box8 cutGroup9 = some box9 := by
  decide +kernel

def box10 : Box := [((145667/500000),(20099/50000)), ((175521/1000000),(23587/100000)), ((695443/1000000),(793309/1000000)), ((583747/1000000),(688571/1000000)), ((190337/250000),(81761/100000)), ((157243/200000),(405349/500000)), ((35813/200000),(268443/1000000)), ((419141/1000000),(255239/500000)), ((555523/1000000),(367127/500000)), ((18657/100000),(301533/1000000)), ((964891/1000000),1), ((1909/8000),(343449/1000000)), ((81583/250000),(191297/500000)), ((123161/125000),1)]
def cutGroup10 : List Cut := [⟨9,12,false,(191297/500000)⟩, ⟨9,13,true,(123161/125000)⟩, ⟨23,6,true,(35813/200000)⟩, ⟨10,6,false,(268443/1000000)⟩, ⟨10,7,false,(255239/500000)⟩, ⟨29,8,false,(367127/500000)⟩, ⟨24,8,true,(555523/1000000)⟩, ⟨25,9,false,(301533/1000000)⟩]
theorem cutCheck10 : refineBox coordinateFactors box9 cutGroup10 = some box10 := by
  decide +kernel

def box11 : Box := [((145737/500000),(3571/10000)), ((175521/1000000),(23587/100000)), ((695443/1000000),(793309/1000000)), ((583747/1000000),(688571/1000000)), ((190337/250000),(81761/100000)), ((157243/200000),(405349/500000)), ((23/125),(107433/500000)), ((436809/1000000),(122671/250000)), ((555523/1000000),(672087/1000000)), ((18657/100000),(256517/1000000)), ((964891/1000000),1), ((1909/8000),(343449/1000000)), ((81583/250000),(191297/500000)), ((123161/125000),1)]
def cutGroup11 : List Cut := [⟨30,0,true,(145737/500000)⟩, ⟨30,7,false,(122671/250000)⟩, ⟨31,0,false,(3571/10000)⟩, ⟨31,7,true,(436809/1000000)⟩, ⟨12,9,false,(256517/1000000)⟩, ⟨13,6,true,(23/125)⟩, ⟨14,6,false,(107433/500000)⟩, ⟨15,8,false,(672087/1000000)⟩]
theorem cutCheck11 : refineBox coordinateFactors box10 cutGroup11 = some box11 := by
  decide +kernel

def box12 : Box := [((145737/500000),(3571/10000)), ((175521/1000000),(23587/100000)), ((190337/250000),(793309/1000000)), ((628313/1000000),(688571/1000000)), ((190337/250000),(793309/1000000)), ((157243/200000),(800847/1000000)), ((46279/250000),(107433/500000)), ((436809/1000000),(122671/250000)), ((555523/1000000),(672087/1000000)), ((221529/1000000),(256517/1000000)), ((964891/1000000),1), ((1909/8000),(298883/1000000)), ((81583/250000),(191297/500000)), ((123161/125000),1)]
def cutGroup12 : List Cut := [⟨15,9,true,(221529/1000000)⟩, ⟨15,11,false,(40283/125000)⟩, ⟨32,6,true,(46279/250000)⟩, ⟨18,2,true,(190337/250000)⟩, ⟨18,4,false,(793309/1000000)⟩, ⟨33,3,true,(628313/1000000)⟩, ⟨33,11,false,(298883/1000000)⟩, ⟨19,5,false,(800847/1000000)⟩]
theorem cutCheck12 : refineBox coordinateFactors box11 cutGroup12 = some box12 := by
  decide +kernel

def box13 : Box := [((145737/500000),(156459/500000)), ((228731/1000000),(23587/100000)), ((190337/250000),(793309/1000000)), ((628313/1000000),(688571/1000000)), ((190337/250000),(793309/1000000)), ((78673/100000),(800847/1000000)), ((46279/250000),(107433/500000)), ((448623/1000000),(122671/250000)), ((4549/8000),(672087/1000000)), ((221529/1000000),(256517/1000000)), ((964891/1000000),1), ((1909/8000),(298883/1000000)), ((351977/1000000),(358293/1000000)), ((123161/125000),1)]
def cutGroup13 : List Cut := [⟨19,12,false,(358293/1000000)⟩, ⟨20,1,true,(182577/1000000)⟩, ⟨26,8,true,(4549/8000)⟩, ⟨34,0,false,(156459/500000)⟩, ⟨34,1,true,(228731/1000000)⟩, ⟨34,5,true,(78673/100000)⟩, ⟨34,12,true,(351977/1000000)⟩, ⟨35,7,true,(448623/1000000)⟩]
theorem cutCheck13 : refineBox coordinateFactors box12 cutGroup13 = some box13 := by
  decide +kernel

def cutGroup14 : List Cut := [⟨36,8,true,(593889/1000000)⟩, ⟨21,3,true,(323053/500000)⟩]
theorem cutCheck14 : refineBox coordinateFactors box13 cutGroup14 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : MixedPlacement a h b c e f X) (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state45, e.Holds (areaVars W)) :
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
  have hbox := refineBox_sound hbox hf cutCheck14
  exact hbox

theorem phaseOne_box (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 7 2)
    (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAEP : OrientHolds true (Bracket.eval W (0,4,6)))
    (hAQR : OrientHolds true (Bracket.eval W (0,7,8)))
    (hBEQ : OrientHolds false (Bracket.eval W (2,4,7)))
    (hBFP : OrientHolds true (Bracket.eval W (2,5,6)))
    (hBHP : OrientHolds false (Bracket.eval W (2,1,6)))
    (hBPS : OrientHolds false (Bracket.eval W (2,6,9)))
    (hBQR : OrientHolds false (Bracket.eval W (2,7,8))) : terminalBox.Holds (coords a h b c e f X) := by
  have hs := signs_hold p hc hbox hAFP hAEP hAQR hBEQ hBFP hBHP hBPS hBQR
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
  have hkept20 := retain_endpoints hstate19 retainChecked20
  have hstate20 := replayWithCorners_sound hs hx hr hkept20 checked20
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
  have hkept41 := retain_endpoints hstate40 retainChecked41
  have hstate41 := replayWithCorners_sound hs hx hr hkept41 checked41
  have hstate42 := replayWithCorners_sound hs hx hr hstate41 checked42
  have hstate43 := replayWithCorners_sound hs hx hr hstate42 checked43
  have hstate44 := replayWithCorners_sound hs hx hr hstate43 checked44
  have hkept45 := retain_endpoints hstate44 retainChecked45
  have hstate45 := replayWithCorners_sound hs hx hr hkept45 checked45
  exact coordinate_bounds p hbox hs hstate45


end Stage1

namespace Stage2

def facts : List SFact := [Bracket.fact (7,8,9) true, Bracket.fact (6,8,9) true, Bracket.fact (5,7,8) true, Bracket.fact (5,6,8) true, Bracket.fact (4,7,9) false, Bracket.fact (4,6,9) false, Bracket.fact (4,1,7) true, Bracket.fact (4,1,6) true, Bracket.fact (3,7,9) false, Bracket.fact (3,6,9) false, Bracket.fact (3,5,7) true, Bracket.fact (3,5,6) true, Bracket.fact (2,7,9) true, Bracket.fact (2,6,8) false, Bracket.fact (2,1,7) false, Bracket.fact (2,5,7) false, Bracket.fact (2,4,6) true, Bracket.fact (0,7,9) true, Bracket.fact (0,6,9) true, Bracket.fact (0,6,8) false, Bracket.fact (0,5,7) false, Bracket.fact (0,4,7) false, Bracket.fact (0,5,6) false, Bracket.fact (0,4,6) true, Bracket.fact (0,7,8) true, Bracket.fact (2,4,7) false, Bracket.fact (2,5,6) true, Bracket.fact (2,1,6) false, Bracket.fact (2,6,9) false, Bracket.fact (2,7,8) false] ++ base

theorem signs_hold (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 7 2)
    (hbox : Stage1.terminalBox.Holds (coords a h b c e f X))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAEP : OrientHolds true (Bracket.eval W (0,4,6)))
    (hAQR : OrientHolds true (Bracket.eval W (0,7,8)))
    (hBEQ : OrientHolds false (Bracket.eval W (2,4,7)))
    (hBFP : OrientHolds true (Bracket.eval W (2,5,6)))
    (hBHP : OrientHolds false (Bracket.eval W (2,1,6)))
    (hBPS : OrientHolds false (Bracket.eval W (2,6,9)))
    (hBQR : OrientHolds false (Bracket.eval W (2,7,8))) : AllHold (SFact.Holds W) facts := by
  have hP := p.lower_in_radial_octagon
  have hQ := p.upper_in_radial_octagon
  let tb0 := Bracket.fact (0,5,6) false :: Bracket.fact (0,4,6) true :: Bracket.fact (0,7,8) true :: Bracket.fact (2,4,7) false :: Bracket.fact (2,5,6) true :: Bracket.fact (2,1,6) false :: Bracket.fact (2,6,9) false :: Bracket.fact (2,7,8) false :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) false hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,6) true hAEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,7,8) true hAQR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,4,7) false hBEQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,5,6) true hBFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,1,6) false hBHP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,6,9) false hBPS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,7,8) false hBQR, base_holds p hc⟩⟩⟩⟩⟩⟩⟩⟩
  have hf0 : SFact.Holds W (Bracket.fact (0,4,7) false) := by
    apply Bracket.fact_intro (0,4,7) false
    have hl := p.domain.abs_clearance (a := 0) (b := 4) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 4 7 true
            [(1,[9]), (-1,[0]), (-1,[3, 8]), (1,[0, 8])] ((-30696130481/125000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb1 := (Bracket.fact (0,4,7) false) :: tb0
  have ht1 : AllHold (SFact.Holds W) tb1 :=
    List.forall_mem_cons.mpr ⟨hf0,ht0⟩
  have hf1 : SFact.Holds W (Bracket.fact (0,5,7) false) := by
    apply Bracket.fact_intro (0,5,7) false
    have hl := p.domain.abs_clearance (a := 0) (b := 5) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 5 7 true
            [(1,[4, 9]), (-1,[0, 4]), (-1,[8]), (1,[0, 8])] ((-8948004793/20000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb2 := (Bracket.fact (0,5,7) false) :: tb1
  have ht2 : AllHold (SFact.Holds W) tb2 :=
    List.forall_mem_cons.mpr ⟨hf1,ht1⟩
  have hf2 : SFact.Holds W (Bracket.fact (0,6,8) false) := by
    apply Bracket.fact_intro (0,6,8) false
    have hl := p.domain.abs_clearance (a := 0) (b := 6) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 6 8 true
            [(1,[6, 11]), (-1,[0, 6]), (-1,[7, 10]), (1,[0, 10])] ((-26707727243/200000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb3 := (Bracket.fact (0,6,8) false) :: tb2
  have ht3 : AllHold (SFact.Holds W) tb3 :=
    List.forall_mem_cons.mpr ⟨hf2,ht2⟩
  have hf3 : SFact.Holds W (Bracket.fact (0,6,9) true) := by
    apply Bracket.fact_intro (0,6,9) true
    have hl := p.domain.abs_clearance (a := 0) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 6 9 false
            [(-1,[6, 13]), (1,[0, 6]), (1,[7, 12]), (-1,[0, 12])] ((-28530261947/500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb4 := (Bracket.fact (0,6,9) true) :: tb3
  have ht4 : AllHold (SFact.Holds W) tb4 :=
    List.forall_mem_cons.mpr ⟨hf3,ht3⟩
  have hf4 : SFact.Holds W (Bracket.fact (0,7,9) true) := by
    apply Bracket.fact_intro (0,7,9) true
    have hl := p.domain.abs_clearance (a := 0) (b := 7) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 7 9 false
            [(-1,[8, 13]), (1,[0, 8]), (1,[9, 12]), (-1,[0, 12])] ((-419165001707/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb5 := (Bracket.fact (0,7,9) true) :: tb4
  have ht5 : AllHold (SFact.Holds W) tb5 :=
    List.forall_mem_cons.mpr ⟨hf4,ht4⟩
  have hf5 : SFact.Holds W (Bracket.fact (2,4,6) true) := by
    apply Bracket.fact_intro (2,4,6) true
    have hl := p.domain.abs_clearance (a := 2) (b := 4) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 4 6 false
            [(-1,[7]), (1,[1, 7]), (1,[3, 6]), (-1,[1, 3])] ((-354967272277/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb6 := (Bracket.fact (2,4,6) true) :: tb5
  have ht6 : AllHold (SFact.Holds W) tb6 :=
    List.forall_mem_cons.mpr ⟨hf5,ht5⟩
  have hf6 : SFact.Holds W (Bracket.fact (2,5,7) false) := by
    apply Bracket.fact_intro (2,5,7) false
    have hl := p.domain.abs_clearance (a := 2) (b := 5) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 5 7 true
            [(1,[4, 9]), (-1,[1, 9]), (-1,[8]), (1,[1])] ((-215026420037/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb7 := (Bracket.fact (2,5,7) false) :: tb6
  have ht7 : AllHold (SFact.Holds W) tb7 :=
    List.forall_mem_cons.mpr ⟨hf6,ht6⟩
  have hf7 : SFact.Holds W (Bracket.fact (2,1,7) false) := by
    apply Bracket.fact_intro (2,1,7) false
    have hl := p.domain.abs_clearance (a := 2) (b := 1) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 1 7 true
            [(-1,[1, 9]), (-1,[5, 8]), (1,[1, 5])] ((-3339163331/10000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb8 := (Bracket.fact (2,1,7) false) :: tb7
  have ht8 : AllHold (SFact.Holds W) tb8 :=
    List.forall_mem_cons.mpr ⟨hf7,ht7⟩
  have hf8 : SFact.Holds W (Bracket.fact (2,6,8) false) := by
    apply Bracket.fact_intro (2,6,8) false
    have hl := p.domain.abs_clearance (a := 2) (b := 6) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 6 8 true
            [(1,[6, 11]), (-1,[1, 11]), (-1,[7, 10]), (1,[1, 7])] ((-332067667583/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb9 := (Bracket.fact (2,6,8) false) :: tb8
  have ht9 : AllHold (SFact.Holds W) tb9 :=
    List.forall_mem_cons.mpr ⟨hf8,ht8⟩
  have hf9 : SFact.Holds W (Bracket.fact (2,7,9) true) := by
    apply Bracket.fact_intro (2,7,9) true
    have hl := p.domain.abs_clearance (a := 2) (b := 7) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 7 9 false
            [(-1,[8, 13]), (1,[1, 13]), (1,[9, 12]), (-1,[1, 9])] ((-321348243781/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb10 := (Bracket.fact (2,7,9) true) :: tb9
  have ht10 : AllHold (SFact.Holds W) tb10 :=
    List.forall_mem_cons.mpr ⟨hf9,ht9⟩
  have hf10 : SFact.Holds W (Bracket.fact (3,5,6) true) := by
    apply Bracket.fact_intro (3,5,6) true
    have hl := p.domain.abs_clearance (a := 3) (b := 5) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 3 5 6 false
            [(-1,[4, 7]), (1,[2, 7]), (1,[6]), (-1,[2])] ((-273241/500000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb11 := (Bracket.fact (3,5,6) true) :: tb10
  have ht11 : AllHold (SFact.Holds W) tb11 :=
    List.forall_mem_cons.mpr ⟨hf10,ht10⟩
  have hf11 : SFact.Holds W (Bracket.fact (3,5,7) true) := by
    apply Bracket.fact_intro (3,5,7) true
    have hl := p.domain.abs_clearance (a := 3) (b := 5) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 3 5 7 false
            [(-1,[4, 9]), (1,[2, 9]), (1,[8]), (-1,[2])] ((-89261/1000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb12 := (Bracket.fact (3,5,7) true) :: tb11
  have ht12 : AllHold (SFact.Holds W) tb12 :=
    List.forall_mem_cons.mpr ⟨hf11,ht11⟩
  have hf12 : SFact.Holds W (Bracket.fact (3,6,9) false) := by
    apply Bracket.fact_intro (3,6,9) false
    have hl := p.domain.abs_clearance (a := 3) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 3 6 9 true
            [(1,[6, 13]), (-1,[2, 13]), (-1,[7, 12]), (1,[2, 7])] ((-84392589263/250000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb13 := (Bracket.fact (3,6,9) false) :: tb12
  have ht13 : AllHold (SFact.Holds W) tb13 :=
    List.forall_mem_cons.mpr ⟨hf12,ht12⟩
  have hf13 : SFact.Holds W (Bracket.fact (3,7,9) false) := by
    apply Bracket.fact_intro (3,7,9) false
    have hl := p.domain.abs_clearance (a := 3) (b := 7) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 3 7 9 true
            [(1,[8, 13]), (-1,[2, 13]), (-1,[9, 12]), (1,[2, 9])] ((17062828639/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb14 := (Bracket.fact (3,7,9) false) :: tb13
  have ht14 : AllHold (SFact.Holds W) tb14 :=
    List.forall_mem_cons.mpr ⟨hf13,ht13⟩
  have hf14 : SFact.Holds W (Bracket.fact (4,1,6) true) := by
    apply Bracket.fact_intro (4,1,6) true
    have hl := p.domain.abs_clearance (a := 4) (b := 1) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 4 1 6 false
            [(1,[7]), (1,[5, 6]), (-1,[5]), (-1,[3, 6])] ((-8307208863/31250000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb15 := (Bracket.fact (4,1,6) true) :: tb14
  have ht15 : AllHold (SFact.Holds W) tb15 :=
    List.forall_mem_cons.mpr ⟨hf14,ht14⟩
  have hf15 : SFact.Holds W (Bracket.fact (4,1,7) true) := by
    apply Bracket.fact_intro (4,1,7) true
    have hl := p.domain.abs_clearance (a := 4) (b := 1) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 4 1 7 false
            [(1,[9]), (1,[5, 8]), (-1,[5]), (-1,[3, 8])] ((-27231339857/62500000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb16 := (Bracket.fact (4,1,7) true) :: tb15
  have ht16 : AllHold (SFact.Holds W) tb16 :=
    List.forall_mem_cons.mpr ⟨hf15,ht15⟩
  have hf16 : SFact.Holds W (Bracket.fact (4,6,9) false) := by
    apply Bracket.fact_intro (4,6,9) false
    have hl := p.domain.abs_clearance (a := 4) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 4 6 9 true
            [(1,[6, 13]), (-1,[3, 6]), (-1,[13]), (-1,[7, 12]), (1,[7]), (1,[3, 12])] ((-359948078187/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb17 := (Bracket.fact (4,6,9) false) :: tb16
  have ht17 : AllHold (SFact.Holds W) tb17 :=
    List.forall_mem_cons.mpr ⟨hf16,ht16⟩
  have hf17 : SFact.Holds W (Bracket.fact (4,7,9) false) := by
    apply Bracket.fact_intro (4,7,9) false
    have hl := p.domain.abs_clearance (a := 4) (b := 7) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 4 7 9 true
            [(1,[8, 13]), (-1,[3, 8]), (-1,[13]), (-1,[9, 12]), (1,[9]), (1,[3, 12])] ((-361224175589/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb18 := (Bracket.fact (4,7,9) false) :: tb17
  have ht18 : AllHold (SFact.Holds W) tb18 :=
    List.forall_mem_cons.mpr ⟨hf17,ht17⟩
  have hf18 : SFact.Holds W (Bracket.fact (5,6,8) true) := by
    apply Bracket.fact_intro (5,6,8) true
    have hl := p.domain.abs_clearance (a := 5) (b := 6) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 5 6 8 false
            [(-1,[6, 11]), (1,[6]), (1,[4, 11]), (1,[7, 10]), (-1,[4, 7]), (-1,[10])] ((-243407763491/500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb19 := (Bracket.fact (5,6,8) true) :: tb18
  have ht19 : AllHold (SFact.Holds W) tb19 :=
    List.forall_mem_cons.mpr ⟨hf18,ht18⟩
  have hf19 : SFact.Holds W (Bracket.fact (5,7,8) true) := by
    apply Bracket.fact_intro (5,7,8) true
    have hl := p.domain.abs_clearance (a := 5) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 5 7 8 false
            [(-1,[8, 11]), (1,[8]), (1,[4, 11]), (1,[9, 10]), (-1,[4, 9]), (-1,[10])] ((-5313977627/25000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb20 := (Bracket.fact (5,7,8) true) :: tb19
  have ht20 : AllHold (SFact.Holds W) tb20 :=
    List.forall_mem_cons.mpr ⟨hf19,ht19⟩
  have hf20 : SFact.Holds W (Bracket.fact (6,8,9) true) := by
    apply Bracket.fact_intro (6,8,9) true
    have hl := p.domain.abs_clearance (a := 6) (b := 8) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 6 8 9 false
            [(-1,[10, 13]), (1,[7, 10]), (1,[6, 13]), (1,[11, 12]), (-1,[6, 11]), (-1,[7, 12])] ((-397263392011/1000000000000))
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
            [(-1,[10, 13]), (1,[9, 10]), (1,[8, 13]), (1,[11, 12]), (-1,[8, 11]), (-1,[9, 12])] ((-51914913941/250000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb22 := (Bracket.fact (7,8,9) true) :: tb21
  have ht22 : AllHold (SFact.Holds W) tb22 :=
    List.forall_mem_cons.mpr ⟨hf21,ht21⟩
  exact ht22

theorem excluded (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 7 2)
    (hbox : Stage1.terminalBox.Holds (coords a h b c e f X))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAEP : OrientHolds true (Bracket.eval W (0,4,6)))
    (hAQR : OrientHolds true (Bracket.eval W (0,7,8)))
    (hBEQ : OrientHolds false (Bracket.eval W (2,4,7)))
    (hBFP : OrientHolds true (Bracket.eval W (2,5,6)))
    (hBHP : OrientHolds false (Bracket.eval W (2,1,6)))
    (hBPS : OrientHolds false (Bracket.eval W (2,6,9)))
    (hBQR : OrientHolds false (Bracket.eval W (2,7,8))) : False := by
  have hs := signs_hold p hc hbox hAFP hAEP hAQR hBEQ hBFP hBHP hBPS hBQR
  have hm := p.domain.triangle_checked (t := (0,2,9)) (sg := true)
    (ps := [6]) hs (by decide +kernel)
  have hcap := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 2 9 true
      [(1,[1, 13]), (-1,[0, 1]), (1,[0, 12])] ((137089180157/500000000000))
      (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
      (by decide +kernel) (by decide +kernel) hbox
  norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ,sgArea,Bracket.eval,
    vertices,sixConfig,nConfig,sarea] at hm hcap
  nlinarith only [hm,hcap]


end Stage2

theorem excluded (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 7 2)
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAEP : OrientHolds true (Bracket.eval W (0,4,6)))
    (hAQR : OrientHolds true (Bracket.eval W (0,7,8)))
    (hBEQ : OrientHolds false (Bracket.eval W (2,4,7)))
    (hBFP : OrientHolds true (Bracket.eval W (2,5,6)))
    (hBHP : OrientHolds false (Bracket.eval W (2,1,6)))
    (hBPS : OrientHolds false (Bracket.eval W (2,6,9)))
    (hBQR : OrientHolds false (Bracket.eval W (2,7,8))) : False := by
  have hbox := BoundsRmppmp.bounds_hold p hc  hAFP hAEP hAQR hBEQ hBFP
  have hbox := Stage0.phaseOne_box p hc hbox hAFP hAEP hAQR hBEQ hBFP hBHP hBPS hBQR
  have hbox := Stage1.phaseOne_box p hc hbox hAFP hAEP hAQR hBEQ hBFP hBHP hBPS hBQR
  exact Stage2.excluded p hc hbox hAFP hAEP hAQR hBEQ hBFP hBHP hBPS hBQR

end Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.CR_HA.Rmppmpmmm
