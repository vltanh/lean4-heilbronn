module

public import Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.BCFS
public import Heilbronn.Ten.SixBoundary.OppositeCaps.SignGeometry
public import Heilbronn.Ten.SixBoundary.OppositeCaps.ExtremeSigns
public import Heilbronn.Ten.SixBoundary.OppositeCaps.LineOrder
public import Heilbronn.Ten.SixBoundary.OppositeCaps.ScalarModel
public import Heilbronn.Ten.SixBoundary.OppositeCaps.SpreadFactors
public import Heilbronn.Ten.SixBoundary.OppositeCaps.Separation
public import Heilbronn.Ten.SixBoundary.OppositeCaps.CaseTree
public import Heilbronn.Ten.OneCorner.CentralPairThreeCaps.PhysicalTerminal
public import Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.BCFSBoundsRpmmpm

/-! The scalar contradiction of the BC/FS route BoundsRpmmpmppp. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.BC_FS.BoundsRpmmpmppp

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

open MixedSigns.BC_FS (base)

namespace Stage0

def facts : List SFact := [Bracket.fact (7,9,4) false, Bracket.fact (6,9,3) false, Bracket.fact (7,8,2) false, Bracket.fact (7,8,0) false, Bracket.fact (6,8,2) false, Bracket.fact (7,8,5) true, Bracket.fact (6,9,8) false, Bracket.fact (1,6,8) true, Bracket.fact (7,0,9) false, Bracket.fact (2,7,4) false, Bracket.fact (5,6,8) true, Bracket.fact (4,6,9) false, Bracket.fact (4,1,6) true, Bracket.fact (2,1,7) false, Bracket.fact (0,6,9) true, Bracket.fact (0,3,7) true, Bracket.fact (4,1,7) true, Bracket.fact (0,5,6) false, Bracket.fact (0,5,7) false, Bracket.fact (0,3,6) true, Bracket.fact (0,4,6) false, Bracket.fact (0,4,7) true, Bracket.fact (0,6,8) true, Bracket.fact (2,4,6) true] ++ base

theorem signs_hold (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 1 5)
    (hbox : BoundsRpmmpm.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds false (Bracket.eval W (0,5,7)))
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAEQ : OrientHolds true (Bracket.eval W (0,4,7)))
    (hAPR : OrientHolds true (Bracket.eval W (0,6,8)))
    (hBEP : OrientHolds true (Bracket.eval W (2,4,6))) : AllHold (SFact.Holds W) facts := by
  have hP := p.lower_in_radial_octagon
  have hQ := p.upper_in_radial_octagon
  let tb0 := Bracket.fact (4,1,7) true :: Bracket.fact (0,5,6) false :: Bracket.fact (0,5,7) false :: Bracket.fact (0,3,6) true :: Bracket.fact (0,4,6) false :: Bracket.fact (0,4,7) true :: Bracket.fact (0,6,8) true :: Bracket.fact (2,4,6) true :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) true hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) false hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,7) false hAFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,3,6) true hACP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,6) false hAEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,7) true hAEQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,8) true hAPR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,4,6) true hBEP, base_holds p hc⟩⟩⟩⟩⟩⟩⟩⟩
  have hf0 : SFact.Holds W (Bracket.fact (0,3,7) true) := by
    apply Bracket.fact_intro (0,3,7) true
    have hl := p.domain.abs_clearance (a := 0) (b := 3) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpm.Stage1.terminalBox 0 3 7 false
            [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((237364047467/12550000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpm.Stage1.terminalBox 0 6 9 false
            [(-1,[6, 13]), (1,[0, 6]), (1,[7, 12]), (-1,[0, 12])] ((228059846917/3921875000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpm.Stage1.terminalBox 2 1 7 true
            [(-1,[1, 9]), (-1,[5, 8]), (1,[1, 5])] ((9881801766673/125500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb3 := (Bracket.fact (2,1,7) false) :: tb2
  have ht3 : AllHold (SFact.Holds W) tb3 :=
    List.forall_mem_cons.mpr ⟨hf2,ht2⟩
  have hf3 : SFact.Holds W (Bracket.fact (4,1,6) true) := by
    apply Bracket.fact_intro (4,1,6) true
    have hl := p.domain.abs_clearance (a := 4) (b := 1) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpm.Stage1.terminalBox 4 1 6 false
            [(1,[7]), (1,[5, 6]), (-1,[5]), (-1,[3, 6])] ((145410001101/2750000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb4 := (Bracket.fact (4,1,6) true) :: tb3
  have ht4 : AllHold (SFact.Holds W) tb4 :=
    List.forall_mem_cons.mpr ⟨hf3,ht3⟩
  have hf4 : SFact.Holds W (Bracket.fact (4,6,9) false) := by
    apply Bracket.fact_intro (4,6,9) false
    have hl := p.domain.abs_clearance (a := 4) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpm.Stage1.terminalBox 4 6 9 true
            [(1,[6, 13]), (-1,[3, 6]), (-1,[13]), (-1,[7, 12]), (1,[7]), (1,[3, 12])] ((-13193363926231/690250000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpm.Stage1.terminalBox 5 6 8 false
            [(-1,[6, 11]), (1,[6]), (1,[4, 11]), (1,[7, 10]), (-1,[4, 7]), (-1,[10])] ((166182851481629/2761000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb6 := (Bracket.fact (5,6,8) true) :: tb5
  have ht6 : AllHold (SFact.Holds W) tb6 :=
    List.forall_mem_cons.mpr ⟨hf5,ht5⟩
  let tb14 := (Bracket.fact (7,8,2) false) :: (Bracket.fact (7,8,0) false) :: (Bracket.fact (6,8,2) false) :: (Bracket.fact (7,8,5) true) :: (Bracket.fact (6,9,8) false) :: (Bracket.fact (1,6,8) true) :: (Bracket.fact (7,0,9) false) :: (Bracket.fact (2,7,4) false) :: tb6
  have ht14 : AllHold (SFact.Holds W) tb14 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨4, .hull 5, .central true, .hull 4, false, false⟩, ⟨6, .central true, .hull 2, .hull 3, false, false⟩, ⟨3, .central false, .hull 4, .hull 5, false, true⟩, ⟨3, .central false, .hull 3, .hull 5, false, false⟩, ⟨5, .hull 6, .central true, .hull 5, false, true⟩, ⟨1, .central false, .hull 2, .hull 3, false, false⟩, ⟨0, .central true, .hull 3, .hull 4, false, false⟩, ⟨1, .central true, .hull 2, .hull 3, false, false⟩]) ht6 (by rfl)
  let tb16 := (Bracket.fact (7,9,4) false) :: (Bracket.fact (6,9,3) false) :: tb14
  have ht16 : AllHold (SFact.Holds W) tb16 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨2, .central false, .hull 4, .hull 5, false, false⟩, ⟨4, .central true, .hull 2, .hull 3, false, false⟩]) ht14 (by rfl)
  exact ht16

def seeds : List Endpoint := [⟨145, false, (141208199/251000000)⟩, ⟨358, false, (321200918117/605000000000)⟩, ⟨349, false, (52059629949/63001000000)⟩, ⟨128, false, (2908323117/3465055000)⟩, ⟨259, false, (189/251)⟩, ⟨125, false, (26224608419/31500500000)⟩, ⟨249, false, (220/251)⟩, ⟨247, false, (407734084119/627500000000)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨237, false, (29616111/50200000)⟩, ⟨123, false, (41580/63001)⟩, ⟨234, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (52504236289/63001000000)⟩, ⟨38, false, (14262679/25100000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨28, false, (300877182759/550000000000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨679, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨156, true, (279/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨367, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (109791801/251000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (109791801/251000000)⟩, ⟨279, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨248, true, (93/1000)⟩, ⟨247, true, (279/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (279/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨59, true, (93/1000)⟩, ⟨58, true, (279/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨56, true, (279/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨14, true, (279/1000)⟩, ⟨38, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨35, true, (347/500)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem seeds_hold (p : MixedPlacement a h b c e f X) (hbox : BoundsRpmmpm.Stage1.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (4,5,1) true (141208199/251000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpm.Stage1.terminalBox 4 5 1 true
              [(1,[4, 5]), (-1,[3, 4]), (-1,[5]), (1,[])] ((141208199/251000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,8) false (321200918117/605000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpm.Stage1.terminalBox 3 5 8 false
              [(-1,[4, 11]), (1,[2, 11]), (1,[10]), (-1,[2])] ((321200918117/605000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,9) true (52059629949/63001000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpm.Stage1.terminalBox 3 4 9 true
              [(1,[13]), (-1,[2, 13]), (-1,[3, 12]), (1,[2, 3])] ((52059629949/63001000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,1,8) false (2908323117/3465055000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpm.Stage1.terminalBox 2 1 8 false
              [(1,[1, 11]), (1,[5, 10]), (-1,[1, 5])] ((2908323117/3465055000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,9) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpm.Stage1.terminalBox 2 5 9 true
              [(1,[4, 13]), (-1,[1, 13]), (-1,[12]), (1,[1])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,1) true (26224608419/31500500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpm.Stage1.terminalBox 2 5 1 true
              [(1,[4, 5]), (-1,[1, 5]), (1,[1])] ((26224608419/31500500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,9) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpm.Stage1.terminalBox 2 4 9 true
              [(1,[13]), (-1,[1, 13]), (-1,[3, 12]), (1,[1, 3])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,7) true (407734084119/627500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpm.Stage1.terminalBox 2 4 7 true
              [(1,[9]), (-1,[1, 9]), (-1,[3, 8]), (1,[1, 3])] ((407734084119/627500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,1) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpm.Stage1.terminalBox 2 4 1 true
              [(1,[5]), (-1,[1, 5]), (1,[1, 3])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,5) true (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cap_seed hs (2,3,7) true (29616111/50200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpm.Stage1.terminalBox 2 3 7 true
              [(1,[2, 9]), (-1,[1, 9])] ((29616111/50200000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,1) true (41580/63001) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpm.Stage1.terminalBox 2 3 1 true
              [(1,[2, 5]), (-1,[1, 5])] ((41580/63001))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,4) true (41580/63001) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpm.Stage1.terminalBox 2 3 4 true
              [(1,[2, 3]), (-1,[1, 3])] ((41580/63001))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,1) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpm.Stage1.terminalBox 0 4 1 true
              [(1,[5]), (-1,[0])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,5) true (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cap_seed hs (0,3,9) true (52504236289/63001000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpm.Stage1.terminalBox 0 3 9 true
              [(1,[2, 13]), (-1,[0, 2]), (1,[0, 12])] ((52504236289/63001000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,8) true (14262679/25100000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpm.Stage1.terminalBox 0 3 8 true
              [(1,[2, 11]), (-1,[0, 2]), (1,[0, 10])] ((14262679/25100000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,1) true (41580/63001) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpm.Stage1.terminalBox 0 3 1 true
              [(1,[2, 5]), (-1,[0, 2])] ((41580/63001))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,5) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpm.Stage1.terminalBox 0 3 5 true
              [(1,[2]), (-1,[0, 2]), (1,[0, 4])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,8) true (300877182759/550000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpm.Stage1.terminalBox 0 2 8 true
              [(1,[1, 11]), (-1,[0, 1]), (1,[0, 10])] ((300877182759/550000000000))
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
    cost_seed p.domain hs (1,6,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,6) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (4,5,1) true (31/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpm.Stage1.terminalBox 4 5 1 false
              [(-1,[4, 5]), (1,[3, 4]), (1,[5]), (-1,[])] ((-31/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,5,1) true (109791801/251000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpm.Stage1.terminalBox 3 5 1 false
              [(-1,[4, 5]), (1,[2, 5]), (-1,[2])] ((-109791801/251000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,4,1) true (109791801/251000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpm.Stage1.terminalBox 3 4 1 false
              [(-1,[5]), (1,[2, 5]), (-1,[2, 3])] ((-109791801/251000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,9) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,1) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,6) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,8) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,1) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,5) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def rel : Relation := Relation.fan (0,3,5) 6
def clause : Clause := [[(1,[35]), (-1,[36]), (-1,[356]), (-1,[56])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C0

namespace C1
def rel : Relation := Relation.fan (2,4,1) 6
def clause : Clause := [[(1,[124]), (-1,[246]), (-1,[146]), (-1,[126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.fan (2,4,9) 6
def clause : Clause := [[(1,[249]), (-1,[246]), (-1,[469]), (-1,[269])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.plucker ⟨0,3,5,1,9⟩
def clause : Clause := [[(-1,[35, 19]), (-1,[13, 59]), (1,[39, 15])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨2,4,6,7,9⟩
def clause : Clause := [[(-1,[246, 279]), (1,[247, 269]), (-1,[249, 267])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨3,0,5,1,6⟩
def clause : Clause := [[(-1,[35, 136]), (1,[13, 356]), (-1,[36, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨4,2,5,1,8⟩
def clause : Clause := [[(1,[245, 148]), (-1,[124, 458]), (-1,[248, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨4,2,5,8,9⟩
def clause : Clause := [[(1,[245, 489]), (-1,[248, 459]), (-1,[249, 458])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨4,2,1,7,9⟩
def clause : Clause := [[(1,[124, 479]), (-1,[247, 149]), (-1,[249, 147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨1,0,2,4,9⟩
def clause : Clause := [[(-1,[12, 149]), (1,[14, 129]), (-1,[19, 124])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨6,0,3,5,1⟩
def clause : Clause := [[(-1,[36, 156]), (-1,[56, 136]), (1,[16, 356])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.plucker ⟨8,0,3,4,5⟩
def clause : Clause := [[(-1,[38, 458]), (1,[48, 358]), (-1,[58, 348])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.plucker ⟨9,2,4,5,1⟩
def clause : Clause := [[(-1,[249, 159]), (1,[259, 149]), (-1,[129, 459])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.six 0 6 2 4 1 8
def clause : Clause := [[(-1,[124, 68]), (-1,[148, 26]), (1,[128, 46]), (-1,[248, 16])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.six 3 1 2 4 6 7
def clause : Clause := [[(-1,[246, 137]), (1,[467, 123]), (-1,[267, 134]), (-1,[247, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.six 4 1 2 6 7 9
def clause : Clause := [[(-1,[267, 149]), (-1,[679, 124]), (1,[279, 146]), (-1,[269, 147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.six 6 7 2 4 1 9
def clause : Clause := [[(-1,[124, 679]), (-1,[149, 267]), (-1,[129, 467]), (1,[249, 167])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.six 6 9 2 4 1 7
def clause : Clause := [[(-1,[124, 679]), (-1,[147, 269]), (1,[127, 469]), (-1,[247, 169])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.affine (0,3,1,6)
def clause : Clause := [[(1,[13]), (-1,[16]), (-1,[36]), (-1,[136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.affine (2,4,6,7)
def clause : Clause := [[(-1,[246]), (-1,[267]), (1,[247]), (-1,[467])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.affine (4,6,7,9)
def clause : Clause := [[(-1,[467]), (-1,[479]), (1,[469]), (-1,[679])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def terms : SignedPoly := earSupportTerms (0,5,4,8,3) false (20164/15625)
def clause : Clause := [(terms.index facts).getD []]
end C21

namespace C22
def rel : Relation := Relation.fan (0,3,1) 6
def clause : Clause := [[(1,[13]), (-1,[36]), (-1,[136]), (-1,[16])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.fan (0,3,8) 6
def clause : Clause := [[(1,[38]), (-1,[36]), (-1,[368]), (-1,[68])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.fan (0,4,1) 7
def clause : Clause := [[(1,[14]), (-1,[47]), (-1,[147]), (-1,[17])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.fan (2,4,1) 7
def clause : Clause := [[(1,[124]), (-1,[247]), (-1,[147]), (-1,[127])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.fan (2,4,7) 6
def clause : Clause := [[(1,[247]), (-1,[246]), (-1,[467]), (-1,[267])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.fan (5,6,9) 7
def clause : Clause := [[(1,[569]), (-1,[567]), (-1,[679]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.plucker ⟨2,4,1,6,7⟩
def clause : Clause := [[(-1,[124, 267]), (-1,[246, 127]), (1,[247, 126])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.six 2 1 0 4 6 8
def clause : Clause := [[(1,[46, 128]), (-1,[468, 12]), (-1,[68, 124]), (-1,[48, 126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.supportPent (2,3,8,4,7) true
def clause : Clause := [(rel.index facts true).getD []]
end C30

namespace C31
def rel : Relation := Relation.plucker ⟨4,2,3,8,9⟩
def clause : Clause := [[(-1,[234, 489]), (1,[248, 349]), (-1,[249, 348])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.affine (2,4,6,9)
def clause : Clause := [[(-1,[246]), (-1,[269]), (1,[249]), (-1,[469])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.affine (2,3,1,6)
def clause : Clause := [[(1,[123]), (-1,[126]), (-1,[236]), (-1,[136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C33

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause]
theorem clauses_hold (p : MixedPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel true (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel true (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel true (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel true (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel false (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel true (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel false (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel true (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel true (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel false (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel false (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel false (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel true (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel false (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel true (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel true (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel false (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel true (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel true (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel false (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel true (by decide) (by decide +kernel)),
    ear_support_clause hs 0 5 4 8 3 false (66/125) (38/125) (38/125) (20164/15625) (by decide +kernel) (by norm_num)
      (square_floor hs (0,5,4) false (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (0,5,4) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (5,4,8) false (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (5,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (4,8,3) false (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (4,8,3) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]))) (by decide +kernel),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel true (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel true (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel true (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel true (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel true (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel false (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel false (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (2,3,8,4,7) true (by decide +kernel) (by decide +kernel),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel true (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel false (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel true (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [18, 66, 62], ⟨356, false, (100899/200000)⟩⟩, ⟨.polynomial 1, [9, 51, 47], ⟨146, false, (138099/200000)⟩⟩, ⟨.polynomial 2, [8, 52, 45], ⟨469, false, (138099/200000)⟩⟩, ⟨.polynomial 3, [71, 60, 70, 62, 18], ⟨15, true, (108579/1000000)⟩⟩, ⟨.polynomial 4, [54, 46, 51, 49, 11], ⟨269, true, (352/3125)⟩⟩, ⟨.polynomial 5, [73, 43, 71, 44, 22], ⟨356, true, (159429/1000000)⟩⟩, ⟨.polynomial 6, [57, 39, 54, 41, 15], ⟨148, true, (22037/200000)⟩⟩, ⟨.polynomial 7, [55, 39, 54, 40, 16], ⟨489, true, (106073/1000000)⟩⟩]
def state0 : List Endpoint := [⟨489, true, (106073/1000000)⟩, ⟨148, true, (22037/200000)⟩, ⟨356, true, (159429/1000000)⟩, ⟨269, true, (352/3125)⟩, ⟨15, true, (108579/1000000)⟩, ⟨469, false, (138099/200000)⟩, ⟨146, false, (138099/200000)⟩, ⟨356, false, (100899/200000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [57, 38, 55, 39, 16], ⟨479, true, (103239/1000000)⟩⟩, ⟨.polynomial 9, [79, 39, 66, 60, 22], ⟨129, true, (243/2500)⟩⟩, ⟨.polynomial 10, [76, 38, 72, 48, 9], ⟨16, true, (102863/1000000)⟩⟩, ⟨.polynomial 11, [76, 44, 71, 51, 12], ⟨48, true, (19549/200000)⟩⟩, ⟨.polynomial 12, [59, 38, 2, 44, 16], ⟨149, true, (97719/1000000)⟩⟩, ⟨.polynomial 13, [64, 68, 6, 82, 61, 2, 16], ⟨46, true, (100503/1000000)⟩⟩, ⟨.polynomial 14, [64, 51, 59, 55, 63, 52, 25], ⟨467, true, (14257/125000)⟩⟩, ⟨.polynomial 15, [60, 2, 37, 66, 10, 46, 13], ⟨279, true, (30451/250000)⟩⟩]
def state1 : List Endpoint := [⟨279, true, (30451/250000)⟩, ⟨467, true, (14257/125000)⟩, ⟨46, true, (100503/1000000)⟩, ⟨149, true, (97719/1000000)⟩, ⟨48, true, (19549/200000)⟩, ⟨16, true, (102863/1000000)⟩, ⟨129, true, (243/2500)⟩, ⟨479, true, (103239/1000000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 16, [67, 38, 3, 61, 6, 1, 22], ⟨167, true, (96653/1000000)⟩⟩, ⟨.polynomial 17, [68, 39, 48, 12, 66, 40, 14], ⟨127, true, (7311/50000)⟩⟩, ⟨.polynomial 18, [84, 7, 56], ⟨13, true, (288863/1000000)⟩⟩, ⟨.polynomial 19, [69, 64, 4], ⟨247, true, (37507/125000)⟩⟩, ⟨.polynomial 20, [5, 11, 42], ⟨469, true, (62059/200000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 0,5, false⟩, [42, 71, 7, 90, 41, 35], ⟨56, false, (597/1000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 3,8, false⟩, [43, 72, 8, 91, 87, 74, 62], ⟨368, true, (118069/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [42, 67, 78, 92, 86, 3, 52], ⟨467, true, (641/5000)⟩⟩]
def state2 : List Endpoint := [⟨467, true, (641/5000)⟩, ⟨368, true, (118069/1000000)⟩, ⟨56, false, (597/1000)⟩, ⟨469, true, (62059/200000)⟩, ⟨247, true, (37507/125000)⟩, ⟨13, true, (288863/1000000)⟩, ⟨127, true, (7311/50000)⟩, ⟨167, true, (96653/1000000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.barycentric ⟨(0,3,5), 6, 0,1, true⟩, [42, 18, 86, 90, 5, 20], ⟨16, true, (103469/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,8, true⟩, [42, 63, 0, 91, 13, 65, 18], ⟨468, true, (9609/100000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 2,4, true⟩, [40, 60, 87, 89, 47, 35], ⟨247, false, (597/1000)⟩⟩, ⟨.barycentric ⟨(2,3,7), 6, 0,1, true⟩, [37, 63, 72, 81, 97, 8, 85], ⟨16, true, (991/8000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 2,3, true⟩, [36, 59, 10, 8, 40, 39], ⟨237, false, (294981/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 4,9, false⟩, [37, 60, 11, 9, 76, 16], ⟨479, true, (107089/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 2,1, true⟩, [3, 6, 75, 80, 81, 12], ⟨126, true, (16361/125000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 2,9, true⟩, [4, 7, 76, 81, 78, 15], ⟨269, true, (25417/200000)⟩⟩]
def state3 : List Endpoint := [⟨269, true, (25417/200000)⟩, ⟨126, true, (16361/125000)⟩, ⟨479, true, (107089/1000000)⟩, ⟨237, false, (294981/500000)⟩, ⟨16, true, (991/8000)⟩, ⟨247, false, (597/1000)⟩, ⟨468, true, (9609/100000)⟩, ⟨16, true, (103469/1000000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def kept4 : List Endpoint := [⟨269, true, (25417/200000)⟩, ⟨126, true, (16361/125000)⟩, ⟨479, true, (107089/1000000)⟩, ⟨237, false, (294981/500000)⟩, ⟨16, true, (991/8000)⟩, ⟨468, true, (9609/100000)⟩, ⟨467, true, (641/5000)⟩, ⟨368, true, (118069/1000000)⟩, ⟨56, false, (597/1000)⟩, ⟨469, true, (62059/200000)⟩, ⟨167, true, (96653/1000000)⟩, ⟨279, true, (30451/250000)⟩, ⟨149, true, (97719/1000000)⟩, ⟨129, true, (243/2500)⟩, ⟨489, true, (106073/1000000)⟩, ⟨148, true, (22037/200000)⟩, ⟨145, false, (141208199/251000000)⟩, ⟨358, false, (321200918117/605000000000)⟩, ⟨349, false, (52059629949/63001000000)⟩, ⟨128, false, (2908323117/3465055000)⟩, ⟨259, false, (189/251)⟩, ⟨125, false, (26224608419/31500500000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨14, false, (189/251)⟩, ⟨38, false, (14262679/25100000)⟩, ⟨13, false, (41580/63001)⟩, ⟨28, false, (300877182759/550000000000)⟩, ⟨24, false, (69/100)⟩, ⟨679, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (279/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨14, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked4 : references state3 [0, 1, 2, 3, 4, 6, 8, 9, 10, 11, 15, 16, 19, 22, 24, 25, 32, 33, 34, 35, 36, 37, 38, 40, 41, 45, 48, 49, 51, 53, 54, 56, 57, 58, 59, 63, 64, 65, 67, 68, 70, 72, 76, 77, 79, 82, 83, 84, 85, 86, 87, 88, 89, 93, 95, 96, 98, 100, 101, 102] = some kept4 := by decide +kernel

def steps4 : List Step := [⟨.barycentric ⟨(2,4,9), 6, 4,1, true⟩, [22, 9, 0, 45, 23, 12], ⟨146, false, (646041/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 4,9, true⟩, [23, 10, 1, 46, 23], ⟨469, false, (65641/100000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 5,1, true⟩, [24, 11, 2, 47, 23, 18, 35], ⟨156, false, (27807/40000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [2, 13, 9, 38, 39, 36, 34], ⟨579, true, (4791/40000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 0,1, true⟩, [2, 34, 6, 10, 59, 8, 56], ⟨17, true, (124389/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 2,1, true⟩, [3, 35, 7, 11, 51, 6, 18], ⟨127, true, (749/4000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 4,8, true⟩, [3, 16, 38, 40, 43, 21, 11], ⟨478, true, (2991/31250)⟩⟩, ⟨.polynomial 21, [64, 33], ⟨58, true, (6069/15625)⟩⟩]
def state4 : List Endpoint := [⟨58, true, (6069/15625)⟩, ⟨478, true, (2991/31250)⟩, ⟨127, true, (749/4000)⟩, ⟨17, true, (124389/1000000)⟩, ⟨579, true, (4791/40000)⟩, ⟨156, false, (27807/40000)⟩, ⟨469, false, (65641/100000)⟩, ⟨146, false, (646041/1000000)⟩] ++ kept4
theorem checked4 : replayWithCorners facts clauses kept4 steps4 = some state4 := by
  decide +kernel

def steps5 : List Step := [⟨.polynomial 22, [64, 12, 48], ⟨13, true, (2479/8000)⟩⟩, ⟨.polynomial 23, [65, 59, 16], ⟨38, true, (304069/1000000)⟩⟩, ⟨.polynomial 24, [64, 5, 45], ⟨14, true, (310389/1000000)⟩⟩, ⟨.polynomial 25, [34, 5, 46], ⟨247, false, (119249/200000)⟩⟩, ⟨.polynomial 26, [57, 55, 18], ⟨247, true, (1571/5000)⟩⟩, ⟨.polynomial 27, [45, 9, 43], ⟨569, true, (12231/40000)⟩⟩, ⟨.polynomial 28, [60, 57, 59, 8, 2], ⟨126, true, (137453/1000000)⟩⟩, ⟨.polynomial 4, [60, 26, 59, 58, 3], ⟨269, true, (25449/200000)⟩⟩]
def state5 : List Endpoint := [⟨269, true, (25449/200000)⟩, ⟨126, true, (137453/1000000)⟩, ⟨569, true, (12231/40000)⟩, ⟨247, true, (1571/5000)⟩, ⟨247, false, (119249/200000)⟩, ⟨14, true, (310389/1000000)⟩, ⟨38, true, (304069/1000000)⟩, ⟨13, true, (2479/8000)⟩] ++ state4
theorem checked5 : replayWithCorners facts clauses state4 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.polynomial 8, [3, 28, 60, 51, 39], ⟨479, true, (54333/500000)⟩⟩, ⟨.polynomial 9, [76, 29, 69, 63, 42], ⟨129, true, (97783/1000000)⟩⟩, ⟨.polynomial 11, [8, 55, 10, 59, 35], ⟨48, true, (121303/1000000)⟩⟩, ⟨.polynomial 12, [63, 52, 1, 55, 39], ⟨149, true, (97791/1000000)⟩⟩, ⟨.polynomial 29, [25, 79, 70, 66, 1, 5, 39], ⟨46, true, (107409/1000000)⟩⟩, ⟨.polynomial 15, [64, 1, 51, 67, 5, 56, 20], ⟨279, true, (66149/500000)⟩⟩, ⟨.polynomial 16, [68, 52, 2, 65, 4, 28, 44], ⟨167, true, (49157/500000)⟩⟩, ⟨.polynomial 20, [29, 6, 53], ⟨469, true, (164933/500000)⟩⟩]
def state6 : List Endpoint := [⟨469, true, (164933/500000)⟩, ⟨167, true, (49157/500000)⟩, ⟨279, true, (66149/500000)⟩, ⟨46, true, (107409/1000000)⟩, ⟨149, true, (97791/1000000)⟩, ⟨48, true, (121303/1000000)⟩, ⟨129, true, (97783/1000000)⟩, ⟨479, true, (54333/500000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.polynomial 30, [72, 12], ⟨234, true, (116387/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 3,8, false⟩, [54, 70, 4, 83, 15, 72, 66], ⟨368, true, (15181/125000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [54, 68, 76, 84, 80, 13, 19], ⟨467, true, (26213/200000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,8, true⟩, [54, 67, 31, 83, 8, 68, 42], ⟨468, true, (99409/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 4,8, true⟩, [36, 60, 79, 81, 9, 65, 0], ⟨478, true, (98407/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,7), 6, 0,1, true⟩, [32, 68, 72, 78, 88, 20, 24], ⟨16, true, (26427/200000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 4,9, false⟩, [53, 65, 24, 17, 74, 10], ⟨479, true, (27173/250000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 2,9, true⟩, [19, 4, 74, 76, 75, 9], ⟨269, true, (64441/500000)⟩⟩]
def state7 : List Endpoint := [⟨269, true, (64441/500000)⟩, ⟨479, true, (27173/250000)⟩, ⟨16, true, (26427/200000)⟩, ⟨478, true, (98407/1000000)⟩, ⟨468, true, (99409/1000000)⟩, ⟨467, true, (26213/200000)⟩, ⟨368, true, (15181/125000)⟩, ⟨234, true, (116387/1000000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def kept8 : List Endpoint := [⟨269, true, (64441/500000)⟩, ⟨479, true, (27173/250000)⟩, ⟨16, true, (26427/200000)⟩, ⟨478, true, (98407/1000000)⟩, ⟨468, true, (99409/1000000)⟩, ⟨467, true, (26213/200000)⟩, ⟨368, true, (15181/125000)⟩, ⟨234, true, (116387/1000000)⟩, ⟨469, true, (164933/500000)⟩, ⟨167, true, (49157/500000)⟩, ⟨279, true, (66149/500000)⟩, ⟨149, true, (97791/1000000)⟩, ⟨129, true, (97783/1000000)⟩, ⟨126, true, (137453/1000000)⟩, ⟨569, true, (12231/40000)⟩, ⟨14, true, (310389/1000000)⟩, ⟨58, true, (6069/15625)⟩, ⟨237, false, (294981/500000)⟩, ⟨56, false, (597/1000)⟩, ⟨489, true, (106073/1000000)⟩, ⟨358, false, (321200918117/605000000000)⟩, ⟨349, false, (52059629949/63001000000)⟩, ⟨128, false, (2908323117/3465055000)⟩, ⟨259, false, (189/251)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨14, false, (189/251)⟩, ⟨13, false, (41580/63001)⟩, ⟨28, false, (300877182759/550000000000)⟩, ⟨24, false, (69/100)⟩, ⟨679, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (279/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked8 : references state7 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 14, 17, 18, 21, 24, 35, 40, 46, 49, 50, 51, 52, 54, 55, 56, 57, 59, 60, 61, 62, 64, 65, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 88, 90, 91] = some kept8 := by decide +kernel

def steps8 : List Step := [⟨.barycentric ⟨(2,4,9), 6, 4,1, true⟩, [24, 8, 0, 44, 25, 11], ⟨146, false, (161059/250000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 4,9, true⟩, [25, 9, 1, 45, 25], ⟨469, false, (654613/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [1, 11, 7, 36, 37, 35, 16], ⟨579, true, (24743/200000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 0,1, true⟩, [1, 34, 4, 8, 18, 5, 54], ⟨17, true, (65191/500000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 2,1, true⟩, [2, 35, 5, 9, 49, 17, 16], ⟨127, true, (189073/1000000)⟩⟩, ⟨.polynomial 22, [59, 7, 44], ⟨13, true, (63627/200000)⟩⟩, ⟨.polynomial 23, [60, 55, 12], ⟨38, true, (38431/125000)⟩⟩, ⟨.polynomial 24, [60, 3, 41], ⟨14, true, (158191/500000)⟩⟩]
def state8 : List Endpoint := [⟨14, true, (158191/500000)⟩, ⟨38, true, (38431/125000)⟩, ⟨13, true, (63627/200000)⟩, ⟨127, true, (189073/1000000)⟩, ⟨17, true, (65191/500000)⟩, ⟨579, true, (24743/200000)⟩, ⟨469, false, (654613/1000000)⟩, ⟨146, false, (161059/250000)⟩] ++ kept8
theorem checked8 : replayWithCorners facts clauses kept8 steps8 = some state8 := by
  decide +kernel

def steps9 : List Step := [⟨.polynomial 25, [33, 3, 42], ⟨247, false, (297211/500000)⟩⟩, ⟨.polynomial 26, [53, 51, 14], ⟨247, true, (63413/200000)⟩⟩, ⟨.polynomial 27, [42, 7, 41], ⟨569, true, (61943/200000)⟩⟩, ⟨.polynomial 28, [56, 53, 55, 6, 2], ⟨126, true, (1727/12500)⟩⟩, ⟨.polynomial 4, [56, 22, 55, 54, 3], ⟨269, true, (64639/500000)⟩⟩, ⟨.polynomial 31, [20, 32, 56, 53, 34], ⟨248, true, (46523/500000)⟩⟩, ⟨.polynomial 6, [59, 50, 0, 51, 40], ⟨148, true, (110193/1000000)⟩⟩, ⟨.polynomial 7, [1, 50, 58, 51, 41], ⟨489, true, (663/6250)⟩⟩]
def state9 : List Endpoint := [⟨489, true, (663/6250)⟩, ⟨148, true, (110193/1000000)⟩, ⟨248, true, (46523/500000)⟩, ⟨269, true, (64639/500000)⟩, ⟨126, true, (1727/12500)⟩, ⟨569, true, (61943/200000)⟩, ⟨247, true, (63413/200000)⟩, ⟨247, false, (297211/500000)⟩] ++ state8
theorem checked9 : replayWithCorners facts clauses state8 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.polynomial 8, [6, 27, 59, 50, 41], ⟨479, true, (109011/1000000)⟩⟩, ⟨.polynomial 9, [73, 28, 68, 62, 44], ⟨129, true, (1528/15625)⟩⟩, ⟨.polynomial 11, [11, 54, 34, 58, 38], ⟨48, true, (24379/200000)⟩⟩, ⟨.polynomial 12, [62, 52, 1, 54, 42], ⟨149, true, (1528/15625)⟩⟩, ⟨.polynomial 29, [24, 76, 69, 65, 1, 8, 42], ⟨46, true, (13497/125000)⟩⟩, ⟨.polynomial 15, [63, 1, 52, 66, 8, 55, 20], ⟨279, true, (66481/500000)⟩⟩, ⟨.polynomial 16, [67, 53, 2, 64, 4, 27, 46], ⟨167, true, (19727/200000)⟩⟩, ⟨.polynomial 20, [28, 6, 54], ⟨469, true, (83269/250000)⟩⟩]
def state10 : List Endpoint := [⟨469, true, (83269/250000)⟩, ⟨167, true, (19727/200000)⟩, ⟨279, true, (66481/500000)⟩, ⟨46, true, (13497/125000)⟩, ⟨149, true, (1528/15625)⟩, ⟨48, true, (24379/200000)⟩, ⟨129, true, (1528/15625)⟩, ⟨479, true, (109011/1000000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.polynomial 30, [71, 15], ⟨234, true, (29221/250000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 3,8, false⟩, [55, 69, 4, 80, 18, 71, 65], ⟨368, true, (121903/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [55, 67, 75, 81, 79, 16, 29], ⟨467, true, (13201/100000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,8, true⟩, [55, 66, 29, 81, 8, 67, 12], ⟨468, true, (49747/500000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 4,8, true⟩, [46, 60, 78, 80, 9, 64, 0], ⟨478, true, (6157/62500)⟩⟩, ⟨.barycentric ⟨(2,3,7), 6, 0,1, true⟩, [46, 67, 71, 77, 85, 23, 25], ⟨16, true, (67191/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 4,9, false⟩, [55, 64, 25, 20, 73, 10], ⟨479, true, (27253/250000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 2,9, true⟩, [22, 4, 73, 75, 74, 9], ⟨269, true, (129381/1000000)⟩⟩]
def state11 : List Endpoint := [⟨269, true, (129381/1000000)⟩, ⟨479, true, (27253/250000)⟩, ⟨16, true, (67191/500000)⟩, ⟨478, true, (6157/62500)⟩, ⟨468, true, (49747/500000)⟩, ⟨467, true, (13201/100000)⟩, ⟨368, true, (121903/1000000)⟩, ⟨234, true, (29221/250000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def kept12 : List Endpoint := [⟨269, true, (129381/1000000)⟩, ⟨479, true, (27253/250000)⟩, ⟨16, true, (67191/500000)⟩, ⟨478, true, (6157/62500)⟩, ⟨468, true, (49747/500000)⟩, ⟨467, true, (13201/100000)⟩, ⟨368, true, (121903/1000000)⟩, ⟨234, true, (29221/250000)⟩, ⟨469, true, (83269/250000)⟩, ⟨167, true, (19727/200000)⟩, ⟨279, true, (66481/500000)⟩, ⟨149, true, (1528/15625)⟩, ⟨129, true, (1528/15625)⟩, ⟨489, true, (663/6250)⟩, ⟨126, true, (1727/12500)⟩, ⟨569, true, (61943/200000)⟩, ⟨14, true, (158191/500000)⟩, ⟨58, true, (6069/15625)⟩, ⟨237, false, (294981/500000)⟩, ⟨56, false, (597/1000)⟩, ⟨358, false, (321200918117/605000000000)⟩, ⟨349, false, (52059629949/63001000000)⟩, ⟨128, false, (2908323117/3465055000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨13, false, (41580/63001)⟩, ⟨28, false, (300877182759/550000000000)⟩, ⟨24, false, (69/100)⟩, ⟨679, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (279/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked12 : references state11 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 14, 16, 20, 21, 24, 48, 49, 50, 52, 53, 54, 56, 57, 58, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88] = some kept12 := by decide +kernel

def steps12 : List Step := [⟨.barycentric ⟨(2,4,9), 6, 4,1, true⟩, [23, 8, 0, 42, 24, 11], ⟨146, false, (643737/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 4,9, true⟩, [24, 9, 1, 43, 24], ⟨469, false, (327057/500000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [1, 11, 7, 34, 35, 33, 17], ⟨579, true, (31077/250000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 0,1, true⟩, [1, 32, 4, 8, 19, 5, 52], ⟨17, true, (16457/125000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 2,1, true⟩, [2, 33, 5, 9, 47, 18, 16], ⟨127, true, (94643/500000)⟩⟩, ⟨.polynomial 22, [57, 7, 42], ⟨13, true, (160191/500000)⟩⟩, ⟨.polynomial 23, [58, 53, 12], ⟨38, true, (307903/1000000)⟩⟩, ⟨.polynomial 24, [58, 3, 39], ⟨14, true, (39707/125000)⟩⟩]
def state12 : List Endpoint := [⟨14, true, (39707/125000)⟩, ⟨38, true, (307903/1000000)⟩, ⟨13, true, (160191/500000)⟩, ⟨127, true, (94643/500000)⟩, ⟨17, true, (16457/125000)⟩, ⟨579, true, (31077/250000)⟩, ⟨469, false, (327057/500000)⟩, ⟨146, false, (643737/1000000)⟩] ++ kept12
theorem checked12 : replayWithCorners facts clauses kept12 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.polynomial 25, [32, 3, 40], ⟨247, false, (594209/1000000)⟩⟩, ⟨.polynomial 26, [51, 49, 14], ⟨247, true, (31801/100000)⟩⟩, ⟨.polynomial 27, [40, 7, 39], ⟨569, true, (77577/250000)⟩⟩, ⟨.polynomial 28, [54, 51, 53, 6, 2], ⟨126, true, (138243/1000000)⟩⟩, ⟨.polynomial 4, [54, 22, 53, 52, 3], ⟨269, true, (32357/250000)⟩⟩, ⟨.polynomial 31, [20, 26, 54, 51, 34], ⟨248, true, (93111/1000000)⟩⟩, ⟨.polynomial 6, [57, 48, 0, 49, 39], ⟨148, true, (22041/200000)⟩⟩, ⟨.polynomial 7, [1, 48, 56, 49, 40], ⟨489, true, (13261/125000)⟩⟩]
def state13 : List Endpoint := [⟨489, true, (13261/125000)⟩, ⟨148, true, (22041/200000)⟩, ⟨248, true, (93111/1000000)⟩, ⟨269, true, (32357/250000)⟩, ⟨126, true, (138243/1000000)⟩, ⟨569, true, (77577/250000)⟩, ⟨247, true, (31801/100000)⟩, ⟨247, false, (594209/1000000)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def steps14 : List Step := [⟨.polynomial 8, [6, 27, 57, 48, 40], ⟨479, true, (109117/1000000)⟩⟩, ⟨.polynomial 11, [10, 51, 34, 55, 37], ⟨48, true, (60987/500000)⟩⟩, ⟨.polynomial 29, [22, 72, 65, 61, 0, 6, 40], ⟨46, true, (108011/1000000)⟩⟩, ⟨.polynomial 15, [59, 30, 48, 62, 6, 51, 18], ⟨279, true, (133087/1000000)⟩⟩, ⟨.polynomial 16, [63, 49, 31, 60, 32, 25, 43], ⟨167, true, (98741/1000000)⟩⟩, ⟨.polynomial 20, [26, 4, 50], ⟨469, true, (334127/1000000)⟩⟩, ⟨.polynomial 30, [67, 13], ⟨234, true, (116943/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 3,8, false⟩, [51, 65, 4, 76, 16, 67, 61], ⟨368, true, (24393/200000)⟩⟩]
def state14 : List Endpoint := [⟨368, true, (24393/200000)⟩, ⟨234, true, (116943/1000000)⟩, ⟨469, true, (334127/1000000)⟩, ⟨167, true, (98741/1000000)⟩, ⟨279, true, (133087/1000000)⟩, ⟨46, true, (108011/1000000)⟩, ⟨48, true, (60987/500000)⟩, ⟨479, true, (109117/1000000)⟩] ++ state13
theorem checked14 : replayWithCorners facts clauses state13 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [51, 63, 71, 77, 75, 14, 27], ⟨467, true, (132189/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,8, true⟩, [51, 62, 27, 77, 7, 63, 10], ⟨468, true, (99507/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 4,8, true⟩, [45, 56, 74, 76, 8, 60, 0], ⟨478, true, (98527/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,7), 6, 0,1, true⟩, [45, 63, 67, 73, 81, 21, 23], ⟨16, true, (134937/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 2,9, true⟩, [19, 3, 68, 70, 69, 8], ⟨269, true, (129447/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 4,1, true⟩, [52, 7, 0, 71, 53, 40], ⟨146, false, (643671/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 4,9, true⟩, [53, 8, 1, 72, 53], ⟨469, false, (20439/31250)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [1, 10, 6, 63, 64, 62, 20], ⟨579, true, (124397/1000000)⟩⟩]
def state15 : List Endpoint := [⟨579, true, (124397/1000000)⟩, ⟨469, false, (20439/31250)⟩, ⟨146, false, (643671/1000000)⟩, ⟨269, true, (129447/1000000)⟩, ⟨16, true, (134937/1000000)⟩, ⟨478, true, (98527/1000000)⟩, ⟨468, true, (99507/1000000)⟩, ⟨467, true, (132189/1000000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def kept16 : List Endpoint := [⟨579, true, (124397/1000000)⟩, ⟨469, false, (20439/31250)⟩, ⟨146, false, (643671/1000000)⟩, ⟨16, true, (134937/1000000)⟩, ⟨478, true, (98527/1000000)⟩, ⟨468, true, (99507/1000000)⟩, ⟨467, true, (132189/1000000)⟩, ⟨368, true, (24393/200000)⟩, ⟨234, true, (116943/1000000)⟩, ⟨279, true, (133087/1000000)⟩, ⟨479, true, (109117/1000000)⟩, ⟨489, true, (13261/125000)⟩, ⟨126, true, (138243/1000000)⟩, ⟨14, true, (39707/125000)⟩, ⟨149, true, (1528/15625)⟩, ⟨129, true, (1528/15625)⟩, ⟨58, true, (6069/15625)⟩, ⟨237, false, (294981/500000)⟩, ⟨56, false, (597/1000)⟩, ⟨358, false, (321200918117/605000000000)⟩, ⟨349, false, (52059629949/63001000000)⟩, ⟨128, false, (2908323117/3465055000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨13, false, (41580/63001)⟩, ⟨28, false, (300877182759/550000000000)⟩, ⟨24, false, (69/100)⟩, ⟨679, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (279/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked16 : references state15 [0, 1, 2, 4, 5, 6, 7, 8, 9, 12, 15, 16, 20, 24, 43, 44, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86] = some kept16 := by decide +kernel

def steps16 : List Step := [⟨.barycentric ⟨(4,9,6), 7, 0,1, true⟩, [1, 28, 10, 6, 13, 3, 48], ⟨17, true, (6597/50000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 2,1, true⟩, [2, 29, 11, 7, 43, 13, 16], ⟨127, true, (47329/250000)⟩⟩, ⟨.polynomial 22, [53, 5, 38], ⟨13, true, (320937/1000000)⟩⟩, ⟨.polynomial 23, [54, 49, 10], ⟨38, true, (61593/200000)⟩⟩, ⟨.polynomial 24, [54, 3, 35], ⟨14, true, (15897/50000)⟩⟩, ⟨.polynomial 25, [28, 3, 36], ⟨247, false, (594179/1000000)⟩⟩, ⟨.polynomial 26, [47, 45, 12], ⟨247, true, (318189/1000000)⟩⟩, ⟨.polynomial 27, [36, 7, 35], ⟨569, true, (310397/1000000)⟩⟩]
def state16 : List Endpoint := [⟨569, true, (310397/1000000)⟩, ⟨247, true, (318189/1000000)⟩, ⟨247, false, (594179/1000000)⟩, ⟨14, true, (15897/50000)⟩, ⟨38, true, (61593/200000)⟩, ⟨13, true, (320937/1000000)⟩, ⟨127, true, (47329/250000)⟩, ⟨17, true, (6597/50000)⟩] ++ kept16
theorem checked16 : replayWithCorners facts clauses kept16 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.polynomial 28, [50, 47, 49, 6, 2], ⟨126, true, (27651/200000)⟩⟩, ⟨.polynomial 4, [50, 18, 49, 48, 3], ⟨269, true, (64727/500000)⟩⟩, ⟨.polynomial 31, [18, 21, 50, 47, 30], ⟨248, true, (291/3125)⟩⟩, ⟨.polynomial 6, [53, 44, 0, 45, 35], ⟨148, true, (110207/1000000)⟩⟩, ⟨.polynomial 8, [5, 26, 52, 43, 35], ⟨479, true, (109137/1000000)⟩⟩, ⟨.polynomial 11, [9, 46, 29, 50, 32], ⟨48, true, (24397/200000)⟩⟩, ⟨.polynomial 29, [19, 67, 60, 56, 0, 5, 35], ⟨46, true, (6751/62500)⟩⟩, ⟨.polynomial 15, [54, 29, 43, 57, 5, 46, 17], ⟨279, true, (26621/200000)⟩⟩]
def state17 : List Endpoint := [⟨279, true, (26621/200000)⟩, ⟨46, true, (6751/62500)⟩, ⟨48, true, (24397/200000)⟩, ⟨479, true, (109137/1000000)⟩, ⟨148, true, (110207/1000000)⟩, ⟨248, true, (291/3125)⟩, ⟨269, true, (64727/500000)⟩, ⟨126, true, (27651/200000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def steps18 : List Step := [⟨.polynomial 16, [58, 44, 30, 55, 31, 22, 38], ⟨167, true, (98761/1000000)⟩⟩, ⟨.polynomial 20, [23, 4, 45], ⟨469, true, (167163/500000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 3,8, false⟩, [45, 59, 3, 70, 14, 61, 55], ⟨368, true, (121973/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [45, 57, 65, 71, 69, 12, 23], ⟨467, true, (66111/500000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,8, true⟩, [45, 56, 23, 71, 6, 57, 8], ⟨468, true, (24877/250000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 4,8, true⟩, [39, 50, 68, 70, 7, 54, 0], ⟨478, true, (98529/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,7), 6, 0,1, true⟩, [39, 57, 61, 67, 75, 19, 21], ⟨16, true, (135069/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 2,9, true⟩, [17, 3, 62, 64, 63, 7], ⟨269, true, (129457/1000000)⟩⟩]
def state18 : List Endpoint := [⟨269, true, (129457/1000000)⟩, ⟨16, true, (135069/1000000)⟩, ⟨478, true, (98529/1000000)⟩, ⟨468, true, (24877/250000)⟩, ⟨467, true, (66111/500000)⟩, ⟨368, true, (121973/1000000)⟩, ⟨469, true, (167163/500000)⟩, ⟨167, true, (98761/1000000)⟩] ++ state17
theorem checked18 : replayWithCorners facts clauses state17 steps18 = some state18 := by
  decide +kernel

def kept19 : List Endpoint := [⟨269, true, (129457/1000000)⟩, ⟨16, true, (135069/1000000)⟩, ⟨478, true, (98529/1000000)⟩, ⟨467, true, (66111/500000)⟩, ⟨368, true, (121973/1000000)⟩, ⟨469, true, (167163/500000)⟩, ⟨167, true, (98761/1000000)⟩, ⟨279, true, (26621/200000)⟩, ⟨46, true, (6751/62500)⟩, ⟨479, true, (109137/1000000)⟩, ⟨126, true, (27651/200000)⟩, ⟨569, true, (310397/1000000)⟩, ⟨14, true, (15897/50000)⟩, ⟨149, true, (1528/15625)⟩, ⟨129, true, (1528/15625)⟩, ⟨237, false, (294981/500000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨28, false, (300877182759/550000000000)⟩, ⟨24, false, (69/100)⟩, ⟨679, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (279/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked19 : references state18 [0, 1, 2, 4, 5, 6, 7, 8, 9, 11, 15, 16, 19, 38, 39, 41, 46, 47, 50, 51, 52, 53, 54, 55, 56, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 72, 74, 75, 76, 77] = some kept19 := by decide +kernel

def steps19 : List Step := [⟨.barycentric ⟨(2,4,9), 6, 4,1, true⟩, [16, 5, 0, 31, 17, 13], ⟨146, false, (643661/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 4,9, true⟩, [17, 6, 1, 32, 17], ⟨469, false, (327019/500000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [1, 8, 5, 25, 26, 24, 13], ⟨579, true, (12441/100000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 0,1, true⟩, [1, 23, 12, 6, 15, 4, 40], ⟨17, true, (33001/250000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 2,1, true⟩, [2, 24, 13, 7, 36, 14, 18], ⟨127, true, (4733/25000)⟩⟩, ⟨.polynomial 22, [44, 6, 31], ⟨13, true, (321069/1000000)⟩⟩, ⟨.polynomial 23, [45, 42, 10], ⟨38, true, (307973/1000000)⟩⟩, ⟨.polynomial 24, [45, 3, 30], ⟨14, true, (79501/250000)⟩⟩]
def state19 : List Endpoint := [⟨14, true, (79501/250000)⟩, ⟨38, true, (307973/1000000)⟩, ⟨13, true, (321069/1000000)⟩, ⟨127, true, (4733/25000)⟩, ⟨17, true, (33001/250000)⟩, ⟨579, true, (12441/100000)⟩, ⟨469, false, (327019/500000)⟩, ⟨146, false, (643661/1000000)⟩] ++ kept19
theorem checked19 : replayWithCorners facts clauses kept19 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.polynomial 25, [25, 3, 31], ⟨247, false, (23767/40000)⟩⟩, ⟨.polynomial 26, [40, 38, 12], ⟨247, true, (159111/500000)⟩⟩, ⟨.polynomial 27, [31, 7, 30], ⟨569, true, (31041/100000)⟩⟩, ⟨.polynomial 28, [43, 40, 42, 6, 2], ⟨126, true, (8641/62500)⟩⟩, ⟨.polynomial 4, [43, 19, 42, 41, 3], ⟨269, true, (64729/500000)⟩⟩, ⟨.polynomial 8, [3, 26, 43, 36, 30], ⟨479, true, (109141/1000000)⟩⟩, ⟨.polynomial 15, [43, 27, 34, 46, 1, 37, 13], ⟨279, true, (133107/1000000)⟩⟩, ⟨.polynomial 16, [47, 35, 28, 44, 29, 18, 31], ⟨167, true, (24691/250000)⟩⟩]
def state20 : List Endpoint := [⟨167, true, (24691/250000)⟩, ⟨279, true, (133107/1000000)⟩, ⟨479, true, (109141/1000000)⟩, ⟨269, true, (64729/500000)⟩, ⟨126, true, (8641/62500)⟩, ⟨569, true, (31041/100000)⟩, ⟨247, true, (159111/500000)⟩, ⟨247, false, (23767/40000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.polynomial 32, [47, 32, 3], ⟨469, false, (654037/1000000)⟩⟩, ⟨.polynomial 20, [20, 3, 37], ⟨469, true, (334363/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 3,8, false⟩, [37, 49, 26, 58, 11, 51, 45], ⟨368, true, (60987/500000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [37, 47, 55, 59, 57, 9, 21], ⟨467, true, (33057/250000)⟩⟩, ⟨.barycentric ⟨(2,3,7), 6, 0,1, true⟩, [35, 45, 49, 55, 61, 14, 16], ⟨16, true, (1351/10000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 4,1, true⟩, [37, 3, 8, 52, 38, 34], ⟨146, false, (32183/50000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [0, 6, 2, 45, 46, 44, 11], ⟨579, true, (31103/250000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 0,1, true⟩, [6, 43, 9, 3, 15, 2, 60], ⟨17, true, (132019/1000000)⟩⟩]
def state21 : List Endpoint := [⟨17, true, (132019/1000000)⟩, ⟨579, true, (31103/250000)⟩, ⟨146, false, (32183/50000)⟩, ⟨16, true, (1351/10000)⟩, ⟨467, true, (33057/250000)⟩, ⟨368, true, (60987/500000)⟩, ⟨469, true, (334363/1000000)⟩, ⟨469, false, (654037/1000000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def steps22 : List Step := [⟨.barycentric ⟨(4,9,6), 7, 2,1, true⟩, [7, 44, 10, 4, 56, 12, 38], ⟨127, true, (189321/1000000)⟩⟩, ⟨.polynomial 22, [64, 4, 51], ⟨13, true, (3211/10000)⟩⟩, ⟨.polynomial 23, [65, 62, 7], ⟨38, true, (153987/500000)⟩⟩, ⟨.polynomial 24, [65, 3, 50], ⟨14, true, (318019/1000000)⟩⟩, ⟨.polynomial 25, [45, 3, 51], ⟨247, false, (297087/500000)⟩⟩, ⟨.polynomial 26, [60, 58, 9], ⟨247, true, (79557/250000)⟩⟩, ⟨.polynomial 27, [51, 7, 50], ⟨569, true, (77603/250000)⟩⟩, ⟨.polynomial 28, [63, 60, 62, 6, 2], ⟨126, true, (138257/1000000)⟩⟩]
def state22 : List Endpoint := [⟨126, true, (138257/1000000)⟩, ⟨569, true, (77603/250000)⟩, ⟨247, true, (79557/250000)⟩, ⟨247, false, (297087/500000)⟩, ⟨14, true, (318019/1000000)⟩, ⟨38, true, (153987/500000)⟩, ⟨13, true, (3211/10000)⟩, ⟨127, true, (189321/1000000)⟩] ++ state21
theorem checked22 : replayWithCorners facts clauses state21 steps22 = some state22 := by
  decide +kernel

def kept23 : List Endpoint := [⟨126, true, (138257/1000000)⟩, ⟨569, true, (77603/250000)⟩, ⟨247, true, (79557/250000)⟩, ⟨14, true, (318019/1000000)⟩, ⟨38, true, (153987/500000)⟩, ⟨13, true, (3211/10000)⟩, ⟨17, true, (132019/1000000)⟩, ⟨146, false, (32183/50000)⟩, ⟨467, true, (33057/250000)⟩, ⟨469, false, (654037/1000000)⟩, ⟨279, true, (133107/1000000)⟩, ⟨479, true, (109141/1000000)⟩, ⟨478, true, (98529/1000000)⟩, ⟨149, true, (1528/15625)⟩, ⟨129, true, (1528/15625)⟩, ⟨237, false, (294981/500000)⟩, ⟨249, false, (220/251)⟩, ⟨28, false, (300877182759/550000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨124, true, (347/500)⟩, ⟨237, true, (279/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked23 : references state22 [0, 1, 2, 4, 5, 6, 8, 10, 12, 15, 17, 18, 34, 45, 46, 47, 48, 50, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 64, 66, 67, 68, 69, 70, 71, 72, 73] = some kept23 := by decide +kernel

def steps23 : List Step := [⟨.polynomial 16, [29, 18, 13, 27, 14, 8, 16], ⟨167, true, (19753/200000)⟩⟩, ⟨.polynomial 33, [32, 1, 25], ⟨123, true, (324257/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [19, 28, 34, 38, 36, 4, 14], ⟨467, true, (132229/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,7), 6, 0,1, true⟩, [18, 26, 30, 34, 40, 8, 9], ⟨16, true, (135107/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [11, 3, 1, 25, 26, 24, 5], ⟨579, true, (124413/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 0,1, true⟩, [14, 23, 16, 2, 8, 1, 38], ⟨17, true, (66011/500000)⟩⟩, ⟨.polynomial 22, [41, 2, 30], ⟨13, true, (321107/1000000)⟩⟩, ⟨.polynomial 27, [26, 2, 25], ⟨569, true, (310413/1000000)⟩⟩]
def state23 : List Endpoint := [⟨569, true, (310413/1000000)⟩, ⟨13, true, (321107/1000000)⟩, ⟨17, true, (66011/500000)⟩, ⟨579, true, (124413/1000000)⟩, ⟨16, true, (135107/1000000)⟩, ⟨467, true, (132229/1000000)⟩, ⟨123, true, (324257/1000000)⟩, ⟨167, true, (19753/200000)⟩] ++ kept23
theorem checked23 : replayWithCorners facts clauses kept23 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.barycentric ⟨(2,3,7), 6, 0,1, true⟩, [23, 31, 35, 39, 45, 1, 2], ⟨16, true, (135109/1000000)⟩⟩, ⟨.polynomial 22, [44, 0, 33], ⟨13, true, (321109/1000000)⟩⟩]
def state24 : List Endpoint := [⟨13, true, (321109/1000000)⟩, ⟨16, true, (135109/1000000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def factor0 : Polynomial := [(1,[2, 5]), (-1,[0, 2]), ((-321109/1000000),[])]
def factor1 : Polynomial := [(1,[2, 5]), (-1,[1, 5]), ((-324257/1000000),[])]
def factor2 : Polynomial := [(1,[13]), (-1,[1, 13]), (-1,[3, 12]), (1,[1, 3]), ((-347/500),[])]
def factor3 : Polynomial := [(-1,[6, 13]), (1,[6]), (1,[4, 13]), (1,[7, 12]), (-1,[4, 7]), (-1,[12]), ((-310413/1000000),[])]
def factor4 : Polynomial := [(1,[8, 13]), (-1,[1, 13]), (-1,[9, 12]), (1,[1, 9]), ((-133107/1000000),[])]
def factor5 : Polynomial := [(1,[6, 9]), (-1,[1, 9]), (-1,[7, 8]), (1,[1, 7]), ((-93/1000),[])]
def factor6 : Polynomial := [(1,[6, 11]), (-1,[0, 6]), (-1,[7, 10]), (1,[0, 10]), ((-93/1000),[])]
def factor7 : Polynomial := [(1,[2, 11]), (-1,[0, 2]), (1,[0, 10]), ((-153987/500000),[])]
def factor8 : Polynomial := [(-1,[11]), (1,[2, 11]), (1,[3, 10]), (-1,[2, 3]), ((-93/1000),[])]
def factor9 : Polynomial := [(1,[2, 7]), (-1,[1, 7]), ((-93/1000),[])]
def factor10 : Polynomial := [(-1,[2, 7]), (-1,[5, 6]), (1,[2, 5]), ((-93/1000),[])]
def factor11 : Polynomial := [(1,[2, 9]), (-1,[1, 9]), ((-279/1000),[])]
def factor12 : Polynomial := [(-1,[6, 9]), (1,[6]), (1,[4, 9]), (1,[7, 8]), (-1,[4, 7]), (-1,[8]), ((-93/1000),[])]
def factor13 : Polynomial := [(1,[2]),(-1,[4])]
def factor14 : Polynomial := [(1,[0, 2]), (-1,[0, 1]), ((-93/1000),[])]
def factor15 : Polynomial := [(1,[4]), (-1,[12]), (-1,[3, 4]), (1,[3, 12]), ((-93/1000),[])]
def factor16 : Polynomial := [(1,[4]), (-1,[12]), (-1,[4, 5]), (1,[5, 12]), ((-93/1000),[])]
def factor17 : Polynomial := [(1,[5, 12]), (-1,[0, 12]), ((-93/1000),[])]
def factor18 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor19 : Polynomial := [(1,[4]),(-1,[3])]
def factor20 : Polynomial := [(1,[3]),(-1,[3,1]),(-93/250,[])]
def factor21 : Polynomial := [(1,[4]),(-1,[4,0]),(-93/250,[])]
namespace CoordinateRelation22
def rel : Relation := Relation.quad (0,2,3,1) [6] false
end CoordinateRelation22
def factor22 : Polynomial := [(-1,[0, 1]), (1,[2, 5]), ((-449/1000),[])]
def factor23 : Polynomial := [(-1,[9]), (-1,[5, 8]), (1,[5]), (1,[3, 8]), ((-93/1000),[])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13, factor14, factor15, factor16, factor17, factor18, factor19, factor20, factor21, factor22, factor23]
theorem coordinateFactors_hold (p : MixedPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state24, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
  · have he := hb (⟨13, true, (321109/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,1) true hs (by decide) (by decide +kernel)
    change (((321109/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,1)) at he
    rw [← hsg] at he
    unfold factor0
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨123, true, (324257/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,1) true hs (by decide) (by decide +kernel)
    change (((324257/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,1)) at he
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
  · have he := hb (⟨569, true, (310413/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,6,9) false hs (by decide) (by decide +kernel)
    change (((310413/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,6,9)) at he
    rw [← hsg] at he
    unfold factor3
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨279, true, (133107/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,7,9) true hs (by decide) (by decide +kernel)
    change (((133107/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,7,9)) at he
    rw [← hsg] at he
    unfold factor4
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨267, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,6,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,6,7)) at he
    rw [← hsg] at he
    unfold factor5
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨68, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,6,8) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,6,8)) at he
    rw [← hsg] at he
    unfold factor6
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨38, true, (153987/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,8) true hs (by decide) (by decide +kernel)
    change (((153987/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,8)) at he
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
  · have he := hb (⟨236, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,6)) at he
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
  · have he := hb (⟨237, true, (279/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,7) true hs (by decide) (by decide +kernel)
    change (((279/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,7)) at he
    rw [← hsg] at he
    unfold factor11
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨567, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,6,7) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,6,7)) at he
    rw [← hsg] at he
    unfold factor12
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.2.2
    unfold factor13
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.projected_budgets.2.t2
    unfold factor14
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t6
    unfold factor15
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t7
    unfold factor16
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t8
    unfold factor17
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t1
    unfold factor18
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.contact_order
    unfold factor19
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.simple_cap_costs.1
    unfold factor20
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    nlinarith only [he]
  · have he := p.simple_cap_costs.2
    unfold factor21
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    nlinarith only [he]
  · have hr := quad_cost_clause p.domain hs (0,2,3,1) [6] false (by decide +kernel)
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
  · have he := hb (⟨147, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,7)) at he
    rw [← hsg] at he
    unfold factor23
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]

def terminalBox : Box := [((61837/500000),(25483/50000)), ((123563/1000000),(50567/100000)), ((132451/250000),(437763/500000)), ((10611/25000),(437763/500000)), ((424499/1000000),(437763/500000)), ((33143/62500),(438163/500000)), ((263261/1000000),(645849/1000000)), ((61837/500000),(114809/250000)), ((256659/1000000),(71277/100000)), ((371023/1000000),(783183/1000000)), ((176251/250000),1), ((128537/1000000),(31657/55000)), ((123563/1000000),(104291/200000)), ((363511/500000),1)]

def box0 : Box := [((31/251),(255069/500000)), ((31/251),(506547/1000000)), ((529671/1000000),(220/251)), ((23343/55000),(220/251)), ((23343/55000),(220/251)), ((529671/1000000),(220/251)), ((263187/1000000),(161721/250000)), ((31/251),(459473/1000000)), ((64153/250000),(713673/1000000)), ((370523/1000000),(156699/200000)), ((702049/1000000),1), ((128459/1000000),(31657/55000)), ((31/251),(261171/500000)), ((18151/25000),1)]
def cutGroup0 : List Cut := [⟨0,0,false,(255069/500000)⟩, ⟨1,1,false,(506547/1000000)⟩, ⟨2,13,true,(18151/25000)⟩, ⟨3,12,false,(261171/500000)⟩, ⟨4,8,true,(64153/250000)⟩, ⟨5,6,true,(263187/1000000)⟩, ⟨6,7,false,(459473/1000000)⟩, ⟨7,11,true,(128459/1000000)⟩]
theorem cutCheck0 : refineBox coordinateFactors BoundsRpmmpm.Stage1.terminalBox cutGroup0 = some box0 := by
  decide +kernel

def box1 : Box := [((31/251),(255069/500000)), ((31/251),(506547/1000000)), ((529671/1000000),(35027/40000)), ((23343/55000),(220/251)), ((23343/55000),(220/251)), ((529671/1000000),(220/251)), ((26321/100000),(161511/250000)), ((61821/500000),(459473/1000000)), ((64153/250000),(713441/1000000)), ((370927/1000000),(156699/200000)), ((352353/500000),1), ((128459/1000000),(31657/55000)), ((31/251),(522287/1000000)), ((18151/25000),1)]
def cutGroup1 : List Cut := [⟨8,2,false,(35027/40000)⟩, ⟨8,10,true,(352353/500000)⟩, ⟨9,7,true,(61821/500000)⟩, ⟨3,12,false,(522287/1000000)⟩, ⟨10,6,false,(161511/250000)⟩, ⟨11,9,true,(370927/1000000)⟩, ⟨5,6,true,(26321/100000)⟩, ⟨12,8,false,(713441/1000000)⟩]
theorem cutCheck1 : refineBox coordinateFactors box0 cutGroup1 = some box1 := by
  decide +kernel

def box2 : Box := [((61821/500000),(255069/500000)), ((3861/31250),(506547/1000000)), ((529671/1000000),(35027/40000)), ((23343/55000),(35027/40000)), ((23343/55000),(35027/40000)), ((529671/1000000),(438179/500000)), ((26321/100000),(161511/250000)), ((61821/500000),(229709/500000)), ((64153/250000),(713441/1000000)), ((370927/1000000),(156699/200000)), ((352353/500000),1), ((128459/1000000),(31657/55000)), ((3861/31250),(522287/1000000)), ((18151/25000),1)]
def cutGroup2 : List Cut := [⟨6,7,false,(229709/500000)⟩, ⟨13,4,false,(35027/40000)⟩, ⟨14,0,true,(61821/500000)⟩, ⟨15,3,false,(438179/500000)⟩, ⟨16,5,false,(438179/500000)⟩, ⟨17,12,true,(3861/31250)⟩, ⟨18,1,true,(3861/31250)⟩, ⟨19,3,false,(35027/40000)⟩]
theorem cutCheck2 : refineBox coordinateFactors box1 cutGroup2 = some box2 := by
  decide +kernel

def box3 : Box := [((61821/500000),(25483/50000)), ((3861/31250),(50567/100000)), ((529779/1000000),(35027/40000)), ((10611/25000),(35027/40000)), ((106121/250000),(35027/40000)), ((33137/62500),(438179/500000)), ((26321/100000),(161511/250000)), ((61821/500000),(229709/500000)), ((64153/250000),(713441/1000000)), ((370927/1000000),(156699/200000)), ((352353/500000),1), ((128537/1000000),(31657/55000)), ((3861/31250),(522287/1000000)), ((363511/500000),1)]
def cutGroup3 : List Cut := [⟨20,3,true,(10611/25000)⟩, ⟨21,4,true,(106121/250000)⟩, ⟨22,2,true,(529779/1000000)⟩, ⟨22,5,true,(33137/62500)⟩, ⟨7,11,true,(128537/1000000)⟩, ⟨0,0,false,(25483/50000)⟩, ⟨1,1,false,(50567/100000)⟩, ⟨2,13,true,(363511/500000)⟩]
theorem cutCheck3 : refineBox coordinateFactors box2 cutGroup3 = some box3 := by
  decide +kernel

def box4 : Box := [((61821/500000),(25483/50000)), ((3861/31250),(50567/100000)), ((529779/1000000),(437763/500000)), ((10611/25000),(35027/40000)), ((106121/250000),(35027/40000)), ((33137/62500),(438179/500000)), ((263261/1000000),(645849/1000000)), ((61837/500000),(229709/500000)), ((256659/1000000),(713441/1000000)), ((371023/1000000),(156699/200000)), ((176251/250000),1), ((128537/1000000),(31657/55000)), ((3861/31250),(104291/200000)), ((363511/500000),1)]
def cutGroup4 : List Cut := [⟨8,2,false,(437763/500000)⟩, ⟨8,10,true,(176251/250000)⟩, ⟨9,7,true,(61837/500000)⟩, ⟨3,12,false,(104291/200000)⟩, ⟨10,6,false,(645849/1000000)⟩, ⟨11,9,true,(371023/1000000)⟩, ⟨4,8,true,(256659/1000000)⟩, ⟨5,6,true,(263261/1000000)⟩]
theorem cutCheck4 : refineBox coordinateFactors box3 cutGroup4 = some box4 := by
  decide +kernel

def box5 : Box := [((61837/500000),(25483/50000)), ((123563/1000000),(50567/100000)), ((529779/1000000),(437763/500000)), ((10611/25000),(35027/40000)), ((106121/250000),(437763/500000)), ((33137/62500),(438163/500000)), ((263261/1000000),(645849/1000000)), ((61837/500000),(114809/250000)), ((256659/1000000),(71277/100000)), ((371023/1000000),(783183/1000000)), ((176251/250000),1), ((128537/1000000),(31657/55000)), ((123563/1000000),(104291/200000)), ((363511/500000),1)]
def cutGroup5 : List Cut := [⟨12,8,false,(71277/100000)⟩, ⟨23,9,false,(783183/1000000)⟩, ⟨6,7,false,(114809/250000)⟩, ⟨13,4,false,(437763/500000)⟩, ⟨14,0,true,(61837/500000)⟩, ⟨16,5,false,(438163/500000)⟩, ⟨17,12,true,(123563/1000000)⟩, ⟨18,1,true,(123563/1000000)⟩]
theorem cutCheck5 : refineBox coordinateFactors box4 cutGroup5 = some box5 := by
  decide +kernel

def cutGroup6 : List Cut := [⟨19,3,false,(437763/500000)⟩, ⟨21,4,true,(424499/1000000)⟩, ⟨22,2,true,(132451/250000)⟩, ⟨22,5,true,(33143/62500)⟩]
theorem cutCheck6 : refineBox coordinateFactors box5 cutGroup6 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : MixedPlacement a h b c e f X) (hbox : BoundsRpmmpm.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state24, e.Holds (areaVars W)) :
    terminalBox.Holds (coords a h b c e f X) := by
  have hf := coordinateFactors_hold p hs hb
  have hbox := refineBox_sound hbox hf cutCheck0
  have hbox := refineBox_sound hbox hf cutCheck1
  have hbox := refineBox_sound hbox hf cutCheck2
  have hbox := refineBox_sound hbox hf cutCheck3
  have hbox := refineBox_sound hbox hf cutCheck4
  have hbox := refineBox_sound hbox hf cutCheck5
  have hbox := refineBox_sound hbox hf cutCheck6
  exact hbox

theorem phaseOne_box (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 1 5)
    (hbox : BoundsRpmmpm.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds false (Bracket.eval W (0,5,7)))
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAEQ : OrientHolds true (Bracket.eval W (0,4,7)))
    (hAPR : OrientHolds true (Bracket.eval W (0,6,8)))
    (hBEP : OrientHolds true (Bracket.eval W (2,4,6))) : terminalBox.Holds (coords a h b c e f X) := by
  have hs := signs_hold p hc hbox hEHQ hAFP hAFQ hACP hAEP hAEQ hAPR hBEP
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
  have hkept12 := retain_endpoints hstate11 retainChecked12
  have hstate12 := replayWithCorners_sound hs hx hr hkept12 checked12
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
  have hstate21 := replayWithCorners_sound hs hx hr hstate20 checked21
  have hstate22 := replayWithCorners_sound hs hx hr hstate21 checked22
  have hkept23 := retain_endpoints hstate22 retainChecked23
  have hstate23 := replayWithCorners_sound hs hx hr hkept23 checked23
  have hstate24 := replayWithCorners_sound hs hx hr hstate23 checked24
  exact coordinate_bounds p hbox hs hstate24


end Stage0

namespace Stage1

def facts : List SFact := [Bracket.fact (7,9,4) false, Bracket.fact (6,9,3) false, Bracket.fact (7,8,2) false, Bracket.fact (7,8,0) false, Bracket.fact (6,8,2) false, Bracket.fact (7,8,5) true, Bracket.fact (6,9,8) false, Bracket.fact (1,6,8) true, Bracket.fact (7,0,9) false, Bracket.fact (2,7,4) false, Bracket.fact (5,6,8) true, Bracket.fact (4,6,9) false, Bracket.fact (4,1,6) true, Bracket.fact (2,1,7) false, Bracket.fact (0,6,9) true, Bracket.fact (0,3,7) true, Bracket.fact (4,1,7) true, Bracket.fact (0,5,6) false, Bracket.fact (0,5,7) false, Bracket.fact (0,3,6) true, Bracket.fact (0,4,6) false, Bracket.fact (0,4,7) true, Bracket.fact (0,6,8) true, Bracket.fact (2,4,6) true] ++ base

theorem signs_hold (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 1 5)
    (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds false (Bracket.eval W (0,5,7)))
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAEQ : OrientHolds true (Bracket.eval W (0,4,7)))
    (hAPR : OrientHolds true (Bracket.eval W (0,6,8)))
    (hBEP : OrientHolds true (Bracket.eval W (2,4,6))) : AllHold (SFact.Holds W) facts := by
  have hP := p.lower_in_radial_octagon
  have hQ := p.upper_in_radial_octagon
  let tb0 := Bracket.fact (4,1,7) true :: Bracket.fact (0,5,6) false :: Bracket.fact (0,5,7) false :: Bracket.fact (0,3,6) true :: Bracket.fact (0,4,6) false :: Bracket.fact (0,4,7) true :: Bracket.fact (0,6,8) true :: Bracket.fact (2,4,6) true :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) true hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) false hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,7) false hAFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,3,6) true hACP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,6) false hAEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,7) true hAEQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,8) true hAPR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,4,6) true hBEP, base_holds p hc⟩⟩⟩⟩⟩⟩⟩⟩
  have hf0 : SFact.Holds W (Bracket.fact (0,3,7) true) := by
    apply Bracket.fact_intro (0,3,7) true
    have hl := p.domain.abs_clearance (a := 0) (b := 3) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 7 false
            [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((-4714263939/500000000000))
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
            [(-1,[6, 13]), (1,[0, 6]), (1,[7, 12]), (-1,[0, 12])] ((8071242441/500000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 1 7 true
            [(-1,[1, 9]), (-1,[5, 8]), (1,[1, 5])] ((3824951647/125000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb3 := (Bracket.fact (2,1,7) false) :: tb2
  have ht3 : AllHold (SFact.Holds W) tb3 :=
    List.forall_mem_cons.mpr ⟨hf2,ht2⟩
  have hf3 : SFact.Holds W (Bracket.fact (4,1,6) true) := by
    apply Bracket.fact_intro (4,1,6) true
    have hl := p.domain.abs_clearance (a := 4) (b := 1) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 1 6 false
            [(1,[7]), (1,[5, 6]), (-1,[5]), (-1,[3, 6])] ((-336271881/125000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb4 := (Bracket.fact (4,1,6) true) :: tb3
  have ht4 : AllHold (SFact.Holds W) tb4 :=
    List.forall_mem_cons.mpr ⟨hf3,ht3⟩
  have hf4 : SFact.Holds W (Bracket.fact (4,6,9) false) := by
    apply Bracket.fact_intro (4,6,9) false
    have hl := p.domain.abs_clearance (a := 4) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 6 9 true
            [(1,[6, 13]), (-1,[3, 6]), (-1,[13]), (-1,[7, 12]), (1,[7]), (1,[3, 12])] ((-7666321603/100000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 6 8 false
            [(-1,[6, 11]), (1,[6]), (1,[4, 11]), (1,[7, 10]), (-1,[4, 7]), (-1,[10])] ((142872860423/2750000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb6 := (Bracket.fact (5,6,8) true) :: tb5
  have ht6 : AllHold (SFact.Holds W) tb6 :=
    List.forall_mem_cons.mpr ⟨hf5,ht5⟩
  let tb14 := (Bracket.fact (7,8,2) false) :: (Bracket.fact (7,8,0) false) :: (Bracket.fact (6,8,2) false) :: (Bracket.fact (7,8,5) true) :: (Bracket.fact (6,9,8) false) :: (Bracket.fact (1,6,8) true) :: (Bracket.fact (7,0,9) false) :: (Bracket.fact (2,7,4) false) :: tb6
  have ht14 : AllHold (SFact.Holds W) tb14 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨4, .hull 5, .central true, .hull 4, false, false⟩, ⟨6, .central true, .hull 2, .hull 3, false, false⟩, ⟨3, .central false, .hull 4, .hull 5, false, true⟩, ⟨3, .central false, .hull 3, .hull 5, false, false⟩, ⟨5, .hull 6, .central true, .hull 5, false, true⟩, ⟨1, .central false, .hull 2, .hull 3, false, false⟩, ⟨0, .central true, .hull 3, .hull 4, false, false⟩, ⟨1, .central true, .hull 2, .hull 3, false, false⟩]) ht6 (by rfl)
  let tb16 := (Bracket.fact (7,9,4) false) :: (Bracket.fact (6,9,3) false) :: tb14
  have ht16 : AllHold (SFact.Holds W) tb16 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨2, .central false, .hull 4, .hull 5, false, false⟩, ⟨4, .central true, .hull 2, .hull 3, false, false⟩]) ht14 (by rfl)
  exact ht16

def seeds : List Endpoint := [⟨145, false, (35149042253/62500000000)⟩, ⟨358, false, (5838884077/11000000000)⟩, ⟨349, false, (412935278883/500000000000)⟩, ⟨128, false, (419582573331/500000000000)⟩, ⟨259, false, (751963/1000000)⟩, ⟨125, false, (1620672713/1953125000)⟩, ⟨249, false, (876437/1000000)⟩, ⟨247, false, (629919292731/1000000000000)⟩, ⟨124, false, (1095283937/1250000000)⟩, ⟨245, false, (69/100)⟩, ⟨237, false, (588924638229/1000000000000)⟩, ⟨123, false, (329482363969/500000000000)⟩, ⟨234, false, (329181578769/500000000000)⟩, ⟨14, false, (188163/250000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (415868311573/500000000000)⟩, ⟨38, false, (156028473091/275000000000)⟩, ⟨13, false, (82370799369/125000000000)⟩, ⟨35, false, (437763/500000)⟩, ⟨28, false, (2714973429/5000000000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨679, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨156, true, (279/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (155016999/1250000000)⟩, ⟨367, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (43752249057/100000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (27350957747/62500000000)⟩, ⟨279, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨127, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨248, true, (93/1000)⟩, ⟨247, true, (279/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (279/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨59, true, (93/1000)⟩, ⟨58, true, (279/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨56, true, (279/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨14, true, (279/1000)⟩, ⟨38, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨35, true, (347/500)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem seeds_hold (p : MixedPlacement a h b c e f X) (hbox : Stage0.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (4,5,1) true (35149042253/62500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 5 1 true
              [(1,[4, 5]), (-1,[3, 4]), (-1,[5]), (1,[])] ((35149042253/62500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,8) false (5838884077/11000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 8 false
              [(-1,[4, 11]), (1,[2, 11]), (1,[10]), (-1,[2])] ((5838884077/11000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,9) true (412935278883/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 9 true
              [(1,[13]), (-1,[2, 13]), (-1,[3, 12]), (1,[2, 3])] ((412935278883/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,1,8) false (419582573331/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 1 8 false
              [(1,[1, 11]), (1,[5, 10]), (-1,[1, 5])] ((419582573331/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,9) true (751963/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 5 9 true
              [(1,[4, 13]), (-1,[1, 13]), (-1,[12]), (1,[1])] ((751963/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,1) true (1620672713/1953125000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 5 1 true
              [(1,[4, 5]), (-1,[1, 5]), (1,[1])] ((1620672713/1953125000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,9) true (876437/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 9 true
              [(1,[13]), (-1,[1, 13]), (-1,[3, 12]), (1,[1, 3])] ((876437/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,7) true (629919292731/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 7 true
              [(1,[9]), (-1,[1, 9]), (-1,[3, 8]), (1,[1, 3])] ((629919292731/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,1) true (1095283937/1250000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 1 true
              [(1,[5]), (-1,[1, 5]), (1,[1, 3])] ((1095283937/1250000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,5) true (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cap_seed hs (2,3,7) true (588924638229/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 3 7 true
              [(1,[2, 9]), (-1,[1, 9])] ((588924638229/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,1) true (329482363969/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 3 1 true
              [(1,[2, 5]), (-1,[1, 5])] ((329482363969/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,4) true (329181578769/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 3 4 true
              [(1,[2, 3]), (-1,[1, 3])] ((329181578769/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,1) true (188163/250000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 4 1 true
              [(1,[5]), (-1,[0])] ((188163/250000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,5) true (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cap_seed hs (0,3,9) true (415868311573/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 9 true
              [(1,[2, 13]), (-1,[0, 2]), (1,[0, 12])] ((415868311573/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,8) true (156028473091/275000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 8 true
              [(1,[2, 11]), (-1,[0, 2]), (1,[0, 10])] ((156028473091/275000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,1) true (82370799369/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 1 true
              [(1,[2, 5]), (-1,[0, 2])] ((82370799369/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,5) true (437763/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 5 true
              [(1,[2]), (-1,[0, 2]), (1,[0, 4])] ((437763/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,8) true (2714973429/5000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 8 true
              [(1,[1, 11]), (-1,[0, 1]), (1,[0, 10])] ((2714973429/5000000000))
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
    cost_seed p.domain hs (1,6,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,6) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (4,5,1) true (155016999/1250000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 5 1 false
              [(-1,[4, 5]), (1,[3, 4]), (1,[5]), (-1,[])] ((-155016999/1250000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,5,1) true (43752249057/100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 1 false
              [(-1,[4, 5]), (1,[2, 5]), (-1,[2])] ((-43752249057/100000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,4,1) true (27350957747/62500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 1 false
              [(-1,[5]), (1,[2, 5]), (-1,[2, 3])] ((-27350957747/62500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,9) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,1) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,6) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,8) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,1) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,5) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def rel : Relation := Relation.fan (0,3,5) 6
def clause : Clause := [[(1,[35]), (-1,[36]), (-1,[356]), (-1,[56])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C0

namespace C1
def rel : Relation := Relation.fan (2,4,1) 6
def clause : Clause := [[(1,[124]), (-1,[246]), (-1,[146]), (-1,[126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.fan (2,4,9) 6
def clause : Clause := [[(1,[249]), (-1,[246]), (-1,[469]), (-1,[269])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.plucker ⟨0,3,5,1,9⟩
def clause : Clause := [[(-1,[35, 19]), (-1,[13, 59]), (1,[39, 15])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨2,4,1,6,7⟩
def clause : Clause := [[(-1,[124, 267]), (-1,[246, 127]), (1,[247, 126])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨2,4,6,7,9⟩
def clause : Clause := [[(-1,[246, 279]), (1,[247, 269]), (-1,[249, 267])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨3,0,5,1,6⟩
def clause : Clause := [[(-1,[35, 136]), (1,[13, 356]), (-1,[36, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨4,2,5,1,8⟩
def clause : Clause := [[(1,[245, 148]), (-1,[124, 458]), (-1,[248, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨4,2,5,8,9⟩
def clause : Clause := [[(1,[245, 489]), (-1,[248, 459]), (-1,[249, 458])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨4,2,1,7,9⟩
def clause : Clause := [[(1,[124, 479]), (-1,[247, 149]), (-1,[249, 147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨1,0,2,4,9⟩
def clause : Clause := [[(-1,[12, 149]), (1,[14, 129]), (-1,[19, 124])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.plucker ⟨6,0,3,5,1⟩
def clause : Clause := [[(-1,[36, 156]), (-1,[56, 136]), (1,[16, 356])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.plucker ⟨8,0,3,4,5⟩
def clause : Clause := [[(-1,[38, 458]), (1,[48, 358]), (-1,[58, 348])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.plucker ⟨9,2,4,5,1⟩
def clause : Clause := [[(-1,[249, 159]), (1,[259, 149]), (-1,[129, 459])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.six 2 1 0 4 6 8
def clause : Clause := [[(1,[46, 128]), (-1,[468, 12]), (-1,[68, 124]), (-1,[48, 126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.six 3 1 2 4 6 7
def clause : Clause := [[(-1,[246, 137]), (1,[467, 123]), (-1,[267, 134]), (-1,[247, 136])]]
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
def rel : Relation := Relation.six 6 9 2 4 1 7
def clause : Clause := [[(-1,[124, 679]), (-1,[147, 269]), (1,[127, 469]), (-1,[247, 169])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.affine (0,3,1,6)
def clause : Clause := [[(1,[13]), (-1,[16]), (-1,[36]), (-1,[136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.affine (2,4,6,7)
def clause : Clause := [[(-1,[246]), (-1,[267]), (1,[247]), (-1,[467])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.affine (4,6,7,9)
def clause : Clause := [[(-1,[467]), (-1,[479]), (1,[469]), (-1,[679])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def terms : SignedPoly := earSupportTerms (0,5,4,8,3) false (20164/15625)
def clause : Clause := [(terms.index facts).getD []]
end C22

namespace C23
def rel : Relation := Relation.fan (0,3,1) 6
def clause : Clause := [[(1,[13]), (-1,[36]), (-1,[136]), (-1,[16])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.fan (0,3,8) 6
def clause : Clause := [[(1,[38]), (-1,[36]), (-1,[368]), (-1,[68])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.fan (0,4,1) 7
def clause : Clause := [[(1,[14]), (-1,[47]), (-1,[147]), (-1,[17])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.fan (2,4,1) 7
def clause : Clause := [[(1,[124]), (-1,[247]), (-1,[147]), (-1,[127])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.fan (2,4,7) 6
def clause : Clause := [[(1,[247]), (-1,[246]), (-1,[467]), (-1,[267])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.fan (5,6,9) 7
def clause : Clause := [[(1,[569]), (-1,[567]), (-1,[679]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.supportPent (2,3,8,4,7) true
def clause : Clause := [(rel.index facts true).getD []]
end C29

namespace C30
def rel : Relation := Relation.plucker ⟨4,2,3,8,9⟩
def clause : Clause := [[(-1,[234, 489]), (1,[248, 349]), (-1,[249, 348])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.affine (2,3,1,6)
def clause : Clause := [[(1,[123]), (-1,[126]), (-1,[236]), (-1,[136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C31

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause]
theorem clauses_hold (p : MixedPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel true (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel true (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel true (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel true (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel false (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel false (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel true (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel false (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel true (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel true (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel false (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel false (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel false (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel true (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel true (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel true (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel true (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel false (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel true (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel true (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel false (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel true (by decide) (by decide +kernel)),
    ear_support_clause hs 0 5 4 8 3 false (66/125) (38/125) (38/125) (20164/15625) (by decide +kernel) (by norm_num)
      (square_floor hs (0,5,4) false (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (0,5,4) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (5,4,8) false (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (5,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (4,8,3) false (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (4,8,3) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]))) (by decide +kernel),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel true (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel true (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel true (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel true (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel true (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel false (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (2,3,8,4,7) true (by decide +kernel) (by decide +kernel),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel true (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel true (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [18, 68, 64], ⟨356, false, (251763/500000)⟩⟩, ⟨.polynomial 1, [9, 53, 49], ⟨146, false, (172557/250000)⟩⟩, ⟨.polynomial 2, [8, 54, 46], ⟨469, false, (690437/1000000)⟩⟩, ⟨.polynomial 3, [73, 62, 72, 64, 18], ⟨15, true, (21759/200000)⟩⟩, ⟨.polynomial 4, [57, 50, 56, 51, 11], ⟨126, true, (116191/1000000)⟩⟩, ⟨.polynomial 5, [57, 48, 54, 51, 12], ⟨269, true, (116191/1000000)⟩⟩, ⟨.polynomial 6, [76, 45, 74, 46, 23], ⟨356, true, (159691/1000000)⟩⟩, ⟨.polynomial 7, [60, 41, 57, 43, 16], ⟨148, true, (55127/500000)⟩⟩]
def state0 : List Endpoint := [⟨148, true, (55127/500000)⟩, ⟨356, true, (159691/1000000)⟩, ⟨269, true, (116191/1000000)⟩, ⟨126, true, (116191/1000000)⟩, ⟨15, true, (21759/200000)⟩, ⟨469, false, (690437/1000000)⟩, ⟨146, false, (172557/250000)⟩, ⟨356, false, (251763/500000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [58, 41, 57, 42, 17], ⟨489, true, (106073/1000000)⟩⟩, ⟨.polynomial 9, [60, 40, 58, 41, 17], ⟨479, true, (103271/1000000)⟩⟩, ⟨.polynomial 10, [82, 41, 69, 63, 23], ⟨129, true, (24311/250000)⟩⟩, ⟨.polynomial 11, [79, 39, 75, 50, 10], ⟨16, true, (103061/1000000)⟩⟩, ⟨.polynomial 12, [79, 46, 74, 53, 13], ⟨48, true, (24441/250000)⟩⟩, ⟨.polynomial 13, [62, 39, 2, 46, 17], ⟨149, true, (48929/500000)⟩⟩, ⟨.polynomial 14, [44, 86, 71, 67, 1, 9, 17], ⟨46, true, (20151/200000)⟩⟩, ⟨.polynomial 15, [67, 53, 61, 57, 66, 54, 26], ⟨467, true, (114261/1000000)⟩⟩]
def state1 : List Endpoint := [⟨467, true, (114261/1000000)⟩, ⟨46, true, (20151/200000)⟩, ⟨149, true, (48929/500000)⟩, ⟨48, true, (24441/250000)⟩, ⟨16, true, (103061/1000000)⟩, ⟨129, true, (24311/250000)⟩, ⟨479, true, (103271/1000000)⟩, ⟨489, true, (106073/1000000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 16, [62, 2, 38, 69, 10, 48, 14], ⟨279, true, (30587/250000)⟩⟩, ⟨.polynomial 17, [70, 39, 3, 63, 6, 1, 23], ⟨167, true, (48351/500000)⟩⟩, ⟨.polynomial 18, [71, 40, 50, 12, 69, 41, 15], ⟨127, true, (146711/1000000)⟩⟩, ⟨.polynomial 19, [87, 7, 58], ⟨13, true, (289061/1000000)⟩⟩, ⟨.polynomial 20, [72, 66, 4], ⟨247, true, (300261/1000000)⟩⟩, ⟨.polynomial 21, [5, 11, 43], ⟨469, true, (77633/250000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 0,5, false⟩, [43, 74, 7, 93, 42, 36], ⟨56, false, (597/1000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 3,8, false⟩, [44, 75, 8, 94, 90, 77, 64], ⟨368, true, (118069/1000000)⟩⟩]
def state2 : List Endpoint := [⟨368, true, (118069/1000000)⟩, ⟨56, false, (597/1000)⟩, ⟨469, true, (77633/250000)⟩, ⟨247, true, (300261/1000000)⟩, ⟨13, true, (289061/1000000)⟩, ⟨127, true, (146711/1000000)⟩, ⟨167, true, (48351/500000)⟩, ⟨279, true, (30587/250000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [43, 69, 81, 95, 89, 3, 53], ⟨467, true, (64249/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 0,1, true⟩, [43, 18, 89, 93, 5, 21], ⟨16, true, (10367/100000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,8, true⟩, [43, 65, 0, 94, 13, 67, 18], ⟨468, true, (96107/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 2,4, true⟩, [41, 62, 90, 92, 48, 36], ⟨247, false, (597/1000)⟩⟩, ⟨.barycentric ⟨(2,3,7), 6, 0,1, true⟩, [38, 65, 74, 84, 100, 8, 88], ⟨16, true, (3099/25000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 2,3, true⟩, [37, 61, 10, 8, 41, 40], ⟨237, false, (147231/250000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 4,9, false⟩, [38, 62, 11, 9, 79, 16], ⟨479, true, (13399/125000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 2,1, true⟩, [3, 6, 77, 83, 84, 12], ⟨126, true, (26193/200000)⟩⟩]
def state3 : List Endpoint := [⟨126, true, (26193/200000)⟩, ⟨479, true, (13399/125000)⟩, ⟨237, false, (147231/250000)⟩, ⟨16, true, (3099/25000)⟩, ⟨247, false, (597/1000)⟩, ⟨468, true, (96107/1000000)⟩, ⟨16, true, (10367/100000)⟩, ⟨467, true, (64249/500000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def kept4 : List Endpoint := [⟨126, true, (26193/200000)⟩, ⟨479, true, (13399/125000)⟩, ⟨237, false, (147231/250000)⟩, ⟨16, true, (3099/25000)⟩, ⟨247, false, (597/1000)⟩, ⟨468, true, (96107/1000000)⟩, ⟨467, true, (64249/500000)⟩, ⟨368, true, (118069/1000000)⟩, ⟨56, false, (597/1000)⟩, ⟨469, true, (77633/250000)⟩, ⟨167, true, (48351/500000)⟩, ⟨279, true, (30587/250000)⟩, ⟨149, true, (48929/500000)⟩, ⟨129, true, (24311/250000)⟩, ⟨489, true, (106073/1000000)⟩, ⟨148, true, (55127/500000)⟩, ⟨145, false, (35149042253/62500000000)⟩, ⟨358, false, (5838884077/11000000000)⟩, ⟨349, false, (412935278883/500000000000)⟩, ⟨128, false, (419582573331/500000000000)⟩, ⟨259, false, (751963/1000000)⟩, ⟨125, false, (1620672713/1953125000)⟩, ⟨249, false, (876437/1000000)⟩, ⟨124, false, (1095283937/1250000000)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (329482363969/500000000000)⟩, ⟨234, false, (329181578769/500000000000)⟩, ⟨14, false, (188163/250000)⟩, ⟨38, false, (156028473091/275000000000)⟩, ⟨13, false, (82370799369/125000000000)⟩, ⟨28, false, (2714973429/5000000000)⟩, ⟨24, false, (69/100)⟩, ⟨679, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (155016999/1250000000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (279/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨14, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked4 : references state3 [0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 14, 15, 18, 21, 23, 24, 32, 33, 34, 35, 36, 37, 38, 40, 41, 43, 44, 45, 48, 49, 51, 53, 54, 56, 57, 58, 59, 64, 65, 66, 68, 69, 71, 73, 77, 78, 81, 84, 85, 86, 87, 88, 89, 90, 91, 95, 97, 98, 100, 102, 103, 104] = some kept4 := by decide +kernel

def steps4 : List Step := [⟨.barycentric ⟨(2,4,7), 6, 2,9, true⟩, [4, 6, 45, 47, 46, 11], ⟨269, true, (127169/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 4,1, true⟩, [23, 10, 0, 48, 24, 13], ⟨146, false, (20179/31250)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 4,9, true⟩, [24, 11, 1, 49, 24], ⟨469, false, (164067/250000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 5,1, true⟩, [25, 12, 2, 50, 24, 19, 38], ⟨156, false, (173267/250000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [2, 14, 10, 41, 42, 39, 37], ⟨579, true, (29947/250000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 0,1, true⟩, [2, 37, 6, 11, 62, 8, 59], ⟨17, true, (24883/200000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 2,1, true⟩, [3, 38, 7, 12, 54, 6, 19], ⟨127, true, (93659/500000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 4,8, true⟩, [3, 17, 41, 43, 46, 22, 12], ⟨478, true, (23933/250000)⟩⟩]
def state4 : List Endpoint := [⟨478, true, (23933/250000)⟩, ⟨127, true, (93659/500000)⟩, ⟨17, true, (24883/200000)⟩, ⟨579, true, (29947/250000)⟩, ⟨156, false, (173267/250000)⟩, ⟨469, false, (164067/250000)⟩, ⟨146, false, (20179/31250)⟩, ⟨269, true, (127169/1000000)⟩] ++ kept4
theorem checked4 : replayWithCorners facts clauses kept4 steps4 = some state4 := by
  decide +kernel

def steps5 : List Step := [⟨.polynomial 22, [67, 36], ⟨58, true, (388877/1000000)⟩⟩, ⟨.polynomial 23, [67, 12, 51], ⟨13, true, (7749/25000)⟩⟩, ⟨.polynomial 24, [68, 62, 17], ⟨38, true, (304069/1000000)⟩⟩, ⟨.polynomial 25, [67, 5, 48], ⟨14, true, (62083/200000)⟩⟩, ⟨.polynomial 26, [35, 5, 49], ⟨247, false, (59591/100000)⟩⟩, ⟨.polynomial 27, [60, 58, 19], ⟨247, true, (157249/500000)⟩⟩, ⟨.polynomial 28, [48, 9, 46], ⟨569, true, (76447/250000)⟩⟩, ⟨.polynomial 4, [63, 60, 62, 8, 2], ⟨126, true, (137541/1000000)⟩⟩]
def state5 : List Endpoint := [⟨126, true, (137541/1000000)⟩, ⟨569, true, (76447/250000)⟩, ⟨247, true, (157249/500000)⟩, ⟨247, false, (59591/100000)⟩, ⟨14, true, (62083/200000)⟩, ⟨38, true, (304069/1000000)⟩, ⟨13, true, (7749/25000)⟩, ⟨58, true, (388877/1000000)⟩] ++ state4
theorem checked5 : replayWithCorners facts clauses state4 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.polynomial 5, [63, 27, 62, 61, 3], ⟨269, true, (63701/500000)⟩⟩, ⟨.polynomial 9, [3, 29, 63, 54, 40], ⟨479, true, (54391/500000)⟩⟩, ⟨.polynomial 10, [79, 30, 72, 66, 45], ⟨129, true, (24461/250000)⟩⟩, ⟨.polynomial 12, [8, 58, 10, 62, 36], ⟨48, true, (121407/1000000)⟩⟩, ⟨.polynomial 13, [66, 55, 1, 58, 40], ⟨149, true, (24483/250000)⟩⟩, ⟨.polynomial 14, [26, 82, 73, 69, 1, 5, 40], ⟨46, true, (53731/500000)⟩⟩, ⟨.polynomial 16, [67, 1, 54, 70, 5, 59, 20], ⟨279, true, (26481/200000)⟩⟩, ⟨.polynomial 17, [71, 55, 2, 68, 4, 29, 45], ⟨167, true, (49189/500000)⟩⟩]
def state6 : List Endpoint := [⟨167, true, (49189/500000)⟩, ⟨279, true, (26481/200000)⟩, ⟨46, true, (53731/500000)⟩, ⟨149, true, (24483/250000)⟩, ⟨48, true, (121407/1000000)⟩, ⟨129, true, (24461/250000)⟩, ⟨479, true, (54391/500000)⟩, ⟨269, true, (63701/500000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.polynomial 21, [30, 6, 56], ⟨469, true, (8257/25000)⟩⟩, ⟨.polynomial 29, [75, 12], ⟨234, true, (116479/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 3,8, false⟩, [57, 73, 4, 86, 15, 75, 69], ⟨368, true, (15181/125000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [57, 71, 79, 87, 83, 13, 19], ⟨467, true, (32851/250000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,8, true⟩, [57, 70, 31, 86, 8, 71, 43], ⟨468, true, (24861/250000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 4,8, true⟩, [37, 63, 82, 84, 9, 68, 0], ⟨478, true, (98429/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,7), 6, 0,1, true⟩, [32, 71, 75, 81, 91, 20, 24], ⟨16, true, (66111/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 2,3, true⟩, [54, 68, 24, 17, 57, 56], ⟨237, false, (18403/31250)⟩⟩]
def state7 : List Endpoint := [⟨237, false, (18403/31250)⟩, ⟨16, true, (66111/500000)⟩, ⟨478, true, (98429/1000000)⟩, ⟨468, true, (24861/250000)⟩, ⟨467, true, (32851/250000)⟩, ⟨368, true, (15181/125000)⟩, ⟨234, true, (116479/1000000)⟩, ⟨469, true, (8257/25000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def kept8 : List Endpoint := [⟨237, false, (18403/31250)⟩, ⟨16, true, (66111/500000)⟩, ⟨478, true, (98429/1000000)⟩, ⟨468, true, (24861/250000)⟩, ⟨467, true, (32851/250000)⟩, ⟨368, true, (15181/125000)⟩, ⟨234, true, (116479/1000000)⟩, ⟨469, true, (8257/25000)⟩, ⟨167, true, (49189/500000)⟩, ⟨279, true, (26481/200000)⟩, ⟨149, true, (24483/250000)⟩, ⟨129, true, (24461/250000)⟩, ⟨126, true, (137541/1000000)⟩, ⟨569, true, (76447/250000)⟩, ⟨247, true, (157249/500000)⟩, ⟨247, false, (59591/100000)⟩, ⟨14, true, (62083/200000)⟩, ⟨58, true, (388877/1000000)⟩, ⟨127, true, (93659/500000)⟩, ⟨56, false, (597/1000)⟩, ⟨489, true, (106073/1000000)⟩, ⟨358, false, (5838884077/11000000000)⟩, ⟨349, false, (412935278883/500000000000)⟩, ⟨128, false, (419582573331/500000000000)⟩, ⟨259, false, (751963/1000000)⟩, ⟨249, false, (876437/1000000)⟩, ⟨124, false, (1095283937/1250000000)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (329482363969/500000000000)⟩, ⟨234, false, (329181578769/500000000000)⟩, ⟨14, false, (188163/250000)⟩, ⟨13, false, (82370799369/125000000000)⟩, ⟨28, false, (2714973429/5000000000)⟩, ⟨24, false, (69/100)⟩, ⟨679, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (155016999/1250000000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (279/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked8 : references state7 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 13, 16, 17, 18, 19, 20, 23, 25, 40, 46, 49, 50, 51, 52, 54, 55, 56, 57, 58, 59, 61, 62, 63, 64, 66, 67, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 90, 92, 93] = some kept8 := by decide +kernel

def steps8 : List Step := [⟨.barycentric ⟨(2,4,1), 7, 4,9, false⟩, [26, 37, 18, 14, 46, 10], ⟨479, true, (108809/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 2,9, true⟩, [16, 5, 46, 48, 47, 10], ⟨269, true, (128971/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 4,1, true⟩, [27, 9, 0, 49, 28, 12], ⟨146, false, (321959/500000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 4,9, true⟩, [28, 10, 1, 50, 28], ⟨469, false, (327233/500000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [1, 12, 8, 41, 42, 40, 17], ⟨579, true, (30933/250000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 0,1, true⟩, [1, 39, 4, 9, 21, 6, 59], ⟨17, true, (26083/200000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 2,1, true⟩, [2, 40, 5, 10, 54, 18, 17], ⟨127, true, (189157/1000000)⟩⟩, ⟨.polynomial 23, [64, 8, 49], ⟨13, true, (159111/500000)⟩⟩]
def state8 : List Endpoint := [⟨13, true, (159111/500000)⟩, ⟨127, true, (189157/1000000)⟩, ⟨17, true, (26083/200000)⟩, ⟨579, true, (30933/250000)⟩, ⟨469, false, (327233/500000)⟩, ⟨146, false, (321959/500000)⟩, ⟨269, true, (128971/1000000)⟩, ⟨479, true, (108809/1000000)⟩] ++ kept8
theorem checked8 : replayWithCorners facts clauses kept8 steps8 = some state8 := by
  decide +kernel

def steps9 : List Step := [⟨.polynomial 24, [65, 60, 13], ⟨38, true, (38431/125000)⟩⟩, ⟨.polynomial 25, [65, 3, 46], ⟨14, true, (63283/200000)⟩⟩, ⟨.polynomial 26, [36, 3, 47], ⟨247, false, (594071/1000000)⟩⟩, ⟨.polynomial 27, [58, 56, 15], ⟨247, true, (79351/250000)⟩⟩, ⟨.polynomial 28, [47, 7, 46], ⟨569, true, (77433/250000)⟩⟩, ⟨.polynomial 4, [61, 58, 60, 6, 2], ⟨126, true, (27651/200000)⟩⟩, ⟨.polynomial 5, [61, 23, 60, 59, 3], ⟨269, true, (129371/1000000)⟩⟩, ⟨.polynomial 30, [21, 35, 61, 58, 37], ⟨248, true, (9311/100000)⟩⟩]
def state9 : List Endpoint := [⟨248, true, (9311/100000)⟩, ⟨269, true, (129371/1000000)⟩, ⟨126, true, (27651/200000)⟩, ⟨569, true, (77433/250000)⟩, ⟨247, true, (79351/250000)⟩, ⟨247, false, (594071/1000000)⟩, ⟨14, true, (63283/200000)⟩, ⟨38, true, (38431/125000)⟩] ++ state8
theorem checked9 : replayWithCorners facts clauses state8 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.polynomial 7, [64, 55, 0, 56, 43], ⟨148, true, (110273/1000000)⟩⟩, ⟨.polynomial 8, [1, 55, 63, 56, 44], ⟨489, true, (13261/125000)⟩⟩, ⟨.polynomial 9, [6, 28, 64, 55, 44], ⟨479, true, (109133/1000000)⟩⟩, ⟨.polynomial 10, [78, 29, 73, 67, 49], ⟨129, true, (97853/1000000)⟩⟩, ⟨.polynomial 12, [11, 59, 37, 63, 41], ⟨48, true, (121999/1000000)⟩⟩, ⟨.polynomial 13, [67, 57, 1, 59, 45], ⟨149, true, (97933/1000000)⟩⟩, ⟨.polynomial 14, [25, 81, 74, 70, 1, 8, 45], ⟨46, true, (1688/15625)⟩⟩, ⟨.polynomial 16, [68, 1, 57, 71, 8, 60, 20], ⟨279, true, (66531/500000)⟩⟩]
def state10 : List Endpoint := [⟨279, true, (66531/500000)⟩, ⟨46, true, (1688/15625)⟩, ⟨149, true, (97933/1000000)⟩, ⟨48, true, (121999/1000000)⟩, ⟨129, true, (97853/1000000)⟩, ⟨479, true, (109133/1000000)⟩, ⟨489, true, (13261/125000)⟩, ⟨148, true, (110273/1000000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.polynomial 17, [72, 58, 2, 69, 4, 28, 49], ⟨167, true, (6169/62500)⟩⟩, ⟨.polynomial 21, [29, 6, 59], ⟨469, true, (333537/1000000)⟩⟩, ⟨.polynomial 29, [76, 15], ⟨234, true, (5849/50000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 3,8, false⟩, [60, 74, 4, 85, 18, 76, 70], ⟨368, true, (121903/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [60, 72, 80, 86, 84, 16, 30], ⟨467, true, (33091/250000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,8, true⟩, [60, 71, 30, 86, 8, 72, 12], ⟨468, true, (9953/100000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 4,8, true⟩, [49, 65, 83, 85, 9, 69, 0], ⟨478, true, (49267/500000)⟩⟩, ⟨.barycentric ⟨(2,3,7), 6, 0,1, true⟩, [31, 72, 76, 82, 90, 23, 25], ⟨16, true, (33619/250000)⟩⟩]
def state11 : List Endpoint := [⟨16, true, (33619/250000)⟩, ⟨478, true, (49267/500000)⟩, ⟨468, true, (9953/100000)⟩, ⟨467, true, (33091/250000)⟩, ⟨368, true, (121903/1000000)⟩, ⟨234, true, (5849/50000)⟩, ⟨469, true, (333537/1000000)⟩, ⟨167, true, (6169/62500)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def kept12 : List Endpoint := [⟨16, true, (33619/250000)⟩, ⟨478, true, (49267/500000)⟩, ⟨468, true, (9953/100000)⟩, ⟨467, true, (33091/250000)⟩, ⟨368, true, (121903/1000000)⟩, ⟨234, true, (5849/50000)⟩, ⟨469, true, (333537/1000000)⟩, ⟨167, true, (6169/62500)⟩, ⟨279, true, (66531/500000)⟩, ⟨149, true, (97933/1000000)⟩, ⟨129, true, (97853/1000000)⟩, ⟨489, true, (13261/125000)⟩, ⟨126, true, (27651/200000)⟩, ⟨569, true, (77433/250000)⟩, ⟨247, true, (79351/250000)⟩, ⟨247, false, (594071/1000000)⟩, ⟨14, true, (63283/200000)⟩, ⟨127, true, (189157/1000000)⟩, ⟨58, true, (388877/1000000)⟩, ⟨56, false, (597/1000)⟩, ⟨358, false, (5838884077/11000000000)⟩, ⟨349, false, (412935278883/500000000000)⟩, ⟨128, false, (419582573331/500000000000)⟩, ⟨249, false, (876437/1000000)⟩, ⟨124, false, (1095283937/1250000000)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (329482363969/500000000000)⟩, ⟨234, false, (329181578769/500000000000)⟩, ⟨13, false, (82370799369/125000000000)⟩, ⟨28, false, (2714973429/5000000000)⟩, ⟨24, false, (69/100)⟩, ⟨679, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (155016999/1250000000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (279/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked12 : references state11 [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 12, 14, 18, 19, 20, 21, 22, 25, 49, 51, 53, 54, 55, 57, 58, 59, 60, 61, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91] = some kept12 := by decide +kernel

def steps12 : List Step := [⟨.barycentric ⟨(2,4,1), 7, 2,3, true⟩, [24, 34, 17, 14, 27, 26], ⟨237, false, (117779/200000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 4,9, false⟩, [25, 35, 18, 15, 44, 10], ⟨479, true, (54567/500000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 2,9, true⟩, [17, 5, 44, 46, 45, 10], ⟨269, true, (64737/500000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 4,1, true⟩, [26, 9, 0, 47, 27, 12], ⟨146, false, (128683/200000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 4,9, true⟩, [27, 10, 1, 48, 27], ⟨469, false, (653963/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [1, 12, 8, 39, 40, 38, 18], ⟨579, true, (62163/500000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 0,1, true⟩, [1, 37, 4, 9, 22, 6, 57], ⟨17, true, (131693/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 2,1, true⟩, [2, 38, 5, 10, 52, 19, 17], ⟨127, true, (189373/1000000)⟩⟩]
def state12 : List Endpoint := [⟨127, true, (189373/1000000)⟩, ⟨17, true, (131693/1000000)⟩, ⟨579, true, (62163/500000)⟩, ⟨469, false, (653963/1000000)⟩, ⟨146, false, (128683/200000)⟩, ⟨269, true, (64737/500000)⟩, ⟨479, true, (54567/500000)⟩, ⟨237, false, (117779/200000)⟩] ++ kept12
theorem checked12 : replayWithCorners facts clauses kept12 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.polynomial 23, [62, 8, 47], ⟨13, true, (80119/250000)⟩⟩, ⟨.polynomial 24, [63, 58, 13], ⟨38, true, (307903/1000000)⟩⟩, ⟨.polynomial 25, [63, 3, 44], ⟨14, true, (317693/1000000)⟩⟩, ⟨.polynomial 26, [35, 3, 45], ⟨247, false, (118771/200000)⟩⟩, ⟨.polynomial 27, [56, 54, 15], ⟨247, true, (79591/250000)⟩⟩, ⟨.polynomial 28, [45, 7, 44], ⟨569, true, (155163/500000)⟩⟩, ⟨.polynomial 4, [59, 56, 58, 6, 2], ⟨126, true, (138339/1000000)⟩⟩, ⟨.polynomial 5, [59, 23, 58, 57, 3], ⟨269, true, (129521/1000000)⟩⟩]
def state13 : List Endpoint := [⟨269, true, (129521/1000000)⟩, ⟨126, true, (138339/1000000)⟩, ⟨569, true, (155163/500000)⟩, ⟨247, true, (79591/250000)⟩, ⟨247, false, (118771/200000)⟩, ⟨14, true, (317693/1000000)⟩, ⟨38, true, (307903/1000000)⟩, ⟨13, true, (80119/250000)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def steps14 : List Step := [⟨.polynomial 30, [21, 27, 59, 56, 37], ⟨248, true, (93177/1000000)⟩⟩, ⟨.polynomial 7, [62, 53, 0, 54, 42], ⟨148, true, (22057/200000)⟩⟩, ⟨.polynomial 8, [1, 53, 61, 54, 43], ⟨489, true, (106097/1000000)⟩⟩, ⟨.polynomial 9, [6, 28, 62, 53, 43], ⟨479, true, (109241/1000000)⟩⟩, ⟨.polynomial 12, [10, 56, 38, 60, 40], ⟨48, true, (122079/1000000)⟩⟩, ⟨.polynomial 14, [23, 77, 70, 66, 0, 6, 43], ⟨46, true, (108067/1000000)⟩⟩, ⟨.polynomial 16, [64, 31, 53, 67, 6, 56, 18], ⟨279, true, (33297/250000)⟩⟩, ⟨.polynomial 17, [68, 54, 32, 65, 33, 26, 46], ⟨167, true, (98811/1000000)⟩⟩]
def state14 : List Endpoint := [⟨167, true, (98811/1000000)⟩, ⟨279, true, (33297/250000)⟩, ⟨46, true, (108067/1000000)⟩, ⟨48, true, (122079/1000000)⟩, ⟨479, true, (109241/1000000)⟩, ⟨489, true, (106097/1000000)⟩, ⟨148, true, (22057/200000)⟩, ⟨248, true, (93177/1000000)⟩] ++ state13
theorem checked14 : replayWithCorners facts clauses state13 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.polynomial 21, [27, 4, 55], ⟨469, true, (66921/200000)⟩⟩, ⟨.polynomial 29, [72, 13], ⟨234, true, (117039/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 3,8, false⟩, [56, 70, 4, 81, 16, 72, 66], ⟨368, true, (24393/200000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [56, 68, 76, 82, 80, 14, 28], ⟨467, true, (66273/500000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,8, true⟩, [56, 67, 28, 82, 7, 68, 10], ⟨468, true, (99543/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 4,8, true⟩, [48, 61, 79, 81, 8, 65, 0], ⟨478, true, (98549/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,7), 6, 0,1, true⟩, [29, 68, 72, 78, 86, 21, 23], ⟨16, true, (67517/500000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 2,9, true⟩, [19, 3, 73, 75, 74, 8], ⟨269, true, (6477/50000)⟩⟩]
def state15 : List Endpoint := [⟨269, true, (6477/50000)⟩, ⟨16, true, (67517/500000)⟩, ⟨478, true, (98549/1000000)⟩, ⟨468, true, (99543/1000000)⟩, ⟨467, true, (66273/500000)⟩, ⟨368, true, (24393/200000)⟩, ⟨234, true, (117039/1000000)⟩, ⟨469, true, (66921/200000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def kept16 : List Endpoint := [⟨269, true, (6477/50000)⟩, ⟨16, true, (67517/500000)⟩, ⟨478, true, (98549/1000000)⟩, ⟨468, true, (99543/1000000)⟩, ⟨467, true, (66273/500000)⟩, ⟨368, true, (24393/200000)⟩, ⟨234, true, (117039/1000000)⟩, ⟨469, true, (66921/200000)⟩, ⟨167, true, (98811/1000000)⟩, ⟨279, true, (33297/250000)⟩, ⟨479, true, (109241/1000000)⟩, ⟨489, true, (106097/1000000)⟩, ⟨126, true, (138339/1000000)⟩, ⟨569, true, (155163/500000)⟩, ⟨14, true, (317693/1000000)⟩, ⟨237, false, (117779/200000)⟩, ⟨149, true, (97933/1000000)⟩, ⟨129, true, (97853/1000000)⟩, ⟨58, true, (388877/1000000)⟩, ⟨56, false, (597/1000)⟩, ⟨358, false, (5838884077/11000000000)⟩, ⟨349, false, (412935278883/500000000000)⟩, ⟨128, false, (419582573331/500000000000)⟩, ⟨249, false, (876437/1000000)⟩, ⟨124, false, (1095283937/1250000000)⟩, ⟨245, false, (69/100)⟩, ⟨13, false, (82370799369/125000000000)⟩, ⟨28, false, (2714973429/5000000000)⟩, ⟨24, false, (69/100)⟩, ⟨679, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (155016999/1250000000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (279/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked16 : references state15 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 12, 13, 17, 18, 21, 31, 41, 42, 50, 51, 52, 53, 54, 55, 56, 57, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88] = some kept16 := by decide +kernel

def steps16 : List Step := [⟨.barycentric ⟨(2,4,9), 6, 4,1, true⟩, [23, 7, 0, 42, 24, 16], ⟨146, false, (643349/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 4,9, true⟩, [24, 8, 1, 43, 24], ⟨469, false, (653897/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [1, 10, 6, 34, 35, 33, 15], ⟨579, true, (24883/200000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 0,1, true⟩, [1, 32, 13, 7, 17, 4, 52], ⟨17, true, (131979/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 2,1, true⟩, [2, 33, 14, 8, 47, 16, 21], ⟨127, true, (189403/1000000)⟩⟩, ⟨.polynomial 23, [57, 6, 42], ⟨13, true, (160517/500000)⟩⟩, ⟨.polynomial 24, [58, 53, 11], ⟨38, true, (61593/200000)⟩⟩, ⟨.polynomial 25, [58, 3, 39], ⟨14, true, (317979/1000000)⟩⟩]
def state16 : List Endpoint := [⟨14, true, (317979/1000000)⟩, ⟨38, true, (61593/200000)⟩, ⟨13, true, (160517/500000)⟩, ⟨127, true, (189403/1000000)⟩, ⟨17, true, (131979/1000000)⟩, ⟨579, true, (24883/200000)⟩, ⟨469, false, (653897/1000000)⟩, ⟨146, false, (643349/1000000)⟩] ++ kept16
theorem checked16 : replayWithCorners facts clauses kept16 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.polynomial 26, [32, 3, 40], ⟨247, false, (23753/40000)⟩⟩, ⟨.polynomial 27, [51, 49, 13], ⟨247, true, (159273/500000)⟩⟩, ⟨.polynomial 28, [40, 7, 39], ⟨569, true, (62083/200000)⟩⟩, ⟨.polynomial 4, [54, 51, 53, 6, 2], ⟨126, true, (138351/1000000)⟩⟩, ⟨.polynomial 5, [54, 21, 53, 52, 3], ⟨269, true, (129547/1000000)⟩⟩, ⟨.polynomial 30, [19, 24, 54, 51, 34], ⟨248, true, (18637/200000)⟩⟩, ⟨.polynomial 7, [57, 48, 0, 49, 39], ⟨148, true, (110287/1000000)⟩⟩, ⟨.polynomial 9, [5, 31, 56, 47, 39], ⟨479, true, (109261/1000000)⟩⟩]
def state17 : List Endpoint := [⟨479, true, (109261/1000000)⟩, ⟨148, true, (110287/1000000)⟩, ⟨248, true, (18637/200000)⟩, ⟨269, true, (129547/1000000)⟩, ⟨126, true, (138351/1000000)⟩, ⟨569, true, (62083/200000)⟩, ⟨247, true, (159273/500000)⟩, ⟨247, false, (23753/40000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def steps18 : List Step := [⟨.polynomial 12, [9, 50, 34, 54, 36], ⟨48, true, (12209/100000)⟩⟩, ⟨.polynomial 14, [20, 71, 64, 60, 0, 5, 39], ⟨46, true, (13509/125000)⟩⟩, ⟨.polynomial 16, [58, 34, 47, 61, 5, 50, 17], ⟨279, true, (26641/200000)⟩⟩, ⟨.polynomial 17, [62, 48, 35, 59, 36, 23, 42], ⟨167, true, (98831/1000000)⟩⟩, ⟨.polynomial 21, [24, 4, 49], ⟨469, true, (334807/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 3,8, false⟩, [49, 63, 3, 74, 14, 65, 59], ⟨368, true, (121973/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [49, 61, 69, 75, 73, 12, 24], ⟨467, true, (6629/50000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,8, true⟩, [49, 60, 24, 75, 6, 61, 8], ⟨468, true, (19909/200000)⟩⟩]
def state18 : List Endpoint := [⟨468, true, (19909/200000)⟩, ⟨467, true, (6629/50000)⟩, ⟨368, true, (121973/1000000)⟩, ⟨469, true, (334807/1000000)⟩, ⟨167, true, (98831/1000000)⟩, ⟨279, true, (26641/200000)⟩, ⟨46, true, (13509/125000)⟩, ⟨48, true, (12209/100000)⟩] ++ state17
theorem checked18 : replayWithCorners facts clauses state17 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.barycentric ⟨(0,6,5), 7, 4,8, true⟩, [43, 54, 72, 74, 7, 58, 0], ⟨478, true, (98551/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,7), 6, 0,1, true⟩, [40, 61, 65, 71, 79, 19, 21], ⟨16, true, (135167/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 2,9, true⟩, [17, 3, 66, 68, 67, 7], ⟨269, true, (2591/20000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 4,1, true⟩, [50, 6, 0, 69, 51, 43], ⟨146, false, (643339/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 4,9, true⟩, [51, 7, 1, 70, 51], ⟨469, false, (653887/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [1, 9, 6, 61, 62, 60, 18], ⟨579, true, (124429/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 0,1, true⟩, [1, 59, 14, 7, 22, 4, 79], ⟨17, true, (132043/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 2,1, true⟩, [2, 60, 15, 8, 74, 19, 48], ⟨127, true, (189407/1000000)⟩⟩]
def state19 : List Endpoint := [⟨127, true, (189407/1000000)⟩, ⟨17, true, (132043/1000000)⟩, ⟨579, true, (124429/1000000)⟩, ⟨469, false, (653887/1000000)⟩, ⟨146, false, (643339/1000000)⟩, ⟨269, true, (2591/20000)⟩, ⟨16, true, (135167/1000000)⟩, ⟨478, true, (98551/1000000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def kept20 : List Endpoint := [⟨127, true, (189407/1000000)⟩, ⟨17, true, (132043/1000000)⟩, ⟨579, true, (124429/1000000)⟩, ⟨146, false, (643339/1000000)⟩, ⟨269, true, (2591/20000)⟩, ⟨16, true, (135167/1000000)⟩, ⟨478, true, (98551/1000000)⟩, ⟨468, true, (19909/200000)⟩, ⟨467, true, (6629/50000)⟩, ⟨368, true, (121973/1000000)⟩, ⟨237, false, (117779/200000)⟩, ⟨149, true, (97933/1000000)⟩, ⟨129, true, (97853/1000000)⟩, ⟨58, true, (388877/1000000)⟩, ⟨358, false, (5838884077/11000000000)⟩, ⟨128, false, (419582573331/500000000000)⟩, ⟨249, false, (876437/1000000)⟩, ⟨124, false, (1095283937/1250000000)⟩, ⟨28, false, (2714973429/5000000000)⟩, ⟨24, false, (69/100)⟩, ⟨679, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (279/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked20 : references state19 [0, 1, 2, 4, 5, 6, 7, 8, 9, 10, 47, 48, 49, 50, 52, 54, 55, 56, 59, 60, 61, 62, 63, 64, 65, 66, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 81, 83, 84, 85, 86] = some kept20 := by decide +kernel

def steps20 : List Step := [⟨.polynomial 23, [40, 5, 27], ⟨13, true, (321167/1000000)⟩⟩, ⟨.polynomial 24, [41, 38, 10], ⟨38, true, (307973/1000000)⟩⟩, ⟨.polynomial 25, [41, 3, 25], ⟨14, true, (318043/1000000)⟩⟩, ⟨.polynomial 26, [20, 3, 26], ⟨247, false, (593821/1000000)⟩⟩, ⟨.polynomial 27, [36, 34, 12], ⟨247, true, (15929/50000)⟩⟩, ⟨.polynomial 28, [26, 7, 25], ⟨569, true, (310429/1000000)⟩⟩, ⟨.polynomial 4, [39, 36, 38, 6, 2], ⟨126, true, (8647/62500)⟩⟩, ⟨.polynomial 9, [2, 18, 38, 30, 24], ⟨479, true, (21853/200000)⟩⟩]
def state20 : List Endpoint := [⟨479, true, (21853/200000)⟩, ⟨126, true, (8647/62500)⟩, ⟨569, true, (310429/1000000)⟩, ⟨247, true, (15929/50000)⟩, ⟨247, false, (593821/1000000)⟩, ⟨14, true, (318043/1000000)⟩, ⟨38, true, (307973/1000000)⟩, ⟨13, true, (321167/1000000)⟩] ++ kept20
theorem checked20 : replayWithCorners facts clauses kept20 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.polynomial 12, [6, 33, 21, 36, 22], ⟨48, true, (122091/1000000)⟩⟩, ⟨.polynomial 14, [16, 51, 46, 42, 0, 2, 24], ⟨46, true, (108073/1000000)⟩⟩, ⟨.polynomial 16, [40, 21, 30, 43, 14, 33, 13], ⟨279, true, (16651/125000)⟩⟩, ⟨.polynomial 17, [44, 31, 22, 41, 23, 19, 27], ⟨167, true, (19767/200000)⟩⟩, ⟨.polynomial 21, [20, 4, 32], ⟨469, true, (66969/200000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 3,8, false⟩, [32, 45, 3, 54, 11, 47, 41], ⟨368, true, (60987/500000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [32, 43, 51, 55, 53, 9, 20], ⟨467, true, (66293/500000)⟩⟩, ⟨.barycentric ⟨(2,3,7), 6, 0,1, true⟩, [25, 41, 45, 51, 57, 14, 16], ⟨16, true, (67599/500000)⟩⟩]
def state21 : List Endpoint := [⟨16, true, (67599/500000)⟩, ⟨467, true, (66293/500000)⟩, ⟨368, true, (60987/500000)⟩, ⟨469, true, (66969/200000)⟩, ⟨167, true, (19767/200000)⟩, ⟨279, true, (16651/125000)⟩, ⟨46, true, (108073/1000000)⟩, ⟨48, true, (122091/1000000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def steps22 : List Step := [⟨.barycentric ⟨(2,4,7), 6, 2,9, true⟩, [12, 1, 46, 48, 47, 5], ⟨269, true, (129551/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 4,1, true⟩, [33, 4, 0, 49, 34, 28], ⟨146, false, (321669/500000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 4,9, true⟩, [34, 5, 1, 50, 34], ⟨469, false, (326943/500000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [1, 7, 4, 42, 43, 41, 13], ⟨579, true, (124431/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 0,1, true⟩, [1, 40, 12, 5, 17, 4, 58], ⟨17, true, (66029/500000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 2,1, true⟩, [2, 41, 13, 6, 54, 14, 33], ⟨127, true, (5919/31250)⟩⟩, ⟨.polynomial 23, [62, 6, 49], ⟨13, true, (160599/500000)⟩⟩, ⟨.polynomial 24, [63, 60, 9], ⟨38, true, (153987/500000)⟩⟩]
def state22 : List Endpoint := [⟨38, true, (153987/500000)⟩, ⟨13, true, (160599/500000)⟩, ⟨127, true, (5919/31250)⟩, ⟨17, true, (66029/500000)⟩, ⟨579, true, (124431/1000000)⟩, ⟨469, false, (326943/500000)⟩, ⟨146, false, (321669/500000)⟩, ⟨269, true, (129551/1000000)⟩] ++ state21
theorem checked22 : replayWithCorners facts clauses state21 steps22 = some state22 := by
  decide +kernel

def kept23 : List Endpoint := [⟨38, true, (153987/500000)⟩, ⟨13, true, (160599/500000)⟩, ⟨127, true, (5919/31250)⟩, ⟨17, true, (66029/500000)⟩, ⟨579, true, (124431/1000000)⟩, ⟨469, false, (326943/500000)⟩, ⟨467, true, (66293/500000)⟩, ⟨279, true, (16651/125000)⟩, ⟨478, true, (98551/1000000)⟩, ⟨237, false, (117779/200000)⟩, ⟨149, true, (97933/1000000)⟩, ⟨124, false, (1095283937/1250000000)⟩, ⟨28, false, (2714973429/5000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨237, true, (279/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked23 : references state22 [0, 1, 2, 3, 4, 5, 9, 13, 30, 34, 35, 41, 42, 44, 45, 47, 50, 51, 52, 53, 54, 55, 56, 57, 59, 60, 61, 62, 63, 64, 65, 66] = some kept23 := by decide +kernel

def steps23 : List Step := [⟨.polynomial 25, [28, 3, 15], ⟨14, true, (159029/500000)⟩⟩, ⟨.polynomial 26, [12, 3, 16], ⟨247, false, (29691/50000)⟩⟩, ⟨.polynomial 27, [24, 22, 8], ⟨247, true, (159293/500000)⟩⟩, ⟨.polynomial 28, [17, 7, 16], ⟨569, true, (310431/1000000)⟩⟩, ⟨.polynomial 4, [27, 24, 26, 6, 2], ⟨126, true, (138353/1000000)⟩⟩, ⟨.polynomial 9, [2, 15, 26, 20, 16], ⟨479, true, (54633/500000)⟩⟩, ⟨.polynomial 31, [31, 1, 23], ⟨123, true, (324353/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [19, 26, 33, 37, 35, 4, 15], ⟨467, true, (132587/1000000)⟩⟩]
def state23 : List Endpoint := [⟨467, true, (132587/1000000)⟩, ⟨123, true, (324353/1000000)⟩, ⟨479, true, (54633/500000)⟩, ⟨126, true, (138353/1000000)⟩, ⟨569, true, (310431/1000000)⟩, ⟨247, true, (159293/500000)⟩, ⟨247, false, (29691/50000)⟩, ⟨14, true, (159029/500000)⟩] ++ kept23
theorem checked23 : replayWithCorners facts clauses kept23 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.barycentric ⟨(2,3,7), 6, 0,1, true⟩, [17, 24, 28, 33, 39, 9, 11], ⟨16, true, (27041/200000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 0,1, true⟩, [14, 22, 3, 1, 8, 0, 36], ⟨17, true, (132061/1000000)⟩⟩, ⟨.polynomial 23, [39, 1, 27], ⟨13, true, (64241/200000)⟩⟩, ⟨.barycentric ⟨(2,3,7), 6, 0,1, true⟩, [20, 27, 31, 36, 42, 0, 1], ⟨16, true, (135207/1000000)⟩⟩, ⟨.polynomial 23, [41, 0, 29], ⟨13, true, (321207/1000000)⟩⟩]
def state24 : List Endpoint := [⟨13, true, (321207/1000000)⟩, ⟨16, true, (135207/1000000)⟩, ⟨13, true, (64241/200000)⟩, ⟨17, true, (132061/1000000)⟩, ⟨16, true, (27041/200000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def factor0 : Polynomial := [(1,[2, 11]), (-1,[0, 2]), (1,[0, 10]), ((-153987/500000),[])]
def factor1 : Polynomial := [(1,[2, 5]), (-1,[0, 2]), ((-321207/1000000),[])]
def factor2 : Polynomial := [(1,[2, 5]), (-1,[1, 5]), ((-324353/1000000),[])]
def factor3 : Polynomial := [(1,[13]), (-1,[1, 13]), (-1,[3, 12]), (1,[1, 3]), ((-347/500),[])]
def factor4 : Polynomial := [(-1,[11]), (1,[2, 11]), (1,[3, 10]), (-1,[2, 3]), ((-93/1000),[])]
def factor5 : Polynomial := [(1,[2, 7]), (-1,[1, 7]), ((-93/1000),[])]
def factor6 : Polynomial := [(-1,[6, 13]), (1,[6]), (1,[4, 13]), (1,[7, 12]), (-1,[4, 7]), (-1,[12]), ((-310431/1000000),[])]
def factor7 : Polynomial := [(-1,[2, 7]), (-1,[5, 6]), (1,[2, 5]), ((-93/1000),[])]
def factor8 : Polynomial := [(1,[2, 9]), (-1,[1, 9]), ((-279/1000),[])]
def factor9 : Polynomial := [(1,[8, 13]), (-1,[1, 13]), (-1,[9, 12]), (1,[1, 9]), ((-16651/125000),[])]
def factor10 : Polynomial := [(1,[6, 9]), (-1,[1, 9]), (-1,[7, 8]), (1,[1, 7]), ((-93/1000),[])]
def factor11 : Polynomial := [(-1,[6, 9]), (1,[6]), (1,[4, 9]), (1,[7, 8]), (-1,[4, 7]), (-1,[8]), ((-93/1000),[])]
def factor12 : Polynomial := [(-1,[9]), (-1,[5, 8]), (1,[5]), (1,[3, 8]), ((-93/1000),[])]
def factor13 : Polynomial := [(1,[6, 11]), (-1,[0, 6]), (-1,[7, 10]), (1,[0, 10]), ((-93/1000),[])]
def factor14 : Polynomial := [(1,[2]),(-1,[4])]
def factor15 : Polynomial := [(1,[0, 2]), (-1,[0, 1]), ((-93/1000),[])]
def factor16 : Polynomial := [(1,[4]), (-1,[12]), (-1,[4, 5]), (1,[5, 12]), ((-93/1000),[])]
def factor17 : Polynomial := [(1,[4]),(-1,[3])]
namespace CoordinateRelation18
def rel : Relation := Relation.quad (0,2,3,1) [6] false
end CoordinateRelation18
def factor18 : Polynomial := [(-1,[0, 1]), (1,[2, 5]), ((-449/1000),[])]
def factor19 : Polynomial := [(1,[4]),(-1,[4,0]),(-93/250,[])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13, factor14, factor15, factor16, factor17, factor18, factor19]
theorem coordinateFactors_hold (p : MixedPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state24, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
  · have he := hb (⟨38, true, (153987/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,8) true hs (by decide) (by decide +kernel)
    change (((153987/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,8)) at he
    rw [← hsg] at he
    unfold factor0
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨13, true, (321207/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,1) true hs (by decide) (by decide +kernel)
    change (((321207/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,1)) at he
    rw [← hsg] at he
    unfold factor1
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨123, true, (324353/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,1) true hs (by decide) (by decide +kernel)
    change (((324353/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,1)) at he
    rw [← hsg] at he
    unfold factor2
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨249, true, (347/500)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,9) true hs (by decide) (by decide +kernel)
    change (((347/500):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,9)) at he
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
  · have he := hb (⟨236, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,6)) at he
    rw [← hsg] at he
    unfold factor5
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨569, true, (310431/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,6,9) false hs (by decide) (by decide +kernel)
    change (((310431/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,6,9)) at he
    rw [← hsg] at he
    unfold factor6
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨136, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,1,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,1,6)) at he
    rw [← hsg] at he
    unfold factor7
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨237, true, (279/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,7) true hs (by decide) (by decide +kernel)
    change (((279/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,7)) at he
    rw [← hsg] at he
    unfold factor8
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨279, true, (16651/125000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,7,9) true hs (by decide) (by decide +kernel)
    change (((16651/125000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,7,9)) at he
    rw [← hsg] at he
    unfold factor9
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨267, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,6,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,6,7)) at he
    rw [← hsg] at he
    unfold factor10
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨567, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,6,7) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,6,7)) at he
    rw [← hsg] at he
    unfold factor11
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨147, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,7)) at he
    rw [← hsg] at he
    unfold factor12
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨68, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,6,8) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,6,8)) at he
    rw [← hsg] at he
    unfold factor13
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.2.2
    unfold factor14
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.projected_budgets.2.t2
    unfold factor15
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t7
    unfold factor16
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.contact_order
    unfold factor17
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have hr := quad_cost_clause p.domain hs (0,2,3,1) [6] false (by decide +kernel)
    change Clause.Holds (areaVars W) [(CoordinateRelation18.rel.index facts true).getD []] at hr
    have hel : (CoordinateRelation18.rel.index facts true).getD [] = (CoordinateRelation18.rel.terms.index facts).getD [] := by decide +kernel
    rw [hel] at hr
    have hrel := nonneg_of_index_clause (p := CoordinateRelation18.rel.terms) hs (by decide +kernel) hr
    unfold factor18
    norm_num [CoordinateRelation18.rel,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]
  · have he := p.simple_cap_costs.2
    unfold factor19
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    nlinarith only [he]

def terminalBox : Box := [((123703/1000000),(509373/1000000)), ((123563/1000000),(505243/1000000)), ((264909/500000),(875361/1000000)), ((10611/25000),(875361/1000000)), ((424513/1000000),(875361/1000000)), ((66299/125000),(876297/1000000)), ((131679/500000),(129133/200000)), ((123703/1000000),(459131/1000000)), ((256771/1000000),(712387/1000000)), ((371101/1000000),(78307/100000)), ((352733/500000),1), ((5169/40000),(31657/55000)), ((123563/1000000),(4169/8000)), ((363699/500000),1)]

def box0 : Box := [((61837/500000),(509453/1000000)), ((123563/1000000),(252699/500000)), ((132451/250000),(875427/1000000)), ((10611/25000),(437763/500000)), ((424499/1000000),(437763/500000)), ((33143/62500),(438163/500000)), ((263261/1000000),(645849/1000000)), ((30923/250000),(114809/250000)), ((256659/1000000),(71277/100000)), ((371023/1000000),(783183/1000000)), ((705293/1000000),1), ((128979/1000000),(31657/55000)), ((123563/1000000),(260639/500000)), ((363619/500000),1)]
def cutGroup0 : List Cut := [⟨0,11,true,(128979/1000000)⟩, ⟨1,0,false,(509453/1000000)⟩, ⟨2,1,false,(252699/500000)⟩, ⟨3,13,true,(363619/500000)⟩, ⟨4,2,false,(875427/1000000)⟩, ⟨4,10,true,(705293/1000000)⟩, ⟨5,7,true,(30923/250000)⟩, ⟨6,12,false,(260639/500000)⟩]
theorem cutCheck0 : refineBox coordinateFactors Stage0.terminalBox cutGroup0 = some box0 := by
  decide +kernel

def box1 : Box := [((61837/500000),(509453/1000000)), ((123563/1000000),(252699/500000)), ((132451/250000),(875427/1000000)), ((10611/25000),(437763/500000)), ((424499/1000000),(875427/1000000)), ((33143/62500),(438163/500000)), ((263347/1000000),(322869/500000)), ((30923/250000),(91831/200000)), ((256771/1000000),(142509/200000)), ((371077/1000000),(783121/1000000)), ((705293/1000000),1), ((128979/1000000),(31657/55000)), ((123563/1000000),(260639/500000)), ((363619/500000),1)]
def cutGroup1 : List Cut := [⟨7,6,false,(322869/500000)⟩, ⟨8,9,true,(371077/1000000)⟩, ⟨9,8,true,(256771/1000000)⟩, ⟨10,6,true,(263347/1000000)⟩, ⟨11,8,false,(142509/200000)⟩, ⟨12,9,false,(783121/1000000)⟩, ⟨13,7,false,(91831/200000)⟩, ⟨14,4,false,(875427/1000000)⟩]
theorem cutCheck1 : refineBox coordinateFactors box0 cutGroup1 = some box1 := by
  decide +kernel

def box2 : Box := [((30923/250000),(254697/500000)), ((123563/1000000),(126323/250000)), ((264909/500000),(875427/1000000)), ((10611/25000),(875427/1000000)), ((424499/1000000),(875427/1000000)), ((530351/1000000),(219077/250000)), ((263347/1000000),(322869/500000)), ((30923/250000),(91831/200000)), ((256771/1000000),(142509/200000)), ((371077/1000000),(783121/1000000)), ((705293/1000000),1), ((129173/1000000),(31657/55000)), ((123563/1000000),(260639/500000)), ((363619/500000),1)]
def cutGroup2 : List Cut := [⟨15,0,true,(30923/250000)⟩, ⟨16,5,false,(219077/250000)⟩, ⟨17,3,false,(875427/1000000)⟩, ⟨18,2,true,(264909/500000)⟩, ⟨18,5,true,(530351/1000000)⟩, ⟨0,11,true,(129173/1000000)⟩, ⟨1,0,false,(254697/500000)⟩, ⟨2,1,false,(126323/250000)⟩]
theorem cutCheck2 : refineBox coordinateFactors box1 cutGroup2 = some box2 := by
  decide +kernel

def box3 : Box := [((30923/250000),(254697/500000)), ((123563/1000000),(126323/250000)), ((264909/500000),(437689/500000)), ((10611/25000),(875427/1000000)), ((424499/1000000),(875427/1000000)), ((530351/1000000),(219077/250000)), ((131679/500000),(645691/1000000)), ((30923/250000),(91831/200000)), ((256771/1000000),(712443/1000000)), ((371101/1000000),(783121/1000000)), ((705429/1000000),1), ((129173/1000000),(31657/55000)), ((123563/1000000),(521179/1000000)), ((363673/500000),1)]
def cutGroup3 : List Cut := [⟨3,13,true,(363673/500000)⟩, ⟨4,2,false,(437689/500000)⟩, ⟨4,10,true,(705429/1000000)⟩, ⟨6,12,false,(521179/1000000)⟩, ⟨7,6,false,(645691/1000000)⟩, ⟨8,9,true,(371101/1000000)⟩, ⟨10,6,true,(131679/500000)⟩, ⟨11,8,false,(712443/1000000)⟩]
theorem cutCheck3 : refineBox coordinateFactors box2 cutGroup3 = some box3 := by
  decide +kernel

def box4 : Box := [((30923/250000),(509373/1000000)), ((123563/1000000),(505243/1000000)), ((264909/500000),(437689/500000)), ((10611/25000),(437689/500000)), ((424499/1000000),(437689/500000)), ((26519/50000),(219077/250000)), ((131679/500000),(645691/1000000)), ((30923/250000),(459131/1000000)), ((256771/1000000),(712443/1000000)), ((371101/1000000),(391541/500000)), ((705429/1000000),1), ((5169/40000),(31657/55000)), ((123563/1000000),(521179/1000000)), ((363673/500000),1)]
def cutGroup4 : List Cut := [⟨12,9,false,(391541/500000)⟩, ⟨13,7,false,(459131/1000000)⟩, ⟨14,4,false,(437689/500000)⟩, ⟨17,3,false,(437689/500000)⟩, ⟨18,5,true,(26519/50000)⟩, ⟨0,11,true,(5169/40000)⟩, ⟨1,0,false,(509373/1000000)⟩, ⟨2,1,false,(505243/1000000)⟩]
theorem cutCheck4 : refineBox coordinateFactors box3 cutGroup4 = some box4 := by
  decide +kernel

def box5 : Box := [((30923/250000),(509373/1000000)), ((123563/1000000),(505243/1000000)), ((264909/500000),(875361/1000000)), ((10611/25000),(437689/500000)), ((424499/1000000),(437689/500000)), ((26519/50000),(219077/250000)), ((131679/500000),(129133/200000)), ((123703/1000000),(459131/1000000)), ((256771/1000000),(712387/1000000)), ((371101/1000000),(78307/100000)), ((352733/500000),1), ((5169/40000),(31657/55000)), ((123563/1000000),(4169/8000)), ((363699/500000),1)]
def cutGroup5 : List Cut := [⟨3,13,true,(363699/500000)⟩, ⟨4,2,false,(875361/1000000)⟩, ⟨4,10,true,(352733/500000)⟩, ⟨5,7,true,(123703/1000000)⟩, ⟨6,12,false,(4169/8000)⟩, ⟨7,6,false,(129133/200000)⟩, ⟨11,8,false,(712387/1000000)⟩, ⟨12,9,false,(78307/100000)⟩]
theorem cutCheck5 : refineBox coordinateFactors box4 cutGroup5 = some box5 := by
  decide +kernel

def cutGroup6 : List Cut := [⟨14,4,false,(875361/1000000)⟩, ⟨15,0,true,(123703/1000000)⟩, ⟨16,5,false,(876297/1000000)⟩, ⟨17,3,false,(875361/1000000)⟩, ⟨19,4,true,(424513/1000000)⟩, ⟨18,5,true,(66299/125000)⟩]
theorem cutCheck6 : refineBox coordinateFactors box5 cutGroup6 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : MixedPlacement a h b c e f X) (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state24, e.Holds (areaVars W)) :
    terminalBox.Holds (coords a h b c e f X) := by
  have hf := coordinateFactors_hold p hs hb
  have hbox := refineBox_sound hbox hf cutCheck0
  have hbox := refineBox_sound hbox hf cutCheck1
  have hbox := refineBox_sound hbox hf cutCheck2
  have hbox := refineBox_sound hbox hf cutCheck3
  have hbox := refineBox_sound hbox hf cutCheck4
  have hbox := refineBox_sound hbox hf cutCheck5
  have hbox := refineBox_sound hbox hf cutCheck6
  exact hbox

theorem phaseOne_box (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 1 5)
    (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds false (Bracket.eval W (0,5,7)))
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAEQ : OrientHolds true (Bracket.eval W (0,4,7)))
    (hAPR : OrientHolds true (Bracket.eval W (0,6,8)))
    (hBEP : OrientHolds true (Bracket.eval W (2,4,6))) : terminalBox.Holds (coords a h b c e f X) := by
  have hs := signs_hold p hc hbox hEHQ hAFP hAFQ hACP hAEP hAEQ hAPR hBEP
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
  have hkept12 := retain_endpoints hstate11 retainChecked12
  have hstate12 := replayWithCorners_sound hs hx hr hkept12 checked12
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
  have hkept23 := retain_endpoints hstate22 retainChecked23
  have hstate23 := replayWithCorners_sound hs hx hr hkept23 checked23
  have hstate24 := replayWithCorners_sound hs hx hr hstate23 checked24
  exact coordinate_bounds p hbox hs hstate24


end Stage1

theorem bounds_hold (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 1 5)
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds false (Bracket.eval W (0,5,7)))
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAEQ : OrientHolds true (Bracket.eval W (0,4,7)))
    (hAPR : OrientHolds true (Bracket.eval W (0,6,8)))
    (hBEP : OrientHolds true (Bracket.eval W (2,4,6))) : Stage1.terminalBox.Holds (coords a h b c e f X) := by
  have hbox := BoundsRpmmpm.bounds_hold p hc  hEHQ hAFP hAFQ hACP hAEP
  have hbox := Stage0.phaseOne_box p hc hbox hEHQ hAFP hAFQ hACP hAEP hAEQ hAPR hBEP
  exact Stage1.phaseOne_box p hc hbox hEHQ hAFP hAFQ hACP hAEP hAEQ hAPR hBEP

end Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.BC_FS.BoundsRpmmpmppp
