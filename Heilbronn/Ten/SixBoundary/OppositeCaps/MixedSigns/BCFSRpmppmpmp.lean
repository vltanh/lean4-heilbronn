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
public import Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.BCFSBoundsRpmppm

/-! The scalar contradiction of the BC/FS route Rpmppmpmp. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.BC_FS.Rpmppmpmp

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

def facts : List SFact := [Bracket.fact (7,9,4) false, Bracket.fact (6,9,3) false, Bracket.fact (7,4,0) false, Bracket.fact (5,6,2) false, Bracket.fact (6,9,8) false, Bracket.fact (1,6,8) true, Bracket.fact (7,0,9) false, Bracket.fact (2,7,5) false, Bracket.fact (5,7,8) true, Bracket.fact (5,6,8) true, Bracket.fact (4,6,9) false, Bracket.fact (4,1,6) true, Bracket.fact (2,7,8) false, Bracket.fact (2,1,7) false, Bracket.fact (2,4,7) true, Bracket.fact (0,7,8) false, Bracket.fact (0,6,9) true, Bracket.fact (0,3,7) true, Bracket.fact (4,1,7) true, Bracket.fact (0,5,6) false, Bracket.fact (0,5,7) true, Bracket.fact (0,3,6) true, Bracket.fact (0,4,6) false, Bracket.fact (0,6,8) true, Bracket.fact (2,4,6) false, Bracket.fact (2,6,8) true] ++ base

theorem signs_hold (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 1 5)
    (hbox : BoundsRpmppm.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds true (Bracket.eval W (0,5,7)))
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAPR : OrientHolds true (Bracket.eval W (0,6,8)))
    (hBEP : OrientHolds false (Bracket.eval W (2,4,6)))
    (hBPR : OrientHolds true (Bracket.eval W (2,6,8))) : AllHold (SFact.Holds W) facts := by
  have hP := p.lower_in_radial_octagon
  have hQ := p.upper_in_radial_octagon
  let tb0 := Bracket.fact (4,1,7) true :: Bracket.fact (0,5,6) false :: Bracket.fact (0,5,7) true :: Bracket.fact (0,3,6) true :: Bracket.fact (0,4,6) false :: Bracket.fact (0,6,8) true :: Bracket.fact (2,4,6) false :: Bracket.fact (2,6,8) true :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) true hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) false hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,7) true hAFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,3,6) true hACP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,6) false hAEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,8) true hAPR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,4,6) false hBEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,6,8) true hBPR, base_holds p hc⟩⟩⟩⟩⟩⟩⟩⟩
  have hf0 : SFact.Holds W (Bracket.fact (0,3,7) true) := by
    apply Bracket.fact_intro (0,3,7) true
    have hl := p.domain.abs_clearance (a := 0) (b := 3) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppm.Stage1.terminalBox 0 3 7 false
            [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((-9113451885173/125500000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppm.Stage1.terminalBox 0 6 9 false
            [(-1,[6, 13]), (1,[0, 6]), (1,[7, 12]), (-1,[0, 12])] ((2710875915969/50200000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppm.Stage1.terminalBox 0 7 8 true
            [(1,[8, 11]), (-1,[0, 8]), (-1,[9, 10]), (1,[0, 10])] ((194574505837/2200000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb3 := (Bracket.fact (0,7,8) false) :: tb2
  have ht3 : AllHold (SFact.Holds W) tb3 :=
    List.forall_mem_cons.mpr ⟨hf2,ht2⟩
  have hf3 : SFact.Holds W (Bracket.fact (2,4,7) true) := by
    apply Bracket.fact_intro (2,4,7) true
    have hl := p.domain.abs_clearance (a := 2) (b := 4) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppm.Stage1.terminalBox 2 4 7 false
            [(-1,[9]), (1,[1, 9]), (1,[3, 8]), (-1,[1, 3])] ((-27071539/3150050000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb4 := (Bracket.fact (2,4,7) true) :: tb3
  have ht4 : AllHold (SFact.Holds W) tb4 :=
    List.forall_mem_cons.mpr ⟨hf3,ht3⟩
  have hf4 : SFact.Holds W (Bracket.fact (2,1,7) false) := by
    apply Bracket.fact_intro (2,1,7) false
    have hl := p.domain.abs_clearance (a := 2) (b := 1) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppm.Stage1.terminalBox 2 1 7 true
            [(-1,[1, 9]), (-1,[5, 8]), (1,[1, 5])] ((666530676173/15687500000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppm.Stage1.terminalBox 2 7 8 true
            [(1,[8, 11]), (-1,[1, 11]), (-1,[9, 10]), (1,[1, 9])] ((-299699705659/43140625000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb6 := (Bracket.fact (2,7,8) false) :: tb5
  have ht6 : AllHold (SFact.Holds W) tb6 :=
    List.forall_mem_cons.mpr ⟨hf5,ht5⟩
  have hf6 : SFact.Holds W (Bracket.fact (4,1,6) true) := by
    apply Bracket.fact_intro (4,1,6) true
    have hl := p.domain.abs_clearance (a := 4) (b := 1) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppm.Stage1.terminalBox 4 1 6 false
            [(1,[7]), (1,[5, 6]), (-1,[5]), (-1,[3, 6])] ((145410001101/2750000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb7 := (Bracket.fact (4,1,6) true) :: tb6
  have ht7 : AllHold (SFact.Holds W) tb7 :=
    List.forall_mem_cons.mpr ⟨hf6,ht6⟩
  have hf7 : SFact.Holds W (Bracket.fact (4,6,9) false) := by
    apply Bracket.fact_intro (4,6,9) false
    have hl := p.domain.abs_clearance (a := 4) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppm.Stage1.terminalBox 4 6 9 true
            [(1,[6, 13]), (-1,[3, 6]), (-1,[13]), (-1,[7, 12]), (1,[7]), (1,[3, 12])] ((-13193363926231/690250000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb8 := (Bracket.fact (4,6,9) false) :: tb7
  have ht8 : AllHold (SFact.Holds W) tb8 :=
    List.forall_mem_cons.mpr ⟨hf7,ht7⟩
  have hf8 : SFact.Holds W (Bracket.fact (5,6,8) true) := by
    apply Bracket.fact_intro (5,6,8) true
    have hl := p.domain.abs_clearance (a := 5) (b := 6) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppm.Stage1.terminalBox 5 6 8 false
            [(-1,[6, 11]), (1,[6]), (1,[4, 11]), (1,[7, 10]), (-1,[4, 7]), (-1,[10])] ((48033763667303/866263750000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb9 := (Bracket.fact (5,6,8) true) :: tb8
  have ht9 : AllHold (SFact.Holds W) tb9 :=
    List.forall_mem_cons.mpr ⟨hf8,ht8⟩
  have hf9 : SFact.Holds W (Bracket.fact (5,7,8) true) := by
    apply Bracket.fact_intro (5,7,8) true
    have hl := p.domain.abs_clearance (a := 5) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppm.Stage1.terminalBox 5 7 8 false
            [(-1,[8, 11]), (1,[8]), (1,[4, 11]), (1,[9, 10]), (-1,[4, 9]), (-1,[10])] ((-404041542139/25100000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb10 := (Bracket.fact (5,7,8) true) :: tb9
  have ht10 : AllHold (SFact.Holds W) tb10 :=
    List.forall_mem_cons.mpr ⟨hf9,ht9⟩
  let tb18 := (Bracket.fact (7,9,4) false) :: (Bracket.fact (6,9,3) false) :: (Bracket.fact (7,4,0) false) :: (Bracket.fact (5,6,2) false) :: (Bracket.fact (6,9,8) false) :: (Bracket.fact (1,6,8) true) :: (Bracket.fact (7,0,9) false) :: (Bracket.fact (2,7,5) false) :: tb10
  have ht18 : AllHold (SFact.Holds W) tb18 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨5, .hull 4, .central true, .hull 3, false, false⟩, ⟨6, .central true, .hull 2, .hull 3, false, false⟩, ⟨3, .central false, .hull 4, .hull 5, false, true⟩, ⟨3, .central false, .hull 3, .hull 5, false, false⟩, ⟨1, .hull 4, .central false, .hull 3, false, false⟩, ⟨0, .central true, .hull 4, .hull 5, false, false⟩, ⟨2, .central false, .hull 4, .hull 5, false, false⟩, ⟨4, .central true, .hull 2, .hull 3, false, false⟩]) ht10 (by rfl)
  exact ht18

def seeds : List Endpoint := [⟨359, false, (189/251)⟩, ⟨358, false, (470329/1000000)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨345, false, (470329/1000000)⟩, ⟨238, false, (5983173/13805000)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨38, false, (141208199/251000000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (52059629949/63001000000)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (3397296138403/13805000000000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨146, true, (279/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (5829722054317/31375000000000)⟩, ⟨134, true, (109791801/251000000)⟩, ⟨345, true, (31/251)⟩, ⟨279, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨248, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (2611937041581/5500000000000)⟩, ⟨238, true, (279/1000)⟩, ⟨237, true, (279/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨58, true, (690175889/3150050000)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (279/1000)⟩, ⟨45, true, (10941370051/63001000000)⟩, ⟨38, true, (279/1000)⟩, ⟨37, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨34, true, (3905302593403/13805000000000)⟩, ⟨29, true, (93/1000)⟩, ⟨28, true, (93/1000)⟩, ⟨27, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (10941370051/63001000000)⟩, ⟨24, true, (556731883/3465055000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : MixedPlacement a h b c e f X) (hbox : BoundsRpmppm.Stage1.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (3,5,9) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppm.Stage1.terminalBox 3 5 9 true
              [(1,[4, 13]), (-1,[2, 13]), (-1,[12]), (1,[2])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,8) false (470329/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppm.Stage1.terminalBox 3 5 8 false
              [(-1,[4, 11]), (1,[2, 11]), (1,[10]), (-1,[2])] ((470329/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,1) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppm.Stage1.terminalBox 3 5 1 true
              [(1,[4, 5]), (-1,[2, 5]), (1,[2])] ((220/251))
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
    cap_seed hs (2,3,8) true (5983173/13805000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppm.Stage1.terminalBox 2 3 8 true
              [(1,[2, 11]), (-1,[1, 11])] ((5983173/13805000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,1) true (41580/63001) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppm.Stage1.terminalBox 2 3 1 true
              [(1,[2, 5]), (-1,[1, 5])] ((41580/63001))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,5) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppm.Stage1.terminalBox 2 3 5 true
              [(1,[2]), (-1,[1])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,4) true (41580/63001) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppm.Stage1.terminalBox 2 3 4 true
              [(1,[2, 3]), (-1,[1, 3])] ((41580/63001))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,9) true (41580/63001) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppm.Stage1.terminalBox 0 5 9 true
              [(1,[4, 13]), (-1,[0, 4]), (-1,[12]), (1,[0, 12])] ((41580/63001))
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
    cap_seed hs (0,3,8) true (141208199/251000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppm.Stage1.terminalBox 0 3 8 true
              [(1,[2, 11]), (-1,[0, 2]), (1,[0, 10])] ((141208199/251000000))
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
    cap_seed hs (0,3,4) true (52059629949/63001000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppm.Stage1.terminalBox 0 3 4 true
              [(1,[2, 3]), (-1,[0, 2]), (1,[0])] ((52059629949/63001000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cost_seed p.domain hs (6,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (5,1,8) true (3397296138403/13805000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppm.Stage1.terminalBox 5 1 8 false
              [(1,[4, 11]), (1,[5, 10]), (-1,[4, 5]), (-1,[10])] ((-3397296138403/13805000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (5,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,6) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (4,5,1) true (31/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppm.Stage1.terminalBox 4 5 1 false
              [(-1,[4, 5]), (1,[3, 4]), (1,[5]), (-1,[])] ((-31/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,5,1) true (529671/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppm.Stage1.terminalBox 3 5 1 false
              [(-1,[4, 5]), (1,[2, 5]), (-1,[2])] ((-529671/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,4,7) true (5829722054317/31375000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppm.Stage1.terminalBox 3 4 7 false
              [(-1,[9]), (1,[2, 9]), (1,[3, 8]), (-1,[2, 3])] ((-5829722054317/31375000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,4,1) true (109791801/251000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppm.Stage1.terminalBox 3 4 1 false
              [(-1,[5]), (1,[2, 5]), (-1,[2, 3])] ((-109791801/251000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,4,5) true (31/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppm.Stage1.terminalBox 3 4 5 false
              [(-1,[]), (1,[2]), (1,[3, 4]), (-1,[2, 3])] ((-31/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,4,1) true (2611937041581/5500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppm.Stage1.terminalBox 2 4 1 false
              [(-1,[5]), (1,[1, 5]), (-1,[1, 3])] ((-2611937041581/5500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,3,8) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,1) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,5,8) false (690175889/3150050000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppm.Stage1.terminalBox 0 5 8 true
              [(1,[4, 11]), (-1,[0, 4]), (-1,[10]), (1,[0, 10])] ((-690175889/3150050000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,4,5) true (10941370051/63001000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppm.Stage1.terminalBox 0 4 5 false
              [(-1,[]), (1,[0]), (1,[3, 4]), (-1,[0, 4])] ((-10941370051/63001000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,3,8) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    cost_seed p.domain hs (0,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,2,5) true (10941370051/63001000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppm.Stage1.terminalBox 0 2 5 false
              [(-1,[1]), (1,[0, 1]), (-1,[0, 4])] ((-10941370051/63001000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,2,4) true (556731883/3465055000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppm.Stage1.terminalBox 0 2 4 false
              [(-1,[1, 3]), (1,[0, 1]), (-1,[0])] ((-556731883/3465055000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def rel : Relation := Relation.plucker ⟨2,3,4,1,8⟩
def clause : Clause := [[(1,[234, 128]), (-1,[123, 248]), (-1,[238, 124])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C0

namespace C1
def rel : Relation := Relation.plucker ⟨3,0,4,5,8⟩
def clause : Clause := [[(1,[34, 358]), (-1,[35, 348]), (-1,[38, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.plucker ⟨3,0,4,1,6⟩
def clause : Clause := [[(-1,[34, 136]), (1,[13, 346]), (-1,[36, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.plucker ⟨3,0,5,1,6⟩
def clause : Clause := [[(-1,[35, 136]), (1,[13, 356]), (-1,[36, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨3,2,4,7,8⟩
def clause : Clause := [[(1,[234, 378]), (-1,[237, 348]), (-1,[238, 347])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨1,0,3,5,9⟩
def clause : Clause := [[(-1,[13, 159]), (1,[15, 139]), (-1,[19, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨8,0,3,4,5⟩
def clause : Clause := [[(-1,[38, 458]), (1,[48, 358]), (-1,[58, 348])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.six 0 5 2 3 6 8
def clause : Clause := [[(-1,[236, 58]), (-1,[368, 25]), (-1,[268, 35]), (1,[238, 56])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.six 0 5 2 3 7 8
def clause : Clause := [[(-1,[237, 58]), (-1,[378, 25]), (1,[278, 35]), (-1,[238, 57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.six 2 6 0 3 5 8
def clause : Clause := [[(-1,[35, 268]), (-1,[358, 26]), (-1,[58, 236]), (1,[38, 256])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.six 2 8 0 3 1 6
def clause : Clause := [[(-1,[13, 268]), (-1,[136, 28]), (1,[16, 238]), (-1,[36, 128])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.six 2 8 0 3 6 7
def clause : Clause := [[(-1,[36, 278]), (-1,[367, 28]), (1,[67, 238]), (-1,[37, 268])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.six 3 1 0 2 4 6
def clause : Clause := [[(-1,[24, 136]), (-1,[246, 13]), (1,[46, 123]), (-1,[26, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.six 4 1 0 2 5 7
def clause : Clause := [[(-1,[25, 147]), (1,[257, 14]), (-1,[57, 124]), (-1,[27, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.six 4 1 0 3 5 7
def clause : Clause := [[(-1,[35, 147]), (1,[357, 14]), (-1,[57, 134]), (-1,[37, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.affine (0,3,4,6)
def clause : Clause := [[(1,[34]), (-1,[46]), (-1,[36]), (-1,[346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.affine (0,3,1,6)
def clause : Clause := [[(1,[13]), (-1,[16]), (-1,[36]), (-1,[136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.affine (0,3,6,7)
def clause : Clause := [[(-1,[36]), (-1,[67]), (1,[37]), (-1,[367])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.affine (2,3,5,6)
def clause : Clause := [[(1,[235]), (-1,[256]), (-1,[236]), (-1,[356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.supportPent (0,5,4,8,3) false
def clause : Clause := [(rel.index facts true).getD []]
end C19

namespace C20
def rel : Relation := Relation.supportPent (0,7,4,8,3) false
def clause : Clause := [(rel.index facts true).getD []]
end C20

namespace C21
def terms : SignedPoly := earSupportTerms (0,5,4,8,3) false (16384/15625)
def clause : Clause := [(terms.index facts).getD []]
end C21

namespace C22
def terms : SignedPoly := earSupportTerms (2,5,4,8,3) false (1034289/1000000)
def clause : Clause := [(terms.index facts).getD []]
end C22

namespace C23
def rel : Relation := Relation.fan (0,3,4) 6
def clause : Clause := [[(1,[34]), (-1,[36]), (-1,[346]), (-1,[46])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.fan (0,3,1) 6
def clause : Clause := [[(1,[13]), (-1,[36]), (-1,[136]), (-1,[16])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.fan (0,3,7) 6
def clause : Clause := [[(1,[37]), (-1,[36]), (-1,[367]), (-1,[67])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.fan (0,5,1) 7
def clause : Clause := [[(1,[15]), (-1,[57]), (-1,[157]), (-1,[17])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.fan (4,6,9) 7
def clause : Clause := [[(1,[469]), (-1,[467]), (-1,[679]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.fan (5,6,9) 7
def clause : Clause := [[(1,[569]), (-1,[567]), (-1,[679]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.plucker ⟨3,2,4,5,8⟩
def clause : Clause := [[(1,[234, 358]), (-1,[235, 348]), (-1,[238, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.plucker ⟨4,0,3,5,8⟩
def clause : Clause := [[(-1,[34, 458]), (-1,[45, 348]), (1,[48, 345])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.six 0 3 2 5 6 8
def clause : Clause := [[(1,[256, 38]), (-1,[568, 23]), (-1,[268, 35]), (-1,[258, 36])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.six 0 5 1 6 7 9
def clause : Clause := [[(1,[167, 59]), (-1,[679, 15]), (-1,[179, 56]), (-1,[169, 57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.six 0 7 3 4 5 1
def clause : Clause := [[(-1,[345, 17]), (-1,[145, 37]), (1,[135, 47]), (-1,[134, 57])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.six 6 8 0 2 3 5
def clause : Clause := [[(-1,[23, 568]), (1,[235, 68]), (-1,[35, 268]), (-1,[25, 368])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.six 7 9 0 5 1 6
def clause : Clause := [[(-1,[15, 679]), (1,[156, 79]), (-1,[16, 579]), (-1,[56, 179])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.affine (0,3,6,8)
def clause : Clause := [[(-1,[36]), (-1,[68]), (1,[38]), (-1,[368])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.affine (0,5,7,9)
def clause : Clause := [[(-1,[57]), (-1,[79]), (1,[59]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C37

namespace C38
def rel : Relation := Relation.plucker ⟨0,3,5,1,8⟩
def clause : Clause := [[(1,[35, 18]), (-1,[13, 58]), (-1,[38, 15])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C38

namespace C39
def rel : Relation := Relation.plucker ⟨8,2,3,4,5⟩
def clause : Clause := [[(-1,[238, 458]), (1,[248, 358]), (-1,[258, 348])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C39

namespace C40
def rel : Relation := Relation.six 2 6 0 3 5 1
def clause : Clause := [[(1,[35, 126]), (-1,[135, 26]), (-1,[15, 236]), (-1,[13, 256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C40

namespace C41
def rel : Relation := Relation.six 2 6 0 3 4 8
def clause : Clause := [[(-1,[34, 268]), (-1,[348, 26]), (-1,[48, 236]), (1,[38, 246])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C41

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause]
theorem clauses_hold (p : MixedPlacement a h b c e f X) (hbox : BoundsRpmppm.Stage1.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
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
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel true (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel false (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel true (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel false (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel false (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel false (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel false (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel true (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel true (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel false (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (0,5,4,8,3) false (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (0,7,4,8,3) false (by decide +kernel) (by decide +kernel),
    ear_support_clause hs 0 5 4 8 3 false (52/125) (38/125) (38/125) (16384/15625) (by decide +kernel) (by norm_num)
      (square_floor hs (0,5,4) false (52/125) (10941370051/63001000000) (by decide) (by decide +kernel) (by norm_num) (floor_seed hs (0,5,4) false (10941370051/63001000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppm.Stage1.terminalBox 0 5 4 true
              [(1,[3, 4]), (-1,[0, 4]), (-1,[]), (1,[0])] ((-10941370051/63001000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh])))
      (square_floor hs (5,4,8) false (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (5,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (4,8,3) false (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (4,8,3) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]))) (by decide +kernel),
    ear_support_clause hs 2 5 4 8 3 false (409/1000) (38/125) (38/125) (1034289/1000000) (by decide +kernel) (by norm_num)
      (square_floor hs (2,5,4) false (409/1000) (5275891581/31500500000) (by decide) (by decide +kernel) (by norm_num) (floor_seed hs (2,5,4) false (5275891581/31500500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppm.Stage1.terminalBox 2 5 4 true
              [(1,[3, 4]), (-1,[1, 3]), (-1,[]), (1,[1])] ((-5275891581/31500500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh])))
      (square_floor hs (5,4,8) false (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (5,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (4,8,3) false (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (4,8,3) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]))) (by decide +kernel),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel true (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel true (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel true (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel true (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel false (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel false (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel true (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel false (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel false (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel true (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel false (by decide) (by decide +kernel)),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel false (by decide) (by decide +kernel)),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel false (by decide) (by decide +kernel)),
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel false (by decide) (by decide +kernel)),
    (by rw [← C37.index_eq]; exact equation_clause hs C37.rel false (by decide) (by decide +kernel)),
    (by rw [← C38.index_eq]; exact equation_clause hs C38.rel false (by decide) (by decide +kernel)),
    (by rw [← C39.index_eq]; exact equation_clause hs C39.rel false (by decide) (by decide +kernel)),
    (by rw [← C40.index_eq]; exact equation_clause hs C40.rel true (by decide) (by decide +kernel)),
    (by rw [← C41.index_eq]; exact equation_clause hs C41.rel false (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [47, 41, 44, 43, 8], ⟨128, true, (240069/1000000)⟩⟩, ⟨.polynomial 1, [59, 36, 55, 39, 16], ⟨358, true, (1583/15625)⟩⟩, ⟨.polynomial 2, [61, 35, 58, 39, 15], ⟨346, true, (101499/1000000)⟩⟩, ⟨.polynomial 3, [61, 36, 59, 37, 16], ⟨356, true, (149273/1000000)⟩⟩, ⟨.polynomial 4, [49, 39, 48, 40, 12], ⟨378, true, (117861/1000000)⟩⟩, ⟨.polynomial 5, [62, 26, 53, 39, 15], ⟨139, true, (2279/20000)⟩⟩, ⟨.polynomial 6, [60, 35, 56, 41, 7], ⟨48, true, (98491/1000000)⟩⟩, ⟨.polynomial 7, [53, 57, 38, 72, 47, 65, 12], ⟨56, true, (12371/62500)⟩⟩]
def state0 : List Endpoint := [⟨56, true, (12371/62500)⟩, ⟨48, true, (98491/1000000)⟩, ⟨139, true, (2279/20000)⟩, ⟨378, true, (117861/1000000)⟩, ⟨356, true, (149273/1000000)⟩, ⟨346, true, (101499/1000000)⟩, ⟨358, true, (1583/15625)⟩, ⟨128, true, (240069/1000000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [53, 58, 3, 73, 52, 59, 22], ⟨278, true, (61349/500000)⟩⟩, ⟨.polynomial 9, [67, 49, 7, 72, 59, 55, 21], ⟨256, true, (70263/500000)⟩⟩, ⟨.polynomial 10, [67, 50, 43, 71, 66, 9, 15], ⟨16, true, (131337/1000000)⟩⟩, ⟨.polynomial 11, [67, 2, 43, 72, 66, 51, 16], ⟨67, true, (106151/1000000)⟩⟩, ⟨.polynomial 12, [78, 45, 54, 69, 75, 49, 18], ⟨46, true, (123591/1000000)⟩⟩, ⟨.polynomial 13, [78, 39, 64, 56, 75, 43, 24], ⟨257, true, (95357/1000000)⟩⟩, ⟨.polynomial 14, [72, 40, 65, 51, 69, 44, 25], ⟨357, true, (33041/200000)⟩⟩, ⟨.polynomial 15, [71, 2, 12], ⟨34, true, (31809/100000)⟩⟩]
def state1 : List Endpoint := [⟨34, true, (31809/100000)⟩, ⟨357, true, (33041/200000)⟩, ⟨257, true, (95357/1000000)⟩, ⟨46, true, (123591/1000000)⟩, ⟨67, true, (106151/1000000)⟩, ⟨16, true, (131337/1000000)⟩, ⟨256, true, (70263/500000)⟩, ⟨278, true, (61349/500000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 16, [72, 5, 49], ⟨13, true, (317337/1000000)⟩⟩, ⟨.polynomial 17, [73, 5, 49], ⟨37, true, (292151/1000000)⟩⟩, ⟨.polynomial 18, [64, 8, 14], ⟨235, true, (382799/1000000)⟩⟩, ⟨.polynomial 19, [77, 31], ⟨58, true, (119193/500000)⟩⟩, ⟨.polynomial 20, [2, 32], ⟨78, true, (131487/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 5,9, true⟩, [35, 17, 13, 77, 30, 21], ⟨569, false, (131451/200000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [36, 18, 14, 78, 70, 16, 43], ⟨169, true, (97731/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 3,4, false⟩, [36, 56, 12, 79, 7, 60], ⟨346, true, (106459/1000000)⟩⟩]
def state2 : List Endpoint := [⟨346, true, (106459/1000000)⟩, ⟨169, true, (97731/1000000)⟩, ⟨569, false, (131451/200000)⟩, ⟨78, true, (131487/1000000)⟩, ⟨58, true, (119193/500000)⟩, ⟨235, true, (382799/1000000)⟩, ⟨37, true, (292151/1000000)⟩, ⟨13, true, (317337/1000000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.barycentric ⟨(0,3,1), 6, 4,5, false⟩, [37, 57, 13, 80, 77, 62, 54], ⟨456, true, (65287/500000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,1, true⟩, [38, 58, 14, 81, 36, 28], ⟨146, false, (735583/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 5,1, true⟩, [39, 59, 15, 82, 36, 28], ⟨156, false, (722479/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 5,8, true⟩, [40, 60, 16, 83, 7, 25, 49], ⟨568, true, (35257/250000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,6, true⟩, [38, 51, 77, 79, 15, 3, 55], ⟨467, true, (146473/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 0,1, true⟩, [36, 25, 19, 75, 93, 12, 81], ⟨16, true, (157839/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,8), 6, 0,4, true⟩, [35, 61, 70, 76, 96, 14, 23], ⟨46, true, (79477/500000)⟩⟩, ⟨.barycentric ⟨(2,3,8), 6, 0,5, true⟩, [36, 62, 71, 77, 96, 89, 11], ⟨56, true, (263947/1000000)⟩⟩]
def state3 : List Endpoint := [⟨56, true, (263947/1000000)⟩, ⟨46, true, (79477/500000)⟩, ⟨16, true, (157839/1000000)⟩, ⟨467, true, (146473/1000000)⟩, ⟨568, true, (35257/250000)⟩, ⟨156, false, (722479/1000000)⟩, ⟨146, false, (735583/1000000)⟩, ⟨456, true, (65287/500000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def kept4 : List Endpoint := [⟨56, true, (263947/1000000)⟩, ⟨46, true, (79477/500000)⟩, ⟨16, true, (157839/1000000)⟩, ⟨467, true, (146473/1000000)⟩, ⟨568, true, (35257/250000)⟩, ⟨156, false, (722479/1000000)⟩, ⟨146, false, (735583/1000000)⟩, ⟨456, true, (65287/500000)⟩, ⟨346, true, (106459/1000000)⟩, ⟨169, true, (97731/1000000)⟩, ⟨569, false, (131451/200000)⟩, ⟨78, true, (131487/1000000)⟩, ⟨235, true, (382799/1000000)⟩, ⟨37, true, (292151/1000000)⟩, ⟨357, true, (33041/200000)⟩, ⟨257, true, (95357/1000000)⟩, ⟨356, true, (149273/1000000)⟩, ⟨358, false, (470329/1000000)⟩, ⟨135, false, (220/251)⟩, ⟨345, false, (470329/1000000)⟩, ⟨238, false, (5983173/13805000)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨38, false, (141208199/251000000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (3397296138403/13805000000000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (109791801/251000000)⟩, ⟨345, true, (31/251)⟩, ⟨279, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨124, true, (2611937041581/5500000000000)⟩, ⟨238, true, (279/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (279/1000)⟩, ⟨45, true, (10941370051/63001000000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨29, true, (93/1000)⟩, ⟨27, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (10941370051/63001000000)⟩, ⟨24, true, (556731883/3465055000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked4 : references state3 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 14, 17, 18, 28, 33, 34, 36, 37, 39, 40, 41, 42, 43, 44, 45, 46, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 60, 61, 62, 63, 64, 65, 66, 67, 69, 70, 71, 72, 75, 76, 78, 80, 83, 84, 85, 88, 90, 92, 94, 95, 96, 97, 98, 99] = some kept4 := by decide +kernel

def steps4 : List Step := [⟨.barycentric ⟨(2,3,8), 6, 0,7, true⟩, [20, 43, 51, 54, 62, 13, 11], ⟨67, true, (17999/125000)⟩⟩, ⟨.barycentric ⟨(2,3,8), 6, 5,7, false⟩, [21, 44, 52, 55, 16, 15, 33], ⟨567, true, (108999/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [8, 33, 5, 41, 42, 36, 35], ⟨579, true, (29129/250000)⟩⟩, ⟨.barycentric ⟨(5,9,6), 7, 0,2, false⟩, [13, 32, 0, 1, 68, 66, 64], ⟨27, true, (52207/500000)⟩⟩, ⟨.barycentric ⟨(5,9,6), 7, 0,1, true⟩, [14, 33, 1, 2, 61, 6, 59], ⟨17, true, (32703/250000)⟩⟩, ⟨.polynomial 21, [65, 31], ⟨58, true, (245491/1000000)⟩⟩, ⟨.polynomial 22, [18, 26], ⟨258, true, (222391/1000000)⟩⟩, ⟨.polynomial 23, [66, 8, 15], ⟨34, true, (358413/1000000)⟩⟩]
def state4 : List Endpoint := [⟨34, true, (358413/1000000)⟩, ⟨258, true, (222391/1000000)⟩, ⟨58, true, (245491/1000000)⟩, ⟨17, true, (32703/250000)⟩, ⟨27, true, (52207/500000)⟩, ⟨579, true, (29129/250000)⟩, ⟨567, true, (108999/1000000)⟩, ⟨67, true, (17999/125000)⟩] ++ kept4
theorem checked4 : replayWithCorners facts clauses kept4 steps4 = some state4 := by
  decide +kernel

def steps5 : List Step := [⟨.polynomial 24, [67, 10, 53], ⟨13, true, (343839/1000000)⟩⟩, ⟨.polynomial 25, [68, 8, 53], ⟨37, true, (41249/125000)⟩⟩, ⟨.polynomial 26, [66, 5, 46], ⟨15, true, (79203/250000)⟩⟩, ⟨.polynomial 27, [14, 48, 40], ⟨469, true, (332473/1000000)⟩⟩, ⟨.polynomial 28, [10, 9, 41], ⟨569, true, (63703/200000)⟩⟩, ⟨.polynomial 2, [5, 58, 72, 61, 40], ⟨346, true, (112141/1000000)⟩⟩, ⟨.polynomial 29, [26, 61, 67, 63, 36], ⟨358, true, (2123/20000)⟩⟩, ⟨.polynomial 30, [7, 56, 73, 62, 34], ⟨48, true, (10521/100000)⟩⟩]
def state5 : List Endpoint := [⟨48, true, (10521/100000)⟩, ⟨358, true, (2123/20000)⟩, ⟨346, true, (112141/1000000)⟩, ⟨569, true, (63703/200000)⟩, ⟨469, true, (332473/1000000)⟩, ⟨15, true, (79203/250000)⟩, ⟨37, true, (41249/125000)⟩, ⟨13, true, (343839/1000000)⟩] ++ state4
theorem checked5 : replayWithCorners facts clauses state4 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.polynomial 5, [7, 50, 71, 62, 40], ⟨139, true, (123087/1000000)⟩⟩, ⟨.polynomial 31, [21, 84, 68, 77, 10, 76, 43], ⟨256, true, (29527/200000)⟩⟩, ⟨.polynomial 32, [47, 7, 48, 18, 27, 74, 41], ⟨167, true, (47803/500000)⟩⟩, ⟨.polynomial 33, [68, 14, 61, 9, 67, 75, 37], ⟨47, true, (111343/1000000)⟩⟩, ⟨.polynomial 13, [85, 59, 76, 72, 16, 62, 45], ⟨257, true, (97229/1000000)⟩⟩, ⟨.polynomial 14, [81, 60, 77, 69, 11, 63, 46], ⟨357, true, (2712/15625)⟩⟩, ⟨.polynomial 34, [89, 26, 82, 73, 87, 65, 43], ⟨68, true, (52143/500000)⟩⟩, ⟨.polynomial 35, [12, 52, 25, 20, 23, 53, 28], ⟨79, true, (25053/250000)⟩⟩]
def state6 : List Endpoint := [⟨79, true, (25053/250000)⟩, ⟨68, true, (52143/500000)⟩, ⟨357, true, (2712/15625)⟩, ⟨257, true, (97229/1000000)⟩, ⟨47, true, (111343/1000000)⟩, ⟨167, true, (47803/500000)⟩, ⟨256, true, (29527/200000)⟩, ⟨139, true, (123087/1000000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.polynomial 15, [83, 25, 10], ⟨34, true, (72819/200000)⟩⟩, ⟨.polynomial 36, [84, 2, 68], ⟨38, true, (145143/500000)⟩⟩, ⟨.polynomial 37, [82, 2, 23], ⟨59, true, (9679/31250)⟩⟩, ⟨.polynomial 18, [81, 9, 43], ⟨235, true, (97477/250000)⟩⟩, ⟨.polynomial 20, [18, 54], ⟨78, true, (74259/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [57, 45, 29, 88, 84, 12, 63], ⟨169, true, (5103/50000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 3,4, false⟩, [57, 75, 32, 89, 5, 78], ⟨346, true, (56471/500000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 5,8, true⟩, [58, 76, 33, 90, 25, 16, 66], ⟨568, true, (4547/31250)⟩⟩]
def state7 : List Endpoint := [⟨568, true, (4547/31250)⟩, ⟨346, true, (56471/500000)⟩, ⟨169, true, (5103/50000)⟩, ⟨78, true, (74259/500000)⟩, ⟨235, true, (97477/250000)⟩, ⟨59, true, (9679/31250)⟩, ⟨38, true, (145143/500000)⟩, ⟨34, true, (72819/200000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.barycentric ⟨(0,4,1), 7, 5,9, false⟩, [57, 71, 27, 12, 5, 72, 66], ⟨579, true, (119767/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 4,6, true⟩, [56, 0, 9, 89, 34, 40, 21], ⟨467, true, (164173/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 0,1, true⟩, [55, 50, 16, 88, 98, 25, 23], ⟨16, true, (169823/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,8), 6, 0,4, true⟩, [55, 78, 86, 89, 101, 10, 19], ⟨46, true, (86331/500000)⟩⟩, ⟨.barycentric ⟨(2,3,8), 6, 0,5, true⟩, [56, 79, 87, 90, 101, 96, 30], ⟨56, true, (265471/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,8), 6, 0,7, true⟩, [57, 80, 88, 91, 33, 27, 8], ⟨67, true, (81141/500000)⟩⟩, ⟨.barycentric ⟨(2,3,8), 6, 5,7, false⟩, [58, 81, 89, 92, 17, 16, 70], ⟨567, true, (22239/200000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [45, 20, 5, 78, 79, 73, 26], ⟨579, true, (121511/1000000)⟩⟩]
def state8 : List Endpoint := [⟨579, true, (121511/1000000)⟩, ⟨567, true, (22239/200000)⟩, ⟨67, true, (81141/500000)⟩, ⟨56, true, (265471/1000000)⟩, ⟨46, true, (86331/500000)⟩, ⟨16, true, (169823/1000000)⟩, ⟨467, true, (164173/1000000)⟩, ⟨579, true, (119767/1000000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def kept9 : List Endpoint := [⟨579, true, (121511/1000000)⟩, ⟨567, true, (22239/200000)⟩, ⟨67, true, (81141/500000)⟩, ⟨56, true, (265471/1000000)⟩, ⟨46, true, (86331/500000)⟩, ⟨16, true, (169823/1000000)⟩, ⟨467, true, (164173/1000000)⟩, ⟨568, true, (4547/31250)⟩, ⟨346, true, (56471/500000)⟩, ⟨169, true, (5103/50000)⟩, ⟨235, true, (97477/250000)⟩, ⟨38, true, (145143/500000)⟩, ⟨257, true, (97229/1000000)⟩, ⟨15, true, (79203/250000)⟩, ⟨58, true, (245491/1000000)⟩, ⟨27, true, (52207/500000)⟩, ⟨156, false, (722479/1000000)⟩, ⟨146, false, (735583/1000000)⟩, ⟨456, true, (65287/500000)⟩, ⟨569, false, (131451/200000)⟩, ⟨356, true, (149273/1000000)⟩, ⟨358, false, (470329/1000000)⟩, ⟨345, false, (470329/1000000)⟩, ⟨238, false, (5983173/13805000)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨38, false, (141208199/251000000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (3397296138403/13805000000000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (109791801/251000000)⟩, ⟨345, true, (31/251)⟩, ⟨279, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨238, true, (279/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨45, true, (10941370051/63001000000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (10941370051/63001000000)⟩, ⟨24, true, (556731883/3465055000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked9 : references state8 [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 12, 14, 19, 29, 34, 36, 45, 46, 47, 50, 56, 57, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 72, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 93, 94, 95, 96, 98, 99, 100, 103, 104, 105, 106, 107] = some kept9 := by decide +kernel

def steps9 : List Step := [⟨.barycentric ⟨(5,9,6), 7, 0,1, true⟩, [19, 32, 0, 1, 13, 5, 55], ⟨17, true, (138871/1000000)⟩⟩, ⟨.polynomial 22, [11, 24], ⟨258, true, (226521/1000000)⟩⟩, ⟨.polynomial 23, [60, 6, 10], ⟨34, true, (94651/250000)⟩⟩, ⟨.polynomial 24, [61, 8, 49], ⟨13, true, (355823/1000000)⟩⟩, ⟨.polynomial 25, [62, 6, 49], ⟨37, true, (174141/500000)⟩⟩, ⟨.polynomial 26, [61, 4, 42], ⟨15, true, (324871/1000000)⟩⟩, ⟨.polynomial 27, [12, 44, 38], ⟨469, true, (350173/1000000)⟩⟩, ⟨.polynomial 28, [8, 7, 39], ⟨569, true, (162853/500000)⟩⟩]
def state9 : List Endpoint := [⟨569, true, (162853/500000)⟩, ⟨469, true, (350173/1000000)⟩, ⟨15, true, (324871/1000000)⟩, ⟨37, true, (174141/500000)⟩, ⟨13, true, (355823/1000000)⟩, ⟨34, true, (94651/250000)⟩, ⟨258, true, (226521/1000000)⟩, ⟨17, true, (138871/1000000)⟩] ++ kept9
theorem checked9 : replayWithCorners facts clauses kept9 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.polynomial 38, [4, 22, 19, 2, 39], ⟨18, true, (207253/1000000)⟩⟩, ⟨.polynomial 2, [6, 55, 67, 58, 39], ⟨346, true, (57493/500000)⟩⟩, ⟨.polynomial 29, [20, 58, 63, 60, 35], ⟨358, true, (6697/62500)⟩⟩, ⟨.polynomial 30, [8, 53, 68, 59, 33], ⟨48, true, (109203/1000000)⟩⟩, ⟨.polynomial 5, [8, 47, 67, 59, 39], ⟨139, true, (15597/125000)⟩⟩, ⟨.polynomial 31, [20, 77, 65, 72, 11, 71, 42], ⟨256, true, (74529/500000)⟩⟩, ⟨.polynomial 32, [46, 8, 47, 17, 23, 70, 40], ⟨167, true, (97567/1000000)⟩⟩, ⟨.polynomial 14, [74, 55, 71, 64, 10, 58, 43], ⟨357, true, (22071/125000)⟩⟩]
def state10 : List Endpoint := [⟨357, true, (22071/125000)⟩, ⟨167, true, (97567/1000000)⟩, ⟨256, true, (74529/500000)⟩, ⟨139, true, (15597/125000)⟩, ⟨48, true, (109203/1000000)⟩, ⟨358, true, (6697/62500)⟩, ⟨346, true, (57493/500000)⟩, ⟨18, true, (207253/1000000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.polynomial 34, [80, 23, 75, 68, 78, 60, 40], ⟨68, true, (104839/1000000)⟩⟩, ⟨.polynomial 35, [11, 49, 22, 17, 20, 50, 33], ⟨79, true, (13069/125000)⟩⟩, ⟨.polynomial 15, [76, 22, 8], ⟨34, true, (47581/125000)⟩⟩, ⟨.polynomial 36, [77, 2, 63], ⟨38, true, (290839/1000000)⟩⟩, ⟨.polynomial 18, [74, 6, 40], ⟨235, true, (391331/1000000)⟩⟩, ⟨.polynomial 20, [16, 50], ⟨78, true, (156749/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [53, 42, 25, 80, 77, 9, 57], ⟨169, true, (3207/31250)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 3,4, false⟩, [53, 69, 28, 81, 4, 72], ⟨346, true, (57637/500000)⟩⟩]
def state11 : List Endpoint := [⟨346, true, (57637/500000)⟩, ⟨169, true, (3207/31250)⟩, ⟨78, true, (156749/1000000)⟩, ⟨235, true, (391331/1000000)⟩, ⟨38, true, (290839/1000000)⟩, ⟨34, true, (47581/125000)⟩, ⟨79, true, (13069/125000)⟩, ⟨68, true, (104839/1000000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.barycentric ⟨(0,3,1), 6, 5,8, true⟩, [54, 70, 29, 82, 38, 13, 60], ⟨568, true, (146223/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 4,6, true⟩, [51, 25, 7, 81, 29, 43, 18], ⟨467, true, (84633/500000)⟩⟩, ⟨.barycentric ⟨(2,3,8), 6, 0,4, true⟩, [49, 70, 78, 80, 89, 7, 14], ⟨46, true, (178493/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,8), 6, 0,1, true⟩, [50, 71, 79, 81, 88, 23, 18], ⟨16, true, (21739/125000)⟩⟩, ⟨.barycentric ⟨(2,3,8), 6, 0,7, true⟩, [51, 72, 80, 82, 43, 23, 6], ⟨67, true, (167973/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,8), 6, 5,7, false⟩, [52, 73, 81, 83, 41, 13, 63], ⟨567, true, (111839/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [47, 15, 4, 70, 71, 65, 22], ⟨579, true, (122421/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,6), 7, 0,1, true⟩, [50, 63, 0, 1, 25, 3, 86], ⟨17, true, (140879/1000000)⟩⟩]
def state12 : List Endpoint := [⟨17, true, (140879/1000000)⟩, ⟨579, true, (122421/1000000)⟩, ⟨567, true, (111839/1000000)⟩, ⟨67, true, (167973/1000000)⟩, ⟨16, true, (21739/125000)⟩, ⟨46, true, (178493/1000000)⟩, ⟨467, true, (84633/500000)⟩, ⟨568, true, (146223/1000000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def kept13 : List Endpoint := [⟨17, true, (140879/1000000)⟩, ⟨579, true, (122421/1000000)⟩, ⟨567, true, (111839/1000000)⟩, ⟨67, true, (167973/1000000)⟩, ⟨16, true, (21739/125000)⟩, ⟨46, true, (178493/1000000)⟩, ⟨467, true, (84633/500000)⟩, ⟨568, true, (146223/1000000)⟩, ⟨346, true, (57637/500000)⟩, ⟨169, true, (3207/31250)⟩, ⟨235, true, (391331/1000000)⟩, ⟨38, true, (290839/1000000)⟩, ⟨56, true, (265471/1000000)⟩, ⟨257, true, (97229/1000000)⟩, ⟨58, true, (245491/1000000)⟩, ⟨27, true, (52207/500000)⟩, ⟨156, false, (722479/1000000)⟩, ⟨146, false, (735583/1000000)⟩, ⟨456, true, (65287/500000)⟩, ⟨569, false, (131451/200000)⟩, ⟨356, true, (149273/1000000)⟩, ⟨358, false, (470329/1000000)⟩, ⟨345, false, (470329/1000000)⟩, ⟨238, false, (5983173/13805000)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨38, false, (141208199/251000000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (3397296138403/13805000000000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (109791801/251000000)⟩, ⟨345, true, (31/251)⟩, ⟨279, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨238, true, (279/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨45, true, (10941370051/63001000000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (10941370051/63001000000)⟩, ⟨24, true, (556731883/3465055000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked13 : references state12 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 35, 44, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96] = some kept13 := by decide +kernel

def steps13 : List Step := [⟨.polynomial 22, [10, 23], ⟨258, true, (56837/250000)⟩⟩, ⟨.polynomial 23, [59, 6, 9], ⟨34, true, (386767/1000000)⟩⟩, ⟨.polynomial 24, [60, 6, 48], ⟨13, true, (44989/125000)⟩⟩, ⟨.polynomial 25, [61, 6, 48], ⟨37, true, (353973/1000000)⟩⟩, ⟨.polynomial 26, [60, 4, 41], ⟨15, true, (326879/1000000)⟩⟩, ⟨.polynomial 27, [11, 43, 37], ⟨469, true, (177633/500000)⟩⟩, ⟨.polynomial 28, [8, 7, 38], ⟨569, true, (16363/50000)⟩⟩, ⟨.polynomial 38, [4, 21, 18, 2, 38], ⟨18, true, (20927/100000)⟩⟩]
def state13 : List Endpoint := [⟨18, true, (20927/100000)⟩, ⟨569, true, (16363/50000)⟩, ⟨469, true, (177633/500000)⟩, ⟨15, true, (326879/1000000)⟩, ⟨37, true, (353973/1000000)⟩, ⟨13, true, (44989/125000)⟩, ⟨34, true, (386767/1000000)⟩, ⟨258, true, (56837/250000)⟩] ++ kept13
theorem checked13 : replayWithCorners facts clauses kept13 steps13 = some state13 := by
  decide +kernel

def steps14 : List Step := [⟨.polynomial 2, [6, 54, 66, 57, 38], ⟨346, true, (14517/125000)⟩⟩, ⟨.polynomial 29, [19, 57, 62, 59, 34], ⟨358, true, (107353/1000000)⟩⟩, ⟨.polynomial 30, [8, 52, 67, 58, 32], ⟨48, true, (110817/1000000)⟩⟩, ⟨.polynomial 5, [8, 46, 66, 58, 38], ⟨139, true, (15669/125000)⟩⟩, ⟨.polynomial 31, [19, 76, 64, 71, 11, 70, 41], ⟨256, true, (74657/500000)⟩⟩, ⟨.polynomial 32, [45, 8, 46, 25, 22, 69, 39], ⟨167, true, (97929/1000000)⟩⟩, ⟨.polynomial 14, [73, 54, 70, 63, 10, 57, 42], ⟨357, true, (88751/500000)⟩⟩, ⟨.polynomial 34, [79, 22, 74, 67, 77, 59, 39], ⟨68, true, (104927/1000000)⟩⟩]
def state14 : List Endpoint := [⟨68, true, (104927/1000000)⟩, ⟨357, true, (88751/500000)⟩, ⟨167, true, (97929/1000000)⟩, ⟨256, true, (74657/500000)⟩, ⟨139, true, (15669/125000)⟩, ⟨48, true, (110817/1000000)⟩, ⟨358, true, (107353/1000000)⟩, ⟨346, true, (14517/125000)⟩] ++ state13
theorem checked14 : replayWithCorners facts clauses state13 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.polynomial 35, [11, 48, 20, 17, 28, 49, 32], ⟨79, true, (105717/1000000)⟩⟩, ⟨.polynomial 15, [75, 22, 8], ⟨34, true, (387629/1000000)⟩⟩, ⟨.polynomial 36, [76, 2, 62], ⟨38, true, (290927/1000000)⟩⟩, ⟨.polynomial 18, [73, 6, 39], ⟨235, true, (391587/1000000)⟩⟩, ⟨.polynomial 20, [16, 49], ⟨78, true, (159311/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [52, 41, 33, 79, 76, 9, 56], ⟨169, true, (51399/500000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 3,4, false⟩, [52, 68, 26, 80, 4, 71], ⟨346, true, (58129/500000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 5,8, true⟩, [53, 69, 27, 81, 37, 13, 59], ⟨568, true, (2287/15625)⟩⟩]
def state15 : List Endpoint := [⟨568, true, (2287/15625)⟩, ⟨346, true, (58129/500000)⟩, ⟨169, true, (51399/500000)⟩, ⟨78, true, (159311/1000000)⟩, ⟨235, true, (391587/1000000)⟩, ⟨38, true, (290927/1000000)⟩, ⟨34, true, (387629/1000000)⟩, ⟨79, true, (105717/1000000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.barycentric ⟨(0,5,9), 7, 4,6, true⟩, [50, 25, 7, 80, 29, 42, 18], ⟨467, true, (42781/250000)⟩⟩, ⟨.barycentric ⟨(2,3,8), 6, 0,4, true⟩, [48, 69, 77, 79, 88, 7, 14], ⟨46, true, (11307/62500)⟩⟩, ⟨.barycentric ⟨(2,3,8), 6, 0,1, true⟩, [49, 70, 78, 80, 87, 23, 18], ⟨16, true, (87611/500000)⟩⟩, ⟨.barycentric ⟨(2,3,8), 6, 0,7, true⟩, [50, 71, 79, 81, 42, 23, 6], ⟨67, true, (169743/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,8), 6, 5,7, false⟩, [51, 72, 80, 82, 41, 13, 62], ⟨567, true, (112039/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [46, 15, 4, 69, 70, 64, 22], ⟨579, true, (122617/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,6), 7, 0,1, true⟩, [49, 62, 0, 1, 25, 3, 85], ⟨17, true, (17679/125000)⟩⟩, ⟨.polynomial 22, [11, 54], ⟨258, true, (227497/1000000)⟩⟩]
def state16 : List Endpoint := [⟨258, true, (227497/1000000)⟩, ⟨17, true, (17679/125000)⟩, ⟨579, true, (122617/1000000)⟩, ⟨567, true, (112039/1000000)⟩, ⟨67, true, (169743/1000000)⟩, ⟨16, true, (87611/500000)⟩, ⟨46, true, (11307/62500)⟩, ⟨467, true, (42781/250000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.polynomial 23, [90, 6, 9], ⟨34, true, (39017/100000)⟩⟩, ⟨.polynomial 24, [91, 6, 79], ⟨13, true, (180611/500000)⟩⟩, ⟨.polynomial 25, [92, 6, 79], ⟨37, true, (355743/1000000)⟩⟩, ⟨.polynomial 26, [91, 4, 72], ⟨15, true, (40929/125000)⟩⟩, ⟨.polynomial 27, [11, 74, 68], ⟨469, true, (89281/250000)⟩⟩, ⟨.polynomial 28, [8, 7, 69], ⟨569, true, (40957/125000)⟩⟩, ⟨.polynomial 38, [4, 52, 19, 2, 69], ⟨18, true, (209853/1000000)⟩⟩, ⟨.polynomial 2, [6, 85, 97, 88, 69], ⟨346, true, (14577/125000)⟩⟩]
def state17 : List Endpoint := [⟨346, true, (14577/125000)⟩, ⟨18, true, (209853/1000000)⟩, ⟨569, true, (40957/125000)⟩, ⟨469, true, (89281/250000)⟩, ⟨15, true, (40929/125000)⟩, ⟨37, true, (355743/1000000)⟩, ⟨13, true, (180611/500000)⟩, ⟨34, true, (39017/100000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def kept18 : List Endpoint := [⟨346, true, (14577/125000)⟩, ⟨18, true, (209853/1000000)⟩, ⟨569, true, (40957/125000)⟩, ⟨469, true, (89281/250000)⟩, ⟨15, true, (40929/125000)⟩, ⟨37, true, (355743/1000000)⟩, ⟨13, true, (180611/500000)⟩, ⟨34, true, (39017/100000)⟩, ⟨258, true, (227497/1000000)⟩, ⟨579, true, (122617/1000000)⟩, ⟨16, true, (87611/500000)⟩, ⟨46, true, (11307/62500)⟩, ⟨568, true, (2287/15625)⟩, ⟨169, true, (51399/500000)⟩, ⟨235, true, (391587/1000000)⟩, ⟨56, true, (265471/1000000)⟩, ⟨257, true, (97229/1000000)⟩, ⟨58, true, (245491/1000000)⟩, ⟨27, true, (52207/500000)⟩, ⟨156, false, (722479/1000000)⟩, ⟨146, false, (735583/1000000)⟩, ⟨456, true, (65287/500000)⟩, ⟨569, false, (131451/200000)⟩, ⟨356, true, (149273/1000000)⟩, ⟨358, false, (470329/1000000)⟩, ⟨345, false, (470329/1000000)⟩, ⟨238, false, (5983173/13805000)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨38, false, (141208199/251000000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (3397296138403/13805000000000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (109791801/251000000)⟩, ⟨345, true, (31/251)⟩, ⟨279, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨238, true, (279/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨45, true, (10941370051/63001000000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (10941370051/63001000000)⟩, ⟨24, true, (556731883/3465055000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked18 : references state17 [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 13, 14, 16, 18, 20, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104] = some kept18 := by decide +kernel

def steps18 : List Step := [⟨.polynomial 29, [14, 51, 56, 53, 28], ⟨358, true, (107389/1000000)⟩⟩, ⟨.polynomial 30, [8, 46, 61, 52, 26], ⟨48, true, (11149/100000)⟩⟩, ⟨.polynomial 5, [8, 40, 60, 52, 32], ⟨139, true, (3923/31250)⟩⟩, ⟨.polynomial 31, [15, 70, 58, 65, 11, 64, 35], ⟨256, true, (74681/500000)⟩⟩, ⟨.polynomial 32, [39, 8, 40, 19, 17, 63, 33], ⟨167, true, (6127/62500)⟩⟩, ⟨.polynomial 14, [67, 48, 64, 57, 10, 51, 36], ⟨357, true, (2778/15625)⟩⟩, ⟨.polynomial 34, [73, 18, 68, 61, 71, 53, 33], ⟨68, true, (20989/200000)⟩⟩, ⟨.polynomial 35, [11, 42, 17, 16, 22, 43, 26], ⟨79, true, (53029/500000)⟩⟩]
def state18 : List Endpoint := [⟨79, true, (53029/500000)⟩, ⟨68, true, (20989/200000)⟩, ⟨357, true, (2778/15625)⟩, ⟨167, true, (6127/62500)⟩, ⟨256, true, (74681/500000)⟩, ⟨139, true, (3923/31250)⟩, ⟨48, true, (11149/100000)⟩, ⟨358, true, (107389/1000000)⟩] ++ kept18
theorem checked18 : replayWithCorners facts clauses kept18 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.polynomial 15, [69, 19, 8], ⟨34, true, (6102/15625)⟩⟩, ⟨.polynomial 36, [70, 2, 56], ⟨38, true, (58189/200000)⟩⟩, ⟨.polynomial 18, [67, 6, 33], ⟨235, true, (78327/200000)⟩⟩, ⟨.polynomial 20, [16, 43], ⟨78, true, (160107/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [46, 35, 27, 73, 70, 9, 50], ⟨169, true, (51427/500000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 3,4, false⟩, [46, 62, 23, 74, 4, 65], ⟨346, true, (58333/500000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 5,8, true⟩, [47, 63, 24, 75, 31, 13, 53], ⟨568, true, (146393/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 4,6, true⟩, [44, 24, 7, 74, 26, 36, 18], ⟨467, true, (171849/1000000)⟩⟩]
def state19 : List Endpoint := [⟨467, true, (171849/1000000)⟩, ⟨568, true, (146393/1000000)⟩, ⟨346, true, (58333/500000)⟩, ⟨169, true, (51427/500000)⟩, ⟨78, true, (160107/1000000)⟩, ⟨235, true, (78327/200000)⟩, ⟨38, true, (58189/200000)⟩, ⟨34, true, (6102/15625)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.barycentric ⟨(2,3,8), 6, 0,4, true⟩, [42, 63, 71, 73, 82, 7, 14], ⟨46, true, (90959/500000)⟩⟩, ⟨.barycentric ⟨(2,3,8), 6, 0,1, true⟩, [43, 64, 72, 74, 81, 23, 18], ⟨16, true, (175629/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,8), 6, 0,7, true⟩, [44, 65, 73, 75, 36, 23, 6], ⟨67, true, (85147/500000)⟩⟩, ⟨.barycentric ⟨(2,3,8), 6, 5,7, false⟩, [45, 66, 74, 76, 35, 13, 56], ⟨567, true, (56051/500000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [40, 15, 4, 63, 64, 58, 22], ⟨579, true, (122667/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,6), 7, 0,1, true⟩, [43, 56, 0, 1, 25, 3, 79], ⟨17, true, (141593/1000000)⟩⟩, ⟨.polynomial 22, [11, 48], ⟨258, true, (9101/40000)⟩⟩, ⟨.polynomial 23, [84, 6, 9], ⟨34, true, (12237/31250)⟩⟩]
def state20 : List Endpoint := [⟨34, true, (12237/31250)⟩, ⟨258, true, (9101/40000)⟩, ⟨17, true, (141593/1000000)⟩, ⟨579, true, (122667/1000000)⟩, ⟨567, true, (56051/500000)⟩, ⟨67, true, (85147/500000)⟩, ⟨16, true, (175629/1000000)⟩, ⟨46, true, (90959/500000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.polynomial 24, [85, 6, 73], ⟨13, true, (361629/1000000)⟩⟩, ⟨.polynomial 25, [86, 6, 73], ⟨37, true, (178147/500000)⟩⟩, ⟨.polynomial 26, [85, 4, 66], ⟨15, true, (327593/1000000)⟩⟩, ⟨.polynomial 27, [11, 68, 62], ⟨469, true, (357849/1000000)⟩⟩, ⟨.polynomial 28, [8, 7, 63], ⟨569, true, (327769/1000000)⟩⟩, ⟨.polynomial 38, [4, 46, 19, 2, 63], ⟨18, true, (210027/1000000)⟩⟩, ⟨.polynomial 2, [6, 79, 91, 82, 63], ⟨346, true, (23363/200000)⟩⟩, ⟨.polynomial 29, [20, 82, 87, 84, 59], ⟨358, true, (21479/200000)⟩⟩]
def state21 : List Endpoint := [⟨358, true, (21479/200000)⟩, ⟨346, true, (23363/200000)⟩, ⟨18, true, (210027/1000000)⟩, ⟨569, true, (327769/1000000)⟩, ⟨469, true, (357849/1000000)⟩, ⟨15, true, (327593/1000000)⟩, ⟨37, true, (178147/500000)⟩, ⟨13, true, (361629/1000000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def kept22 : List Endpoint := [⟨358, true, (21479/200000)⟩, ⟨346, true, (23363/200000)⟩, ⟨18, true, (210027/1000000)⟩, ⟨569, true, (327769/1000000)⟩, ⟨469, true, (357849/1000000)⟩, ⟨15, true, (327593/1000000)⟩, ⟨37, true, (178147/500000)⟩, ⟨13, true, (361629/1000000)⟩, ⟨34, true, (12237/31250)⟩, ⟨258, true, (9101/40000)⟩, ⟨579, true, (122667/1000000)⟩, ⟨16, true, (175629/1000000)⟩, ⟨46, true, (90959/500000)⟩, ⟨568, true, (146393/1000000)⟩, ⟨169, true, (51427/500000)⟩, ⟨56, true, (265471/1000000)⟩, ⟨257, true, (97229/1000000)⟩, ⟨58, true, (245491/1000000)⟩, ⟨27, true, (52207/500000)⟩, ⟨156, false, (722479/1000000)⟩, ⟨146, false, (735583/1000000)⟩, ⟨456, true, (65287/500000)⟩, ⟨569, false, (131451/200000)⟩, ⟨356, true, (149273/1000000)⟩, ⟨358, false, (470329/1000000)⟩, ⟨345, false, (470329/1000000)⟩, ⟨238, false, (5983173/13805000)⟩, ⟨235, false, (189/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨38, false, (141208199/251000000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (3397296138403/13805000000000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (109791801/251000000)⟩, ⟨279, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨238, true, (279/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨45, true, (10941370051/63001000000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (10941370051/63001000000)⟩, ⟨24, true, (556731883/3465055000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked22 : references state21 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 14, 15, 17, 19, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99] = some kept22 := by decide +kernel

def steps22 : List Step := [⟨.polynomial 30, [8, 44, 58, 50, 25], ⟨48, true, (111769/1000000)⟩⟩, ⟨.polynomial 5, [8, 38, 57, 50, 30], ⟨139, true, (62797/500000)⟩⟩, ⟨.polynomial 31, [15, 67, 55, 62, 11, 61, 33], ⟨256, true, (149371/1000000)⟩⟩, ⟨.polynomial 32, [37, 8, 38, 18, 17, 60, 31], ⟨167, true, (49031/500000)⟩⟩, ⟨.polynomial 14, [64, 46, 61, 55, 10, 49, 34], ⟨357, true, (88941/500000)⟩⟩, ⟨.polynomial 34, [70, 18, 65, 58, 68, 51, 32], ⟨68, true, (26237/250000)⟩⟩, ⟨.polynomial 35, [11, 40, 17, 16, 21, 41, 25], ⟨79, true, (1327/12500)⟩⟩, ⟨.polynomial 15, [66, 19, 8], ⟨34, true, (391733/1000000)⟩⟩]
def state22 : List Endpoint := [⟨34, true, (391733/1000000)⟩, ⟨79, true, (1327/12500)⟩, ⟨68, true, (26237/250000)⟩, ⟨357, true, (88941/500000)⟩, ⟨167, true, (49031/500000)⟩, ⟨256, true, (149371/1000000)⟩, ⟨139, true, (62797/500000)⟩, ⟨48, true, (111769/1000000)⟩] ++ kept22
theorem checked22 : replayWithCorners facts clauses kept22 steps22 = some state22 := by
  decide +kernel

def steps23 : List Step := [⟨.polynomial 36, [67, 2, 54], ⟨38, true, (72737/250000)⟩⟩, ⟨.polynomial 18, [64, 6, 32], ⟨235, true, (97911/250000)⟩⟩, ⟨.polynomial 20, [16, 41], ⟨78, true, (32071/200000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [44, 34, 26, 70, 67, 9, 48], ⟨169, true, (12859/125000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 3,4, false⟩, [44, 60, 23, 71, 4, 63], ⟨346, true, (29209/250000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 5,8, true⟩, [45, 61, 24, 72, 30, 13, 51], ⟨568, true, (73199/500000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 4,6, true⟩, [42, 24, 7, 71, 26, 35, 18], ⟨467, true, (86071/500000)⟩⟩, ⟨.barycentric ⟨(2,3,8), 6, 0,4, true⟩, [41, 61, 68, 70, 79, 7, 14], ⟨46, true, (2849/15625)⟩⟩]
def state23 : List Endpoint := [⟨46, true, (2849/15625)⟩, ⟨467, true, (86071/500000)⟩, ⟨568, true, (73199/500000)⟩, ⟨346, true, (29209/250000)⟩, ⟨169, true, (12859/125000)⟩, ⟨78, true, (32071/200000)⟩, ⟨235, true, (97911/250000)⟩, ⟨38, true, (72737/250000)⟩] ++ state22
theorem checked23 : replayWithCorners facts clauses state22 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.barycentric ⟨(2,3,8), 6, 0,1, true⟩, [42, 62, 69, 71, 78, 23, 18], ⟨16, true, (175753/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,8), 6, 0,7, true⟩, [43, 63, 70, 72, 35, 23, 6], ⟨67, true, (85233/500000)⟩⟩, ⟨.barycentric ⟨(2,3,8), 6, 5,7, false⟩, [44, 64, 71, 73, 34, 13, 54], ⟨567, true, (112121/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [39, 15, 4, 61, 62, 56, 22], ⟨579, true, (122681/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,6), 7, 0,1, true⟩, [42, 54, 0, 1, 25, 3, 76], ⟨17, true, (3541/25000)⟩⟩, ⟨.polynomial 22, [11, 47], ⟨258, true, (22753/100000)⟩⟩, ⟨.polynomial 23, [81, 6, 9], ⟨34, true, (98043/250000)⟩⟩, ⟨.polynomial 24, [82, 6, 71], ⟨13, true, (361753/1000000)⟩⟩]
def state24 : List Endpoint := [⟨13, true, (361753/1000000)⟩, ⟨34, true, (98043/250000)⟩, ⟨258, true, (22753/100000)⟩, ⟨17, true, (3541/25000)⟩, ⟨579, true, (122681/1000000)⟩, ⟨567, true, (112121/1000000)⟩, ⟨67, true, (85233/500000)⟩, ⟨16, true, (175753/1000000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.polynomial 25, [83, 6, 71], ⟨37, true, (178233/500000)⟩⟩, ⟨.polynomial 26, [82, 4, 64], ⟨15, true, (8191/25000)⟩⟩, ⟨.polynomial 27, [11, 66, 60], ⟨469, true, (179071/500000)⟩⟩, ⟨.polynomial 28, [8, 7, 61], ⟨569, true, (163901/500000)⟩⟩, ⟨.polynomial 38, [4, 45, 19, 2, 61], ⟨18, true, (210079/1000000)⟩⟩, ⟨.polynomial 2, [6, 77, 88, 80, 61], ⟨346, true, (58449/500000)⟩⟩, ⟨.polynomial 30, [7, 74, 88, 80, 55], ⟨48, true, (55943/500000)⟩⟩, ⟨.polynomial 5, [7, 68, 87, 80, 60], ⟨139, true, (125611/1000000)⟩⟩]
def state25 : List Endpoint := [⟨139, true, (125611/1000000)⟩, ⟨48, true, (55943/500000)⟩, ⟨346, true, (58449/500000)⟩, ⟨18, true, (210079/1000000)⟩, ⟨569, true, (163901/500000)⟩, ⟨469, true, (179071/500000)⟩, ⟨15, true, (8191/25000)⟩, ⟨37, true, (178233/500000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def kept26 : List Endpoint := [⟨139, true, (125611/1000000)⟩, ⟨48, true, (55943/500000)⟩, ⟨346, true, (58449/500000)⟩, ⟨18, true, (210079/1000000)⟩, ⟨569, true, (163901/500000)⟩, ⟨469, true, (179071/500000)⟩, ⟨15, true, (8191/25000)⟩, ⟨37, true, (178233/500000)⟩, ⟨13, true, (361753/1000000)⟩, ⟨258, true, (22753/100000)⟩, ⟨579, true, (122681/1000000)⟩, ⟨16, true, (175753/1000000)⟩, ⟨46, true, (2849/15625)⟩, ⟨568, true, (73199/500000)⟩, ⟨169, true, (12859/125000)⟩, ⟨56, true, (265471/1000000)⟩, ⟨257, true, (97229/1000000)⟩, ⟨58, true, (245491/1000000)⟩, ⟨27, true, (52207/500000)⟩, ⟨156, false, (722479/1000000)⟩, ⟨146, false, (735583/1000000)⟩, ⟨456, true, (65287/500000)⟩, ⟨569, false, (131451/200000)⟩, ⟨356, true, (149273/1000000)⟩, ⟨358, false, (470329/1000000)⟩, ⟨345, false, (470329/1000000)⟩, ⟨238, false, (5983173/13805000)⟩, ⟨235, false, (189/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨38, false, (141208199/251000000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (109791801/251000000)⟩, ⟨279, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨238, true, (279/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨45, true, (10941370051/63001000000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (10941370051/63001000000)⟩, ⟨24, true, (556731883/3465055000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked26 : references state25 [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 12, 15, 16, 18, 20, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97] = some kept26 := by decide +kernel

def steps26 : List Step := [⟨.polynomial 39, [53, 43, 9, 49, 24], ⟨248, true, (50079/500000)⟩⟩, ⟨.polynomial 31, [14, 65, 53, 60, 10, 59, 32], ⟨256, true, (149373/1000000)⟩⟩, ⟨.polynomial 32, [36, 8, 37, 17, 16, 58, 30], ⟨167, true, (98071/1000000)⟩⟩, ⟨.polynomial 14, [62, 44, 59, 53, 10, 47, 33], ⟨357, true, (177911/1000000)⟩⟩, ⟨.polynomial 34, [68, 17, 63, 56, 66, 49, 31], ⟨68, true, (104949/1000000)⟩⟩, ⟨.polynomial 35, [11, 39, 16, 15, 20, 40, 24], ⟨79, true, (106191/1000000)⟩⟩, ⟨.polynomial 15, [64, 18, 8], ⟨34, true, (196117/500000)⟩⟩, ⟨.polynomial 36, [65, 2, 52], ⟨38, true, (290949/1000000)⟩⟩]
def state26 : List Endpoint := [⟨38, true, (290949/1000000)⟩, ⟨34, true, (196117/500000)⟩, ⟨79, true, (106191/1000000)⟩, ⟨68, true, (104949/1000000)⟩, ⟨357, true, (177911/1000000)⟩, ⟨167, true, (98071/1000000)⟩, ⟨256, true, (149373/1000000)⟩, ⟨248, true, (50079/500000)⟩] ++ kept26
theorem checked26 : replayWithCorners facts clauses kept26 steps26 = some state26 := by
  decide +kernel

def steps27 : List Step := [⟨.polynomial 20, [15, 39], ⟨78, true, (160433/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [42, 32, 24, 67, 64, 9, 46], ⟨169, true, (102877/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 3,4, false⟩, [42, 57, 21, 68, 3, 60], ⟨346, true, (116907/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 4,6, true⟩, [39, 21, 5, 67, 23, 32, 16], ⟨467, true, (86131/500000)⟩⟩, ⟨.barycentric ⟨(2,3,8), 6, 0,4, true⟩, [38, 57, 64, 66, 75, 5, 13], ⟨46, true, (182511/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,8), 6, 0,1, true⟩, [39, 58, 65, 67, 74, 21, 16], ⟨16, true, (175791/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,8), 6, 0,7, true⟩, [40, 59, 66, 68, 32, 21, 5], ⟨67, true, (170519/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,8), 6, 5,7, false⟩, [41, 60, 67, 69, 31, 11, 51], ⟨567, true, (112127/1000000)⟩⟩]
def state27 : List Endpoint := [⟨567, true, (112127/1000000)⟩, ⟨67, true, (170519/1000000)⟩, ⟨16, true, (175791/1000000)⟩, ⟨46, true, (182511/1000000)⟩, ⟨467, true, (86131/500000)⟩, ⟨346, true, (116907/1000000)⟩, ⟨169, true, (102877/1000000)⟩, ⟨78, true, (160433/1000000)⟩] ++ state26
theorem checked27 : replayWithCorners facts clauses state26 steps27 = some state27 := by
  decide +kernel

def steps28 : List Step := [⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [36, 13, 4, 57, 58, 53, 20], ⟨579, true, (61343/500000)⟩⟩, ⟨.barycentric ⟨(5,9,6), 7, 0,1, true⟩, [39, 51, 0, 1, 23, 3, 72], ⟨17, true, (28331/200000)⟩⟩, ⟨.polynomial 23, [76, 5, 7], ⟨34, true, (196209/500000)⟩⟩, ⟨.polynomial 24, [77, 5, 66], ⟨13, true, (361791/1000000)⟩⟩, ⟨.polynomial 25, [78, 5, 66], ⟨37, true, (356519/1000000)⟩⟩, ⟨.polynomial 26, [77, 3, 59], ⟨15, true, (65531/200000)⟩⟩, ⟨.polynomial 27, [10, 61, 56], ⟨469, true, (179131/500000)⟩⟩, ⟨.polynomial 28, [7, 6, 57], ⟨569, true, (327813/1000000)⟩⟩]
def state28 : List Endpoint := [⟨569, true, (327813/1000000)⟩, ⟨469, true, (179131/500000)⟩, ⟨15, true, (65531/200000)⟩, ⟨37, true, (356519/1000000)⟩, ⟨13, true, (361791/1000000)⟩, ⟨34, true, (196209/500000)⟩, ⟨17, true, (28331/200000)⟩, ⟨579, true, (61343/500000)⟩] ++ state27
theorem checked28 : replayWithCorners facts clauses state27 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.polynomial 38, [4, 41, 16, 2, 57], ⟨18, true, (42019/200000)⟩⟩, ⟨.polynomial 2, [6, 72, 83, 75, 57], ⟨346, true, (116933/1000000)⟩⟩, ⟨.polynomial 30, [7, 69, 83, 75, 51], ⟨48, true, (55967/500000)⟩⟩, ⟨.polynomial 32, [61, 5, 62, 42, 17, 83, 55], ⟨167, true, (49037/500000)⟩⟩, ⟨.polynomial 14, [87, 69, 84, 78, 7, 72, 58], ⟨357, true, (177919/1000000)⟩⟩, ⟨.polynomial 35, [7, 63, 15, 12, 44, 64, 48], ⟨79, true, (531/5000)⟩⟩, ⟨.polynomial 15, [88, 17, 4], ⟨34, true, (98111/250000)⟩⟩, ⟨.polynomial 20, [10, 62], ⟨78, true, (160457/1000000)⟩⟩]
def state29 : List Endpoint := [⟨78, true, (160457/1000000)⟩, ⟨34, true, (98111/250000)⟩, ⟨79, true, (531/5000)⟩, ⟨357, true, (177919/1000000)⟩, ⟨167, true, (49037/500000)⟩, ⟨48, true, (55967/500000)⟩, ⟨346, true, (116933/1000000)⟩, ⟨18, true, (42019/200000)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def kept30 : List Endpoint := [⟨78, true, (160457/1000000)⟩, ⟨34, true, (98111/250000)⟩, ⟨79, true, (531/5000)⟩, ⟨357, true, (177919/1000000)⟩, ⟨167, true, (49037/500000)⟩, ⟨48, true, (55967/500000)⟩, ⟨18, true, (42019/200000)⟩, ⟨569, true, (327813/1000000)⟩, ⟨469, true, (179131/500000)⟩, ⟨15, true, (65531/200000)⟩, ⟨37, true, (356519/1000000)⟩, ⟨13, true, (361791/1000000)⟩, ⟨579, true, (61343/500000)⟩, ⟨16, true, (175791/1000000)⟩, ⟨46, true, (182511/1000000)⟩, ⟨38, true, (290949/1000000)⟩, ⟨68, true, (104949/1000000)⟩, ⟨256, true, (149373/1000000)⟩, ⟨248, true, (50079/500000)⟩, ⟨56, true, (265471/1000000)⟩, ⟨257, true, (97229/1000000)⟩, ⟨58, true, (245491/1000000)⟩, ⟨27, true, (52207/500000)⟩, ⟨156, false, (722479/1000000)⟩, ⟨146, false, (735583/1000000)⟩, ⟨456, true, (65287/500000)⟩, ⟨569, false, (131451/200000)⟩, ⟨345, false, (470329/1000000)⟩, ⟨238, false, (5983173/13805000)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨38, false, (141208199/251000000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (109791801/251000000)⟩, ⟨279, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨238, true, (279/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨45, true, (10941370051/63001000000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (556731883/3465055000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked30 : references state29 [0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 11, 12, 15, 18, 19, 24, 27, 30, 31, 47, 48, 49, 50, 51, 52, 53, 54, 57, 58, 60, 61, 63, 64, 65, 66, 67, 68, 69, 70, 72, 73, 74, 75, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 92, 93, 95, 96] = some kept30 := by decide +kernel

def steps30 : List Step := [⟨.barycentric ⟨(0,3,1), 6, 3,4, false⟩, [32, 45, 13, 56, 1, 48], ⟨346, true, (14617/125000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 4,6, true⟩, [30, 13, 3, 55, 15, 26, 9], ⟨467, true, (21539/125000)⟩⟩, ⟨.barycentric ⟨(2,3,8), 6, 0,4, true⟩, [30, 45, 52, 54, 61, 3, 7], ⟨46, true, (182583/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,8), 6, 0,1, true⟩, [31, 46, 53, 55, 61, 14, 9], ⟨16, true, (175803/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,8), 6, 0,7, true⟩, [32, 47, 54, 56, 26, 14, 4], ⟨67, true, (21317/125000)⟩⟩, ⟨.barycentric ⟨(2,3,8), 6, 5,7, false⟩, [33, 48, 55, 57, 25, 8, 41], ⟨567, true, (112129/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [30, 10, 4, 46, 47, 43, 13], ⟨579, true, (122687/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,6), 7, 0,1, true⟩, [33, 41, 0, 1, 16, 3, 60], ⟨17, true, (141659/1000000)⟩⟩]
def state30 : List Endpoint := [⟨17, true, (141659/1000000)⟩, ⟨579, true, (122687/1000000)⟩, ⟨567, true, (112129/1000000)⟩, ⟨67, true, (21317/125000)⟩, ⟨16, true, (175803/1000000)⟩, ⟨46, true, (182583/1000000)⟩, ⟨467, true, (21539/125000)⟩, ⟨346, true, (14617/125000)⟩] ++ kept30
theorem checked30 : replayWithCorners facts clauses kept30 steps30 = some state30 := by
  decide +kernel

def steps31 : List Step := [⟨.polynomial 23, [64, 5, 7], ⟨34, true, (392519/1000000)⟩⟩, ⟨.polynomial 24, [65, 5, 54], ⟨13, true, (361803/1000000)⟩⟩, ⟨.polynomial 25, [66, 5, 54], ⟨37, true, (44567/125000)⟩⟩, ⟨.polynomial 26, [65, 3, 49], ⟨15, true, (327659/1000000)⟩⟩, ⟨.polynomial 28, [6, 5, 46], ⟨569, true, (40977/125000)⟩⟩, ⟨.polynomial 38, [3, 34, 28, 1, 46], ⟨18, true, (2101/10000)⟩⟩, ⟨.polynomial 2, [5, 59, 70, 62, 46], ⟨346, true, (116947/1000000)⟩⟩, ⟨.polynomial 30, [6, 57, 70, 62, 42], ⟨48, true, (55977/500000)⟩⟩]
def state31 : List Endpoint := [⟨48, true, (55977/500000)⟩, ⟨346, true, (116947/1000000)⟩, ⟨18, true, (2101/10000)⟩, ⟨569, true, (40977/125000)⟩, ⟨15, true, (327659/1000000)⟩, ⟨37, true, (44567/125000)⟩, ⟨13, true, (361803/1000000)⟩, ⟨34, true, (392519/1000000)⟩] ++ state30
theorem checked31 : replayWithCorners facts clauses state30 steps31 = some state31 := by
  decide +kernel

def steps32 : List Step := [⟨.polynomial 40, [62, 73, 4, 68, 6, 33, 49], ⟨126, true, (1221/8000)⟩⟩, ⟨.polynomial 15, [73, 14, 2], ⟨34, true, (39253/100000)⟩⟩, ⟨.polynomial 20, [7, 49], ⟨78, true, (10029/62500)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 3,4, false⟩, [51, 64, 15, 75, 1, 67], ⟨346, true, (116949/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,6, false⟩, [50, 58, 12, 74, 77, 37, 3], ⟨267, true, (113501/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,8), 6, 0,4, true⟩, [49, 64, 71, 73, 80, 3, 5], ⟨46, true, (182613/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,8), 6, 0,1, true⟩, [50, 65, 72, 74, 80, 12, 8], ⟨16, true, (87903/500000)⟩⟩, ⟨.barycentric ⟨(2,3,8), 6, 0,7, true⟩, [51, 66, 73, 75, 45, 12, 4], ⟨67, true, (170541/1000000)⟩⟩]
def state32 : List Endpoint := [⟨67, true, (170541/1000000)⟩, ⟨16, true, (87903/500000)⟩, ⟨46, true, (182613/1000000)⟩, ⟨267, true, (113501/1000000)⟩, ⟨346, true, (116949/1000000)⟩, ⟨78, true, (10029/62500)⟩, ⟨34, true, (39253/100000)⟩, ⟨126, true, (1221/8000)⟩] ++ state31
theorem checked32 : replayWithCorners facts clauses state31 steps32 = some state32 := by
  decide +kernel

def kept33 : List Endpoint := [⟨67, true, (170541/1000000)⟩, ⟨16, true, (87903/500000)⟩, ⟨46, true, (182613/1000000)⟩, ⟨267, true, (113501/1000000)⟩, ⟨346, true, (116949/1000000)⟩, ⟨569, true, (40977/125000)⟩, ⟨15, true, (327659/1000000)⟩, ⟨579, true, (122687/1000000)⟩, ⟨567, true, (112129/1000000)⟩, ⟨38, true, (290949/1000000)⟩, ⟨68, true, (104949/1000000)⟩, ⟨248, true, (50079/500000)⟩, ⟨56, true, (265471/1000000)⟩, ⟨156, false, (722479/1000000)⟩, ⟨569, false, (131451/200000)⟩, ⟨345, false, (470329/1000000)⟩, ⟨38, false, (141208199/251000000)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨238, true, (279/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨45, true, (10941370051/63001000000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked33 : references state32 [0, 1, 2, 3, 4, 11, 12, 17, 18, 39, 40, 42, 43, 47, 50, 51, 55, 58, 59, 61, 62, 63, 64, 66, 68, 69, 71, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 84] = some kept33 := by decide +kernel

def steps33 : List Step := [⟨.barycentric ⟨(5,9,6), 7, 0,1, true⟩, [14, 17, 7, 8, 6, 1, 31], ⟨17, true, (7083/50000)⟩⟩, ⟨.polynomial 23, [35, 3, 5], ⟨34, true, (196281/500000)⟩⟩, ⟨.polynomial 24, [36, 3, 27], ⟨13, true, (180903/500000)⟩⟩, ⟨.polynomial 25, [37, 3, 27], ⟨37, true, (356541/1000000)⟩⟩, ⟨.polynomial 26, [36, 3, 24], ⟨15, true, (16383/50000)⟩⟩, ⟨.polynomial 30, [3, 28, 38, 31, 20], ⟨48, true, (111963/1000000)⟩⟩, ⟨.polynomial 41, [4, 34, 32, 41, 0, 36, 22], ⟨246, true, (12347/125000)⟩⟩, ⟨.polynomial 35, [2, 24, 8, 14, 19, 25, 20], ⟨79, true, (26551/250000)⟩⟩]
def state33 : List Endpoint := [⟨79, true, (26551/250000)⟩, ⟨246, true, (12347/125000)⟩, ⟨48, true, (111963/1000000)⟩, ⟨15, true, (16383/50000)⟩, ⟨37, true, (356541/1000000)⟩, ⟨13, true, (180903/500000)⟩, ⟨34, true, (196281/500000)⟩, ⟨17, true, (7083/50000)⟩] ++ kept33
theorem checked33 : replayWithCorners facts clauses kept33 steps33 = some state33 := by
  decide +kernel

def steps34 : List Step := [⟨.polynomial 37, [40, 0, 15], ⟨59, true, (321891/1000000)⟩⟩]
def state34 : List Endpoint := [⟨59, true, (321891/1000000)⟩] ++ state33
theorem checked34 : replayWithCorners facts clauses state33 steps34 = some state34 := by
  decide +kernel

def factor0 : Polynomial := [(1,[2, 11]), (-1,[0, 2]), (1,[0, 10]), ((-290949/1000000),[])]
def factor1 : Polynomial := [(1,[2, 5]), (-1,[0, 2]), ((-180903/500000),[])]
def factor2 : Polynomial := [(1,[4, 13]), (-1,[0, 4]), (-1,[12]), (1,[0, 12]), ((-321891/1000000),[])]
def factor3 : Polynomial := [(1,[2, 11]), (-1,[1, 11]), ((-279/1000),[])]
def factor4 : Polynomial := [(-1,[11]), (1,[1, 11]), (1,[3, 10]), (-1,[1, 3]), ((-50079/500000),[])]
def factor5 : Polynomial := [(-1,[11]), (1,[2, 11]), (1,[3, 10]), (-1,[2, 3]), ((-93/1000),[])]
def factor6 : Polynomial := [(1,[4, 11]), (-1,[3, 4]), (-1,[11]), (-1,[10]), ((907/1000),[]), (1,[3, 10])]
def factor7 : Polynomial := [(1,[4, 13]), (1,[5, 12]), (-1,[4, 5]), (-1,[12]), ((-93/1000),[])]
def factor8 : Polynomial := [(1,[2, 7]), (-1,[1, 7]), ((-93/1000),[])]
def factor9 : Polynomial := [(-1,[6, 13]), (1,[6]), (1,[4, 13]), (1,[7, 12]), (-1,[4, 7]), (-1,[12]), ((-40977/125000),[])]
def factor10 : Polynomial := [(-1,[2, 7]), (-1,[5, 6]), (1,[2, 5]), ((-93/1000),[])]
def factor11 : Polynomial := [(1,[8, 13]), (-1,[1, 13]), (-1,[9, 12]), (1,[1, 9]), ((-93/1000),[])]
def factor12 : Polynomial := [(1,[6, 9]), (-1,[1, 9]), (-1,[7, 8]), (1,[1, 7]), ((-113501/1000000),[])]
def factor13 : Polynomial := [(1,[8, 13]), (-1,[7, 8]), (-1,[6, 13]), (-1,[9, 12]), (1,[6, 9]), (1,[7, 12]), ((-93/1000),[])]
def factor14 : Polynomial := [(-1,[9]), (-1,[5, 8]), (1,[5]), (1,[3, 8]), ((-93/1000),[])]
def factor15 : Polynomial := [(1,[4, 9]), (-1,[0, 4]), (-1,[8]), (1,[0, 8]), ((-93/1000),[])]
def factor16 : Polynomial := [(1,[2, 7]), (-1,[0, 2]), (1,[0, 6]), ((-93/1000),[])]
def factor17 : Polynomial := [(1,[6, 11]), (-1,[0, 6]), (-1,[7, 10]), (1,[0, 10]), ((-104949/1000000),[])]
def factor18 : Polynomial := [(-1,[7]), (1,[1, 7]), (1,[3, 6]), (-1,[1, 3]), ((-12347/125000),[])]
def factor19 : Polynomial := [(1,[6, 11]), (-1,[1, 11]), (-1,[7, 10]), (1,[1, 7]), ((-93/1000),[])]
def factor20 : Polynomial := [(1,[2, 9]), (-1,[0, 2]), (1,[0, 8]), ((-356541/1000000),[])]
def factor21 : Polynomial := [(1,[5]),(-1,[3])]
def factor22 : Polynomial := [(1,[2]),(-1,[4])]
def factor23 : Polynomial := [(1,[0, 2]), (-1,[0, 1]), ((-93/1000),[])]
def factor24 : Polynomial := [(1,[3]), (-1,[11]), (-1,[2, 3]), (1,[2, 11]), ((-93/1000),[])]
def factor25 : Polynomial := [(1,[3]), (-1,[11]), (-1,[3, 4]), (1,[4, 11]), ((-93/1000),[])]
def factor26 : Polynomial := [(1,[4]), (-1,[12]), (-1,[3, 4]), (1,[3, 12]), ((-93/1000),[])]
def factor27 : Polynomial := [(1,[4]), (-1,[12]), (-1,[4, 5]), (1,[5, 12]), ((-93/1000),[])]
def factor28 : Polynomial := [(1,[5, 12]), (-1,[0, 12]), ((-93/1000),[])]
def factor29 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor30 : Polynomial := [(1,[2]), (-1,[6]), ((-23343/110000),[])]
def factor31 : Polynomial := [(1,[4]),(-1,[3])]
namespace CoordinateRelation32
def rel : Relation := Relation.quad (0,5,9,1) [7] false
end CoordinateRelation32
def factor32 : Polynomial := [(1,[4, 13]), (-1,[0, 4]), (-1,[12]), (1,[5, 12]), ((-449/1000),[])]
namespace CoordinateRelation33
def terms : SignedPoly := [(1,[(2,3,1)]),(-1,[(2,3,4)])]
end CoordinateRelation33
def factor33 : Polynomial := [(1,[2, 5]), (-1,[1, 5]), (-1,[2, 3]), (1,[1, 3])]
def factor34 : Polynomial := [(-1,[0, 1]), (1,[0, 2]), ((-93/1000),[])]
def factor35 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor36 : Polynomial := [(1,[5, 12]), (-1,[0, 12]), ((-93/1000),[])]
def factor37 : Polynomial := [(1,[13]), (1,[5, 12]), (-1,[5]), (-1,[3, 12]), ((-93/1000),[])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13, factor14, factor15, factor16, factor17, factor18, factor19, factor20, factor21, factor22, factor23, factor24, factor25, factor26, factor27, factor28, factor29, factor30, factor31, factor32, factor33, factor34, factor35, factor36, factor37]
theorem coordinateFactors_hold (p : MixedPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state34, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
  · have he := hb (⟨38, true, (290949/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,8) true hs (by decide) (by decide +kernel)
    change (((290949/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,8)) at he
    rw [← hsg] at he
    unfold factor0
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨13, true, (180903/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,1) true hs (by decide) (by decide +kernel)
    change (((180903/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,1)) at he
    rw [← hsg] at he
    unfold factor1
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨59, true, (321891/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,5,9) true hs (by decide) (by decide +kernel)
    change (((321891/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,5,9)) at he
    rw [← hsg] at he
    unfold factor2
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨238, true, (279/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,8) true hs (by decide) (by decide +kernel)
    change (((279/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,8)) at he
    rw [← hsg] at he
    unfold factor3
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨248, true, (50079/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,8) false hs (by decide) (by decide +kernel)
    change (((50079/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,8)) at he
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
  · have he := hb (⟨458, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,5,8) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,5,8)) at he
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
  · have he := hb (⟨236, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,6)) at he
    rw [← hsg] at he
    unfold factor8
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨569, true, (40977/125000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,6,9) false hs (by decide) (by decide +kernel)
    change (((40977/125000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,6,9)) at he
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
  · have he := hb (⟨279, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,7,9) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,7,9)) at he
    rw [← hsg] at he
    unfold factor11
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨267, true, (113501/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,6,7) true hs (by decide) (by decide +kernel)
    change (((113501/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,6,7)) at he
    rw [← hsg] at he
    unfold factor12
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨679, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (6,7,9) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (6,7,9)) at he
    rw [← hsg] at he
    unfold factor13
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨147, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,7)) at he
    rw [← hsg] at he
    unfold factor14
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨57, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,5,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,5,7)) at he
    rw [← hsg] at he
    unfold factor15
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨36, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,6)) at he
    rw [← hsg] at he
    unfold factor16
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨68, true, (104949/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,6,8) true hs (by decide) (by decide +kernel)
    change (((104949/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,6,8)) at he
    rw [← hsg] at he
    unfold factor17
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨246, true, (12347/125000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,6) false hs (by decide) (by decide +kernel)
    change (((12347/125000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,6)) at he
    rw [← hsg] at he
    unfold factor18
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨268, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,6,8) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,6,8)) at he
    rw [← hsg] at he
    unfold factor19
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨37, true, (356541/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,7) true hs (by decide) (by decide +kernel)
    change (((356541/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,7)) at he
    rw [← hsg] at he
    unfold factor20
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.1
    unfold factor21
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.2.2
    unfold factor22
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.projected_budgets.2.t2
    unfold factor23
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t4
    unfold factor24
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t5
    unfold factor25
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t6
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
  · have he := (p.lower_separation p.lowerP).1
    unfold factor30
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical] at he ⊢
    nlinarith only [he]
  · have he := p.contact_order
    unfold factor31
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have hr := quad_cost_clause p.domain hs (0,5,9,1) [7] false (by decide +kernel)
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
  · have hr := signed_clause hs CoordinateRelation33.terms (by simpa [CoordinateRelation33.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.1) (by decide +kernel)
    have hrel := nonneg_of_index_clause (p := CoordinateRelation33.terms) hs (by decide +kernel) hr
    unfold factor33
    norm_num [CoordinateRelation33.terms,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]
  · have he := hb (⟨23, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,3) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,3)) at he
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
  · have he := hb (⟨149, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,9)) at he
    rw [← hsg] at he
    unfold factor37
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]

def terminalBox : Box := [((142591/1000000),(394993/1000000)), ((129909/1000000),(261973/1000000)), ((4333/6250),(721031/1000000)), ((150093/200000),(780627/1000000)), ((342321/500000),(72883/100000)), ((342321/500000),(844721/1000000)), ((481071/1000000),(284209/500000)), ((157327/1000000),(28399/125000)), ((9151/40000),(105653/200000)), ((240201/500000),(781129/1000000)), ((247037/250000),1), ((447257/1000000),(477419/1000000)), ((129909/1000000),(339811/1000000)), ((434227/500000),1)]

def box0 : Box := [((31/251),(463707/1000000)), ((31/251),(48971/125000)), ((76029/125000),(220/251)), ((242397/500000),(220/251)), ((529671/1000000),(220/251)), ((536293/1000000),(220/251)), ((255929/1000000),(161721/250000)), ((31/251),(514461/1000000)), ((105287/500000),(110777/200000)), ((55023/125000),(156699/200000)), ((702049/1000000),1), ((370523/1000000),(31657/55000)), ((31/251),(254623/500000)), ((702049/1000000),1)]
def cutGroup0 : List Cut := [⟨0,11,true,(26333/200000)⟩, ⟨1,0,false,(463707/1000000)⟩, ⟨1,5,true,(536293/1000000)⟩, ⟨2,12,false,(254623/500000)⟩, ⟨3,1,false,(48971/125000)⟩, ⟨3,2,true,(76029/125000)⟩, ⟨3,11,true,(370523/1000000)⟩, ⟨4,3,true,(242397/500000)⟩]
theorem cutCheck0 : refineBox coordinateFactors BoundsRpmppm.Stage1.terminalBox cutGroup0 = some box0 := by
  decide +kernel

def box1 : Box := [((31/251),(463707/1000000)), ((31/251),(48971/125000)), ((76029/125000),(204049/250000)), ((151977/250000),(220/251)), ((529671/1000000),(1691/2000)), ((536293/1000000),(871191/1000000)), ((255929/1000000),(161721/250000)), ((134259/1000000),(514461/1000000)), ((105287/500000),(110777/200000)), ((55023/125000),(156699/200000)), ((879949/1000000),1), ((370523/1000000),(31657/55000)), ((31/251),(466847/1000000)), ((357011/500000),1)]
def cutGroup1 : List Cut := [⟨5,2,false,(204049/250000)⟩, ⟨5,3,true,(151977/250000)⟩, ⟨5,10,true,(879949/1000000)⟩, ⟨6,4,false,(1691/2000)⟩, ⟨7,5,false,(871191/1000000)⟩, ⟨7,13,true,(357011/500000)⟩, ⟨8,7,true,(134259/1000000)⟩, ⟨9,12,false,(466847/1000000)⟩]
theorem cutCheck1 : refineBox coordinateFactors box0 cutGroup1 = some box1 := by
  decide +kernel

def box2 : Box := [((31/251),(463707/1000000)), ((31/251),(48971/125000)), ((76029/125000),(204049/250000)), ((151977/250000),(220/251)), ((529671/1000000),(1691/2000)), ((536293/1000000),(871191/1000000)), ((284307/1000000),(291831/500000)), ((134259/1000000),(19363/40000)), ((9151/40000),(105653/200000)), ((470661/1000000),(781129/1000000)), ((879949/1000000),1), ((370523/1000000),(31657/55000)), ((31/251),(466847/1000000)), ((357011/500000),1)]
def cutGroup2 : List Cut := [⟨10,6,false,(291831/500000)⟩, ⟨10,7,false,(19363/40000)⟩, ⟨11,8,true,(43301/200000)⟩, ⟨12,6,true,(284307/1000000)⟩, ⟨13,8,true,(9151/40000)⟩, ⟨14,9,false,(781129/1000000)⟩, ⟨15,8,false,(105653/200000)⟩, ⟨15,9,true,(470661/1000000)⟩]
theorem cutCheck2 : refineBox coordinateFactors box1 cutGroup2 = some box2 := by
  decide +kernel

def box3 : Box := [((31/251),(463707/1000000)), ((31/251),(261973/1000000)), ((76029/125000),(204049/250000)), ((151977/250000),(220/251)), ((529671/1000000),(1691/2000)), ((536293/1000000),(871191/1000000)), ((481071/1000000),(291831/500000)), ((14913/100000),(28399/125000)), ((9151/40000),(105653/200000)), ((470661/1000000),(781129/1000000)), ((879949/1000000),1), ((370523/1000000),(31657/55000)), ((31/251),(466847/1000000)), ((357011/500000),1)]
def cutGroup3 : List Cut := [⟨16,7,true,(14913/100000)⟩, ⟨17,7,false,(53007/125000)⟩, ⟨18,1,false,(181251/500000)⟩, ⟨18,6,true,(38533/100000)⟩, ⟨18,7,false,(173731/500000)⟩, ⟨19,1,false,(261973/1000000)⟩, ⟨19,6,true,(481071/1000000)⟩, ⟨19,7,false,(28399/125000)⟩]
theorem cutCheck3 : refineBox coordinateFactors box2 cutGroup3 = some box3 := by
  decide +kernel

def box4 : Box := [((134259/1000000),(463707/1000000)), ((31/251),(261973/1000000)), ((76029/125000),(780627/1000000)), ((342321/500000),(871191/1000000)), ((529671/1000000),(204049/250000)), ((151977/250000),(871191/1000000)), ((481071/1000000),(291831/500000)), ((14913/100000),(28399/125000)), ((9151/40000),(105653/200000)), ((240201/500000),(781129/1000000)), ((879949/1000000),1), ((447257/1000000),(31657/55000)), ((31/251),(466847/1000000)), ((357011/500000),1)]
def cutGroup4 : List Cut := [⟨19,11,true,(447257/1000000)⟩, ⟨20,9,true,(240201/500000)⟩, ⟨21,3,false,(871191/1000000)⟩, ⟨21,5,true,(151977/250000)⟩, ⟨22,4,false,(204049/250000)⟩, ⟨23,0,true,(134259/1000000)⟩, ⟨24,2,false,(780627/1000000)⟩, ⟨24,3,true,(342321/500000)⟩]
theorem cutCheck4 : refineBox coordinateFactors box3 cutGroup4 = some box4 := by
  decide +kernel

def box5 : Box := [((134259/1000000),(463707/1000000)), ((64207/500000),(261973/1000000)), ((4333/6250),(780627/1000000)), ((342321/500000),(780627/1000000)), ((529671/1000000),(780627/1000000)), ((151977/250000),(429237/500000)), ((481071/1000000),(284209/500000)), ((14913/100000),(28399/125000)), ((9151/40000),(105653/200000)), ((240201/500000),(781129/1000000)), ((879949/1000000),1), ((447257/1000000),(31657/55000)), ((64207/500000),(466847/1000000)), ((357011/500000),1)]
def cutGroup5 : List Cut := [⟨25,4,false,(780627/1000000)⟩, ⟨26,3,false,(429237/500000)⟩, ⟨27,5,false,(429237/500000)⟩, ⟨28,12,true,(64207/500000)⟩, ⟨29,1,true,(64207/500000)⟩, ⟨30,2,true,(4333/6250)⟩, ⟨30,6,false,(284209/500000)⟩, ⟨31,3,false,(780627/1000000)⟩]
theorem cutCheck5 : refineBox coordinateFactors box4 cutGroup5 = some box5 := by
  decide +kernel

def box6 : Box := [((142591/1000000),(394993/1000000)), ((129909/1000000),(261973/1000000)), ((4333/6250),(780627/1000000)), ((342321/500000),(780627/1000000)), ((342321/500000),(780627/1000000)), ((342321/500000),(429237/500000)), ((481071/1000000),(284209/500000)), ((14913/100000),(28399/125000)), ((9151/40000),(105653/200000)), ((240201/500000),(781129/1000000)), ((879949/1000000),1), ((447257/1000000),(31657/55000)), ((64207/500000),(81041/200000)), ((366359/500000),1)]
def cutGroup6 : List Cut := [⟨31,4,true,(342321/500000)⟩, ⟨32,0,false,(401541/1000000)⟩, ⟨32,13,true,(366359/500000)⟩, ⟨33,5,true,(342321/500000)⟩, ⟨34,0,true,(142591/1000000)⟩, ⟨35,1,true,(129909/1000000)⟩, ⟨1,0,false,(394993/1000000)⟩, ⟨2,12,false,(81041/200000)⟩]
theorem cutCheck6 : refineBox coordinateFactors box5 cutGroup6 = some box6 := by
  decide +kernel

def box7 : Box := [((142591/1000000),(394993/1000000)), ((129909/1000000),(261973/1000000)), ((4333/6250),(721031/1000000)), ((150093/200000),(780627/1000000)), ((342321/500000),(72883/100000)), ((342321/500000),(844721/1000000)), ((481071/1000000),(284209/500000)), ((14913/100000),(28399/125000)), ((9151/40000),(105653/200000)), ((240201/500000),(781129/1000000)), ((247037/250000),1), ((447257/1000000),(477419/1000000)), ((129909/1000000),(81041/200000)), ((786193/1000000),1)]
def cutGroup7 : List Cut := [⟨36,12,true,(129909/1000000)⟩, ⟨5,2,false,(721031/1000000)⟩, ⟨5,3,true,(150093/200000)⟩, ⟨5,10,true,(247037/250000)⟩, ⟨5,11,false,(477419/1000000)⟩, ⟨6,4,false,(72883/100000)⟩, ⟨37,13,true,(786193/1000000)⟩, ⟨7,5,false,(844721/1000000)⟩]
theorem cutCheck7 : refineBox coordinateFactors box6 cutGroup7 = some box7 := by
  decide +kernel

def cutGroup8 : List Cut := [⟨7,13,true,(434227/500000)⟩, ⟨8,7,true,(157327/1000000)⟩, ⟨9,12,false,(339811/1000000)⟩]
theorem cutCheck8 : refineBox coordinateFactors box7 cutGroup8 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : MixedPlacement a h b c e f X) (hbox : BoundsRpmppm.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state34, e.Holds (areaVars W)) :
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
  exact hbox

theorem coordinate_false (p : MixedPlacement a h b c e f X) (hbox : BoundsRpmppm.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state34, e.Holds (areaVars W)) : False := by
  have hf := coordinateFactors_hold p hs hb
  have hbox := coordinate_bounds p hbox hs hb
  exact factor10.false_of_corners (by decide +kernel) terminalBox.lower terminalBox.upper
    (coords a h b c e f X) (fun i _ => hbox i)
    (hf factor10 (by simp [coordinateFactors])) (by decide +kernel)

theorem excluded (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 1 5)
    (hbox : BoundsRpmppm.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds true (Bracket.eval W (0,5,7)))
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAPR : OrientHolds true (Bracket.eval W (0,6,8)))
    (hBEP : OrientHolds false (Bracket.eval W (2,4,6)))
    (hBPR : OrientHolds true (Bracket.eval W (2,6,8))) : False := by
  have hs := signs_hold p hc hbox hEHQ hAFP hAFQ hACP hAEP hAPR hBEP hBPR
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
  have hkept26 := retain_endpoints hstate25 retainChecked26
  have hstate26 := replayWithCorners_sound hs hx hr hkept26 checked26
  have hstate27 := replayWithCorners_sound hs hx hr hstate26 checked27
  have hstate28 := replayWithCorners_sound hs hx hr hstate27 checked28
  have hstate29 := replayWithCorners_sound hs hx hr hstate28 checked29
  have hkept30 := retain_endpoints hstate29 retainChecked30
  have hstate30 := replayWithCorners_sound hs hx hr hkept30 checked30
  have hstate31 := replayWithCorners_sound hs hx hr hstate30 checked31
  have hstate32 := replayWithCorners_sound hs hx hr hstate31 checked32
  have hkept33 := retain_endpoints hstate32 retainChecked33
  have hstate33 := replayWithCorners_sound hs hx hr hkept33 checked33
  have hstate34 := replayWithCorners_sound hs hx hr hstate33 checked34
  exact coordinate_false p hbox hs hstate34


end Stage0

theorem excluded (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 1 5)
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds true (Bracket.eval W (0,5,7)))
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAPR : OrientHolds true (Bracket.eval W (0,6,8)))
    (hBEP : OrientHolds false (Bracket.eval W (2,4,6)))
    (hBPR : OrientHolds true (Bracket.eval W (2,6,8))) : False := by
  have hbox := BoundsRpmppm.bounds_hold p hc  hEHQ hAFP hAFQ hACP hAEP
  exact Stage0.excluded p hc hbox hEHQ hAFP hAFQ hACP hAEP hAPR hBEP hBPR

end Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.BC_FS.Rpmppmpmp
