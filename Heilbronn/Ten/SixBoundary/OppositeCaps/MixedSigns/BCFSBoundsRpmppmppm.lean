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

/-! The scalar contradiction of the BC/FS route BoundsRpmppmppm. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.BC_FS.BoundsRpmppmppm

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

def facts : List SFact := [Bracket.fact (7,9,4) false, Bracket.fact (6,9,3) false, Bracket.fact (6,8,2) false, Bracket.fact (7,4,0) false, Bracket.fact (6,9,8) false, Bracket.fact (1,6,8) true, Bracket.fact (7,0,9) false, Bracket.fact (2,7,5) false, Bracket.fact (5,7,8) true, Bracket.fact (5,6,8) true, Bracket.fact (4,6,9) false, Bracket.fact (4,1,6) true, Bracket.fact (2,7,8) false, Bracket.fact (2,1,7) false, Bracket.fact (2,4,7) true, Bracket.fact (0,7,8) false, Bracket.fact (0,6,9) true, Bracket.fact (0,3,7) true, Bracket.fact (4,1,7) true, Bracket.fact (0,5,6) false, Bracket.fact (0,5,7) true, Bracket.fact (0,3,6) true, Bracket.fact (0,4,6) false, Bracket.fact (0,6,8) true, Bracket.fact (2,4,6) true, Bracket.fact (2,5,6) false] ++ base

theorem signs_hold (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 1 5)
    (hbox : BoundsRpmppm.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds true (Bracket.eval W (0,5,7)))
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAPR : OrientHolds true (Bracket.eval W (0,6,8)))
    (hBEP : OrientHolds true (Bracket.eval W (2,4,6)))
    (hBFP : OrientHolds false (Bracket.eval W (2,5,6))) : AllHold (SFact.Holds W) facts := by
  have hP := p.lower_in_radial_octagon
  have hQ := p.upper_in_radial_octagon
  let tb0 := Bracket.fact (4,1,7) true :: Bracket.fact (0,5,6) false :: Bracket.fact (0,5,7) true :: Bracket.fact (0,3,6) true :: Bracket.fact (0,4,6) false :: Bracket.fact (0,6,8) true :: Bracket.fact (2,4,6) true :: Bracket.fact (2,5,6) false :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) true hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) false hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,7) true hAFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,3,6) true hACP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,6) false hAEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,8) true hAPR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,4,6) true hBEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,5,6) false hBFP, base_holds p hc⟩⟩⟩⟩⟩⟩⟩⟩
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
  let tb18 := (Bracket.fact (7,9,4) false) :: (Bracket.fact (6,9,3) false) :: (Bracket.fact (6,8,2) false) :: (Bracket.fact (7,4,0) false) :: (Bracket.fact (6,9,8) false) :: (Bracket.fact (1,6,8) true) :: (Bracket.fact (7,0,9) false) :: (Bracket.fact (2,7,5) false) :: tb10
  have ht18 : AllHold (SFact.Holds W) tb18 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨5, .hull 4, .central true, .hull 3, false, false⟩, ⟨6, .central true, .hull 2, .hull 3, false, false⟩, ⟨3, .central false, .hull 4, .hull 5, false, true⟩, ⟨3, .central false, .hull 3, .hull 5, false, false⟩, ⟨0, .central true, .hull 4, .hull 5, false, false⟩, ⟨1, .central false, .hull 2, .hull 3, false, false⟩, ⟨2, .central false, .hull 4, .hull 5, false, false⟩, ⟨4, .central true, .hull 2, .hull 3, false, false⟩]) ht10 (by rfl)
  exact ht18

def seeds : List Endpoint := [⟨358, false, (470329/1000000)⟩, ⟨345, false, (470329/1000000)⟩, ⟨128, false, (2908323117/3465055000)⟩, ⟨259, false, (189/251)⟩, ⟨125, false, (26224608419/31500500000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨38, false, (141208199/251000000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (52059629949/63001000000)⟩, ⟨24, false, (85552906496779/125500000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (3397296138403/13805000000000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨367, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (109791801/251000000)⟩, ⟨345, true, (31/251)⟩, ⟨269, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨259, true, (279/1000)⟩, ⟨258, true, (279/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨125, true, (84998592428491/251000000000000)⟩, ⟨249, true, (347/500)⟩, ⟨248, true, (93/1000)⟩, ⟨247, true, (279/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨245, true, (279/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨59, true, (279/1000)⟩, ⟨58, true, (690175889/3150050000)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (279/1000)⟩, ⟨38, true, (279/1000)⟩, ⟨37, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨28, true, (279/1000)⟩, ⟨27, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (10941370051/63001000000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : MixedPlacement a h b c e f X) (hbox : BoundsRpmppm.Stage1.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (3,5,8) false (470329/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppm.Stage1.terminalBox 3 5 8 false
              [(-1,[4, 11]), (1,[2, 11]), (1,[10]), (-1,[2])] ((470329/1000000))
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
    cap_seed hs (2,1,8) false (2908323117/3465055000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppm.Stage1.terminalBox 2 1 8 false
              [(1,[1, 11]), (1,[5, 10]), (-1,[1, 5])] ((2908323117/3465055000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,9) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppm.Stage1.terminalBox 2 5 9 true
              [(1,[4, 13]), (-1,[1, 13]), (-1,[12]), (1,[1])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,1) true (26224608419/31500500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppm.Stage1.terminalBox 2 5 1 true
              [(1,[4, 5]), (-1,[1, 5]), (1,[1])] ((26224608419/31500500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,9) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppm.Stage1.terminalBox 2 4 9 true
              [(1,[13]), (-1,[1, 13]), (-1,[3, 12]), (1,[1, 3])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,1) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppm.Stage1.terminalBox 2 4 1 true
              [(1,[5]), (-1,[1, 5]), (1,[1, 3])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,5) true (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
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
    cap_seed hs (0,2,4) true (85552906496779/125500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppm.Stage1.terminalBox 0 2 4 true
              [(1,[1, 3]), (-1,[0, 1]), (1,[0])] ((85552906496779/125500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cost_seed p.domain hs (6,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    cost_seed p.domain hs (4,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (4,5,1) true (31/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppm.Stage1.terminalBox 4 5 1 false
              [(-1,[4, 5]), (1,[3, 4]), (1,[5]), (-1,[])] ((-31/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,5,1) true (529671/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppm.Stage1.terminalBox 3 5 1 false
              [(-1,[4, 5]), (1,[2, 5]), (-1,[2])] ((-529671/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    cost_seed p.domain hs (2,6,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,5,1) true (84998592428491/251000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppm.Stage1.terminalBox 2 5 1 false
              [(-1,[4, 5]), (1,[1, 5]), (-1,[1])] ((-84998592428491/251000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,4,9) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,1) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,5) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,5,8) false (690175889/3150050000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppm.Stage1.terminalBox 0 5 8 true
              [(1,[4, 11]), (-1,[0, 4]), (-1,[10]), (1,[0, 10])] ((-690175889/3150050000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    cost_seed p.domain hs (0,2,8) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    cost_seed p.domain hs (0,2,4) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def rel : Relation := Relation.fan (2,4,1) 6
def clause : Clause := [[(1,[124]), (-1,[246]), (-1,[146]), (-1,[126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C0

namespace C1
def rel : Relation := Relation.fan (2,4,9) 6
def clause : Clause := [[(1,[249]), (-1,[246]), (-1,[469]), (-1,[269])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.plucker ⟨2,0,4,1,9⟩
def clause : Clause := [[(-1,[24, 129]), (-1,[12, 249]), (1,[29, 124])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.plucker ⟨2,4,5,1,6⟩
def clause : Clause := [[(1,[245, 126]), (-1,[124, 256]), (-1,[246, 125])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨2,4,5,6,9⟩
def clause : Clause := [[(1,[245, 269]), (-1,[246, 259]), (-1,[249, 256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨3,0,4,5,8⟩
def clause : Clause := [[(1,[34, 358]), (-1,[35, 348]), (-1,[38, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨3,0,5,1,6⟩
def clause : Clause := [[(-1,[35, 136]), (1,[13, 356]), (-1,[36, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨3,0,5,1,8⟩
def clause : Clause := [[(1,[35, 138]), (-1,[13, 358]), (-1,[38, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨4,2,1,7,9⟩
def clause : Clause := [[(1,[124, 479]), (-1,[247, 149]), (-1,[249, 147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨4,3,5,1,8⟩
def clause : Clause := [[(1,[345, 148]), (-1,[134, 458]), (-1,[348, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨1,0,2,4,9⟩
def clause : Clause := [[(-1,[12, 149]), (1,[14, 129]), (-1,[19, 124])]]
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
def rel : Relation := Relation.six 0 7 2 4 5 9
def clause : Clause := [[(-1,[245, 79]), (-1,[459, 27]), (1,[259, 47]), (-1,[249, 57])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.six 0 9 2 4 5 1
def clause : Clause := [[(-1,[245, 19]), (-1,[145, 29]), (1,[125, 49]), (-1,[124, 59])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.six 2 5 0 3 1 6
def clause : Clause := [[(-1,[13, 256]), (-1,[136, 25]), (1,[16, 235]), (-1,[36, 125])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.six 2 1 0 4 6 8
def clause : Clause := [[(1,[46, 128]), (-1,[468, 12]), (-1,[68, 124]), (-1,[48, 126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.six 3 1 2 4 5 6
def clause : Clause := [[(-1,[245, 136]), (1,[456, 123]), (-1,[256, 134]), (-1,[246, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.six 3 1 2 4 6 7
def clause : Clause := [[(-1,[246, 137]), (1,[467, 123]), (-1,[267, 134]), (-1,[247, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.six 3 1 2 5 6 8
def clause : Clause := [[(-1,[256, 138]), (1,[568, 123]), (-1,[268, 135]), (-1,[258, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.six 4 1 0 3 5 7
def clause : Clause := [[(-1,[35, 147]), (1,[357, 14]), (-1,[57, 134]), (-1,[37, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.six 4 1 2 6 7 9
def clause : Clause := [[(-1,[267, 149]), (-1,[679, 124]), (1,[279, 146]), (-1,[269, 147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.six 5 7 0 2 4 1
def clause : Clause := [[(-1,[24, 157]), (-1,[124, 57]), (1,[14, 257]), (-1,[12, 457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.six 6 7 2 4 1 9
def clause : Clause := [[(-1,[124, 679]), (-1,[149, 267]), (-1,[129, 467]), (1,[249, 167])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.six 6 8 0 2 4 9
def clause : Clause := [[(1,[24, 689]), (-1,[249, 68]), (-1,[49, 268]), (-1,[29, 468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.six 6 9 2 4 1 7
def clause : Clause := [[(-1,[124, 679]), (-1,[147, 269]), (1,[127, 469]), (-1,[247, 169])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.affine (0,2,4,6)
def clause : Clause := [[(1,[24]), (-1,[46]), (-1,[26]), (-1,[246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.affine (0,4,1,7)
def clause : Clause := [[(1,[14]), (-1,[17]), (-1,[47]), (-1,[147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.affine (2,4,5,6)
def clause : Clause := [[(1,[245]), (-1,[256]), (-1,[246]), (-1,[456])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.affine (2,5,1,7)
def clause : Clause := [[(1,[125]), (-1,[127]), (-1,[257]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.affine (2,5,6,8)
def clause : Clause := [[(-1,[256]), (-1,[268]), (1,[258]), (-1,[568])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.affine (2,5,7,9)
def clause : Clause := [[(-1,[257]), (-1,[279]), (1,[259]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.affine (4,6,7,9)
def clause : Clause := [[(-1,[467]), (-1,[479]), (1,[469]), (-1,[679])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def terms : SignedPoly := earSupportTerms (0,5,4,8,3) false (16384/15625)
def clause : Clause := [(terms.index facts).getD []]
end C33

namespace C34
def terms : SignedPoly := [((-10137/20000),[]), (1,[(4,1,2)]), (-1,[(1,6,7)]), (-1,[(2,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C34

namespace C35
def terms : SignedPoly := [((-10137/20000),[]), (1,[(4,9,2)]), (-1,[(9,6,7)]), (-1,[(2,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C35

namespace C36
def rel : Relation := Relation.fan (0,3,1) 6
def clause : Clause := [[(1,[13]), (-1,[36]), (-1,[136]), (-1,[16])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.fan (0,3,7) 6
def clause : Clause := [[(1,[37]), (-1,[36]), (-1,[367]), (-1,[67])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C37

namespace C38
def rel : Relation := Relation.fan (0,3,8) 6
def clause : Clause := [[(1,[38]), (-1,[36]), (-1,[368]), (-1,[68])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C38

namespace C39
def rel : Relation := Relation.fan (0,5,1) 7
def clause : Clause := [[(1,[15]), (-1,[57]), (-1,[157]), (-1,[17])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C39

namespace C40
def rel : Relation := Relation.fan (2,3,1) 6
def clause : Clause := [[(1,[123]), (-1,[236]), (-1,[136]), (-1,[126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C40

namespace C41
def rel : Relation := Relation.fan (2,3,7) 6
def clause : Clause := [[(1,[237]), (-1,[236]), (-1,[367]), (-1,[267])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C41

namespace C42
def rel : Relation := Relation.fan (2,4,1) 7
def clause : Clause := [[(1,[124]), (-1,[247]), (-1,[147]), (-1,[127])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C42

namespace C43
def rel : Relation := Relation.fan (2,5,1) 7
def clause : Clause := [[(1,[125]), (-1,[257]), (-1,[157]), (-1,[127])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C43

namespace C44
def rel : Relation := Relation.fan (2,5,8) 6
def clause : Clause := [[(1,[258]), (-1,[256]), (-1,[568]), (-1,[268])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C44

namespace C45
def rel : Relation := Relation.fan (2,5,9) 7
def clause : Clause := [[(1,[259]), (-1,[257]), (-1,[579]), (-1,[279])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C45

namespace C46
def rel : Relation := Relation.fan (2,7,8) 6
def clause : Clause := [[(1,[278]), (-1,[267]), (-1,[678]), (-1,[268])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C46

namespace C47
def rel : Relation := Relation.fan (5,6,9) 7
def clause : Clause := [[(1,[569]), (-1,[567]), (-1,[679]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C47

namespace C48
def rel : Relation := Relation.plucker ⟨2,3,4,1,8⟩
def clause : Clause := [[(1,[234, 128]), (-1,[123, 248]), (-1,[238, 124])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C48

namespace C49
def rel : Relation := Relation.plucker ⟨4,2,3,5,8⟩
def clause : Clause := [[(-1,[234, 458]), (-1,[245, 348]), (1,[248, 345])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C49

namespace C50
def rel : Relation := Relation.plucker ⟨4,2,5,1,8⟩
def clause : Clause := [[(1,[245, 148]), (-1,[124, 458]), (-1,[248, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C50

namespace C51
def rel : Relation := Relation.six 0 7 2 4 5 1
def clause : Clause := [[(-1,[245, 17]), (-1,[145, 27]), (1,[125, 47]), (-1,[124, 57])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C51

namespace C52
def rel : Relation := Relation.six 4 1 2 5 7 8
def clause : Clause := [[(-1,[257, 148]), (1,[578, 124]), (-1,[278, 145]), (-1,[258, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C52

namespace C53
def rel : Relation := Relation.six 1 7 2 4 5 9
def clause : Clause := [[(-1,[245, 179]), (-1,[459, 127]), (-1,[259, 147]), (1,[249, 157])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C53

namespace C54
def rel : Relation := Relation.six 6 8 0 3 5 1
def clause : Clause := [[(1,[35, 168]), (-1,[135, 68]), (-1,[15, 368]), (-1,[13, 568])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C54

namespace C55
def rel : Relation := Relation.affine (0,5,1,7)
def clause : Clause := [[(1,[15]), (-1,[17]), (-1,[57]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C55

namespace C56
def rel : Relation := Relation.affine (2,1,6,8)
def clause : Clause := [[(-1,[126]), (-1,[268]), (1,[128]), (-1,[168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C56

namespace C57
def rel : Relation := Relation.affine (4,1,6,7)
def clause : Clause := [[(1,[146]), (-1,[467]), (-1,[147]), (-1,[167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C57

namespace C58
def rel : Relation := Relation.supportPent (2,3,8,4,7) true
def clause : Clause := [(rel.index facts true).getD []]
end C58

namespace C59
def rel : Relation := Relation.plucker ⟨2,4,1,6,7⟩
def clause : Clause := [[(-1,[124, 267]), (-1,[246, 127]), (1,[247, 126])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C59

namespace C60
def rel : Relation := Relation.six 0 6 2 4 1 8
def clause : Clause := [[(-1,[124, 68]), (-1,[148, 26]), (1,[128, 46]), (-1,[248, 16])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C60

namespace C61
def rel : Relation := Relation.plucker ⟨7,2,4,1,9⟩
def clause : Clause := [[(-1,[247, 179]), (1,[127, 479]), (-1,[279, 147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C61

namespace C62
def rel : Relation := Relation.fan (0,4,1) 7
def clause : Clause := [[(1,[14]), (-1,[47]), (-1,[147]), (-1,[17])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C62

namespace C63
def rel : Relation := Relation.six 7 9 0 2 4 1
def clause : Clause := [[(-1,[24, 179]), (1,[124, 79]), (-1,[14, 279]), (-1,[12, 479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C63

namespace C64
def rel : Relation := Relation.affine (0,5,7,9)
def clause : Clause := [[(-1,[57]), (-1,[79]), (1,[59]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C64

namespace C65
def rel : Relation := Relation.affine (2,3,1,6)
def clause : Clause := [[(1,[123]), (-1,[126]), (-1,[236]), (-1,[136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C65

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause, C63.clause, C64.clause, C65.clause]
theorem clauses_hold (p : MixedPlacement a h b c e f X) (hbox : BoundsRpmppm.Stage1.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel true (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel true (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel false (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel false (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel true (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel true (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel true (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel true (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel true (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel false (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel false (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel false (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel true (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel false (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel false (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel true (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel true (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel false (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel true (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel false (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel false (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel true (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel true (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel false (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel true (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel true (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel true (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel true (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel true (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel true (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel true (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel false (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel true (by decide) (by decide +kernel)),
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
    signed_clause hs C34.terms (by
      have hS := p.triangle_spread (i := 4) (j := 7) (k := 1) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 4) (b := 1) (c := 2) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 4) (b := 1) (c := 2) (x := 7) hs (by decide +kernel)) (Or.inr ⟨Bracket.read_sound (b := (6,7,4)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,1)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,2)) (sg := true) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 1)|+|sarea (W 6) (W 7) (W 2)| ≤ sarea (W 4) (W 1) (W 2) at hS
      have hb : 0 < sarea (W 6) (W 7) (W 1) := Bracket.read_sound (b := (6,7,1)) (sg := true) hs (by decide +kernel)
      have hc : 0 < sarea (W 6) (W 7) (W 2) := Bracket.read_sound (b := (6,7,2)) (sg := true) hs (by decide +kernel)
      rw [abs_of_pos hb,abs_of_pos hc] at hS
      norm_num [C34.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 1) (W 6) (W 7),sarea_cycle (W 2) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    signed_clause hs C35.terms (by
      have hS := p.triangle_spread (i := 4) (j := 6) (k := 1) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 4) (b := 9) (c := 2) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 4) (b := 9) (c := 2) (x := 7) hs (by decide +kernel)) (Or.inr ⟨Bracket.read_sound (b := (6,7,4)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,9)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,2)) (sg := true) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 9)|+|sarea (W 6) (W 7) (W 2)| ≤ sarea (W 4) (W 9) (W 2) at hS
      have hb : 0 < sarea (W 6) (W 7) (W 9) := Bracket.read_sound (b := (6,7,9)) (sg := true) hs (by decide +kernel)
      have hc : 0 < sarea (W 6) (W 7) (W 2) := Bracket.read_sound (b := (6,7,2)) (sg := true) hs (by decide +kernel)
      rw [abs_of_pos hb,abs_of_pos hc] at hS
      norm_num [C35.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 9) (W 6) (W 7),sarea_cycle (W 2) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel true (by decide) (by decide +kernel)),
    (by rw [← C37.index_eq]; exact equation_clause hs C37.rel true (by decide) (by decide +kernel)),
    (by rw [← C38.index_eq]; exact equation_clause hs C38.rel true (by decide) (by decide +kernel)),
    (by rw [← C39.index_eq]; exact equation_clause hs C39.rel true (by decide) (by decide +kernel)),
    (by rw [← C40.index_eq]; exact equation_clause hs C40.rel true (by decide) (by decide +kernel)),
    (by rw [← C41.index_eq]; exact equation_clause hs C41.rel true (by decide) (by decide +kernel)),
    (by rw [← C42.index_eq]; exact equation_clause hs C42.rel true (by decide) (by decide +kernel)),
    (by rw [← C43.index_eq]; exact equation_clause hs C43.rel true (by decide) (by decide +kernel)),
    (by rw [← C44.index_eq]; exact equation_clause hs C44.rel false (by decide) (by decide +kernel)),
    (by rw [← C45.index_eq]; exact equation_clause hs C45.rel true (by decide) (by decide +kernel)),
    (by rw [← C46.index_eq]; exact equation_clause hs C46.rel false (by decide) (by decide +kernel)),
    (by rw [← C47.index_eq]; exact equation_clause hs C47.rel false (by decide) (by decide +kernel)),
    (by rw [← C48.index_eq]; exact equation_clause hs C48.rel false (by decide) (by decide +kernel)),
    (by rw [← C49.index_eq]; exact equation_clause hs C49.rel false (by decide) (by decide +kernel)),
    (by rw [← C50.index_eq]; exact equation_clause hs C50.rel false (by decide) (by decide +kernel)),
    (by rw [← C51.index_eq]; exact equation_clause hs C51.rel false (by decide) (by decide +kernel)),
    (by rw [← C52.index_eq]; exact equation_clause hs C52.rel false (by decide) (by decide +kernel)),
    (by rw [← C53.index_eq]; exact equation_clause hs C53.rel false (by decide) (by decide +kernel)),
    (by rw [← C54.index_eq]; exact equation_clause hs C54.rel true (by decide) (by decide +kernel)),
    (by rw [← C55.index_eq]; exact equation_clause hs C55.rel true (by decide) (by decide +kernel)),
    (by rw [← C56.index_eq]; exact equation_clause hs C56.rel true (by decide) (by decide +kernel)),
    (by rw [← C57.index_eq]; exact equation_clause hs C57.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (2,3,8,4,7) true (by decide +kernel) (by decide +kernel),
    (by rw [← C59.index_eq]; exact equation_clause hs C59.rel false (by decide) (by decide +kernel)),
    (by rw [← C60.index_eq]; exact equation_clause hs C60.rel false (by decide) (by decide +kernel)),
    (by rw [← C61.index_eq]; exact equation_clause hs C61.rel true (by decide) (by decide +kernel)),
    (by rw [← C62.index_eq]; exact equation_clause hs C62.rel true (by decide) (by decide +kernel)),
    (by rw [← C63.index_eq]; exact equation_clause hs C63.rel false (by decide) (by decide +kernel)),
    (by rw [← C64.index_eq]; exact equation_clause hs C64.rel false (by decide) (by decide +kernel)),
    (by rw [← C65.index_eq]; exact equation_clause hs C65.rel true (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [6, 53, 45], ⟨146, false, (138099/200000)⟩⟩, ⟨.polynomial 1, [6, 54, 42], ⟨469, false, (138099/200000)⟩⟩, ⟨.polynomial 2, [78, 46, 76, 52, 8], ⟨29, true, (103239/1000000)⟩⟩, ⟨.polynomial 3, [57, 51, 56, 52, 10], ⟨126, true, (139181/1000000)⟩⟩, ⟨.polynomial 4, [57, 50, 54, 52, 11], ⟨269, true, (131143/1000000)⟩⟩, ⟨.polynomial 5, [75, 43, 71, 45, 21], ⟨358, true, (1583/15625)⟩⟩, ⟨.polynomial 6, [76, 42, 74, 43, 20], ⟨356, true, (149273/1000000)⟩⟩, ⟨.polynomial 7, [76, 1, 73, 44, 22], ⟨138, true, (4017/20000)⟩⟩]
def state0 : List Endpoint := [⟨138, true, (4017/20000)⟩, ⟨356, true, (149273/1000000)⟩, ⟨358, true, (1583/15625)⟩, ⟨269, true, (131143/1000000)⟩, ⟨126, true, (139181/1000000)⟩, ⟨29, true, (103239/1000000)⟩, ⟨469, false, (138099/200000)⟩, ⟨146, false, (138099/200000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [60, 36, 58, 37, 14], ⟨479, true, (103239/1000000)⟩⟩, ⟨.polynomial 9, [48, 40, 47, 42, 10], ⟨148, true, (110913/1000000)⟩⟩, ⟨.polynomial 10, [84, 38, 70, 64, 22], ⟨129, true, (243/2500)⟩⟩, ⟨.polynomial 11, [77, 42, 74, 49, 11], ⟨48, true, (98491/1000000)⟩⟩, ⟨.polynomial 12, [62, 36, 1, 42, 15], ⟨149, true, (97719/1000000)⟩⟩, ⟨.polynomial 13, [68, 71, 43, 85, 63, 77, 16], ⟨47, true, (131659/1000000)⟩⟩, ⟨.polynomial 14, [69, 74, 47, 11, 68, 76, 18], ⟨49, true, (139531/500000)⟩⟩, ⟨.polynomial 15, [84, 63, 51, 90, 83, 64, 24], ⟨16, true, (97733/1000000)⟩⟩]
def state1 : List Endpoint := [⟨16, true, (97733/1000000)⟩, ⟨49, true, (139531/500000)⟩, ⟨47, true, (131659/1000000)⟩, ⟨149, true, (97719/1000000)⟩, ⟨48, true, (98491/1000000)⟩, ⟨129, true, (243/2500)⟩, ⟨148, true, (110913/1000000)⟩, ⟨479, true, (103239/1000000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 16, [43, 90, 75, 70, 4, 12, 18], ⟨46, true, (103533/1000000)⟩⟩, ⟨.polynomial 17, [72, 53, 65, 56, 70, 54, 25], ⟨456, true, (175587/1000000)⟩⟩, ⟨.polynomial 18, [71, 53, 61, 57, 70, 54, 26], ⟨467, true, (14257/125000)⟩⟩, ⟨.polynomial 19, [67, 11, 61, 56, 66, 55, 27], ⟨568, true, (35563/250000)⟩⟩, ⟨.polynomial 20, [90, 49, 84, 59, 87, 53, 32], ⟨357, true, (33041/200000)⟩⟩, ⟨.polynomial 21, [64, 8, 39, 75, 16, 50, 20], ⟨279, true, (15537/125000)⟩⟩, ⟨.polynomial 22, [98, 48, 76, 86, 96, 54, 34], ⟨257, true, (131659/1000000)⟩⟩, ⟨.polynomial 23, [77, 41, 10, 66, 12, 4, 28], ⟨167, true, (96653/1000000)⟩⟩]
def state2 : List Endpoint := [⟨167, true, (96653/1000000)⟩, ⟨257, true, (131659/1000000)⟩, ⟨279, true, (15537/125000)⟩, ⟨357, true, (33041/200000)⟩, ⟨568, true, (35563/250000)⟩, ⟨467, true, (14257/125000)⟩, ⟨456, true, (175587/1000000)⟩, ⟨46, true, (103533/1000000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 24, [74, 83, 9, 66, 21, 51, 41], ⟨689, true, (146833/1000000)⟩⟩, ⟨.polynomial 25, [79, 43, 54, 20, 77, 45, 23], ⟨127, true, (18589/125000)⟩⟩, ⟨.polynomial 26, [99, 9, 79], ⟨24, true, (289533/1000000)⟩⟩, ⟨.polynomial 27, [13, 88, 56], ⟨14, true, (317659/1000000)⟩⟩, ⟨.polynomial 28, [81, 76, 10], ⟨245, true, (361587/1000000)⟩⟩, ⟨.polynomial 29, [6, 3, 55], ⟨125, true, (373371/1000000)⟩⟩, ⟨.polynomial 30, [78, 72, 10], ⟨258, true, (82063/250000)⟩⟩, ⟨.polynomial 31, [8, 9, 52], ⟨259, true, (69791/200000)⟩⟩]
def state3 : List Endpoint := [⟨259, true, (69791/200000)⟩, ⟨258, true, (82063/250000)⟩, ⟨125, true, (373371/1000000)⟩, ⟨245, true, (361587/1000000)⟩, ⟨14, true, (317659/1000000)⟩, ⟨24, true, (289533/1000000)⟩, ⟨127, true, (18589/125000)⟩, ⟨689, true, (146833/1000000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.polynomial 32, [13, 23, 50], ⟨469, true, (62059/200000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 3,8, false⟩, [50, 86, 16, 106, 99, 89, 71], ⟨368, true, (59187/500000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,8, true⟩, [48, 70, 18, 102, 22, 72, 24], ⟨468, true, (96297/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 5,7, false⟩, [48, 1, 94, 103, 99, 14, 57], ⟨567, true, (13117/125000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 5,9, false⟩, [48, 65, 97, 22, 98, 66, 60], ⟨579, true, (28993/250000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,4, false⟩, [48, 63, 98, 101, 10, 8, 91], ⟨247, true, (8917/25000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,6, false⟩, [49, 64, 99, 102, 111, 86, 34], ⟨267, true, (99507/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 4,6, true⟩, [49, 2, 97, 103, 22, 21, 6], ⟨467, true, (142821/1000000)⟩⟩]
def state4 : List Endpoint := [⟨467, true, (142821/1000000)⟩, ⟨267, true, (99507/1000000)⟩, ⟨247, true, (8917/25000)⟩, ⟨579, true, (28993/250000)⟩, ⟨567, true, (13117/125000)⟩, ⟨468, true, (96297/1000000)⟩, ⟨368, true, (59187/500000)⟩, ⟨469, true, (62059/200000)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def kept5 : List Endpoint := [⟨467, true, (142821/1000000)⟩, ⟨267, true, (99507/1000000)⟩, ⟨247, true, (8917/25000)⟩, ⟨579, true, (28993/250000)⟩, ⟨567, true, (13117/125000)⟩, ⟨468, true, (96297/1000000)⟩, ⟨368, true, (59187/500000)⟩, ⟨259, true, (69791/200000)⟩, ⟨258, true, (82063/250000)⟩, ⟨125, true, (373371/1000000)⟩, ⟨245, true, (361587/1000000)⟩, ⟨14, true, (317659/1000000)⟩, ⟨24, true, (289533/1000000)⟩, ⟨127, true, (18589/125000)⟩, ⟨689, true, (146833/1000000)⟩, ⟨167, true, (96653/1000000)⟩, ⟨257, true, (131659/1000000)⟩, ⟨568, true, (35563/250000)⟩, ⟨456, true, (175587/1000000)⟩, ⟨149, true, (97719/1000000)⟩, ⟨129, true, (243/2500)⟩, ⟨356, true, (149273/1000000)⟩, ⟨358, true, (1583/15625)⟩, ⟨126, true, (139181/1000000)⟩, ⟨29, true, (103239/1000000)⟩, ⟨358, false, (470329/1000000)⟩, ⟨345, false, (470329/1000000)⟩, ⟨128, false, (2908323117/3465055000)⟩, ⟨259, false, (189/251)⟩, ⟨125, false, (26224608419/31500500000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨38, false, (141208199/251000000)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (52059629949/63001000000)⟩, ⟨24, false, (85552906496779/125500000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (3397296138403/13805000000000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (109791801/251000000)⟩, ⟨345, true, (31/251)⟩, ⟨268, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨248, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (279/1000)⟩, ⟨37, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨28, true, (279/1000)⟩, ⟨27, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked5 : references state4 [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 20, 22, 27, 29, 33, 34, 36, 37, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 55, 56, 57, 58, 59, 63, 64, 65, 66, 69, 70, 71, 72, 73, 74, 76, 77, 78, 79, 80, 82, 88, 90, 91, 93, 94, 96, 97, 98, 99, 100, 104, 105, 107, 108, 110, 111, 112, 113, 114, 117] = some kept5 := by decide +kernel

def steps5 : List Step := [⟨.barycentric ⟨(0,5,9), 7, 6,8, false⟩, [35, 3, 67, 70, 68, 17, 14], ⟨678, true, (4301/40000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 0,7, true⟩, [35, 22, 61, 67, 77, 73, 71], ⟨67, true, (28993/250000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 5,8, true⟩, [35, 56, 25, 68, 10, 24, 48], ⟨568, true, (153691/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 0,1, true⟩, [35, 21, 63, 66, 81, 14, 74], ⟨16, true, (148349/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 2,1, true⟩, [36, 22, 64, 67, 68, 13], ⟨126, true, (143863/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 2,9, true⟩, [37, 23, 65, 68, 66, 12], ⟨269, true, (35143/250000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 4,1, true⟩, [38, 24, 66, 69, 37, 58], ⟨146, false, (77947/125000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 4,9, true⟩, [39, 25, 67, 70, 37, 56], ⟨469, false, (627687/1000000)⟩⟩]
def state5 : List Endpoint := [⟨469, false, (627687/1000000)⟩, ⟨146, false, (77947/125000)⟩, ⟨269, true, (35143/250000)⟩, ⟨126, true, (143863/1000000)⟩, ⟨16, true, (148349/1000000)⟩, ⟨568, true, (153691/1000000)⟩, ⟨67, true, (28993/250000)⟩, ⟨678, true, (4301/40000)⟩] ++ kept5
theorem checked5 : replayWithCorners facts clauses kept5 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.barycentric ⟨(2,4,1), 7, 4,9, false⟩, [39, 56, 21, 10, 69, 27], ⟨479, true, (56701/500000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [2, 24, 9, 57, 58, 54, 53], ⟨579, true, (6037/50000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 0,2, false⟩, [2, 52, 1, 10, 22, 87, 34], ⟨27, true, (3889/31250)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 0,1, true⟩, [3, 53, 2, 11, 22, 7, 80], ⟨17, true, (27257/200000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 2,1, true⟩, [4, 54, 3, 12, 76, 7, 32], ⟨127, true, (97027/500000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 2,9, true⟩, [5, 55, 4, 13, 74, 7], ⟨279, true, (128221/1000000)⟩⟩, ⟨.polynomial 33, [88, 52], ⟨58, true, (245491/1000000)⟩⟩, ⟨.polynomial 34, [16, 30], ⟨124, true, (70301/100000)⟩⟩]
def state6 : List Endpoint := [⟨124, true, (70301/100000)⟩, ⟨58, true, (245491/1000000)⟩, ⟨279, true, (128221/1000000)⟩, ⟨127, true, (97027/500000)⟩, ⟨17, true, (27257/200000)⟩, ⟨27, true, (3889/31250)⟩, ⟨579, true, (6037/50000)⟩, ⟨479, true, (56701/500000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.polynomial 35, [17, 58], ⟨249, true, (699357/1000000)⟩⟩, ⟨.polynomial 36, [90, 13, 71], ⟨13, true, (334349/1000000)⟩⟩, ⟨.polynomial 37, [91, 16, 71], ⟨37, true, (75493/250000)⟩⟩, ⟨.polynomial 38, [92, 87, 25], ⟨38, true, (152187/500000)⟩⟩, ⟨.polynomial 39, [90, 8, 67], ⟨15, true, (64457/200000)⟩⟩, ⟨.polynomial 40, [87, 16, 75], ⟨123, true, (329863/1000000)⟩⟩, ⟨.polynomial 41, [88, 23, 75], ⟨237, true, (285507/1000000)⟩⟩, ⟨.polynomial 42, [54, 10, 71], ⟨247, false, (589441/1000000)⟩⟩]
def state7 : List Endpoint := [⟨247, false, (589441/1000000)⟩, ⟨237, true, (285507/1000000)⟩, ⟨123, true, (329863/1000000)⟩, ⟨15, true, (64457/200000)⟩, ⟨38, true, (152187/500000)⟩, ⟨37, true, (75493/250000)⟩, ⟨13, true, (334349/1000000)⟩, ⟨249, true, (699357/1000000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.polynomial 43, [40, 11, 71], ⟨125, true, (418713/1000000)⟩⟩, ⟨.polynomial 44, [85, 84, 22], ⟨258, true, (339691/1000000)⟩⟩, ⟨.polynomial 45, [42, 12, 16], ⟨259, true, (19031/50000)⟩⟩, ⟨.polynomial 46, [28, 86, 26], ⟨278, true, (4688/15625)⟩⟩, ⟨.polynomial 47, [32, 18, 70], ⟨569, true, (79669/250000)⟩⟩, ⟨.polynomial 2, [41, 49, 107, 12, 60], ⟨29, true, (106313/1000000)⟩⟩, ⟨.polynomial 48, [8, 92, 95, 14, 57], ⟨234, true, (22889/200000)⟩⟩, ⟨.polynomial 3, [15, 91, 94, 6, 63], ⟨126, true, (37797/250000)⟩⟩]
def state8 : List Endpoint := [⟨126, true, (37797/250000)⟩, ⟨234, true, (22889/200000)⟩, ⟨29, true, (106313/1000000)⟩, ⟨569, true, (79669/250000)⟩, ⟨278, true, (4688/15625)⟩, ⟨259, true, (19031/50000)⟩, ⟨258, true, (339691/1000000)⟩, ⟨125, true, (418713/1000000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def kept9 : List Endpoint := [⟨126, true, (37797/250000)⟩, ⟨234, true, (22889/200000)⟩, ⟨29, true, (106313/1000000)⟩, ⟨569, true, (79669/250000)⟩, ⟨278, true, (4688/15625)⟩, ⟨259, true, (19031/50000)⟩, ⟨258, true, (339691/1000000)⟩, ⟨247, false, (589441/1000000)⟩, ⟨237, true, (285507/1000000)⟩, ⟨15, true, (64457/200000)⟩, ⟨38, true, (152187/500000)⟩, ⟨37, true, (75493/250000)⟩, ⟨13, true, (334349/1000000)⟩, ⟨249, true, (699357/1000000)⟩, ⟨124, true, (70301/100000)⟩, ⟨58, true, (245491/1000000)⟩, ⟨127, true, (97027/500000)⟩, ⟨17, true, (27257/200000)⟩, ⟨27, true, (3889/31250)⟩, ⟨469, false, (627687/1000000)⟩, ⟨146, false, (77947/125000)⟩, ⟨467, true, (142821/1000000)⟩, ⟨267, true, (99507/1000000)⟩, ⟨468, true, (96297/1000000)⟩, ⟨368, true, (59187/500000)⟩, ⟨245, true, (361587/1000000)⟩, ⟨24, true, (289533/1000000)⟩, ⟨257, true, (131659/1000000)⟩, ⟨149, true, (97719/1000000)⟩, ⟨356, true, (149273/1000000)⟩, ⟨358, false, (470329/1000000)⟩, ⟨345, false, (470329/1000000)⟩, ⟨128, false, (2908323117/3465055000)⟩, ⟨259, false, (189/251)⟩, ⟨125, false, (26224608419/31500500000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨38, false, (141208199/251000000)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (52059629949/63001000000)⟩, ⟨24, false, (85552906496779/125500000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (3397296138403/13805000000000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (109791801/251000000)⟩, ⟨345, true, (31/251)⟩, ⟨268, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨28, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked9 : references state8 [0, 1, 2, 3, 4, 5, 6, 8, 9, 11, 12, 13, 14, 15, 16, 17, 19, 20, 21, 24, 25, 32, 33, 37, 38, 42, 44, 48, 51, 53, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 68, 69, 70, 71, 72, 73, 74, 75, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 95, 97, 98, 100, 101, 102, 105, 106, 107, 109, 110, 111] = some kept9 := by decide +kernel

def steps9 : List Step := [⟨.polynomial 4, [64, 5, 13, 63, 37], ⟨269, true, (72781/500000)⟩⟩, ⟨.polynomial 5, [72, 60, 11, 62, 45], ⟨358, true, (6569/62500)⟩⟩, ⟨.polynomial 7, [14, 0, 12, 60, 45], ⟨138, true, (56007/250000)⟩⟩, ⟨.polynomial 49, [4, 56, 28, 62, 34], ⟨248, true, (94127/1000000)⟩⟩, ⟨.polynomial 50, [18, 57, 0, 59, 41], ⟨148, true, (111601/1000000)⟩⟩, ⟨.polynomial 10, [79, 33, 73, 19, 46], ⟨129, true, (6181/62500)⟩⟩, ⟨.polynomial 11, [16, 59, 21, 65, 36], ⟨48, true, (54363/500000)⟩⟩, ⟨.polynomial 12, [20, 55, 1, 59, 40], ⟨149, true, (9859/100000)⟩⟩]
def state9 : List Endpoint := [⟨149, true, (9859/100000)⟩, ⟨48, true, (54363/500000)⟩, ⟨129, true, (6181/62500)⟩, ⟨148, true, (111601/1000000)⟩, ⟨248, true, (94127/1000000)⟩, ⟨138, true, (56007/250000)⟩, ⟨358, true, (6569/62500)⟩, ⟨269, true, (72781/500000)⟩] ++ kept9
theorem checked9 : replayWithCorners facts clauses kept9 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.polynomial 51, [33, 25, 63, 26, 22, 77, 42], ⟨47, true, (39047/250000)⟩⟩, ⟨.polynomial 16, [32, 83, 76, 23, 2, 9, 41], ⟨46, true, (2163/20000)⟩⟩, ⟨.polynomial 17, [35, 67, 73, 70, 74, 68, 48], ⟨456, true, (7489/40000)⟩⟩, ⟨.polynomial 19, [74, 8, 73, 69, 17, 68, 49], ⟨568, true, (154071/1000000)⟩⟩, ⟨.polynomial 20, [83, 63, 81, 72, 23, 67, 53], ⟨357, true, (42243/250000)⟩⟩, ⟨.polynomial 52, [40, 8, 17, 68, 19, 64, 49], ⟨578, true, (95083/1000000)⟩⟩, ⟨.polynomial 21, [36, 6, 60, 28, 13, 65, 34], ⟨279, true, (8893/62500)⟩⟩, ⟨.polynomial 22, [41, 65, 29, 84, 89, 69, 56], ⟨257, true, (134073/1000000)⟩⟩]
def state10 : List Endpoint := [⟨257, true, (134073/1000000)⟩, ⟨279, true, (8893/62500)⟩, ⟨578, true, (95083/1000000)⟩, ⟨357, true, (42243/250000)⟩, ⟨568, true, (154071/1000000)⟩, ⟨456, true, (7489/40000)⟩, ⟨46, true, (2163/20000)⟩, ⟨47, true, (39047/250000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.polynomial 53, [41, 63, 68, 32, 21, 67, 51], ⟨157, true, (99341/1000000)⟩⟩, ⟨.polynomial 23, [31, 63, 9, 39, 11, 38, 52], ⟨167, true, (1019/10000)⟩⟩, ⟨.polynomial 54, [76, 85, 27, 42, 30, 6, 61], ⟨168, true, (79249/500000)⟩⟩, ⟨.polynomial 26, [92, 9, 83], ⟨24, true, (5883/20000)⟩⟩, ⟨.polynomial 27, [11, 37, 71], ⟨14, true, (385473/1000000)⟩⟩, ⟨.polynomial 55, [90, 38, 4], ⟨15, true, (164313/500000)⟩⟩, ⟨.polynomial 28, [86, 85, 11], ⟨245, true, (14929/40000)⟩⟩, ⟨.polynomial 29, [7, 39, 6], ⟨125, true, (106867/250000)⟩⟩]
def state11 : List Endpoint := [⟨125, true, (106867/250000)⟩, ⟨245, true, (14929/40000)⟩, ⟨15, true, (164313/500000)⟩, ⟨14, true, (385473/1000000)⟩, ⟨24, true, (5883/20000)⟩, ⟨168, true, (79249/500000)⟩, ⟨167, true, (1019/10000)⟩, ⟨157, true, (99341/1000000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.polynomial 30, [87, 86, 12], ⟨258, true, (340071/1000000)⟩⟩, ⟨.polynomial 56, [25, 87, 6], ⟨128, true, (201343/500000)⟩⟩, ⟨.polynomial 57, [77, 47, 8], ⟨146, true, (337721/1000000)⟩⟩, ⟨.polynomial 58, [35, 34], ⟨234, true, (121001/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 3,8, false⟩, [73, 92, 18, 101, 38, 93, 87], ⟨368, true, (30459/250000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 5,7, false⟩, [71, 0, 96, 99, 98, 16, 15], ⟨567, true, (105903/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,4, false⟩, [70, 13, 47, 99, 10, 7, 44], ⟨247, true, (368091/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,6, false⟩, [71, 14, 48, 100, 104, 94, 31], ⟨267, true, (101199/1000000)⟩⟩]
def state12 : List Endpoint := [⟨267, true, (101199/1000000)⟩, ⟨247, true, (368091/1000000)⟩, ⟨567, true, (105903/1000000)⟩, ⟨368, true, (30459/250000)⟩, ⟨234, true, (121001/1000000)⟩, ⟨146, true, (337721/1000000)⟩, ⟨128, true, (201343/500000)⟩, ⟨258, true, (340071/1000000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.barycentric ⟨(0,5,1), 7, 2,8, false⟩, [72, 15, 49, 101, 104, 7, 6], ⟨278, true, (309039/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,6, true⟩, [73, 16, 50, 102, 23, 22, 6], ⟨467, true, (156827/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 0,7, true⟩, [73, 63, 97, 100, 52, 45, 103], ⟨67, true, (125043/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 5,8, true⟩, [73, 92, 35, 101, 10, 33, 84], ⟨568, true, (494/3125)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 0,1, true⟩, [73, 25, 99, 100, 110, 15, 14], ⟨16, true, (82089/500000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 2,1, true⟩, [74, 26, 100, 101, 51, 13], ⟨126, true, (9523/62500)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 4,9, false⟩, [74, 89, 54, 7, 51, 30], ⟨479, true, (14451/125000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [59, 21, 5, 90, 91, 87, 42], ⟨579, true, (126657/1000000)⟩⟩]
def state13 : List Endpoint := [⟨579, true, (126657/1000000)⟩, ⟨479, true, (14451/125000)⟩, ⟨126, true, (9523/62500)⟩, ⟨16, true, (82089/500000)⟩, ⟨568, true, (494/3125)⟩, ⟨67, true, (125043/1000000)⟩, ⟨467, true, (156827/1000000)⟩, ⟨278, true, (309039/1000000)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def kept14 : List Endpoint := [⟨579, true, (126657/1000000)⟩, ⟨479, true, (14451/125000)⟩, ⟨126, true, (9523/62500)⟩, ⟨16, true, (82089/500000)⟩, ⟨568, true, (494/3125)⟩, ⟨67, true, (125043/1000000)⟩, ⟨467, true, (156827/1000000)⟩, ⟨278, true, (309039/1000000)⟩, ⟨267, true, (101199/1000000)⟩, ⟨247, true, (368091/1000000)⟩, ⟨567, true, (105903/1000000)⟩, ⟨368, true, (30459/250000)⟩, ⟨234, true, (121001/1000000)⟩, ⟨245, true, (14929/40000)⟩, ⟨14, true, (385473/1000000)⟩, ⟨24, true, (5883/20000)⟩, ⟨167, true, (1019/10000)⟩, ⟨157, true, (99341/1000000)⟩, ⟨257, true, (134073/1000000)⟩, ⟨279, true, (8893/62500)⟩, ⟨149, true, (9859/100000)⟩, ⟨129, true, (6181/62500)⟩, ⟨29, true, (106313/1000000)⟩, ⟨124, true, (70301/100000)⟩, ⟨469, false, (627687/1000000)⟩, ⟨146, false, (77947/125000)⟩, ⟨356, true, (149273/1000000)⟩, ⟨345, false, (470329/1000000)⟩, ⟨128, false, (2908323117/3465055000)⟩, ⟨259, false, (189/251)⟩, ⟨125, false, (26224608419/31500500000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨38, false, (141208199/251000000)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (52059629949/63001000000)⟩, ⟨24, false, (85552906496779/125500000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (3397296138403/13805000000000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (109791801/251000000)⟩, ⟨345, true, (31/251)⟩, ⟨268, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨28, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked14 : references state13 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 17, 19, 20, 22, 23, 24, 25, 32, 34, 42, 54, 59, 60, 69, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115] = some kept14 := by decide +kernel

def steps14 : List Step := [⟨.barycentric ⟨(4,9,6), 7, 0,2, false⟩, [24, 42, 1, 6, 15, 68, 22], ⟨27, true, (126129/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 0,1, true⟩, [25, 43, 2, 7, 15, 4, 64], ⟨17, true, (149443/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 2,1, true⟩, [26, 44, 3, 8, 25, 4, 23], ⟨127, true, (198251/1000000)⟩⟩, ⟨.polynomial 34, [11, 19], ⟨124, true, (709949/1000000)⟩⟩, ⟨.polynomial 35, [12, 46], ⟨249, true, (701049/1000000)⟩⟩, ⟨.polynomial 36, [70, 8, 57], ⟨13, true, (175089/500000)⟩⟩, ⟨.polynomial 37, [71, 11, 57], ⟨37, true, (311043/1000000)⟩⟩, ⟨.polynomial 38, [72, 69, 18], ⟨38, true, (76959/250000)⟩⟩]
def state14 : List Endpoint := [⟨38, true, (76959/250000)⟩, ⟨37, true, (311043/1000000)⟩, ⟨13, true, (175089/500000)⟩, ⟨249, true, (701049/1000000)⟩, ⟨124, true, (709949/1000000)⟩, ⟨127, true, (198251/1000000)⟩, ⟨17, true, (149443/1000000)⟩, ⟨27, true, (126129/1000000)⟩] ++ kept14
theorem checked14 : replayWithCorners facts clauses kept14 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.polynomial 39, [72, 6, 25], ⟨15, true, (42723/125000)⟩⟩, ⟨.polynomial 41, [70, 17, 60], ⟨237, true, (287199/1000000)⟩⟩, ⟨.polynomial 42, [42, 7, 56], ⟨247, false, (146311/250000)⟩⟩, ⟨.polynomial 44, [69, 68, 15], ⟨258, true, (4301/12500)⟩⟩, ⟨.polynomial 45, [30, 31, 12], ⟨259, true, (201509/500000)⟩⟩, ⟨.polynomial 47, [23, 13, 55], ⟨569, true, (8139/25000)⟩⟩, ⟨.polynomial 4, [73, 1, 9, 72, 47], ⟨269, true, (148809/1000000)⟩⟩, ⟨.polynomial 59, [11, 23, 74, 12, 4], ⟨126, true, (77133/500000)⟩⟩]
def state15 : List Endpoint := [⟨126, true, (77133/500000)⟩, ⟨269, true, (148809/1000000)⟩, ⟨569, true, (8139/25000)⟩, ⟨259, true, (201509/500000)⟩, ⟨258, true, (4301/12500)⟩, ⟨247, false, (146311/250000)⟩, ⟨237, true, (287199/1000000)⟩, ⟨15, true, (42723/125000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.polynomial 5, [82, 70, 8, 72, 56], ⟨358, true, (52811/500000)⟩⟩, ⟨.polynomial 49, [29, 65, 30, 71, 44], ⟨248, true, (3909/40000)⟩⟩, ⟨.polynomial 50, [14, 66, 0, 68, 51], ⟨148, true, (5659/50000)⟩⟩, ⟨.polynomial 8, [28, 39, 14, 65, 51], ⟨479, true, (28947/250000)⟩⟩, ⟨.polynomial 10, [89, 40, 83, 16, 57], ⟨129, true, (4993/50000)⟩⟩, ⟨.polynomial 12, [16, 65, 0, 68, 50], ⟨149, true, (49459/500000)⟩⟩, ⟨.polynomial 60, [18, 84, 3, 90, 4, 25, 50], ⟨46, true, (1379/12500)⟩⟩, ⟨.polynomial 51, [36, 21, 73, 22, 19, 87, 53], ⟨47, true, (20627/125000)⟩⟩]
def state16 : List Endpoint := [⟨47, true, (20627/125000)⟩, ⟨46, true, (1379/12500)⟩, ⟨149, true, (49459/500000)⟩, ⟨129, true, (4993/50000)⟩, ⟨479, true, (28947/250000)⟩, ⟨148, true, (5659/50000)⟩, ⟨248, true, (3909/40000)⟩, ⟨358, true, (52811/500000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.polynomial 17, [37, 76, 82, 79, 83, 77, 58], ⟨456, true, (37773/200000)⟩⟩, ⟨.polynomial 20, [91, 71, 89, 80, 18, 75, 62], ⟨357, true, (8523/50000)⟩⟩, ⟨.polynomial 52, [44, 7, 33, 76, 14, 72, 58], ⟨578, true, (97367/1000000)⟩⟩, ⟨.polynomial 21, [35, 5, 69, 23, 12, 73, 52], ⟨279, true, (2252/15625)⟩⟩, ⟨.polynomial 22, [43, 45, 24, 92, 97, 77, 65], ⟨257, true, (137977/1000000)⟩⟩, ⟨.polynomial 53, [42, 72, 76, 26, 16, 75, 60], ⟨157, true, (51699/500000)⟩⟩, ⟨.polynomial 23, [26, 72, 8, 38, 9, 36, 61], ⟨167, true, (104617/1000000)⟩⟩, ⟨.polynomial 54, [84, 93, 22, 42, 25, 35, 70], ⟨168, true, (83433/500000)⟩⟩]
def state17 : List Endpoint := [⟨168, true, (83433/500000)⟩, ⟨167, true, (104617/1000000)⟩, ⟨157, true, (51699/500000)⟩, ⟨257, true, (137977/1000000)⟩, ⟨279, true, (2252/15625)⟩, ⟨578, true, (97367/1000000)⟩, ⟨357, true, (8523/50000)⟩, ⟨456, true, (37773/200000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def steps18 : List Step := [⟨.polynomial 26, [100, 9, 91], ⟨24, true, (926/3125)⟩⟩, ⟨.polynomial 27, [9, 31, 79], ⟨14, true, (407459/1000000)⟩⟩, ⟨.polynomial 55, [98, 32, 4], ⟨15, true, (345841/1000000)⟩⟩, ⟨.polynomial 28, [94, 93, 10], ⟨245, true, (74973/200000)⟩⟩, ⟨.polynomial 29, [7, 33, 6], ⟨125, true, (219813/500000)⟩⟩, ⟨.polynomial 31, [8, 9, 37], ⟨259, true, (204381/500000)⟩⟩, ⟨.polynomial 56, [22, 95, 6], ⟨128, true, (103533/250000)⟩⟩, ⟨.polynomial 57, [85, 45, 8], ⟨146, true, (88611/250000)⟩⟩]
def state18 : List Endpoint := [⟨146, true, (88611/250000)⟩, ⟨128, true, (103533/250000)⟩, ⟨259, true, (204381/500000)⟩, ⟨125, true, (219813/500000)⟩, ⟨245, true, (74973/200000)⟩, ⟨15, true, (345841/1000000)⟩, ⟨14, true, (407459/1000000)⟩, ⟨24, true, (926/3125)⟩] ++ state17
theorem checked18 : replayWithCorners facts clauses state17 steps18 = some state18 := by
  decide +kernel

def kept19 : List Endpoint := [⟨146, true, (88611/250000)⟩, ⟨128, true, (103533/250000)⟩, ⟨259, true, (204381/500000)⟩, ⟨125, true, (219813/500000)⟩, ⟨245, true, (74973/200000)⟩, ⟨15, true, (345841/1000000)⟩, ⟨14, true, (407459/1000000)⟩, ⟨24, true, (926/3125)⟩, ⟨167, true, (104617/1000000)⟩, ⟨157, true, (51699/500000)⟩, ⟨257, true, (137977/1000000)⟩, ⟨279, true, (2252/15625)⟩, ⟨578, true, (97367/1000000)⟩, ⟨357, true, (8523/50000)⟩, ⟨456, true, (37773/200000)⟩, ⟨46, true, (1379/12500)⟩, ⟨149, true, (49459/500000)⟩, ⟨129, true, (4993/50000)⟩, ⟨479, true, (28947/250000)⟩, ⟨358, true, (52811/500000)⟩, ⟨126, true, (77133/500000)⟩, ⟨569, true, (8139/25000)⟩, ⟨258, true, (4301/12500)⟩, ⟨247, false, (146311/250000)⟩, ⟨237, true, (287199/1000000)⟩, ⟨38, true, (76959/250000)⟩, ⟨37, true, (311043/1000000)⟩, ⟨249, true, (701049/1000000)⟩, ⟨124, true, (709949/1000000)⟩, ⟨127, true, (198251/1000000)⟩, ⟨17, true, (149443/1000000)⟩, ⟨27, true, (126129/1000000)⟩, ⟨467, true, (156827/1000000)⟩, ⟨469, false, (627687/1000000)⟩, ⟨356, true, (149273/1000000)⟩, ⟨345, false, (470329/1000000)⟩, ⟨128, false, (2908323117/3465055000)⟩, ⟨259, false, (189/251)⟩, ⟨125, false, (26224608419/31500500000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨38, false, (141208199/251000000)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (52059629949/63001000000)⟩, ⟨24, false, (85552906496779/125500000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (3397296138403/13805000000000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (109791801/251000000)⟩, ⟨345, true, (31/251)⟩, ⟨268, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨28, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked19 : references state18 [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 12, 13, 14, 15, 17, 18, 19, 20, 23, 24, 26, 28, 29, 30, 32, 33, 35, 36, 37, 38, 39, 46, 64, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110] = some kept19 := by decide +kernel

def steps19 : List Step := [⟨.polynomial 32, [32, 18, 50], ⟨469, true, (73123/200000)⟩⟩, ⟨.polynomial 58, [25, 24], ⟨234, true, (7681/62500)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 3,8, false⟩, [51, 69, 17, 78, 27, 70, 64], ⟨368, true, (30577/250000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 5,7, false⟩, [49, 0, 73, 76, 75, 16, 15], ⟨567, true, (53263/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,4, false⟩, [48, 13, 34, 76, 11, 8, 32], ⟨247, true, (37239/100000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,6, false⟩, [49, 14, 35, 77, 81, 71, 25], ⟨267, true, (101633/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,8, false⟩, [50, 15, 36, 78, 81, 28, 7], ⟨278, true, (312777/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,6, true⟩, [51, 16, 37, 79, 22, 21, 7], ⟨467, true, (20313/125000)⟩⟩]
def state19 : List Endpoint := [⟨467, true, (20313/125000)⟩, ⟨278, true, (312777/1000000)⟩, ⟨267, true, (101633/1000000)⟩, ⟨247, true, (37239/100000)⟩, ⟨567, true, (53263/500000)⟩, ⟨368, true, (30577/250000)⟩, ⟨234, true, (7681/62500)⟩, ⟨469, true, (73123/200000)⟩] ++ kept19
theorem checked19 : replayWithCorners facts clauses kept19 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.barycentric ⟨(2,3,5), 6, 0,7, true⟩, [51, 42, 74, 77, 39, 34, 80], ⟨67, true, (126497/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 5,8, true⟩, [51, 69, 29, 78, 31, 28, 62], ⟨568, true, (159017/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 0,1, true⟩, [51, 24, 76, 77, 87, 16, 15], ⟨16, true, (84731/500000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 2,1, true⟩, [52, 25, 77, 78, 39, 14], ⟨126, true, (77471/500000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 2,9, true⟩, [53, 26, 78, 79, 39, 14], ⟨269, true, (149583/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 2,1, false⟩, [53, 67, 42, 8, 53], ⟨127, false, (82221/200000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 4,9, false⟩, [54, 68, 43, 9, 41, 30], ⟨479, true, (116411/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 4,1, true⟩, [54, 14, 2, 82, 55, 31], ⟨146, false, (77927/125000)⟩⟩]
def state20 : List Endpoint := [⟨146, false, (77927/125000)⟩, ⟨479, true, (116411/1000000)⟩, ⟨127, false, (82221/200000)⟩, ⟨269, true, (149583/1000000)⟩, ⟨126, true, (77471/500000)⟩, ⟨16, true, (84731/500000)⟩, ⟨568, true, (159017/1000000)⟩, ⟨67, true, (126497/1000000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.barycentric ⟨(4,1,6), 7, 0,2, false⟩, [0, 24, 8, 70, 23, 93, 92], ⟨27, true, (127119/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [1, 25, 9, 71, 72, 69, 38], ⟨579, true, (31923/250000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 0,1, true⟩, [51, 68, 3, 10, 24, 7, 89], ⟨17, true, (153771/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 2,1, true⟩, [52, 69, 4, 11, 47, 7, 36], ⟨127, true, (50117/250000)⟩⟩, ⟨.polynomial 34, [14, 28], ⟨124, true, (7131/10000)⟩⟩, ⟨.polynomial 35, [15, 71], ⟨249, true, (701483/1000000)⟩⟩, ⟨.polynomial 36, [95, 11, 82], ⟨13, true, (177731/500000)⟩⟩, ⟨.polynomial 37, [96, 14, 82], ⟨37, true, (312497/1000000)⟩⟩]
def state21 : List Endpoint := [⟨37, true, (312497/1000000)⟩, ⟨13, true, (177731/500000)⟩, ⟨249, true, (701483/1000000)⟩, ⟨124, true, (7131/10000)⟩, ⟨127, true, (50117/250000)⟩, ⟨17, true, (153771/1000000)⟩, ⟨579, true, (31923/250000)⟩, ⟨27, true, (127119/1000000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def kept22 : List Endpoint := [⟨37, true, (312497/1000000)⟩, ⟨13, true, (177731/500000)⟩, ⟨249, true, (701483/1000000)⟩, ⟨124, true, (7131/10000)⟩, ⟨127, true, (50117/250000)⟩, ⟨17, true, (153771/1000000)⟩, ⟨579, true, (31923/250000)⟩, ⟨27, true, (127119/1000000)⟩, ⟨146, false, (77927/125000)⟩, ⟨127, false, (82221/200000)⟩, ⟨16, true, (84731/500000)⟩, ⟨568, true, (159017/1000000)⟩, ⟨467, true, (20313/125000)⟩, ⟨278, true, (312777/1000000)⟩, ⟨267, true, (101633/1000000)⟩, ⟨247, true, (37239/100000)⟩, ⟨567, true, (53263/500000)⟩, ⟨368, true, (30577/250000)⟩, ⟨234, true, (7681/62500)⟩, ⟨245, true, (74973/200000)⟩, ⟨24, true, (926/3125)⟩, ⟨157, true, (51699/500000)⟩, ⟨257, true, (137977/1000000)⟩, ⟨279, true, (2252/15625)⟩, ⟨149, true, (49459/500000)⟩, ⟨469, false, (627687/1000000)⟩, ⟨356, true, (149273/1000000)⟩, ⟨345, false, (470329/1000000)⟩, ⟨128, false, (2908323117/3465055000)⟩, ⟨259, false, (189/251)⟩, ⟨125, false, (26224608419/31500500000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨38, false, (141208199/251000000)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (52059629949/63001000000)⟩, ⟨24, false, (85552906496779/125500000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (3397296138403/13805000000000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (109791801/251000000)⟩, ⟨345, true, (31/251)⟩, ⟨268, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨28, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked22 : references state21 [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 13, 14, 16, 17, 18, 19, 20, 21, 22, 28, 31, 33, 34, 35, 40, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102] = some kept22 := by decide +kernel

def steps22 : List Step := [⟨.polynomial 38, [65, 62, 17], ⟨38, true, (77077/250000)⟩⟩, ⟨.polynomial 39, [65, 6, 22], ⟨15, true, (350169/1000000)⟩⟩, ⟨.polynomial 41, [63, 16, 53], ⟨237, true, (287633/1000000)⟩⟩, ⟨.polynomial 42, [35, 7, 49], ⟨247, false, (583027/1000000)⟩⟩, ⟨.polynomial 44, [62, 61, 15], ⟨258, true, (345017/1000000)⟩⟩, ⟨.polynomial 45, [27, 28, 11], ⟨259, true, (409797/1000000)⟩⟩, ⟨.polynomial 47, [22, 12, 48], ⟨569, true, (163609/500000)⟩⟩, ⟨.polynomial 4, [66, 1, 9, 65, 40], ⟨269, true, (149781/1000000)⟩⟩]
def state22 : List Endpoint := [⟨269, true, (149781/1000000)⟩, ⟨569, true, (163609/500000)⟩, ⟨259, true, (409797/1000000)⟩, ⟨258, true, (345017/1000000)⟩, ⟨247, false, (583027/1000000)⟩, ⟨237, true, (287633/1000000)⟩, ⟨15, true, (350169/1000000)⟩, ⟨38, true, (77077/250000)⟩] ++ kept22
theorem checked22 : replayWithCorners facts clauses kept22 steps22 = some state22 := by
  decide +kernel

def steps23 : List Step := [⟨.polynomial 59, [11, 22, 67, 12, 4], ⟨126, true, (39071/250000)⟩⟩, ⟨.polynomial 5, [75, 63, 8, 65, 49], ⟨358, true, (26423/250000)⟩⟩, ⟨.polynomial 49, [28, 58, 29, 64, 37], ⟨248, true, (12303/125000)⟩⟩, ⟨.polynomial 50, [14, 59, 0, 61, 44], ⟨148, true, (11373/100000)⟩⟩, ⟨.polynomial 10, [81, 36, 75, 15, 49], ⟨129, true, (10029/100000)⟩⟩, ⟨.polynomial 61, [28, 56, 36, 59, 22], ⟨479, true, (58423/500000)⟩⟩, ⟨.polynomial 12, [16, 58, 1, 61, 43], ⟨149, true, (3961/40000)⟩⟩, ⟨.polynomial 60, [18, 77, 3, 83, 4, 25, 43], ⟨46, true, (55743/500000)⟩⟩]
def state23 : List Endpoint := [⟨46, true, (55743/500000)⟩, ⟨149, true, (3961/40000)⟩, ⟨479, true, (58423/500000)⟩, ⟨129, true, (10029/100000)⟩, ⟨148, true, (11373/100000)⟩, ⟨248, true, (12303/125000)⟩, ⟨358, true, (26423/250000)⟩, ⟨126, true, (39071/250000)⟩] ++ state22
theorem checked23 : replayWithCorners facts clauses state22 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.polynomial 51, [35, 21, 66, 23, 19, 80, 46], ⟨47, true, (83879/500000)⟩⟩, ⟨.polynomial 17, [36, 69, 75, 72, 76, 70, 51], ⟨456, true, (23637/125000)⟩⟩, ⟨.polynomial 20, [84, 64, 82, 73, 18, 68, 55], ⟨357, true, (170699/1000000)⟩⟩, ⟨.polynomial 52, [41, 7, 32, 69, 14, 65, 51], ⟨578, true, (12323/125000)⟩⟩, ⟨.polynomial 21, [34, 5, 62, 23, 12, 66, 28], ⟨279, true, (72433/500000)⟩⟩, ⟨.polynomial 22, [41, 42, 24, 85, 90, 70, 58], ⟨257, true, (140249/1000000)⟩⟩, ⟨.polynomial 53, [41, 65, 69, 26, 16, 68, 53], ⟨157, true, (52263/500000)⟩⟩, ⟨.polynomial 23, [26, 65, 8, 37, 10, 35, 54], ⟨167, true, (105739/1000000)⟩⟩]
def state24 : List Endpoint := [⟨167, true, (105739/1000000)⟩, ⟨157, true, (52263/500000)⟩, ⟨257, true, (140249/1000000)⟩, ⟨279, true, (72433/500000)⟩, ⟨578, true, (12323/125000)⟩, ⟨357, true, (170699/1000000)⟩, ⟨456, true, (23637/125000)⟩, ⟨47, true, (83879/500000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.polynomial 54, [77, 86, 22, 41, 25, 35, 63], ⟨168, true, (169553/1000000)⟩⟩, ⟨.polynomial 26, [93, 9, 84], ⟨24, true, (148743/500000)⟩⟩, ⟨.polynomial 27, [9, 31, 72], ⟨14, true, (414529/1000000)⟩⟩, ⟨.polynomial 55, [91, 32, 4], ⟨15, true, (351297/1000000)⟩⟩, ⟨.polynomial 28, [87, 86, 10], ⟨245, true, (46887/125000)⟩⟩, ⟨.polynomial 31, [7, 8, 35], ⟨259, true, (412807/1000000)⟩⟩, ⟨.polynomial 56, [21, 87, 5], ⟨128, true, (418837/1000000)⟩⟩, ⟨.polynomial 57, [77, 43, 7], ⟨146, true, (361243/1000000)⟩⟩]
def state25 : List Endpoint := [⟨146, true, (361243/1000000)⟩, ⟨128, true, (418837/1000000)⟩, ⟨259, true, (412807/1000000)⟩, ⟨245, true, (46887/125000)⟩, ⟨15, true, (351297/1000000)⟩, ⟨14, true, (414529/1000000)⟩, ⟨24, true, (148743/500000)⟩, ⟨168, true, (169553/1000000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def steps26 : List Step := [⟨.polynomial 32, [44, 18, 74], ⟨469, true, (7447/20000)⟩⟩, ⟨.polynomial 58, [30, 29], ⟨234, true, (24741/200000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 3,8, false⟩, [75, 93, 18, 102, 33, 94, 88], ⟨368, true, (122373/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 5,7, false⟩, [73, 0, 97, 100, 99, 16, 15], ⟨567, true, (106767/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,4, false⟩, [72, 13, 41, 100, 10, 7, 39], ⟨247, true, (374133/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,6, false⟩, [73, 14, 42, 101, 105, 95, 28], ⟨267, true, (101917/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,8, false⟩, [74, 15, 43, 102, 105, 33, 7], ⟨278, true, (62817/200000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,6, true⟩, [75, 16, 44, 103, 23, 21, 7], ⟨467, true, (164761/1000000)⟩⟩]
def state26 : List Endpoint := [⟨467, true, (164761/1000000)⟩, ⟨278, true, (62817/200000)⟩, ⟨267, true, (101917/1000000)⟩, ⟨247, true, (374133/1000000)⟩, ⟨567, true, (106767/1000000)⟩, ⟨368, true, (122373/1000000)⟩, ⟨234, true, (24741/200000)⟩, ⟨469, true, (7447/20000)⟩] ++ state25
theorem checked26 : replayWithCorners facts clauses state25 steps26 = some state26 := by
  decide +kernel

def kept27 : List Endpoint := [⟨467, true, (164761/1000000)⟩, ⟨278, true, (62817/200000)⟩, ⟨267, true, (101917/1000000)⟩, ⟨247, true, (374133/1000000)⟩, ⟨567, true, (106767/1000000)⟩, ⟨368, true, (122373/1000000)⟩, ⟨234, true, (24741/200000)⟩, ⟨469, true, (7447/20000)⟩, ⟨259, true, (412807/1000000)⟩, ⟨245, true, (46887/125000)⟩, ⟨15, true, (351297/1000000)⟩, ⟨14, true, (414529/1000000)⟩, ⟨24, true, (148743/500000)⟩, ⟨167, true, (105739/1000000)⟩, ⟨157, true, (52263/500000)⟩, ⟨257, true, (140249/1000000)⟩, ⟨279, true, (72433/500000)⟩, ⟨456, true, (23637/125000)⟩, ⟨149, true, (3961/40000)⟩, ⟨479, true, (58423/500000)⟩, ⟨129, true, (10029/100000)⟩, ⟨358, true, (26423/250000)⟩, ⟨126, true, (39071/250000)⟩, ⟨569, true, (163609/500000)⟩, ⟨258, true, (345017/1000000)⟩, ⟨247, false, (583027/1000000)⟩, ⟨37, true, (312497/1000000)⟩, ⟨249, true, (701483/1000000)⟩, ⟨124, true, (7131/10000)⟩, ⟨127, true, (50117/250000)⟩, ⟨27, true, (127119/1000000)⟩, ⟨469, false, (627687/1000000)⟩, ⟨356, true, (149273/1000000)⟩, ⟨345, false, (470329/1000000)⟩, ⟨128, false, (2908323117/3465055000)⟩, ⟨259, false, (189/251)⟩, ⟨125, false, (26224608419/31500500000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨38, false, (141208199/251000000)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (52059629949/63001000000)⟩, ⟨24, false, (85552906496779/125500000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (3397296138403/13805000000000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (109791801/251000000)⟩, ⟨345, true, (31/251)⟩, ⟨268, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨28, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked27 : references state26 [0, 1, 2, 3, 4, 5, 6, 7, 10, 11, 12, 13, 14, 16, 17, 18, 19, 22, 25, 26, 27, 30, 31, 33, 35, 36, 40, 42, 43, 44, 47, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110] = some kept27 := by decide +kernel

def steps27 : List Step := [⟨.barycentric ⟨(2,3,5), 6, 0,7, true⟩, [41, 32, 64, 67, 30, 26, 70], ⟨67, true, (126873/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 5,8, true⟩, [41, 59, 23, 68, 25, 22, 52], ⟨568, true, (159199/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 0,1, true⟩, [41, 19, 66, 67, 77, 13, 12], ⟨16, true, (3423/20000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 2,9, true⟩, [42, 20, 67, 68, 30, 11], ⟨269, true, (75093/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 2,1, false⟩, [42, 56, 33, 7, 42], ⟨127, false, (204681/500000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 2,1, true⟩, [30, 5, 7, 70, 33, 34], ⟨126, true, (156631/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 4,1, true⟩, [43, 13, 2, 71, 44, 24], ⟨146, false, (311401/500000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 0,2, false⟩, [0, 20, 7, 59, 19, 82, 81], ⟨27, true, (127717/1000000)⟩⟩]
def state27 : List Endpoint := [⟨27, true, (127717/1000000)⟩, ⟨146, false, (311401/500000)⟩, ⟨126, true, (156631/1000000)⟩, ⟨127, false, (204681/500000)⟩, ⟨269, true, (75093/500000)⟩, ⟨16, true, (3423/20000)⟩, ⟨568, true, (159199/1000000)⟩, ⟨67, true, (126873/1000000)⟩] ++ kept27
theorem checked27 : replayWithCorners facts clauses kept27 steps27 = some state27 := by
  decide +kernel

def steps28 : List Step := [⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [1, 21, 8, 60, 61, 58, 31], ⟨579, true, (63987/500000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 0,1, true⟩, [40, 57, 28, 9, 20, 6, 78], ⟨17, true, (77593/500000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 2,1, true⟩, [41, 58, 29, 10, 38, 4, 30], ⟨127, true, (201573/1000000)⟩⟩, ⟨.polynomial 34, [13, 24], ⟨124, true, (357253/500000)⟩⟩, ⟨.polynomial 35, [14, 60], ⟨249, true, (701767/1000000)⟩⟩, ⟨.polynomial 36, [84, 10, 71], ⟨13, true, (7143/20000)⟩⟩, ⟨.polynomial 37, [85, 13, 71], ⟨37, true, (312873/1000000)⟩⟩, ⟨.polynomial 38, [86, 83, 20], ⟨38, true, (308373/1000000)⟩⟩]
def state28 : List Endpoint := [⟨38, true, (308373/1000000)⟩, ⟨37, true, (312873/1000000)⟩, ⟨13, true, (7143/20000)⟩, ⟨249, true, (701767/1000000)⟩, ⟨124, true, (357253/500000)⟩, ⟨127, true, (201573/1000000)⟩, ⟨17, true, (77593/500000)⟩, ⟨579, true, (63987/500000)⟩] ++ state27
theorem checked28 : replayWithCorners facts clauses state27 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.polynomial 39, [86, 6, 30], ⟨15, true, (44089/125000)⟩⟩, ⟨.polynomial 41, [84, 19, 74], ⟨237, true, (287917/1000000)⟩⟩, ⟨.polynomial 42, [56, 7, 70], ⟨247, false, (290961/500000)⟩⟩, ⟨.polynomial 44, [83, 82, 17], ⟨258, true, (345199/1000000)⟩⟩, ⟨.polynomial 45, [35, 36, 11], ⟨259, true, (413089/1000000)⟩⟩, ⟨.polynomial 47, [25, 12, 69], ⟨569, true, (327741/1000000)⟩⟩, ⟨.polynomial 4, [87, 1, 9, 86, 61], ⟨269, true, (150263/1000000)⟩⟩, ⟨.polynomial 59, [11, 25, 88, 12, 4], ⟨126, true, (19669/125000)⟩⟩]
def state29 : List Endpoint := [⟨126, true, (19669/125000)⟩, ⟨269, true, (150263/1000000)⟩, ⟨569, true, (327741/1000000)⟩, ⟨259, true, (413089/1000000)⟩, ⟨258, true, (345199/1000000)⟩, ⟨247, false, (290961/500000)⟩, ⟨237, true, (287917/1000000)⟩, ⟨15, true, (44089/125000)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.polynomial 5, [96, 84, 8, 86, 70], ⟨358, true, (52851/500000)⟩⟩, ⟨.polynomial 49, [31, 79, 34, 85, 58], ⟨248, true, (98629/1000000)⟩⟩, ⟨.polynomial 50, [14, 80, 0, 82, 65], ⟨148, true, (28489/250000)⟩⟩, ⟨.polynomial 10, [102, 45, 96, 15, 70], ⟨129, true, (100477/1000000)⟩⟩, ⟨.polynomial 61, [31, 77, 44, 80, 23], ⟨479, true, (117907/1000000)⟩⟩, ⟨.polynomial 12, [16, 79, 1, 82, 64], ⟨149, true, (99083/1000000)⟩⟩, ⟨.polynomial 60, [18, 98, 3, 104, 4, 27, 64], ⟨46, true, (111907/1000000)⟩⟩, ⟨.polynomial 51, [40, 21, 87, 23, 19, 101, 67], ⟨47, true, (42171/250000)⟩⟩]
def state30 : List Endpoint := [⟨47, true, (42171/250000)⟩, ⟨46, true, (111907/1000000)⟩, ⟨149, true, (99083/1000000)⟩, ⟨479, true, (117907/1000000)⟩, ⟨129, true, (100477/1000000)⟩, ⟨148, true, (28489/250000)⟩, ⟨248, true, (98629/1000000)⟩, ⟨358, true, (52851/500000)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

def steps31 : List Step := [⟨.polynomial 17, [41, 90, 96, 93, 97, 91, 72], ⟨456, true, (189129/1000000)⟩⟩, ⟨.polynomial 20, [105, 85, 103, 94, 18, 89, 76], ⟨357, true, (4269/25000)⟩⟩, ⟨.polynomial 52, [49, 7, 35, 90, 14, 86, 72], ⟨578, true, (49559/500000)⟩⟩, ⟨.polynomial 21, [37, 5, 83, 23, 12, 87, 28], ⟨279, true, (29069/200000)⟩⟩, ⟨.polynomial 22, [48, 50, 24, 106, 111, 91, 79], ⟨257, true, (35257/250000)⟩⟩, ⟨.polynomial 53, [46, 86, 90, 26, 16, 89, 74], ⟨157, true, (105017/1000000)⟩⟩, ⟨.polynomial 23, [26, 86, 8, 40, 10, 38, 75], ⟨167, true, (5311/50000)⟩⟩, ⟨.polynomial 54, [98, 107, 22, 44, 25, 37, 84], ⟨168, true, (85157/500000)⟩⟩]
def state31 : List Endpoint := [⟨168, true, (85157/500000)⟩, ⟨167, true, (5311/50000)⟩, ⟨157, true, (105017/1000000)⟩, ⟨257, true, (35257/250000)⟩, ⟨279, true, (29069/200000)⟩, ⟨578, true, (49559/500000)⟩, ⟨357, true, (4269/25000)⟩, ⟨456, true, (189129/1000000)⟩] ++ state30
theorem checked31 : replayWithCorners facts clauses state30 steps31 = some state31 := by
  decide +kernel

def kept32 : List Endpoint := [⟨168, true, (85157/500000)⟩, ⟨167, true, (5311/50000)⟩, ⟨157, true, (105017/1000000)⟩, ⟨257, true, (35257/250000)⟩, ⟨279, true, (29069/200000)⟩, ⟨578, true, (49559/500000)⟩, ⟨357, true, (4269/25000)⟩, ⟨456, true, (189129/1000000)⟩, ⟨47, true, (42171/250000)⟩, ⟨46, true, (111907/1000000)⟩, ⟨149, true, (99083/1000000)⟩, ⟨479, true, (117907/1000000)⟩, ⟨129, true, (100477/1000000)⟩, ⟨358, true, (52851/500000)⟩, ⟨126, true, (19669/125000)⟩, ⟨569, true, (327741/1000000)⟩, ⟨258, true, (345199/1000000)⟩, ⟨247, false, (290961/500000)⟩, ⟨237, true, (287917/1000000)⟩, ⟨38, true, (308373/1000000)⟩, ⟨37, true, (312873/1000000)⟩, ⟨249, true, (701767/1000000)⟩, ⟨124, true, (357253/500000)⟩, ⟨127, true, (201573/1000000)⟩, ⟨17, true, (77593/500000)⟩, ⟨579, true, (63987/500000)⟩, ⟨27, true, (127717/1000000)⟩, ⟨467, true, (164761/1000000)⟩, ⟨469, false, (627687/1000000)⟩, ⟨356, true, (149273/1000000)⟩, ⟨345, false, (470329/1000000)⟩, ⟨128, false, (2908323117/3465055000)⟩, ⟨259, false, (189/251)⟩, ⟨125, false, (26224608419/31500500000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨38, false, (141208199/251000000)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (52059629949/63001000000)⟩, ⟨24, false, (85552906496779/125500000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (3397296138403/13805000000000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (109791801/251000000)⟩, ⟨345, true, (31/251)⟩, ⟨268, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨28, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked32 : references state31 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 15, 16, 18, 20, 21, 22, 24, 25, 27, 28, 29, 30, 31, 32, 40, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116] = some kept32 := by decide +kernel

def steps32 : List Step := [⟨.polynomial 26, [71, 9, 62], ⟨24, true, (297907/1000000)⟩⟩, ⟨.polynomial 27, [9, 25, 50], ⟨14, true, (41687/100000)⟩⟩, ⟨.polynomial 55, [69, 26, 4], ⟨15, true, (353203/1000000)⟩⟩, ⟨.polynomial 28, [65, 64, 10], ⟨245, true, (375129/1000000)⟩⟩, ⟨.polynomial 31, [7, 8, 29], ⟨259, true, (414347/1000000)⟩⟩, ⟨.polynomial 56, [19, 65, 5], ⟨128, true, (210333/500000)⟩⟩, ⟨.polynomial 57, [55, 33, 7], ⟨146, true, (363981/1000000)⟩⟩, ⟨.polynomial 32, [34, 18, 52], ⟨469, true, (93917/250000)⟩⟩]
def state32 : List Endpoint := [⟨469, true, (93917/250000)⟩, ⟨146, true, (363981/1000000)⟩, ⟨128, true, (210333/500000)⟩, ⟨259, true, (414347/1000000)⟩, ⟨245, true, (375129/1000000)⟩, ⟨15, true, (353203/1000000)⟩, ⟨14, true, (41687/100000)⟩, ⟨24, true, (297907/1000000)⟩] ++ kept32
theorem checked32 : replayWithCorners facts clauses kept32 steps32 = some state32 := by
  decide +kernel

def steps33 : List Step := [⟨.polynomial 58, [26, 25], ⟨234, true, (62069/500000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 3,8, false⟩, [53, 71, 18, 80, 28, 72, 66], ⟨368, true, (61191/500000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 5,7, false⟩, [51, 0, 75, 78, 77, 16, 15], ⟨567, true, (21373/200000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,4, false⟩, [50, 13, 35, 78, 10, 7, 33], ⟨247, true, (23423/62500)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,6, false⟩, [51, 14, 36, 79, 83, 73, 26], ⟨267, true, (102067/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,8, false⟩, [52, 15, 37, 80, 83, 29, 7], ⟨278, true, (314527/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,6, true⟩, [53, 16, 38, 81, 23, 21, 7], ⟨467, true, (10349/62500)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 0,7, true⟩, [53, 44, 76, 79, 41, 35, 82], ⟨67, true, (63519/500000)⟩⟩]
def state33 : List Endpoint := [⟨67, true, (63519/500000)⟩, ⟨467, true, (10349/62500)⟩, ⟨278, true, (314527/1000000)⟩, ⟨267, true, (102067/1000000)⟩, ⟨247, true, (23423/62500)⟩, ⟨567, true, (21373/200000)⟩, ⟨368, true, (61191/500000)⟩, ⟨234, true, (62069/500000)⟩] ++ state32
theorem checked33 : replayWithCorners facts clauses state32 steps33 = some state33 := by
  decide +kernel

def steps34 : List Step := [⟨.barycentric ⟨(2,3,1), 6, 5,8, true⟩, [53, 71, 30, 80, 32, 29, 64], ⟨568, true, (2488/15625)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 0,1, true⟩, [53, 24, 78, 79, 89, 15, 14], ⟨16, true, (85861/500000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 2,9, true⟩, [54, 25, 79, 80, 39, 13], ⟨269, true, (4701/31250)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 2,1, false⟩, [54, 68, 42, 7, 54], ⟨127, false, (408727/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 2,1, true⟩, [37, 5, 7, 82, 42, 43], ⟨126, true, (4923/31250)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 4,1, true⟩, [55, 13, 2, 83, 56, 31], ⟨146, false, (622549/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 0,2, false⟩, [0, 23, 7, 71, 21, 94, 93], ⟨27, true, (127961/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [1, 24, 8, 72, 73, 70, 38], ⟨579, true, (64033/500000)⟩⟩]
def state34 : List Endpoint := [⟨579, true, (64033/500000)⟩, ⟨27, true, (127961/1000000)⟩, ⟨146, false, (622549/1000000)⟩, ⟨126, true, (4923/31250)⟩, ⟨127, false, (408727/1000000)⟩, ⟨269, true, (4701/31250)⟩, ⟨16, true, (85861/500000)⟩, ⟨568, true, (2488/15625)⟩] ++ state33
theorem checked34 : replayWithCorners facts clauses state33 steps34 = some state34 := by
  decide +kernel

def steps35 : List Step := [⟨.barycentric ⟨(4,9,6), 7, 0,1, true⟩, [52, 69, 35, 9, 22, 6, 90], ⟨17, true, (38943/250000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 2,1, true⟩, [53, 70, 36, 10, 47, 4, 37], ⟨127, true, (202171/1000000)⟩⟩, ⟨.polynomial 34, [13, 27], ⟨124, true, (715137/1000000)⟩⟩, ⟨.polynomial 35, [14, 72], ⟨249, true, (701917/1000000)⟩⟩, ⟨.polynomial 36, [96, 10, 83], ⟨13, true, (178861/500000)⟩⟩, ⟨.polynomial 37, [97, 13, 83], ⟨37, true, (156519/500000)⟩⟩, ⟨.polynomial 38, [98, 95, 20], ⟨38, true, (154191/500000)⟩⟩, ⟨.polynomial 39, [98, 6, 33], ⟨15, true, (353789/1000000)⟩⟩]
def state35 : List Endpoint := [⟨15, true, (353789/1000000)⟩, ⟨38, true, (154191/500000)⟩, ⟨37, true, (156519/500000)⟩, ⟨13, true, (178861/500000)⟩, ⟨249, true, (701917/1000000)⟩, ⟨124, true, (715137/1000000)⟩, ⟨127, true, (202171/1000000)⟩, ⟨17, true, (38943/250000)⟩] ++ state34
theorem checked35 : replayWithCorners facts clauses state34 steps35 = some state35 := by
  decide +kernel

def kept36 : List Endpoint := [⟨15, true, (353789/1000000)⟩, ⟨38, true, (154191/500000)⟩, ⟨37, true, (156519/500000)⟩, ⟨13, true, (178861/500000)⟩, ⟨249, true, (701917/1000000)⟩, ⟨124, true, (715137/1000000)⟩, ⟨127, true, (202171/1000000)⟩, ⟨17, true, (38943/250000)⟩, ⟨579, true, (64033/500000)⟩, ⟨27, true, (127961/1000000)⟩, ⟨146, false, (622549/1000000)⟩, ⟨127, false, (408727/1000000)⟩, ⟨16, true, (85861/500000)⟩, ⟨568, true, (2488/15625)⟩, ⟨467, true, (10349/62500)⟩, ⟨278, true, (314527/1000000)⟩, ⟨267, true, (102067/1000000)⟩, ⟨247, true, (23423/62500)⟩, ⟨567, true, (21373/200000)⟩, ⟨368, true, (61191/500000)⟩, ⟨234, true, (62069/500000)⟩, ⟨245, true, (375129/1000000)⟩, ⟨24, true, (297907/1000000)⟩, ⟨157, true, (105017/1000000)⟩, ⟨257, true, (35257/250000)⟩, ⟨279, true, (29069/200000)⟩, ⟨149, true, (99083/1000000)⟩, ⟨469, false, (627687/1000000)⟩, ⟨356, true, (149273/1000000)⟩, ⟨345, false, (470329/1000000)⟩, ⟨128, false, (2908323117/3465055000)⟩, ⟨259, false, (189/251)⟩, ⟨125, false, (26224608419/31500500000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨38, false, (141208199/251000000)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (52059629949/63001000000)⟩, ⟨24, false, (85552906496779/125500000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (3397296138403/13805000000000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (109791801/251000000)⟩, ⟨345, true, (31/251)⟩, ⟨268, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨28, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked36 : references state35 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 14, 15, 17, 18, 19, 20, 21, 22, 23, 28, 31, 34, 35, 36, 42, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105] = some kept36 := by decide +kernel

def steps36 : List Step := [⟨.polynomial 41, [63, 16, 53], ⟨237, true, (288067/1000000)⟩⟩, ⟨.polynomial 42, [35, 7, 49], ⟨247, false, (145331/250000)⟩⟩, ⟨.polynomial 44, [62, 61, 15], ⟨258, true, (21577/62500)⟩⟩, ⟨.polynomial 45, [27, 28, 11], ⟨259, true, (414439/1000000)⟩⟩, ⟨.polynomial 47, [22, 12, 48], ⟨569, true, (327931/1000000)⟩⟩, ⟨.polynomial 4, [66, 1, 9, 65, 40], ⟨269, true, (30093/200000)⟩⟩, ⟨.polynomial 59, [11, 22, 67, 12, 4], ⟨126, true, (9869/62500)⟩⟩, ⟨.polynomial 5, [75, 63, 8, 65, 49], ⟨358, true, (13213/125000)⟩⟩]
def state36 : List Endpoint := [⟨358, true, (13213/125000)⟩, ⟨126, true, (9869/62500)⟩, ⟨269, true, (30093/200000)⟩, ⟨569, true, (327931/1000000)⟩, ⟨259, true, (414439/1000000)⟩, ⟨258, true, (21577/62500)⟩, ⟨247, false, (145331/250000)⟩, ⟨237, true, (288067/1000000)⟩] ++ kept36
theorem checked36 : replayWithCorners facts clauses kept36 steps36 = some state36 := by
  decide +kernel

def steps37 : List Step := [⟨.polynomial 49, [28, 58, 29, 64, 37], ⟨248, true, (49361/500000)⟩⟩, ⟨.polynomial 50, [14, 59, 0, 61, 44], ⟨148, true, (57029/500000)⟩⟩, ⟨.polynomial 10, [81, 36, 75, 15, 49], ⟨129, true, (50281/500000)⟩⟩, ⟨.polynomial 61, [28, 56, 36, 59, 22], ⟨479, true, (14793/125000)⟩⟩, ⟨.polynomial 12, [16, 58, 1, 61, 43], ⟨149, true, (12389/125000)⟩⟩, ⟨.polynomial 60, [18, 77, 3, 83, 4, 25, 43], ⟨46, true, (4483/40000)⟩⟩, ⟨.polynomial 51, [35, 21, 66, 23, 19, 80, 46], ⟨47, true, (169061/1000000)⟩⟩, ⟨.polynomial 17, [36, 69, 75, 72, 76, 70, 51], ⟨456, true, (189133/1000000)⟩⟩]
def state37 : List Endpoint := [⟨456, true, (189133/1000000)⟩, ⟨47, true, (169061/1000000)⟩, ⟨46, true, (4483/40000)⟩, ⟨149, true, (12389/125000)⟩, ⟨479, true, (14793/125000)⟩, ⟨129, true, (50281/500000)⟩, ⟨148, true, (57029/500000)⟩, ⟨248, true, (49361/500000)⟩] ++ state36
theorem checked37 : replayWithCorners facts clauses state36 steps37 = some state37 := by
  decide +kernel

def steps38 : List Step := [⟨.polynomial 20, [84, 64, 82, 73, 18, 68, 55], ⟨357, true, (170787/1000000)⟩⟩, ⟨.polynomial 52, [41, 7, 32, 69, 14, 65, 51], ⟨578, true, (49651/500000)⟩⟩, ⟨.polynomial 21, [34, 5, 62, 23, 12, 66, 28], ⟨279, true, (72779/500000)⟩⟩, ⟨.polynomial 22, [41, 42, 24, 85, 90, 70, 58], ⟨257, true, (141359/1000000)⟩⟩, ⟨.polynomial 53, [41, 65, 69, 26, 16, 68, 53], ⟨157, true, (26307/250000)⟩⟩, ⟨.polynomial 23, [26, 65, 8, 37, 10, 35, 54], ⟨167, true, (53209/500000)⟩⟩, ⟨.polynomial 54, [77, 86, 22, 41, 25, 35, 63], ⟨168, true, (34117/200000)⟩⟩, ⟨.polynomial 26, [93, 9, 84], ⟨24, true, (11923/40000)⟩⟩]
def state38 : List Endpoint := [⟨24, true, (11923/40000)⟩, ⟨168, true, (34117/200000)⟩, ⟨167, true, (53209/500000)⟩, ⟨157, true, (26307/250000)⟩, ⟨257, true, (141359/1000000)⟩, ⟨279, true, (72779/500000)⟩, ⟨578, true, (49651/500000)⟩, ⟨357, true, (170787/1000000)⟩] ++ state37
theorem checked38 : replayWithCorners facts clauses state37 steps38 = some state38 := by
  decide +kernel

def steps39 : List Step := [⟨.polynomial 27, [9, 31, 72], ⟨14, true, (417833/1000000)⟩⟩, ⟨.polynomial 55, [91, 32, 4], ⟨15, true, (177/500)⟩⟩, ⟨.polynomial 28, [87, 86, 10], ⟨245, true, (375133/1000000)⟩⟩, ⟨.polynomial 31, [7, 8, 35], ⟨259, true, (414983/1000000)⟩⟩, ⟨.polynomial 56, [21, 87, 5], ⟨128, true, (421489/1000000)⟩⟩, ⟨.polynomial 57, [77, 43, 7], ⟨146, true, (182501/500000)⟩⟩, ⟨.polynomial 32, [44, 18, 74], ⟨469, true, (11779/31250)⟩⟩, ⟨.polynomial 58, [30, 29], ⟨234, true, (124371/1000000)⟩⟩]
def state39 : List Endpoint := [⟨234, true, (124371/1000000)⟩, ⟨469, true, (11779/31250)⟩, ⟨146, true, (182501/500000)⟩, ⟨128, true, (421489/1000000)⟩, ⟨259, true, (414983/1000000)⟩, ⟨245, true, (375133/1000000)⟩, ⟨15, true, (177/500)⟩, ⟨14, true, (417833/1000000)⟩] ++ state38
theorem checked39 : replayWithCorners facts clauses state38 steps39 = some state39 := by
  decide +kernel

def steps40 : List Step := [⟨.barycentric ⟨(0,2,4), 6, 3,8, false⟩, [75, 93, 18, 102, 33, 94, 88], ⟨368, true, (122383/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 5,7, false⟩, [73, 0, 97, 100, 99, 16, 15], ⟨567, true, (1069/10000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,4, false⟩, [72, 13, 41, 100, 10, 7, 39], ⟨247, true, (375031/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,6, false⟩, [73, 14, 42, 101, 105, 95, 28], ⟨267, true, (20429/200000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,8, false⟩, [74, 15, 43, 102, 105, 33, 7], ⟨278, true, (31471/100000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,6, true⟩, [75, 16, 44, 103, 23, 21, 7], ⟨467, true, (82951/500000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 0,7, true⟩, [75, 66, 98, 101, 47, 40, 104], ⟨67, true, (127107/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 5,8, true⟩, [75, 93, 32, 102, 36, 31, 86], ⟨568, true, (79619/500000)⟩⟩]
def state40 : List Endpoint := [⟨568, true, (79619/500000)⟩, ⟨67, true, (127107/1000000)⟩, ⟨467, true, (82951/500000)⟩, ⟨278, true, (31471/100000)⟩, ⟨267, true, (20429/200000)⟩, ⟨247, true, (375031/1000000)⟩, ⟨567, true, (1069/10000)⟩, ⟨368, true, (122383/1000000)⟩] ++ state39
theorem checked40 : replayWithCorners facts clauses state39 steps40 = some state40 := by
  decide +kernel

def kept41 : List Endpoint := [⟨568, true, (79619/500000)⟩, ⟨67, true, (127107/1000000)⟩, ⟨467, true, (82951/500000)⟩, ⟨278, true, (31471/100000)⟩, ⟨267, true, (20429/200000)⟩, ⟨247, true, (375031/1000000)⟩, ⟨567, true, (1069/10000)⟩, ⟨368, true, (122383/1000000)⟩, ⟨234, true, (124371/1000000)⟩, ⟨469, true, (11779/31250)⟩, ⟨259, true, (414983/1000000)⟩, ⟨245, true, (375133/1000000)⟩, ⟨15, true, (177/500)⟩, ⟨14, true, (417833/1000000)⟩, ⟨24, true, (11923/40000)⟩, ⟨167, true, (53209/500000)⟩, ⟨157, true, (26307/250000)⟩, ⟨257, true, (141359/1000000)⟩, ⟨279, true, (72779/500000)⟩, ⟨456, true, (189133/1000000)⟩, ⟨149, true, (12389/125000)⟩, ⟨479, true, (14793/125000)⟩, ⟨129, true, (50281/500000)⟩, ⟨358, true, (13213/125000)⟩, ⟨569, true, (327931/1000000)⟩, ⟨247, false, (145331/250000)⟩, ⟨249, true, (701917/1000000)⟩, ⟨124, true, (715137/1000000)⟩, ⟨127, true, (202171/1000000)⟩, ⟨469, false, (627687/1000000)⟩, ⟨356, true, (149273/1000000)⟩, ⟨345, false, (470329/1000000)⟩, ⟨128, false, (2908323117/3465055000)⟩, ⟨259, false, (189/251)⟩, ⟨125, false, (26224608419/31500500000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨38, false, (141208199/251000000)⟩, ⟨35, false, (220/251)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (3397296138403/13805000000000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (109791801/251000000)⟩, ⟨268, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨28, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked41 : references state40 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 12, 13, 14, 15, 16, 18, 19, 20, 21, 24, 27, 28, 29, 32, 35, 38, 44, 45, 46, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 99, 100, 101, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112] = some kept41 := by decide +kernel

def steps41 : List Step := [⟨.barycentric ⟨(2,4,5), 6, 0,1, true⟩, [37, 19, 59, 60, 69, 13, 12], ⟨16, true, (4299/25000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 2,9, true⟩, [38, 20, 60, 61, 27, 11], ⟨269, true, (75269/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 2,1, false⟩, [38, 50, 30, 7, 38], ⟨127, false, (25529/62500)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 2,1, true⟩, [28, 5, 7, 63, 30, 31], ⟨126, true, (79/500)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 4,1, true⟩, [39, 13, 2, 64, 40, 24], ⟨146, false, (15561/25000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 0,2, false⟩, [0, 20, 7, 53, 19, 74, 73], ⟨27, true, (128061/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [1, 21, 8, 54, 55, 52, 30], ⟨579, true, (128101/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 0,1, true⟩, [36, 51, 28, 9, 20, 6, 70], ⟨17, true, (31203/200000)⟩⟩]
def state41 : List Endpoint := [⟨17, true, (31203/200000)⟩, ⟨579, true, (128101/1000000)⟩, ⟨27, true, (128061/1000000)⟩, ⟨146, false, (15561/25000)⟩, ⟨126, true, (79/500)⟩, ⟨127, false, (25529/62500)⟩, ⟨269, true, (75269/500000)⟩, ⟨16, true, (4299/25000)⟩] ++ kept41
theorem checked41 : replayWithCorners facts clauses kept41 steps41 = some state41 := by
  decide +kernel

def steps42 : List Step := [⟨.barycentric ⟨(4,9,6), 7, 2,1, true⟩, [37, 52, 29, 10, 35, 4, 30], ⟨127, true, (12653/62500)⟩⟩, ⟨.polynomial 34, [13, 24], ⟨124, true, (715413/1000000)⟩⟩, ⟨.polynomial 35, [14, 54], ⟨249, true, (140399/200000)⟩⟩, ⟨.polynomial 36, [76, 10, 65], ⟨13, true, (8949/25000)⟩⟩, ⟨.polynomial 37, [77, 13, 65], ⟨37, true, (313107/1000000)⟩⟩, ⟨.polynomial 38, [78, 75, 20], ⟨38, true, (308383/1000000)⟩⟩, ⟨.polynomial 39, [78, 6, 30], ⟨15, true, (354243/1000000)⟩⟩, ⟨.polynomial 41, [76, 19, 68], ⟨237, true, (57629/200000)⟩⟩]
def state42 : List Endpoint := [⟨237, true, (57629/200000)⟩, ⟨15, true, (354243/1000000)⟩, ⟨38, true, (308383/1000000)⟩, ⟨37, true, (313107/1000000)⟩, ⟨13, true, (8949/25000)⟩, ⟨249, true, (140399/200000)⟩, ⟨124, true, (715413/1000000)⟩, ⟨127, true, (12653/62500)⟩] ++ state41
theorem checked42 : replayWithCorners facts clauses state41 steps42 = some state42 := by
  decide +kernel

def steps43 : List Step := [⟨.polynomial 42, [52, 7, 64], ⟨247, false, (581047/1000000)⟩⟩, ⟨.polynomial 44, [76, 75, 17], ⟨258, true, (172619/500000)⟩⟩, ⟨.polynomial 45, [35, 36, 11], ⟨259, true, (207509/500000)⟩⟩, ⟨.polynomial 47, [25, 12, 63], ⟨569, true, (328001/1000000)⟩⟩, ⟨.polynomial 4, [80, 1, 9, 79, 57], ⟨269, true, (150553/1000000)⟩⟩, ⟨.polynomial 59, [11, 25, 81, 12, 4], ⟨126, true, (19771/125000)⟩⟩, ⟨.polynomial 49, [30, 72, 33, 78, 53], ⟨248, true, (6173/62500)⟩⟩, ⟨.polynomial 50, [13, 73, 0, 75, 60], ⟨148, true, (14263/125000)⟩⟩]
def state43 : List Endpoint := [⟨148, true, (14263/125000)⟩, ⟨248, true, (6173/62500)⟩, ⟨126, true, (19771/125000)⟩, ⟨269, true, (150553/1000000)⟩, ⟨569, true, (328001/1000000)⟩, ⟨259, true, (207509/500000)⟩, ⟨258, true, (172619/500000)⟩, ⟨247, false, (581047/1000000)⟩] ++ state42
theorem checked43 : replayWithCorners facts clauses state42 steps43 = some state43 := by
  decide +kernel

def steps44 : List Step := [⟨.polynomial 10, [93, 44, 87, 14, 65], ⟨129, true, (503/5000)⟩⟩, ⟨.polynomial 61, [30, 70, 43, 73, 22], ⟨479, true, (1852/15625)⟩⟩, ⟨.polynomial 12, [15, 72, 1, 75, 59], ⟨149, true, (49563/500000)⟩⟩, ⟨.polynomial 60, [17, 89, 3, 95, 4, 26, 59], ⟨46, true, (28037/250000)⟩⟩, ⟨.polynomial 51, [39, 20, 80, 22, 18, 92, 62], ⟨47, true, (169217/1000000)⟩⟩, ⟨.polynomial 17, [40, 83, 88, 86, 89, 84, 67], ⟨456, true, (94567/500000)⟩⟩, ⟨.polynomial 20, [96, 78, 94, 87, 17, 82, 71], ⟨357, true, (170799/1000000)⟩⟩, ⟨.polynomial 52, [48, 7, 34, 83, 13, 79, 67], ⟨578, true, (99379/1000000)⟩⟩]
def state44 : List Endpoint := [⟨578, true, (99379/1000000)⟩, ⟨357, true, (170799/1000000)⟩, ⟨456, true, (94567/500000)⟩, ⟨47, true, (169217/1000000)⟩, ⟨46, true, (28037/250000)⟩, ⟨149, true, (49563/500000)⟩, ⟨479, true, (1852/15625)⟩, ⟨129, true, (503/5000)⟩] ++ state43
theorem checked44 : replayWithCorners facts clauses state43 steps44 = some state44 := by
  decide +kernel

def steps45 : List Step := [⟨.polynomial 21, [36, 5, 76, 22, 11, 80, 27], ⟨279, true, (36413/250000)⟩⟩, ⟨.polynomial 22, [47, 49, 23, 97, 102, 84, 74], ⟨257, true, (283/2000)⟩⟩, ⟨.polynomial 53, [45, 79, 83, 25, 15, 82, 69], ⟨157, true, (105319/1000000)⟩⟩, ⟨.polynomial 23, [25, 79, 8, 39, 10, 37, 70], ⟨167, true, (53251/500000)⟩⟩, ⟨.polynomial 54, [91, 98, 21, 43, 24, 36, 79], ⟨168, true, (34139/200000)⟩⟩, ⟨.polynomial 26, [105, 9, 97], ⟨24, true, (74537/250000)⟩⟩, ⟨.polynomial 27, [9, 30, 86], ⟨14, true, (52279/125000)⟩⟩, ⟨.polynomial 55, [103, 31, 4], ⟨15, true, (177167/500000)⟩⟩]
def state45 : List Endpoint := [⟨15, true, (177167/500000)⟩, ⟨14, true, (52279/125000)⟩, ⟨24, true, (74537/250000)⟩, ⟨168, true, (34139/200000)⟩, ⟨167, true, (53251/500000)⟩, ⟨157, true, (105319/1000000)⟩, ⟨257, true, (283/2000)⟩, ⟨279, true, (36413/250000)⟩] ++ state44
theorem checked45 : replayWithCorners facts clauses state44 steps45 = some state45 := by
  decide +kernel

def kept46 : List Endpoint := [⟨15, true, (177167/500000)⟩, ⟨14, true, (52279/125000)⟩, ⟨24, true, (74537/250000)⟩, ⟨168, true, (34139/200000)⟩, ⟨167, true, (53251/500000)⟩, ⟨157, true, (105319/1000000)⟩, ⟨257, true, (283/2000)⟩, ⟨279, true, (36413/250000)⟩, ⟨578, true, (99379/1000000)⟩, ⟨357, true, (170799/1000000)⟩, ⟨456, true, (94567/500000)⟩, ⟨46, true, (28037/250000)⟩, ⟨149, true, (49563/500000)⟩, ⟨479, true, (1852/15625)⟩, ⟨129, true, (503/5000)⟩, ⟨126, true, (19771/125000)⟩, ⟨569, true, (328001/1000000)⟩, ⟨258, true, (172619/500000)⟩, ⟨247, false, (581047/1000000)⟩, ⟨237, true, (57629/200000)⟩, ⟨38, true, (308383/1000000)⟩, ⟨37, true, (313107/1000000)⟩, ⟨249, true, (140399/200000)⟩, ⟨124, true, (715413/1000000)⟩, ⟨127, true, (12653/62500)⟩, ⟨17, true, (31203/200000)⟩, ⟨579, true, (128101/1000000)⟩, ⟨27, true, (128061/1000000)⟩, ⟨467, true, (82951/500000)⟩, ⟨368, true, (122383/1000000)⟩, ⟨358, true, (13213/125000)⟩, ⟨469, false, (627687/1000000)⟩, ⟨356, true, (149273/1000000)⟩, ⟨345, false, (470329/1000000)⟩, ⟨128, false, (2908323117/3465055000)⟩, ⟨259, false, (189/251)⟩, ⟨125, false, (26224608419/31500500000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨38, false, (141208199/251000000)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (3397296138403/13805000000000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (109791801/251000000)⟩, ⟨268, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨28, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked46 : references state45 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 14, 15, 18, 20, 22, 23, 24, 26, 27, 29, 30, 31, 32, 33, 34, 42, 47, 63, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110] = some kept46 := by decide +kernel

def steps46 : List Step := [⟨.polynomial 28, [60, 59, 10], ⟨245, true, (187567/500000)⟩⟩, ⟨.polynomial 31, [7, 8, 27], ⟨259, true, (415253/1000000)⟩⟩, ⟨.polynomial 56, [17, 60, 5], ⟨128, true, (421863/1000000)⟩⟩, ⟨.polynomial 57, [52, 31, 7], ⟨146, true, (91351/250000)⟩⟩, ⟨.polynomial 32, [32, 17, 49], ⟨469, true, (37743/100000)⟩⟩, ⟨.polynomial 58, [24, 23], ⟨234, true, (124483/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 5,7, false⟩, [50, 35, 68, 71, 70, 15, 14], ⟨567, true, (21383/200000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,4, false⟩, [49, 12, 32, 71, 9, 6, 30], ⟨247, true, (46893/125000)⟩⟩]
def state46 : List Endpoint := [⟨247, true, (46893/125000)⟩, ⟨567, true, (21383/200000)⟩, ⟨234, true, (124483/1000000)⟩, ⟨469, true, (37743/100000)⟩, ⟨146, true, (91351/250000)⟩, ⟨128, true, (421863/1000000)⟩, ⟨259, true, (415253/1000000)⟩, ⟨245, true, (187567/500000)⟩] ++ kept46
theorem checked46 : replayWithCorners facts clauses kept46 steps46 = some state46 := by
  decide +kernel

def steps47 : List Step := [⟨.barycentric ⟨(0,5,1), 7, 2,6, false⟩, [50, 13, 33, 72, 76, 67, 23], ⟨267, true, (51091/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,8, false⟩, [51, 14, 34, 73, 76, 26, 6], ⟨278, true, (314789/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,6, true⟩, [52, 15, 35, 74, 21, 20, 6], ⟨467, true, (166033/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 0,7, true⟩, [52, 43, 70, 72, 38, 32, 75], ⟨67, true, (25427/200000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 5,8, true⟩, [52, 67, 27, 73, 29, 42, 60], ⟨568, true, (159239/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 0,1, true⟩, [52, 23, 72, 73, 82, 14, 13], ⟨16, true, (86029/500000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 2,9, true⟩, [53, 24, 73, 74, 36, 12], ⟨269, true, (30117/200000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 2,1, false⟩, [53, 64, 39, 7, 53], ⟨127, false, (408351/1000000)⟩⟩]
def state47 : List Endpoint := [⟨127, false, (408351/1000000)⟩, ⟨269, true, (30117/200000)⟩, ⟨16, true, (86029/500000)⟩, ⟨568, true, (159239/1000000)⟩, ⟨67, true, (25427/200000)⟩, ⟨467, true, (166033/1000000)⟩, ⟨278, true, (314789/1000000)⟩, ⟨267, true, (51091/500000)⟩] ++ state46
theorem checked47 : replayWithCorners facts clauses state46 steps47 = some state47 := by
  decide +kernel

def steps48 : List Step := [⟨.barycentric ⟨(2,4,7), 6, 2,1, true⟩, [34, 5, 7, 76, 39, 40], ⟨126, true, (79107/500000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 4,1, true⟩, [54, 12, 2, 77, 55, 29], ⟨146, false, (77799/125000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 0,2, false⟩, [0, 22, 7, 67, 20, 87, 86], ⟨27, true, (16013/125000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [1, 23, 8, 68, 69, 66, 35], ⟨579, true, (64057/500000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 0,1, true⟩, [51, 65, 33, 9, 21, 6, 83], ⟨17, true, (39029/250000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 2,1, true⟩, [52, 66, 34, 10, 44, 4, 35], ⟨127, true, (202571/1000000)⟩⟩, ⟨.polynomial 34, [13, 26], ⟨124, true, (357767/500000)⟩⟩, ⟨.polynomial 35, [14, 68], ⟨249, true, (43877/62500)⟩⟩]
def state48 : List Endpoint := [⟨249, true, (43877/62500)⟩, ⟨124, true, (357767/500000)⟩, ⟨127, true, (202571/1000000)⟩, ⟨17, true, (39029/250000)⟩, ⟨579, true, (64057/500000)⟩, ⟨27, true, (16013/125000)⟩, ⟨146, false, (77799/125000)⟩, ⟨126, true, (79107/500000)⟩] ++ state47
theorem checked48 : replayWithCorners facts clauses state47 steps48 = some state48 := by
  decide +kernel

def kept49 : List Endpoint := [⟨249, true, (43877/62500)⟩, ⟨124, true, (357767/500000)⟩, ⟨127, true, (202571/1000000)⟩, ⟨17, true, (39029/250000)⟩, ⟨579, true, (64057/500000)⟩, ⟨27, true, (16013/125000)⟩, ⟨146, false, (77799/125000)⟩, ⟨127, false, (408351/1000000)⟩, ⟨16, true, (86029/500000)⟩, ⟨568, true, (159239/1000000)⟩, ⟨67, true, (25427/200000)⟩, ⟨467, true, (166033/1000000)⟩, ⟨278, true, (314789/1000000)⟩, ⟨267, true, (51091/500000)⟩, ⟨247, true, (46893/125000)⟩, ⟨567, true, (21383/200000)⟩, ⟨234, true, (124483/1000000)⟩, ⟨245, true, (187567/500000)⟩, ⟨24, true, (74537/250000)⟩, ⟨157, true, (105319/1000000)⟩, ⟨257, true, (283/2000)⟩, ⟨279, true, (36413/250000)⟩, ⟨456, true, (94567/500000)⟩, ⟨149, true, (49563/500000)⟩, ⟨38, true, (308383/1000000)⟩, ⟨368, true, (122383/1000000)⟩, ⟨469, false, (627687/1000000)⟩, ⟨345, false, (470329/1000000)⟩, ⟨128, false, (2908323117/3465055000)⟩, ⟨259, false, (189/251)⟩, ⟨125, false, (26224608419/31500500000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨38, false, (141208199/251000000)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (109791801/251000000)⟩, ⟨268, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked49 : references state48 [0, 1, 2, 3, 4, 5, 6, 8, 10, 11, 12, 13, 14, 15, 16, 17, 18, 23, 26, 29, 30, 31, 34, 36, 44, 53, 55, 57, 58, 59, 60, 61, 62, 63, 66, 67, 68, 69, 70, 71, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 92, 93, 94] = some kept49 := by decide +kernel

def steps49 : List Step := [⟨.polynomial 37, [56, 10, 45], ⟨37, true, (62627/200000)⟩⟩, ⟨.polynomial 41, [53, 14, 46], ⟨237, true, (144091/500000)⟩⟩, ⟨.polynomial 42, [34, 4, 42], ⟨247, false, (145231/250000)⟩⟩, ⟨.polynomial 44, [53, 52, 12], ⟨258, true, (345239/1000000)⟩⟩, ⟨.polynomial 45, [24, 25, 8], ⟨259, true, (207633/500000)⟩⟩, ⟨.polynomial 47, [20, 9, 42], ⟨569, true, (328029/1000000)⟩⟩, ⟨.polynomial 4, [57, 1, 6, 56, 39], ⟨269, true, (2353/15625)⟩⟩, ⟨.polynomial 59, [8, 20, 58, 9, 4], ⟨126, true, (9893/62500)⟩⟩]
def state49 : List Endpoint := [⟨126, true, (9893/62500)⟩, ⟨269, true, (2353/15625)⟩, ⟨569, true, (328029/1000000)⟩, ⟨259, true, (207633/500000)⟩, ⟨258, true, (345239/1000000)⟩, ⟨247, false, (145231/250000)⟩, ⟨237, true, (144091/500000)⟩, ⟨37, true, (62627/200000)⟩] ++ kept49
theorem checked49 : replayWithCorners facts clauses kept49 steps49 = some state49 := by
  decide +kernel

def steps50 : List Step := [⟨.polynomial 49, [24, 50, 25, 55, 35], ⟨248, true, (98791/1000000)⟩⟩, ⟨.polynomial 50, [10, 51, 0, 53, 42], ⟨148, true, (28531/250000)⟩⟩, ⟨.polynomial 10, [69, 33, 64, 11, 45], ⟨129, true, (12577/125000)⟩⟩, ⟨.polynomial 61, [25, 49, 32, 51, 18], ⟨479, true, (7413/62500)⟩⟩, ⟨.polynomial 12, [12, 51, 1, 53, 41], ⟨149, true, (99133/1000000)⟩⟩, ⟨.polynomial 60, [14, 66, 3, 71, 4, 21, 41], ⟨46, true, (112179/1000000)⟩⟩, ⟨.polynomial 51, [31, 17, 58, 19, 15, 69, 44], ⟨47, true, (169283/1000000)⟩⟩, ⟨.polynomial 20, [72, 55, 70, 63, 14, 59, 50], ⟨357, true, (170803/1000000)⟩⟩]
def state50 : List Endpoint := [⟨357, true, (170803/1000000)⟩, ⟨47, true, (169283/1000000)⟩, ⟨46, true, (112179/1000000)⟩, ⟨149, true, (99133/1000000)⟩, ⟨479, true, (7413/62500)⟩, ⟨129, true, (12577/125000)⟩, ⟨148, true, (28531/250000)⟩, ⟨248, true, (98791/1000000)⟩] ++ state49
theorem checked50 : replayWithCorners facts clauses state49 steps50 = some state50 := by
  decide +kernel

def steps51 : List Step := [⟨.polynomial 52, [36, 6, 28, 60, 12, 56, 48], ⟨578, true, (24853/250000)⟩⟩, ⟨.polynomial 21, [30, 4, 54, 18, 10, 57, 23], ⟨279, true, (72847/500000)⟩⟩, ⟨.polynomial 22, [36, 37, 19, 73, 77, 61, 53], ⟨257, true, (141561/1000000)⟩⟩, ⟨.polynomial 53, [36, 57, 60, 21, 14, 59, 50], ⟨157, true, (52679/500000)⟩⟩, ⟨.polynomial 23, [21, 57, 7, 33, 9, 31, 51], ⟨167, true, (106537/1000000)⟩⟩, ⟨.polynomial 26, [79, 7, 72], ⟨24, true, (298179/1000000)⟩⟩, ⟨.polynomial 27, [7, 25, 62], ⟨14, true, (418399/1000000)⟩⟩, ⟨.polynomial 55, [78, 26, 3], ⟨15, true, (177237/500000)⟩⟩]
def state51 : List Endpoint := [⟨15, true, (177237/500000)⟩, ⟨14, true, (418399/1000000)⟩, ⟨24, true, (298179/1000000)⟩, ⟨167, true, (106537/1000000)⟩, ⟨157, true, (52679/500000)⟩, ⟨257, true, (141561/1000000)⟩, ⟨279, true, (72847/500000)⟩, ⟨578, true, (24853/250000)⟩] ++ state50
theorem checked51 : replayWithCorners facts clauses state50 steps51 = some state51 := by
  decide +kernel

def steps52 : List Step := [⟨.polynomial 31, [5, 6, 28], ⟨259, true, (415369/1000000)⟩⟩, ⟨.polynomial 57, [65, 36, 4], ⟨146, true, (36557/100000)⟩⟩, ⟨.polynomial 32, [37, 14, 63], ⟨469, true, (377641/1000000)⟩⟩, ⟨.polynomial 58, [25, 24], ⟨234, true, (62267/500000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 5,7, false⟩, [64, 53, 81, 84, 83, 12, 11], ⟨567, true, (106921/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,4, false⟩, [63, 9, 32, 84, 7, 46, 30], ⟨247, true, (46899/125000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,6, false⟩, [64, 10, 33, 85, 88, 80, 22], ⟨267, true, (102199/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,6, true⟩, [65, 11, 34, 86, 17, 53, 5], ⟨467, true, (166087/1000000)⟩⟩]
def state52 : List Endpoint := [⟨467, true, (166087/1000000)⟩, ⟨267, true, (102199/1000000)⟩, ⟨247, true, (46899/125000)⟩, ⟨567, true, (106921/1000000)⟩, ⟨234, true, (62267/500000)⟩, ⟨469, true, (377641/1000000)⟩, ⟨146, true, (36557/100000)⟩, ⟨259, true, (415369/1000000)⟩] ++ state51
theorem checked52 : replayWithCorners facts clauses state51 steps52 = some state52 := by
  decide +kernel

def kept53 : List Endpoint := [⟨467, true, (166087/1000000)⟩, ⟨267, true, (102199/1000000)⟩, ⟨247, true, (46899/125000)⟩, ⟨567, true, (106921/1000000)⟩, ⟨234, true, (62267/500000)⟩, ⟨469, true, (377641/1000000)⟩, ⟨259, true, (415369/1000000)⟩, ⟨15, true, (177237/500000)⟩, ⟨14, true, (418399/1000000)⟩, ⟨24, true, (298179/1000000)⟩, ⟨167, true, (106537/1000000)⟩, ⟨157, true, (52679/500000)⟩, ⟨257, true, (141561/1000000)⟩, ⟨279, true, (72847/500000)⟩, ⟨149, true, (99133/1000000)⟩, ⟨479, true, (7413/62500)⟩, ⟨129, true, (12577/125000)⟩, ⟨569, true, (328029/1000000)⟩, ⟨247, false, (145231/250000)⟩, ⟨249, true, (43877/62500)⟩, ⟨124, true, (357767/500000)⟩, ⟨127, true, (202571/1000000)⟩, ⟨245, true, (187567/500000)⟩, ⟨456, true, (94567/500000)⟩, ⟨38, true, (308383/1000000)⟩, ⟨469, false, (627687/1000000)⟩, ⟨345, false, (470329/1000000)⟩, ⟨128, false, (2908323117/3465055000)⟩, ⟨259, false, (189/251)⟩, ⟨125, false, (26224608419/31500500000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked53 : references state52 [0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 11, 12, 13, 14, 19, 20, 21, 26, 29, 32, 33, 34, 49, 54, 56, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 69, 70, 71, 72, 73, 74, 75, 76, 78, 79, 82, 83, 84, 85, 86, 87, 88, 90, 91, 92] = some kept53 := by decide +kernel

def steps53 : List Step := [⟨.barycentric ⟨(2,4,5), 6, 0,1, true⟩, [32, 23, 45, 46, 53, 8, 7], ⟨16, true, (1721/10000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 2,9, true⟩, [33, 24, 46, 47, 20, 7], ⟨269, true, (75303/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 2,1, false⟩, [33, 40, 23, 4, 33], ⟨127, false, (408303/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 2,1, true⟩, [21, 3, 4, 49, 23, 24], ⟨126, true, (158309/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 4,1, true⟩, [34, 9, 2, 50, 35, 18], ⟨146, false, (62237/100000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 0,2, false⟩, [0, 15, 5, 43, 14, 58, 57], ⟨27, true, (64061/500000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [1, 16, 6, 44, 45, 43, 23], ⟨579, true, (3203/25000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 0,1, true⟩, [32, 42, 22, 7, 15, 6, 56], ⟨17, true, (78079/500000)⟩⟩]
def state53 : List Endpoint := [⟨17, true, (78079/500000)⟩, ⟨579, true, (3203/25000)⟩, ⟨27, true, (64061/500000)⟩, ⟨146, false, (62237/100000)⟩, ⟨126, true, (158309/1000000)⟩, ⟨127, false, (408303/1000000)⟩, ⟨269, true, (75303/500000)⟩, ⟨16, true, (1721/10000)⟩] ++ kept53
theorem checked53 : replayWithCorners facts clauses kept53 steps53 = some state53 := by
  decide +kernel

def steps54 : List Step := [⟨.barycentric ⟨(4,9,6), 7, 2,1, true⟩, [33, 43, 23, 8, 28, 4, 24], ⟨127, true, (1621/8000)⟩⟩, ⟨.polynomial 34, [10, 19], ⟨124, true, (357793/500000)⟩⟩, ⟨.polynomial 35, [11, 45], ⟨249, true, (702049/1000000)⟩⟩, ⟨.polynomial 42, [42, 2, 49], ⟨247, false, (58087/100000)⟩⟩, ⟨.polynomial 45, [24, 25, 5], ⟨259, true, (3323/8000)⟩⟩, ⟨.polynomial 47, [16, 6, 48], ⟨569, true, (328041/1000000)⟩⟩, ⟨.polynomial 4, [60, 1, 3, 59, 46], ⟨269, true, (150609/1000000)⟩⟩, ⟨.polynomial 59, [5, 16, 61, 6, 3], ⟨126, true, (79171/500000)⟩⟩]
def state54 : List Endpoint := [⟨126, true, (79171/500000)⟩, ⟨269, true, (150609/1000000)⟩, ⟨569, true, (328041/1000000)⟩, ⟨259, true, (3323/8000)⟩, ⟨247, false, (58087/100000)⟩, ⟨249, true, (702049/1000000)⟩, ⟨124, true, (357793/500000)⟩, ⟨127, true, (1621/8000)⟩] ++ state53
theorem checked54 : replayWithCorners facts clauses state53 steps54 = some state54 := by
  decide +kernel

def steps55 : List Step := [⟨.polynomial 49, [20, 56, 38, 60, 42], ⟨248, true, (98801/1000000)⟩⟩, ⟨.polynomial 50, [7, 57, 0, 59, 49], ⟨148, true, (114133/1000000)⟩⟩, ⟨.polynomial 10, [71, 32, 67, 8, 52], ⟨129, true, (6289/62500)⟩⟩, ⟨.polynomial 61, [21, 55, 32, 57, 16], ⟨479, true, (118643/1000000)⟩⟩, ⟨.polynomial 12, [9, 57, 1, 59, 48], ⟨149, true, (1549/15625)⟩⟩, ⟨.polynomial 60, [11, 69, 3, 73, 4, 20, 48], ⟨46, true, (112193/1000000)⟩⟩, ⟨.polynomial 51, [44, 14, 64, 16, 12, 72, 51], ⟨47, true, (16931/100000)⟩⟩, ⟨.polynomial 21, [24, 2, 58, 13, 8, 61, 18], ⟨279, true, (145713/1000000)⟩⟩]
def state55 : List Endpoint := [⟨279, true, (145713/1000000)⟩, ⟨47, true, (16931/100000)⟩, ⟨46, true, (112193/1000000)⟩, ⟨149, true, (1549/15625)⟩, ⟨479, true, (118643/1000000)⟩, ⟨129, true, (6289/62500)⟩, ⟨148, true, (114133/1000000)⟩, ⟨248, true, (98801/1000000)⟩] ++ state54
theorem checked55 : replayWithCorners facts clauses state54 steps55 = some state55 := by
  decide +kernel

def steps56 : List Step := [⟨.polynomial 22, [33, 35, 14, 74, 77, 65, 58], ⟨257, true, (141587/1000000)⟩⟩, ⟨.polynomial 53, [47, 61, 64, 16, 12, 63, 55], ⟨157, true, (3293/31250)⟩⟩, ⟨.polynomial 23, [16, 61, 5, 27, 7, 26, 56], ⟨167, true, (106553/1000000)⟩⟩, ⟨.polynomial 26, [79, 5, 73], ⟨24, true, (298193/1000000)⟩⟩, ⟨.polynomial 27, [5, 20, 66], ⟨14, true, (104617/250000)⟩⟩, ⟨.polynomial 55, [79, 21, 3], ⟨15, true, (177267/500000)⟩⟩, ⟨.polynomial 31, [5, 6, 23], ⟨259, true, (20771/50000)⟩⟩, ⟨.polynomial 57, [69, 31, 4], ⟨146, true, (9141/25000)⟩⟩]
def state56 : List Endpoint := [⟨146, true, (9141/25000)⟩, ⟨259, true, (20771/50000)⟩, ⟨15, true, (177267/500000)⟩, ⟨14, true, (104617/250000)⟩, ⟨24, true, (298193/1000000)⟩, ⟨167, true, (106553/1000000)⟩, ⟨157, true, (3293/31250)⟩, ⟨257, true, (141587/1000000)⟩] ++ state55
theorem checked56 : replayWithCorners facts clauses state55 steps56 = some state56 := by
  decide +kernel

def kept57 : List Endpoint := [⟨146, true, (9141/25000)⟩, ⟨259, true, (20771/50000)⟩, ⟨15, true, (177267/500000)⟩, ⟨14, true, (104617/250000)⟩, ⟨24, true, (298193/1000000)⟩, ⟨167, true, (106553/1000000)⟩, ⟨157, true, (3293/31250)⟩, ⟨257, true, (141587/1000000)⟩, ⟨279, true, (145713/1000000)⟩, ⟨47, true, (16931/100000)⟩, ⟨46, true, (112193/1000000)⟩, ⟨149, true, (1549/15625)⟩, ⟨479, true, (118643/1000000)⟩, ⟨129, true, (6289/62500)⟩, ⟨126, true, (79171/500000)⟩, ⟨569, true, (328041/1000000)⟩, ⟨247, false, (58087/100000)⟩, ⟨249, true, (702049/1000000)⟩, ⟨124, true, (357793/500000)⟩, ⟨127, true, (1621/8000)⟩, ⟨17, true, (78079/500000)⟩, ⟨467, true, (166087/1000000)⟩, ⟨245, true, (187567/500000)⟩, ⟨456, true, (94567/500000)⟩, ⟨38, true, (308383/1000000)⟩, ⟨469, false, (627687/1000000)⟩, ⟨259, false, (189/251)⟩, ⟨125, false, (26224608419/31500500000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked57 : references state56 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 16, 18, 20, 21, 22, 23, 24, 32, 54, 55, 56, 57, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86] = some kept57 := by decide +kernel

def steps57 : List Step := [⟨.polynomial 32, [21, 12, 33], ⟨469, true, (37773/100000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,4, false⟩, [32, 7, 21, 48, 5, 23, 19], ⟨247, true, (375213/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,6, false⟩, [33, 8, 22, 49, 51, 44, 16], ⟨267, true, (102207/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,6, true⟩, [34, 9, 23, 50, 13, 26, 3], ⟨467, true, (166111/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 0,1, true⟩, [34, 27, 46, 47, 54, 7, 6], ⟨16, true, (172117/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 2,9, true⟩, [35, 28, 47, 48, 22, 6], ⟨269, true, (30123/200000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 2,1, false⟩, [35, 42, 25, 4, 35], ⟨127, false, (204141/500000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 2,1, true⟩, [23, 3, 4, 50, 25, 26], ⟨126, true, (9897/62500)⟩⟩]
def state57 : List Endpoint := [⟨126, true, (9897/62500)⟩, ⟨127, false, (204141/500000)⟩, ⟨269, true, (30123/200000)⟩, ⟨16, true, (172117/1000000)⟩, ⟨467, true, (166111/1000000)⟩, ⟨267, true, (102207/1000000)⟩, ⟨247, true, (375213/1000000)⟩, ⟨469, true, (37773/100000)⟩] ++ kept57
theorem checked57 : replayWithCorners facts clauses kept57 steps57 = some state57 := by
  decide +kernel

def steps58 : List Step := [⟨.barycentric ⟨(2,4,9), 6, 4,1, true⟩, [36, 7, 2, 51, 37, 19], ⟨146, false, (622361/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 0,2, false⟩, [0, 14, 5, 45, 13, 59, 58], ⟨27, true, (12813/100000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [1, 15, 6, 46, 47, 45, 25], ⟨579, true, (64061/500000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 0,1, true⟩, [36, 44, 23, 7, 14, 6, 57], ⟨17, true, (9761/62500)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 2,1, true⟩, [37, 45, 24, 8, 30, 4, 25], ⟨127, true, (4053/20000)⟩⟩, ⟨.polynomial 34, [10, 18], ⟨124, true, (71561/100000)⟩⟩, ⟨.polynomial 35, [11, 47], ⟨249, true, (702057/1000000)⟩⟩, ⟨.polynomial 36, [63, 10, 55], ⟨13, true, (358117/1000000)⟩⟩]
def state58 : List Endpoint := [⟨13, true, (358117/1000000)⟩, ⟨249, true, (702057/1000000)⟩, ⟨124, true, (71561/100000)⟩, ⟨127, true, (4053/20000)⟩, ⟨17, true, (9761/62500)⟩, ⟨579, true, (64061/500000)⟩, ⟨27, true, (12813/100000)⟩, ⟨146, false, (622361/1000000)⟩] ++ state57
theorem checked58 : replayWithCorners facts clauses state57 steps58 = some state58 := by
  decide +kernel

def steps59 : List Step := [⟨.polynomial 62, [25, 4, 52], ⟨14, true, (209243/500000)⟩⟩, ⟨.polynomial 42, [46, 4, 53], ⟨247, false, (116169/200000)⟩⟩, ⟨.polynomial 45, [25, 26, 7], ⟨259, true, (207711/500000)⟩⟩, ⟨.polynomial 4, [62, 0, 4, 61, 49], ⟨269, true, (18827/125000)⟩⟩, ⟨.polynomial 59, [6, 17, 63, 7, 2], ⟨126, true, (158367/1000000)⟩⟩, ⟨.polynomial 10, [71, 32, 67, 7, 53], ⟨129, true, (100627/1000000)⟩⟩, ⟨.polynomial 61, [20, 56, 30, 58, 15], ⟨479, true, (59329/500000)⟩⟩, ⟨.polynomial 12, [8, 58, 1, 60, 49], ⟨149, true, (99137/1000000)⟩⟩]
def state59 : List Endpoint := [⟨149, true, (99137/1000000)⟩, ⟨479, true, (59329/500000)⟩, ⟨129, true, (100627/1000000)⟩, ⟨126, true, (158367/1000000)⟩, ⟨269, true, (18827/125000)⟩, ⟨259, true, (207711/500000)⟩, ⟨247, false, (116169/200000)⟩, ⟨14, true, (209243/500000)⟩] ++ state58
theorem checked59 : replayWithCorners facts clauses state58 steps59 = some state59 := by
  decide +kernel

def kept60 : List Endpoint := [⟨149, true, (99137/1000000)⟩, ⟨479, true, (59329/500000)⟩, ⟨126, true, (158367/1000000)⟩, ⟨269, true, (18827/125000)⟩, ⟨259, true, (207711/500000)⟩, ⟨14, true, (209243/500000)⟩, ⟨13, true, (358117/1000000)⟩, ⟨249, true, (702057/1000000)⟩, ⟨124, true, (71561/100000)⟩, ⟨127, true, (4053/20000)⟩, ⟨17, true, (9761/62500)⟩, ⟨579, true, (64061/500000)⟩, ⟨27, true, (12813/100000)⟩, ⟨146, false, (622361/1000000)⟩, ⟨267, true, (102207/1000000)⟩, ⟨24, true, (298193/1000000)⟩, ⟨157, true, (3293/31250)⟩, ⟨245, true, (187567/500000)⟩, ⟨456, true, (94567/500000)⟩, ⟨38, true, (308383/1000000)⟩, ⟨125, false, (26224608419/31500500000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked60 : references state59 [0, 1, 3, 4, 5, 7, 8, 9, 10, 11, 12, 13, 14, 15, 21, 28, 30, 46, 47, 48, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 73, 74, 75] = some kept60 := by decide +kernel

def steps60 : List Step := [⟨.polynomial 51, [17, 10, 32, 12, 8, 40, 20], ⟨47, true, (84661/500000)⟩⟩, ⟨.polynomial 21, [15, 1, 27, 9, 4, 30, 14], ⟨279, true, (145721/1000000)⟩⟩, ⟨.polynomial 22, [17, 18, 10, 42, 44, 33, 27], ⟨257, true, (177/1250)⟩⟩, ⟨.polynomial 53, [20, 30, 33, 12, 7, 32, 24], ⟨157, true, (105383/1000000)⟩⟩, ⟨.polynomial 63, [19, 31, 9, 2, 46, 5, 26], ⟨79, true, (28451/250000)⟩⟩, ⟨.polynomial 27, [4, 15, 34], ⟨14, true, (209249/500000)⟩⟩, ⟨.polynomial 64, [46, 1, 17], ⟨59, true, (167463/500000)⟩⟩, ⟨.polynomial 65, [44, 9, 40], ⟨123, true, (344367/1000000)⟩⟩]
def state60 : List Endpoint := [⟨123, true, (344367/1000000)⟩, ⟨59, true, (167463/500000)⟩, ⟨14, true, (209249/500000)⟩, ⟨79, true, (28451/250000)⟩, ⟨157, true, (105383/1000000)⟩, ⟨257, true, (177/1250)⟩, ⟨279, true, (145721/1000000)⟩, ⟨47, true, (84661/500000)⟩] ++ kept60
theorem checked60 : replayWithCorners facts clauses kept60 steps60 = some state60 := by
  decide +kernel

def steps61 : List Step := [⟨.polynomial 31, [5, 6, 19], ⟨259, true, (415443/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,6, false⟩, [33, 5, 19, 49, 50, 44, 11], ⟨267, true, (10221/100000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 2,9, true⟩, [33, 28, 45, 46, 17, 1], ⟨269, true, (150619/1000000)⟩⟩]
def state61 : List Endpoint := [⟨269, true, (150619/1000000)⟩, ⟨267, true, (10221/100000)⟩, ⟨259, true, (415443/1000000)⟩] ++ state60
theorem checked61 : replayWithCorners facts clauses state60 steps61 = some state61 := by
  decide +kernel

def factor0 : Polynomial := [(1,[2, 11]), (-1,[0, 2]), (1,[0, 10]), ((-308383/1000000),[])]
def factor1 : Polynomial := [(1,[2, 5]), (-1,[0, 2]), ((-358117/1000000),[])]
def factor2 : Polynomial := [(1,[5]), (-1,[0]), ((-209249/500000),[])]
def factor3 : Polynomial := [(1,[4, 13]), (-1,[0, 4]), (-1,[12]), (1,[0, 12]), ((-167463/500000),[])]
def factor4 : Polynomial := [(1,[2, 5]), (-1,[1, 5]), ((-344367/1000000),[])]
def factor5 : Polynomial := [(1,[13]), (-1,[1, 13]), (-1,[3, 12]), (1,[1, 3]), ((-702057/1000000),[])]
def factor6 : Polynomial := [(1,[5]), (-1,[1, 5]), (1,[1, 3]), ((-71561/100000),[])]
def factor7 : Polynomial := [(1,[4, 13]), (-1,[1, 13]), (-1,[12]), (1,[1]), ((-415443/1000000),[])]
def factor8 : Polynomial := [(-1,[11]), (1,[2, 11]), (1,[3, 10]), (-1,[2, 3]), ((-93/1000),[])]
def factor9 : Polynomial := [(1,[2, 7]), (-1,[1, 7]), ((-93/1000),[])]
def factor10 : Polynomial := [(-1,[2, 7]), (-1,[5, 6]), (1,[2, 5]), ((-93/1000),[])]
def factor11 : Polynomial := [(1,[6, 13]), (-1,[1, 13]), (-1,[7, 12]), (1,[1, 7]), ((-150619/1000000),[])]
def factor12 : Polynomial := [(1,[8, 13]), (-1,[1, 13]), (-1,[9, 12]), (1,[1, 9]), ((-145721/1000000),[])]
def factor13 : Polynomial := [(1,[6, 9]), (-1,[1, 9]), (-1,[7, 8]), (1,[1, 7]), ((-10221/100000),[])]
def factor14 : Polynomial := [(1,[4, 9]), (-1,[0, 4]), (-1,[8]), (1,[0, 8]), ((-93/1000),[])]
def factor15 : Polynomial := [(1,[6, 11]), (-1,[0, 6]), (-1,[7, 10]), (1,[0, 10]), ((-93/1000),[])]
def factor16 : Polynomial := [(1,[2]),(-1,[4])]
def factor17 : Polynomial := [(1,[0, 2]), (-1,[0, 1]), ((-93/1000),[])]
def factor18 : Polynomial := [(1,[4]), (-1,[12]), (-1,[3, 4]), (1,[3, 12]), ((-93/1000),[])]
def factor19 : Polynomial := [(1,[4]), (-1,[12]), (-1,[4, 5]), (1,[5, 12]), ((-93/1000),[])]
def factor20 : Polynomial := [(1,[5, 12]), (-1,[0, 12]), ((-93/1000),[])]
def factor21 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor22 : Polynomial := [(1,[4]),(-1,[3])]
def factor23 : Polynomial := [(1,[3]),(-1,[3,1]),(-93/250,[])]
def factor24 : Polynomial := [(-1,[0, 1]), (1,[0, 2]), ((-93/1000),[])]
def factor25 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor26 : Polynomial := [(1,[5, 12]), (-1,[0, 12]), ((-93/1000),[])]
def factor27 : Polynomial := [(1,[4, 13]), (1,[5, 12]), (-1,[4, 5]), (-1,[12]), ((-93/1000),[])]
def factor28 : Polynomial := [(-1,[9]), (-1,[5, 8]), (1,[5]), (1,[3, 8]), ((-93/1000),[])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13, factor14, factor15, factor16, factor17, factor18, factor19, factor20, factor21, factor22, factor23, factor24, factor25, factor26, factor27, factor28]
theorem coordinateFactors_hold (p : MixedPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state61, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
  · have he := hb (⟨38, true, (308383/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,8) true hs (by decide) (by decide +kernel)
    change (((308383/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,8)) at he
    rw [← hsg] at he
    unfold factor0
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨13, true, (358117/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,1) true hs (by decide) (by decide +kernel)
    change (((358117/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,1)) at he
    rw [← hsg] at he
    unfold factor1
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨14, true, (209249/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,1) true hs (by decide) (by decide +kernel)
    change (((209249/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,1)) at he
    rw [← hsg] at he
    unfold factor2
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨59, true, (167463/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,5,9) true hs (by decide) (by decide +kernel)
    change (((167463/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,5,9)) at he
    rw [← hsg] at he
    unfold factor3
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨123, true, (344367/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,1) true hs (by decide) (by decide +kernel)
    change (((344367/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,1)) at he
    rw [← hsg] at he
    unfold factor4
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨249, true, (702057/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,9) true hs (by decide) (by decide +kernel)
    change (((702057/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,9)) at he
    rw [← hsg] at he
    unfold factor5
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨124, true, (71561/100000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,1) true hs (by decide) (by decide +kernel)
    change (((71561/100000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,1)) at he
    rw [← hsg] at he
    unfold factor6
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨259, true, (415443/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,5,9) true hs (by decide) (by decide +kernel)
    change (((415443/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,5,9)) at he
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
  · have he := hb (⟨269, true, (150619/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,6,9) true hs (by decide) (by decide +kernel)
    change (((150619/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,6,9)) at he
    rw [← hsg] at he
    unfold factor11
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨279, true, (145721/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,7,9) true hs (by decide) (by decide +kernel)
    change (((145721/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,7,9)) at he
    rw [← hsg] at he
    unfold factor12
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨267, true, (10221/100000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,6,7) true hs (by decide) (by decide +kernel)
    change (((10221/100000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,6,7)) at he
    rw [← hsg] at he
    unfold factor13
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨57, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,5,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,5,7)) at he
    rw [← hsg] at he
    unfold factor14
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨68, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,6,8) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,6,8)) at he
    rw [← hsg] at he
    unfold factor15
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.2.2
    unfold factor16
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.projected_budgets.2.t2
    unfold factor17
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t6
    unfold factor18
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t7
    unfold factor19
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t8
    unfold factor20
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t1
    unfold factor21
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.contact_order
    unfold factor22
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.simple_cap_costs.1
    unfold factor23
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    nlinarith only [he]
  · have he := hb (⟨23, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,3) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,3)) at he
    rw [← hsg] at he
    unfold factor24
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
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
  · have he := hb (⟨147, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,7)) at he
    rw [← hsg] at he
    unfold factor28
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]

def terminalBox : Box := [((31429/250000),(91203/200000)), ((124237/1000000),(117809/250000)), ((134901/250000),(431959/500000)), ((106193/250000),(431959/500000)), ((134901/250000),(431959/500000)), ((291229/500000),(218571/250000)), ((55711/200000),(633369/1000000)), ((31429/250000),(87749/200000)), ((134941/500000),(67497/125000)), ((505873/1000000),(778919/1000000)), ((29743/40000),1), ((18161/100000),(31657/55000)), ((124237/1000000),(224787/500000)), ((94993/125000),1)]

def box0 : Box := [((31/251),(457997/1000000)), ((31/251),(483603/1000000)), ((529671/1000000),(220/251)), ((23343/55000),(220/251)), ((529671/1000000),(220/251)), ((542003/1000000),(220/251)), ((255929/1000000),(161721/250000)), ((31/251),(514461/1000000)), ((105287/500000),(110777/200000)), ((55023/125000),(156699/200000)), ((702049/1000000),1), ((8229/50000),(31657/55000)), ((31/251),(247187/500000)), ((748327/1000000),1)]
def cutGroup0 : List Cut := [⟨0,11,true,(8229/50000)⟩, ⟨1,0,false,(116979/250000)⟩, ⟨1,5,true,(133021/250000)⟩, ⟨2,0,false,(457997/1000000)⟩, ⟨2,5,true,(542003/1000000)⟩, ⟨3,12,false,(247187/500000)⟩, ⟨4,1,false,(483603/1000000)⟩, ⟨5,13,true,(748327/1000000)⟩]
theorem cutCheck0 : refineBox coordinateFactors BoundsRpmppm.Stage1.terminalBox cutGroup0 = some box0 := by
  decide +kernel

def box1 : Box := [((31/251),(457997/1000000)), ((31/251),(483603/1000000)), ((529671/1000000),(869367/1000000)), ((23343/55000),(220/251)), ((134737/250000),(220/251)), ((282471/500000),(220/251)), ((255929/1000000),(639589/1000000)), ((7793/62500),(511493/1000000)), ((105287/500000),(110777/200000)), ((55023/125000),(156699/200000)), ((724089/1000000),1), ((8229/50000),(31657/55000)), ((31/251),(115263/250000)), ((748327/1000000),1)]
def cutGroup1 : List Cut := [⟨6,5,true,(282471/500000)⟩, ⟨7,4,true,(134737/250000)⟩, ⟨7,12,false,(115263/250000)⟩, ⟨8,2,false,(869367/1000000)⟩, ⟨8,10,true,(724089/1000000)⟩, ⟨9,7,true,(7793/62500)⟩, ⟨10,6,false,(639589/1000000)⟩, ⟨10,7,false,(511493/1000000)⟩]
theorem cutCheck1 : refineBox coordinateFactors box0 cutGroup1 = some box1 := by
  decide +kernel

def box2 : Box := [((7793/62500),(457997/1000000)), ((31/251),(483603/1000000)), ((134737/250000),(869367/1000000)), ((23343/55000),(220/251)), ((134737/250000),(869367/1000000)), ((282471/500000),(220/251)), ((5543/20000),(639589/1000000)), ((7793/62500),(440203/1000000)), ((134613/500000),(110777/200000)), ((124709/250000),(156699/200000)), ((724089/1000000),1), ((8229/50000),(31657/55000)), ((31/251),(115263/250000)), ((748327/1000000),1)]
def cutGroup2 : List Cut := [⟨11,6,true,(68531/250000)⟩, ⟨12,8,true,(134613/500000)⟩, ⟨13,6,true,(5543/20000)⟩, ⟨14,9,true,(124709/250000)⟩, ⟨15,7,false,(440203/1000000)⟩, ⟨16,2,true,(134737/250000)⟩, ⟨16,4,false,(869367/1000000)⟩, ⟨17,0,true,(7793/62500)⟩]
theorem cutCheck2 : refineBox coordinateFactors box1 cutGroup2 = some box2 := by
  decide +kernel

def box3 : Box := [((124753/1000000),(457997/1000000)), ((123907/1000000),(483603/1000000)), ((134737/250000),(869367/1000000)), ((424607/1000000),(869367/1000000)), ((134737/250000),(869367/1000000)), ((282471/500000),(54707/62500)), ((5543/20000),(639589/1000000)), ((7793/62500),(440203/1000000)), ((134613/500000),(110777/200000)), ((124709/250000),(156699/200000)), ((724089/1000000),1), ((8229/50000),(31657/55000)), ((15487/125000),(115263/250000)), ((748327/1000000),1)]
def cutGroup3 : List Cut := [⟨18,3,false,(54707/62500)⟩, ⟨19,5,false,(54707/62500)⟩, ⟨20,12,true,(15487/125000)⟩, ⟨21,1,true,(15487/125000)⟩, ⟨22,3,false,(869367/1000000)⟩, ⟨23,3,true,(424607/1000000)⟩, ⟨24,0,true,(124753/1000000)⟩, ⟨25,1,true,(123907/1000000)⟩]
theorem cutCheck3 : refineBox coordinateFactors box2 cutGroup3 = some box3 := by
  decide +kernel

def box4 : Box := [((124753/1000000),(228407/500000)), ((123907/1000000),(95189/200000)), ((134737/250000),(869367/1000000)), ((424607/1000000),(869367/1000000)), ((10787/20000),(869367/1000000)), ((17999/31250),(54707/62500)), ((5543/20000),(639589/1000000)), ((7793/62500),(440203/1000000)), ((134613/500000),(110777/200000)), ((124709/250000),(156699/200000)), ((724089/1000000),1), ((180393/1000000),(31657/55000)), ((123907/1000000),(113481/250000)), ((377829/500000),1)]
def cutGroup4 : List Cut := [⟨0,11,true,(180393/1000000)⟩, ⟨2,0,false,(228407/500000)⟩, ⟨26,12,true,(123907/1000000)⟩, ⟨4,1,false,(95189/200000)⟩, ⟨5,13,true,(377829/500000)⟩, ⟨6,5,true,(17999/31250)⟩, ⟨7,4,true,(10787/20000)⟩, ⟨7,12,false,(113481/250000)⟩]
theorem cutCheck4 : refineBox coordinateFactors box3 cutGroup4 = some box4 := by
  decide +kernel

def box5 : Box := [((124753/1000000),(228407/500000)), ((123907/1000000),(95189/200000)), ((134737/250000),(865017/1000000)), ((424607/1000000),(869367/1000000)), ((10787/20000),(869367/1000000)), ((17999/31250),(175049/200000)), ((2777/10000),(634741/1000000)), ((125487/1000000),(440203/1000000)), ((67407/250000),(110777/200000)), ((124709/250000),(780661/1000000)), ((74159/100000),1), ((180393/1000000),(31657/55000)), ((123907/1000000),(113481/250000)), ((377829/500000),1)]
def cutGroup5 : List Cut := [⟨8,2,false,(865017/1000000)⟩, ⟨8,10,true,(74159/100000)⟩, ⟨27,5,false,(175049/200000)⟩, ⟨9,7,true,(125487/1000000)⟩, ⟨10,6,false,(634741/1000000)⟩, ⟨12,8,true,(67407/250000)⟩, ⟨13,6,true,(2777/10000)⟩, ⟨28,9,false,(780661/1000000)⟩]
theorem cutCheck5 : refineBox coordinateFactors box4 cutGroup5 = some box5 := by
  decide +kernel

def box6 : Box := [((125487/1000000),(228407/500000)), ((123907/1000000),(95189/200000)), ((10787/20000),(865017/1000000)), ((424607/1000000),(869367/1000000)), ((10787/20000),(865017/1000000)), ((17999/31250),(874513/1000000)), ((2777/10000),(634741/1000000)), ((125487/1000000),(439201/1000000)), ((67407/250000),(272623/500000)), ((503179/1000000),(780661/1000000)), ((74159/100000),1), ((180393/1000000),(31657/55000)), ((124161/1000000),(113481/250000)), ((377829/500000),1)]
def cutGroup6 : List Cut := [⟨14,8,false,(272623/500000)⟩, ⟨14,9,true,(503179/1000000)⟩, ⟨15,7,false,(439201/1000000)⟩, ⟨16,2,true,(10787/20000)⟩, ⟨16,4,false,(865017/1000000)⟩, ⟨17,0,true,(125487/1000000)⟩, ⟨19,5,false,(874513/1000000)⟩, ⟨20,12,true,(124161/1000000)⟩]
theorem cutCheck6 : refineBox coordinateFactors box5 cutGroup6 = some box6 := by
  decide +kernel

def box7 : Box := [((12553/100000),(91203/200000)), ((124161/1000000),(117809/250000)), ((10787/20000),(865017/1000000)), ((84947/200000),(865017/1000000)), ((10787/20000),(865017/1000000)), ((17999/31250),(874513/1000000)), ((2777/10000),(634741/1000000)), ((125487/1000000),(439201/1000000)), ((67407/250000),(272623/500000)), ((503179/1000000),(780661/1000000)), ((74159/100000),1), ((18161/100000),(31657/55000)), ((124161/1000000),(113481/250000)), ((94993/125000),1)]
def cutGroup7 : List Cut := [⟨21,1,true,(124161/1000000)⟩, ⟨22,3,false,(865017/1000000)⟩, ⟨23,3,true,(84947/200000)⟩, ⟨24,0,true,(12553/100000)⟩, ⟨0,11,true,(18161/100000)⟩, ⟨2,0,false,(91203/200000)⟩, ⟨4,1,false,(117809/250000)⟩, ⟨5,13,true,(94993/125000)⟩]
theorem cutCheck7 : refineBox coordinateFactors box6 cutGroup7 = some box7 := by
  decide +kernel

def box8 : Box := [((12553/100000),(91203/200000)), ((124161/1000000),(117809/250000)), ((10787/20000),(431959/500000)), ((84947/200000),(865017/1000000)), ((134901/250000),(865017/1000000)), ((291229/500000),(87447/100000)), ((2777/10000),(633369/1000000)), ((31429/250000),(439201/1000000)), ((67407/250000),(272623/500000)), ((503179/1000000),(780661/1000000)), ((29743/40000),1), ((18161/100000),(31657/55000)), ((124161/1000000),(224787/500000)), ((94993/125000),1)]
def cutGroup8 : List Cut := [⟨6,5,true,(291229/500000)⟩, ⟨7,4,true,(134901/250000)⟩, ⟨7,12,false,(224787/500000)⟩, ⟨8,2,false,(431959/500000)⟩, ⟨8,10,true,(29743/40000)⟩, ⟨27,5,false,(87447/100000)⟩, ⟨9,7,true,(31429/250000)⟩, ⟨10,6,false,(633369/1000000)⟩]
theorem cutCheck8 : refineBox coordinateFactors box7 cutGroup8 = some box8 := by
  decide +kernel

def box9 : Box := [((12553/100000),(91203/200000)), ((124161/1000000),(117809/250000)), ((134901/250000),(431959/500000)), ((84947/200000),(865017/1000000)), ((134901/250000),(431959/500000)), ((291229/500000),(87447/100000)), ((55711/200000),(633369/1000000)), ((31429/250000),(87749/200000)), ((134941/500000),(67497/125000)), ((505873/1000000),(778919/1000000)), ((29743/40000),1), ((18161/100000),(31657/55000)), ((124161/1000000),(224787/500000)), ((94993/125000),1)]
def cutGroup9 : List Cut := [⟨12,8,true,(134941/500000)⟩, ⟨13,6,true,(55711/200000)⟩, ⟨28,9,false,(778919/1000000)⟩, ⟨14,8,false,(67497/125000)⟩, ⟨14,9,true,(505873/1000000)⟩, ⟨15,7,false,(87749/200000)⟩, ⟨16,2,true,(134901/250000)⟩, ⟨16,4,false,(431959/500000)⟩]
theorem cutCheck9 : refineBox coordinateFactors box8 cutGroup9 = some box9 := by
  decide +kernel

def cutGroup10 : List Cut := [⟨17,0,true,(31429/250000)⟩, ⟨19,5,false,(218571/250000)⟩, ⟨20,12,true,(124237/1000000)⟩, ⟨21,1,true,(124237/1000000)⟩, ⟨22,3,false,(431959/500000)⟩, ⟨23,3,true,(106193/250000)⟩]
theorem cutCheck10 : refineBox coordinateFactors box9 cutGroup10 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : MixedPlacement a h b c e f X) (hbox : BoundsRpmppm.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state61, e.Holds (areaVars W)) :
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

theorem phaseOne_box (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 1 5)
    (hbox : BoundsRpmppm.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds true (Bracket.eval W (0,5,7)))
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAPR : OrientHolds true (Bracket.eval W (0,6,8)))
    (hBEP : OrientHolds true (Bracket.eval W (2,4,6)))
    (hBFP : OrientHolds false (Bracket.eval W (2,5,6))) : terminalBox.Holds (coords a h b c e f X) := by
  have hs := signs_hold p hc hbox hEHQ hAFP hAFQ hACP hAEP hAPR hBEP hBFP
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
  have hstate51 := replayWithCorners_sound hs hx hr hstate50 checked51
  have hstate52 := replayWithCorners_sound hs hx hr hstate51 checked52
  have hkept53 := retain_endpoints hstate52 retainChecked53
  have hstate53 := replayWithCorners_sound hs hx hr hkept53 checked53
  have hstate54 := replayWithCorners_sound hs hx hr hstate53 checked54
  have hstate55 := replayWithCorners_sound hs hx hr hstate54 checked55
  have hstate56 := replayWithCorners_sound hs hx hr hstate55 checked56
  have hkept57 := retain_endpoints hstate56 retainChecked57
  have hstate57 := replayWithCorners_sound hs hx hr hkept57 checked57
  have hstate58 := replayWithCorners_sound hs hx hr hstate57 checked58
  have hstate59 := replayWithCorners_sound hs hx hr hstate58 checked59
  have hkept60 := retain_endpoints hstate59 retainChecked60
  have hstate60 := replayWithCorners_sound hs hx hr hkept60 checked60
  have hstate61 := replayWithCorners_sound hs hx hr hstate60 checked61
  exact coordinate_bounds p hbox hs hstate61


end Stage0

namespace Stage1

def facts : List SFact := [Bracket.fact (7,9,4) false, Bracket.fact (6,9,3) false, Bracket.fact (6,8,2) false, Bracket.fact (7,4,0) false, Bracket.fact (6,9,8) false, Bracket.fact (1,6,8) true, Bracket.fact (7,0,9) false, Bracket.fact (2,7,5) false, Bracket.fact (5,7,8) true, Bracket.fact (5,6,8) true, Bracket.fact (4,6,9) false, Bracket.fact (4,1,6) true, Bracket.fact (2,7,8) false, Bracket.fact (2,1,7) false, Bracket.fact (2,4,7) true, Bracket.fact (0,7,8) false, Bracket.fact (0,6,9) true, Bracket.fact (0,3,7) true, Bracket.fact (4,1,7) true, Bracket.fact (0,5,6) false, Bracket.fact (0,5,7) true, Bracket.fact (0,3,6) true, Bracket.fact (0,4,6) false, Bracket.fact (0,6,8) true, Bracket.fact (2,4,6) true, Bracket.fact (2,5,6) false] ++ base

theorem signs_hold (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 1 5)
    (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds true (Bracket.eval W (0,5,7)))
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAPR : OrientHolds true (Bracket.eval W (0,6,8)))
    (hBEP : OrientHolds true (Bracket.eval W (2,4,6)))
    (hBFP : OrientHolds false (Bracket.eval W (2,5,6))) : AllHold (SFact.Holds W) facts := by
  have hP := p.lower_in_radial_octagon
  have hQ := p.upper_in_radial_octagon
  let tb0 := Bracket.fact (4,1,7) true :: Bracket.fact (0,5,6) false :: Bracket.fact (0,5,7) true :: Bracket.fact (0,3,6) true :: Bracket.fact (0,4,6) false :: Bracket.fact (0,6,8) true :: Bracket.fact (2,4,6) true :: Bracket.fact (2,5,6) false :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) true hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) false hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,7) true hAFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,3,6) true hACP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,6) false hAEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,8) true hAPR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,4,6) true hBEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,5,6) false hBFP, base_holds p hc⟩⟩⟩⟩⟩⟩⟩⟩
  have hf0 : SFact.Holds W (Bracket.fact (0,3,7) true) := by
    apply Bracket.fact_intro (0,3,7) true
    have hl := p.domain.abs_clearance (a := 0) (b := 3) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 7 false
            [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((-74986908231/500000000000))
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
            [(-1,[6, 13]), (1,[0, 6]), (1,[7, 12]), (-1,[0, 12])] ((-17968840447/500000000000))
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
            [(1,[8, 11]), (-1,[0, 8]), (-1,[9, 10]), (1,[0, 10])] ((30239054851/1100000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 7 false
            [(-1,[9]), (1,[1, 9]), (1,[3, 8]), (-1,[1, 3])] ((-83860450697/1000000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 1 7 true
            [(-1,[1, 9]), (-1,[5, 8]), (1,[1, 5])] ((-15586247123/250000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 7 8 true
            [(1,[8, 11]), (-1,[1, 11]), (-1,[9, 10]), (1,[1, 9])] ((-407080094107/5500000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 1 6 false
            [(1,[7]), (1,[5, 6]), (-1,[5]), (-1,[3, 6])] ((-21919787933/500000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 6 9 true
            [(1,[6, 13]), (-1,[3, 6]), (-1,[13]), (-1,[7, 12]), (1,[7]), (1,[3, 12])] ((-110647409133/1000000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 6 8 false
            [(-1,[6, 11]), (1,[6]), (1,[4, 11]), (1,[7, 10]), (-1,[4, 7]), (-1,[10])] ((1841193003/250000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 7 8 false
            [(-1,[8, 11]), (1,[8]), (1,[4, 11]), (1,[9, 10]), (-1,[4, 9]), (-1,[10])] ((-44789671571/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb10 := (Bracket.fact (5,7,8) true) :: tb9
  have ht10 : AllHold (SFact.Holds W) tb10 :=
    List.forall_mem_cons.mpr ⟨hf9,ht9⟩
  let tb18 := (Bracket.fact (7,9,4) false) :: (Bracket.fact (6,9,3) false) :: (Bracket.fact (6,8,2) false) :: (Bracket.fact (7,4,0) false) :: (Bracket.fact (6,9,8) false) :: (Bracket.fact (1,6,8) true) :: (Bracket.fact (7,0,9) false) :: (Bracket.fact (2,7,5) false) :: tb10
  have ht18 : AllHold (SFact.Holds W) tb18 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨5, .hull 4, .central true, .hull 3, false, false⟩, ⟨6, .central true, .hull 2, .hull 3, false, false⟩, ⟨3, .central false, .hull 4, .hull 5, false, true⟩, ⟨3, .central false, .hull 3, .hull 5, false, false⟩, ⟨0, .central true, .hull 4, .hull 5, false, false⟩, ⟨1, .central false, .hull 2, .hull 3, false, false⟩, ⟨2, .central false, .hull 4, .hull 5, false, false⟩, ⟨4, .central true, .hull 2, .hull 3, false, false⟩]) ht10 (by rfl)
  exact ht18

def seeds : List Endpoint := [⟨358, false, (115099/250000)⟩, ⟨345, false, (115099/250000)⟩, ⟨128, false, (2302228876853/2750000000000)⟩, ⟨259, false, (739681/1000000)⟩, ⟨125, false, (101818948711/125000000000)⟩, ⟨249, false, (875763/1000000)⟩, ⟨124, false, (436498079629/500000000000)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (161672815851/250000000000)⟩, ⟨235, false, (739681/1000000)⟩, ⟨59, false, (161672815851/250000000000)⟩, ⟨15, false, (40418835589/62500000000)⟩, ⟨14, false, (93571/125000)⟩, ⟨38, false, (55931092643/100000000000)⟩, ⟨13, false, (40418835589/62500000000)⟩, ⟨35, false, (431959/500000)⟩, ⟨34, false, (404204871977/500000000000)⟩, ⟨24, false, (162058394527/250000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (700315458749/2750000000000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨456, true, (13468783991/125000000000)⟩, ⟨145, true, (16413691883/125000000000)⟩, ⟨367, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (134901/250000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (111557556563/250000000000)⟩, ⟨345, true, (68041/500000)⟩, ⟨269, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨259, true, (279/1000)⟩, ⟨258, true, (279/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨125, true, (183085416043/500000000000)⟩, ⟨249, true, (347/500)⟩, ⟨247, true, (279/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨59, true, (279/1000)⟩, ⟨58, true, (65362136847/250000000000)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (279/1000)⟩, ⟨38, true, (279/1000)⟩, ⟨37, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨35, true, (134901/250000)⟩, ⟨28, true, (279/1000)⟩, ⟨27, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (44113819443/250000000000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : MixedPlacement a h b c e f X) (hbox : Stage0.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (3,5,8) false (115099/250000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 8 false
              [(-1,[4, 11]), (1,[2, 11]), (1,[10]), (-1,[2])] ((115099/250000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,5) true (115099/250000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 5 true
              [(1,[]), (-1,[2]), (-1,[3, 4]), (1,[2, 3])] ((115099/250000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,1,8) false (2302228876853/2750000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 1 8 false
              [(1,[1, 11]), (1,[5, 10]), (-1,[1, 5])] ((2302228876853/2750000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,9) true (739681/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 5 9 true
              [(1,[4, 13]), (-1,[1, 13]), (-1,[12]), (1,[1])] ((739681/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,1) true (101818948711/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 5 1 true
              [(1,[4, 5]), (-1,[1, 5]), (1,[1])] ((101818948711/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,9) true (875763/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 9 true
              [(1,[13]), (-1,[1, 13]), (-1,[3, 12]), (1,[1, 3])] ((875763/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,1) true (436498079629/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 1 true
              [(1,[5]), (-1,[1, 5]), (1,[1, 3])] ((436498079629/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,5) true (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cap_seed hs (2,3,1) true (161672815851/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 3 1 true
              [(1,[2, 5]), (-1,[1, 5])] ((161672815851/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,5) true (739681/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 3 5 true
              [(1,[2]), (-1,[1])] ((739681/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,9) true (161672815851/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 5 9 true
              [(1,[4, 13]), (-1,[0, 4]), (-1,[12]), (1,[0, 12])] ((161672815851/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,1) true (40418835589/62500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 5 1 true
              [(1,[4, 5]), (-1,[0, 4])] ((40418835589/62500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,1) true (93571/125000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 4 1 true
              [(1,[5]), (-1,[0])] ((93571/125000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,8) true (55931092643/100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 8 true
              [(1,[2, 11]), (-1,[0, 2]), (1,[0, 10])] ((55931092643/100000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,1) true (40418835589/62500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 1 true
              [(1,[2, 5]), (-1,[0, 2])] ((40418835589/62500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,5) true (431959/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 5 true
              [(1,[2]), (-1,[0, 2]), (1,[0, 4])] ((431959/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,4) true (404204871977/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 4 true
              [(1,[2, 3]), (-1,[0, 2]), (1,[0])] ((404204871977/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,4) true (162058394527/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 4 true
              [(1,[1, 3]), (-1,[0, 1]), (1,[0])] ((162058394527/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cost_seed p.domain hs (6,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (5,1,8) true (700315458749/2750000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 1 8 false
              [(1,[4, 11]), (1,[5, 10]), (-1,[4, 5]), (-1,[10])] ((-700315458749/2750000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (5,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (4,5,6) true (13468783991/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 5 6 false
              [(-1,[4, 7]), (1,[3, 4]), (1,[7]), (1,[6]), (-1,[]), (-1,[3, 6])] ((-13468783991/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (4,5,1) true (16413691883/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 5 1 false
              [(-1,[4, 5]), (1,[3, 4]), (1,[5]), (-1,[])] ((-16413691883/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,5,1) true (134901/250000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 1 false
              [(-1,[4, 5]), (1,[2, 5]), (-1,[2])] ((-134901/250000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,4,1) true (111557556563/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 1 false
              [(-1,[5]), (1,[2, 5]), (-1,[2, 3])] ((-111557556563/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,4,5) true (68041/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 5 false
              [(-1,[]), (1,[2]), (1,[3, 4]), (-1,[2, 3])] ((-68041/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,6,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,5,1) true (183085416043/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 5 1 false
              [(-1,[4, 5]), (1,[1, 5]), (-1,[1])] ((-183085416043/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,4,9) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,1) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,5,8) false (65362136847/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 5 8 true
              [(1,[4, 11]), (-1,[0, 4]), (-1,[10]), (1,[0, 10])] ((-65362136847/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,8) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,1) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,3,5) true (134901/250000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 5 false
              [(-1,[2]), (1,[0, 2]), (-1,[0, 4])] ((-134901/250000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,8) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,2,5) true (44113819443/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 5 false
              [(-1,[1]), (1,[0, 1]), (-1,[0, 4])] ((-44113819443/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,4) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def rel : Relation := Relation.fan (2,4,5) 6
def clause : Clause := [[(1,[245]), (-1,[246]), (-1,[456]), (-1,[256])]]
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
def rel : Relation := Relation.plucker ⟨2,0,4,1,9⟩
def clause : Clause := [[(-1,[24, 129]), (-1,[12, 249]), (1,[29, 124])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨2,4,5,1,6⟩
def clause : Clause := [[(1,[245, 126]), (-1,[124, 256]), (-1,[246, 125])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨2,4,5,6,9⟩
def clause : Clause := [[(1,[245, 269]), (-1,[246, 259]), (-1,[249, 256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨3,0,4,5,8⟩
def clause : Clause := [[(1,[34, 358]), (-1,[35, 348]), (-1,[38, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨3,0,5,1,6⟩
def clause : Clause := [[(-1,[35, 136]), (1,[13, 356]), (-1,[36, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨3,0,5,1,8⟩
def clause : Clause := [[(1,[35, 138]), (-1,[13, 358]), (-1,[38, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨4,2,1,7,9⟩
def clause : Clause := [[(1,[124, 479]), (-1,[247, 149]), (-1,[249, 147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨4,3,5,1,8⟩
def clause : Clause := [[(1,[345, 148]), (-1,[134, 458]), (-1,[348, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.plucker ⟨1,0,2,4,9⟩
def clause : Clause := [[(-1,[12, 149]), (1,[14, 129]), (-1,[19, 124])]]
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
def rel : Relation := Relation.six 0 7 2 4 5 9
def clause : Clause := [[(-1,[245, 79]), (-1,[459, 27]), (1,[259, 47]), (-1,[249, 57])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.six 0 9 2 4 5 1
def clause : Clause := [[(-1,[245, 19]), (-1,[145, 29]), (1,[125, 49]), (-1,[124, 59])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.six 2 5 0 3 1 6
def clause : Clause := [[(-1,[13, 256]), (-1,[136, 25]), (1,[16, 235]), (-1,[36, 125])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.six 2 1 0 4 6 8
def clause : Clause := [[(1,[46, 128]), (-1,[468, 12]), (-1,[68, 124]), (-1,[48, 126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.six 3 1 2 4 5 6
def clause : Clause := [[(-1,[245, 136]), (1,[456, 123]), (-1,[256, 134]), (-1,[246, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.six 3 1 2 4 6 7
def clause : Clause := [[(-1,[246, 137]), (1,[467, 123]), (-1,[267, 134]), (-1,[247, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.six 3 1 2 5 6 8
def clause : Clause := [[(-1,[256, 138]), (1,[568, 123]), (-1,[268, 135]), (-1,[258, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.six 4 1 0 3 5 7
def clause : Clause := [[(-1,[35, 147]), (1,[357, 14]), (-1,[57, 134]), (-1,[37, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.six 4 1 2 6 7 9
def clause : Clause := [[(-1,[267, 149]), (-1,[679, 124]), (1,[279, 146]), (-1,[269, 147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.six 5 7 0 2 4 1
def clause : Clause := [[(-1,[24, 157]), (-1,[124, 57]), (1,[14, 257]), (-1,[12, 457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.six 6 7 2 4 1 9
def clause : Clause := [[(-1,[124, 679]), (-1,[149, 267]), (-1,[129, 467]), (1,[249, 167])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.six 6 8 0 2 4 9
def clause : Clause := [[(1,[24, 689]), (-1,[249, 68]), (-1,[49, 268]), (-1,[29, 468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.six 6 9 2 4 1 7
def clause : Clause := [[(-1,[124, 679]), (-1,[147, 269]), (1,[127, 469]), (-1,[247, 169])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.affine (0,2,4,6)
def clause : Clause := [[(1,[24]), (-1,[46]), (-1,[26]), (-1,[246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.affine (0,4,1,7)
def clause : Clause := [[(1,[14]), (-1,[17]), (-1,[47]), (-1,[147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.affine (2,4,5,6)
def clause : Clause := [[(1,[245]), (-1,[256]), (-1,[246]), (-1,[456])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.affine (2,5,1,7)
def clause : Clause := [[(1,[125]), (-1,[127]), (-1,[257]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.affine (2,5,6,8)
def clause : Clause := [[(-1,[256]), (-1,[268]), (1,[258]), (-1,[568])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.affine (2,5,7,9)
def clause : Clause := [[(-1,[257]), (-1,[279]), (1,[259]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.affine (4,6,7,9)
def clause : Clause := [[(-1,[467]), (-1,[479]), (1,[469]), (-1,[679])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def terms : SignedPoly := earSupportTerms (0,5,4,8,3) false (43681/40000)
def clause : Clause := [(terms.index facts).getD []]
end C34

namespace C35
def terms : SignedPoly := [((-10137/20000),[]), (1,[(4,1,2)]), (-1,[(1,6,7)]), (-1,[(2,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C35

namespace C36
def terms : SignedPoly := [((-10137/20000),[]), (1,[(4,9,2)]), (-1,[(9,6,7)]), (-1,[(2,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C36

namespace C37
def rel : Relation := Relation.fan (0,3,7) 6
def clause : Clause := [[(1,[37]), (-1,[36]), (-1,[367]), (-1,[67])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C37

namespace C38
def rel : Relation := Relation.fan (0,3,8) 6
def clause : Clause := [[(1,[38]), (-1,[36]), (-1,[368]), (-1,[68])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C38

namespace C39
def rel : Relation := Relation.fan (0,4,1) 7
def clause : Clause := [[(1,[14]), (-1,[47]), (-1,[147]), (-1,[17])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C39

namespace C40
def rel : Relation := Relation.fan (2,3,7) 6
def clause : Clause := [[(1,[237]), (-1,[236]), (-1,[367]), (-1,[267])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C40

namespace C41
def rel : Relation := Relation.fan (2,4,1) 7
def clause : Clause := [[(1,[124]), (-1,[247]), (-1,[147]), (-1,[127])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C41

namespace C42
def rel : Relation := Relation.fan (2,5,1) 7
def clause : Clause := [[(1,[125]), (-1,[257]), (-1,[157]), (-1,[127])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C42

namespace C43
def rel : Relation := Relation.fan (2,5,8) 6
def clause : Clause := [[(1,[258]), (-1,[256]), (-1,[568]), (-1,[268])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C43

namespace C44
def rel : Relation := Relation.fan (2,5,9) 7
def clause : Clause := [[(1,[259]), (-1,[257]), (-1,[579]), (-1,[279])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C44

namespace C45
def rel : Relation := Relation.fan (2,7,8) 6
def clause : Clause := [[(1,[278]), (-1,[267]), (-1,[678]), (-1,[268])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C45

namespace C46
def rel : Relation := Relation.fan (5,6,9) 7
def clause : Clause := [[(1,[569]), (-1,[567]), (-1,[679]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C46

namespace C47
def rel : Relation := Relation.six 0 7 2 4 5 1
def clause : Clause := [[(-1,[245, 17]), (-1,[145, 27]), (1,[125, 47]), (-1,[124, 57])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C47

namespace C48
def rel : Relation := Relation.six 4 1 2 5 7 8
def clause : Clause := [[(-1,[257, 148]), (1,[578, 124]), (-1,[278, 145]), (-1,[258, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C48

namespace C49
def rel : Relation := Relation.six 1 7 2 4 5 9
def clause : Clause := [[(-1,[245, 179]), (-1,[459, 127]), (-1,[259, 147]), (1,[249, 157])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C49

namespace C50
def rel : Relation := Relation.six 6 8 0 2 4 1
def clause : Clause := [[(1,[24, 168]), (-1,[124, 68]), (-1,[14, 268]), (-1,[12, 468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C50

namespace C51
def rel : Relation := Relation.affine (0,5,1,7)
def clause : Clause := [[(1,[15]), (-1,[17]), (-1,[57]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C51

namespace C52
def rel : Relation := Relation.affine (2,1,6,8)
def clause : Clause := [[(-1,[126]), (-1,[268]), (1,[128]), (-1,[168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C52

namespace C53
def rel : Relation := Relation.affine (4,1,6,7)
def clause : Clause := [[(1,[146]), (-1,[467]), (-1,[147]), (-1,[167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C53

namespace C54
def rel : Relation := Relation.supportPent (2,3,8,4,7) true
def clause : Clause := [(rel.index facts true).getD []]
end C54

namespace C55
def rel : Relation := Relation.fan (0,3,1) 6
def clause : Clause := [[(1,[13]), (-1,[36]), (-1,[136]), (-1,[16])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C55

namespace C56
def rel : Relation := Relation.fan (0,5,1) 7
def clause : Clause := [[(1,[15]), (-1,[57]), (-1,[157]), (-1,[17])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C56

namespace C57
def rel : Relation := Relation.plucker ⟨2,4,1,6,7⟩
def clause : Clause := [[(-1,[124, 267]), (-1,[246, 127]), (1,[247, 126])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C57

namespace C58
def rel : Relation := Relation.plucker ⟨4,2,3,5,8⟩
def clause : Clause := [[(-1,[234, 458]), (-1,[245, 348]), (1,[248, 345])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C58

namespace C59
def rel : Relation := Relation.plucker ⟨7,2,4,1,9⟩
def clause : Clause := [[(-1,[247, 179]), (1,[127, 479]), (-1,[279, 147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C59

namespace C60
def rel : Relation := Relation.six 0 6 2 4 1 8
def clause : Clause := [[(-1,[124, 68]), (-1,[148, 26]), (1,[128, 46]), (-1,[248, 16])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C60

namespace C61
def rel : Relation := Relation.six 6 8 0 3 5 1
def clause : Clause := [[(1,[35, 168]), (-1,[135, 68]), (-1,[15, 368]), (-1,[13, 568])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C61

namespace C62
def rel : Relation := Relation.affine (2,4,1,6)
def clause : Clause := [[(1,[124]), (-1,[126]), (-1,[246]), (-1,[146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C62

namespace C63
def rel : Relation := Relation.affine (2,3,1,6)
def clause : Clause := [[(1,[123]), (-1,[126]), (-1,[236]), (-1,[136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C63

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause, C63.clause]
theorem clauses_hold (p : MixedPlacement a h b c e f X) (hbox : Stage0.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel true (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel true (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel true (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel false (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel false (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel true (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel true (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel true (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel true (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel true (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel false (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel false (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel false (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel true (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel false (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel false (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel true (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel true (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel false (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel true (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel false (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel false (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel true (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel true (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel false (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel true (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel true (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel true (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel true (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel true (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel true (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel true (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel false (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel true (by decide) (by decide +kernel)),
    ear_support_clause hs 0 5 4 8 3 false (437/1000) (38/125) (38/125) (43681/40000) (by decide +kernel) (by norm_num)
      (square_floor hs (0,5,4) false (437/1000) (95795128023/500000000000) (by decide) (by decide +kernel) (by norm_num) (floor_seed hs (0,5,4) false (95795128023/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 5 4 true
              [(1,[3, 4]), (-1,[0, 4]), (-1,[]), (1,[0])] ((-95795128023/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh])))
      (square_floor hs (5,4,8) false (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (5,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (4,8,3) false (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (4,8,3) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]))) (by decide +kernel),
    signed_clause hs C35.terms (by
      have hS := p.triangle_spread (i := 4) (j := 7) (k := 1) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 4) (b := 1) (c := 2) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 4) (b := 1) (c := 2) (x := 7) hs (by decide +kernel)) (Or.inr ⟨Bracket.read_sound (b := (6,7,4)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,1)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,2)) (sg := true) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 1)|+|sarea (W 6) (W 7) (W 2)| ≤ sarea (W 4) (W 1) (W 2) at hS
      have hb : 0 < sarea (W 6) (W 7) (W 1) := Bracket.read_sound (b := (6,7,1)) (sg := true) hs (by decide +kernel)
      have hc : 0 < sarea (W 6) (W 7) (W 2) := Bracket.read_sound (b := (6,7,2)) (sg := true) hs (by decide +kernel)
      rw [abs_of_pos hb,abs_of_pos hc] at hS
      norm_num [C35.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 1) (W 6) (W 7),sarea_cycle (W 2) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    signed_clause hs C36.terms (by
      have hS := p.triangle_spread (i := 4) (j := 6) (k := 1) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 4) (b := 9) (c := 2) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 4) (b := 9) (c := 2) (x := 7) hs (by decide +kernel)) (Or.inr ⟨Bracket.read_sound (b := (6,7,4)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,9)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,2)) (sg := true) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 9)|+|sarea (W 6) (W 7) (W 2)| ≤ sarea (W 4) (W 9) (W 2) at hS
      have hb : 0 < sarea (W 6) (W 7) (W 9) := Bracket.read_sound (b := (6,7,9)) (sg := true) hs (by decide +kernel)
      have hc : 0 < sarea (W 6) (W 7) (W 2) := Bracket.read_sound (b := (6,7,2)) (sg := true) hs (by decide +kernel)
      rw [abs_of_pos hb,abs_of_pos hc] at hS
      norm_num [C36.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 9) (W 6) (W 7),sarea_cycle (W 2) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    (by rw [← C37.index_eq]; exact equation_clause hs C37.rel true (by decide) (by decide +kernel)),
    (by rw [← C38.index_eq]; exact equation_clause hs C38.rel true (by decide) (by decide +kernel)),
    (by rw [← C39.index_eq]; exact equation_clause hs C39.rel true (by decide) (by decide +kernel)),
    (by rw [← C40.index_eq]; exact equation_clause hs C40.rel true (by decide) (by decide +kernel)),
    (by rw [← C41.index_eq]; exact equation_clause hs C41.rel true (by decide) (by decide +kernel)),
    (by rw [← C42.index_eq]; exact equation_clause hs C42.rel true (by decide) (by decide +kernel)),
    (by rw [← C43.index_eq]; exact equation_clause hs C43.rel false (by decide) (by decide +kernel)),
    (by rw [← C44.index_eq]; exact equation_clause hs C44.rel true (by decide) (by decide +kernel)),
    (by rw [← C45.index_eq]; exact equation_clause hs C45.rel false (by decide) (by decide +kernel)),
    (by rw [← C46.index_eq]; exact equation_clause hs C46.rel false (by decide) (by decide +kernel)),
    (by rw [← C47.index_eq]; exact equation_clause hs C47.rel false (by decide) (by decide +kernel)),
    (by rw [← C48.index_eq]; exact equation_clause hs C48.rel false (by decide) (by decide +kernel)),
    (by rw [← C49.index_eq]; exact equation_clause hs C49.rel false (by decide) (by decide +kernel)),
    (by rw [← C50.index_eq]; exact equation_clause hs C50.rel true (by decide) (by decide +kernel)),
    (by rw [← C51.index_eq]; exact equation_clause hs C51.rel true (by decide) (by decide +kernel)),
    (by rw [← C52.index_eq]; exact equation_clause hs C52.rel true (by decide) (by decide +kernel)),
    (by rw [← C53.index_eq]; exact equation_clause hs C53.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (2,3,8,4,7) true (by decide +kernel) (by decide +kernel),
    (by rw [← C55.index_eq]; exact equation_clause hs C55.rel true (by decide) (by decide +kernel)),
    (by rw [← C56.index_eq]; exact equation_clause hs C56.rel true (by decide) (by decide +kernel)),
    (by rw [← C57.index_eq]; exact equation_clause hs C57.rel false (by decide) (by decide +kernel)),
    (by rw [← C58.index_eq]; exact equation_clause hs C58.rel false (by decide) (by decide +kernel)),
    (by rw [← C59.index_eq]; exact equation_clause hs C59.rel true (by decide) (by decide +kernel)),
    (by rw [← C60.index_eq]; exact equation_clause hs C60.rel false (by decide) (by decide +kernel)),
    (by rw [← C61.index_eq]; exact equation_clause hs C61.rel true (by decide) (by decide +kernel)),
    (by rw [← C62.index_eq]; exact equation_clause hs C62.rel true (by decide) (by decide +kernel)),
    (by rw [← C63.index_eq]; exact equation_clause hs C63.rel true (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [53, 49, 33], ⟨245, true, (47/160)⟩⟩, ⟨.polynomial 1, [7, 54, 47], ⟨146, false, (686997/1000000)⟩⟩, ⟨.polynomial 2, [7, 55, 44], ⟨469, false, (689763/1000000)⟩⟩, ⟨.polynomial 3, [78, 48, 76, 54, 9], ⟨29, true, (103653/1000000)⟩⟩, ⟨.polynomial 4, [58, 53, 57, 54, 11], ⟨126, true, (35723/250000)⟩⟩, ⟨.polynomial 5, [58, 52, 56, 54, 12], ⟨269, true, (131143/1000000)⟩⟩, ⟨.polynomial 6, [75, 45, 71, 47, 22], ⟨358, true, (109041/1000000)⟩⟩, ⟨.polynomial 7, [76, 44, 74, 45, 21], ⟨356, true, (155197/1000000)⟩⟩]
def state0 : List Endpoint := [⟨356, true, (155197/1000000)⟩, ⟨358, true, (109041/1000000)⟩, ⟨269, true, (131143/1000000)⟩, ⟨126, true, (35723/250000)⟩, ⟨29, true, (103653/1000000)⟩, ⟨469, false, (689763/1000000)⟩, ⟨146, false, (686997/1000000)⟩, ⟨245, true, (47/160)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [76, 1, 73, 46, 23], ⟨138, true, (104739/500000)⟩⟩, ⟨.polynomial 9, [61, 37, 60, 38, 15], ⟨479, true, (103653/1000000)⟩⟩, ⟨.polynomial 10, [50, 41, 49, 44, 11], ⟨148, true, (116663/1000000)⟩⟩, ⟨.polynomial 11, [84, 39, 70, 65, 23], ⟨129, true, (48887/500000)⟩⟩, ⟨.polynomial 12, [77, 43, 74, 51, 12], ⟨48, true, (10917/100000)⟩⟩, ⟨.polynomial 13, [64, 37, 1, 43, 16], ⟨149, true, (99549/1000000)⟩⟩, ⟨.polynomial 14, [13, 71, 44, 85, 65, 77, 17], ⟨47, true, (67941/500000)⟩⟩, ⟨.polynomial 15, [14, 74, 49, 11, 69, 76, 19], ⟨49, true, (71989/250000)⟩⟩]
def state1 : List Endpoint := [⟨49, true, (71989/250000)⟩, ⟨47, true, (67941/500000)⟩, ⟨149, true, (99549/1000000)⟩, ⟨48, true, (10917/100000)⟩, ⟨129, true, (48887/500000)⟩, ⟨148, true, (116663/1000000)⟩, ⟨479, true, (103653/1000000)⟩, ⟨138, true, (104739/500000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 16, [84, 65, 53, 90, 83, 66, 25], ⟨16, true, (51651/500000)⟩⟩, ⟨.polynomial 17, [44, 90, 75, 71, 4, 12, 19], ⟨46, true, (106059/1000000)⟩⟩, ⟨.polynomial 18, [17, 55, 67, 58, 71, 56, 26], ⟨456, true, (36803/200000)⟩⟩, ⟨.polynomial 19, [72, 55, 63, 59, 71, 56, 27], ⟨467, true, (29417/250000)⟩⟩, ⟨.polynomial 20, [69, 11, 63, 58, 68, 57, 28], ⟨568, true, (147847/1000000)⟩⟩, ⟨.polynomial 21, [90, 50, 84, 61, 87, 55, 33], ⟨357, true, (171417/1000000)⟩⟩, ⟨.polynomial 22, [66, 8, 40, 76, 16, 51, 20], ⟨279, true, (125177/1000000)⟩⟩, ⟨.polynomial 23, [98, 49, 77, 86, 96, 55, 35], ⟨257, true, (33109/250000)⟩⟩]
def state2 : List Endpoint := [⟨257, true, (33109/250000)⟩, ⟨279, true, (125177/1000000)⟩, ⟨357, true, (171417/1000000)⟩, ⟨568, true, (147847/1000000)⟩, ⟨467, true, (29417/250000)⟩, ⟨456, true, (36803/200000)⟩, ⟨46, true, (106059/1000000)⟩, ⟨16, true, (51651/500000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 24, [78, 42, 10, 68, 12, 4, 29], ⟨167, true, (48703/500000)⟩⟩, ⟨.polynomial 25, [76, 83, 9, 68, 21, 52, 42], ⟨689, true, (38937/250000)⟩⟩, ⟨.polynomial 26, [80, 44, 55, 20, 78, 46, 23], ⟨127, true, (14887/100000)⟩⟩, ⟨.polynomial 27, [99, 9, 80], ⟨24, true, (292059/1000000)⟩⟩, ⟨.polynomial 28, [13, 88, 57], ⟨14, true, (160941/500000)⟩⟩, ⟨.polynomial 29, [82, 78, 10], ⟨245, true, (74003/200000)⟩⟩, ⟨.polynomial 30, [6, 3, 56], ⟨125, true, (187153/500000)⟩⟩, ⟨.polynomial 31, [80, 74, 10], ⟨258, true, (333847/1000000)⟩⟩]
def state3 : List Endpoint := [⟨258, true, (333847/1000000)⟩, ⟨125, true, (187153/500000)⟩, ⟨245, true, (74003/200000)⟩, ⟨14, true, (160941/500000)⟩, ⟨24, true, (292059/1000000)⟩, ⟨127, true, (14887/100000)⟩, ⟨689, true, (38937/250000)⟩, ⟨167, true, (48703/500000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.polynomial 32, [8, 9, 53], ⟨259, true, (350613/1000000)⟩⟩, ⟨.polynomial 33, [13, 23, 51], ⟨469, true, (314321/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 3,8, false⟩, [51, 87, 16, 106, 99, 89, 73], ⟨368, true, (29921/250000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,8, true⟩, [49, 72, 18, 102, 22, 74, 24], ⟨468, true, (12341/125000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 5,8, true⟩, [50, 73, 19, 103, 98, 29, 61], ⟨568, true, (151899/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 5,7, false⟩, [50, 2, 95, 104, 100, 15, 59], ⟨567, true, (53019/500000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 5,9, false⟩, [50, 67, 98, 23, 99, 68, 62], ⟨579, true, (29027/250000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,6, false⟩, [50, 65, 99, 102, 111, 88, 34], ⟨267, true, (50087/500000)⟩⟩]
def state4 : List Endpoint := [⟨267, true, (50087/500000)⟩, ⟨579, true, (29027/250000)⟩, ⟨567, true, (53019/500000)⟩, ⟨568, true, (151899/1000000)⟩, ⟨468, true, (12341/125000)⟩, ⟨368, true, (29921/250000)⟩, ⟨469, true, (314321/1000000)⟩, ⟨259, true, (350613/1000000)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def kept5 : List Endpoint := [⟨267, true, (50087/500000)⟩, ⟨579, true, (29027/250000)⟩, ⟨567, true, (53019/500000)⟩, ⟨568, true, (151899/1000000)⟩, ⟨468, true, (12341/125000)⟩, ⟨368, true, (29921/250000)⟩, ⟨469, true, (314321/1000000)⟩, ⟨259, true, (350613/1000000)⟩, ⟨258, true, (333847/1000000)⟩, ⟨125, true, (187153/500000)⟩, ⟨245, true, (74003/200000)⟩, ⟨14, true, (160941/500000)⟩, ⟨24, true, (292059/1000000)⟩, ⟨127, true, (14887/100000)⟩, ⟨689, true, (38937/250000)⟩, ⟨167, true, (48703/500000)⟩, ⟨257, true, (33109/250000)⟩, ⟨456, true, (36803/200000)⟩, ⟨46, true, (106059/1000000)⟩, ⟨47, true, (67941/500000)⟩, ⟨149, true, (99549/1000000)⟩, ⟨129, true, (48887/500000)⟩, ⟨148, true, (116663/1000000)⟩, ⟨356, true, (155197/1000000)⟩, ⟨358, true, (109041/1000000)⟩, ⟨126, true, (35723/250000)⟩, ⟨29, true, (103653/1000000)⟩, ⟨358, false, (115099/250000)⟩, ⟨345, false, (115099/250000)⟩, ⟨128, false, (2302228876853/2750000000000)⟩, ⟨259, false, (739681/1000000)⟩, ⟨125, false, (101818948711/125000000000)⟩, ⟨249, false, (875763/1000000)⟩, ⟨124, false, (436498079629/500000000000)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (161672815851/250000000000)⟩, ⟨235, false, (739681/1000000)⟩, ⟨59, false, (161672815851/250000000000)⟩, ⟨15, false, (40418835589/62500000000)⟩, ⟨14, false, (93571/125000)⟩, ⟨38, false, (55931092643/100000000000)⟩, ⟨35, false, (431959/500000)⟩, ⟨34, false, (404204871977/500000000000)⟩, ⟨24, false, (162058394527/250000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (700315458749/2750000000000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (16413691883/125000000000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (134901/250000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (111557556563/250000000000)⟩, ⟨345, true, (68041/500000)⟩, ⟨268, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (279/1000)⟩, ⟨37, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (134901/250000)⟩, ⟨28, true, (279/1000)⟩, ⟨27, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked5 : references state4 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 21, 22, 25, 26, 28, 29, 32, 33, 35, 36, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 55, 56, 57, 58, 59, 63, 64, 65, 66, 69, 70, 71, 74, 75, 77, 78, 79, 80, 81, 83, 89, 91, 93, 94, 95, 96, 97, 98, 99, 103, 104, 106, 107, 109, 110, 111, 112, 113, 116] = some kept5 := by decide +kernel

def steps5 : List Step := [⟨.barycentric ⟨(0,5,9), 7, 2,4, false⟩, [37, 1, 67, 70, 12, 10, 62], ⟨247, true, (22567/62500)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 4,6, true⟩, [38, 2, 68, 71, 19, 18, 7], ⟨467, true, (147219/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 6,8, false⟩, [39, 3, 69, 72, 70, 5, 16], ⟨678, true, (110493/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 0,7, true⟩, [39, 26, 64, 69, 79, 75, 73], ⟨67, true, (23277/200000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 5,8, true⟩, [39, 59, 29, 70, 12, 28, 52], ⟨568, true, (162311/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 0,1, true⟩, [39, 22, 66, 68, 83, 16, 76], ⟨16, true, (74459/500000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 2,1, true⟩, [40, 23, 67, 69, 70, 15], ⟨126, true, (143989/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 2,9, true⟩, [41, 24, 68, 70, 69, 14], ⟨269, true, (28159/200000)⟩⟩]
def state5 : List Endpoint := [⟨269, true, (28159/200000)⟩, ⟨126, true, (143989/1000000)⟩, ⟨16, true, (74459/500000)⟩, ⟨568, true, (162311/1000000)⟩, ⟨67, true, (23277/200000)⟩, ⟨678, true, (110493/1000000)⟩, ⟨467, true, (147219/1000000)⟩, ⟨247, true, (22567/62500)⟩] ++ kept5
theorem checked5 : replayWithCorners facts clauses kept5 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.barycentric ⟨(2,4,5), 6, 4,1, true⟩, [42, 25, 69, 71, 41, 61], ⟨146, false, (619969/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 4,9, true⟩, [43, 26, 70, 72, 41, 60], ⟨469, false, (627153/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 4,5, false⟩, [43, 60, 23, 9, 20, 63], ⟨457, true, (93727/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 4,9, false⟩, [44, 61, 24, 10, 73, 31], ⟨479, true, (23021/200000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [3, 27, 10, 62, 63, 59, 58], ⟨579, true, (120901/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 0,2, false⟩, [3, 57, 1, 11, 25, 90, 39], ⟨27, true, (62509/500000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 0,1, true⟩, [4, 58, 2, 12, 25, 8, 83], ⟨17, true, (137203/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 2,1, true⟩, [5, 59, 3, 13, 79, 8, 36], ⟨127, true, (194669/1000000)⟩⟩]
def state6 : List Endpoint := [⟨127, true, (194669/1000000)⟩, ⟨17, true, (137203/1000000)⟩, ⟨27, true, (62509/500000)⟩, ⟨579, true, (120901/1000000)⟩, ⟨479, true, (23021/200000)⟩, ⟨457, true, (93727/1000000)⟩, ⟨469, false, (627153/1000000)⟩, ⟨146, false, (619969/1000000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.barycentric ⟨(4,9,6), 7, 2,9, true⟩, [6, 60, 4, 14, 78, 8], ⟨279, true, (128753/1000000)⟩⟩, ⟨.polynomial 34, [91, 57], ⟨58, true, (26323/100000)⟩⟩, ⟨.polynomial 35, [18, 33], ⟨124, true, (70443/100000)⟩⟩, ⟨.polynomial 36, [19, 63], ⟨249, true, (87503/125000)⟩⟩, ⟨.polynomial 37, [93, 16, 74], ⟨37, true, (60477/200000)⟩⟩, ⟨.polynomial 38, [94, 89, 26], ⟨38, true, (76421/250000)⟩⟩, ⟨.polynomial 39, [41, 7, 72], ⟨14, true, (73217/200000)⟩⟩, ⟨.polynomial 40, [89, 23, 77], ⟨237, true, (143087/500000)⟩⟩]
def state7 : List Endpoint := [⟨237, true, (143087/500000)⟩, ⟨14, true, (73217/200000)⟩, ⟨38, true, (76421/250000)⟩, ⟨37, true, (60477/200000)⟩, ⟨249, true, (87503/125000)⟩, ⟨124, true, (70443/100000)⟩, ⟨58, true, (26323/100000)⟩, ⟨279, true, (128753/1000000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.polynomial 41, [57, 8, 74], ⟨247, false, (36583/62500)⟩⟩, ⟨.polynomial 42, [41, 9, 74], ⟨125, true, (84021/200000)⟩⟩, ⟨.polynomial 43, [87, 86, 21], ⟨258, true, (348311/1000000)⟩⟩, ⟨.polynomial 44, [43, 10, 14], ⟨259, true, (38209/100000)⟩⟩, ⟨.polynomial 45, [28, 88, 25], ⟨278, true, (303667/1000000)⟩⟩, ⟨.polynomial 46, [31, 16, 73], ⟨569, true, (319939/1000000)⟩⟩, ⟨.polynomial 3, [42, 51, 108, 10, 63], ⟨29, true, (107283/1000000)⟩⟩, ⟨.polynomial 4, [12, 92, 94, 5, 65], ⟨126, true, (151567/1000000)⟩⟩]
def state8 : List Endpoint := [⟨126, true, (151567/1000000)⟩, ⟨29, true, (107283/1000000)⟩, ⟨569, true, (319939/1000000)⟩, ⟨278, true, (303667/1000000)⟩, ⟨259, true, (38209/100000)⟩, ⟨258, true, (348311/1000000)⟩, ⟨125, true, (84021/200000)⟩, ⟨247, false, (36583/62500)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def kept9 : List Endpoint := [⟨126, true, (151567/1000000)⟩, ⟨29, true, (107283/1000000)⟩, ⟨569, true, (319939/1000000)⟩, ⟨278, true, (303667/1000000)⟩, ⟨259, true, (38209/100000)⟩, ⟨258, true, (348311/1000000)⟩, ⟨247, false, (36583/62500)⟩, ⟨237, true, (143087/500000)⟩, ⟨14, true, (73217/200000)⟩, ⟨38, true, (76421/250000)⟩, ⟨37, true, (60477/200000)⟩, ⟨249, true, (87503/125000)⟩, ⟨124, true, (70443/100000)⟩, ⟨58, true, (26323/100000)⟩, ⟨127, true, (194669/1000000)⟩, ⟨17, true, (137203/1000000)⟩, ⟨27, true, (62509/500000)⟩, ⟨457, true, (93727/1000000)⟩, ⟨469, false, (627153/1000000)⟩, ⟨146, false, (619969/1000000)⟩, ⟨467, true, (147219/1000000)⟩, ⟨267, true, (50087/500000)⟩, ⟨468, true, (12341/125000)⟩, ⟨245, true, (74003/200000)⟩, ⟨24, true, (292059/1000000)⟩, ⟨257, true, (33109/250000)⟩, ⟨149, true, (99549/1000000)⟩, ⟨148, true, (116663/1000000)⟩, ⟨356, true, (155197/1000000)⟩, ⟨358, false, (115099/250000)⟩, ⟨345, false, (115099/250000)⟩, ⟨128, false, (2302228876853/2750000000000)⟩, ⟨259, false, (739681/1000000)⟩, ⟨125, false, (101818948711/125000000000)⟩, ⟨249, false, (875763/1000000)⟩, ⟨124, false, (436498079629/500000000000)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (161672815851/250000000000)⟩, ⟨235, false, (739681/1000000)⟩, ⟨15, false, (40418835589/62500000000)⟩, ⟨14, false, (93571/125000)⟩, ⟨38, false, (55931092643/100000000000)⟩, ⟨35, false, (431959/500000)⟩, ⟨34, false, (404204871977/500000000000)⟩, ⟨24, false, (162058394527/250000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (700315458749/2750000000000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (16413691883/125000000000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (134901/250000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (111557556563/250000000000)⟩, ⟨345, true, (68041/500000)⟩, ⟨268, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (134901/250000)⟩, ⟨28, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked9 : references state8 [0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 11, 12, 13, 14, 16, 17, 18, 21, 22, 23, 30, 32, 36, 42, 44, 48, 52, 54, 55, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 70, 71, 72, 73, 74, 75, 76, 77, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 95, 97, 98, 100, 101, 102, 105, 106, 107, 109, 110, 111] = some kept9 := by decide +kernel

def steps9 : List Step := [⟨.polynomial 5, [62, 4, 11, 61, 36], ⟨269, true, (2917/20000)⟩⟩, ⟨.polynomial 6, [70, 58, 10, 60, 44], ⟨358, true, (113533/1000000)⟩⟩, ⟨.polynomial 11, [74, 28, 68, 14, 42], ⟨129, true, (24971/250000)⟩⟩, ⟨.polynomial 12, [12, 55, 16, 60, 32], ⟨48, true, (2873/25000)⟩⟩, ⟨.polynomial 13, [15, 51, 1, 55, 36], ⟨149, true, (25143/250000)⟩⟩, ⟨.polynomial 47, [28, 20, 58, 21, 17, 72, 38], ⟨47, true, (32581/200000)⟩⟩, ⟨.polynomial 17, [28, 78, 71, 18, 2, 6, 37], ⟨46, true, (110027/1000000)⟩⟩, ⟨.polynomial 18, [30, 62, 68, 65, 69, 63, 44], ⟨456, true, (194983/1000000)⟩⟩]
def state9 : List Endpoint := [⟨456, true, (194983/1000000)⟩, ⟨46, true, (110027/1000000)⟩, ⟨47, true, (32581/200000)⟩, ⟨149, true, (25143/250000)⟩, ⟨48, true, (2873/25000)⟩, ⟨129, true, (24971/250000)⟩, ⟨358, true, (113533/1000000)⟩, ⟨269, true, (2917/20000)⟩] ++ kept9
theorem checked9 : replayWithCorners facts clauses kept9 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.polynomial 21, [77, 58, 75, 66, 18, 61, 48], ⟨357, true, (175519/1000000)⟩⟩, ⟨.polynomial 48, [34, 36, 12, 62, 14, 59, 44], ⟨578, true, (50239/500000)⟩⟩, ⟨.polynomial 22, [31, 5, 55, 22, 9, 60, 29], ⟨279, true, (71899/500000)⟩⟩, ⟨.polynomial 23, [35, 60, 23, 78, 83, 28, 51], ⟨257, true, (27089/200000)⟩⟩, ⟨.polynomial 49, [35, 58, 63, 26, 16, 62, 46], ⟨157, true, (5027/50000)⟩⟩, ⟨.polynomial 24, [25, 58, 8, 34, 10, 33, 47], ⟨167, true, (1031/10000)⟩⟩, ⟨.polynomial 50, [26, 79, 22, 74, 86, 36, 58], ⟨168, true, (167747/1000000)⟩⟩, ⟨.polynomial 27, [86, 8, 77], ⟨24, true, (296027/1000000)⟩⟩]
def state10 : List Endpoint := [⟨24, true, (296027/1000000)⟩, ⟨168, true, (167747/1000000)⟩, ⟨167, true, (1031/10000)⟩, ⟨157, true, (5027/50000)⟩, ⟨257, true, (27089/200000)⟩, ⟨279, true, (71899/500000)⟩, ⟨578, true, (50239/500000)⟩, ⟨357, true, (175519/1000000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.polynomial 28, [10, 31, 66], ⟨14, true, (98277/250000)⟩⟩, ⟨.polynomial 51, [84, 32, 4], ⟨15, true, (330743/1000000)⟩⟩, ⟨.polynomial 29, [80, 79, 10], ⟨245, true, (380983/1000000)⟩⟩, ⟨.polynomial 30, [7, 33, 6], ⟨125, true, (215327/500000)⟩⟩, ⟨.polynomial 52, [20, 80, 5], ⟨128, true, (206157/500000)⟩⟩, ⟨.polynomial 53, [71, 41, 7], ⟨146, true, (343319/1000000)⟩⟩, ⟨.polynomial 54, [29, 28], ⟨234, true, (61217/500000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 3,8, false⟩, [67, 85, 16, 94, 32, 86, 80], ⟨368, true, (123513/1000000)⟩⟩]
def state11 : List Endpoint := [⟨368, true, (123513/1000000)⟩, ⟨234, true, (61217/500000)⟩, ⟨146, true, (343319/1000000)⟩, ⟨128, true, (206157/500000)⟩, ⟨125, true, (215327/500000)⟩, ⟨245, true, (380983/1000000)⟩, ⟨15, true, (330743/1000000)⟩, ⟨14, true, (98277/250000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.barycentric ⟨(0,3,8), 6, 5,7, false⟩, [65, 0, 89, 92, 91, 15, 14], ⟨567, true, (26991/250000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,4, false⟩, [64, 12, 40, 92, 9, 6, 37], ⟨247, true, (186391/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,6, false⟩, [65, 13, 41, 93, 97, 87, 26], ⟨267, true, (50711/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,8, false⟩, [66, 14, 42, 94, 97, 32, 6], ⟨278, true, (78219/250000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,6, true⟩, [67, 15, 43, 95, 21, 20, 6], ⟨467, true, (101/625)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 0,7, true⟩, [67, 57, 90, 93, 45, 39, 96], ⟨67, true, (126043/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 5,8, true⟩, [67, 85, 30, 94, 35, 28, 78], ⟨568, true, (167591/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 0,1, true⟩, [67, 23, 92, 93, 103, 14, 13], ⟨16, true, (41373/250000)⟩⟩]
def state12 : List Endpoint := [⟨16, true, (41373/250000)⟩, ⟨568, true, (167591/1000000)⟩, ⟨67, true, (126043/1000000)⟩, ⟨467, true, (101/625)⟩, ⟨278, true, (78219/250000)⟩, ⟨267, true, (50711/500000)⟩, ⟨247, true, (186391/500000)⟩, ⟨567, true, (26991/250000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def kept13 : List Endpoint := [⟨16, true, (41373/250000)⟩, ⟨568, true, (167591/1000000)⟩, ⟨67, true, (126043/1000000)⟩, ⟨467, true, (101/625)⟩, ⟨278, true, (78219/250000)⟩, ⟨267, true, (50711/500000)⟩, ⟨247, true, (186391/500000)⟩, ⟨567, true, (26991/250000)⟩, ⟨368, true, (123513/1000000)⟩, ⟨234, true, (61217/500000)⟩, ⟨125, true, (215327/500000)⟩, ⟨245, true, (380983/1000000)⟩, ⟨14, true, (98277/250000)⟩, ⟨24, true, (296027/1000000)⟩, ⟨167, true, (1031/10000)⟩, ⟨157, true, (5027/50000)⟩, ⟨257, true, (27089/200000)⟩, ⟨279, true, (71899/500000)⟩, ⟨456, true, (194983/1000000)⟩, ⟨149, true, (25143/250000)⟩, ⟨129, true, (24971/250000)⟩, ⟨29, true, (107283/1000000)⟩, ⟨569, true, (319939/1000000)⟩, ⟨249, true, (87503/125000)⟩, ⟨124, true, (70443/100000)⟩, ⟨127, true, (194669/1000000)⟩, ⟨469, false, (627153/1000000)⟩, ⟨146, false, (619969/1000000)⟩, ⟨148, true, (116663/1000000)⟩, ⟨356, true, (155197/1000000)⟩, ⟨345, false, (115099/250000)⟩, ⟨128, false, (2302228876853/2750000000000)⟩, ⟨259, false, (739681/1000000)⟩, ⟨125, false, (101818948711/125000000000)⟩, ⟨249, false, (875763/1000000)⟩, ⟨124, false, (436498079629/500000000000)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (161672815851/250000000000)⟩, ⟨235, false, (739681/1000000)⟩, ⟨15, false, (40418835589/62500000000)⟩, ⟨14, false, (93571/125000)⟩, ⟨38, false, (55931092643/100000000000)⟩, ⟨35, false, (431959/500000)⟩, ⟨34, false, (404204871977/500000000000)⟩, ⟨24, false, (162058394527/250000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (700315458749/2750000000000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (16413691883/125000000000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (134901/250000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (111557556563/250000000000)⟩, ⟨345, true, (68041/500000)⟩, ⟨268, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (134901/250000)⟩, ⟨28, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked13 : references state12 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 12, 13, 15, 16, 18, 19, 20, 21, 24, 27, 29, 33, 34, 43, 44, 46, 50, 51, 59, 60, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105] = some kept13 := by decide +kernel

def steps13 : List Step := [⟨.barycentric ⟨(2,4,5), 6, 2,1, true⟩, [36, 18, 60, 61, 24, 10], ⟨126, true, (152989/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 2,1, false⟩, [36, 50, 26, 7, 36], ⟨127, false, (81443/200000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 4,5, false⟩, [37, 51, 27, 8, 13, 54], ⟨457, true, (96657/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 4,9, false⟩, [38, 52, 28, 9, 26, 22], ⟨479, true, (117519/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [31, 18, 7, 53, 54, 51, 26], ⟨579, true, (63521/500000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 0,2, false⟩, [31, 50, 1, 8, 18, 75, 26], ⟨27, true, (126787/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 0,1, true⟩, [32, 51, 2, 9, 18, 6, 71], ⟨17, true, (75543/500000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 2,1, true⟩, [33, 52, 3, 10, 31, 6, 27], ⟨127, true, (99741/500000)⟩⟩]
def state13 : List Endpoint := [⟨127, true, (99741/500000)⟩, ⟨17, true, (75543/500000)⟩, ⟨27, true, (126787/1000000)⟩, ⟨579, true, (63521/500000)⟩, ⟨479, true, (117519/1000000)⟩, ⟨457, true, (96657/1000000)⟩, ⟨127, false, (81443/200000)⟩, ⟨126, true, (152989/1000000)⟩] ++ kept13
theorem checked13 : replayWithCorners facts clauses kept13 steps13 = some state13 := by
  decide +kernel

def steps14 : List Step := [⟨.polynomial 35, [13, 22], ⟨124, true, (177843/250000)⟩⟩, ⟨.polynomial 36, [14, 54], ⟨249, true, (87659/125000)⟩⟩, ⟨.polynomial 55, [77, 10, 64], ⟨13, true, (87873/250000)⟩⟩, ⟨.polynomial 37, [78, 13, 64], ⟨37, true, (312043/1000000)⟩⟩, ⟨.polynomial 38, [79, 76, 20], ⟨38, true, (309513/1000000)⟩⟩, ⟨.polynomial 56, [79, 6, 28], ⟨15, true, (172313/500000)⟩⟩, ⟨.polynomial 40, [77, 19, 67], ⟨237, true, (143711/500000)⟩⟩, ⟨.polynomial 41, [50, 7, 64], ⟨247, false, (116103/200000)⟩⟩]
def state14 : List Endpoint := [⟨247, false, (116103/200000)⟩, ⟨237, true, (143711/500000)⟩, ⟨15, true, (172313/500000)⟩, ⟨38, true, (309513/1000000)⟩, ⟨37, true, (312043/1000000)⟩, ⟨13, true, (87873/250000)⟩, ⟨249, true, (87659/125000)⟩, ⟨124, true, (177843/250000)⟩] ++ state13
theorem checked14 : replayWithCorners facts clauses state13 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.polynomial 43, [76, 75, 17], ⟨258, true, (353591/1000000)⟩⟩, ⟨.polynomial 44, [33, 34, 12], ⟨259, true, (81257/200000)⟩⟩, ⟨.polynomial 46, [25, 13, 63], ⟨569, true, (164003/500000)⟩⟩, ⟨.polynomial 5, [80, 1, 9, 79, 55], ⟨269, true, (149279/1000000)⟩⟩, ⟨.polynomial 57, [11, 25, 81, 12, 4], ⟨126, true, (156241/1000000)⟩⟩, ⟨.polynomial 6, [89, 77, 8, 79, 64], ⟨358, true, (114177/1000000)⟩⟩, ⟨.polynomial 58, [31, 73, 33, 78, 52], ⟨248, true, (10169/100000)⟩⟩, ⟨.polynomial 11, [94, 42, 88, 14, 63], ⟨129, true, (100873/1000000)⟩⟩]
def state15 : List Endpoint := [⟨129, true, (100873/1000000)⟩, ⟨248, true, (10169/100000)⟩, ⟨358, true, (114177/1000000)⟩, ⟨126, true, (156241/1000000)⟩, ⟨269, true, (149279/1000000)⟩, ⟨569, true, (164003/500000)⟩, ⟨259, true, (81257/200000)⟩, ⟨258, true, (353591/1000000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.polynomial 59, [30, 70, 41, 73, 22], ⟨479, true, (14747/125000)⟩⟩, ⟨.polynomial 13, [15, 72, 1, 75, 57], ⟨149, true, (100853/1000000)⟩⟩, ⟨.polynomial 60, [17, 90, 54, 96, 3, 26, 57], ⟨46, true, (56043/500000)⟩⟩, ⟨.polynomial 47, [38, 20, 79, 21, 18, 93, 60], ⟨47, true, (43081/250000)⟩⟩, ⟨.polynomial 18, [39, 82, 88, 85, 89, 83, 65], ⟨456, true, (2457/12500)⟩⟩, ⟨.polynomial 21, [97, 78, 95, 86, 17, 81, 69], ⟨357, true, (88607/500000)⟩⟩, ⟨.polynomial 48, [46, 58, 34, 82, 13, 79, 65], ⟨578, true, (25707/250000)⟩⟩, ⟨.polynomial 22, [36, 5, 76, 22, 11, 80, 58], ⟨279, true, (72801/500000)⟩⟩]
def state16 : List Endpoint := [⟨279, true, (72801/500000)⟩, ⟨578, true, (25707/250000)⟩, ⟨357, true, (88607/500000)⟩, ⟨456, true, (2457/12500)⟩, ⟨47, true, (43081/250000)⟩, ⟨46, true, (56043/500000)⟩, ⟨149, true, (100853/1000000)⟩, ⟨479, true, (14747/125000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.polynomial 23, [45, 47, 23, 98, 103, 29, 72], ⟨257, true, (70073/500000)⟩⟩, ⟨.polynomial 49, [44, 79, 83, 25, 15, 82, 67], ⟨157, true, (52393/500000)⟩⟩, ⟨.polynomial 24, [25, 79, 8, 39, 10, 37, 68], ⟨167, true, (26459/250000)⟩⟩, ⟨.polynomial 61, [90, 99, 21, 43, 24, 36, 77], ⟨168, true, (21943/125000)⟩⟩, ⟨.polynomial 27, [106, 9, 97], ⟨24, true, (149043/500000)⟩⟩, ⟨.polynomial 28, [9, 30, 86], ⟨14, true, (41641/100000)⟩⟩, ⟨.polynomial 51, [104, 31, 4], ⟨15, true, (43609/125000)⟩⟩, ⟨.polynomial 29, [100, 99, 10], ⟨245, true, (2391/6250)⟩⟩]
def state17 : List Endpoint := [⟨245, true, (2391/6250)⟩, ⟨15, true, (43609/125000)⟩, ⟨14, true, (41641/100000)⟩, ⟨24, true, (149043/500000)⟩, ⟨168, true, (21943/125000)⟩, ⟨167, true, (26459/250000)⟩, ⟨157, true, (52393/500000)⟩, ⟨257, true, (70073/500000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def kept18 : List Endpoint := [⟨245, true, (2391/6250)⟩, ⟨15, true, (43609/125000)⟩, ⟨14, true, (41641/100000)⟩, ⟨24, true, (149043/500000)⟩, ⟨168, true, (21943/125000)⟩, ⟨167, true, (26459/250000)⟩, ⟨157, true, (52393/500000)⟩, ⟨257, true, (70073/500000)⟩, ⟨279, true, (72801/500000)⟩, ⟨578, true, (25707/250000)⟩, ⟨357, true, (88607/500000)⟩, ⟨456, true, (2457/12500)⟩, ⟨46, true, (56043/500000)⟩, ⟨149, true, (100853/1000000)⟩, ⟨479, true, (14747/125000)⟩, ⟨129, true, (100873/1000000)⟩, ⟨358, true, (114177/1000000)⟩, ⟨126, true, (156241/1000000)⟩, ⟨569, true, (164003/500000)⟩, ⟨258, true, (353591/1000000)⟩, ⟨247, false, (116103/200000)⟩, ⟨237, true, (143711/500000)⟩, ⟨38, true, (309513/1000000)⟩, ⟨37, true, (312043/1000000)⟩, ⟨249, true, (87659/125000)⟩, ⟨124, true, (177843/250000)⟩, ⟨127, true, (99741/500000)⟩, ⟨17, true, (75543/500000)⟩, ⟨27, true, (126787/1000000)⟩, ⟨579, true, (63521/500000)⟩, ⟨467, true, (101/625)⟩, ⟨469, false, (627153/1000000)⟩, ⟨148, true, (116663/1000000)⟩, ⟨356, true, (155197/1000000)⟩, ⟨345, false, (115099/250000)⟩, ⟨128, false, (2302228876853/2750000000000)⟩, ⟨259, false, (739681/1000000)⟩, ⟨125, false, (101818948711/125000000000)⟩, ⟨249, false, (875763/1000000)⟩, ⟨124, false, (436498079629/500000000000)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (161672815851/250000000000)⟩, ⟨235, false, (739681/1000000)⟩, ⟨15, false, (40418835589/62500000000)⟩, ⟨14, false, (93571/125000)⟩, ⟨38, false, (55931092643/100000000000)⟩, ⟨35, false, (431959/500000)⟩, ⟨34, false, (404204871977/500000000000)⟩, ⟨24, false, (162058394527/250000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (700315458749/2750000000000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (16413691883/125000000000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (134901/250000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (111557556563/250000000000)⟩, ⟨345, true, (68041/500000)⟩, ⟨268, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (134901/250000)⟩, ⟨28, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked18 : references state17 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 14, 15, 16, 18, 19, 21, 23, 24, 25, 27, 28, 30, 31, 32, 33, 34, 35, 43, 66, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112] = some kept18 := by decide +kernel

def steps18 : List Step := [⟨.polynomial 32, [7, 8, 29], ⟨259, true, (41279/100000)⟩⟩, ⟨.polynomial 52, [18, 64, 5], ⟨128, true, (84957/200000)⟩⟩, ⟨.polynomial 53, [55, 32, 7], ⟨146, true, (90109/250000)⟩⟩, ⟨.polynomial 33, [33, 17, 52], ⟨469, true, (11643/31250)⟩⟩, ⟨.polynomial 54, [25, 24], ⟨234, true, (777/6250)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 3,8, false⟩, [53, 70, 17, 79, 27, 71, 65], ⟨368, true, (62031/500000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 5,7, false⟩, [51, 0, 74, 77, 76, 16, 15], ⟨567, true, (27159/250000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,4, false⟩, [50, 13, 34, 77, 10, 7, 32], ⟨247, true, (188627/500000)⟩⟩]
def state18 : List Endpoint := [⟨247, true, (188627/500000)⟩, ⟨567, true, (27159/250000)⟩, ⟨368, true, (62031/500000)⟩, ⟨234, true, (777/6250)⟩, ⟨469, true, (11643/31250)⟩, ⟨146, true, (90109/250000)⟩, ⟨128, true, (84957/200000)⟩, ⟨259, true, (41279/100000)⟩] ++ kept18
theorem checked18 : replayWithCorners facts clauses kept18 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.barycentric ⟨(0,5,1), 7, 2,6, false⟩, [51, 14, 35, 78, 82, 72, 25], ⟨267, true, (51047/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,8, false⟩, [52, 15, 36, 79, 82, 28, 7], ⟨278, true, (317391/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,6, true⟩, [53, 16, 37, 80, 22, 21, 7], ⟨467, true, (33507/200000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 0,7, true⟩, [53, 44, 75, 78, 39, 34, 81], ⟨67, true, (127629/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 5,8, true⟩, [53, 70, 29, 79, 31, 28, 64], ⟨568, true, (168809/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 0,1, true⟩, [53, 24, 77, 78, 88, 15, 14], ⟨16, true, (171077/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 2,9, true⟩, [54, 25, 78, 79, 38, 13], ⟨269, true, (37539/250000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 2,1, false⟩, [54, 68, 41, 7, 54], ⟨127, false, (402743/1000000)⟩⟩]
def state19 : List Endpoint := [⟨127, false, (402743/1000000)⟩, ⟨269, true, (37539/250000)⟩, ⟨16, true, (171077/1000000)⟩, ⟨568, true, (168809/1000000)⟩, ⟨67, true, (127629/1000000)⟩, ⟨467, true, (33507/200000)⟩, ⟨278, true, (317391/1000000)⟩, ⟨267, true, (51047/500000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.barycentric ⟨(2,4,1), 7, 4,5, false⟩, [55, 69, 42, 8, 16, 72], ⟨457, true, (97497/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 4,9, false⟩, [56, 70, 43, 9, 41, 30], ⟨479, true, (7393/62500)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 2,1, true⟩, [38, 7, 9, 83, 43, 44], ⟨126, true, (31413/200000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 4,1, true⟩, [57, 15, 4, 84, 58, 32], ⟨146, false, (619899/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 0,2, false⟩, [0, 25, 9, 73, 23, 95, 94], ⟨27, true, (64007/500000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [1, 26, 10, 74, 75, 72, 39], ⟨579, true, (2004/15625)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 0,1, true⟩, [53, 71, 4, 11, 24, 8, 91], ⟨17, true, (38921/250000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 2,1, true⟩, [54, 72, 5, 12, 48, 4, 38], ⟨127, true, (202001/1000000)⟩⟩]
def state20 : List Endpoint := [⟨127, true, (202001/1000000)⟩, ⟨17, true, (38921/250000)⟩, ⟨579, true, (2004/15625)⟩, ⟨27, true, (64007/500000)⟩, ⟨146, false, (619899/1000000)⟩, ⟨126, true, (31413/200000)⟩, ⟨479, true, (7393/62500)⟩, ⟨457, true, (97497/1000000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.polynomial 35, [15, 29], ⟨124, true, (35739/50000)⟩⟩, ⟨.polynomial 36, [16, 74], ⟨249, true, (87743/125000)⟩⟩, ⟨.polynomial 55, [97, 12, 84], ⟨13, true, (357077/1000000)⟩⟩, ⟨.polynomial 37, [98, 15, 84], ⟨37, true, (313629/1000000)⟩⟩, ⟨.polynomial 38, [99, 96, 22], ⟨38, true, (155031/500000)⟩⟩, ⟨.polynomial 56, [99, 6, 35], ⟨15, true, (35347/100000)⟩⟩, ⟨.polynomial 40, [97, 21, 87], ⟨237, true, (144047/500000)⟩⟩, ⟨.polynomial 41, [70, 7, 84], ⟨247, false, (144499/250000)⟩⟩]
def state21 : List Endpoint := [⟨247, false, (144499/250000)⟩, ⟨237, true, (144047/500000)⟩, ⟨15, true, (35347/100000)⟩, ⟨38, true, (155031/500000)⟩, ⟨37, true, (313629/1000000)⟩, ⟨13, true, (357077/1000000)⟩, ⟨249, true, (87743/125000)⟩, ⟨124, true, (35739/50000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def kept22 : List Endpoint := [⟨247, false, (144499/250000)⟩, ⟨237, true, (144047/500000)⟩, ⟨15, true, (35347/100000)⟩, ⟨38, true, (155031/500000)⟩, ⟨37, true, (313629/1000000)⟩, ⟨13, true, (357077/1000000)⟩, ⟨249, true, (87743/125000)⟩, ⟨124, true, (35739/50000)⟩, ⟨127, true, (202001/1000000)⟩, ⟨17, true, (38921/250000)⟩, ⟨579, true, (2004/15625)⟩, ⟨27, true, (64007/500000)⟩, ⟨146, false, (619899/1000000)⟩, ⟨457, true, (97497/1000000)⟩, ⟨127, false, (402743/1000000)⟩, ⟨16, true, (171077/1000000)⟩, ⟨568, true, (168809/1000000)⟩, ⟨467, true, (33507/200000)⟩, ⟨278, true, (317391/1000000)⟩, ⟨267, true, (51047/500000)⟩, ⟨247, true, (188627/500000)⟩, ⟨567, true, (27159/250000)⟩, ⟨368, true, (62031/500000)⟩, ⟨234, true, (777/6250)⟩, ⟨245, true, (2391/6250)⟩, ⟨24, true, (149043/500000)⟩, ⟨157, true, (52393/500000)⟩, ⟨257, true, (70073/500000)⟩, ⟨279, true, (72801/500000)⟩, ⟨149, true, (100853/1000000)⟩, ⟨469, false, (627153/1000000)⟩, ⟨148, true, (116663/1000000)⟩, ⟨356, true, (155197/1000000)⟩, ⟨345, false, (115099/250000)⟩, ⟨128, false, (2302228876853/2750000000000)⟩, ⟨259, false, (739681/1000000)⟩, ⟨125, false, (101818948711/125000000000)⟩, ⟨249, false, (875763/1000000)⟩, ⟨124, false, (436498079629/500000000000)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (161672815851/250000000000)⟩, ⟨235, false, (739681/1000000)⟩, ⟨15, false, (40418835589/62500000000)⟩, ⟨14, false, (93571/125000)⟩, ⟨38, false, (55931092643/100000000000)⟩, ⟨35, false, (431959/500000)⟩, ⟨34, false, (404204871977/500000000000)⟩, ⟨24, false, (162058394527/250000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (700315458749/2750000000000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (16413691883/125000000000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (134901/250000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (111557556563/250000000000)⟩, ⟨345, true, (68041/500000)⟩, ⟨268, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (134901/250000)⟩, ⟨28, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked22 : references state21 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 15, 16, 18, 19, 21, 22, 23, 24, 25, 26, 27, 32, 35, 38, 39, 40, 45, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108] = some kept22 := by decide +kernel

def steps22 : List Step := [⟨.polynomial 43, [63, 62, 16], ⟨258, true, (354809/1000000)⟩⟩, ⟨.polynomial 44, [28, 29, 11], ⟨259, true, (103501/250000)⟩⟩, ⟨.polynomial 46, [23, 12, 50], ⟨569, true, (82473/250000)⟩⟩, ⟨.polynomial 5, [67, 1, 9, 66, 42], ⟨269, true, (15041/100000)⟩⟩, ⟨.polynomial 57, [11, 23, 68, 12, 4], ⟨126, true, (39689/250000)⟩⟩, ⟨.polynomial 6, [76, 64, 8, 66, 51], ⟨358, true, (11427/100000)⟩⟩, ⟨.polynomial 58, [29, 60, 30, 65, 39], ⟨248, true, (102389/1000000)⟩⟩, ⟨.polynomial 11, [81, 36, 75, 14, 50], ⟨129, true, (101331/1000000)⟩⟩]
def state22 : List Endpoint := [⟨129, true, (101331/1000000)⟩, ⟨248, true, (102389/1000000)⟩, ⟨358, true, (11427/100000)⟩, ⟨126, true, (39689/250000)⟩, ⟨269, true, (15041/100000)⟩, ⟨569, true, (82473/250000)⟩, ⟨259, true, (103501/250000)⟩, ⟨258, true, (354809/1000000)⟩] ++ kept22
theorem checked22 : replayWithCorners facts clauses kept22 steps22 = some state22 := by
  decide +kernel

def steps23 : List Step := [⟨.polynomial 59, [28, 57, 36, 60, 22], ⟨479, true, (3773/31250)⟩⟩, ⟨.polynomial 13, [15, 59, 1, 62, 44], ⟨149, true, (20199/200000)⟩⟩, ⟨.polynomial 60, [17, 77, 41, 83, 3, 25, 44], ⟨46, true, (56643/500000)⟩⟩, ⟨.polynomial 47, [35, 20, 66, 22, 18, 80, 47], ⟨47, true, (175363/1000000)⟩⟩, ⟨.polynomial 18, [36, 69, 75, 72, 76, 70, 52], ⟨456, true, (196787/1000000)⟩⟩, ⟨.polynomial 21, [84, 65, 82, 73, 17, 68, 56], ⟨357, true, (44373/250000)⟩⟩, ⟨.polynomial 48, [41, 45, 32, 69, 13, 66, 52], ⟨578, true, (20853/200000)⟩⟩, ⟨.polynomial 22, [34, 5, 63, 22, 11, 67, 27], ⟨279, true, (2288/15625)⟩⟩]
def state23 : List Endpoint := [⟨279, true, (2288/15625)⟩, ⟨578, true, (20853/200000)⟩, ⟨357, true, (44373/250000)⟩, ⟨456, true, (196787/1000000)⟩, ⟨47, true, (175363/1000000)⟩, ⟨46, true, (56643/500000)⟩, ⟨149, true, (20199/200000)⟩, ⟨479, true, (3773/31250)⟩] ++ state22
theorem checked23 : replayWithCorners facts clauses state22 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.polynomial 23, [41, 42, 23, 85, 90, 29, 59], ⟨257, true, (142641/1000000)⟩⟩, ⟨.polynomial 49, [41, 66, 70, 25, 15, 69, 54], ⟨157, true, (2651/25000)⟩⟩, ⟨.polynomial 24, [25, 66, 8, 37, 10, 35, 55], ⟨167, true, (107063/1000000)⟩⟩, ⟨.polynomial 61, [77, 86, 21, 41, 24, 35, 64], ⟨168, true, (8931/50000)⟩⟩, ⟨.polynomial 27, [93, 9, 84], ⟨24, true, (149643/500000)⟩⟩, ⟨.polynomial 28, [9, 30, 73], ⟨14, true, (424047/1000000)⟩⟩, ⟨.polynomial 51, [91, 31, 4], ⟨15, true, (88681/250000)⟩⟩, ⟨.polynomial 29, [87, 86, 10], ⟨245, true, (382787/1000000)⟩⟩]
def state24 : List Endpoint := [⟨245, true, (382787/1000000)⟩, ⟨15, true, (88681/250000)⟩, ⟨14, true, (424047/1000000)⟩, ⟨24, true, (149643/500000)⟩, ⟨168, true, (8931/50000)⟩, ⟨167, true, (107063/1000000)⟩, ⟨157, true, (2651/25000)⟩, ⟨257, true, (142641/1000000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.polynomial 32, [7, 8, 34], ⟨259, true, (417329/1000000)⟩⟩, ⟨.polynomial 52, [20, 87, 5], ⟨128, true, (53797/125000)⟩⟩, ⟨.polynomial 53, [78, 43, 7], ⟨146, true, (183799/500000)⟩⟩, ⟨.polynomial 33, [44, 18, 75], ⟨469, true, (381271/1000000)⟩⟩, ⟨.polynomial 54, [29, 28], ⟨234, true, (3133/25000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 3,8, false⟩, [76, 93, 18, 102, 32, 94, 88], ⟨368, true, (124141/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 5,7, false⟩, [74, 0, 97, 100, 99, 16, 15], ⟨567, true, (54461/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,4, false⟩, [73, 13, 40, 100, 10, 7, 38], ⟨247, true, (189569/500000)⟩⟩]
def state25 : List Endpoint := [⟨247, true, (189569/500000)⟩, ⟨567, true, (54461/500000)⟩, ⟨368, true, (124141/1000000)⟩, ⟨234, true, (3133/25000)⟩, ⟨469, true, (381271/1000000)⟩, ⟨146, true, (183799/500000)⟩, ⟨128, true, (53797/125000)⟩, ⟨259, true, (417329/1000000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def steps26 : List Step := [⟨.barycentric ⟨(0,5,1), 7, 2,6, false⟩, [74, 14, 41, 101, 105, 95, 27], ⟨267, true, (12807/125000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,8, false⟩, [75, 15, 42, 102, 105, 32, 7], ⟨278, true, (159509/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,6, true⟩, [76, 16, 43, 103, 23, 21, 7], ⟨467, true, (169959/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 0,7, true⟩, [76, 67, 98, 101, 46, 39, 104], ⟨67, true, (64043/500000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 5,8, true⟩, [76, 93, 31, 102, 35, 30, 87], ⟨568, true, (169051/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 0,1, true⟩, [76, 24, 100, 101, 111, 15, 14], ⟨16, true, (34579/200000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 2,9, true⟩, [77, 25, 101, 102, 44, 13], ⟨269, true, (75429/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 2,1, false⟩, [77, 91, 47, 7, 77], ⟨127, false, (400859/1000000)⟩⟩]
def state26 : List Endpoint := [⟨127, false, (400859/1000000)⟩, ⟨269, true, (75429/500000)⟩, ⟨16, true, (34579/200000)⟩, ⟨568, true, (169051/1000000)⟩, ⟨67, true, (64043/500000)⟩, ⟨467, true, (169959/1000000)⟩, ⟨278, true, (159509/500000)⟩, ⟨267, true, (12807/125000)⟩] ++ state25
theorem checked26 : replayWithCorners facts clauses state25 steps26 = some state26 := by
  decide +kernel

def kept27 : List Endpoint := [⟨127, false, (400859/1000000)⟩, ⟨269, true, (75429/500000)⟩, ⟨16, true, (34579/200000)⟩, ⟨568, true, (169051/1000000)⟩, ⟨67, true, (64043/500000)⟩, ⟨467, true, (169959/1000000)⟩, ⟨278, true, (159509/500000)⟩, ⟨267, true, (12807/125000)⟩, ⟨247, true, (189569/500000)⟩, ⟨567, true, (54461/500000)⟩, ⟨368, true, (124141/1000000)⟩, ⟨234, true, (3133/25000)⟩, ⟨469, true, (381271/1000000)⟩, ⟨245, true, (382787/1000000)⟩, ⟨14, true, (424047/1000000)⟩, ⟨24, true, (149643/500000)⟩, ⟨167, true, (107063/1000000)⟩, ⟨157, true, (2651/25000)⟩, ⟨257, true, (142641/1000000)⟩, ⟨279, true, (2288/15625)⟩, ⟨149, true, (20199/200000)⟩, ⟨479, true, (3773/31250)⟩, ⟨129, true, (101331/1000000)⟩, ⟨569, true, (82473/250000)⟩, ⟨247, false, (144499/250000)⟩, ⟨124, true, (35739/50000)⟩, ⟨127, true, (202001/1000000)⟩, ⟨469, false, (627153/1000000)⟩, ⟨148, true, (116663/1000000)⟩, ⟨356, true, (155197/1000000)⟩, ⟨345, false, (115099/250000)⟩, ⟨128, false, (2302228876853/2750000000000)⟩, ⟨259, false, (739681/1000000)⟩, ⟨125, false, (101818948711/125000000000)⟩, ⟨249, false, (875763/1000000)⟩, ⟨124, false, (436498079629/500000000000)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (161672815851/250000000000)⟩, ⟨235, false, (739681/1000000)⟩, ⟨15, false, (40418835589/62500000000)⟩, ⟨14, false, (93571/125000)⟩, ⟨38, false, (55931092643/100000000000)⟩, ⟨35, false, (431959/500000)⟩, ⟨34, false, (404204871977/500000000000)⟩, ⟨24, false, (162058394527/250000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (700315458749/2750000000000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (16413691883/125000000000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (134901/250000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (111557556563/250000000000)⟩, ⟨345, true, (68041/500000)⟩, ⟨268, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (134901/250000)⟩, ⟨28, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked27 : references state26 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 16, 18, 19, 21, 22, 23, 24, 30, 31, 32, 37, 40, 47, 48, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115] = some kept27 := by decide +kernel

def steps27 : List Step := [⟨.barycentric ⟨(2,4,1), 7, 4,5, false⟩, [35, 49, 26, 8, 13, 52], ⟨457, true, (19561/200000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 2,1, true⟩, [25, 6, 8, 62, 26, 27], ⟨126, true, (39801/250000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 4,1, true⟩, [36, 14, 3, 63, 37, 22], ⟨146, false, (38699/62500)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 0,2, false⟩, [0, 19, 8, 52, 18, 74, 73], ⟨27, true, (32167/250000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [1, 20, 9, 53, 54, 51, 27], ⟨579, true, (6429/50000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 0,1, true⟩, [32, 50, 26, 10, 19, 7, 70], ⟨17, true, (157471/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 2,1, true⟩, [33, 51, 27, 11, 31, 4, 28], ⟨127, true, (2543/12500)⟩⟩, ⟨.polynomial 35, [14, 23], ⟨124, true, (716369/1000000)⟩⟩]
def state27 : List Endpoint := [⟨124, true, (716369/1000000)⟩, ⟨127, true, (2543/12500)⟩, ⟨17, true, (157471/1000000)⟩, ⟨579, true, (6429/50000)⟩, ⟨27, true, (32167/250000)⟩, ⟨146, false, (38699/62500)⟩, ⟨126, true, (39801/250000)⟩, ⟨457, true, (19561/200000)⟩] ++ kept27
theorem checked27 : replayWithCorners facts clauses kept27 steps27 = some state27 := by
  decide +kernel

def steps28 : List Step := [⟨.polynomial 36, [15, 53], ⟨249, true, (351153/500000)⟩⟩, ⟨.polynomial 55, [76, 11, 63], ⟨13, true, (71779/200000)⟩⟩, ⟨.polynomial 37, [77, 14, 63], ⟨37, true, (157043/500000)⟩⟩, ⟨.polynomial 38, [78, 75, 21], ⟨38, true, (310141/1000000)⟩⟩, ⟨.polynomial 56, [78, 6, 29], ⟨15, true, (356511/1000000)⟩⟩, ⟨.polynomial 40, [76, 20, 66], ⟨237, true, (36057/125000)⟩⟩, ⟨.polynomial 41, [49, 7, 63], ⟨247, false, (576557/1000000)⟩⟩, ⟨.polynomial 43, [75, 74, 18], ⟨258, true, (355051/1000000)⟩⟩]
def state28 : List Endpoint := [⟨258, true, (355051/1000000)⟩, ⟨247, false, (576557/1000000)⟩, ⟨237, true, (36057/125000)⟩, ⟨15, true, (356511/1000000)⟩, ⟨38, true, (310141/1000000)⟩, ⟨37, true, (157043/500000)⟩, ⟨13, true, (71779/200000)⟩, ⟨249, true, (351153/500000)⟩] ++ state27
theorem checked28 : replayWithCorners facts clauses state27 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.polynomial 44, [34, 35, 11], ⟨259, true, (417653/1000000)⟩⟩, ⟨.polynomial 46, [26, 12, 62], ⟨569, true, (165251/500000)⟩⟩, ⟨.polynomial 5, [79, 1, 9, 78, 54], ⟨269, true, (3019/20000)⟩⟩, ⟨.polynomial 57, [11, 26, 80, 12, 4], ⟨126, true, (40029/250000)⟩⟩, ⟨.polynomial 6, [88, 76, 8, 78, 63], ⟨358, true, (114283/1000000)⟩⟩, ⟨.polynomial 58, [32, 72, 34, 77, 51], ⟨248, true, (102637/1000000)⟩⟩, ⟨.polynomial 11, [93, 42, 87, 14, 62], ⟨129, true, (101547/1000000)⟩⟩, ⟨.polynomial 59, [31, 69, 42, 72, 23], ⟨479, true, (121933/1000000)⟩⟩]
def state29 : List Endpoint := [⟨479, true, (121933/1000000)⟩, ⟨129, true, (101547/1000000)⟩, ⟨248, true, (102637/1000000)⟩, ⟨358, true, (114283/1000000)⟩, ⟨126, true, (40029/250000)⟩, ⟨269, true, (3019/20000)⟩, ⟨569, true, (165251/500000)⟩, ⟨259, true, (417653/1000000)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.polynomial 13, [15, 71, 1, 74, 56], ⟨149, true, (25267/250000)⟩⟩, ⟨.polynomial 60, [17, 89, 53, 95, 3, 27, 56], ⟨46, true, (14217/125000)⟩⟩, ⟨.polynomial 47, [39, 20, 78, 22, 18, 92, 59], ⟨47, true, (176533/1000000)⟩⟩, ⟨.polynomial 18, [40, 81, 87, 84, 88, 82, 64], ⟨456, true, (196819/1000000)⟩⟩, ⟨.polynomial 21, [96, 77, 94, 85, 17, 80, 68], ⟨357, true, (44393/250000)⟩⟩, ⟨.polynomial 48, [47, 57, 35, 81, 13, 78, 64], ⟨578, true, (104869/1000000)⟩⟩, ⟨.polynomial 22, [37, 5, 75, 22, 11, 79, 27], ⟨279, true, (9187/62500)⟩⟩, ⟨.polynomial 23, [46, 48, 23, 97, 102, 30, 71], ⟨257, true, (71773/500000)⟩⟩]
def state30 : List Endpoint := [⟨257, true, (71773/500000)⟩, ⟨279, true, (9187/62500)⟩, ⟨578, true, (104869/1000000)⟩, ⟨357, true, (44393/250000)⟩, ⟨456, true, (196819/1000000)⟩, ⟨47, true, (176533/1000000)⟩, ⟨46, true, (14217/125000)⟩, ⟨149, true, (25267/250000)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

def steps31 : List Step := [⟨.polynomial 49, [45, 78, 82, 25, 15, 81, 66], ⟨157, true, (21321/200000)⟩⟩, ⟨.polynomial 24, [25, 78, 8, 40, 10, 38, 67], ⟨167, true, (26901/250000)⟩⟩, ⟨.polynomial 61, [89, 98, 21, 44, 24, 37, 76], ⟨168, true, (35909/200000)⟩⟩, ⟨.polynomial 27, [105, 9, 96], ⟨24, true, (37467/125000)⟩⟩, ⟨.polynomial 28, [9, 30, 85], ⟨14, true, (106751/250000)⟩⟩, ⟨.polynomial 51, [103, 31, 4], ⟨15, true, (89269/250000)⟩⟩, ⟨.polynomial 29, [99, 98, 10], ⟨245, true, (382819/1000000)⟩⟩, ⟨.polynomial 32, [7, 8, 34], ⟨259, true, (209559/500000)⟩⟩]
def state31 : List Endpoint := [⟨259, true, (209559/500000)⟩, ⟨245, true, (382819/1000000)⟩, ⟨15, true, (89269/250000)⟩, ⟨14, true, (106751/250000)⟩, ⟨24, true, (37467/125000)⟩, ⟨168, true, (35909/200000)⟩, ⟨167, true, (26901/250000)⟩, ⟨157, true, (21321/200000)⟩] ++ state30
theorem checked31 : replayWithCorners facts clauses state30 steps31 = some state31 := by
  decide +kernel

def kept32 : List Endpoint := [⟨259, true, (209559/500000)⟩, ⟨245, true, (382819/1000000)⟩, ⟨15, true, (89269/250000)⟩, ⟨14, true, (106751/250000)⟩, ⟨24, true, (37467/125000)⟩, ⟨168, true, (35909/200000)⟩, ⟨167, true, (26901/250000)⟩, ⟨157, true, (21321/200000)⟩, ⟨257, true, (71773/500000)⟩, ⟨279, true, (9187/62500)⟩, ⟨578, true, (104869/1000000)⟩, ⟨357, true, (44393/250000)⟩, ⟨456, true, (196819/1000000)⟩, ⟨46, true, (14217/125000)⟩, ⟨149, true, (25267/250000)⟩, ⟨479, true, (121933/1000000)⟩, ⟨129, true, (101547/1000000)⟩, ⟨358, true, (114283/1000000)⟩, ⟨126, true, (40029/250000)⟩, ⟨569, true, (165251/500000)⟩, ⟨258, true, (355051/1000000)⟩, ⟨247, false, (576557/1000000)⟩, ⟨237, true, (36057/125000)⟩, ⟨38, true, (310141/1000000)⟩, ⟨37, true, (157043/500000)⟩, ⟨249, true, (351153/500000)⟩, ⟨124, true, (716369/1000000)⟩, ⟨127, true, (2543/12500)⟩, ⟨17, true, (157471/1000000)⟩, ⟨27, true, (32167/250000)⟩, ⟨467, true, (169959/1000000)⟩, ⟨469, false, (627153/1000000)⟩, ⟨148, true, (116663/1000000)⟩, ⟨356, true, (155197/1000000)⟩, ⟨345, false, (115099/250000)⟩, ⟨128, false, (2302228876853/2750000000000)⟩, ⟨259, false, (739681/1000000)⟩, ⟨125, false, (101818948711/125000000000)⟩, ⟨249, false, (875763/1000000)⟩, ⟨124, false, (436498079629/500000000000)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (161672815851/250000000000)⟩, ⟨235, false, (739681/1000000)⟩, ⟨15, false, (40418835589/62500000000)⟩, ⟨14, false, (93571/125000)⟩, ⟨38, false, (55931092643/100000000000)⟩, ⟨35, false, (431959/500000)⟩, ⟨34, false, (404204871977/500000000000)⟩, ⟨24, false, (162058394527/250000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (700315458749/2750000000000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (16413691883/125000000000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (134901/250000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (111557556563/250000000000)⟩, ⟨345, true, (68041/500000)⟩, ⟨268, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (134901/250000)⟩, ⟨28, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked32 : references state31 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15, 16, 17, 19, 20, 22, 24, 25, 26, 28, 29, 31, 32, 33, 34, 36, 45, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112] = some kept32 := by decide +kernel

def steps32 : List Step := [⟨.polynomial 52, [18, 63, 5], ⟨128, true, (432661/1000000)⟩⟩, ⟨.polynomial 53, [54, 31, 7], ⟨146, true, (370563/1000000)⟩⟩, ⟨.polynomial 33, [32, 17, 51], ⟨469, true, (96223/250000)⟩⟩, ⟨.polynomial 54, [25, 24], ⟨234, true, (125883/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 3,8, false⟩, [52, 69, 17, 78, 27, 70, 64], ⟨368, true, (15519/125000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 5,7, false⟩, [50, 0, 73, 76, 75, 16, 15], ⟨567, true, (21807/200000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,4, false⟩, [49, 13, 34, 76, 10, 7, 32], ⟨247, true, (379881/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,6, false⟩, [50, 14, 35, 77, 81, 71, 25], ⟨267, true, (102651/1000000)⟩⟩]
def state32 : List Endpoint := [⟨267, true, (102651/1000000)⟩, ⟨247, true, (379881/1000000)⟩, ⟨567, true, (21807/200000)⟩, ⟨368, true, (15519/125000)⟩, ⟨234, true, (125883/1000000)⟩, ⟨469, true, (96223/250000)⟩, ⟨146, true, (370563/1000000)⟩, ⟨128, true, (432661/1000000)⟩] ++ kept32
theorem checked32 : replayWithCorners facts clauses kept32 steps32 = some state32 := by
  decide +kernel

def steps33 : List Step := [⟨.barycentric ⟨(0,5,1), 7, 2,8, false⟩, [51, 15, 36, 78, 81, 28, 7], ⟨278, true, (63923/200000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,6, true⟩, [52, 16, 37, 79, 22, 21, 7], ⟨467, true, (1709/10000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 0,7, true⟩, [52, 43, 74, 77, 39, 34, 80], ⟨67, true, (3207/25000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 5,8, true⟩, [52, 69, 29, 78, 31, 28, 63], ⟨568, true, (33819/200000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 0,1, true⟩, [52, 24, 76, 77, 87, 15, 14], ⟨16, true, (17361/100000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 2,9, true⟩, [53, 25, 77, 78, 38, 13], ⟨269, true, (37787/250000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 2,1, false⟩, [53, 67, 41, 7, 53], ⟨127, false, (100029/250000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 4,5, false⟩, [54, 68, 42, 8, 16, 71], ⟨457, true, (306/3125)⟩⟩]
def state33 : List Endpoint := [⟨457, true, (306/3125)⟩, ⟨127, false, (100029/250000)⟩, ⟨269, true, (37787/250000)⟩, ⟨16, true, (17361/100000)⟩, ⟨568, true, (33819/200000)⟩, ⟨67, true, (3207/25000)⟩, ⟨467, true, (1709/10000)⟩, ⟨278, true, (63923/200000)⟩] ++ state32
theorem checked33 : replayWithCorners facts clauses state32 steps33 = some state33 := by
  decide +kernel

def steps34 : List Step := [⟨.barycentric ⟨(2,4,7), 6, 2,1, true⟩, [37, 6, 8, 81, 42, 43], ⟨126, true, (80179/500000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 4,1, true⟩, [55, 14, 3, 82, 56, 31], ⟨146, false, (618887/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 0,2, false⟩, [0, 24, 8, 71, 22, 93, 92], ⟨27, true, (8059/62500)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [1, 25, 9, 72, 73, 70, 38], ⟨579, true, (128689/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 0,1, true⟩, [51, 69, 35, 10, 23, 7, 89], ⟨17, true, (158201/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 2,1, true⟩, [52, 70, 36, 11, 47, 4, 37], ⟨127, true, (25519/125000)⟩⟩, ⟨.polynomial 35, [14, 28], ⟨124, true, (143421/200000)⟩⟩, ⟨.polynomial 36, [15, 72], ⟨249, true, (702501/1000000)⟩⟩]
def state34 : List Endpoint := [⟨249, true, (702501/1000000)⟩, ⟨124, true, (143421/200000)⟩, ⟨127, true, (25519/125000)⟩, ⟨17, true, (158201/1000000)⟩, ⟨579, true, (128689/1000000)⟩, ⟨27, true, (8059/62500)⟩, ⟨146, false, (618887/1000000)⟩, ⟨126, true, (80179/500000)⟩] ++ state33
theorem checked34 : replayWithCorners facts clauses state33 steps34 = some state34 := by
  decide +kernel

def steps35 : List Step := [⟨.polynomial 55, [95, 11, 82], ⟨13, true, (35961/100000)⟩⟩, ⟨.polynomial 37, [96, 14, 82], ⟨37, true, (7857/25000)⟩⟩, ⟨.polynomial 38, [97, 94, 21], ⟨38, true, (38769/125000)⟩⟩, ⟨.polynomial 56, [97, 6, 34], ⟨15, true, (178903/500000)⟩⟩, ⟨.polynomial 40, [95, 20, 85], ⟨237, true, (288651/1000000)⟩⟩, ⟨.polynomial 41, [68, 7, 82], ⟨247, false, (115169/200000)⟩⟩, ⟨.polynomial 43, [94, 93, 18], ⟨258, true, (71019/200000)⟩⟩, ⟨.polynomial 44, [39, 40, 11], ⟨259, true, (419227/1000000)⟩⟩]
def state35 : List Endpoint := [⟨259, true, (419227/1000000)⟩, ⟨258, true, (71019/200000)⟩, ⟨247, false, (115169/200000)⟩, ⟨237, true, (288651/1000000)⟩, ⟨15, true, (178903/500000)⟩, ⟨38, true, (38769/125000)⟩, ⟨37, true, (7857/25000)⟩, ⟨13, true, (35961/100000)⟩] ++ state34
theorem checked35 : replayWithCorners facts clauses state34 steps35 = some state35 := by
  decide +kernel

def steps36 : List Step := [⟨.polynomial 46, [26, 12, 81], ⟨569, true, (82681/250000)⟩⟩, ⟨.polynomial 5, [98, 1, 9, 97, 73], ⟨269, true, (151189/1000000)⟩⟩, ⟨.polynomial 57, [11, 26, 99, 12, 4], ⟨126, true, (160803/1000000)⟩⟩, ⟨.polynomial 6, [107, 95, 8, 97, 82], ⟨358, true, (22857/200000)⟩⟩, ⟨.polynomial 58, [32, 91, 37, 96, 70], ⟨248, true, (102757/1000000)⟩⟩, ⟨.polynomial 11, [112, 51, 106, 14, 81], ⟨129, true, (101647/1000000)⟩⟩, ⟨.polynomial 59, [31, 88, 47, 91, 23], ⟨479, true, (61231/500000)⟩⟩, ⟨.polynomial 13, [15, 90, 1, 93, 75], ⟨149, true, (20221/200000)⟩⟩]
def state36 : List Endpoint := [⟨149, true, (20221/200000)⟩, ⟨479, true, (61231/500000)⟩, ⟨129, true, (101647/1000000)⟩, ⟨248, true, (102757/1000000)⟩, ⟨358, true, (22857/200000)⟩, ⟨126, true, (160803/1000000)⟩, ⟨269, true, (151189/1000000)⟩, ⟨569, true, (82681/250000)⟩] ++ state35
theorem checked36 : replayWithCorners facts clauses state35 steps36 = some state36 := by
  decide +kernel

def kept37 : List Endpoint := [⟨149, true, (20221/200000)⟩, ⟨479, true, (61231/500000)⟩, ⟨129, true, (101647/1000000)⟩, ⟨248, true, (102757/1000000)⟩, ⟨358, true, (22857/200000)⟩, ⟨126, true, (160803/1000000)⟩, ⟨269, true, (151189/1000000)⟩, ⟨569, true, (82681/250000)⟩, ⟨259, true, (419227/1000000)⟩, ⟨258, true, (71019/200000)⟩, ⟨247, false, (115169/200000)⟩, ⟨237, true, (288651/1000000)⟩, ⟨15, true, (178903/500000)⟩, ⟨38, true, (38769/125000)⟩, ⟨37, true, (7857/25000)⟩, ⟨13, true, (35961/100000)⟩, ⟨249, true, (702501/1000000)⟩, ⟨124, true, (143421/200000)⟩, ⟨127, true, (25519/125000)⟩, ⟨17, true, (158201/1000000)⟩, ⟨579, true, (128689/1000000)⟩, ⟨27, true, (8059/62500)⟩, ⟨146, false, (618887/1000000)⟩, ⟨457, true, (306/3125)⟩, ⟨16, true, (17361/100000)⟩, ⟨568, true, (33819/200000)⟩, ⟨467, true, (1709/10000)⟩, ⟨278, true, (63923/200000)⟩, ⟨267, true, (102651/1000000)⟩, ⟨368, true, (15519/125000)⟩, ⟨245, true, (382819/1000000)⟩, ⟨24, true, (37467/125000)⟩, ⟨157, true, (21321/200000)⟩, ⟨257, true, (71773/500000)⟩, ⟨469, false, (627153/1000000)⟩, ⟨148, true, (116663/1000000)⟩, ⟨356, true, (155197/1000000)⟩, ⟨345, false, (115099/250000)⟩, ⟨128, false, (2302228876853/2750000000000)⟩, ⟨259, false, (739681/1000000)⟩, ⟨125, false, (101818948711/125000000000)⟩, ⟨249, false, (875763/1000000)⟩, ⟨124, false, (436498079629/500000000000)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (161672815851/250000000000)⟩, ⟨235, false, (739681/1000000)⟩, ⟨15, false, (40418835589/62500000000)⟩, ⟨14, false, (93571/125000)⟩, ⟨38, false, (55931092643/100000000000)⟩, ⟨35, false, (431959/500000)⟩, ⟨24, false, (162058394527/250000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (700315458749/2750000000000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (16413691883/125000000000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (134901/250000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (111557556563/250000000000)⟩, ⟨268, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (134901/250000)⟩, ⟨28, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked37 : references state36 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 24, 27, 28, 30, 31, 32, 35, 41, 44, 47, 48, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116] = some kept37 := by decide +kernel

def steps37 : List Step := [⟨.polynomial 60, [17, 69, 35, 75, 3, 24, 38], ⟨46, true, (11393/100000)⟩⟩, ⟨.polynomial 47, [31, 20, 59, 22, 18, 72, 41], ⟨47, true, (177011/1000000)⟩⟩, ⟨.polynomial 18, [32, 62, 67, 65, 68, 63, 46], ⟨456, true, (24603/125000)⟩⟩, ⟨.polynomial 21, [76, 58, 74, 66, 17, 61, 50], ⟨357, true, (88803/500000)⟩⟩, ⟨.polynomial 48, [37, 39, 31, 62, 13, 59, 46], ⟨578, true, (21017/200000)⟩⟩, ⟨.polynomial 22, [33, 5, 56, 22, 11, 60, 27], ⟨279, true, (147247/1000000)⟩⟩, ⟨.polynomial 23, [37, 38, 23, 77, 82, 29, 53], ⟨257, true, (71971/500000)⟩⟩, ⟨.polynomial 49, [37, 59, 63, 25, 15, 62, 48], ⟨157, true, (106851/1000000)⟩⟩]
def state37 : List Endpoint := [⟨157, true, (106851/1000000)⟩, ⟨257, true, (71971/500000)⟩, ⟨279, true, (147247/1000000)⟩, ⟨578, true, (21017/200000)⟩, ⟨357, true, (88803/500000)⟩, ⟨456, true, (24603/125000)⟩, ⟨47, true, (177011/1000000)⟩, ⟨46, true, (11393/100000)⟩] ++ kept37
theorem checked37 : replayWithCorners facts clauses kept37 steps37 = some state37 := by
  decide +kernel

def steps38 : List Step := [⟨.polynomial 24, [25, 59, 8, 36, 10, 34, 49], ⟨167, true, (53919/500000)⟩⟩, ⟨.polynomial 61, [70, 78, 21, 38, 24, 34, 58], ⟨168, true, (89947/500000)⟩⟩, ⟨.polynomial 27, [85, 9, 76], ⟨24, true, (29993/100000)⟩⟩, ⟨.polynomial 28, [9, 30, 66], ⟨14, true, (107053/250000)⟩⟩, ⟨.polynomial 51, [83, 31, 4], ⟨15, true, (89513/250000)⟩⟩, ⟨.polynomial 29, [79, 78, 10], ⟨245, true, (47853/125000)⟩⟩, ⟨.polynomial 32, [7, 8, 34], ⟨259, true, (209939/500000)⟩⟩, ⟨.polynomial 52, [20, 79, 5], ⟨128, true, (433697/1000000)⟩⟩]
def state38 : List Endpoint := [⟨128, true, (433697/1000000)⟩, ⟨259, true, (209939/500000)⟩, ⟨245, true, (47853/125000)⟩, ⟨15, true, (89513/250000)⟩, ⟨14, true, (107053/250000)⟩, ⟨24, true, (29993/100000)⟩, ⟨168, true, (89947/500000)⟩, ⟨167, true, (53919/500000)⟩] ++ state37
theorem checked38 : replayWithCorners facts clauses state37 steps38 = some state38 := by
  decide +kernel

def steps39 : List Step := [⟨.polynomial 53, [71, 42, 7], ⟨146, true, (185869/500000)⟩⟩, ⟨.polynomial 33, [43, 18, 68], ⟨469, true, (193181/500000)⟩⟩, ⟨.polynomial 54, [29, 28], ⟨234, true, (126169/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 3,8, false⟩, [69, 85, 18, 94, 32, 86, 81], ⟨368, true, (62077/500000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 5,7, false⟩, [68, 0, 89, 92, 91, 16, 15], ⟨567, true, (109077/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,4, false⟩, [67, 13, 40, 92, 10, 7, 38], ⟨247, true, (1901/5000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,6, false⟩, [68, 14, 41, 93, 97, 87, 27], ⟨267, true, (411/4000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,8, false⟩, [69, 15, 42, 94, 97, 32, 7], ⟨278, true, (319861/1000000)⟩⟩]
def state39 : List Endpoint := [⟨278, true, (319861/1000000)⟩, ⟨267, true, (411/4000)⟩, ⟨247, true, (1901/5000)⟩, ⟨567, true, (109077/1000000)⟩, ⟨368, true, (62077/500000)⟩, ⟨234, true, (126169/1000000)⟩, ⟨469, true, (193181/500000)⟩, ⟨146, true, (185869/500000)⟩] ++ state38
theorem checked39 : replayWithCorners facts clauses state38 steps39 = some state39 := by
  decide +kernel

def steps40 : List Step := [⟨.barycentric ⟨(0,5,1), 7, 4,6, true⟩, [70, 16, 43, 95, 23, 21, 7], ⟨467, true, (85641/500000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 0,7, true⟩, [70, 61, 90, 93, 46, 39, 96], ⟨67, true, (128363/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 5,8, true⟩, [70, 86, 31, 94, 35, 30, 80], ⟨568, true, (84551/500000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 0,1, true⟩, [70, 24, 92, 93, 103, 15, 14], ⟨16, true, (34781/200000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 2,9, true⟩, [71, 25, 93, 94, 44, 13], ⟨269, true, (151277/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 2,1, false⟩, [71, 84, 47, 7, 71], ⟨127, false, (399797/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 4,5, false⟩, [72, 85, 48, 8, 16, 88], ⟨457, true, (6123/62500)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 2,1, true⟩, [41, 6, 8, 97, 48, 49], ⟨126, true, (80463/500000)⟩⟩]
def state40 : List Endpoint := [⟨126, true, (80463/500000)⟩, ⟨457, true, (6123/62500)⟩, ⟨127, false, (399797/1000000)⟩, ⟨269, true, (151277/1000000)⟩, ⟨16, true, (34781/200000)⟩, ⟨568, true, (84551/500000)⟩, ⟨67, true, (128363/1000000)⟩, ⟨467, true, (85641/500000)⟩] ++ state39
theorem checked40 : replayWithCorners facts clauses state39 steps40 = some state40 := by
  decide +kernel

def kept41 : List Endpoint := [⟨126, true, (80463/500000)⟩, ⟨457, true, (6123/62500)⟩, ⟨127, false, (399797/1000000)⟩, ⟨269, true, (151277/1000000)⟩, ⟨16, true, (34781/200000)⟩, ⟨568, true, (84551/500000)⟩, ⟨67, true, (128363/1000000)⟩, ⟨467, true, (85641/500000)⟩, ⟨278, true, (319861/1000000)⟩, ⟨267, true, (411/4000)⟩, ⟨247, true, (1901/5000)⟩, ⟨567, true, (109077/1000000)⟩, ⟨368, true, (62077/500000)⟩, ⟨234, true, (126169/1000000)⟩, ⟨469, true, (193181/500000)⟩, ⟨245, true, (47853/125000)⟩, ⟨14, true, (107053/250000)⟩, ⟨24, true, (29993/100000)⟩, ⟨167, true, (53919/500000)⟩, ⟨157, true, (106851/1000000)⟩, ⟨257, true, (71971/500000)⟩, ⟨279, true, (147247/1000000)⟩, ⟨149, true, (20221/200000)⟩, ⟨479, true, (61231/500000)⟩, ⟨129, true, (101647/1000000)⟩, ⟨358, true, (22857/200000)⟩, ⟨569, true, (82681/250000)⟩, ⟨124, true, (143421/200000)⟩, ⟨469, false, (627153/1000000)⟩, ⟨148, true, (116663/1000000)⟩, ⟨356, true, (155197/1000000)⟩, ⟨345, false, (115099/250000)⟩, ⟨128, false, (2302228876853/2750000000000)⟩, ⟨259, false, (739681/1000000)⟩, ⟨125, false, (101818948711/125000000000)⟩, ⟨249, false, (875763/1000000)⟩, ⟨124, false, (436498079629/500000000000)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (161672815851/250000000000)⟩, ⟨235, false, (739681/1000000)⟩, ⟨15, false, (40418835589/62500000000)⟩, ⟨14, false, (93571/125000)⟩, ⟨38, false, (55931092643/100000000000)⟩, ⟨35, false, (431959/500000)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (700315458749/2750000000000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (16413691883/125000000000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (134901/250000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (111557556563/250000000000)⟩, ⟨268, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (134901/250000)⟩, ⟨28, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked41 : references state40 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 18, 20, 21, 23, 24, 25, 26, 32, 33, 34, 36, 39, 49, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109] = some kept41 := by decide +kernel

def steps41 : List Step := [⟨.barycentric ⟨(2,4,9), 6, 4,1, true⟩, [35, 14, 3, 59, 36, 22], ⟨146, false, (123751/200000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 0,2, false⟩, [0, 19, 8, 49, 18, 69, 68], ⟨27, true, (16133/125000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [1, 20, 9, 50, 51, 48, 28], ⟨579, true, (12873/100000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 0,1, true⟩, [31, 47, 26, 10, 19, 7, 65], ⟨17, true, (79253/500000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 2,1, true⟩, [32, 48, 27, 11, 31, 4, 28], ⟨127, true, (204487/1000000)⟩⟩, ⟨.polynomial 35, [14, 23], ⟨124, true, (358719/500000)⟩⟩, ⟨.polynomial 36, [15, 50], ⟨249, true, (3513/5000)⟩⟩, ⟨.polynomial 55, [71, 11, 60], ⟨13, true, (71981/200000)⟩⟩]
def state41 : List Endpoint := [⟨13, true, (71981/200000)⟩, ⟨249, true, (3513/5000)⟩, ⟨124, true, (358719/500000)⟩, ⟨127, true, (204487/1000000)⟩, ⟨17, true, (79253/500000)⟩, ⟨579, true, (12873/100000)⟩, ⟨27, true, (16133/125000)⟩, ⟨146, false, (123751/200000)⟩] ++ kept41
theorem checked41 : replayWithCorners facts clauses kept41 steps41 = some state41 := by
  decide +kernel

def steps42 : List Step := [⟨.polynomial 37, [72, 14, 60], ⟨37, true, (314363/1000000)⟩⟩, ⟨.polynomial 38, [73, 70, 21], ⟨38, true, (155077/500000)⟩⟩, ⟨.polynomial 56, [73, 6, 29], ⟨15, true, (358357/1000000)⟩⟩, ⟨.polynomial 40, [71, 20, 63], ⟨237, true, (231/800)⟩⟩, ⟨.polynomial 41, [48, 7, 60], ⟨247, false, (57551/100000)⟩⟩, ⟨.polynomial 43, [71, 70, 18], ⟨258, true, (177551/500000)⟩⟩, ⟨.polynomial 44, [34, 35, 11], ⟨259, true, (419919/1000000)⟩⟩, ⟨.polynomial 46, [26, 12, 59], ⟨569, true, (330807/1000000)⟩⟩]
def state42 : List Endpoint := [⟨569, true, (330807/1000000)⟩, ⟨259, true, (419919/1000000)⟩, ⟨258, true, (177551/500000)⟩, ⟨247, false, (57551/100000)⟩, ⟨237, true, (231/800)⟩, ⟨15, true, (358357/1000000)⟩, ⟨38, true, (155077/500000)⟩, ⟨37, true, (314363/1000000)⟩] ++ state41
theorem checked42 : replayWithCorners facts clauses state41 steps42 = some state42 := by
  decide +kernel

def steps43 : List Step := [⟨.polynomial 5, [75, 1, 9, 74, 53], ⟨269, true, (2364/15625)⟩⟩, ⟨.polynomial 57, [11, 26, 76, 12, 4], ⟨126, true, (161133/1000000)⟩⟩, ⟨.polynomial 58, [31, 68, 33, 73, 49], ⟨248, true, (3213/31250)⟩⟩, ⟨.polynomial 11, [87, 41, 81, 13, 60], ⟨129, true, (101693/1000000)⟩⟩, ⟨.polynomial 59, [30, 65, 41, 68, 22], ⟨479, true, (122693/1000000)⟩⟩, ⟨.polynomial 13, [14, 67, 1, 70, 54], ⟨149, true, (101123/1000000)⟩⟩, ⟨.polynomial 60, [16, 83, 51, 89, 3, 26, 54], ⟨46, true, (3563/31250)⟩⟩, ⟨.polynomial 47, [38, 19, 74, 21, 17, 86, 57], ⟨47, true, (44303/250000)⟩⟩]
def state43 : List Endpoint := [⟨47, true, (44303/250000)⟩, ⟨46, true, (3563/31250)⟩, ⟨149, true, (101123/1000000)⟩, ⟨479, true, (122693/1000000)⟩, ⟨129, true, (101693/1000000)⟩, ⟨248, true, (3213/31250)⟩, ⟨126, true, (161133/1000000)⟩, ⟨269, true, (2364/15625)⟩] ++ state42
theorem checked43 : replayWithCorners facts clauses state42 steps43 = some state43 := by
  decide +kernel

def steps44 : List Step := [⟨.polynomial 18, [39, 77, 82, 80, 83, 78, 62], ⟨456, true, (7873/40000)⟩⟩, ⟨.polynomial 21, [90, 73, 88, 81, 16, 76, 66], ⟨357, true, (177621/1000000)⟩⟩, ⟨.polynomial 48, [46, 55, 34, 77, 12, 74, 62], ⟨578, true, (4207/40000)⟩⟩, ⟨.polynomial 22, [36, 5, 71, 21, 10, 75, 26], ⟨279, true, (36841/250000)⟩⟩, ⟨.polynomial 23, [45, 47, 22, 91, 96, 29, 69], ⟨257, true, (28823/200000)⟩⟩, ⟨.polynomial 49, [44, 74, 78, 24, 14, 77, 64], ⟨157, true, (1337/12500)⟩⟩, ⟨.polynomial 24, [24, 74, 8, 39, 10, 37, 65], ⟨167, true, (5397/50000)⟩⟩, ⟨.polynomial 61, [85, 92, 20, 43, 23, 36, 74], ⟨168, true, (90017/500000)⟩⟩]
def state44 : List Endpoint := [⟨168, true, (90017/500000)⟩, ⟨167, true, (5397/50000)⟩, ⟨157, true, (1337/12500)⟩, ⟨257, true, (28823/200000)⟩, ⟨279, true, (36841/250000)⟩, ⟨578, true, (4207/40000)⟩, ⟨357, true, (177621/1000000)⟩, ⟨456, true, (7873/40000)⟩] ++ state43
theorem checked44 : replayWithCorners facts clauses state43 steps44 = some state44 := by
  decide +kernel

def kept45 : List Endpoint := [⟨168, true, (90017/500000)⟩, ⟨167, true, (5397/50000)⟩, ⟨157, true, (1337/12500)⟩, ⟨257, true, (28823/200000)⟩, ⟨279, true, (36841/250000)⟩, ⟨578, true, (4207/40000)⟩, ⟨357, true, (177621/1000000)⟩, ⟨456, true, (7873/40000)⟩, ⟨47, true, (44303/250000)⟩, ⟨46, true, (3563/31250)⟩, ⟨149, true, (101123/1000000)⟩, ⟨479, true, (122693/1000000)⟩, ⟨129, true, (101693/1000000)⟩, ⟨126, true, (161133/1000000)⟩, ⟨569, true, (330807/1000000)⟩, ⟨258, true, (177551/500000)⟩, ⟨247, false, (57551/100000)⟩, ⟨237, true, (231/800)⟩, ⟨38, true, (155077/500000)⟩, ⟨37, true, (314363/1000000)⟩, ⟨249, true, (3513/5000)⟩, ⟨124, true, (358719/500000)⟩, ⟨127, true, (204487/1000000)⟩, ⟨17, true, (79253/500000)⟩, ⟨579, true, (12873/100000)⟩, ⟨27, true, (16133/125000)⟩, ⟨467, true, (85641/500000)⟩, ⟨368, true, (62077/500000)⟩, ⟨358, true, (22857/200000)⟩, ⟨469, false, (627153/1000000)⟩, ⟨148, true, (116663/1000000)⟩, ⟨356, true, (155197/1000000)⟩, ⟨345, false, (115099/250000)⟩, ⟨128, false, (2302228876853/2750000000000)⟩, ⟨259, false, (739681/1000000)⟩, ⟨125, false, (101818948711/125000000000)⟩, ⟨249, false, (875763/1000000)⟩, ⟨124, false, (436498079629/500000000000)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (161672815851/250000000000)⟩, ⟨235, false, (739681/1000000)⟩, ⟨15, false, (40418835589/62500000000)⟩, ⟨14, false, (93571/125000)⟩, ⟨38, false, (55931092643/100000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (700315458749/2750000000000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (16413691883/125000000000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (111557556563/250000000000)⟩, ⟨268, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (134901/250000)⟩, ⟨28, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked45 : references state44 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 16, 18, 19, 20, 22, 23, 25, 26, 27, 28, 29, 30, 39, 44, 57, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101] = some kept45 := by decide +kernel

def steps45 : List Step := [⟨.polynomial 27, [66, 9, 58], ⟨24, true, (18751/62500)⟩⟩, ⟨.polynomial 28, [9, 24, 49], ⟨14, true, (214359/500000)⟩⟩, ⟨.polynomial 51, [64, 25, 4], ⟨15, true, (179233/500000)⟩⟩, ⟨.polynomial 29, [61, 60, 10], ⟨245, true, (15313/40000)⟩⟩, ⟨.polynomial 32, [7, 8, 28], ⟨259, true, (420209/1000000)⟩⟩, ⟨.polynomial 52, [18, 61, 5], ⟨128, true, (434167/1000000)⟩⟩, ⟨.polynomial 53, [54, 32, 7], ⟨146, true, (186111/500000)⟩⟩, ⟨.polynomial 33, [33, 18, 51], ⟨469, true, (15479/40000)⟩⟩]
def state45 : List Endpoint := [⟨469, true, (15479/40000)⟩, ⟨146, true, (186111/500000)⟩, ⟨128, true, (434167/1000000)⟩, ⟨259, true, (420209/1000000)⟩, ⟨245, true, (15313/40000)⟩, ⟨15, true, (179233/500000)⟩, ⟨14, true, (214359/500000)⟩, ⟨24, true, (18751/62500)⟩] ++ kept45
theorem checked45 : replayWithCorners facts clauses kept45 steps45 = some state45 := by
  decide +kernel

def steps46 : List Step := [⟨.polynomial 54, [25, 24], ⟨234, true, (126307/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 5,7, false⟩, [52, 36, 69, 72, 71, 15, 14], ⟨567, true, (54547/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,4, false⟩, [51, 12, 33, 72, 9, 6, 31], ⟨247, true, (19017/50000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,6, false⟩, [52, 13, 34, 73, 77, 68, 24], ⟨267, true, (102797/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,8, false⟩, [53, 14, 35, 74, 77, 27, 6], ⟨278, true, (159983/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,6, true⟩, [54, 15, 36, 75, 22, 20, 6], ⟨467, true, (42861/250000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 0,7, true⟩, [54, 45, 71, 73, 39, 33, 76], ⟨67, true, (64199/500000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 5,8, true⟩, [54, 68, 28, 74, 30, 43, 62], ⟨568, true, (169103/1000000)⟩⟩]
def state46 : List Endpoint := [⟨568, true, (169103/1000000)⟩, ⟨67, true, (64199/500000)⟩, ⟨467, true, (42861/250000)⟩, ⟨278, true, (159983/500000)⟩, ⟨267, true, (102797/1000000)⟩, ⟨247, true, (19017/50000)⟩, ⟨567, true, (54547/500000)⟩, ⟨234, true, (126307/1000000)⟩] ++ state45
theorem checked46 : replayWithCorners facts clauses state45 steps46 = some state46 := by
  decide +kernel

def steps47 : List Step := [⟨.barycentric ⟨(2,4,5), 6, 0,1, true⟩, [54, 23, 73, 74, 83, 14, 13], ⟨16, true, (174029/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 2,9, true⟩, [55, 24, 74, 75, 37, 12], ⟨269, true, (30267/200000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 2,1, false⟩, [55, 66, 40, 7, 55], ⟨127, false, (399657/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 4,5, false⟩, [56, 67, 41, 8, 15, 70], ⟨457, true, (9799/100000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 2,1, true⟩, [36, 6, 8, 78, 41, 42], ⟨126, true, (20149/125000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 4,1, true⟩, [57, 13, 3, 79, 58, 31], ⟨146, false, (123739/200000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 0,2, false⟩, [0, 23, 8, 70, 21, 89, 88], ⟨27, true, (32279/250000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [1, 24, 9, 71, 72, 69, 37], ⟨579, true, (64373/500000)⟩⟩]
def state47 : List Endpoint := [⟨579, true, (64373/500000)⟩, ⟨27, true, (32279/250000)⟩, ⟨146, false, (123739/200000)⟩, ⟨126, true, (20149/125000)⟩, ⟨457, true, (9799/100000)⟩, ⟨127, false, (399657/1000000)⟩, ⟨269, true, (30267/200000)⟩, ⟨16, true, (174029/1000000)⟩] ++ state46
theorem checked47 : replayWithCorners facts clauses state46 steps47 = some state47 := by
  decide +kernel

def steps48 : List Step := [⟨.barycentric ⟨(4,9,6), 7, 0,1, true⟩, [53, 68, 35, 10, 22, 7, 85], ⟨17, true, (31727/200000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 2,1, true⟩, [54, 69, 36, 11, 46, 4, 37], ⟨127, true, (204641/1000000)⟩⟩, ⟨.polynomial 35, [14, 27], ⟨124, true, (717587/1000000)⟩⟩, ⟨.polynomial 36, [15, 71], ⟨249, true, (702647/1000000)⟩⟩, ⟨.polynomial 37, [91, 13, 80], ⟨37, true, (157199/500000)⟩⟩, ⟨.polynomial 40, [88, 17, 81], ⟨237, true, (288797/1000000)⟩⟩, ⟨.polynomial 41, [67, 4, 78], ⟨247, false, (143839/250000)⟩⟩, ⟨.polynomial 43, [88, 87, 15], ⟨258, true, (355103/1000000)⟩⟩]
def state48 : List Endpoint := [⟨258, true, (355103/1000000)⟩, ⟨247, false, (143839/250000)⟩, ⟨237, true, (288797/1000000)⟩, ⟨37, true, (157199/500000)⟩, ⟨249, true, (702647/1000000)⟩, ⟨124, true, (717587/1000000)⟩, ⟨127, true, (204641/1000000)⟩, ⟨17, true, (31727/200000)⟩] ++ state47
theorem checked48 : replayWithCorners facts clauses state47 steps48 = some state48 := by
  decide +kernel

def kept49 : List Endpoint := [⟨258, true, (355103/1000000)⟩, ⟨247, false, (143839/250000)⟩, ⟨237, true, (288797/1000000)⟩, ⟨37, true, (157199/500000)⟩, ⟨249, true, (702647/1000000)⟩, ⟨124, true, (717587/1000000)⟩, ⟨127, true, (204641/1000000)⟩, ⟨17, true, (31727/200000)⟩, ⟨579, true, (64373/500000)⟩, ⟨27, true, (32279/250000)⟩, ⟨146, false, (123739/200000)⟩, ⟨457, true, (9799/100000)⟩, ⟨127, false, (399657/1000000)⟩, ⟨16, true, (174029/1000000)⟩, ⟨467, true, (42861/250000)⟩, ⟨278, true, (159983/500000)⟩, ⟨267, true, (102797/1000000)⟩, ⟨247, true, (19017/50000)⟩, ⟨567, true, (54547/500000)⟩, ⟨234, true, (126307/1000000)⟩, ⟨245, true, (15313/40000)⟩, ⟨24, true, (18751/62500)⟩, ⟨157, true, (1337/12500)⟩, ⟨257, true, (28823/200000)⟩, ⟨279, true, (36841/250000)⟩, ⟨456, true, (7873/40000)⟩, ⟨149, true, (101123/1000000)⟩, ⟨38, true, (155077/500000)⟩, ⟨368, true, (62077/500000)⟩, ⟨469, false, (627153/1000000)⟩, ⟨148, true, (116663/1000000)⟩, ⟨345, false, (115099/250000)⟩, ⟨128, false, (2302228876853/2750000000000)⟩, ⟨259, false, (739681/1000000)⟩, ⟨125, false, (101818948711/125000000000)⟩, ⟨249, false, (875763/1000000)⟩, ⟨124, false, (436498079629/500000000000)⟩, ⟨245, false, (69/100)⟩, ⟨15, false, (40418835589/62500000000)⟩, ⟨14, false, (93571/125000)⟩, ⟨38, false, (55931092643/100000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (16413691883/125000000000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (111557556563/250000000000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (134901/250000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked49 : references state48 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 15, 18, 19, 20, 21, 22, 23, 28, 31, 34, 35, 36, 39, 42, 50, 59, 61, 62, 64, 65, 66, 67, 68, 69, 70, 73, 74, 75, 76, 77, 78, 80, 81, 82, 83, 85, 86, 87, 89, 90, 91, 92, 93, 94, 95, 96, 98, 99, 100] = some kept49 := by decide +kernel

def steps49 : List Step := [⟨.polynomial 44, [23, 24, 8], ⟨259, true, (16809/40000)⟩⟩, ⟨.polynomial 46, [19, 9, 42], ⟨569, true, (8271/25000)⟩⟩, ⟨.polynomial 5, [54, 1, 6, 53, 39], ⟨269, true, (151343/1000000)⟩⟩, ⟨.polynomial 57, [8, 19, 55, 9, 4], ⟨126, true, (80643/500000)⟩⟩, ⟨.polynomial 58, [23, 50, 24, 53, 35], ⟨248, true, (25711/250000)⟩⟩, ⟨.polynomial 11, [65, 31, 60, 10, 44], ⟨129, true, (50857/500000)⟩⟩, ⟨.polynomial 59, [23, 48, 30, 50, 18], ⟨479, true, (30699/250000)⟩⟩, ⟨.polynomial 13, [11, 50, 1, 52, 40], ⟨149, true, (25283/250000)⟩⟩]
def state49 : List Endpoint := [⟨149, true, (25283/250000)⟩, ⟨479, true, (30699/250000)⟩, ⟨129, true, (50857/500000)⟩, ⟨248, true, (25711/250000)⟩, ⟨126, true, (80643/500000)⟩, ⟨269, true, (151343/1000000)⟩, ⟨569, true, (8271/25000)⟩, ⟨259, true, (16809/40000)⟩] ++ kept49
theorem checked49 : replayWithCorners facts clauses kept49 steps49 = some state49 := by
  decide +kernel

def steps50 : List Step := [⟨.polynomial 60, [13, 62, 38, 67, 3, 21, 40], ⟨46, true, (57027/500000)⟩⟩, ⟨.polynomial 47, [29, 16, 56, 18, 14, 65, 43], ⟨47, true, (177299/1000000)⟩⟩, ⟨.polynomial 21, [68, 54, 66, 60, 13, 57, 49], ⟨357, true, (177627/1000000)⟩⟩, ⟨.polynomial 48, [34, 41, 26, 58, 11, 55, 47], ⟨578, true, (52607/500000)⟩⟩, ⟨.polynomial 22, [28, 4, 53, 17, 9, 56, 22], ⟨279, true, (147417/1000000)⟩⟩, ⟨.polynomial 23, [34, 35, 18, 69, 73, 24, 52], ⟨257, true, (144193/1000000)⟩⟩, ⟨.polynomial 49, [34, 56, 59, 20, 13, 58, 49], ⟨157, true, (107009/1000000)⟩⟩, ⟨.polynomial 24, [20, 56, 7, 31, 9, 29, 50], ⟨167, true, (21597/200000)⟩⟩]
def state50 : List Endpoint := [⟨167, true, (21597/200000)⟩, ⟨157, true, (107009/1000000)⟩, ⟨257, true, (144193/1000000)⟩, ⟨279, true, (147417/1000000)⟩, ⟨578, true, (52607/500000)⟩, ⟨357, true, (177627/1000000)⟩, ⟨47, true, (177299/1000000)⟩, ⟨46, true, (57027/500000)⟩] ++ state49
theorem checked50 : replayWithCorners facts clauses state49 steps50 = some state50 := by
  decide +kernel

def steps51 : List Step := [⟨.polynomial 27, [75, 7, 68], ⟨24, true, (150027/500000)⟩⟩, ⟨.polynomial 28, [7, 24, 61], ⟨14, true, (214467/500000)⟩⟩, ⟨.polynomial 51, [74, 25, 3], ⟨15, true, (89661/250000)⟩⟩, ⟨.polynomial 32, [5, 6, 27], ⟨259, true, (105089/250000)⟩⟩, ⟨.polynomial 53, [64, 34, 4], ⟨146, true, (372429/1000000)⟩⟩, ⟨.polynomial 33, [35, 14, 62], ⟨469, true, (9681/25000)⟩⟩, ⟨.polynomial 54, [24, 23], ⟨234, true, (126371/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 5,7, false⟩, [63, 51, 77, 80, 79, 12, 11], ⟨567, true, (54551/500000)⟩⟩]
def state51 : List Endpoint := [⟨567, true, (54551/500000)⟩, ⟨234, true, (126371/1000000)⟩, ⟨469, true, (9681/25000)⟩, ⟨146, true, (372429/1000000)⟩, ⟨259, true, (105089/250000)⟩, ⟨15, true, (89661/250000)⟩, ⟨14, true, (214467/500000)⟩, ⟨24, true, (150027/500000)⟩] ++ state50
theorem checked51 : replayWithCorners facts clauses state50 steps51 = some state51 := by
  decide +kernel

def steps52 : List Step := [⟨.barycentric ⟨(0,5,1), 7, 2,4, false⟩, [62, 9, 31, 80, 7, 44, 29], ⟨247, true, (380401/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,6, false⟩, [63, 10, 32, 81, 84, 76, 21], ⟨267, true, (102819/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,6, true⟩, [64, 11, 33, 82, 17, 51, 5], ⟨467, true, (171513/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 0,1, true⟩, [64, 52, 78, 79, 87, 9, 8], ⟨16, true, (87041/500000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 2,9, true⟩, [65, 53, 79, 80, 32, 8], ⟨269, true, (151361/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 2,1, false⟩, [65, 73, 35, 4, 65], ⟨127, false, (99899/250000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 4,5, false⟩, [66, 74, 36, 5, 50, 77], ⟨457, true, (97999/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 2,1, true⟩, [32, 4, 5, 83, 36, 37], ⟨126, true, (80657/500000)⟩⟩]
def state52 : List Endpoint := [⟨126, true, (80657/500000)⟩, ⟨457, true, (97999/1000000)⟩, ⟨127, false, (99899/250000)⟩, ⟨269, true, (151361/1000000)⟩, ⟨16, true, (87041/500000)⟩, ⟨467, true, (171513/1000000)⟩, ⟨267, true, (102819/1000000)⟩, ⟨247, true, (380401/1000000)⟩] ++ state51
theorem checked52 : replayWithCorners facts clauses state51 steps52 = some state52 := by
  decide +kernel

def kept53 : List Endpoint := [⟨126, true, (80657/500000)⟩, ⟨457, true, (97999/1000000)⟩, ⟨127, false, (99899/250000)⟩, ⟨269, true, (151361/1000000)⟩, ⟨16, true, (87041/500000)⟩, ⟨467, true, (171513/1000000)⟩, ⟨267, true, (102819/1000000)⟩, ⟨247, true, (380401/1000000)⟩, ⟨567, true, (54551/500000)⟩, ⟨234, true, (126371/1000000)⟩, ⟨469, true, (9681/25000)⟩, ⟨14, true, (214467/500000)⟩, ⟨24, true, (150027/500000)⟩, ⟨167, true, (21597/200000)⟩, ⟨157, true, (107009/1000000)⟩, ⟨257, true, (144193/1000000)⟩, ⟨279, true, (147417/1000000)⟩, ⟨149, true, (25283/250000)⟩, ⟨479, true, (30699/250000)⟩, ⟨129, true, (50857/500000)⟩, ⟨569, true, (8271/25000)⟩, ⟨124, true, (717587/1000000)⟩, ⟨245, true, (15313/40000)⟩, ⟨456, true, (7873/40000)⟩, ⟨38, true, (155077/500000)⟩, ⟨469, false, (627153/1000000)⟩, ⟨148, true, (116663/1000000)⟩, ⟨345, false, (115099/250000)⟩, ⟨128, false, (2302228876853/2750000000000)⟩, ⟨259, false, (739681/1000000)⟩, ⟨125, false, (101818948711/125000000000)⟩, ⟨249, false, (875763/1000000)⟩, ⟨124, false, (436498079629/500000000000)⟩, ⟨245, false, (69/100)⟩, ⟨15, false, (40418835589/62500000000)⟩, ⟨14, false, (93571/125000)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (16413691883/125000000000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked53 : references state52 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 14, 15, 16, 17, 18, 19, 24, 25, 26, 30, 37, 52, 57, 59, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 73, 74, 75, 76, 77, 78, 79, 80, 81, 83, 84, 85, 86, 87, 88, 91, 92, 93] = some kept53 := by decide +kernel

def steps53 : List Step := [⟨.barycentric ⟨(2,4,9), 6, 4,1, true⟩, [31, 10, 3, 46, 32, 17], ⟨146, false, (154667/250000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 0,2, false⟩, [0, 14, 6, 40, 13, 53, 52], ⟨27, true, (6457/50000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [1, 15, 7, 41, 42, 40, 22], ⟨579, true, (8047/62500)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 0,1, true⟩, [28, 39, 21, 8, 14, 7, 52], ⟨17, true, (158691/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 2,1, true⟩, [29, 40, 22, 9, 25, 4, 23], ⟨127, true, (20471/100000)⟩⟩, ⟨.polynomial 35, [11, 18], ⟨124, true, (358827/500000)⟩⟩, ⟨.polynomial 36, [12, 42], ⟨249, true, (702669/1000000)⟩⟩, ⟨.polynomial 41, [39, 2, 46], ⟨247, false, (575287/1000000)⟩⟩]
def state53 : List Endpoint := [⟨247, false, (575287/1000000)⟩, ⟨249, true, (702669/1000000)⟩, ⟨124, true, (358827/500000)⟩, ⟨127, true, (20471/100000)⟩, ⟨17, true, (158691/1000000)⟩, ⟨579, true, (8047/62500)⟩, ⟨27, true, (6457/50000)⟩, ⟨146, false, (154667/250000)⟩] ++ kept53
theorem checked53 : replayWithCorners facts clauses kept53 steps53 = some state53 := by
  decide +kernel

def steps54 : List Step := [⟨.polynomial 44, [23, 24, 5], ⟨259, true, (210181/500000)⟩⟩, ⟨.polynomial 46, [17, 6, 45], ⟨569, true, (165427/500000)⟩⟩, ⟨.polynomial 5, [56, 1, 3, 55, 43], ⟨269, true, (30273/200000)⟩⟩, ⟨.polynomial 57, [5, 17, 57, 6, 3], ⟨126, true, (40339/250000)⟩⟩, ⟨.polynomial 58, [21, 53, 34, 56, 39], ⟨248, true, (102857/1000000)⟩⟩, ⟨.polynomial 11, [65, 30, 62, 7, 48], ⟨129, true, (101723/1000000)⟩⟩, ⟨.polynomial 59, [21, 51, 30, 53, 16], ⟨479, true, (122841/1000000)⟩⟩, ⟨.polynomial 13, [8, 53, 1, 55, 44], ⟨149, true, (6321/62500)⟩⟩]
def state54 : List Endpoint := [⟨149, true, (6321/62500)⟩, ⟨479, true, (122841/1000000)⟩, ⟨129, true, (101723/1000000)⟩, ⟨248, true, (102857/1000000)⟩, ⟨126, true, (40339/250000)⟩, ⟨269, true, (30273/200000)⟩, ⟨569, true, (165427/500000)⟩, ⟨259, true, (210181/500000)⟩] ++ state53
theorem checked54 : replayWithCorners facts clauses state53 steps54 = some state54 := by
  decide +kernel

def steps55 : List Step := [⟨.polynomial 60, [10, 64, 42, 67, 3, 20, 44], ⟨46, true, (11407/100000)⟩⟩, ⟨.polynomial 47, [39, 13, 59, 15, 11, 67, 47], ⟨47, true, (22167/125000)⟩⟩, ⟨.polynomial 22, [24, 2, 54, 12, 7, 57, 17], ⟨279, true, (147441/1000000)⟩⟩, ⟨.polynomial 23, [31, 33, 13, 69, 71, 20, 54], ⟨257, true, (144227/1000000)⟩⟩, ⟨.polynomial 49, [42, 57, 60, 15, 11, 59, 51], ⟨157, true, (107031/1000000)⟩⟩, ⟨.polynomial 24, [15, 57, 5, 27, 7, 26, 52], ⟨167, true, (21601/200000)⟩⟩, ⟨.polynomial 27, [73, 5, 68], ⟨24, true, (30007/100000)⟩⟩, ⟨.polynomial 28, [5, 19, 62], ⟨14, true, (429027/1000000)⟩⟩]
def state55 : List Endpoint := [⟨14, true, (429027/1000000)⟩, ⟨24, true, (30007/100000)⟩, ⟨167, true, (21601/200000)⟩, ⟨157, true, (107031/1000000)⟩, ⟨257, true, (144227/1000000)⟩, ⟨279, true, (147441/1000000)⟩, ⟨47, true, (22167/125000)⟩, ⟨46, true, (11407/100000)⟩] ++ state54
theorem checked55 : replayWithCorners facts clauses state54 steps55 = some state55 := by
  decide +kernel

def kept56 : List Endpoint := [⟨14, true, (429027/1000000)⟩, ⟨24, true, (30007/100000)⟩, ⟨167, true, (21601/200000)⟩, ⟨157, true, (107031/1000000)⟩, ⟨257, true, (144227/1000000)⟩, ⟨279, true, (147441/1000000)⟩, ⟨46, true, (11407/100000)⟩, ⟨149, true, (6321/62500)⟩, ⟨479, true, (122841/1000000)⟩, ⟨129, true, (101723/1000000)⟩, ⟨126, true, (40339/250000)⟩, ⟨569, true, (165427/500000)⟩, ⟨247, false, (575287/1000000)⟩, ⟨124, true, (358827/500000)⟩, ⟨127, true, (20471/100000)⟩, ⟨17, true, (158691/1000000)⟩, ⟨467, true, (171513/1000000)⟩, ⟨245, true, (15313/40000)⟩, ⟨456, true, (7873/40000)⟩, ⟨38, true, (155077/500000)⟩, ⟨469, false, (627153/1000000)⟩, ⟨259, false, (739681/1000000)⟩, ⟨125, false, (101818948711/125000000000)⟩, ⟨249, false, (875763/1000000)⟩, ⟨124, false, (436498079629/500000000000)⟩, ⟨245, false, (69/100)⟩, ⟨15, false, (40418835589/62500000000)⟩, ⟨14, false, (93571/125000)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨145, true, (16413691883/125000000000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked56 : references state55 [0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 12, 14, 16, 18, 19, 20, 29, 46, 47, 48, 49, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77] = some kept56 := by decide +kernel

def steps56 : List Step := [⟨.polynomial 51, [41, 15, 3], ⟨15, true, (179361/500000)⟩⟩, ⟨.polynomial 62, [25, 38, 11], ⟨146, false, (618641/1000000)⟩⟩, ⟨.polynomial 53, [33, 18, 4], ⟨146, true, (186259/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,4, false⟩, [29, 6, 18, 44, 4, 20, 16], ⟨247, true, (95107/250000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,6, false⟩, [30, 7, 19, 45, 46, 40, 14], ⟨267, true, (10283/100000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,6, true⟩, [31, 8, 20, 46, 11, 23, 2], ⟨467, true, (171543/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 0,1, true⟩, [31, 24, 42, 43, 49, 6, 5], ⟨16, true, (34821/200000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 4,5, false⟩, [31, 38, 21, 3, 24, 40], ⟨457, true, (98003/1000000)⟩⟩]
def state56 : List Endpoint := [⟨457, true, (98003/1000000)⟩, ⟨16, true, (34821/200000)⟩, ⟨467, true, (171543/1000000)⟩, ⟨267, true, (10283/100000)⟩, ⟨247, true, (95107/250000)⟩, ⟨146, true, (186259/500000)⟩, ⟨146, false, (618641/1000000)⟩, ⟨15, true, (179361/500000)⟩] ++ kept56
theorem checked56 : replayWithCorners facts clauses kept56 steps56 = some state56 := by
  decide +kernel

def steps57 : List Step := [⟨.barycentric ⟨(2,4,7), 6, 2,1, true⟩, [20, 2, 3, 45, 21, 22], ⟨126, true, (16137/100000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 0,2, false⟩, [7, 11, 3, 40, 10, 52, 51], ⟨27, true, (129151/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [8, 12, 4, 41, 42, 40, 21], ⟨579, true, (32189/250000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 0,1, true⟩, [31, 39, 19, 5, 11, 4, 51], ⟨17, true, (31743/200000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 2,1, true⟩, [32, 40, 20, 6, 25, 3, 21], ⟨127, true, (102371/500000)⟩⟩, ⟨.polynomial 35, [8, 15], ⟨124, true, (143537/200000)⟩⟩, ⟨.polynomial 36, [9, 42], ⟨249, true, (17567/25000)⟩⟩, ⟨.polynomial 1, [39, 52, 6], ⟨146, false, (618627/1000000)⟩⟩]
def state57 : List Endpoint := [⟨146, false, (618627/1000000)⟩, ⟨249, true, (17567/25000)⟩, ⟨124, true, (143537/200000)⟩, ⟨127, true, (102371/500000)⟩, ⟨17, true, (31743/200000)⟩, ⟨579, true, (32189/250000)⟩, ⟨27, true, (129151/1000000)⟩, ⟨126, true, (16137/100000)⟩] ++ state56
theorem checked57 : replayWithCorners facts clauses state56 steps57 = some state57 := by
  decide +kernel

def steps58 : List Step := [⟨.polynomial 41, [40, 3, 47], ⟨247, false, (115051/200000)⟩⟩, ⟨.polynomial 44, [21, 22, 6], ⟨259, true, (52553/125000)⟩⟩, ⟨.polynomial 5, [55, 0, 3, 54, 43], ⟨269, true, (75687/500000)⟩⟩, ⟨.polynomial 57, [5, 14, 56, 6, 2], ⟨126, true, (16139/100000)⟩⟩, ⟨.polynomial 11, [63, 27, 60, 6, 47], ⟨129, true, (3179/31250)⟩⟩, ⟨.polynomial 13, [6, 51, 0, 53, 42], ⟨149, true, (50569/500000)⟩⟩, ⟨.polynomial 47, [39, 10, 55, 12, 8, 63, 44], ⟨47, true, (177353/1000000)⟩⟩, ⟨.polynomial 22, [18, 1, 51, 9, 4, 54, 7], ⟨279, true, (147459/1000000)⟩⟩]
def state58 : List Endpoint := [⟨279, true, (147459/1000000)⟩, ⟨47, true, (177353/1000000)⟩, ⟨149, true, (50569/500000)⟩, ⟨129, true, (3179/31250)⟩, ⟨126, true, (16139/100000)⟩, ⟨269, true, (75687/500000)⟩, ⟨259, true, (52553/125000)⟩, ⟨247, false, (115051/200000)⟩] ++ state57
theorem checked58 : replayWithCorners facts clauses state57 steps58 = some state58 := by
  decide +kernel

def kept59 : List Endpoint := [⟨279, true, (147459/1000000)⟩, ⟨47, true, (177353/1000000)⟩, ⟨126, true, (16139/100000)⟩, ⟨259, true, (52553/125000)⟩, ⟨249, true, (17567/25000)⟩, ⟨124, true, (143537/200000)⟩, ⟨127, true, (102371/500000)⟩, ⟨17, true, (31743/200000)⟩, ⟨579, true, (32189/250000)⟩, ⟨457, true, (98003/1000000)⟩, ⟨24, true, (30007/100000)⟩, ⟨157, true, (107031/1000000)⟩, ⟨245, true, (15313/40000)⟩, ⟨38, true, (155077/500000)⟩, ⟨249, false, (875763/1000000)⟩, ⟨15, false, (40418835589/62500000000)⟩, ⟨14, false, (93571/125000)⟩, ⟨179, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked59 : references state58 [0, 1, 4, 6, 9, 10, 11, 12, 13, 16, 25, 27, 41, 43, 47, 50, 51, 53, 54, 55, 56, 58, 59, 60, 62, 63, 65, 66, 67, 68] = some kept59 := by decide +kernel

def steps59 : List Step := [⟨.polynomial 23, [10, 11, 5, 26, 28, 9, 16], ⟨257, true, (144243/1000000)⟩⟩, ⟨.polynomial 49, [13, 18, 21, 7, 4, 20, 15], ⟨157, true, (107041/1000000)⟩⟩, ⟨.polynomial 28, [3, 9, 21], ⟨14, true, (107267/250000)⟩⟩, ⟨.polynomial 63, [27, 5, 24], ⟨123, true, (34739/100000)⟩⟩, ⟨.polynomial 32, [3, 4, 12], ⟨259, true, (210229/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,6, false⟩, [20, 3, 12, 31, 32, 28, 7], ⟨267, true, (51417/500000)⟩⟩]
def state59 : List Endpoint := [⟨267, true, (51417/500000)⟩, ⟨259, true, (210229/500000)⟩, ⟨123, true, (34739/100000)⟩, ⟨14, true, (107267/250000)⟩, ⟨157, true, (107041/1000000)⟩, ⟨257, true, (144243/1000000)⟩] ++ kept59
theorem checked59 : replayWithCorners facts clauses kept59 steps59 = some state59 := by
  decide +kernel

def factor0 : Polynomial := [(-1,[0, 1]), (1,[0, 2]), ((-93/1000),[])]
def factor1 : Polynomial := [(1,[2, 11]), (-1,[0, 2]), (1,[0, 10]), ((-155077/500000),[])]
def factor2 : Polynomial := [(1,[5]), (-1,[0]), ((-107267/250000),[])]
def factor3 : Polynomial := [(1,[2, 5]), (-1,[1, 5]), ((-34739/100000),[])]
def factor4 : Polynomial := [(1,[13]), (-1,[1, 13]), (-1,[3, 12]), (1,[1, 3]), ((-17567/25000),[])]
def factor5 : Polynomial := [(1,[5]), (-1,[1, 5]), (1,[1, 3]), ((-143537/200000),[])]
def factor6 : Polynomial := [(1,[4, 13]), (-1,[1, 13]), (-1,[12]), (1,[1]), ((-210229/500000),[])]
def factor7 : Polynomial := [(-1,[11]), (1,[2, 11]), (1,[3, 10]), (-1,[2, 3]), ((-93/1000),[])]
def factor8 : Polynomial := [(1,[4, 13]), (1,[5, 12]), (-1,[4, 5]), (-1,[12]), ((-93/1000),[])]
def factor9 : Polynomial := [(1,[2, 7]), (-1,[1, 7]), ((-93/1000),[])]
def factor10 : Polynomial := [(-1,[2, 7]), (-1,[5, 6]), (1,[2, 5]), ((-93/1000),[])]
def factor11 : Polynomial := [(1,[8, 13]), (-1,[1, 13]), (-1,[9, 12]), (1,[1, 9]), ((-147459/1000000),[])]
def factor12 : Polynomial := [(1,[6, 9]), (-1,[1, 9]), (-1,[7, 8]), (1,[1, 7]), ((-51417/500000),[])]
def factor13 : Polynomial := [(-1,[9]), (-1,[5, 8]), (1,[5]), (1,[3, 8]), ((-93/1000),[])]
def factor14 : Polynomial := [(1,[4, 9]), (-1,[0, 4]), (-1,[8]), (1,[0, 8]), ((-93/1000),[])]
def factor15 : Polynomial := [(1,[6, 11]), (-1,[0, 6]), (-1,[7, 10]), (1,[0, 10]), ((-93/1000),[])]
def factor16 : Polynomial := [(1,[2]),(-1,[4])]
def factor17 : Polynomial := [(1,[0, 2]), (-1,[0, 1]), ((-93/1000),[])]
def factor18 : Polynomial := [(1,[4]), (-1,[12]), (-1,[4, 5]), (1,[5, 12]), ((-93/1000),[])]
def factor19 : Polynomial := [(1,[5, 12]), (-1,[0, 12]), ((-93/1000),[])]
def factor20 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor21 : Polynomial := [(1,[4]),(-1,[3])]
def factor22 : Polynomial := [(1,[3]),(-1,[3,1]),(-93/250,[])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13, factor14, factor15, factor16, factor17, factor18, factor19, factor20, factor21, factor22]
theorem coordinateFactors_hold (p : MixedPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state59, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
  · have he := hb (⟨23, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,3) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,3)) at he
    rw [← hsg] at he
    unfold factor0
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨38, true, (155077/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,8) true hs (by decide) (by decide +kernel)
    change (((155077/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,8)) at he
    rw [← hsg] at he
    unfold factor1
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨14, true, (107267/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,1) true hs (by decide) (by decide +kernel)
    change (((107267/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,1)) at he
    rw [← hsg] at he
    unfold factor2
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨123, true, (34739/100000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,1) true hs (by decide) (by decide +kernel)
    change (((34739/100000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,1)) at he
    rw [← hsg] at he
    unfold factor3
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨249, true, (17567/25000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,9) true hs (by decide) (by decide +kernel)
    change (((17567/25000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,9)) at he
    rw [← hsg] at he
    unfold factor4
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨124, true, (143537/200000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,1) true hs (by decide) (by decide +kernel)
    change (((143537/200000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,1)) at he
    rw [← hsg] at he
    unfold factor5
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨259, true, (210229/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,5,9) true hs (by decide) (by decide +kernel)
    change (((210229/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,5,9)) at he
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
  · have he := hb (⟨159, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,1,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,1,9)) at he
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
  · have he := hb (⟨279, true, (147459/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,7,9) true hs (by decide) (by decide +kernel)
    change (((147459/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,7,9)) at he
    rw [← hsg] at he
    unfold factor11
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨267, true, (51417/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,6,7) true hs (by decide) (by decide +kernel)
    change (((51417/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,6,7)) at he
    rw [← hsg] at he
    unfold factor12
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨147, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,7)) at he
    rw [← hsg] at he
    unfold factor13
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨57, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,5,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,5,7)) at he
    rw [← hsg] at he
    unfold factor14
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨68, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,6,8) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,6,8)) at he
    rw [← hsg] at he
    unfold factor15
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.2.2
    unfold factor16
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.projected_budgets.2.t2
    unfold factor17
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t7
    unfold factor18
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t8
    unfold factor19
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t1
    unfold factor20
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.contact_order
    unfold factor21
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.simple_cap_costs.1
    unfold factor22
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    nlinarith only [he]

def terminalBox : Box := [((15811/125000),(444571/1000000)), ((124493/1000000),(231323/500000)), ((544909/1000000),(429847/500000)), ((6639/15625),(429847/500000)), ((544909/1000000),(429847/500000)), ((297457/500000),(109189/125000)), ((140297/500000),(628767/1000000)), ((15811/125000),(433947/1000000)), ((27191/100000),(267109/500000)), ((102123/200000),(194247/250000)), ((151469/200000),1), ((39489/200000),(31657/55000)), ((124493/1000000),(439823/1000000)), ((76623/100000),1)]

def box0 : Box := [((125729/1000000),(13913/31250)), ((124237/1000000),(29161/62500)), ((134901/250000),(431959/500000)), ((106193/250000),(431959/500000)), ((108939/200000),(431959/500000)), ((589777/1000000),(218571/250000)), ((55711/200000),(633369/1000000)), ((31429/250000),(87749/200000)), ((134941/500000),(67497/125000)), ((505873/1000000),(778919/1000000)), ((29743/40000),1), ((185703/1000000),(31657/55000)), ((124237/1000000),(22173/50000)), ((381429/500000),1)]
def cutGroup0 : List Cut := [⟨0,0,true,(125729/1000000)⟩, ⟨1,11,true,(185703/1000000)⟩, ⟨2,0,false,(13913/31250)⟩, ⟨3,1,false,(29161/62500)⟩, ⟨4,13,true,(381429/500000)⟩, ⟨5,5,true,(589777/1000000)⟩, ⟨6,4,true,(108939/200000)⟩, ⟨6,12,false,(22173/50000)⟩]
theorem cutCheck0 : refineBox coordinateFactors Stage0.terminalBox cutGroup0 = some box0 := by
  decide +kernel

def box1 : Box := [((125729/1000000),(13913/31250)), ((124237/1000000),(29161/62500)), ((134901/250000),(215719/250000)), ((106193/250000),(431959/500000)), ((108939/200000),(431959/500000)), ((589777/1000000),(874271/1000000)), ((140047/500000),(158059/250000)), ((125907/1000000),(87749/200000)), ((16981/62500),(67497/125000)), ((505873/1000000),(778459/1000000)), ((746217/1000000),1), ((185703/1000000),(31657/55000)), ((124237/1000000),(22173/50000)), ((381429/500000),1)]
def cutGroup1 : List Cut := [⟨7,2,false,(215719/250000)⟩, ⟨7,10,true,(746217/1000000)⟩, ⟨8,5,false,(874271/1000000)⟩, ⟨9,7,true,(125907/1000000)⟩, ⟨10,6,false,(158059/250000)⟩, ⟨11,8,true,(16981/62500)⟩, ⟨12,6,true,(140047/500000)⟩, ⟨13,9,false,(778459/1000000)⟩]
theorem cutCheck1 : refineBox coordinateFactors box0 cutGroup1 = some box1 := by
  decide +kernel

def box2 : Box := [((125907/1000000),(13913/31250)), ((124237/1000000),(29161/62500)), ((108939/200000),(215719/250000)), ((106193/250000),(431959/500000)), ((108939/200000),(215719/250000)), ((589777/1000000),(874093/1000000)), ((140047/500000),(158059/250000)), ((125907/1000000),(217319/500000)), ((16981/62500),(538627/1000000)), ((50833/100000),(778459/1000000)), ((746217/1000000),1), ((185703/1000000),(31657/55000)), ((1243/10000),(22173/50000)), ((381429/500000),1)]
def cutGroup2 : List Cut := [⟨14,8,false,(538627/1000000)⟩, ⟨14,9,true,(50833/100000)⟩, ⟨15,7,false,(217319/500000)⟩, ⟨16,2,true,(108939/200000)⟩, ⟨16,4,false,(215719/250000)⟩, ⟨17,0,true,(125907/1000000)⟩, ⟨18,5,false,(874093/1000000)⟩, ⟨19,12,true,(1243/10000)⟩]
theorem cutCheck2 : refineBox coordinateFactors box1 cutGroup2 = some box2 := by
  decide +kernel

def box3 : Box := [((125917/1000000),(17801/40000)), ((1243/10000),(465447/1000000)), ((108939/200000),(215719/250000)), ((424803/1000000),(215719/250000)), ((108939/200000),(215719/250000)), ((589777/1000000),(874093/1000000)), ((140047/500000),(158059/250000)), ((125907/1000000),(217319/500000)), ((16981/62500),(538627/1000000)), ((50833/100000),(778459/1000000)), ((746217/1000000),1), ((197257/1000000),(31657/55000)), ((1243/10000),(22173/50000)), ((763839/1000000),1)]
def cutGroup3 : List Cut := [⟨20,1,true,(1243/10000)⟩, ⟨21,3,false,(215719/250000)⟩, ⟨22,3,true,(424803/1000000)⟩, ⟨0,0,true,(125917/1000000)⟩, ⟨1,11,true,(197257/1000000)⟩, ⟨2,0,false,(17801/40000)⟩, ⟨3,1,false,(465447/1000000)⟩, ⟨4,13,true,(763839/1000000)⟩]
theorem cutCheck3 : refineBox coordinateFactors box2 cutGroup3 = some box3 := by
  decide +kernel

def box4 : Box := [((125917/1000000),(17801/40000)), ((1243/10000),(465447/1000000)), ((108939/200000),(860281/1000000)), ((424803/1000000),(215719/250000)), ((272379/500000),(215719/250000)), ((18477/31250),(874083/1000000)), ((140047/500000),(629519/1000000)), ((126361/1000000),(217319/500000)), ((16981/62500),(538627/1000000)), ((50833/100000),(778459/1000000)), ((378279/500000),1), ((197257/1000000),(31657/55000)), ((1243/10000),(221209/500000)), ((763839/1000000),1)]
def cutGroup4 : List Cut := [⟨5,5,true,(18477/31250)⟩, ⟨6,4,true,(272379/500000)⟩, ⟨6,12,false,(221209/500000)⟩, ⟨7,2,false,(860281/1000000)⟩, ⟨7,10,true,(378279/500000)⟩, ⟨8,5,false,(874083/1000000)⟩, ⟨9,7,true,(126361/1000000)⟩, ⟨10,6,false,(629519/1000000)⟩]
theorem cutCheck4 : refineBox coordinateFactors box3 cutGroup4 = some box4 := by
  decide +kernel

def box5 : Box := [((125917/1000000),(17801/40000)), ((1243/10000),(465447/1000000)), ((272379/500000),(860281/1000000)), ((424803/1000000),(215719/250000)), ((272379/500000),(860281/1000000)), ((18477/31250),(874083/1000000)), ((56067/200000),(629519/1000000)), ((126361/1000000),(434213/1000000)), ((271759/1000000),(537363/1000000)), ((63623/125000),(389019/500000)), ((378279/500000),1), ((197257/1000000),(31657/55000)), ((1243/10000),(221209/500000)), ((763839/1000000),1)]
def cutGroup5 : List Cut := [⟨11,8,true,(271759/1000000)⟩, ⟨12,6,true,(56067/200000)⟩, ⟨13,9,false,(389019/500000)⟩, ⟨14,8,false,(537363/1000000)⟩, ⟨14,9,true,(63623/125000)⟩, ⟨15,7,false,(434213/1000000)⟩, ⟨16,2,true,(272379/500000)⟩, ⟨16,4,false,(860281/1000000)⟩]
theorem cutCheck5 : refineBox coordinateFactors box4 cutGroup5 = some box5 := by
  decide +kernel

def box6 : Box := [((126387/1000000),(17801/40000)), ((124451/1000000),(465447/1000000)), ((272379/500000),(860281/1000000)), ((106219/250000),(860281/1000000)), ((272379/500000),(860281/1000000)), ((18477/31250),(873639/1000000)), ((56067/200000),(629519/1000000)), ((126361/1000000),(434213/1000000)), ((271759/1000000),(537363/1000000)), ((63623/125000),(389019/500000)), ((378279/500000),1), ((39489/200000),(31657/55000)), ((124451/1000000),(221209/500000)), ((763839/1000000),1)]
def cutGroup6 : List Cut := [⟨17,0,true,(126361/1000000)⟩, ⟨18,5,false,(873639/1000000)⟩, ⟨19,12,true,(124451/1000000)⟩, ⟨20,1,true,(124451/1000000)⟩, ⟨21,3,false,(860281/1000000)⟩, ⟨22,3,true,(106219/250000)⟩, ⟨0,0,true,(126387/1000000)⟩, ⟨1,11,true,(39489/200000)⟩]
theorem cutCheck6 : refineBox coordinateFactors box5 cutGroup6 = some box6 := by
  decide +kernel

def box7 : Box := [((126387/1000000),(444571/1000000)), ((124451/1000000),(231323/500000)), ((272379/500000),(429847/500000)), ((106219/250000),(860281/1000000)), ((544909/1000000),(860281/1000000)), ((297457/500000),(873639/1000000)), ((56067/200000),(629519/1000000)), ((126361/1000000),(434213/1000000)), ((271759/1000000),(537363/1000000)), ((63623/125000),(389019/500000)), ((151469/200000),1), ((39489/200000),(31657/55000)), ((124451/1000000),(439823/1000000)), ((76623/100000),1)]
def cutGroup7 : List Cut := [⟨2,0,false,(444571/1000000)⟩, ⟨3,1,false,(231323/500000)⟩, ⟨4,13,true,(76623/100000)⟩, ⟨5,5,true,(297457/500000)⟩, ⟨6,4,true,(544909/1000000)⟩, ⟨6,12,false,(439823/1000000)⟩, ⟨7,2,false,(429847/500000)⟩, ⟨7,10,true,(151469/200000)⟩]
theorem cutCheck7 : refineBox coordinateFactors box6 cutGroup7 = some box7 := by
  decide +kernel

def box8 : Box := [((126387/1000000),(444571/1000000)), ((124451/1000000),(231323/500000)), ((272379/500000),(429847/500000)), ((106219/250000),(860281/1000000)), ((544909/1000000),(860281/1000000)), ((297457/500000),(873613/1000000)), ((140297/500000),(628767/1000000)), ((15811/125000),(434213/1000000)), ((27191/100000),(267109/500000)), ((102123/200000),(194247/250000)), ((151469/200000),1), ((39489/200000),(31657/55000)), ((124451/1000000),(439823/1000000)), ((76623/100000),1)]
def cutGroup8 : List Cut := [⟨8,5,false,(873613/1000000)⟩, ⟨9,7,true,(15811/125000)⟩, ⟨10,6,false,(628767/1000000)⟩, ⟨11,8,true,(27191/100000)⟩, ⟨12,6,true,(140297/500000)⟩, ⟨13,9,false,(194247/250000)⟩, ⟨14,8,false,(267109/500000)⟩, ⟨14,9,true,(102123/200000)⟩]
theorem cutCheck8 : refineBox coordinateFactors box7 cutGroup8 = some box8 := by
  decide +kernel

def box9 : Box := [((15811/125000),(444571/1000000)), ((124493/1000000),(231323/500000)), ((544909/1000000),(429847/500000)), ((106219/250000),(429847/500000)), ((544909/1000000),(429847/500000)), ((297457/500000),(109189/125000)), ((140297/500000),(628767/1000000)), ((15811/125000),(433947/1000000)), ((27191/100000),(267109/500000)), ((102123/200000),(194247/250000)), ((151469/200000),1), ((39489/200000),(31657/55000)), ((124493/1000000),(439823/1000000)), ((76623/100000),1)]
def cutGroup9 : List Cut := [⟨15,7,false,(433947/1000000)⟩, ⟨16,2,true,(544909/1000000)⟩, ⟨16,4,false,(429847/500000)⟩, ⟨17,0,true,(15811/125000)⟩, ⟨18,5,false,(109189/125000)⟩, ⟨19,12,true,(124493/1000000)⟩, ⟨20,1,true,(124493/1000000)⟩, ⟨21,3,false,(429847/500000)⟩]
theorem cutCheck9 : refineBox coordinateFactors box8 cutGroup9 = some box9 := by
  decide +kernel

def cutGroup10 : List Cut := [⟨22,3,true,(6639/15625)⟩]
theorem cutCheck10 : refineBox coordinateFactors box9 cutGroup10 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : MixedPlacement a h b c e f X) (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state59, e.Holds (areaVars W)) :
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

theorem phaseOne_box (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 1 5)
    (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds true (Bracket.eval W (0,5,7)))
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAPR : OrientHolds true (Bracket.eval W (0,6,8)))
    (hBEP : OrientHolds true (Bracket.eval W (2,4,6)))
    (hBFP : OrientHolds false (Bracket.eval W (2,5,6))) : terminalBox.Holds (coords a h b c e f X) := by
  have hs := signs_hold p hc hbox hEHQ hAFP hAFQ hACP hAEP hAPR hBEP hBFP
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
  have hstate26 := replayWithCorners_sound hs hx hr hstate25 checked26
  have hkept27 := retain_endpoints hstate26 retainChecked27
  have hstate27 := replayWithCorners_sound hs hx hr hkept27 checked27
  have hstate28 := replayWithCorners_sound hs hx hr hstate27 checked28
  have hstate29 := replayWithCorners_sound hs hx hr hstate28 checked29
  have hstate30 := replayWithCorners_sound hs hx hr hstate29 checked30
  have hstate31 := replayWithCorners_sound hs hx hr hstate30 checked31
  have hkept32 := retain_endpoints hstate31 retainChecked32
  have hstate32 := replayWithCorners_sound hs hx hr hkept32 checked32
  have hstate33 := replayWithCorners_sound hs hx hr hstate32 checked33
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
  have hstate46 := replayWithCorners_sound hs hx hr hstate45 checked46
  have hstate47 := replayWithCorners_sound hs hx hr hstate46 checked47
  have hstate48 := replayWithCorners_sound hs hx hr hstate47 checked48
  have hkept49 := retain_endpoints hstate48 retainChecked49
  have hstate49 := replayWithCorners_sound hs hx hr hkept49 checked49
  have hstate50 := replayWithCorners_sound hs hx hr hstate49 checked50
  have hstate51 := replayWithCorners_sound hs hx hr hstate50 checked51
  have hstate52 := replayWithCorners_sound hs hx hr hstate51 checked52
  have hkept53 := retain_endpoints hstate52 retainChecked53
  have hstate53 := replayWithCorners_sound hs hx hr hkept53 checked53
  have hstate54 := replayWithCorners_sound hs hx hr hstate53 checked54
  have hstate55 := replayWithCorners_sound hs hx hr hstate54 checked55
  have hkept56 := retain_endpoints hstate55 retainChecked56
  have hstate56 := replayWithCorners_sound hs hx hr hkept56 checked56
  have hstate57 := replayWithCorners_sound hs hx hr hstate56 checked57
  have hstate58 := replayWithCorners_sound hs hx hr hstate57 checked58
  have hkept59 := retain_endpoints hstate58 retainChecked59
  have hstate59 := replayWithCorners_sound hs hx hr hkept59 checked59
  exact coordinate_bounds p hbox hs hstate59


end Stage1

theorem bounds_hold (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 1 5)
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds true (Bracket.eval W (0,5,7)))
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAPR : OrientHolds true (Bracket.eval W (0,6,8)))
    (hBEP : OrientHolds true (Bracket.eval W (2,4,6)))
    (hBFP : OrientHolds false (Bracket.eval W (2,5,6))) : Stage1.terminalBox.Holds (coords a h b c e f X) := by
  have hbox := BoundsRpmppm.bounds_hold p hc  hEHQ hAFP hAFQ hACP hAEP
  have hbox := Stage0.phaseOne_box p hc hbox hEHQ hAFP hAFQ hACP hAEP hAPR hBEP hBFP
  exact Stage1.phaseOne_box p hc hbox hEHQ hAFP hAFQ hACP hAEP hAPR hBEP hBFP

end Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.BC_FS.BoundsRpmppmppm
