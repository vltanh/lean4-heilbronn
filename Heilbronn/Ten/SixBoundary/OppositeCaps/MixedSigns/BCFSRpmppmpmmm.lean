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
public import Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.BCFSBoundsRpmppmpmm

/-! The scalar contradiction of the BC/FS route Rpmppmpmmm. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.BC_FS.Rpmppmpmmm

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

def facts : List SFact := [Bracket.fact (6,9,3) false, Bracket.fact (7,4,0) false, Bracket.fact (5,6,2) false, Bracket.fact (7,8,9) true, Bracket.fact (4,7,9) false, Bracket.fact (6,9,8) false, Bracket.fact (1,6,8) true, Bracket.fact (7,0,9) false, Bracket.fact (2,7,5) false, Bracket.fact (5,7,8) true, Bracket.fact (5,6,8) true, Bracket.fact (4,6,9) false, Bracket.fact (4,1,6) true, Bracket.fact (2,7,8) false, Bracket.fact (2,1,7) false, Bracket.fact (2,4,7) true, Bracket.fact (0,7,8) false, Bracket.fact (0,6,9) true, Bracket.fact (0,3,7) true, Bracket.fact (4,1,7) true, Bracket.fact (0,5,6) false, Bracket.fact (0,5,7) true, Bracket.fact (0,3,6) true, Bracket.fact (0,4,6) false, Bracket.fact (0,6,8) true, Bracket.fact (2,4,6) false, Bracket.fact (2,6,8) false, Bracket.fact (3,7,9) false] ++ base

theorem signs_hold (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 1 5)
    (hbox : BoundsRpmppmpmm.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds true (Bracket.eval W (0,5,7)))
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAPR : OrientHolds true (Bracket.eval W (0,6,8)))
    (hBEP : OrientHolds false (Bracket.eval W (2,4,6)))
    (hBPR : OrientHolds false (Bracket.eval W (2,6,8)))
    (hCQS : OrientHolds false (Bracket.eval W (3,7,9))) : AllHold (SFact.Holds W) facts := by
  have hP := p.lower_in_radial_octagon
  have hQ := p.upper_in_radial_octagon
  let tb0 := Bracket.fact (4,1,7) true :: Bracket.fact (0,5,6) false :: Bracket.fact (0,5,7) true :: Bracket.fact (0,3,6) true :: Bracket.fact (0,4,6) false :: Bracket.fact (0,6,8) true :: Bracket.fact (2,4,6) false :: Bracket.fact (2,6,8) false :: Bracket.fact (3,7,9) false :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) true hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) false hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,7) true hAFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,3,6) true hACP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,6) false hAEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,8) true hAPR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,4,6) false hBEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,6,8) false hBPR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,7,9) false hCQS, base_holds p hc⟩⟩⟩⟩⟩⟩⟩⟩⟩
  have hf0 : SFact.Holds W (Bracket.fact (0,3,7) true) := by
    apply Bracket.fact_intro (0,3,7) true
    have hl := p.domain.abs_clearance (a := 0) (b := 3) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmpmm.Stage1.terminalBox 0 3 7 false
            [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((-44030386257/500000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmpmm.Stage1.terminalBox 0 6 9 false
            [(-1,[6, 13]), (1,[0, 6]), (1,[7, 12]), (-1,[0, 12])] ((-73748957709/1000000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmpmm.Stage1.terminalBox 0 7 8 true
            [(1,[8, 11]), (-1,[0, 8]), (-1,[9, 10]), (1,[0, 10])] ((27246044563/1000000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmpmm.Stage1.terminalBox 2 4 7 false
            [(-1,[9]), (1,[1, 9]), (1,[3, 8]), (-1,[1, 3])] ((-10641576027/500000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmpmm.Stage1.terminalBox 2 1 7 true
            [(-1,[1, 9]), (-1,[5, 8]), (1,[1, 5])] ((2946249863/1000000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmpmm.Stage1.terminalBox 2 7 8 true
            [(1,[8, 11]), (-1,[1, 11]), (-1,[9, 10]), (1,[1, 9])] ((-17373521703/250000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmpmm.Stage1.terminalBox 4 1 6 false
            [(1,[7]), (1,[5, 6]), (-1,[5]), (-1,[3, 6])] ((-7211/50000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmpmm.Stage1.terminalBox 4 6 9 true
            [(1,[6, 13]), (-1,[3, 6]), (-1,[13]), (-1,[7, 12]), (1,[7]), (1,[3, 12])] ((-66711655531/500000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmpmm.Stage1.terminalBox 5 6 8 false
            [(-1,[6, 11]), (1,[6]), (1,[4, 11]), (1,[7, 10]), (-1,[4, 7]), (-1,[10])] ((117308811/125000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmpmm.Stage1.terminalBox 5 7 8 false
            [(-1,[8, 11]), (1,[8]), (1,[4, 11]), (1,[9, 10]), (-1,[4, 9]), (-1,[10])] ((-110173299/4000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb10 := (Bracket.fact (5,7,8) true) :: tb9
  have ht10 : AllHold (SFact.Holds W) tb10 :=
    List.forall_mem_cons.mpr ⟨hf9,ht9⟩
  let tb18 := (Bracket.fact (7,4,0) false) :: (Bracket.fact (5,6,2) false) :: (Bracket.fact (7,8,9) true) :: (Bracket.fact (4,7,9) false) :: (Bracket.fact (6,9,8) false) :: (Bracket.fact (1,6,8) true) :: (Bracket.fact (7,0,9) false) :: (Bracket.fact (2,7,5) false) :: tb10
  have ht18 : AllHold (SFact.Holds W) tb18 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨5, .hull 4, .central true, .hull 3, false, false⟩, ⟨6, .central true, .hull 2, .hull 3, false, false⟩, ⟨3, .central false, .hull 4, .hull 5, false, true⟩, ⟨3, .central false, .hull 3, .hull 5, false, false⟩, ⟨6, .hull 6, .central true, .hull 4, false, false⟩, ⟨6, .hull 5, .central true, .hull 4, false, true⟩, ⟨1, .hull 4, .central false, .hull 3, false, false⟩, ⟨0, .central true, .hull 4, .hull 5, false, false⟩]) ht10 (by rfl)
  let tb19 := (Bracket.fact (6,9,3) false) :: tb18
  have ht19 : AllHold (SFact.Holds W) tb19 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨2, .central false, .hull 4, .hull 5, false, false⟩]) ht18 (by rfl)
  exact ht19

def seeds : List Endpoint := [⟨369, false, (23703034381/50000000000)⟩, ⟨359, false, (375449/500000)⟩, ⟨135, false, (437259/500000)⟩, ⟨289, false, (43819/50000)⟩, ⟨128, false, (10349542869/12500000000)⟩, ⟨259, false, (375449/500000)⟩, ⟨258, false, (821982734779/1000000000000)⟩, ⟨249, false, (43819/50000)⟩, ⟨248, false, (259802851/400000000)⟩, ⟨239, false, (375449/500000)⟩, ⟨235, false, (375449/500000)⟩, ⟨234, false, (164168454291/250000000000)⟩, ⟨59, false, (328950016799/500000000000)⟩, ⟨15, false, (164475410109/250000000000)⟩, ⟨49, false, (8257653423/10000000000)⟩, ⟨14, false, (376151/500000)⟩, ⟨39, false, (41406084381/50000000000)⟩, ⟨38, false, (242089398261/500000000000)⟩, ⟨13, false, (164475410109/250000000000)⟩, ⟨35, false, (437259/500000)⟩, ⟨34, false, (8236413231/10000000000)⟩, ⟨689, true, (279/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨589, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨469, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (124716803961/1000000000000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (279/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨349, true, (8981988353/31250000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (265717/500000)⟩, ⟨345, true, (62741/500000)⟩, ⟨289, true, (347/500)⟩, ⟨268, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨259, true, (279/1000)⟩, ⟨249, true, (71974779859/250000000000)⟩, ⟨248, true, (279/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (265717/500000)⟩, ⟨245, true, (2768948553/15625000000)⟩, ⟨239, true, (347/500)⟩, ⟨237, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨59, true, (279/1000)⟩, ⟨58, true, (330242896833/1000000000000)⟩, ⟨57, true, (93/1000)⟩, ⟨45, true, (1763586769/10000000000)⟩, ⟨39, true, (347/500)⟩, ⟨38, true, (279/1000)⟩, ⟨37, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨35, true, (137480393249/250000000000)⟩, ⟨34, true, (7093043159/20000000000)⟩, ⟨28, true, (279/1000)⟩, ⟨27, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (174125250653/1000000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : MixedPlacement a h b c e f X) (hbox : BoundsRpmppmpmm.Stage1.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (3,6,9) false (23703034381/50000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmpmm.Stage1.terminalBox 3 6 9 false
              [(-1,[6, 13]), (1,[2, 13]), (1,[7, 12]), (-1,[2, 7])] ((23703034381/50000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,9) true (375449/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmpmm.Stage1.terminalBox 3 5 9 true
              [(1,[4, 13]), (-1,[2, 13]), (-1,[12]), (1,[2])] ((375449/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,1) true (437259/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmpmm.Stage1.terminalBox 3 5 1 true
              [(1,[4, 5]), (-1,[2, 5]), (1,[2])] ((437259/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,8,9) true (43819/50000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmpmm.Stage1.terminalBox 2 8 9 true
              [(1,[10, 13]), (-1,[1, 13]), (-1,[11, 12]), (1,[1, 11])] ((43819/50000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,1,8) false (10349542869/12500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmpmm.Stage1.terminalBox 2 1 8 false
              [(1,[1, 11]), (1,[5, 10]), (-1,[1, 5])] ((10349542869/12500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,9) true (375449/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmpmm.Stage1.terminalBox 2 5 9 true
              [(1,[4, 13]), (-1,[1, 13]), (-1,[12]), (1,[1])] ((375449/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,8) false (821982734779/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmpmm.Stage1.terminalBox 2 5 8 false
              [(-1,[4, 11]), (1,[1, 11]), (1,[10]), (-1,[1])] ((821982734779/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,9) true (43819/50000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmpmm.Stage1.terminalBox 2 4 9 true
              [(1,[13]), (-1,[1, 13]), (-1,[3, 12]), (1,[1, 3])] ((43819/50000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,8) false (259802851/400000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmpmm.Stage1.terminalBox 2 4 8 false
              [(-1,[11]), (1,[1, 11]), (1,[3, 10]), (-1,[1, 3])] ((259802851/400000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,9) true (375449/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmpmm.Stage1.terminalBox 2 3 9 true
              [(1,[2, 13]), (-1,[1, 13])] ((375449/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,5) true (375449/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmpmm.Stage1.terminalBox 2 3 5 true
              [(1,[2]), (-1,[1])] ((375449/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,4) true (164168454291/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmpmm.Stage1.terminalBox 2 3 4 true
              [(1,[2, 3]), (-1,[1, 3])] ((164168454291/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,9) true (328950016799/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmpmm.Stage1.terminalBox 0 5 9 true
              [(1,[4, 13]), (-1,[0, 4]), (-1,[12]), (1,[0, 12])] ((328950016799/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,1) true (164475410109/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmpmm.Stage1.terminalBox 0 5 1 true
              [(1,[4, 5]), (-1,[0, 4])] ((164475410109/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,9) true (8257653423/10000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmpmm.Stage1.terminalBox 0 4 9 true
              [(1,[13]), (-1,[0]), (-1,[3, 12]), (1,[0, 12])] ((8257653423/10000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,1) true (376151/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmpmm.Stage1.terminalBox 0 4 1 true
              [(1,[5]), (-1,[0])] ((376151/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,9) true (41406084381/50000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmpmm.Stage1.terminalBox 0 3 9 true
              [(1,[2, 13]), (-1,[0, 2]), (1,[0, 12])] ((41406084381/50000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,8) true (242089398261/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmpmm.Stage1.terminalBox 0 3 8 true
              [(1,[2, 11]), (-1,[0, 2]), (1,[0, 10])] ((242089398261/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,1) true (164475410109/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmpmm.Stage1.terminalBox 0 3 1 true
              [(1,[2, 5]), (-1,[0, 2])] ((164475410109/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,5) true (437259/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmpmm.Stage1.terminalBox 0 3 5 true
              [(1,[2]), (-1,[0, 2]), (1,[0, 4])] ((437259/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,4) true (8236413231/10000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmpmm.Stage1.terminalBox 0 3 4 true
              [(1,[2, 3]), (-1,[0, 2]), (1,[0])] ((8236413231/10000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cost_seed p.domain hs (6,8,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (6,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (4,5,1) true (124716803961/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmpmm.Stage1.terminalBox 4 5 1 false
              [(-1,[4, 5]), (1,[3, 4]), (1,[5]), (-1,[])] ((-124716803961/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,4,9) true (8981988353/31250000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmpmm.Stage1.terminalBox 3 4 9 false
              [(-1,[13]), (1,[2, 13]), (1,[3, 12]), (-1,[2, 3])] ((-8981988353/31250000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,4,1) true (265717/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmpmm.Stage1.terminalBox 3 4 1 false
              [(-1,[5]), (1,[2, 5]), (-1,[2, 3])] ((-265717/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,4,5) true (62741/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmpmm.Stage1.terminalBox 3 4 5 false
              [(-1,[]), (1,[2]), (1,[3, 4]), (-1,[2, 3])] ((-62741/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,8,9) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,4,9) true (71974779859/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmpmm.Stage1.terminalBox 2 4 9 false
              [(-1,[13]), (1,[1, 13]), (1,[3, 12]), (-1,[1, 3])] ((-71974779859/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,4,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,4,1) true (265717/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmpmm.Stage1.terminalBox 2 4 1 false
              [(-1,[5]), (1,[1, 5]), (-1,[1, 3])] ((-265717/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (2,4,5) true (2768948553/15625000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmpmm.Stage1.terminalBox 2 4 5 false
              [(-1,[]), (1,[1]), (1,[3, 4]), (-1,[1, 3])] ((-2768948553/15625000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,3,9) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,5,8) false (330242896833/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmpmm.Stage1.terminalBox 0 5 8 true
              [(1,[4, 11]), (-1,[0, 4]), (-1,[10]), (1,[0, 10])] ((-330242896833/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,4,5) true (1763586769/10000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmpmm.Stage1.terminalBox 0 4 5 false
              [(-1,[]), (1,[0]), (1,[3, 4]), (-1,[0, 4])] ((-1763586769/10000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,3,9) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,8) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,1) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,3,5) true (137480393249/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmpmm.Stage1.terminalBox 0 3 5 false
              [(-1,[2]), (1,[0, 2]), (-1,[0, 4])] ((-137480393249/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,3,4) true (7093043159/20000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmpmm.Stage1.terminalBox 0 3 4 false
              [(-1,[2, 3]), (1,[0, 2]), (-1,[0])] ((-7093043159/20000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,8) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,2,5) true (174125250653/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmpmm.Stage1.terminalBox 0 2 5 false
              [(-1,[1]), (1,[0, 1]), (-1,[0, 4])] ((-174125250653/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def terms : SignedPoly := [((-10137/20000),[]), (1,[(3,9,0)]), (-1,[(9,6,7)]), (-1,[(0,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C0

namespace C1
def terms : SignedPoly := [((-10137/20000),[]), (1,[(3,9,2)]), (-1,[(9,6,7)]), (-1,[(2,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C1

namespace C2
def rel : Relation := Relation.fan (0,3,9) 6
def clause : Clause := [[(1,[39]), (-1,[36]), (-1,[369]), (-1,[69])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.fan (3,6,9) 7
def clause : Clause := [[(1,[369]), (-1,[367]), (-1,[679]), (-1,[379])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨0,2,3,1,9⟩
def clause : Clause := [[(-1,[23, 19]), (-1,[12, 39]), (1,[29, 13])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨0,3,5,6,8⟩
def clause : Clause := [[(-1,[35, 68]), (-1,[36, 58]), (1,[38, 56])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨0,3,5,8,9⟩
def clause : Clause := [[(1,[35, 89]), (-1,[38, 59]), (-1,[39, 58])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨0,3,6,8,9⟩
def clause : Clause := [[(-1,[36, 89]), (1,[38, 69]), (-1,[39, 68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨2,0,4,1,8⟩
def clause : Clause := [[(1,[24, 128]), (-1,[12, 248]), (-1,[28, 124])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨2,4,6,8,9⟩
def clause : Clause := [[(-1,[246, 289]), (1,[248, 269]), (-1,[249, 268])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨3,0,2,6,9⟩
def clause : Clause := [[(-1,[23, 369]), (-1,[36, 239]), (1,[39, 236])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.plucker ⟨3,0,4,5,8⟩
def clause : Clause := [[(1,[34, 358]), (-1,[35, 348]), (-1,[38, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.plucker ⟨3,0,4,6,9⟩
def clause : Clause := [[(-1,[34, 369]), (-1,[36, 349]), (1,[39, 346])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.plucker ⟨3,0,4,8,9⟩
def clause : Clause := [[(1,[34, 389]), (-1,[38, 349]), (-1,[39, 348])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.plucker ⟨6,0,3,8,9⟩
def clause : Clause := [[(-1,[36, 689]), (-1,[68, 369]), (1,[69, 368])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.plucker ⟨8,2,4,5,9⟩
def clause : Clause := [[(-1,[248, 589]), (1,[258, 489]), (-1,[289, 458])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.plucker ⟨9,0,3,4,5⟩
def clause : Clause := [[(-1,[39, 459]), (1,[49, 359]), (-1,[59, 349])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.plucker ⟨9,0,3,6,7⟩
def clause : Clause := [[(-1,[39, 679]), (-1,[69, 379]), (1,[79, 369])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.plucker ⟨9,2,3,6,7⟩
def clause : Clause := [[(-1,[239, 679]), (-1,[269, 379]), (1,[279, 369])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.plucker ⟨9,2,3,6,8⟩
def clause : Clause := [[(1,[239, 689]), (-1,[269, 389]), (-1,[289, 369])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.plucker ⟨9,2,3,7,8⟩
def clause : Clause := [[(1,[239, 789]), (-1,[279, 389]), (-1,[289, 379])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.plucker ⟨9,2,4,5,8⟩
def clause : Clause := [[(1,[249, 589]), (-1,[259, 489]), (-1,[289, 459])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.plucker ⟨9,3,4,6,7⟩
def clause : Clause := [[(-1,[349, 679]), (1,[369, 479]), (-1,[379, 469])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.six 0 5 3 6 7 9
def clause : Clause := [[(1,[367, 59]), (-1,[679, 35]), (-1,[379, 56]), (-1,[369, 57])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.six 0 5 6 7 8 9
def clause : Clause := [[(1,[678, 59]), (-1,[789, 56]), (-1,[689, 57]), (-1,[679, 58])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.six 0 1 2 3 7 9
def clause : Clause := [[(-1,[237, 19]), (-1,[379, 12]), (-1,[279, 13]), (1,[239, 17])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.six 0 7 3 4 5 1
def clause : Clause := [[(-1,[345, 17]), (-1,[145, 37]), (1,[135, 47]), (-1,[134, 57])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.six 0 9 3 4 5 1
def clause : Clause := [[(-1,[345, 19]), (-1,[145, 39]), (1,[135, 49]), (-1,[134, 59])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.six 2 4 0 3 1 6
def clause : Clause := [[(-1,[13, 246]), (-1,[136, 24]), (1,[16, 234]), (-1,[36, 124])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.six 2 4 0 3 6 9
def clause : Clause := [[(-1,[36, 249]), (-1,[369, 24]), (1,[69, 234]), (-1,[39, 246])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.six 2 6 0 3 4 5
def clause : Clause := [[(1,[34, 256]), (-1,[345, 26]), (-1,[45, 236]), (-1,[35, 246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.six 2 6 0 3 4 9
def clause : Clause := [[(1,[34, 269]), (-1,[349, 26]), (-1,[49, 236]), (-1,[39, 246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.six 3 9 0 2 4 6
def clause : Clause := [[(-1,[24, 369]), (-1,[246, 39]), (1,[46, 239]), (-1,[26, 349])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.six 3 9 0 2 4 7
def clause : Clause := [[(-1,[24, 379]), (1,[247, 39]), (-1,[47, 239]), (-1,[27, 349])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.six 3 9 0 2 5 7
def clause : Clause := [[(-1,[25, 379]), (1,[257, 39]), (-1,[57, 239]), (-1,[27, 359])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.six 3 9 2 4 6 7
def clause : Clause := [[(-1,[246, 379]), (1,[467, 239]), (-1,[267, 349]), (-1,[247, 369])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.six 3 9 2 4 6 8
def clause : Clause := [[(-1,[246, 389]), (1,[468, 239]), (-1,[268, 349]), (-1,[248, 369])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.six 5 8 0 3 6 9
def clause : Clause := [[(-1,[36, 589]), (-1,[369, 58]), (-1,[69, 358]), (1,[39, 568])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C37

namespace C38
def rel : Relation := Relation.six 6 7 0 2 3 9
def clause : Clause := [[(-1,[23, 679]), (1,[239, 67]), (-1,[39, 267]), (-1,[29, 367])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C38

namespace C39
def rel : Relation := Relation.affine (0,3,4,6)
def clause : Clause := [[(1,[34]), (-1,[46]), (-1,[36]), (-1,[346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C39

namespace C40
def rel : Relation := Relation.affine (0,3,1,6)
def clause : Clause := [[(1,[13]), (-1,[16]), (-1,[36]), (-1,[136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C40

namespace C41
def rel : Relation := Relation.affine (0,3,6,7)
def clause : Clause := [[(-1,[36]), (-1,[67]), (1,[37]), (-1,[367])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C41

namespace C42
def rel : Relation := Relation.affine (0,3,6,8)
def clause : Clause := [[(-1,[36]), (-1,[68]), (1,[38]), (-1,[368])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C42

namespace C43
def rel : Relation := Relation.affine (0,4,1,7)
def clause : Clause := [[(1,[14]), (-1,[17]), (-1,[47]), (-1,[147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C43

namespace C44
def rel : Relation := Relation.affine (0,4,7,9)
def clause : Clause := [[(-1,[47]), (-1,[79]), (1,[49]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C44

namespace C45
def rel : Relation := Relation.affine (0,5,7,9)
def clause : Clause := [[(-1,[57]), (-1,[79]), (1,[59]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C45

namespace C46
def rel : Relation := Relation.affine (2,3,4,6)
def clause : Clause := [[(1,[234]), (-1,[246]), (-1,[236]), (-1,[346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C46

namespace C47
def rel : Relation := Relation.affine (2,3,6,7)
def clause : Clause := [[(-1,[236]), (-1,[267]), (1,[237]), (-1,[367])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C47

namespace C48
def rel : Relation := Relation.affine (2,3,7,9)
def clause : Clause := [[(-1,[237]), (-1,[279]), (1,[239]), (-1,[379])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C48

namespace C49
def rel : Relation := Relation.affine (2,4,6,8)
def clause : Clause := [[(-1,[246]), (-1,[268]), (1,[248]), (-1,[468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C49

namespace C50
def rel : Relation := Relation.affine (2,5,6,8)
def clause : Clause := [[(-1,[256]), (-1,[268]), (1,[258]), (-1,[568])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C50

namespace C51
def rel : Relation := Relation.affine (2,5,7,9)
def clause : Clause := [[(-1,[257]), (-1,[279]), (1,[259]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C51

namespace C52
def rel : Relation := Relation.affine (3,6,7,9)
def clause : Clause := [[(-1,[367]), (-1,[379]), (1,[369]), (-1,[679])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C52

namespace C53
def rel : Relation := Relation.affine (4,6,7,9)
def clause : Clause := [[(-1,[467]), (-1,[479]), (1,[469]), (-1,[679])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C53

namespace C54
def rel : Relation := Relation.affine (6,7,8,9)
def clause : Clause := [[(-1,[678]), (1,[689]), (-1,[679]), (-1,[789])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C54

namespace C55
def rel : Relation := Relation.supportQuad (9,3,2,0) [6, 7] false 2
def clause : Clause := [(rel.index facts true).getD []]
end C55

namespace C56
def rel : Relation := Relation.supportPent (0,1,9,7,6) false
def clause : Clause := [(rel.index facts true).getD []]
end C56

namespace C57
def terms : SignedPoly := earSupportTerms (9,5,4,8,2) false (20164/15625)
def clause : Clause := [(terms.index facts).getD []]
end C57

namespace C58
def terms : SignedPoly := [((-10137/20000),[]), (1,[(8,9,2)]), (-1,[(9,6,7)]), (-1,[(2,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C58

namespace C59
def rel : Relation := Relation.fan (0,3,5) 6
def clause : Clause := [[(1,[35]), (-1,[36]), (-1,[356]), (-1,[56])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C59

namespace C60
def rel : Relation := Relation.fan (0,3,7) 6
def clause : Clause := [[(1,[37]), (-1,[36]), (-1,[367]), (-1,[67])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C60

namespace C61
def rel : Relation := Relation.fan (0,3,8) 6
def clause : Clause := [[(1,[38]), (-1,[36]), (-1,[368]), (-1,[68])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C61

namespace C62
def rel : Relation := Relation.fan (2,3,9) 7
def clause : Clause := [[(1,[239]), (-1,[237]), (-1,[379]), (-1,[279])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C62

namespace C63
def rel : Relation := Relation.fan (2,4,8) 6
def clause : Clause := [[(1,[248]), (-1,[246]), (-1,[468]), (-1,[268])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C63

namespace C64
def rel : Relation := Relation.fan (2,4,9) 7
def clause : Clause := [[(1,[249]), (-1,[247]), (-1,[479]), (-1,[279])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C64

namespace C65
def rel : Relation := Relation.fan (2,5,8) 6
def clause : Clause := [[(1,[258]), (-1,[256]), (-1,[568]), (-1,[268])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C65

namespace C66
def rel : Relation := Relation.fan (2,5,9) 7
def clause : Clause := [[(1,[259]), (-1,[257]), (-1,[579]), (-1,[279])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C66

namespace C67
def rel : Relation := Relation.fan (4,6,9) 7
def clause : Clause := [[(1,[469]), (-1,[467]), (-1,[679]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C67

namespace C68
def rel : Relation := Relation.fan (6,8,9) 7
def clause : Clause := [[(1,[689]), (-1,[678]), (-1,[789]), (-1,[679])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C68

namespace C69
def rel : Relation := Relation.plucker ⟨2,0,5,8,9⟩
def clause : Clause := [[(1,[25, 289]), (-1,[28, 259]), (-1,[29, 258])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C69

namespace C70
def rel : Relation := Relation.plucker ⟨2,3,6,7,9⟩
def clause : Clause := [[(-1,[236, 279]), (1,[237, 269]), (-1,[239, 267])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C70

namespace C71
def rel : Relation := Relation.plucker ⟨6,0,2,3,9⟩
def clause : Clause := [[(-1,[26, 369]), (-1,[36, 269]), (1,[69, 236])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C71

namespace C72
def rel : Relation := Relation.plucker ⟨7,3,4,6,9⟩
def clause : Clause := [[(-1,[347, 679]), (1,[367, 479]), (-1,[379, 467])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C72

namespace C73
def rel : Relation := Relation.six 0 3 2 4 8 9
def clause : Clause := [[(-1,[248, 39]), (-1,[489, 23]), (1,[289, 34]), (-1,[249, 38])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C73

namespace C74
def rel : Relation := Relation.six 0 6 3 4 5 8
def clause : Clause := [[(-1,[345, 68]), (-1,[458, 36]), (1,[358, 46]), (-1,[348, 56])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C74

namespace C75
def rel : Relation := Relation.six 0 7 2 5 8 9
def clause : Clause := [[(-1,[258, 79]), (-1,[589, 27]), (-1,[289, 57]), (1,[259, 78])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C75

namespace C76
def rel : Relation := Relation.six 0 7 3 4 5 9
def clause : Clause := [[(-1,[345, 79]), (-1,[459, 37]), (1,[359, 47]), (-1,[349, 57])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C76

namespace C77
def rel : Relation := Relation.six 0 7 4 5 8 9
def clause : Clause := [[(-1,[458, 79]), (1,[589, 47]), (-1,[489, 57]), (-1,[459, 78])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C77

namespace C78
def rel : Relation := Relation.six 2 4 0 3 6 7
def clause : Clause := [[(-1,[36, 247]), (-1,[367, 24]), (1,[67, 234]), (-1,[37, 246])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C78

namespace C79
def rel : Relation := Relation.six 2 6 4 5 8 9
def clause : Clause := [[(-1,[458, 269]), (-1,[589, 246]), (1,[489, 256]), (-1,[459, 268])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C79

namespace C80
def rel : Relation := Relation.six 2 7 4 5 8 9
def clause : Clause := [[(-1,[458, 279]), (1,[589, 247]), (-1,[489, 257]), (-1,[459, 278])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C80

namespace C81
def rel : Relation := Relation.six 3 6 2 4 8 9
def clause : Clause := [[(-1,[248, 369]), (-1,[489, 236]), (1,[289, 346]), (-1,[249, 368])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C81

namespace C82
def rel : Relation := Relation.six 3 9 2 5 6 8
def clause : Clause := [[(-1,[256, 389]), (1,[568, 239]), (-1,[268, 359]), (-1,[258, 369])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C82

namespace C83
def rel : Relation := Relation.six 5 7 0 3 4 9
def clause : Clause := [[(-1,[34, 579]), (-1,[349, 57]), (1,[49, 357]), (-1,[39, 457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C83

namespace C84
def rel : Relation := Relation.six 6 9 0 4 5 7
def clause : Clause := [[(-1,[45, 679]), (-1,[457, 69]), (-1,[57, 469]), (1,[47, 569])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C84

namespace C85
def rel : Relation := Relation.affine (2,4,6,7)
def clause : Clause := [[(-1,[246]), (1,[267]), (-1,[247]), (1,[467])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C85

namespace C86
def rel : Relation := Relation.affine (2,4,7,9)
def clause : Clause := [[(-1,[247]), (-1,[279]), (1,[249]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C86

namespace C87
def rel : Relation := Relation.supportPent (3,4,5,7,0) true
def clause : Clause := [(rel.index facts true).getD []]
end C87

namespace C88
def rel : Relation := Relation.fan (2,3,4) 6
def clause : Clause := [[(1,[234]), (-1,[236]), (-1,[346]), (-1,[246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C88

namespace C89
def rel : Relation := Relation.fan (2,3,7) 6
def clause : Clause := [[(1,[237]), (-1,[236]), (-1,[367]), (-1,[267])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C89

namespace C90
def rel : Relation := Relation.fan (2,8,9) 7
def clause : Clause := [[(1,[289]), (-1,[278]), (-1,[789]), (-1,[279])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C90

namespace C91
def rel : Relation := Relation.plucker ⟨0,3,6,7,9⟩
def clause : Clause := [[(-1,[36, 79]), (1,[37, 69]), (-1,[39, 67])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C91

namespace C92
def rel : Relation := Relation.plucker ⟨2,3,4,5,7⟩
def clause : Clause := [[(-1,[234, 257]), (1,[235, 247]), (-1,[237, 245])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C92

namespace C93
def rel : Relation := Relation.plucker ⟨4,2,5,8,9⟩
def clause : Clause := [[(1,[245, 489]), (-1,[248, 459]), (-1,[249, 458])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C93

namespace C94
def rel : Relation := Relation.plucker ⟨6,2,3,7,9⟩
def clause : Clause := [[(-1,[236, 679]), (-1,[267, 369]), (1,[269, 367])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C94

namespace C95
def rel : Relation := Relation.plucker ⟨7,0,3,4,5⟩
def clause : Clause := [[(-1,[37, 457]), (1,[47, 357]), (-1,[57, 347])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C95

namespace C96
def rel : Relation := Relation.plucker ⟨7,3,5,6,9⟩
def clause : Clause := [[(-1,[357, 679]), (1,[367, 579]), (-1,[379, 567])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C96

namespace C97
def rel : Relation := Relation.six 0 3 2 5 8 9
def clause : Clause := [[(-1,[258, 39]), (-1,[589, 23]), (1,[289, 35]), (-1,[259, 38])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C97

namespace C98
def rel : Relation := Relation.affine (2,3,6,9)
def clause : Clause := [[(-1,[236]), (-1,[269]), (1,[239]), (-1,[369])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C98

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause, C63.clause, C64.clause, C65.clause, C66.clause, C67.clause, C68.clause, C69.clause, C70.clause, C71.clause, C72.clause, C73.clause, C74.clause, C75.clause, C76.clause, C77.clause, C78.clause, C79.clause, C80.clause, C81.clause, C82.clause, C83.clause, C84.clause, C85.clause, C86.clause, C87.clause, C88.clause, C89.clause, C90.clause, C91.clause, C92.clause, C93.clause, C94.clause, C95.clause, C96.clause, C97.clause, C98.clause]
theorem clauses_hold (p : MixedPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨signed_clause hs C0.terms (by
      have hS := p.triangle_spread (i := 2) (j := 6) (k := 0) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 3) (b := 9) (c := 0) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 3) (b := 9) (c := 0) (x := 7) hs (by decide +kernel)) (Or.inr ⟨Bracket.read_sound (b := (6,7,3)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,9)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,0)) (sg := true) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 9)|+|sarea (W 6) (W 7) (W 0)| ≤ sarea (W 3) (W 9) (W 0) at hS
      have hb : 0 < sarea (W 6) (W 7) (W 9) := Bracket.read_sound (b := (6,7,9)) (sg := true) hs (by decide +kernel)
      have hc : 0 < sarea (W 6) (W 7) (W 0) := Bracket.read_sound (b := (6,7,0)) (sg := true) hs (by decide +kernel)
      rw [abs_of_pos hb,abs_of_pos hc] at hS
      norm_num [C0.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 9) (W 6) (W 7),sarea_cycle (W 0) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    signed_clause hs C1.terms (by
      have hS := p.triangle_spread (i := 2) (j := 6) (k := 1) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 3) (b := 9) (c := 2) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 3) (b := 9) (c := 2) (x := 7) hs (by decide +kernel)) (Or.inr ⟨Bracket.read_sound (b := (6,7,3)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,9)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,2)) (sg := true) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 9)|+|sarea (W 6) (W 7) (W 2)| ≤ sarea (W 3) (W 9) (W 2) at hS
      have hb : 0 < sarea (W 6) (W 7) (W 9) := Bracket.read_sound (b := (6,7,9)) (sg := true) hs (by decide +kernel)
      have hc : 0 < sarea (W 6) (W 7) (W 2) := Bracket.read_sound (b := (6,7,2)) (sg := true) hs (by decide +kernel)
      rw [abs_of_pos hb,abs_of_pos hc] at hS
      norm_num [C1.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 9) (W 6) (W 7),sarea_cycle (W 2) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel true (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel false (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel true (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel false (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel true (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel false (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel true (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel true (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel true (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel true (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel false (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel false (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel false (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel true (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel false (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel false (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel false (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel true (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel true (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel false (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel false (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel false (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel false (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel true (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel false (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel false (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel true (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel false (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel true (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel true (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel false (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel false (by decide) (by decide +kernel)),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel false (by decide) (by decide +kernel)),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel true (by decide) (by decide +kernel)),
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel false (by decide) (by decide +kernel)),
    (by rw [← C37.index_eq]; exact equation_clause hs C37.rel true (by decide) (by decide +kernel)),
    (by rw [← C38.index_eq]; exact equation_clause hs C38.rel false (by decide) (by decide +kernel)),
    (by rw [← C39.index_eq]; exact equation_clause hs C39.rel true (by decide) (by decide +kernel)),
    (by rw [← C40.index_eq]; exact equation_clause hs C40.rel true (by decide) (by decide +kernel)),
    (by rw [← C41.index_eq]; exact equation_clause hs C41.rel false (by decide) (by decide +kernel)),
    (by rw [← C42.index_eq]; exact equation_clause hs C42.rel false (by decide) (by decide +kernel)),
    (by rw [← C43.index_eq]; exact equation_clause hs C43.rel true (by decide) (by decide +kernel)),
    (by rw [← C44.index_eq]; exact equation_clause hs C44.rel false (by decide) (by decide +kernel)),
    (by rw [← C45.index_eq]; exact equation_clause hs C45.rel false (by decide) (by decide +kernel)),
    (by rw [← C46.index_eq]; exact equation_clause hs C46.rel true (by decide) (by decide +kernel)),
    (by rw [← C47.index_eq]; exact equation_clause hs C47.rel false (by decide) (by decide +kernel)),
    (by rw [← C48.index_eq]; exact equation_clause hs C48.rel false (by decide) (by decide +kernel)),
    (by rw [← C49.index_eq]; exact equation_clause hs C49.rel true (by decide) (by decide +kernel)),
    (by rw [← C50.index_eq]; exact equation_clause hs C50.rel true (by decide) (by decide +kernel)),
    (by rw [← C51.index_eq]; exact equation_clause hs C51.rel false (by decide) (by decide +kernel)),
    (by rw [← C52.index_eq]; exact equation_clause hs C52.rel true (by decide) (by decide +kernel)),
    (by rw [← C53.index_eq]; exact equation_clause hs C53.rel true (by decide) (by decide +kernel)),
    (by rw [← C54.index_eq]; exact equation_clause hs C54.rel true (by decide) (by decide +kernel)),
    support_quad_clause p.domain hs (9,3,2,0) [6, 7] false 2 (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (0,1,9,7,6) false (by decide +kernel) (by decide +kernel),
    ear_support_clause hs 9 5 4 8 2 false (38/125) (38/125) (66/125) (20164/15625) (by decide +kernel) (by norm_num)
      (square_floor hs (9,5,4) false (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (9,5,4) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (5,4,8) false (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (5,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (4,8,2) false (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (4,8,2) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]))) (by decide +kernel),
    signed_clause hs C58.terms (by
      have hS := p.triangle_spread (i := 3) (j := 6) (k := 1) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 8) (b := 9) (c := 2) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 8) (b := 9) (c := 2) (x := 7) hs (by decide +kernel)) (Or.inr ⟨Bracket.read_sound (b := (6,7,8)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,9)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,2)) (sg := true) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 9)|+|sarea (W 6) (W 7) (W 2)| ≤ sarea (W 8) (W 9) (W 2) at hS
      have hb : 0 < sarea (W 6) (W 7) (W 9) := Bracket.read_sound (b := (6,7,9)) (sg := true) hs (by decide +kernel)
      have hc : 0 < sarea (W 6) (W 7) (W 2) := Bracket.read_sound (b := (6,7,2)) (sg := true) hs (by decide +kernel)
      rw [abs_of_pos hb,abs_of_pos hc] at hS
      norm_num [C58.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 9) (W 6) (W 7),sarea_cycle (W 2) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    (by rw [← C59.index_eq]; exact equation_clause hs C59.rel true (by decide) (by decide +kernel)),
    (by rw [← C60.index_eq]; exact equation_clause hs C60.rel true (by decide) (by decide +kernel)),
    (by rw [← C61.index_eq]; exact equation_clause hs C61.rel true (by decide) (by decide +kernel)),
    (by rw [← C62.index_eq]; exact equation_clause hs C62.rel true (by decide) (by decide +kernel)),
    (by rw [← C63.index_eq]; exact equation_clause hs C63.rel false (by decide) (by decide +kernel)),
    (by rw [← C64.index_eq]; exact equation_clause hs C64.rel true (by decide) (by decide +kernel)),
    (by rw [← C65.index_eq]; exact equation_clause hs C65.rel false (by decide) (by decide +kernel)),
    (by rw [← C66.index_eq]; exact equation_clause hs C66.rel true (by decide) (by decide +kernel)),
    (by rw [← C67.index_eq]; exact equation_clause hs C67.rel false (by decide) (by decide +kernel)),
    (by rw [← C68.index_eq]; exact equation_clause hs C68.rel true (by decide) (by decide +kernel)),
    (by rw [← C69.index_eq]; exact equation_clause hs C69.rel false (by decide) (by decide +kernel)),
    (by rw [← C70.index_eq]; exact equation_clause hs C70.rel false (by decide) (by decide +kernel)),
    (by rw [← C71.index_eq]; exact equation_clause hs C71.rel false (by decide) (by decide +kernel)),
    (by rw [← C72.index_eq]; exact equation_clause hs C72.rel true (by decide) (by decide +kernel)),
    (by rw [← C73.index_eq]; exact equation_clause hs C73.rel true (by decide) (by decide +kernel)),
    (by rw [← C74.index_eq]; exact equation_clause hs C74.rel false (by decide) (by decide +kernel)),
    (by rw [← C75.index_eq]; exact equation_clause hs C75.rel true (by decide) (by decide +kernel)),
    (by rw [← C76.index_eq]; exact equation_clause hs C76.rel false (by decide) (by decide +kernel)),
    (by rw [← C77.index_eq]; exact equation_clause hs C77.rel false (by decide) (by decide +kernel)),
    (by rw [← C78.index_eq]; exact equation_clause hs C78.rel false (by decide) (by decide +kernel)),
    (by rw [← C79.index_eq]; exact equation_clause hs C79.rel false (by decide) (by decide +kernel)),
    (by rw [← C80.index_eq]; exact equation_clause hs C80.rel false (by decide) (by decide +kernel)),
    (by rw [← C81.index_eq]; exact equation_clause hs C81.rel false (by decide) (by decide +kernel)),
    (by rw [← C82.index_eq]; exact equation_clause hs C82.rel false (by decide) (by decide +kernel)),
    (by rw [← C83.index_eq]; exact equation_clause hs C83.rel true (by decide) (by decide +kernel)),
    (by rw [← C84.index_eq]; exact equation_clause hs C84.rel true (by decide) (by decide +kernel)),
    (by rw [← C85.index_eq]; exact equation_clause hs C85.rel true (by decide) (by decide +kernel)),
    (by rw [← C86.index_eq]; exact equation_clause hs C86.rel false (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (3,4,5,7,0) true (by decide +kernel) (by decide +kernel),
    (by rw [← C88.index_eq]; exact equation_clause hs C88.rel true (by decide) (by decide +kernel)),
    (by rw [← C89.index_eq]; exact equation_clause hs C89.rel true (by decide) (by decide +kernel)),
    (by rw [← C90.index_eq]; exact equation_clause hs C90.rel true (by decide) (by decide +kernel)),
    (by rw [← C91.index_eq]; exact equation_clause hs C91.rel false (by decide) (by decide +kernel)),
    (by rw [← C92.index_eq]; exact equation_clause hs C92.rel false (by decide) (by decide +kernel)),
    (by rw [← C93.index_eq]; exact equation_clause hs C93.rel true (by decide) (by decide +kernel)),
    (by rw [← C94.index_eq]; exact equation_clause hs C94.rel false (by decide) (by decide +kernel)),
    (by rw [← C95.index_eq]; exact equation_clause hs C95.rel false (by decide) (by decide +kernel)),
    (by rw [← C96.index_eq]; exact equation_clause hs C96.rel true (by decide) (by decide +kernel)),
    (by rw [← C97.index_eq]; exact equation_clause hs C97.rel true (by decide) (by decide +kernel)),
    (by rw [← C98.index_eq]; exact equation_clause hs C98.rel false (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [16, 22], ⟨67, false, (14267/62500)⟩⟩, ⟨.polynomial 1, [10, 23], ⟨267, false, (18881/125000)⟩⟩, ⟨.polynomial 2, [18, 61, 35], ⟨69, false, (228061/500000)⟩⟩, ⟨.polynomial 3, [3, 35, 25], ⟨367, false, (288061/1000000)⟩⟩, ⟨.polynomial 4, [72, 55, 70, 60, 22], ⟨29, true, (111249/1000000)⟩⟩, ⟨.polynomial 5, [66, 55, 64, 58, 22], ⟨56, true, (8453/50000)⟩⟩, ⟨.polynomial 6, [63, 58, 62, 59, 25], ⟨89, true, (87771/250000)⟩⟩, ⟨.polynomial 7, [66, 0, 63, 57, 24], ⟨69, true, (200737/1000000)⟩⟩]
def state0 : List Endpoint := [⟨69, true, (200737/1000000)⟩, ⟨89, true, (87771/250000)⟩, ⟨56, true, (8453/50000)⟩, ⟨29, true, (111249/1000000)⟩, ⟨367, false, (288061/1000000)⟩, ⟨69, false, (228061/500000)⟩, ⟨267, false, (18881/125000)⟩, ⟨67, false, (14267/62500)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [74, 52, 71, 54, 12], ⟨24, true, (13151/62500)⟩⟩, ⟨.polynomial 9, [54, 48, 52, 49, 17], ⟨269, true, (140593/1000000)⟩⟩, ⟨.polynomial 10, [78, 43, 69, 58, 26], ⟨236, true, (10927/100000)⟩⟩, ⟨.polynomial 11, [72, 47, 68, 49, 31], ⟨358, true, (104599/1000000)⟩⟩, ⟨.polynomial 12, [74, 45, 71, 47, 28], ⟨346, true, (151763/1000000)⟩⟩, ⟨.polynomial 13, [70, 48, 69, 49, 33], ⟨389, true, (175723/1000000)⟩⟩, ⟨.polynomial 14, [73, 35, 64, 47, 11], ⟨368, true, (28443/250000)⟩⟩, ⟨.polynomial 15, [59, 38, 54, 45, 21], ⟨489, true, (55043/500000)⟩⟩]
def state1 : List Endpoint := [⟨489, true, (55043/500000)⟩, ⟨368, true, (28443/250000)⟩, ⟨389, true, (175723/1000000)⟩, ⟨346, true, (151763/1000000)⟩, ⟨358, true, (104599/1000000)⟩, ⟨236, true, (10927/100000)⟩, ⟨269, true, (140593/1000000)⟩, ⟨24, true, (13151/62500)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 16, [72, 45, 68, 51, 30], ⟨359, true, (175271/1000000)⟩⟩, ⟨.polynomial 17, [73, 39, 9, 49, 17], ⟨79, true, (175527/1000000)⟩⟩, ⟨.polynomial 18, [66, 40, 8, 50, 18], ⟨279, true, (10233/62500)⟩⟩, ⟨.polynomial 19, [9, 5, 58, 52, 28], ⟨689, true, (7269/25000)⟩⟩, ⟨.polynomial 20, [1, 6, 59, 52, 29], ⟨789, true, (31067/250000)⟩⟩, ⟨.polynomial 21, [63, 5, 60, 50, 28], ⟨589, true, (27173/250000)⟩⟩, ⟨.polynomial 22, [57, 44, 54, 49, 22], ⟨479, true, (111119/1000000)⟩⟩, ⟨.polynomial 23, [45, 84, 55, 17, 56, 77, 35], ⟨367, true, (141073/1000000)⟩⟩]
def state2 : List Endpoint := [⟨367, true, (141073/1000000)⟩, ⟨479, true, (111119/1000000)⟩, ⟨589, true, (27173/250000)⟩, ⟨789, true, (31067/250000)⟩, ⟨689, true, (7269/25000)⟩, ⟨279, true, (10233/62500)⟩, ⟨79, true, (175527/1000000)⟩, ⟨359, true, (175271/1000000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 23, [46, 85, 56, 18, 57, 78, 20], ⟨59, true, (80549/250000)⟩⟩, ⟨.polynomial 24, [4, 19, 5, 79, 47, 78, 37], ⟨678, true, (119717/1000000)⟩⟩, ⟨.polynomial 25, [75, 77, 58, 92, 7, 86, 35], ⟨17, true, (53453/500000)⟩⟩, ⟨.polynomial 26, [65, 0, 58, 85, 64, 81, 29], ⟨47, true, (111643/1000000)⟩⟩, ⟨.polynomial 27, [66, 79, 59, 84, 65, 3, 30], ⟨49, true, (308111/1000000)⟩⟩, ⟨.polynomial 28, [89, 74, 63, 20, 88, 75, 40], ⟨16, true, (5783/40000)⟩⟩, ⟨.polynomial 29, [89, 73, 63, 21, 86, 75, 41], ⟨69, true, (114229/500000)⟩⟩, ⟨.polynomial 30, [69, 96, 86, 20, 92, 76, 51], ⟨256, true, (49829/500000)⟩⟩]
def state3 : List Endpoint := [⟨256, true, (49829/500000)⟩, ⟨69, true, (114229/500000)⟩, ⟨16, true, (5783/40000)⟩, ⟨49, true, (308111/1000000)⟩, ⟨47, true, (111643/1000000)⟩, ⟨17, true, (53453/500000)⟩, ⟨678, true, (119717/1000000)⟩, ⟨59, true, (80549/250000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.polynomial 31, [67, 97, 3, 21, 88, 77, 52], ⟨269, true, (151691/1000000)⟩⟩, ⟨.polynomial 32, [24, 66, 78, 89, 98, 68, 42], ⟨46, true, (49933/250000)⟩⟩, ⟨.polynomial 33, [25, 66, 6, 82, 98, 69, 50], ⟨247, true, (149469/1000000)⟩⟩, ⟨.polynomial 34, [102, 67, 89, 83, 99, 18, 51], ⟨257, true, (4687/40000)⟩⟩, ⟨.polynomial 35, [81, 68, 77, 71, 1, 69, 45], ⟨467, true, (25663/250000)⟩⟩, ⟨.polynomial 36, [82, 23, 77, 72, 81, 70, 46], ⟨468, true, (6441/40000)⟩⟩, ⟨.polynomial 37, [97, 16, 71, 91, 7, 26, 54], ⟨568, true, (152323/1000000)⟩⟩, ⟨.polynomial 38, [107, 61, 95, 80, 34, 15, 48], ⟨67, true, (118371/1000000)⟩⟩]
def state4 : List Endpoint := [⟨67, true, (118371/1000000)⟩, ⟨568, true, (152323/1000000)⟩, ⟨468, true, (6441/40000)⟩, ⟨467, true, (25663/250000)⟩, ⟨257, true, (4687/40000)⟩, ⟨247, true, (149469/1000000)⟩, ⟨46, true, (49933/250000)⟩, ⟨269, true, (151691/1000000)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def steps5 : List Step := [⟨.polynomial 39, [99, 6, 27], ⟨34, true, (88899/200000)⟩⟩, ⟨.polynomial 40, [100, 11, 75], ⟨13, true, (13223/40000)⟩⟩, ⟨.polynomial 41, [101, 2, 18], ⟨37, true, (88111/250000)⟩⟩, ⟨.polynomial 42, [102, 93, 28], ⟨38, true, (74943/250000)⟩⟩, ⟨.polynomial 43, [16, 17, 72], ⟨14, true, (311549/1000000)⟩⟩, ⟨.polynomial 44, [17, 27, 22], ⟨49, true, (398289/1000000)⟩⟩, ⟨.polynomial 45, [100, 28, 70], ⟨59, true, (361527/1000000)⟩⟩, ⟨.polynomial 46, [36, 92, 34], ⟨234, true, (354033/1000000)⟩⟩]
def state5 : List Endpoint := [⟨234, true, (354033/1000000)⟩, ⟨59, true, (361527/1000000)⟩, ⟨49, true, (398289/1000000)⟩, ⟨14, true, (311549/1000000)⟩, ⟨38, true, (74943/250000)⟩, ⟨37, true, (88111/250000)⟩, ⟨13, true, (13223/40000)⟩, ⟨34, true, (88899/200000)⟩] ++ state4
theorem checked5 : replayWithCorners facts clauses state4 steps5 = some state5 := by
  decide +kernel

def kept6 : List Endpoint := [⟨234, true, (354033/1000000)⟩, ⟨59, true, (361527/1000000)⟩, ⟨49, true, (398289/1000000)⟩, ⟨14, true, (311549/1000000)⟩, ⟨38, true, (74943/250000)⟩, ⟨37, true, (88111/250000)⟩, ⟨13, true, (13223/40000)⟩, ⟨34, true, (88899/200000)⟩, ⟨568, true, (152323/1000000)⟩, ⟨468, true, (6441/40000)⟩, ⟨467, true, (25663/250000)⟩, ⟨257, true, (4687/40000)⟩, ⟨46, true, (49933/250000)⟩, ⟨269, true, (151691/1000000)⟩, ⟨256, true, (49829/500000)⟩, ⟨69, true, (114229/500000)⟩, ⟨16, true, (5783/40000)⟩, ⟨47, true, (111643/1000000)⟩, ⟨678, true, (119717/1000000)⟩, ⟨367, true, (141073/1000000)⟩, ⟨479, true, (111119/1000000)⟩, ⟨589, true, (27173/250000)⟩, ⟨789, true, (31067/250000)⟩, ⟨279, true, (10233/62500)⟩, ⟨79, true, (175527/1000000)⟩, ⟨359, true, (175271/1000000)⟩, ⟨489, true, (55043/500000)⟩, ⟨389, true, (175723/1000000)⟩, ⟨358, true, (104599/1000000)⟩, ⟨236, true, (10927/100000)⟩, ⟨24, true, (13151/62500)⟩, ⟨267, false, (18881/125000)⟩, ⟨67, false, (14267/62500)⟩, ⟨359, false, (375449/500000)⟩, ⟨289, false, (43819/50000)⟩, ⟨128, false, (10349542869/12500000000)⟩, ⟨259, false, (375449/500000)⟩, ⟨258, false, (821982734779/1000000000000)⟩, ⟨249, false, (43819/50000)⟩, ⟨239, false, (375449/500000)⟩, ⟨235, false, (375449/500000)⟩, ⟨234, false, (164168454291/250000000000)⟩, ⟨59, false, (328950016799/500000000000)⟩, ⟨15, false, (164475410109/250000000000)⟩, ⟨49, false, (8257653423/10000000000)⟩, ⟨14, false, (376151/500000)⟩, ⟨39, false, (41406084381/50000000000)⟩, ⟨13, false, (164475410109/250000000000)⟩, ⟨34, false, (8236413231/10000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨349, true, (8981988353/31250000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (265717/500000)⟩, ⟨345, true, (62741/500000)⟩, ⟨289, true, (347/500)⟩, ⟨268, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (265717/500000)⟩, ⟨245, true, (2768948553/15625000000)⟩, ⟨239, true, (347/500)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (330242896833/1000000000000)⟩, ⟨57, true, (93/1000)⟩, ⟨45, true, (1763586769/10000000000)⟩, ⟨39, true, (347/500)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (137480393249/250000000000)⟩, ⟨28, true, (279/1000)⟩, ⟨27, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (174125250653/1000000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked6 : references state5 [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 12, 14, 15, 16, 17, 18, 20, 22, 24, 25, 26, 27, 29, 30, 31, 32, 34, 36, 37, 39, 46, 47, 49, 51, 52, 53, 54, 55, 57, 58, 59, 60, 61, 62, 63, 64, 66, 68, 70, 72, 73, 74, 76, 77, 78, 80, 83, 84, 85, 86, 87, 88, 89, 93, 94, 95, 96, 98, 99, 101, 102, 103, 104, 107, 109, 111, 112, 113, 114, 115, 116] = some kept6 := by decide +kernel

def steps6 : List Step := [⟨.polynomial 47, [29, 63, 19], ⟨237, true, (343343/1000000)⟩⟩, ⟨.polynomial 48, [40, 24, 57], ⟨237, false, (49417/100000)⟩⟩, ⟨.polynomial 49, [66, 64, 11], ⟨248, true, (13881/40000)⟩⟩, ⟨.polynomial 50, [17, 65, 11], ⟨258, true, (344981/1000000)⟩⟩, ⟨.polynomial 51, [15, 27, 54], ⟨259, true, (373903/1000000)⟩⟩, ⟨.polynomial 52, [24, 61, 54], ⟨369, true, (327073/1000000)⟩⟩, ⟨.polynomial 53, [16, 26, 55], ⟨469, true, (306771/1000000)⟩⟩, ⟨.polynomial 54, [25, 56, 29], ⟨689, true, (67397/200000)⟩⟩]
def state6 : List Endpoint := [⟨689, true, (67397/200000)⟩, ⟨469, true, (306771/1000000)⟩, ⟨369, true, (327073/1000000)⟩, ⟨259, true, (373903/1000000)⟩, ⟨258, true, (344981/1000000)⟩, ⟨248, true, (13881/40000)⟩, ⟨237, false, (49417/100000)⟩, ⟨237, true, (343343/1000000)⟩] ++ kept6
theorem checked6 : replayWithCorners facts clauses kept6 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.polynomial 55, [81, 47], ⟨29, true, (113037/1000000)⟩⟩, ⟨.polynomial 56, [25, 41], ⟨17, true, (56157/500000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 0,4, false⟩, [56, 4, 25, 84, 58, 12], ⟨46, false, (361113/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 0,9, false⟩, [57, 5, 26, 85, 57], ⟨69, false, (408049/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 2,3, false⟩, [58, 6, 27, 86, 93, 79], ⟨236, true, (28667/250000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 3,4, false⟩, [59, 7, 28, 87, 20, 70], ⟨346, true, (41567/200000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 3,5, false⟩, [60, 8, 29, 88, 89, 39], ⟨356, true, (236879/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 3,8, false⟩, [61, 9, 30, 89, 19, 42], ⟨368, true, (138131/1000000)⟩⟩]
def state7 : List Endpoint := [⟨368, true, (138131/1000000)⟩, ⟨356, true, (236879/1000000)⟩, ⟨346, true, (41567/200000)⟩, ⟨236, true, (28667/250000)⟩, ⟨69, false, (408049/1000000)⟩, ⟨46, false, (361113/1000000)⟩, ⟨17, true, (56157/500000)⟩, ⟨29, true, (113037/1000000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.barycentric ⟨(0,3,9), 6, 4,5, false⟩, [62, 10, 31, 90, 88, 76, 70], ⟨456, true, (33721/250000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 5,8, true⟩, [63, 11, 32, 91, 87, 45, 38], ⟨568, true, (97089/500000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 5,9, true⟩, [64, 12, 33, 92, 60, 51], ⟨569, false, (629841/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 5,9, false⟩, [64, 72, 9, 36, 20, 73, 70], ⟨579, true, (25239/200000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,4, false⟩, [63, 72, 10, 91, 50, 86, 85], ⟨247, true, (115989/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,4, false⟩, [64, 73, 11, 92, 28, 81, 80], ⟨347, true, (227961/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 2,6, false⟩, [64, 2, 46, 93, 100, 36, 35], ⟨267, true, (3221/31250)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 2,8, false⟩, [65, 3, 47, 94, 99, 19, 84], ⟨278, true, (355267/1000000)⟩⟩]
def state8 : List Endpoint := [⟨278, true, (355267/1000000)⟩, ⟨267, true, (3221/31250)⟩, ⟨347, true, (227961/1000000)⟩, ⟨247, true, (115989/500000)⟩, ⟨579, true, (25239/200000)⟩, ⟨569, false, (629841/1000000)⟩, ⟨568, true, (97089/500000)⟩, ⟨456, true, (33721/250000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def steps9 : List Step := [⟨.barycentric ⟨(0,5,9), 7, 4,6, true⟩, [66, 4, 48, 95, 36, 7, 17], ⟨467, true, (8581/50000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 6,8, false⟩, [67, 5, 49, 96, 93, 7, 17], ⟨678, true, (154483/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,5, true⟩, [67, 12, 90, 13, 106, 101, 98], ⟨56, true, (28467/125000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,1, true⟩, [68, 13, 91, 14, 106, 33, 30], ⟨16, true, (20601/125000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,7, true⟩, [69, 14, 92, 15, 105, 33, 45], ⟨67, true, (66499/500000)⟩⟩, ⟨.barycentric ⟨(2,3,7), 6, 0,9, true⟩, [27, 48, 6, 16, 20, 102, 53], ⟨69, true, (31089/125000)⟩⟩, ⟨.barycentric ⟨(2,3,7), 6, 2,9, true⟩, [28, 49, 7, 17, 97, 53], ⟨269, true, (182743/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 6, 2,5, false⟩, [70, 25, 0, 18, 71, 26], ⟨256, false, (12603/50000)⟩⟩]
def state9 : List Endpoint := [⟨256, false, (12603/50000)⟩, ⟨269, true, (182743/1000000)⟩, ⟨69, true, (31089/125000)⟩, ⟨67, true, (66499/500000)⟩, ⟨16, true, (20601/125000)⟩, ⟨56, true, (28467/125000)⟩, ⟨678, true, (154483/1000000)⟩, ⟨467, true, (8581/50000)⟩] ++ state8
theorem checked9 : replayWithCorners facts clauses state8 steps9 = some state9 := by
  decide +kernel

def kept10 : List Endpoint := [⟨256, false, (12603/50000)⟩, ⟨269, true, (182743/1000000)⟩, ⟨69, true, (31089/125000)⟩, ⟨67, true, (66499/500000)⟩, ⟨16, true, (20601/125000)⟩, ⟨56, true, (28467/125000)⟩, ⟨678, true, (154483/1000000)⟩, ⟨467, true, (8581/50000)⟩, ⟨278, true, (355267/1000000)⟩, ⟨267, true, (3221/31250)⟩, ⟨347, true, (227961/1000000)⟩, ⟨247, true, (115989/500000)⟩, ⟨579, true, (25239/200000)⟩, ⟨569, false, (629841/1000000)⟩, ⟨368, true, (138131/1000000)⟩, ⟨356, true, (236879/1000000)⟩, ⟨236, true, (28667/250000)⟩, ⟨69, false, (408049/1000000)⟩, ⟨46, false, (361113/1000000)⟩, ⟨29, true, (113037/1000000)⟩, ⟨469, true, (306771/1000000)⟩, ⟨369, true, (327073/1000000)⟩, ⟨259, true, (373903/1000000)⟩, ⟨258, true, (344981/1000000)⟩, ⟨248, true, (13881/40000)⟩, ⟨237, true, (343343/1000000)⟩, ⟨234, true, (354033/1000000)⟩, ⟨13, true, (13223/40000)⟩, ⟨34, true, (88899/200000)⟩, ⟨257, true, (4687/40000)⟩, ⟨46, true, (49933/250000)⟩, ⟨256, true, (49829/500000)⟩, ⟨367, true, (141073/1000000)⟩, ⟨589, true, (27173/250000)⟩, ⟨789, true, (31067/250000)⟩, ⟨279, true, (10233/62500)⟩, ⟨489, true, (55043/500000)⟩, ⟨389, true, (175723/1000000)⟩, ⟨358, true, (104599/1000000)⟩, ⟨267, false, (18881/125000)⟩, ⟨289, false, (43819/50000)⟩, ⟨128, false, (10349542869/12500000000)⟩, ⟨259, false, (375449/500000)⟩, ⟨258, false, (821982734779/1000000000000)⟩, ⟨249, false, (43819/50000)⟩, ⟨239, false, (375449/500000)⟩, ⟨235, false, (375449/500000)⟩, ⟨234, false, (164168454291/250000000000)⟩, ⟨59, false, (328950016799/500000000000)⟩, ⟨49, false, (8257653423/10000000000)⟩, ⟨14, false, (376151/500000)⟩, ⟨39, false, (41406084381/50000000000)⟩, ⟨13, false, (164475410109/250000000000)⟩, ⟨34, false, (8236413231/10000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨349, true, (8981988353/31250000000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (62741/500000)⟩, ⟨289, true, (347/500)⟩, ⟨268, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (265717/500000)⟩, ⟨245, true, (2768948553/15625000000)⟩, ⟨239, true, (347/500)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨45, true, (1763586769/10000000000)⟩, ⟨36, true, (93/1000)⟩, ⟨28, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked10 : references state9 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 16, 17, 19, 20, 21, 23, 25, 26, 27, 28, 29, 31, 32, 38, 39, 43, 44, 46, 51, 53, 54, 55, 58, 59, 60, 63, 66, 67, 68, 69, 70, 71, 72, 73, 74, 76, 77, 78, 79, 80, 81, 83, 85, 86, 87, 88, 89, 90, 92, 93, 94, 96, 97, 98, 99, 100, 101, 103, 104, 106, 108, 110, 111, 113] = some kept10 := by decide +kernel

def steps10 : List Step := [⟨.barycentric ⟨(2,3,9), 6, 3,9, true⟩, [45, 21, 1, 16, 45], ⟨369, false, (453487/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 6, 4,8, true⟩, [46, 22, 2, 17, 25, 62, 37], ⟨468, true, (12891/62500)⟩⟩, ⟨.barycentric ⟨(2,3,9), 6, 5,8, true⟩, [47, 23, 3, 18, 25, 40, 35], ⟨568, true, (26241/125000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 6, 8,9, false⟩, [48, 24, 4, 19, 66, 40], ⟨689, true, (172527/500000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 7, 0,3, true⟩, [49, 63, 39, 29, 81, 55], ⟨37, false, (266737/500000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 7, 4,5, false⟩, [50, 64, 40, 30, 72, 67, 62], ⟨457, true, (6907/62500)⟩⟩, ⟨.barycentric ⟨(2,8,9), 6, 8,9, true⟩, [46, 2, 7, 70, 46], ⟨689, false, (600637/1000000)⟩⟩, ⟨.barycentric ⟨(3,9,6), 7, 0,4, true⟩, [6, 61, 66, 39, 35, 37, 56], ⟨47, false, (354957/1000000)⟩⟩]
def state10 : List Endpoint := [⟨47, false, (354957/1000000)⟩, ⟨689, false, (600637/1000000)⟩, ⟨457, true, (6907/62500)⟩, ⟨37, false, (266737/500000)⟩, ⟨689, true, (172527/500000)⟩, ⟨568, true, (26241/125000)⟩, ⟨468, true, (12891/62500)⟩, ⟨369, false, (453487/1000000)⟩] ++ kept10
theorem checked10 : replayWithCorners facts clauses kept10 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.barycentric ⟨(3,9,6), 7, 0,1, true⟩, [7, 62, 67, 40, 35, 12, 78], ⟨17, true, (156447/1000000)⟩⟩, ⟨.barycentric ⟨(3,9,6), 7, 2,4, true⟩, [8, 63, 68, 41, 35, 74, 53], ⟨247, false, (106313/250000)⟩⟩, ⟨.barycentric ⟨(3,9,6), 7, 2,9, true⟩, [9, 64, 69, 42, 78, 11], ⟨279, true, (899/5000)⟩⟩, ⟨.barycentric ⟨(3,9,6), 7, 3,6, false⟩, [10, 65, 70, 43, 10], ⟨367, false, (267487/1000000)⟩⟩, ⟨.barycentric ⟨(3,9,6), 7, 4,9, false⟩, [11, 66, 71, 44, 72, 32], ⟨479, true, (24371/200000)⟩⟩, ⟨.barycentric ⟨(6,8,9), 7, 0,2, false⟩, [6, 47, 67, 19, 88, 87, 32], ⟨27, true, (15869/125000)⟩⟩, ⟨.polynomial 57, [36, 54], ⟨589, true, (7499/62500)⟩⟩, ⟨.polynomial 0, [18, 69], ⟨39, true, (45803/62500)⟩⟩]
def state11 : List Endpoint := [⟨39, true, (45803/62500)⟩, ⟨589, true, (7499/62500)⟩, ⟨27, true, (15869/125000)⟩, ⟨479, true, (24371/200000)⟩, ⟨367, false, (267487/1000000)⟩, ⟨279, true, (899/5000)⟩, ⟨247, false, (106313/250000)⟩, ⟨17, true, (156447/1000000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.polynomial 1, [25, 70], ⟨239, true, (351461/500000)⟩⟩, ⟨.polynomial 58, [26, 71], ⟨289, true, (351461/500000)⟩⟩, ⟨.polynomial 59, [91, 23, 33], ⟨35, true, (111523/200000)⟩⟩, ⟨.polynomial 60, [92, 22, 51], ⟨37, true, (367071/1000000)⟩⟩, ⟨.polynomial 61, [93, 89, 34], ⟨38, true, (324131/1000000)⟩⟩, ⟨.polynomial 62, [66, 10, 80], ⟨237, false, (239049/500000)⟩⟩, ⟨.polynomial 63, [87, 86, 20], ⟨248, true, (6129/15625)⟩⟩, ⟨.polynomial 64, [34, 12, 10], ⟨249, true, (533633/1000000)⟩⟩]
def state12 : List Endpoint := [⟨249, true, (533633/1000000)⟩, ⟨248, true, (6129/15625)⟩, ⟨237, false, (239049/500000)⟩, ⟨38, true, (324131/1000000)⟩, ⟨37, true, (367071/1000000)⟩, ⟨35, true, (111523/200000)⟩, ⟨289, true, (351461/500000)⟩, ⟨239, true, (351461/500000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.polynomial 65, [55, 88, 21], ⟨258, true, (201293/500000)⟩⟩, ⟨.polynomial 66, [54, 14, 37], ⟨259, true, (42317/100000)⟩⟩, ⟨.polynomial 67, [33, 13, 80], ⟨469, true, (15459/40000)⟩⟩, ⟨.polynomial 68, [33, 81, 61], ⟨689, true, (371751/1000000)⟩⟩, ⟨.polynomial 4, [105, 98, 104, 12, 80], ⟨29, true, (5837/50000)⟩⟩, ⟨.polynomial 8, [105, 6, 103, 95, 70], ⟨24, true, (223137/1000000)⟩⟩, ⟨.polynomial 69, [104, 4, 1, 5, 70], ⟨25, true, (37669/200000)⟩⟩, ⟨.polynomial 70, [47, 20, 14, 40, 9], ⟨269, true, (24333/125000)⟩⟩]
def state13 : List Endpoint := [⟨269, true, (24333/125000)⟩, ⟨25, true, (37669/200000)⟩, ⟨24, true, (223137/1000000)⟩, ⟨29, true, (5837/50000)⟩, ⟨689, true, (371751/1000000)⟩, ⟨469, true, (15459/40000)⟩, ⟨259, true, (42317/100000)⟩, ⟨258, true, (201293/500000)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def kept14 : List Endpoint := [⟨269, true, (24333/125000)⟩, ⟨25, true, (37669/200000)⟩, ⟨24, true, (223137/1000000)⟩, ⟨689, true, (371751/1000000)⟩, ⟨469, true, (15459/40000)⟩, ⟨259, true, (42317/100000)⟩, ⟨258, true, (201293/500000)⟩, ⟨249, true, (533633/1000000)⟩, ⟨248, true, (6129/15625)⟩, ⟨38, true, (324131/1000000)⟩, ⟨37, true, (367071/1000000)⟩, ⟨35, true, (111523/200000)⟩, ⟨289, true, (351461/500000)⟩, ⟨239, true, (351461/500000)⟩, ⟨39, true, (45803/62500)⟩, ⟨589, true, (7499/62500)⟩, ⟨27, true, (15869/125000)⟩, ⟨367, false, (267487/1000000)⟩, ⟨247, false, (106313/250000)⟩, ⟨17, true, (156447/1000000)⟩, ⟨47, false, (354957/1000000)⟩, ⟨457, true, (6907/62500)⟩, ⟨37, false, (266737/500000)⟩, ⟨369, false, (453487/1000000)⟩, ⟨256, false, (12603/50000)⟩, ⟨69, true, (31089/125000)⟩, ⟨56, true, (28467/125000)⟩, ⟨467, true, (8581/50000)⟩, ⟨278, true, (355267/1000000)⟩, ⟨267, true, (3221/31250)⟩, ⟨347, true, (227961/1000000)⟩, ⟨247, true, (115989/500000)⟩, ⟨579, true, (25239/200000)⟩, ⟨569, false, (629841/1000000)⟩, ⟨69, false, (408049/1000000)⟩, ⟨46, false, (361113/1000000)⟩, ⟨369, true, (327073/1000000)⟩, ⟨257, true, (4687/40000)⟩, ⟨267, false, (18881/125000)⟩, ⟨289, false, (43819/50000)⟩, ⟨259, false, (375449/500000)⟩, ⟨258, false, (821982734779/1000000000000)⟩, ⟨249, false, (43819/50000)⟩, ⟨239, false, (375449/500000)⟩, ⟨235, false, (375449/500000)⟩, ⟨234, false, (164168454291/250000000000)⟩, ⟨59, false, (328950016799/500000000000)⟩, ⟨49, false, (8257653423/10000000000)⟩, ⟨14, false, (376151/500000)⟩, ⟨39, false, (41406084381/50000000000)⟩, ⟨34, false, (8236413231/10000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨349, true, (8981988353/31250000000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (62741/500000)⟩, ⟨268, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨245, true, (2768948553/15625000000)⟩, ⟨68, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨45, true, (1763586769/10000000000)⟩, ⟨36, true, (93/1000)⟩, ⟨28, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked14 : references state13 [0, 1, 2, 4, 5, 6, 7, 8, 9, 11, 12, 13, 14, 15, 16, 17, 18, 20, 22, 23, 24, 26, 27, 31, 32, 34, 37, 39, 40, 41, 42, 43, 44, 45, 49, 50, 53, 61, 71, 72, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 96, 97, 99, 101, 103, 104, 105, 106, 107, 109] = some kept14 := by decide +kernel

def steps14 : List Step := [⟨.polynomial 13, [9, 57, 14, 58, 50], ⟨389, true, (195859/1000000)⟩⟩, ⟨.polynomial 71, [69, 37, 67, 1, 35], ⟨236, true, (118911/1000000)⟩⟩, ⟨.polynomial 14, [68, 5, 65, 38, 36], ⟨368, true, (159271/1000000)⟩⟩, ⟨.polynomial 72, [33, 54, 59, 30, 20], ⟨479, true, (69463/500000)⟩⟩, ⟨.polynomial 15, [12, 19, 16, 59, 45], ⟨489, true, (68393/500000)⟩⟩, ⟨.polynomial 17, [19, 56, 30, 61, 28], ⟨79, true, (40259/200000)⟩⟩, ⟨.polynomial 18, [19, 57, 6, 62, 29], ⟨279, true, (92037/500000)⟩⟩, ⟨.polynomial 20, [0, 6, 19, 63, 50], ⟨789, true, (13507/100000)⟩⟩]
def state14 : List Endpoint := [⟨789, true, (13507/100000)⟩, ⟨279, true, (92037/500000)⟩, ⟨79, true, (40259/200000)⟩, ⟨489, true, (68393/500000)⟩, ⟨479, true, (69463/500000)⟩, ⟨368, true, (159271/1000000)⟩, ⟨236, true, (118911/1000000)⟩, ⟨389, true, (195859/1000000)⟩] ++ kept14
theorem checked14 : replayWithCorners facts clauses kept14 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.polynomial 21, [13, 3, 20, 62, 50], ⟨589, true, (140641/1000000)⟩⟩, ⟨.polynomial 73, [17, 23, 4, 78, 16, 18, 48], ⟨34, true, (539893/1000000)⟩⟩, ⟨.polynomial 23, [61, 21, 66, 36, 46, 74, 56], ⟨367, true, (629/4000)⟩⟩, ⟨.polynomial 74, [70, 74, 66, 77, 69, 37, 46], ⟨358, true, (114917/1000000)⟩⟩, ⟨.polynomial 75, [18, 6, 3, 28, 24, 76, 52], ⟨78, true, (109379/500000)⟩⟩, ⟨.polynomial 76, [72, 7, 67, 23, 70, 77, 33], ⟨359, true, (3033/12500)⟩⟩, ⟨.polynomial 77, [69, 8, 9, 78, 68, 1, 34], ⟨589, true, (145893/1000000)⟩⟩, ⟨.polynomial 78, [81, 46, 4, 17, 25, 76, 60], ⟨67, true, (4321/31250)⟩⟩]
def state15 : List Endpoint := [⟨67, true, (4321/31250)⟩, ⟨589, true, (145893/1000000)⟩, ⟨359, true, (3033/12500)⟩, ⟨78, true, (109379/500000)⟩, ⟨358, true, (114917/1000000)⟩, ⟨367, true, (629/4000)⟩, ⟨34, true, (539893/1000000)⟩, ⟨589, true, (140641/1000000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.polynomial 29, [82, 23, 52, 18, 30, 77, 61], ⟨69, true, (290501/1000000)⟩⟩, ⟨.polynomial 30, [76, 85, 82, 15, 28, 78, 67], ⟨256, true, (102591/1000000)⟩⟩, ⟨.polynomial 79, [73, 18, 3, 79, 72, 78, 42], ⟨489, true, (31993/200000)⟩⟩, ⟨.polynomial 80, [74, 12, 0, 56, 73, 47, 37], ⟨589, true, (162027/1000000)⟩⟩, ⟨.polynomial 81, [28, 56, 1, 18, 27, 17, 59], ⟨346, true, (265079/1000000)⟩⟩, ⟨.polynomial 32, [23, 57, 82, 35, 89, 78, 64], ⟨46, true, (44711/200000)⟩⟩, ⟨.polynomial 34, [23, 78, 86, 35, 38, 8, 71], ⟨257, true, (17161/125000)⟩⟩, ⟨.polynomial 36, [84, 22, 83, 80, 31, 59, 66], ⟨468, true, (28839/125000)⟩⟩]
def state16 : List Endpoint := [⟨468, true, (28839/125000)⟩, ⟨257, true, (17161/125000)⟩, ⟨46, true, (44711/200000)⟩, ⟨346, true, (265079/1000000)⟩, ⟨589, true, (162027/1000000)⟩, ⟨489, true, (31993/200000)⟩, ⟨256, true, (102591/1000000)⟩, ⟨69, true, (290501/1000000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.polynomial 82, [6, 23, 84, 10, 30, 60, 67], ⟨568, true, (232167/1000000)⟩⟩, ⟨.polynomial 83, [15, 57, 82, 89, 39, 46, 72], ⟨357, true, (106477/500000)⟩⟩, ⟨.polynomial 84, [91, 77, 47, 9, 90, 30, 59], ⟨47, true, (134077/1000000)⟩⟩, ⟨.polynomial 39, [93, 5, 6], ⟨34, true, (290817/500000)⟩⟩, ⟨.polynomial 41, [94, 12, 17], ⟨37, true, (194261/500000)⟩⟩, ⟨.polynomial 42, [95, 92, 26], ⟨38, true, (345271/1000000)⟩⟩, ⟨.polynomial 45, [94, 24, 62], ⟨59, true, (42049/100000)⟩⟩, ⟨.polynomial 46, [29, 92, 10], ⟨234, true, (47699/100000)⟩⟩]
def state17 : List Endpoint := [⟨234, true, (47699/100000)⟩, ⟨59, true, (42049/100000)⟩, ⟨38, true, (345271/1000000)⟩, ⟨37, true, (194261/500000)⟩, ⟨34, true, (290817/500000)⟩, ⟨47, true, (134077/1000000)⟩, ⟨357, true, (106477/500000)⟩, ⟨568, true, (232167/1000000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def kept18 : List Endpoint := [⟨234, true, (47699/100000)⟩, ⟨59, true, (42049/100000)⟩, ⟨38, true, (345271/1000000)⟩, ⟨37, true, (194261/500000)⟩, ⟨34, true, (290817/500000)⟩, ⟨47, true, (134077/1000000)⟩, ⟨357, true, (106477/500000)⟩, ⟨568, true, (232167/1000000)⟩, ⟨468, true, (28839/125000)⟩, ⟨257, true, (17161/125000)⟩, ⟨46, true, (44711/200000)⟩, ⟨589, true, (162027/1000000)⟩, ⟨489, true, (31993/200000)⟩, ⟨256, true, (102591/1000000)⟩, ⟨69, true, (290501/1000000)⟩, ⟨358, true, (114917/1000000)⟩, ⟨367, true, (629/4000)⟩, ⟨789, true, (13507/100000)⟩, ⟨279, true, (92037/500000)⟩, ⟨79, true, (40259/200000)⟩, ⟨479, true, (69463/500000)⟩, ⟨236, true, (118911/1000000)⟩, ⟨389, true, (195859/1000000)⟩, ⟨269, true, (24333/125000)⟩, ⟨24, true, (223137/1000000)⟩, ⟨289, true, (351461/500000)⟩, ⟨239, true, (351461/500000)⟩, ⟨39, true, (45803/62500)⟩, ⟨27, true, (15869/125000)⟩, ⟨17, true, (156447/1000000)⟩, ⟨457, true, (6907/62500)⟩, ⟨37, false, (266737/500000)⟩, ⟨267, true, (3221/31250)⟩, ⟨247, true, (115989/500000)⟩, ⟨267, false, (18881/125000)⟩, ⟨289, false, (43819/50000)⟩, ⟨249, false, (43819/50000)⟩, ⟨239, false, (375449/500000)⟩, ⟨235, false, (375449/500000)⟩, ⟨234, false, (164168454291/250000000000)⟩, ⟨59, false, (328950016799/500000000000)⟩, ⟨49, false, (8257653423/10000000000)⟩, ⟨14, false, (376151/500000)⟩, ⟨39, false, (41406084381/50000000000)⟩, ⟨34, false, (8236413231/10000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨349, true, (8981988353/31250000000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (62741/500000)⟩, ⟨268, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨245, true, (2768948553/15625000000)⟩, ⟨68, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨45, true, (1763586769/10000000000)⟩, ⟨36, true, (93/1000)⟩, ⟨28, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked18 : references state17 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 14, 15, 20, 21, 24, 25, 26, 28, 30, 31, 32, 34, 44, 45, 46, 48, 51, 53, 54, 61, 63, 70, 71, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101] = some kept18 := by decide +kernel

def steps18 : List Step := [⟨.polynomial 47, [21, 32, 16], ⟨237, true, (379233/1000000)⟩⟩, ⟨.polynomial 48, [38, 19, 51], ⟨237, false, (14807/31250)⟩⟩, ⟨.polynomial 85, [57, 35, 36], ⟨467, true, (17393/100000)⟩⟩, ⟨.polynomial 49, [58, 57, 11], ⟨248, true, (52089/125000)⟩⟩, ⟨.polynomial 86, [37, 22, 24], ⟨249, true, (277489/500000)⟩⟩, ⟨.polynomial 50, [18, 59, 12], ⟨258, true, (213879/500000)⟩⟩, ⟨.polynomial 52, [22, 56, 51], ⟨369, true, (1373/4000)⟩⟩, ⟨.polynomial 53, [4, 27, 52], ⟨469, true, (12683/31250)⟩⟩]
def state18 : List Endpoint := [⟨469, true, (12683/31250)⟩, ⟨369, true, (1373/4000)⟩, ⟨258, true, (213879/500000)⟩, ⟨249, true, (277489/500000)⟩, ⟨248, true, (52089/125000)⟩, ⟨467, true, (17393/100000)⟩, ⟨237, false, (14807/31250)⟩, ⟨237, true, (379233/1000000)⟩] ++ kept18
theorem checked18 : replayWithCorners facts clauses kept18 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.polynomial 87, [12, 39], ⟨347, true, (278323/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 0,9, false⟩, [52, 2, 23, 69, 52], ⟨69, false, (6123/15625)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 3,4, false⟩, [53, 3, 24, 70, 14, 61], ⟨346, true, (273361/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 3,8, false⟩, [54, 4, 25, 71, 13, 33], ⟨368, true, (165107/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 5,9, false⟩, [54, 59, 41, 17, 13, 60, 58], ⟨579, true, (33371/250000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 2,4, false⟩, [53, 0, 32, 71, 37, 69, 8], ⟨247, true, (23993/100000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 2,6, false⟩, [54, 1, 33, 72, 76, 27, 37], ⟨267, true, (22061/200000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 2,8, false⟩, [55, 2, 34, 73, 76, 9, 40], ⟨278, true, (9611/25000)⟩⟩]
def state19 : List Endpoint := [⟨278, true, (9611/25000)⟩, ⟨267, true, (22061/200000)⟩, ⟨247, true, (23993/100000)⟩, ⟨579, true, (33371/250000)⟩, ⟨368, true, (165107/1000000)⟩, ⟨346, true, (273361/1000000)⟩, ⟨69, false, (6123/15625)⟩, ⟨347, true, (278323/1000000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.barycentric ⟨(2,3,4), 6, 0,7, true⟩, [55, 5, 71, 37, 44, 19, 21], ⟨67, true, (82643/500000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,7, false⟩, [56, 6, 72, 38, 26, 23, 47], ⟨567, true, (68083/500000)⟩⟩, ⟨.barycentric ⟨(2,3,7), 6, 2,9, true⟩, [16, 34, 3, 39, 44, 36], ⟨269, true, (209833/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 6, 0,3, true⟩, [56, 12, 0, 40, 82, 62], ⟨36, false, (175647/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 6, 2,3, true⟩, [57, 13, 1, 41, 57], ⟨236, false, (39563/200000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 6, 2,9, false⟩, [58, 14, 2, 42, 58], ⟨269, false, (288737/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 6, 3,9, true⟩, [59, 15, 3, 43, 59], ⟨369, false, (211077/500000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 6, 4,8, true⟩, [60, 16, 4, 44, 19, 75, 35], ⟨468, true, (251579/1000000)⟩⟩]
def state20 : List Endpoint := [⟨468, true, (251579/1000000)⟩, ⟨369, false, (211077/500000)⟩, ⟨269, false, (288737/1000000)⟩, ⟨236, false, (39563/200000)⟩, ⟨36, false, (175647/1000000)⟩, ⟨269, true, (209833/1000000)⟩, ⟨567, true, (68083/500000)⟩, ⟨67, true, (82643/500000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.barycentric ⟨(2,3,9), 6, 5,8, true⟩, [61, 17, 5, 45, 18, 39, 35], ⟨568, true, (132691/500000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 7, 4,5, false⟩, [62, 75, 43, 24, 81, 78, 73], ⟨457, true, (3481/31250)⟩⟩, ⟨.barycentric ⟨(3,9,6), 7, 0,3, true⟩, [3, 71, 76, 42, 6, 69], ⟨37, false, (501949/1000000)⟩⟩, ⟨.barycentric ⟨(3,9,6), 7, 0,4, true⟩, [4, 72, 77, 43, 31, 37, 68], ⟨47, false, (142277/500000)⟩⟩, ⟨.barycentric ⟨(3,9,6), 7, 0,9, true⟩, [5, 73, 78, 44, 55, 42], ⟨79, true, (112721/500000)⟩⟩, ⟨.barycentric ⟨(3,9,6), 7, 2,3, true⟩, [6, 74, 79, 45, 8, 66], ⟨237, false, (463633/1000000)⟩⟩, ⟨.barycentric ⟨(3,9,6), 7, 2,4, true⟩, [7, 75, 80, 46, 30, 85, 66], ⟨247, false, (182341/500000)⟩⟩, ⟨.barycentric ⟨(3,9,6), 7, 2,9, true⟩, [8, 76, 81, 47, 57, 12], ⟨279, true, (100539/500000)⟩⟩]
def state21 : List Endpoint := [⟨279, true, (100539/500000)⟩, ⟨247, false, (182341/500000)⟩, ⟨237, false, (463633/1000000)⟩, ⟨79, true, (112721/500000)⟩, ⟨47, false, (142277/500000)⟩, ⟨37, false, (501949/1000000)⟩, ⟨457, true, (3481/31250)⟩, ⟨568, true, (132691/500000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def kept22 : List Endpoint := [⟨279, true, (100539/500000)⟩, ⟨247, false, (182341/500000)⟩, ⟨237, false, (463633/1000000)⟩, ⟨79, true, (112721/500000)⟩, ⟨47, false, (142277/500000)⟩, ⟨37, false, (501949/1000000)⟩, ⟨457, true, (3481/31250)⟩, ⟨568, true, (132691/500000)⟩, ⟨468, true, (251579/1000000)⟩, ⟨369, false, (211077/500000)⟩, ⟨269, false, (288737/1000000)⟩, ⟨567, true, (68083/500000)⟩, ⟨67, true, (82643/500000)⟩, ⟨278, true, (9611/25000)⟩, ⟨267, true, (22061/200000)⟩, ⟨247, true, (23993/100000)⟩, ⟨579, true, (33371/250000)⟩, ⟨368, true, (165107/1000000)⟩, ⟨346, true, (273361/1000000)⟩, ⟨69, false, (6123/15625)⟩, ⟨347, true, (278323/1000000)⟩, ⟨469, true, (12683/31250)⟩, ⟨369, true, (1373/4000)⟩, ⟨257, true, (17161/125000)⟩, ⟨256, true, (102591/1000000)⟩, ⟨367, true, (629/4000)⟩, ⟨789, true, (13507/100000)⟩, ⟨236, true, (118911/1000000)⟩, ⟨289, false, (43819/50000)⟩, ⟨249, false, (43819/50000)⟩, ⟨239, false, (375449/500000)⟩, ⟨235, false, (375449/500000)⟩, ⟨59, false, (328950016799/500000000000)⟩, ⟨34, false, (8236413231/10000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨349, true, (8981988353/31250000000)⟩, ⟨345, true, (62741/500000)⟩, ⟨268, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨45, true, (1763586769/10000000000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked22 : references state21 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 41, 45, 48, 49, 53, 67, 68, 69, 70, 72, 76, 77, 80, 81, 82, 83, 85, 86, 87, 89, 90, 91, 92, 94, 95] = some kept22 := by decide +kernel

def steps22 : List Step := [⟨.barycentric ⟨(3,9,6), 7, 4,9, false⟩, [9, 34, 37, 25, 38, 21], ⟨479, true, (19091/125000)⟩⟩, ⟨.polynomial 0, [13, 35], ⟨39, true, (47821/62500)⟩⟩, ⟨.polynomial 1, [16, 36], ⟨239, true, (142031/200000)⟩⟩, ⟨.polynomial 60, [48, 15, 28], ⟨37, true, (25971/62500)⟩⟩, ⟨.polynomial 61, [49, 46, 21], ⟨38, true, (351107/1000000)⟩⟩, ⟨.polynomial 88, [32, 46, 23], ⟨234, true, (60659/125000)⟩⟩, ⟨.polynomial 89, [33, 20, 31], ⟨237, true, (193233/500000)⟩⟩, ⟨.polynomial 89, [9, 34, 21], ⟨367, false, (234417/1000000)⟩⟩]
def state22 : List Endpoint := [⟨367, false, (234417/1000000)⟩, ⟨237, true, (193233/500000)⟩, ⟨234, true, (60659/125000)⟩, ⟨38, true, (351107/1000000)⟩, ⟨37, true, (25971/62500)⟩, ⟨239, true, (142031/200000)⟩, ⟨39, true, (47821/62500)⟩, ⟨479, true, (19091/125000)⟩] ++ kept22
theorem checked22 : replayWithCorners facts clauses kept22 steps22 = some state22 := by
  decide +kernel

def steps23 : List Step := [⟨.polynomial 62, [38, 8, 45], ⟨237, false, (22841/50000)⟩⟩, ⟨.polynomial 63, [50, 49, 17], ⟨248, true, (437579/1000000)⟩⟩, ⟨.polynomial 64, [25, 10, 9], ⟨249, true, (74217/125000)⟩⟩, ⟨.polynomial 65, [35, 51, 18], ⟨258, true, (460973/1000000)⟩⟩, ⟨.polynomial 66, [35, 12, 28], ⟨259, true, (9437/20000)⟩⟩, ⟨.polynomial 90, [26, 13, 39], ⟨289, true, (180147/250000)⟩⟩, ⟨.polynomial 91, [59, 17, 12, 26, 19], ⟨69, true, (293719/1000000)⟩⟩, ⟨.polynomial 92, [46, 16, 9, 38, 8], ⟨245, false, (107237/200000)⟩⟩]
def state23 : List Endpoint := [⟨245, false, (107237/200000)⟩, ⟨69, true, (293719/1000000)⟩, ⟨289, true, (180147/250000)⟩, ⟨259, true, (9437/20000)⟩, ⟨258, true, (460973/1000000)⟩, ⟨249, true, (74217/125000)⟩, ⟨248, true, (437579/1000000)⟩, ⟨237, false, (22841/50000)⟩] ++ state22
theorem checked23 : replayWithCorners facts clauses state22 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.polynomial 70, [43, 16, 13, 30, 7], ⟨269, true, (27977/125000)⟩⟩, ⟨.polynomial 93, [7, 52, 6, 53, 1], ⟨489, true, (178879/1000000)⟩⟩, ⟨.polynomial 71, [64, 40, 63, 1, 37], ⟨236, true, (134577/1000000)⟩⟩, ⟨.polynomial 94, [0, 53, 33, 41, 29], ⟨367, true, (43619/250000)⟩⟩, ⟨.polynomial 95, [16, 26, 63, 40, 24], ⟨357, true, (253629/1000000)⟩⟩, ⟨.polynomial 96, [0, 55, 58, 32, 13], ⟨579, true, (77321/500000)⟩⟩, ⟨.polynomial 17, [20, 56, 7, 59, 31], ⟨79, true, (14579/62500)⟩⟩, ⟨.polynomial 18, [20, 57, 6, 60, 32], ⟨279, true, (25719/125000)⟩⟩]
def state24 : List Endpoint := [⟨279, true, (25719/125000)⟩, ⟨79, true, (14579/62500)⟩, ⟨579, true, (77321/500000)⟩, ⟨357, true, (253629/1000000)⟩, ⟨367, true, (43619/250000)⟩, ⟨236, true, (134577/1000000)⟩, ⟨489, true, (178879/1000000)⟩, ⟨269, true, (27977/125000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def kept25 : List Endpoint := [⟨279, true, (25719/125000)⟩, ⟨79, true, (14579/62500)⟩, ⟨579, true, (77321/500000)⟩, ⟨367, true, (43619/250000)⟩, ⟨236, true, (134577/1000000)⟩, ⟨489, true, (178879/1000000)⟩, ⟨269, true, (27977/125000)⟩, ⟨289, true, (180147/250000)⟩, ⟨259, true, (9437/20000)⟩, ⟨258, true, (460973/1000000)⟩, ⟨38, true, (351107/1000000)⟩, ⟨39, true, (47821/62500)⟩, ⟨369, true, (1373/4000)⟩, ⟨289, false, (43819/50000)⟩, ⟨249, false, (43819/50000)⟩, ⟨239, false, (375449/500000)⟩, ⟨59, false, (328950016799/500000000000)⟩, ⟨34, false, (8236413231/10000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨345, true, (62741/500000)⟩, ⟨246, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨45, true, (1763586769/10000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked25 : references state24 [0, 1, 2, 4, 5, 6, 7, 10, 11, 12, 19, 22, 46, 52, 53, 54, 56, 57, 58, 59, 61, 63, 65, 67, 68, 70, 71] = some kept25 := by decide +kernel

def steps25 : List Step := [⟨.polynomial 21, [8, 5, 7, 19, 14], ⟨589, true, (172777/1000000)⟩⟩, ⟨.polynomial 97, [10, 12, 0, 27, 9, 11, 14], ⟨35, true, (76229/125000)⟩⟩, ⟨.polynomial 30, [23, 27, 26, 6, 0, 24, 19], ⟨256, true, (55921/500000)⟩⟩, ⟨.polynomial 98, [7, 18, 15], ⟨269, false, (273071/1000000)⟩⟩, ⟨.polynomial 48, [19, 4, 24], ⟨237, false, (226073/500000)⟩⟩, ⟨.polynomial 52, [8, 25, 23], ⟨369, true, (90119/250000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 2,6, false⟩, [22, 8, 7, 29, 31, 3, 12], ⟨267, true, (29543/250000)⟩⟩]
def state25 : List Endpoint := [⟨267, true, (29543/250000)⟩, ⟨369, true, (90119/250000)⟩, ⟨237, false, (226073/500000)⟩, ⟨269, false, (273071/1000000)⟩, ⟨256, true, (55921/500000)⟩, ⟨35, true, (76229/125000)⟩, ⟨589, true, (172777/1000000)⟩] ++ kept25
theorem checked25 : replayWithCorners facts clauses kept25 steps25 = some state25 := by
  decide +kernel

def zeroSources : List Endpoint := [⟨237, false, (226073/500000)⟩, ⟨367, true, (43619/250000)⟩, ⟨267, true, (29543/250000)⟩, ⟨236, true, (134577/1000000)⟩, ⟨269, false, (273071/1000000)⟩, ⟨369, true, (90119/250000)⟩, ⟨679, true, (93/1000)⟩]
def zeroTest : BaryTest := ⟨(2,3,7),6,6,9,true⟩
theorem zeroChecked : zeroTest.upperAt facts (scalarBox zeroSources) = some (-132858537/90429200000) := by decide +kernel

theorem excluded (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 1 5)
    (hbox : BoundsRpmppmpmm.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds true (Bracket.eval W (0,5,7)))
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAPR : OrientHolds true (Bracket.eval W (0,6,8)))
    (hBEP : OrientHolds false (Bracket.eval W (2,4,6)))
    (hBPR : OrientHolds false (Bracket.eval W (2,6,8)))
    (hCQS : OrientHolds false (Bracket.eval W (3,7,9))) : False := by
  have hs := signs_hold p hc hbox hEHQ hAFP hAFQ hACP hAEP hAPR hBEP hBPR hCQS
  have hx := p.domain.area_vars
  have hr := clauses_hold p hs
  have hb := seeds_hold p hbox hs
  have hstate0 := replayWithCorners_sound hs hx hr hb checked0
  have hstate1 := replayWithCorners_sound hs hx hr hstate0 checked1
  have hstate2 := replayWithCorners_sound hs hx hr hstate1 checked2
  have hstate3 := replayWithCorners_sound hs hx hr hstate2 checked3
  have hstate4 := replayWithCorners_sound hs hx hr hstate3 checked4
  have hstate5 := replayWithCorners_sound hs hx hr hstate4 checked5
  have hkept6 := retain_endpoints hstate5 retainChecked6
  have hstate6 := replayWithCorners_sound hs hx hr hkept6 checked6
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
  have hkept18 := retain_endpoints hstate17 retainChecked18
  have hstate18 := replayWithCorners_sound hs hx hr hkept18 checked18
  have hstate19 := replayWithCorners_sound hs hx hr hstate18 checked19
  have hstate20 := replayWithCorners_sound hs hx hr hstate19 checked20
  have hstate21 := replayWithCorners_sound hs hx hr hstate20 checked21
  have hkept22 := retain_endpoints hstate21 retainChecked22
  have hstate22 := replayWithCorners_sound hs hx hr hkept22 checked22
  have hstate23 := replayWithCorners_sound hs hx hr hstate22 checked23
  have hstate24 := replayWithCorners_sound hs hx hr hstate23 checked24
  have hkept25 := retain_endpoints hstate24 retainChecked25
  have hstate25 := replayWithCorners_sound hs hx hr hkept25 checked25
  have hzero : ∀ e ∈ zeroSources, e.Holds (areaVars W) := by
    simp only [zeroSources,List.forall_mem_cons]
    exact ⟨hstate25 (⟨237, false, (226073/500000)⟩) (by decide +kernel), hstate25 (⟨367, true, (43619/250000)⟩) (by decide +kernel), hstate25 (⟨267, true, (29543/250000)⟩) (by decide +kernel), hstate25 (⟨236, true, (134577/1000000)⟩) (by decide +kernel), hstate25 (⟨269, false, (273071/1000000)⟩) (by decide +kernel), hstate25 (⟨369, true, (90119/250000)⟩) (by decide +kernel), hstate25 (⟨679, true, (93/1000)⟩) (by decide +kernel), List.forall_mem_nil _⟩
  have hh := zeroTest.upperAt_sound hs (scalarBox_sound hx hzero) zeroChecked
  norm_num [zeroTest,BaryTest.target,sgArea,Bracket.eval,sarea_self₁₃] at hh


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
    (hBPR : OrientHolds false (Bracket.eval W (2,6,8)))
    (hCQS : OrientHolds false (Bracket.eval W (3,7,9))) : False := by
  have hbox := BoundsRpmppmpmm.bounds_hold p hc  hEHQ hAFP hAFQ hACP hAEP hAPR hBEP hBPR
  exact Stage0.excluded p hc hbox hEHQ hAFP hAFQ hACP hAEP hAPR hBEP hBPR hCQS

end Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.BC_FS.Rpmppmpmmm
