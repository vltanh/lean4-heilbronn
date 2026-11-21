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
public import Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.BCFSBoundsRpmmpmpppmp

/-! The scalar contradiction of the BC/FS route BoundsRpmmpmpppmpm. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.BC_FS.BoundsRpmmpmpppmpm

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

def facts : List SFact := [Bracket.fact (5,2,7) false, Bracket.fact (7,9,4) false, Bracket.fact (6,9,3) false, Bracket.fact (6,8,2) false, Bracket.fact (7,8,5) true, Bracket.fact (7,2,8) true, Bracket.fact (6,9,8) false, Bracket.fact (7,0,8) true, Bracket.fact (1,6,8) true, Bracket.fact (7,0,9) false, Bracket.fact (2,7,4) false, Bracket.fact (5,6,8) true, Bracket.fact (4,6,9) false, Bracket.fact (4,1,6) true, Bracket.fact (2,1,7) false, Bracket.fact (0,6,9) true, Bracket.fact (0,3,7) true, Bracket.fact (4,1,7) true, Bracket.fact (0,5,6) false, Bracket.fact (0,5,7) false, Bracket.fact (0,3,6) true, Bracket.fact (0,4,6) false, Bracket.fact (0,4,7) true, Bracket.fact (0,6,8) true, Bracket.fact (2,4,6) true, Bracket.fact (2,5,6) false, Bracket.fact (3,7,9) true, Bracket.fact (1,7,8) false] ++ base

theorem signs_hold (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 1 5)
    (hbox : BoundsRpmmpmpppmp.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds false (Bracket.eval W (0,5,7)))
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAEQ : OrientHolds true (Bracket.eval W (0,4,7)))
    (hAPR : OrientHolds true (Bracket.eval W (0,6,8)))
    (hBEP : OrientHolds true (Bracket.eval W (2,4,6)))
    (hBFP : OrientHolds false (Bracket.eval W (2,5,6)))
    (hCQS : OrientHolds true (Bracket.eval W (3,7,9)))
    (hHQR : OrientHolds false (Bracket.eval W (1,7,8))) : AllHold (SFact.Holds W) facts := by
  have hP := p.lower_in_radial_octagon
  have hQ := p.upper_in_radial_octagon
  let tb0 := Bracket.fact (4,1,7) true :: Bracket.fact (0,5,6) false :: Bracket.fact (0,5,7) false :: Bracket.fact (0,3,6) true :: Bracket.fact (0,4,6) false :: Bracket.fact (0,4,7) true :: Bracket.fact (0,6,8) true :: Bracket.fact (2,4,6) true :: Bracket.fact (2,5,6) false :: Bracket.fact (3,7,9) true :: Bracket.fact (1,7,8) false :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) true hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) false hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,7) false hAFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,3,6) true hACP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,6) false hAEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,7) true hAEQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,8) true hAPR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,4,6) true hBEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,5,6) false hBFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,7,9) true hCQS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (1,7,8) false hHQR, base_holds p hc⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  have hf0 : SFact.Holds W (Bracket.fact (0,3,7) true) := by
    apply Bracket.fact_intro (0,3,7) true
    have hl := p.domain.abs_clearance (a := 0) (b := 3) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmpppmp.Stage1.terminalBox 0 3 7 false
            [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((-5586351389/200000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmpppmp.Stage1.terminalBox 0 6 9 false
            [(-1,[6, 13]), (1,[0, 6]), (1,[7, 12]), (-1,[0, 12])] ((-3206084613/1000000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmpppmp.Stage1.terminalBox 2 1 7 true
            [(-1,[1, 9]), (-1,[5, 8]), (1,[1, 5])] ((1054150663/1000000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmpppmp.Stage1.terminalBox 4 1 6 false
            [(1,[7]), (1,[5, 6]), (-1,[5]), (-1,[3, 6])] ((-619251369/25000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmpppmp.Stage1.terminalBox 4 6 9 true
            [(1,[6, 13]), (-1,[3, 6]), (-1,[13]), (-1,[7, 12]), (1,[7]), (1,[3, 12])] ((-88742223191/1000000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmpppmp.Stage1.terminalBox 5 6 8 false
            [(-1,[6, 11]), (1,[6]), (1,[4, 11]), (1,[7, 10]), (-1,[4, 7]), (-1,[10])] ((490860670077/11000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb6 := (Bracket.fact (5,6,8) true) :: tb5
  have ht6 : AllHold (SFact.Holds W) tb6 :=
    List.forall_mem_cons.mpr ⟨hf5,ht5⟩
  let tb14 := (Bracket.fact (6,8,2) false) :: (Bracket.fact (7,8,5) true) :: (Bracket.fact (7,2,8) true) :: (Bracket.fact (6,9,8) false) :: (Bracket.fact (7,0,8) true) :: (Bracket.fact (1,6,8) true) :: (Bracket.fact (7,0,9) false) :: (Bracket.fact (2,7,4) false) :: tb6
  have ht14 : AllHold (SFact.Holds W) tb14 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨4, .hull 5, .central true, .hull 4, false, false⟩, ⟨6, .central true, .hull 2, .hull 3, false, false⟩, ⟨3, .central false, .hull 4, .hull 5, false, true⟩, ⟨3, .hull 5, .central true, .hull 4, false, true⟩, ⟨3, .central false, .hull 3, .hull 5, false, false⟩, ⟨3, .hull 6, .central true, .hull 4, false, true⟩, ⟨5, .hull 6, .central true, .hull 5, false, true⟩, ⟨1, .central false, .hull 2, .hull 3, false, false⟩]) ht6 (by rfl)
  let tb16 := (Bracket.fact (7,9,4) false) :: (Bracket.fact (6,9,3) false) :: tb14
  have ht16 : AllHold (SFact.Holds W) tb16 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨2, .central false, .hull 4, .hull 5, false, false⟩, ⟨4, .central true, .hull 2, .hull 3, false, false⟩]) ht14 (by rfl)
  have hf16 : SFact.Holds W (Bracket.fact (5,2,7) false) := by
    have hp : InTriangle (W 6) (W 5) (W 2) (W 4) := ⟨Bracket.read_sound (b := (5,2,6)) (sg := true) ht16 (by decide), Bracket.read_sound (b := (2,4,6)) (sg := true) ht16 (by decide), Bracket.read_sound (b := (4,5,6)) (sg := true) ht16 (by decide)⟩
    have hout : ¬ InTriangle (W 7) (W 5) (W 2) (W 4) := by
      intro hq
      have hc := p.two_triangle_cost (i := 5) (j := 1) (k := 4) (by decide) (by decide) (by decide) hp hq
      have hcap := p.long_triangle_caps.2.1
      rw [← sarea_cycle (V 5) (V 1) (V 4)] at hc
      exact (hcap.trans (by norm_num : (69/100:ℝ) < 347/500)).not_ge hc
    have h := negative_of_triangle_outside hout
      (p.actual_noncollinear 5 2 7 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (2,4,7)) (sg := true) ht16 (by decide)) (Bracket.read_sound (b := (4,5,7)) (sg := true) ht16 (by decide))
    apply Bracket.fact_intro (5,2,7) false
    exact h
  let tb17 := (Bracket.fact (5,2,7) false) :: tb16
  have ht17 : AllHold (SFact.Holds W) tb17 :=
    List.forall_mem_cons.mpr ⟨hf16,ht16⟩
  exact ht17

def seeds : List Endpoint := [⟨158, false, (402681402763/500000000000)⟩, ⟨148, false, (18388366509/25000000000)⟩, ⟨145, false, (27783932133/50000000000)⟩, ⟨359, false, (93721/125000)⟩, ⟨135, false, (873443/1000000)⟩, ⟨349, false, (824890843073/1000000000000)⟩, ⟨134, false, (218657500691/250000000000)⟩, ⟨128, false, (369080190727/440000000000)⟩, ⟨259, false, (93721/125000)⟩, ⟨125, false, (412758834831/500000000000)⟩, ⟨249, false, (35053/40000)⟩, ⟨124, false, (17513131939/20000000000)⟩, ⟨245, false, (69/100)⟩, ⟨239, false, (93721/125000)⟩, ⟨123, false, (82096690649/125000000000)⟩, ⟨235, false, (93721/125000)⟩, ⟨15, false, (328387491267/500000000000)⟩, ⟨14, false, (375969/500000)⟩, ⟨45, false, (69/100)⟩, ⟨38, false, (622580463591/1100000000000)⟩, ⟨13, false, (328387491267/500000000000)⟩, ⟨35, false, (873443/1000000)⟩, ⟨34, false, (826147003859/1000000000000)⟩, ⟨28, false, (118068114733/220000000000)⟩, ⟨25, false, (34006983627/50000000000)⟩, ⟨24, false, (136349009617/200000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨156, true, (279/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨148, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨456, true, (24498018161/250000000000)⟩, ⟨145, true, (31322996063/250000000000)⟩, ⟨379, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (125758143351/250000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (22216067867/50000000000)⟩, ⟨345, true, (126557/1000000)⟩, ⟨278, true, (279/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨259, true, (279/1000)⟩, ⟨258, true, (279/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨125, true, (1068441407/3125000000)⟩, ⟨249, true, (347/500)⟩, ⟨248, true, (93/1000)⟩, ⟨247, true, (279/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨239, true, (279/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (279/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨56, true, (279/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨14, true, (279/1000)⟩, ⟨39, true, (279/1000)⟩, ⟨38, true, (279/1000)⟩, ⟨37, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨35, true, (347/500)⟩, ⟨28, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : MixedPlacement a h b c e f X) (hbox : BoundsRpmmpmpppmp.Stage1.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (5,1,8) true (402681402763/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmpppmp.Stage1.terminalBox 5 1 8 true
              [(-1,[4, 11]), (-1,[5, 10]), (1,[4, 5]), (1,[10])] ((402681402763/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,1,8) true (18388366509/25000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmpppmp.Stage1.terminalBox 4 1 8 true
              [(-1,[11]), (-1,[5, 10]), (1,[5]), (1,[3, 10])] ((18388366509/25000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,5,1) true (27783932133/50000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmpppmp.Stage1.terminalBox 4 5 1 true
              [(1,[4, 5]), (-1,[3, 4]), (-1,[5]), (1,[])] ((27783932133/50000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,9) true (93721/125000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmpppmp.Stage1.terminalBox 3 5 9 true
              [(1,[4, 13]), (-1,[2, 13]), (-1,[12]), (1,[2])] ((93721/125000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,1) true (873443/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmpppmp.Stage1.terminalBox 3 5 1 true
              [(1,[4, 5]), (-1,[2, 5]), (1,[2])] ((873443/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,9) true (824890843073/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmpppmp.Stage1.terminalBox 3 4 9 true
              [(1,[13]), (-1,[2, 13]), (-1,[3, 12]), (1,[2, 3])] ((824890843073/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,1) true (218657500691/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmpppmp.Stage1.terminalBox 3 4 1 true
              [(1,[5]), (-1,[2, 5]), (1,[2, 3])] ((218657500691/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,1,8) false (369080190727/440000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmpppmp.Stage1.terminalBox 2 1 8 false
              [(1,[1, 11]), (1,[5, 10]), (-1,[1, 5])] ((369080190727/440000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,9) true (93721/125000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmpppmp.Stage1.terminalBox 2 5 9 true
              [(1,[4, 13]), (-1,[1, 13]), (-1,[12]), (1,[1])] ((93721/125000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,1) true (412758834831/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmpppmp.Stage1.terminalBox 2 5 1 true
              [(1,[4, 5]), (-1,[1, 5]), (1,[1])] ((412758834831/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,9) true (35053/40000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmpppmp.Stage1.terminalBox 2 4 9 true
              [(1,[13]), (-1,[1, 13]), (-1,[3, 12]), (1,[1, 3])] ((35053/40000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,1) true (17513131939/20000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmpppmp.Stage1.terminalBox 2 4 1 true
              [(1,[5]), (-1,[1, 5]), (1,[1, 3])] ((17513131939/20000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,5) true (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cap_seed hs (2,3,9) true (93721/125000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmpppmp.Stage1.terminalBox 2 3 9 true
              [(1,[2, 13]), (-1,[1, 13])] ((93721/125000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,1) true (82096690649/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmpppmp.Stage1.terminalBox 2 3 1 true
              [(1,[2, 5]), (-1,[1, 5])] ((82096690649/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,5) true (93721/125000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmpppmp.Stage1.terminalBox 2 3 5 true
              [(1,[2]), (-1,[1])] ((93721/125000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,1) true (328387491267/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmpppmp.Stage1.terminalBox 0 5 1 true
              [(1,[4, 5]), (-1,[0, 4])] ((328387491267/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,1) true (375969/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmpppmp.Stage1.terminalBox 0 4 1 true
              [(1,[5]), (-1,[0])] ((375969/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,5) true (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cap_seed hs (0,3,8) true (622580463591/1100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmpppmp.Stage1.terminalBox 0 3 8 true
              [(1,[2, 11]), (-1,[0, 2]), (1,[0, 10])] ((622580463591/1100000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,1) true (328387491267/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmpppmp.Stage1.terminalBox 0 3 1 true
              [(1,[2, 5]), (-1,[0, 2])] ((328387491267/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,5) true (873443/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmpppmp.Stage1.terminalBox 0 3 5 true
              [(1,[2]), (-1,[0, 2]), (1,[0, 4])] ((873443/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,4) true (826147003859/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmpppmp.Stage1.terminalBox 0 3 4 true
              [(1,[2, 3]), (-1,[0, 2]), (1,[0])] ((826147003859/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,8) true (118068114733/220000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmpppmp.Stage1.terminalBox 0 2 8 true
              [(1,[1, 11]), (-1,[0, 1]), (1,[0, 10])] ((118068114733/220000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,5) true (34006983627/50000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmpppmp.Stage1.terminalBox 0 2 5 true
              [(1,[1]), (-1,[0, 1]), (1,[0, 4])] ((34006983627/50000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,4) true (136349009617/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmpppmp.Stage1.terminalBox 0 2 4 true
              [(1,[1, 3]), (-1,[0, 1]), (1,[0])] ((136349009617/200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cost_seed p.domain hs (6,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,6) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (4,5,6) true (24498018161/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmpppmp.Stage1.terminalBox 4 5 6 false
              [(-1,[4, 7]), (1,[3, 4]), (1,[7]), (1,[6]), (-1,[]), (-1,[3, 6])] ((-24498018161/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (4,5,1) true (31322996063/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmpppmp.Stage1.terminalBox 4 5 1 false
              [(-1,[4, 5]), (1,[3, 4]), (1,[5]), (-1,[])] ((-31322996063/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,5,1) true (125758143351/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmpppmp.Stage1.terminalBox 3 5 1 false
              [(-1,[4, 5]), (1,[2, 5]), (-1,[2])] ((-125758143351/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,4,1) true (22216067867/50000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmpppmp.Stage1.terminalBox 3 4 1 false
              [(-1,[5]), (1,[2, 5]), (-1,[2, 3])] ((-22216067867/50000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,4,5) true (126557/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmpppmp.Stage1.terminalBox 3 4 5 false
              [(-1,[]), (1,[2]), (1,[3, 4]), (-1,[2, 3])] ((-126557/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,7,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,5,1) true (1068441407/3125000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmpppmp.Stage1.terminalBox 2 5 1 false
              [(-1,[4, 5]), (1,[1, 5]), (-1,[1])] ((-1068441407/3125000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,4,9) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,1) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,1) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,6) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,8) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,1) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,5) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,8) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def rel : Relation := Relation.fan (0,3,5) 6
def clause : Clause := [[(1,[35]), (-1,[36]), (-1,[356]), (-1,[56])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C0

namespace C1
def rel : Relation := Relation.fan (2,4,5) 6
def clause : Clause := [[(1,[245]), (-1,[246]), (-1,[456]), (-1,[256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.fan (2,4,1) 7
def clause : Clause := [[(1,[124]), (-1,[247]), (-1,[147]), (-1,[127])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.fan (2,4,9) 6
def clause : Clause := [[(1,[249]), (-1,[246]), (-1,[469]), (-1,[269])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨2,3,4,1,8⟩
def clause : Clause := [[(1,[234, 128]), (-1,[123, 248]), (-1,[238, 124])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨2,4,5,1,6⟩
def clause : Clause := [[(1,[245, 126]), (-1,[124, 256]), (-1,[246, 125])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨2,4,5,6,9⟩
def clause : Clause := [[(1,[245, 269]), (-1,[246, 259]), (-1,[249, 256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨3,0,4,5,8⟩
def clause : Clause := [[(1,[34, 358]), (-1,[35, 348]), (-1,[38, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨3,0,5,1,6⟩
def clause : Clause := [[(-1,[35, 136]), (1,[13, 356]), (-1,[36, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨3,0,5,1,8⟩
def clause : Clause := [[(1,[35, 138]), (-1,[13, 358]), (-1,[38, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨4,2,3,1,7⟩
def clause : Clause := [[(-1,[234, 147]), (1,[124, 347]), (-1,[247, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.plucker ⟨4,2,3,1,8⟩
def clause : Clause := [[(-1,[234, 148]), (-1,[124, 348]), (1,[248, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.plucker ⟨1,0,2,4,9⟩
def clause : Clause := [[(-1,[12, 149]), (1,[14, 129]), (-1,[19, 124])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.plucker ⟨1,0,3,5,9⟩
def clause : Clause := [[(-1,[13, 159]), (1,[15, 139]), (-1,[19, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.plucker ⟨6,0,3,5,1⟩
def clause : Clause := [[(-1,[36, 156]), (-1,[56, 136]), (1,[16, 356])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.plucker ⟨7,2,4,1,8⟩
def clause : Clause := [[(-1,[247, 178]), (1,[127, 478]), (-1,[278, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.plucker ⟨9,2,4,5,1⟩
def clause : Clause := [[(-1,[249, 159]), (1,[259, 149]), (-1,[129, 459])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.six 0 6 2 4 1 8
def clause : Clause := [[(-1,[124, 68]), (-1,[148, 26]), (1,[128, 46]), (-1,[248, 16])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.six 2 4 3 1 7 9
def clause : Clause := [[(1,[137, 249]), (-1,[179, 234]), (-1,[379, 124]), (-1,[139, 247])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.six 2 5 0 3 1 6
def clause : Clause := [[(-1,[13, 256]), (-1,[136, 25]), (1,[16, 235]), (-1,[36, 125])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.six 3 1 2 4 5 6
def clause : Clause := [[(-1,[245, 136]), (1,[456, 123]), (-1,[256, 134]), (-1,[246, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.six 3 1 2 4 6 7
def clause : Clause := [[(-1,[246, 137]), (1,[467, 123]), (-1,[267, 134]), (-1,[247, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.six 3 1 2 5 6 8
def clause : Clause := [[(-1,[256, 138]), (1,[568, 123]), (-1,[268, 135]), (-1,[258, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.six 3 6 2 4 1 8
def clause : Clause := [[(-1,[124, 368]), (-1,[148, 236]), (1,[128, 346]), (-1,[248, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.six 3 6 2 4 1 9
def clause : Clause := [[(1,[124, 369]), (-1,[149, 236]), (-1,[129, 346]), (-1,[249, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.six 3 7 2 4 1 9
def clause : Clause := [[(-1,[124, 379]), (-1,[149, 237]), (-1,[129, 347]), (1,[249, 137])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.six 3 9 0 2 5 7
def clause : Clause := [[(-1,[25, 379]), (-1,[257, 39]), (-1,[57, 239]), (1,[27, 359])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.six 4 1 2 3 7 9
def clause : Clause := [[(-1,[237, 149]), (-1,[379, 124]), (1,[279, 134]), (-1,[239, 147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.six 4 1 2 5 7 8
def clause : Clause := [[(-1,[257, 148]), (1,[578, 124]), (-1,[278, 145]), (-1,[258, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.six 6 9 2 4 1 7
def clause : Clause := [[(-1,[124, 679]), (-1,[147, 269]), (1,[127, 469]), (-1,[247, 169])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.affine (0,2,4,6)
def clause : Clause := [[(1,[24]), (-1,[46]), (-1,[26]), (-1,[246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.affine (0,3,1,6)
def clause : Clause := [[(1,[13]), (-1,[16]), (-1,[36]), (-1,[136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.affine (2,3,5,6)
def clause : Clause := [[(1,[235]), (-1,[256]), (-1,[236]), (-1,[356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.affine (2,3,1,6)
def clause : Clause := [[(1,[123]), (-1,[126]), (-1,[236]), (-1,[136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.affine (2,4,5,6)
def clause : Clause := [[(1,[245]), (-1,[256]), (-1,[246]), (-1,[456])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.affine (2,4,6,7)
def clause : Clause := [[(-1,[246]), (-1,[267]), (1,[247]), (-1,[467])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.affine (2,5,6,8)
def clause : Clause := [[(-1,[256]), (-1,[268]), (1,[258]), (-1,[568])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.affine (4,1,7,8)
def clause : Clause := [[(-1,[147]), (-1,[478]), (1,[148]), (-1,[178])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C37

namespace C38
def rel : Relation := Relation.affine (5,1,7,8)
def clause : Clause := [[(-1,[157]), (-1,[578]), (1,[158]), (-1,[178])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C38

namespace C39
def rel : Relation := Relation.supportPent (2,3,8,4,5) true
def clause : Clause := [(rel.index facts true).getD []]
end C39

namespace C40
def terms : SignedPoly := earSupportTerms (0,5,4,8,3) false (20164/15625)
def clause : Clause := [(terms.index facts).getD []]
end C40

namespace C41
def terms : SignedPoly := [((-10137/20000),[]), (1,[(0,3,5)]), (1,[(3,6,7)]), (1,[(5,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C41

namespace C42
def terms : SignedPoly := [((-10137/20000),[]), (1,[(4,1,2)]), (-1,[(1,6,7)]), (-1,[(2,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C42

namespace C43
def terms : SignedPoly := [((-10137/20000),[]), (1,[(4,9,2)]), (-1,[(9,6,7)]), (-1,[(2,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C43

namespace C44
def rel : Relation := Relation.fan (0,3,1) 6
def clause : Clause := [[(1,[13]), (-1,[36]), (-1,[136]), (-1,[16])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C44

namespace C45
def rel : Relation := Relation.fan (0,3,8) 6
def clause : Clause := [[(1,[38]), (-1,[36]), (-1,[368]), (-1,[68])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C45

namespace C46
def rel : Relation := Relation.fan (0,4,1) 7
def clause : Clause := [[(1,[14]), (-1,[47]), (-1,[147]), (-1,[17])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C46

namespace C47
def rel : Relation := Relation.fan (0,5,6) 7
def clause : Clause := [[(1,[56]), (-1,[57]), (-1,[567]), (-1,[67])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C47

namespace C48
def rel : Relation := Relation.fan (2,3,7) 6
def clause : Clause := [[(1,[237]), (-1,[236]), (-1,[367]), (-1,[267])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C48

namespace C49
def rel : Relation := Relation.fan (2,4,7) 6
def clause : Clause := [[(1,[247]), (-1,[246]), (-1,[467]), (-1,[267])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C49

namespace C50
def rel : Relation := Relation.fan (2,5,1) 7
def clause : Clause := [[(1,[125]), (-1,[257]), (-1,[157]), (-1,[127])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C50

namespace C51
def rel : Relation := Relation.fan (2,5,8) 6
def clause : Clause := [[(1,[258]), (-1,[256]), (-1,[568]), (-1,[268])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C51

namespace C52
def rel : Relation := Relation.fan (2,5,9) 7
def clause : Clause := [[(1,[259]), (-1,[257]), (-1,[579]), (-1,[279])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C52

namespace C53
def rel : Relation := Relation.fan (2,7,8) 6
def clause : Clause := [[(1,[278]), (-1,[267]), (-1,[678]), (-1,[268])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C53

namespace C54
def rel : Relation := Relation.fan (4,1,8) 7
def clause : Clause := [[(1,[148]), (-1,[147]), (-1,[178]), (-1,[478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C54

namespace C55
def rel : Relation := Relation.fan (5,6,9) 7
def clause : Clause := [[(1,[569]), (-1,[567]), (-1,[679]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C55

namespace C56
def rel : Relation := Relation.plucker ⟨4,2,1,7,8⟩
def clause : Clause := [[(1,[124, 478]), (-1,[247, 148]), (-1,[248, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C56

namespace C57
def rel : Relation := Relation.six 4 1 2 6 7 9
def clause : Clause := [[(-1,[267, 149]), (-1,[679, 124]), (1,[279, 146]), (-1,[269, 147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C57

namespace C58
def rel : Relation := Relation.six 1 7 2 4 5 9
def clause : Clause := [[(-1,[245, 179]), (-1,[459, 127]), (-1,[259, 147]), (1,[249, 157])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C58

namespace C59
def rel : Relation := Relation.affine (0,3,4,6)
def clause : Clause := [[(1,[34]), (-1,[46]), (-1,[36]), (-1,[346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C59

namespace C60
def rel : Relation := Relation.affine (2,5,1,7)
def clause : Clause := [[(1,[125]), (-1,[127]), (-1,[257]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C60

namespace C61
def rel : Relation := Relation.supportPent (2,3,8,4,7) true
def clause : Clause := [(rel.index facts true).getD []]
end C61

namespace C62
def rel : Relation := Relation.fan (2,3,1) 6
def clause : Clause := [[(1,[123]), (-1,[236]), (-1,[136]), (-1,[126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C62

namespace C63
def rel : Relation := Relation.plucker ⟨2,4,1,6,7⟩
def clause : Clause := [[(-1,[124, 267]), (-1,[246, 127]), (1,[247, 126])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C63

namespace C64
def rel : Relation := Relation.six 1 7 0 3 4 8
def clause : Clause := [[(-1,[34, 178]), (-1,[348, 17]), (1,[48, 137]), (-1,[38, 147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C64

namespace C65
def rel : Relation := Relation.affine (2,4,1,7)
def clause : Clause := [[(1,[124]), (-1,[127]), (-1,[247]), (-1,[147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C65

namespace C66
def rel : Relation := Relation.plucker ⟨5,0,2,3,7⟩
def clause : Clause := [[(1,[25, 357]), (-1,[35, 257]), (-1,[57, 235])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C66

namespace C67
def rel : Relation := Relation.affine (2,5,7,9)
def clause : Clause := [[(-1,[257]), (-1,[279]), (1,[259]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C67

namespace C68
def rel : Relation := Relation.plucker ⟨4,2,1,7,9⟩
def clause : Clause := [[(1,[124, 479]), (-1,[247, 149]), (-1,[249, 147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C68

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause, C63.clause, C64.clause, C65.clause, C66.clause, C67.clause, C68.clause]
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
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel true (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel true (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel true (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel false (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel false (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel false (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel false (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel false (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel false (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel true (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel false (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel false (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel true (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel false (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel true (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel false (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel true (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel false (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel false (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel true (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel true (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel false (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel true (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel true (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel true (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel true (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel true (by decide) (by decide +kernel)),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel true (by decide) (by decide +kernel)),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel false (by decide) (by decide +kernel)),
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel true (by decide) (by decide +kernel)),
    (by rw [← C37.index_eq]; exact equation_clause hs C37.rel false (by decide) (by decide +kernel)),
    (by rw [← C38.index_eq]; exact equation_clause hs C38.rel false (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (2,3,8,4,5) true (by decide +kernel) (by decide +kernel),
    ear_support_clause hs 0 5 4 8 3 false (66/125) (38/125) (38/125) (20164/15625) (by decide +kernel) (by norm_num)
      (square_floor hs (0,5,4) false (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (0,5,4) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (5,4,8) false (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (5,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (4,8,3) false (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (4,8,3) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]))) (by decide +kernel),
    signed_clause hs C41.terms (by
      have hS := p.triangle_spread (i := 0) (j := 2) (k := 5) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 0) (b := 3) (c := 5) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 0) (b := 3) (c := 5) (x := 7) hs (by decide +kernel)) (Or.inl ⟨Bracket.read_sound (b := (6,7,0)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,3)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,5)) (sg := false) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 3)|+|sarea (W 6) (W 7) (W 5)| ≤ sarea (W 0) (W 3) (W 5) at hS
      have hb : sarea (W 6) (W 7) (W 3) < 0 := Bracket.read_sound (b := (6,7,3)) (sg := false) hs (by decide +kernel)
      have hc : sarea (W 6) (W 7) (W 5) < 0 := Bracket.read_sound (b := (6,7,5)) (sg := false) hs (by decide +kernel)
      rw [abs_of_neg hb,abs_of_neg hc] at hS
      norm_num [C41.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 3) (W 6) (W 7),sarea_cycle (W 5) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    signed_clause hs C42.terms (by
      have hS := p.triangle_spread (i := 4) (j := 7) (k := 1) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 4) (b := 1) (c := 2) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 4) (b := 1) (c := 2) (x := 7) hs (by decide +kernel)) (Or.inr ⟨Bracket.read_sound (b := (6,7,4)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,1)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,2)) (sg := true) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 1)|+|sarea (W 6) (W 7) (W 2)| ≤ sarea (W 4) (W 1) (W 2) at hS
      have hb : 0 < sarea (W 6) (W 7) (W 1) := Bracket.read_sound (b := (6,7,1)) (sg := true) hs (by decide +kernel)
      have hc : 0 < sarea (W 6) (W 7) (W 2) := Bracket.read_sound (b := (6,7,2)) (sg := true) hs (by decide +kernel)
      rw [abs_of_pos hb,abs_of_pos hc] at hS
      norm_num [C42.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 1) (W 6) (W 7),sarea_cycle (W 2) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    signed_clause hs C43.terms (by
      have hS := p.triangle_spread (i := 4) (j := 6) (k := 1) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 4) (b := 9) (c := 2) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 4) (b := 9) (c := 2) (x := 7) hs (by decide +kernel)) (Or.inr ⟨Bracket.read_sound (b := (6,7,4)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,9)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,2)) (sg := true) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 9)|+|sarea (W 6) (W 7) (W 2)| ≤ sarea (W 4) (W 9) (W 2) at hS
      have hb : 0 < sarea (W 6) (W 7) (W 9) := Bracket.read_sound (b := (6,7,9)) (sg := true) hs (by decide +kernel)
      have hc : 0 < sarea (W 6) (W 7) (W 2) := Bracket.read_sound (b := (6,7,2)) (sg := true) hs (by decide +kernel)
      rw [abs_of_pos hb,abs_of_pos hc] at hS
      norm_num [C43.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 9) (W 6) (W 7),sarea_cycle (W 2) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    (by rw [← C44.index_eq]; exact equation_clause hs C44.rel true (by decide) (by decide +kernel)),
    (by rw [← C45.index_eq]; exact equation_clause hs C45.rel true (by decide) (by decide +kernel)),
    (by rw [← C46.index_eq]; exact equation_clause hs C46.rel true (by decide) (by decide +kernel)),
    (by rw [← C47.index_eq]; exact equation_clause hs C47.rel false (by decide) (by decide +kernel)),
    (by rw [← C48.index_eq]; exact equation_clause hs C48.rel true (by decide) (by decide +kernel)),
    (by rw [← C49.index_eq]; exact equation_clause hs C49.rel true (by decide) (by decide +kernel)),
    (by rw [← C50.index_eq]; exact equation_clause hs C50.rel true (by decide) (by decide +kernel)),
    (by rw [← C51.index_eq]; exact equation_clause hs C51.rel false (by decide) (by decide +kernel)),
    (by rw [← C52.index_eq]; exact equation_clause hs C52.rel true (by decide) (by decide +kernel)),
    (by rw [← C53.index_eq]; exact equation_clause hs C53.rel false (by decide) (by decide +kernel)),
    (by rw [← C54.index_eq]; exact equation_clause hs C54.rel true (by decide) (by decide +kernel)),
    (by rw [← C55.index_eq]; exact equation_clause hs C55.rel false (by decide) (by decide +kernel)),
    (by rw [← C56.index_eq]; exact equation_clause hs C56.rel false (by decide) (by decide +kernel)),
    (by rw [← C57.index_eq]; exact equation_clause hs C57.rel true (by decide) (by decide +kernel)),
    (by rw [← C58.index_eq]; exact equation_clause hs C58.rel false (by decide) (by decide +kernel)),
    (by rw [← C59.index_eq]; exact equation_clause hs C59.rel true (by decide) (by decide +kernel)),
    (by rw [← C60.index_eq]; exact equation_clause hs C60.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (2,3,8,4,7) true (by decide +kernel) (by decide +kernel),
    (by rw [← C62.index_eq]; exact equation_clause hs C62.rel true (by decide) (by decide +kernel)),
    (by rw [← C63.index_eq]; exact equation_clause hs C63.rel false (by decide) (by decide +kernel)),
    (by rw [← C64.index_eq]; exact equation_clause hs C64.rel true (by decide) (by decide +kernel)),
    (by rw [← C65.index_eq]; exact equation_clause hs C65.rel true (by decide) (by decide +kernel)),
    (by rw [← C66.index_eq]; exact equation_clause hs C66.rel false (by decide) (by decide +kernel)),
    (by rw [← C67.index_eq]; exact equation_clause hs C67.rel false (by decide) (by decide +kernel)),
    (by rw [← C68.index_eq]; exact equation_clause hs C68.rel true (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [21, 78, 72], ⟨356, false, (501443/1000000)⟩⟩, ⟨.polynomial 1, [62, 57, 41], ⟨245, true, (35499/125000)⟩⟩, ⟨.polynomial 2, [13, 62, 39], ⟨127, false, (503657/1000000)⟩⟩, ⟨.polynomial 3, [13, 64, 53], ⟨469, false, (27613/40000)⟩⟩, ⟨.polynomial 4, [71, 63, 68, 66, 11], ⟨234, true, (26969/250000)⟩⟩, ⟨.polynomial 5, [67, 61, 66, 62, 17], ⟨126, true, (139621/1000000)⟩⟩, ⟨.polynomial 6, [67, 59, 64, 62, 18], ⟨269, true, (131143/1000000)⟩⟩, ⟨.polynomial 7, [87, 53, 83, 55, 29], ⟨358, true, (120863/1000000)⟩⟩]
def state0 : List Endpoint := [⟨358, true, (120863/1000000)⟩, ⟨269, true, (131143/1000000)⟩, ⟨126, true, (139621/1000000)⟩, ⟨234, true, (26969/250000)⟩, ⟨469, false, (27613/40000)⟩, ⟨127, false, (503657/1000000)⟩, ⟨245, true, (35499/125000)⟩, ⟨356, false, (501443/1000000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [88, 52, 86, 53, 28], ⟨356, true, (169501/1000000)⟩⟩, ⟨.polynomial 9, [88, 1, 85, 54, 30], ⟨138, true, (24911/125000)⟩⟩, ⟨.polynomial 10, [5, 47, 70, 57, 21], ⟨347, true, (6121/40000)⟩⟩, ⟨.polynomial 11, [6, 47, 73, 57, 17], ⟨248, true, (21641/200000)⟩⟩, ⟨.polynomial 12, [95, 47, 82, 74, 29], ⟨129, true, (12167/125000)⟩⟩, ⟨.polynomial 13, [92, 45, 83, 58, 29], ⟨139, true, (6921/62500)⟩⟩, ⟨.polynomial 14, [92, 48, 86, 58, 13], ⟨16, true, (103489/1000000)⟩⟩, ⟨.polynomial 15, [75, 43, 64, 52, 12], ⟨478, true, (51517/500000)⟩⟩]
def state1 : List Endpoint := [⟨478, true, (51517/500000)⟩, ⟨16, true, (103489/1000000)⟩, ⟨139, true, (6921/62500)⟩, ⟨129, true, (12167/125000)⟩, ⟨248, true, (21641/200000)⟩, ⟨347, true, (6121/40000)⟩, ⟨138, true, (24911/125000)⟩, ⟨356, true, (169501/1000000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 16, [74, 48, 3, 54, 24], ⟨149, true, (24539/250000)⟩⟩, ⟨.polynomial 17, [79, 85, 53, 99, 5, 2, 24], ⟨46, true, (60613/500000)⟩⟩, ⟨.polynomial 18, [45, 13, 60, 80, 4, 78, 28], ⟨137, true, (60177/500000)⟩⟩, ⟨.polynomial 19, [98, 75, 63, 103, 97, 76, 34], ⟨16, true, (55811/500000)⟩⟩, ⟨.polynomial 20, [18, 64, 76, 67, 81, 65, 34], ⟨456, true, (4359/25000)⟩⟩, ⟨.polynomial 21, [82, 2, 73, 68, 81, 65, 35], ⟨467, true, (23893/200000)⟩⟩, ⟨.polynomial 22, [78, 12, 73, 67, 76, 66, 36], ⟨568, true, (34739/250000)⟩⟩, ⟨.polynomial 23, [85, 66, 59, 89, 11, 67, 30], ⟨346, true, (119873/1000000)⟩⟩]
def state2 : List Endpoint := [⟨346, true, (119873/1000000)⟩, ⟨568, true, (34739/250000)⟩, ⟨467, true, (23893/200000)⟩, ⟨456, true, (4359/25000)⟩, ⟨16, true, (55811/500000)⟩, ⟨137, true, (60177/500000)⟩, ⟨46, true, (60613/500000)⟩, ⟨149, true, (24539/250000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 24, [7, 90, 11, 0, 82, 68, 35], ⟨369, true, (6091/62500)⟩⟩, ⟨.polynomial 25, [87, 67, 8, 90, 12, 14, 35], ⟨137, true, (60949/500000)⟩⟩, ⟨.polynomial 26, [110, 68, 81, 101, 97, 89, 29], ⟨27, true, (5191/50000)⟩⟩, ⟨.polynomial 27, [92, 10, 69, 89, 90, 64, 33], ⟨279, true, (13477/100000)⟩⟩, ⟨.polynomial 28, [83, 64, 77, 69, 82, 65, 39], ⟨578, true, (99183/1000000)⟩⟩, ⟨.polynomial 29, [91, 55, 66, 22, 89, 58, 25], ⟨127, true, (148749/1000000)⟩⟩, ⟨.polynomial 30, [112, 12, 91], ⟨24, true, (153613/500000)⟩⟩, ⟨.polynomial 31, [109, 11, 75], ⟨13, true, (148811/500000)⟩⟩]
def state3 : List Endpoint := [⟨13, true, (148811/500000)⟩, ⟨24, true, (153613/500000)⟩, ⟨127, true, (148749/1000000)⟩, ⟨578, true, (99183/1000000)⟩, ⟨279, true, (13477/100000)⟩, ⟨27, true, (5191/50000)⟩, ⟨137, true, (60949/500000)⟩, ⟨369, true, (6091/62500)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def kept4 : List Endpoint := [⟨13, true, (148811/500000)⟩, ⟨24, true, (153613/500000)⟩, ⟨127, true, (148749/1000000)⟩, ⟨578, true, (99183/1000000)⟩, ⟨279, true, (13477/100000)⟩, ⟨27, true, (5191/50000)⟩, ⟨137, true, (60949/500000)⟩, ⟨369, true, (6091/62500)⟩, ⟨568, true, (34739/250000)⟩, ⟨467, true, (23893/200000)⟩, ⟨456, true, (4359/25000)⟩, ⟨46, true, (60613/500000)⟩, ⟨149, true, (24539/250000)⟩, ⟨478, true, (51517/500000)⟩, ⟨139, true, (6921/62500)⟩, ⟨129, true, (12167/125000)⟩, ⟨248, true, (21641/200000)⟩, ⟨356, true, (169501/1000000)⟩, ⟨358, true, (120863/1000000)⟩, ⟨269, true, (131143/1000000)⟩, ⟨126, true, (139621/1000000)⟩, ⟨158, false, (402681402763/500000000000)⟩, ⟨148, false, (18388366509/25000000000)⟩, ⟨145, false, (27783932133/50000000000)⟩, ⟨135, false, (873443/1000000)⟩, ⟨349, false, (824890843073/1000000000000)⟩, ⟨134, false, (218657500691/250000000000)⟩, ⟨128, false, (369080190727/440000000000)⟩, ⟨259, false, (93721/125000)⟩, ⟨125, false, (412758834831/500000000000)⟩, ⟨249, false, (35053/40000)⟩, ⟨124, false, (17513131939/20000000000)⟩, ⟨245, false, (69/100)⟩, ⟨239, false, (93721/125000)⟩, ⟨123, false, (82096690649/125000000000)⟩, ⟨15, false, (328387491267/500000000000)⟩, ⟨14, false, (375969/500000)⟩, ⟨45, false, (69/100)⟩, ⟨38, false, (622580463591/1100000000000)⟩, ⟨13, false, (328387491267/500000000000)⟩, ⟨35, false, (873443/1000000)⟩, ⟨34, false, (826147003859/1000000000000)⟩, ⟨28, false, (118068114733/220000000000)⟩, ⟨25, false, (34006983627/50000000000)⟩, ⟨24, false, (136349009617/200000000000)⟩, ⟨178, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31322996063/250000000000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (125758143351/250000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (22216067867/50000000000)⟩, ⟨345, true, (126557/1000000)⟩, ⟨278, true, (279/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨56, true, (279/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨14, true, (279/1000)⟩, ⟨38, true, (279/1000)⟩, ⟨37, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨28, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked4 : references state3 [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 14, 15, 16, 18, 19, 20, 23, 24, 25, 26, 32, 33, 34, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 60, 62, 63, 64, 65, 69, 70, 71, 73, 74, 76, 77, 78, 79, 80, 81, 83, 84, 87, 88, 90, 93, 94, 96, 98, 100, 101, 102, 103, 104, 105, 106, 108, 109, 110, 112, 113, 114, 115, 117] = some kept4 := by decide +kernel

def steps4 : List Step := [⟨.polynomial 32, [69, 64, 17], ⟨235, true, (355501/1000000)⟩⟩, ⟨.polynomial 33, [70, 21, 56], ⟨123, true, (325621/1000000)⟩⟩, ⟨.polynomial 34, [68, 66, 12], ⟨245, true, (9009/25000)⟩⟩, ⟨.polynomial 35, [69, 65, 12], ⟨247, true, (61093/200000)⟩⟩, ⟨.polynomial 36, [68, 65, 12], ⟨258, true, (81239/250000)⟩⟩, ⟨.polynomial 37, [55, 18, 50], ⟨148, true, (144517/500000)⟩⟩, ⟨.polynomial 38, [55, 9, 51], ⟨158, true, (285183/1000000)⟩⟩, ⟨.polynomial 39, [6, 39], ⟨234, true, (2893/25000)⟩⟩]
def state4 : List Endpoint := [⟨234, true, (2893/25000)⟩, ⟨158, true, (285183/1000000)⟩, ⟨148, true, (144517/500000)⟩, ⟨258, true, (81239/250000)⟩, ⟨247, true, (61093/200000)⟩, ⟨245, true, (9009/25000)⟩, ⟨123, true, (325621/1000000)⟩, ⟨235, true, (355501/1000000)⟩] ++ kept4
theorem checked4 : replayWithCorners facts clauses kept4 steps4 = some state4 := by
  decide +kernel

def steps5 : List Step := [⟨.barycentric ⟨(0,2,4), 6, 0,5, false⟩, [52, 74, 19, 90, 51, 45], ⟨56, false, (594121/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 3,8, false⟩, [53, 75, 20, 91, 86, 77, 66], ⟨368, true, (118373/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 3,5, false⟩, [53, 73, 83, 15, 90, 9], ⟨357, true, (28701/200000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,1, false⟩, [53, 72, 81, 93, 87, 78, 5], ⟨146, true, (176327/500000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [54, 73, 82, 94, 87, 8, 25], ⟨467, true, (32889/250000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [53, 30, 87, 92, 85, 27, 61], ⟨169, true, (19733/200000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [54, 3, 87, 92, 86, 28, 62], ⟨179, true, (11861/125000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 3,8, false⟩, [6, 62, 86, 88, 92, 33, 5], ⟨378, true, (71953/500000)⟩⟩]
def state5 : List Endpoint := [⟨378, true, (71953/500000)⟩, ⟨179, true, (11861/125000)⟩, ⟨169, true, (19733/200000)⟩, ⟨467, true, (32889/250000)⟩, ⟨146, true, (176327/500000)⟩, ⟨357, true, (28701/200000)⟩, ⟨368, true, (118373/1000000)⟩, ⟨56, false, (594121/1000000)⟩] ++ state4
theorem checked5 : replayWithCorners facts clauses state4 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.barycentric ⟨(2,3,1), 6, 5,8, true⟩, [50, 71, 36, 85, 11, 34, 9], ⟨568, true, (17303/100000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,8, true⟩, [51, 72, 37, 86, 77, 1, 62], ⟨678, true, (130159/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,9, false⟩, [52, 73, 38, 87, 22, 72, 3], ⟨679, true, (49591/500000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 6, 0,1, true⟩, [52, 26, 38, 88, 102, 19, 91], ⟨16, true, (12879/100000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 4,1, true⟩, [52, 30, 84, 86, 51, 73], ⟨146, false, (622723/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 4,9, true⟩, [53, 31, 85, 87, 51, 72], ⟨469, false, (156891/250000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 5,1, true⟩, [54, 32, 86, 88, 51, 45], ⟨156, false, (677883/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,4, false⟩, [54, 73, 25, 19, 15, 81], ⟨347, true, (167287/1000000)⟩⟩]
def state6 : List Endpoint := [⟨347, true, (167287/1000000)⟩, ⟨156, false, (677883/1000000)⟩, ⟨469, false, (156891/250000)⟩, ⟨146, false, (622723/1000000)⟩, ⟨16, true, (12879/100000)⟩, ⟨679, true, (49591/500000)⟩, ⟨678, true, (130159/1000000)⟩, ⟨568, true, (17303/100000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.barycentric ⟨(2,4,1), 7, 4,9, false⟩, [55, 74, 26, 20, 89, 36], ⟨479, true, (107947/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 0,1, true⟩, [50, 0, 79, 1, 25, 101, 97], ⟨17, true, (140747/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 1,6, false⟩, [51, 1, 80, 2, 81, 14, 12], ⟨167, true, (61711/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 4,8, true⟩, [51, 76, 33, 16, 84, 79, 21], ⟨478, true, (15651/125000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [7, 1, 15, 78, 79, 76, 74], ⟨579, true, (60389/500000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 0,2, false⟩, [51, 74, 1, 79, 30, 112, 110], ⟨27, true, (35901/250000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 2,1, true⟩, [8, 11, 5, 17, 97, 50, 45], ⟨127, true, (198907/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 0,3, false⟩, [52, 76, 34, 80, 111, 31, 108], ⟨37, true, (65843/200000)⟩⟩]
def state7 : List Endpoint := [⟨37, true, (65843/200000)⟩, ⟨127, true, (198907/1000000)⟩, ⟨27, true, (35901/250000)⟩, ⟨579, true, (60389/500000)⟩, ⟨478, true, (15651/125000)⟩, ⟨167, true, (61711/500000)⟩, ⟨17, true, (140747/1000000)⟩, ⟨479, true, (107947/1000000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def kept8 : List Endpoint := [⟨37, true, (65843/200000)⟩, ⟨127, true, (198907/1000000)⟩, ⟨27, true, (35901/250000)⟩, ⟨579, true, (60389/500000)⟩, ⟨478, true, (15651/125000)⟩, ⟨167, true, (61711/500000)⟩, ⟨17, true, (140747/1000000)⟩, ⟨156, false, (677883/1000000)⟩, ⟨469, false, (156891/250000)⟩, ⟨146, false, (622723/1000000)⟩, ⟨16, true, (12879/100000)⟩, ⟨679, true, (49591/500000)⟩, ⟨678, true, (130159/1000000)⟩, ⟨568, true, (17303/100000)⟩, ⟨179, true, (11861/125000)⟩, ⟨467, true, (32889/250000)⟩, ⟨368, true, (118373/1000000)⟩, ⟨245, true, (9009/25000)⟩, ⟨123, true, (325621/1000000)⟩, ⟨578, true, (99183/1000000)⟩, ⟨279, true, (13477/100000)⟩, ⟨149, true, (24539/250000)⟩, ⟨248, true, (21641/200000)⟩, ⟨356, true, (169501/1000000)⟩, ⟨158, false, (402681402763/500000000000)⟩, ⟨148, false, (18388366509/25000000000)⟩, ⟨135, false, (873443/1000000)⟩, ⟨349, false, (824890843073/1000000000000)⟩, ⟨134, false, (218657500691/250000000000)⟩, ⟨128, false, (369080190727/440000000000)⟩, ⟨259, false, (93721/125000)⟩, ⟨249, false, (35053/40000)⟩, ⟨124, false, (17513131939/20000000000)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (82096690649/125000000000)⟩, ⟨15, false, (328387491267/500000000000)⟩, ⟨14, false, (375969/500000)⟩, ⟨45, false, (69/100)⟩, ⟨38, false, (622580463591/1100000000000)⟩, ⟨13, false, (328387491267/500000000000)⟩, ⟨35, false, (873443/1000000)⟩, ⟨34, false, (826147003859/1000000000000)⟩, ⟨28, false, (118068114733/220000000000)⟩, ⟨25, false, (34006983627/50000000000)⟩, ⟨24, false, (136349009617/200000000000)⟩, ⟨178, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31322996063/250000000000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (125758143351/250000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (22216067867/50000000000)⟩, ⟨345, true, (126557/1000000)⟩, ⟨268, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨56, true, (279/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨28, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked8 : references state7 [0, 1, 2, 3, 4, 5, 6, 9, 10, 11, 12, 13, 14, 15, 17, 19, 22, 29, 30, 35, 36, 44, 48, 49, 53, 54, 56, 57, 58, 59, 60, 62, 63, 64, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 93, 94, 95, 96, 98, 100, 101, 102, 104, 105, 106, 107, 111, 112, 113, 114, 115, 116] = some kept8 := by decide +kernel

def steps8 : List Step := [⟨.barycentric ⟨(5,1,8), 7, 0,6, false⟩, [24, 45, 19, 48, 69, 10, 66], ⟨67, true, (59443/500000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 3,6, true⟩, [25, 46, 20, 49, 24, 55, 17], ⟨367, true, (104763/1000000)⟩⟩, ⟨.polynomial 40, [74, 40], ⟨58, true, (389627/1000000)⟩⟩, ⟨.polynomial 41, [1, 49], ⟨35, true, (704613/1000000)⟩⟩, ⟨.polynomial 42, [64, 9], ⟨124, true, (90409/125000)⟩⟩, ⟨.polynomial 43, [65, 16], ⟨249, true, (87379/125000)⟩⟩, ⟨.polynomial 44, [77, 16, 60], ⟨13, true, (31479/100000)⟩⟩, ⟨.polynomial 45, [78, 73, 23], ⟨38, true, (304373/1000000)⟩⟩]
def state8 : List Endpoint := [⟨38, true, (304373/1000000)⟩, ⟨13, true, (31479/100000)⟩, ⟨249, true, (87379/125000)⟩, ⟨124, true, (90409/125000)⟩, ⟨35, true, (704613/1000000)⟩, ⟨58, true, (389627/1000000)⟩, ⟨367, true, (104763/1000000)⟩, ⟨67, true, (59443/500000)⟩] ++ kept8
theorem checked8 : replayWithCorners facts clauses kept8 steps8 = some state8 := by
  decide +kernel

def steps9 : List Step := [⟨.polynomial 46, [78, 14, 57], ⟨14, true, (326747/1000000)⟩⟩, ⟨.polynomial 47, [77, 8, 55], ⟨56, true, (152443/500000)⟩⟩, ⟨.polynomial 48, [75, 70, 8], ⟨237, true, (290763/1000000)⟩⟩, ⟨.polynomial 2, [43, 12, 60], ⟨247, false, (467/800)⟩⟩, ⟨.polynomial 49, [75, 72, 27], ⟨247, true, (79389/250000)⟩⟩, ⟨.polynomial 50, [74, 14, 61], ⟨125, true, (384907/1000000)⟩⟩, ⟨.polynomial 51, [76, 73, 27], ⟨258, true, (35903/100000)⟩⟩, ⟨.polynomial 52, [76, 35, 18], ⟨259, true, (87137/250000)⟩⟩]
def state9 : List Endpoint := [⟨259, true, (87137/250000)⟩, ⟨258, true, (35903/100000)⟩, ⟨125, true, (384907/1000000)⟩, ⟨247, true, (79389/250000)⟩, ⟨247, false, (467/800)⟩, ⟨237, true, (290763/1000000)⟩, ⟨56, true, (152443/500000)⟩, ⟨14, true, (326747/1000000)⟩] ++ state8
theorem checked9 : replayWithCorners facts clauses state8 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.polynomial 53, [76, 75, 28], ⟨278, true, (316159/1000000)⟩⟩, ⟨.polynomial 54, [66, 21, 62], ⟨148, true, (38901/125000)⟩⟩, ⟨.polynomial 55, [64, 21, 29], ⟨569, true, (978/3125)⟩⟩, ⟨.polynomial 4, [37, 41, 83, 14, 48], ⟨234, true, (122193/1000000)⟩⟩, ⟨.polynomial 5, [15, 82, 83, 6, 53], ⟨126, true, (149363/1000000)⟩⟩, ⟨.polynomial 6, [84, 5, 15, 83, 54], ⟨269, true, (28239/200000)⟩⟩, ⟨.polynomial 7, [18, 78, 14, 80, 63], ⟨358, true, (25189/200000)⟩⟩, ⟨.polynomial 8, [19, 77, 94, 78, 62], ⟨356, true, (171003/1000000)⟩⟩]
def state10 : List Endpoint := [⟨356, true, (171003/1000000)⟩, ⟨358, true, (25189/200000)⟩, ⟨269, true, (28239/200000)⟩, ⟨126, true, (149363/1000000)⟩, ⟨234, true, (122193/1000000)⟩, ⟨569, true, (978/3125)⟩, ⟨148, true, (38901/125000)⟩, ⟨278, true, (316159/1000000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.polynomial 11, [4, 6, 19, 80, 52], ⟨248, true, (1881/15625)⟩⟩, ⟨.polynomial 56, [12, 7, 0, 74, 57], ⟨478, true, (31411/250000)⟩⟩, ⟨.polynomial 12, [101, 47, 93, 21, 62], ⟨129, true, (50797/500000)⟩⟩, ⟨.polynomial 13, [20, 74, 94, 82, 62], ⟨139, true, (28951/250000)⟩⟩, ⟨.polynomial 16, [22, 75, 1, 78, 58], ⟨149, true, (24827/250000)⟩⟩, ⟨.polynomial 17, [24, 95, 11, 103, 4, 39, 58], ⟨46, true, (16647/125000)⟩⟩, ⟨.polynomial 18, [44, 10, 83, 25, 2, 17, 61], ⟨137, true, (8247/62500)⟩⟩, ⟨.polynomial 20, [48, 85, 93, 88, 94, 86, 65], ⟨456, true, (92587/500000)⟩⟩]
def state11 : List Endpoint := [⟨456, true, (92587/500000)⟩, ⟨137, true, (8247/62500)⟩, ⟨46, true, (16647/125000)⟩, ⟨149, true, (24827/250000)⟩, ⟨139, true, (28951/250000)⟩, ⟨129, true, (50797/500000)⟩, ⟨478, true, (31411/250000)⟩, ⟨248, true, (1881/15625)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.polynomial 23, [27, 48, 14, 97, 7, 86, 61], ⟨346, true, (149917/1000000)⟩⟩, ⟨.polynomial 28, [94, 15, 16, 85, 18, 82, 65], ⟨578, true, (5821/50000)⟩⟩, ⟨.polynomial 57, [94, 5, 45, 29, 12, 83, 43], ⟨279, true, (75557/500000)⟩⟩, ⟨.polynomial 58, [52, 49, 85, 36, 19, 84, 66], ⟨157, true, (48559/500000)⟩⟩, ⟨.polynomial 30, [110, 6, 99], ⟨24, true, (39897/125000)⟩⟩, ⟨.polynomial 59, [108, 7, 4], ⟨34, true, (376093/1000000)⟩⟩, ⟨.polynomial 32, [103, 100, 14], ⟨235, true, (357003/1000000)⟩⟩, ⟨.polynomial 33, [104, 18, 93], ⟨123, true, (335363/1000000)⟩⟩]
def state12 : List Endpoint := [⟨123, true, (335363/1000000)⟩, ⟨235, true, (357003/1000000)⟩, ⟨34, true, (376093/1000000)⟩, ⟨24, true, (39897/125000)⟩, ⟨157, true, (48559/500000)⟩, ⟨279, true, (75557/500000)⟩, ⟨578, true, (5821/50000)⟩, ⟨346, true, (149917/1000000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.polynomial 34, [103, 102, 8], ⟨245, true, (185587/500000)⟩⟩, ⟨.polynomial 60, [102, 42, 5], ⟨125, true, (15561/40000)⟩⟩, ⟨.polynomial 37, [91, 16, 87], ⟨148, true, (77911/250000)⟩⟩, ⟨.polynomial 38, [7, 9, 88], ⟨158, true, (153269/500000)⟩⟩, ⟨.polynomial 61, [33, 32], ⟨234, true, (62423/500000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 0,5, false⟩, [89, 108, 15, 119, 88, 82], ⟨56, false, (148487/250000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 3,8, false⟩, [90, 109, 16, 120, 38, 110, 102], ⟨368, true, (60917/500000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 3,5, false⟩, [90, 108, 115, 49, 43, 8], ⟨357, true, (145161/1000000)⟩⟩]
def state13 : List Endpoint := [⟨357, true, (145161/1000000)⟩, ⟨368, true, (60917/500000)⟩, ⟨56, false, (148487/250000)⟩, ⟨234, true, (62423/500000)⟩, ⟨158, true, (153269/500000)⟩, ⟨148, true, (77911/250000)⟩, ⟨125, true, (15561/40000)⟩, ⟨245, true, (185587/500000)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def steps14 : List Step := [⟨.barycentric ⟨(0,2,8), 6, 4,1, false⟩, [90, 107, 114, 122, 39, 43, 5], ⟨146, true, (48199/125000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [91, 108, 115, 123, 119, 36, 23], ⟨467, true, (13757/100000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [90, 26, 40, 121, 117, 22, 97], ⟨169, true, (631/6250)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [91, 3, 119, 51, 118, 23, 98], ⟨179, true, (23857/250000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 5,8, true⟩, [91, 106, 62, 123, 49, 29, 8], ⟨568, true, (94427/500000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 3,8, false⟩, [7, 99, 52, 121, 45, 30, 6], ⟨378, true, (75619/500000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,8, true⟩, [88, 108, 33, 119, 37, 0, 99], ⟨678, true, (34461/250000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,9, false⟩, [89, 109, 34, 120, 20, 108, 3], ⟨679, true, (25393/250000)⟩⟩]
def state14 : List Endpoint := [⟨679, true, (25393/250000)⟩, ⟨678, true, (34461/250000)⟩, ⟨378, true, (75619/500000)⟩, ⟨568, true, (94427/500000)⟩, ⟨179, true, (23857/250000)⟩, ⟨169, true, (631/6250)⟩, ⟨467, true, (13757/100000)⟩, ⟨146, true, (48199/125000)⟩] ++ state13
theorem checked14 : replayWithCorners facts clauses state13 steps14 = some state14 := by
  decide +kernel

def kept15 : List Endpoint := [⟨679, true, (25393/250000)⟩, ⟨678, true, (34461/250000)⟩, ⟨568, true, (94427/500000)⟩, ⟨179, true, (23857/250000)⟩, ⟨169, true, (631/6250)⟩, ⟨467, true, (13757/100000)⟩, ⟨146, true, (48199/125000)⟩, ⟨357, true, (145161/1000000)⟩, ⟨368, true, (60917/500000)⟩, ⟨234, true, (62423/500000)⟩, ⟨148, true, (77911/250000)⟩, ⟨125, true, (15561/40000)⟩, ⟨245, true, (185587/500000)⟩, ⟨123, true, (335363/1000000)⟩, ⟨34, true, (376093/1000000)⟩, ⟨24, true, (39897/125000)⟩, ⟨157, true, (48559/500000)⟩, ⟨279, true, (75557/500000)⟩, ⟨578, true, (5821/50000)⟩, ⟨456, true, (92587/500000)⟩, ⟨137, true, (8247/62500)⟩, ⟨149, true, (24827/250000)⟩, ⟨129, true, (50797/500000)⟩, ⟨248, true, (1881/15625)⟩, ⟨356, true, (171003/1000000)⟩, ⟨569, true, (978/3125)⟩, ⟨247, true, (79389/250000)⟩, ⟨247, false, (467/800)⟩, ⟨56, true, (152443/500000)⟩, ⟨14, true, (326747/1000000)⟩, ⟨38, true, (304373/1000000)⟩, ⟨13, true, (31479/100000)⟩, ⟨249, true, (87379/125000)⟩, ⟨124, true, (90409/125000)⟩, ⟨35, true, (704613/1000000)⟩, ⟨127, true, (198907/1000000)⟩, ⟨17, true, (140747/1000000)⟩, ⟨156, false, (677883/1000000)⟩, ⟨469, false, (156891/250000)⟩, ⟨146, false, (622723/1000000)⟩, ⟨158, false, (402681402763/500000000000)⟩, ⟨148, false, (18388366509/25000000000)⟩, ⟨135, false, (873443/1000000)⟩, ⟨349, false, (824890843073/1000000000000)⟩, ⟨134, false, (218657500691/250000000000)⟩, ⟨128, false, (369080190727/440000000000)⟩, ⟨259, false, (93721/125000)⟩, ⟨249, false, (35053/40000)⟩, ⟨124, false, (17513131939/20000000000)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (82096690649/125000000000)⟩, ⟨15, false, (328387491267/500000000000)⟩, ⟨14, false, (375969/500000)⟩, ⟨45, false, (69/100)⟩, ⟨38, false, (622580463591/1100000000000)⟩, ⟨13, false, (328387491267/500000000000)⟩, ⟨35, false, (873443/1000000)⟩, ⟨34, false, (826147003859/1000000000000)⟩, ⟨28, false, (118068114733/220000000000)⟩, ⟨25, false, (34006983627/50000000000)⟩, ⟨24, false, (136349009617/200000000000)⟩, ⟨178, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31322996063/250000000000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (125758143351/250000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (22216067867/50000000000)⟩, ⟨345, true, (126557/1000000)⟩, ⟨268, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨28, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked15 : references state14 [0, 1, 3, 4, 5, 6, 7, 8, 9, 11, 13, 14, 15, 16, 18, 19, 20, 21, 22, 24, 25, 27, 29, 31, 32, 37, 43, 44, 46, 47, 48, 49, 50, 51, 52, 57, 62, 63, 64, 65, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 126, 127, 129, 130, 131, 132] = some kept15 := by decide +kernel

def steps15 : List Step := [⟨.barycentric ⟨(2,4,5), 6, 2,1, true⟩, [49, 19, 77, 78, 33, 11], ⟨126, true, (74959/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,4, false⟩, [49, 65, 36, 27, 10, 73], ⟨347, true, (21799/125000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,1, false⟩, [50, 66, 37, 28, 15, 46], ⟨137, false, (214469/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 4,9, false⟩, [51, 67, 38, 29, 35, 24], ⟨479, true, (22051/200000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 0,1, true⟩, [31, 9, 79, 82, 92, 33, 40], ⟨16, true, (68923/500000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 0,1, true⟩, [48, 1, 73, 3, 36, 34, 87], ⟨17, true, (148997/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 1,6, false⟩, [49, 2, 74, 4, 75, 12, 10], ⟨167, true, (12767/100000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 4,8, true⟩, [49, 23, 27, 14, 78, 73, 17], ⟨478, true, (129337/1000000)⟩⟩]
def state15 : List Endpoint := [⟨478, true, (129337/1000000)⟩, ⟨167, true, (12767/100000)⟩, ⟨17, true, (148997/1000000)⟩, ⟨16, true, (68923/500000)⟩, ⟨479, true, (22051/200000)⟩, ⟨137, false, (214469/500000)⟩, ⟨347, true, (21799/125000)⟩, ⟨126, true, (74959/500000)⟩] ++ kept15
theorem checked15 : replayWithCorners facts clauses kept15 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [47, 1, 13, 72, 73, 71, 33], ⟨579, true, (125849/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 0,2, false⟩, [50, 70, 1, 73, 24, 97, 95], ⟨27, true, (72557/500000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 2,1, true⟩, [48, 10, 6, 15, 43, 9, 32], ⟨127, true, (210703/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 0,3, false⟩, [51, 72, 29, 27, 45, 42, 41], ⟨37, true, (11003/31250)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 0,6, false⟩, [52, 73, 30, 28, 40, 7, 93], ⟨67, true, (2479/20000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 3,6, true⟩, [53, 74, 31, 29, 37, 82, 21], ⟨367, true, (26371/250000)⟩⟩, ⟨.polynomial 40, [48, 68], ⟨58, true, (79117/200000)⟩⟩, ⟨.polynomial 41, [1, 77], ⟨35, true, (352667/500000)⟩⟩]
def state16 : List Endpoint := [⟨35, true, (352667/500000)⟩, ⟨58, true, (79117/200000)⟩, ⟨367, true, (26371/250000)⟩, ⟨67, true, (2479/20000)⟩, ⟨37, true, (11003/31250)⟩, ⟨127, true, (210703/1000000)⟩, ⟨27, true, (72557/500000)⟩, ⟨579, true, (125849/1000000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.polynomial 42, [91, 9], ⟨124, true, (4547/6250)⟩⟩, ⟨.polynomial 43, [92, 17], ⟨249, true, (350711/500000)⟩⟩, ⟨.polynomial 44, [103, 13, 87], ⟨13, true, (161923/500000)⟩⟩, ⟨.polynomial 45, [104, 100, 27], ⟨38, true, (153917/500000)⟩⟩, ⟨.polynomial 46, [104, 14, 84], ⟨14, true, (334997/1000000)⟩⟩, ⟨.polynomial 47, [104, 8, 83], ⟨56, true, (6199/20000)⟩⟩, ⟨.polynomial 62, [102, 21, 91], ⟨123, true, (167959/500000)⟩⟩, ⟨.polynomial 2, [71, 12, 87], ⟨247, false, (285977/500000)⟩⟩]
def state17 : List Endpoint := [⟨247, false, (285977/500000)⟩, ⟨123, true, (167959/500000)⟩, ⟨56, true, (6199/20000)⟩, ⟨14, true, (334997/1000000)⟩, ⟨38, true, (153917/500000)⟩, ⟨13, true, (161923/500000)⟩, ⟨249, true, (350711/500000)⟩, ⟨124, true, (4547/6250)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def kept18 : List Endpoint := [⟨247, false, (285977/500000)⟩, ⟨123, true, (167959/500000)⟩, ⟨56, true, (6199/20000)⟩, ⟨14, true, (334997/1000000)⟩, ⟨38, true, (153917/500000)⟩, ⟨13, true, (161923/500000)⟩, ⟨249, true, (350711/500000)⟩, ⟨124, true, (4547/6250)⟩, ⟨35, true, (352667/500000)⟩, ⟨58, true, (79117/200000)⟩, ⟨67, true, (2479/20000)⟩, ⟨37, true, (11003/31250)⟩, ⟨127, true, (210703/1000000)⟩, ⟨27, true, (72557/500000)⟩, ⟨579, true, (125849/1000000)⟩, ⟨478, true, (129337/1000000)⟩, ⟨17, true, (148997/1000000)⟩, ⟨16, true, (68923/500000)⟩, ⟨137, false, (214469/500000)⟩, ⟨679, true, (25393/250000)⟩, ⟨678, true, (34461/250000)⟩, ⟨568, true, (94427/500000)⟩, ⟨179, true, (23857/250000)⟩, ⟨467, true, (13757/100000)⟩, ⟨245, true, (185587/500000)⟩, ⟨34, true, (376093/1000000)⟩, ⟨279, true, (75557/500000)⟩, ⟨149, true, (24827/250000)⟩, ⟨248, true, (1881/15625)⟩, ⟨156, false, (677883/1000000)⟩, ⟨469, false, (156891/250000)⟩, ⟨146, false, (622723/1000000)⟩, ⟨158, false, (402681402763/500000000000)⟩, ⟨148, false, (18388366509/25000000000)⟩, ⟨135, false, (873443/1000000)⟩, ⟨349, false, (824890843073/1000000000000)⟩, ⟨134, false, (218657500691/250000000000)⟩, ⟨128, false, (369080190727/440000000000)⟩, ⟨259, false, (93721/125000)⟩, ⟨249, false, (35053/40000)⟩, ⟨124, false, (17513131939/20000000000)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (82096690649/125000000000)⟩, ⟨15, false, (328387491267/500000000000)⟩, ⟨14, false, (375969/500000)⟩, ⟨45, false, (69/100)⟩, ⟨38, false, (622580463591/1100000000000)⟩, ⟨13, false, (328387491267/500000000000)⟩, ⟨35, false, (873443/1000000)⟩, ⟨34, false, (826147003859/1000000000000)⟩, ⟨28, false, (118068114733/220000000000)⟩, ⟨25, false, (34006983627/50000000000)⟩, ⟨24, false, (136349009617/200000000000)⟩, ⟨178, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31322996063/250000000000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (125758143351/250000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (22216067867/50000000000)⟩, ⟨345, true, (126557/1000000)⟩, ⟨268, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨28, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked18 : references state17 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 14, 15, 16, 18, 19, 21, 24, 25, 26, 27, 29, 36, 38, 41, 45, 47, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113] = some kept18 := by decide +kernel

def steps18 : List Step := [⟨.polynomial 49, [70, 67, 23], ⟨247, true, (32357/100000)⟩⟩, ⟨.polynomial 51, [70, 67, 22], ⟨258, true, (187427/500000)⟩⟩, ⟨.polynomial 52, [70, 28, 16], ⟨259, true, (369963/1000000)⟩⟩, ⟨.polynomial 53, [70, 69, 23], ⟨278, true, (80961/250000)⟩⟩, ⟨.polynomial 54, [60, 19, 57], ⟨148, true, (315337/1000000)⟩⟩, ⟨.polynomial 55, [59, 19, 24], ⟨569, true, (320421/1000000)⟩⟩, ⟨.polynomial 4, [7, 34, 77, 13, 43], ⟨234, true, (128869/1000000)⟩⟩, ⟨.polynomial 6, [77, 4, 13, 76, 48], ⟨269, true, (36101/250000)⟩⟩]
def state18 : List Endpoint := [⟨269, true, (36101/250000)⟩, ⟨234, true, (128869/1000000)⟩, ⟨569, true, (320421/1000000)⟩, ⟨148, true, (315337/1000000)⟩, ⟨278, true, (80961/250000)⟩, ⟨259, true, (369963/1000000)⟩, ⟨258, true, (187427/500000)⟩, ⟨247, true, (32357/100000)⟩] ++ kept18
theorem checked18 : replayWithCorners facts clauses kept18 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.polynomial 63, [15, 75, 78, 20, 8], ⟨126, true, (30511/200000)⟩⟩, ⟨.polynomial 7, [17, 72, 13, 74, 58], ⟨358, true, (31639/250000)⟩⟩, ⟨.polynomial 8, [18, 71, 87, 72, 57], ⟨356, true, (34221/200000)⟩⟩, ⟨.polynomial 10, [4, 67, 10, 75, 51], ⟨347, true, (17787/100000)⟩⟩, ⟨.polynomial 11, [5, 7, 19, 75, 48], ⟨248, true, (123819/1000000)⟩⟩, ⟨.polynomial 56, [12, 8, 0, 69, 53], ⟨478, true, (16209/125000)⟩⟩, ⟨.polynomial 12, [94, 41, 88, 21, 58], ⟨129, true, (51131/500000)⟩⟩, ⟨.polynomial 13, [20, 70, 89, 77, 58], ⟨139, true, (58543/500000)⟩⟩]
def state19 : List Endpoint := [⟨139, true, (58543/500000)⟩, ⟨129, true, (51131/500000)⟩, ⟨478, true, (16209/125000)⟩, ⟨248, true, (123819/1000000)⟩, ⟨347, true, (17787/100000)⟩, ⟨356, true, (34221/200000)⟩, ⟨358, true, (31639/250000)⟩, ⟨126, true, (30511/200000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.polynomial 16, [22, 71, 1, 73, 54], ⟨149, true, (99687/1000000)⟩⟩, ⟨.polynomial 17, [24, 90, 12, 96, 4, 34, 54], ⟨46, true, (135969/1000000)⟩⟩, ⟨.polynomial 18, [40, 11, 78, 25, 2, 17, 57], ⟨137, true, (134473/1000000)⟩⟩, ⟨.polynomial 20, [43, 80, 88, 83, 89, 81, 61], ⟨456, true, (37341/200000)⟩⟩, ⟨.polynomial 28, [88, 15, 16, 79, 18, 76, 60], ⟨578, true, (119639/1000000)⟩⟩, ⟨.polynomial 57, [88, 4, 40, 28, 13, 77, 52], ⟨279, true, (77559/500000)⟩⟩, ⟨.polynomial 64, [47, 75, 85, 38, 26, 78, 40], ⟨48, true, (18059/100000)⟩⟩, ⟨.polynomial 58, [47, 45, 80, 35, 20, 79, 62], ⟨157, true, (51021/500000)⟩⟩]
def state20 : List Endpoint := [⟨157, true, (51021/500000)⟩, ⟨48, true, (18059/100000)⟩, ⟨279, true, (77559/500000)⟩, ⟨578, true, (119639/1000000)⟩, ⟨456, true, (37341/200000)⟩, ⟨137, true, (134473/1000000)⟩, ⟨46, true, (135969/1000000)⟩, ⟨149, true, (99687/1000000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.polynomial 30, [103, 6, 94], ⟨24, true, (321969/1000000)⟩⟩, ⟨.polynomial 32, [97, 94, 14], ⟨235, true, (71421/200000)⟩⟩, ⟨.polynomial 34, [96, 95, 6], ⟨245, true, (74541/200000)⟩⟩, ⟨.polynomial 65, [67, 26, 83], ⟨127, false, (459087/1000000)⟩⟩, ⟨.polynomial 60, [96, 40, 4], ⟨125, true, (81149/200000)⟩⟩, ⟨.polynomial 37, [85, 15, 82], ⟨148, true, (39459/125000)⟩⟩, ⟨.polynomial 38, [6, 9, 83], ⟨158, true, (314681/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 0,5, false⟩, [83, 101, 13, 110, 82, 76], ⟨56, false, (148477/250000)⟩⟩]
def state21 : List Endpoint := [⟨56, false, (148477/250000)⟩, ⟨158, true, (314681/1000000)⟩, ⟨148, true, (39459/125000)⟩, ⟨125, true, (81149/200000)⟩, ⟨127, false, (459087/1000000)⟩, ⟨245, true, (74541/200000)⟩, ⟨235, true, (71421/200000)⟩, ⟨24, true, (321969/1000000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def steps22 : List Step := [⟨.barycentric ⟨(0,2,4), 6, 3,8, false⟩, [84, 102, 14, 111, 36, 103, 95], ⟨368, true, (61153/500000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 3,5, false⟩, [84, 101, 108, 46, 41, 7], ⟨357, true, (72637/500000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,1, false⟩, [84, 100, 107, 113, 37, 41, 4], ⟨146, true, (390389/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [85, 101, 108, 114, 111, 34, 21], ⟨467, true, (13931/100000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [84, 25, 38, 113, 110, 20, 91], ⟨169, true, (101547/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [85, 3, 112, 48, 111, 21, 92], ⟨179, true, (23891/250000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,8, true⟩, [85, 99, 55, 115, 15, 101, 8], ⟨468, true, (136933/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 5,8, true⟩, [86, 100, 56, 116, 48, 29, 8], ⟨568, true, (191289/1000000)⟩⟩]
def state22 : List Endpoint := [⟨568, true, (191289/1000000)⟩, ⟨468, true, (136933/1000000)⟩, ⟨179, true, (23891/250000)⟩, ⟨169, true, (101547/1000000)⟩, ⟨467, true, (13931/100000)⟩, ⟨146, true, (390389/1000000)⟩, ⟨357, true, (72637/500000)⟩, ⟨368, true, (61153/500000)⟩] ++ state21
theorem checked22 : replayWithCorners facts clauses state21 steps22 = some state22 := by
  decide +kernel

def steps23 : List Step := [⟨.barycentric ⟨(0,6,5), 7, 3,8, false⟩, [8, 94, 50, 115, 44, 30, 7], ⟨378, true, (38061/250000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,8, true⟩, [83, 102, 32, 113, 37, 0, 94], ⟨678, true, (17431/125000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,9, false⟩, [84, 103, 33, 114, 20, 102, 4], ⟨679, true, (102159/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 2,1, true⟩, [84, 23, 112, 113, 50, 14], ⟨126, true, (19093/125000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 4,9, false⟩, [84, 100, 56, 43, 50, 27], ⟨479, true, (111331/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 0,1, true⟩, [45, 9, 112, 115, 125, 48, 61], ⟨16, true, (141453/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 0,1, true⟩, [81, 1, 106, 34, 51, 49, 120], ⟨17, true, (151439/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 1,6, false⟩, [82, 2, 107, 35, 108, 12, 10], ⟨167, true, (128371/1000000)⟩⟩]
def state23 : List Endpoint := [⟨167, true, (128371/1000000)⟩, ⟨17, true, (151439/1000000)⟩, ⟨16, true, (141453/1000000)⟩, ⟨479, true, (111331/1000000)⟩, ⟨126, true, (19093/125000)⟩, ⟨679, true, (102159/1000000)⟩, ⟨678, true, (17431/125000)⟩, ⟨378, true, (38061/250000)⟩] ++ state22
theorem checked23 : replayWithCorners facts clauses state22 steps23 = some state23 := by
  decide +kernel

def kept24 : List Endpoint := [⟨167, true, (128371/1000000)⟩, ⟨17, true, (151439/1000000)⟩, ⟨16, true, (141453/1000000)⟩, ⟨479, true, (111331/1000000)⟩, ⟨126, true, (19093/125000)⟩, ⟨679, true, (102159/1000000)⟩, ⟨678, true, (17431/125000)⟩, ⟨568, true, (191289/1000000)⟩, ⟨468, true, (136933/1000000)⟩, ⟨179, true, (23891/250000)⟩, ⟨467, true, (13931/100000)⟩, ⟨357, true, (72637/500000)⟩, ⟨368, true, (61153/500000)⟩, ⟨148, true, (39459/125000)⟩, ⟨127, false, (459087/1000000)⟩, ⟨245, true, (74541/200000)⟩, ⟨24, true, (321969/1000000)⟩, ⟨157, true, (51021/500000)⟩, ⟨279, true, (77559/500000)⟩, ⟨578, true, (119639/1000000)⟩, ⟨137, true, (134473/1000000)⟩, ⟨149, true, (99687/1000000)⟩, ⟨129, true, (51131/500000)⟩, ⟨248, true, (123819/1000000)⟩, ⟨356, true, (34221/200000)⟩, ⟨569, true, (320421/1000000)⟩, ⟨56, true, (6199/20000)⟩, ⟨38, true, (153917/500000)⟩, ⟨13, true, (161923/500000)⟩, ⟨124, true, (4547/6250)⟩, ⟨35, true, (352667/500000)⟩, ⟨156, false, (677883/1000000)⟩, ⟨469, false, (156891/250000)⟩, ⟨146, false, (622723/1000000)⟩, ⟨158, false, (402681402763/500000000000)⟩, ⟨148, false, (18388366509/25000000000)⟩, ⟨135, false, (873443/1000000)⟩, ⟨349, false, (824890843073/1000000000000)⟩, ⟨134, false, (218657500691/250000000000)⟩, ⟨128, false, (369080190727/440000000000)⟩, ⟨259, false, (93721/125000)⟩, ⟨249, false, (35053/40000)⟩, ⟨124, false, (17513131939/20000000000)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (82096690649/125000000000)⟩, ⟨15, false, (328387491267/500000000000)⟩, ⟨14, false, (375969/500000)⟩, ⟨45, false, (69/100)⟩, ⟨38, false, (622580463591/1100000000000)⟩, ⟨13, false, (328387491267/500000000000)⟩, ⟨35, false, (873443/1000000)⟩, ⟨34, false, (826147003859/1000000000000)⟩, ⟨28, false, (118068114733/220000000000)⟩, ⟨25, false, (34006983627/50000000000)⟩, ⟨24, false, (136349009617/200000000000)⟩, ⟨178, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31322996063/250000000000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (125758143351/250000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (22216067867/50000000000)⟩, ⟨345, true, (126557/1000000)⟩, ⟨268, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨28, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked24 : references state23 [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 12, 14, 15, 18, 20, 21, 23, 24, 26, 27, 29, 31, 33, 35, 37, 42, 50, 52, 53, 55, 56, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129] = some kept24 := by decide +kernel

def steps24 : List Step := [⟨.barycentric ⟨(3,5,1), 7, 4,8, true⟩, [36, 17, 20, 11, 65, 60, 13], ⟨478, true, (26007/200000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [34, 1, 11, 59, 60, 58, 26], ⟨579, true, (126963/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 0,2, false⟩, [37, 57, 1, 60, 18, 84, 82], ⟨27, true, (36367/250000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 2,1, true⟩, [35, 8, 6, 13, 32, 7, 25], ⟨127, true, (213001/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 4,8, true⟩, [35, 4, 60, 21, 64, 17, 12], ⟨478, true, (65081/500000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 0,3, false⟩, [39, 60, 24, 22, 35, 33, 32], ⟨37, true, (178057/500000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 0,6, false⟩, [40, 61, 25, 23, 32, 8, 81], ⟨67, true, (501/4000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 3,6, true⟩, [41, 62, 26, 24, 31, 70, 19], ⟨367, true, (26433/250000)⟩⟩]
def state24 : List Endpoint := [⟨367, true, (26433/250000)⟩, ⟨67, true, (501/4000)⟩, ⟨37, true, (178057/500000)⟩, ⟨478, true, (65081/500000)⟩, ⟨127, true, (213001/1000000)⟩, ⟨27, true, (36367/250000)⟩, ⟨579, true, (126963/1000000)⟩, ⟨478, true, (26007/200000)⟩] ++ kept24
theorem checked24 : replayWithCorners facts clauses kept24 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.polynomial 40, [38, 56], ⟨58, true, (39599/100000)⟩⟩, ⟨.polynomial 41, [1, 65], ⟨35, true, (352791/500000)⟩⟩, ⟨.polynomial 42, [79, 10], ⟨124, true, (728221/1000000)⟩⟩, ⟨.polynomial 43, [80, 16], ⟨249, true, (702009/1000000)⟩⟩, ⟨.polynomial 44, [91, 14, 75], ⟨13, true, (327453/1000000)⟩⟩, ⟨.polynomial 45, [92, 88, 25], ⟨38, true, (154153/500000)⟩⟩, ⟨.polynomial 46, [92, 15, 72], ⟨14, true, (337439/1000000)⟩⟩, ⟨.polynomial 47, [92, 8, 71], ⟨56, true, (249/800)⟩⟩]
def state25 : List Endpoint := [⟨56, true, (249/800)⟩, ⟨14, true, (337439/1000000)⟩, ⟨38, true, (154153/500000)⟩, ⟨13, true, (327453/1000000)⟩, ⟨249, true, (702009/1000000)⟩, ⟨124, true, (728221/1000000)⟩, ⟨35, true, (352791/500000)⟩, ⟨58, true, (39599/100000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def steps26 : List Step := [⟨.polynomial 62, [90, 20, 79], ⟨123, true, (42343/125000)⟩⟩, ⟨.polynomial 2, [59, 13, 75], ⟨247, false, (71207/125000)⟩⟩, ⟨.polynomial 49, [90, 87, 28], ⟨247, true, (32531/100000)⟩⟩, ⟨.polynomial 51, [90, 87, 26], ⟨258, true, (377289/1000000)⟩⟩, ⟨.polynomial 52, [90, 38, 18], ⟨259, true, (375081/1000000)⟩⟩, ⟨.polynomial 53, [90, 89, 27], ⟨278, true, (40681/125000)⟩⟩, ⟨.polynomial 54, [80, 17, 77], ⟨148, true, (158081/500000)⟩⟩, ⟨.polynomial 55, [79, 21, 28], ⟨569, true, (161061/500000)⟩⟩]
def state26 : List Endpoint := [⟨569, true, (161061/500000)⟩, ⟨148, true, (158081/500000)⟩, ⟨278, true, (40681/125000)⟩, ⟨259, true, (375081/1000000)⟩, ⟨258, true, (377289/1000000)⟩, ⟨247, true, (32531/100000)⟩, ⟨247, false, (71207/125000)⟩, ⟨123, true, (42343/125000)⟩] ++ state25
theorem checked26 : replayWithCorners facts clauses state25 steps26 = some state26 := by
  decide +kernel

def steps27 : List Step := [⟨.polynomial 4, [7, 47, 97, 13, 63], ⟨234, true, (6537/50000)⟩⟩, ⟨.polynomial 6, [97, 4, 13, 96, 68], ⟨269, true, (145173/1000000)⟩⟩, ⟨.polynomial 63, [15, 95, 98, 22, 8], ⟨126, true, (7683/50000)⟩⟩, ⟨.polynomial 7, [17, 92, 13, 94, 78], ⟨358, true, (126657/1000000)⟩⟩, ⟨.polynomial 8, [18, 91, 107, 92, 77], ⟨356, true, (171141/1000000)⟩⟩, ⟨.polynomial 10, [4, 87, 10, 95, 71], ⟨347, true, (22369/125000)⟩⟩, ⟨.polynomial 11, [5, 7, 19, 95, 68], ⟨248, true, (31173/250000)⟩⟩, ⟨.polynomial 12, [113, 52, 107, 20, 77], ⟨129, true, (25599/250000)⟩⟩]
def state27 : List Endpoint := [⟨129, true, (25599/250000)⟩, ⟨248, true, (31173/250000)⟩, ⟨347, true, (22369/125000)⟩, ⟨356, true, (171141/1000000)⟩, ⟨358, true, (126657/1000000)⟩, ⟨126, true, (7683/50000)⟩, ⟨269, true, (145173/1000000)⟩, ⟨234, true, (6537/50000)⟩] ++ state26
theorem checked27 : replayWithCorners facts clauses state26 steps27 = some state27 := by
  decide +kernel

def kept28 : List Endpoint := [⟨129, true, (25599/250000)⟩, ⟨248, true, (31173/250000)⟩, ⟨347, true, (22369/125000)⟩, ⟨356, true, (171141/1000000)⟩, ⟨358, true, (126657/1000000)⟩, ⟨126, true, (7683/50000)⟩, ⟨269, true, (145173/1000000)⟩, ⟨569, true, (161061/500000)⟩, ⟨148, true, (158081/500000)⟩, ⟨278, true, (40681/125000)⟩, ⟨259, true, (375081/1000000)⟩, ⟨258, true, (377289/1000000)⟩, ⟨247, true, (32531/100000)⟩, ⟨247, false, (71207/125000)⟩, ⟨56, true, (249/800)⟩, ⟨14, true, (337439/1000000)⟩, ⟨38, true, (154153/500000)⟩, ⟨13, true, (327453/1000000)⟩, ⟨249, true, (702009/1000000)⟩, ⟨124, true, (728221/1000000)⟩, ⟨35, true, (352791/500000)⟩, ⟨58, true, (39599/100000)⟩, ⟨67, true, (501/4000)⟩, ⟨37, true, (178057/500000)⟩, ⟨127, true, (213001/1000000)⟩, ⟨27, true, (36367/250000)⟩, ⟨17, true, (151439/1000000)⟩, ⟨16, true, (141453/1000000)⟩, ⟨679, true, (102159/1000000)⟩, ⟨179, true, (23891/250000)⟩, ⟨127, false, (459087/1000000)⟩, ⟨245, true, (74541/200000)⟩, ⟨469, false, (156891/250000)⟩, ⟨146, false, (622723/1000000)⟩, ⟨158, false, (402681402763/500000000000)⟩, ⟨148, false, (18388366509/25000000000)⟩, ⟨349, false, (824890843073/1000000000000)⟩, ⟨134, false, (218657500691/250000000000)⟩, ⟨128, false, (369080190727/440000000000)⟩, ⟨259, false, (93721/125000)⟩, ⟨249, false, (35053/40000)⟩, ⟨124, false, (17513131939/20000000000)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (82096690649/125000000000)⟩, ⟨15, false, (328387491267/500000000000)⟩, ⟨14, false, (375969/500000)⟩, ⟨45, false, (69/100)⟩, ⟨38, false, (622580463591/1100000000000)⟩, ⟨13, false, (328387491267/500000000000)⟩, ⟨35, false, (873443/1000000)⟩, ⟨34, false, (826147003859/1000000000000)⟩, ⟨28, false, (118068114733/220000000000)⟩, ⟨25, false, (34006983627/50000000000)⟩, ⟨24, false, (136349009617/200000000000)⟩, ⟨178, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨145, true, (31322996063/250000000000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (125758143351/250000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (22216067867/50000000000)⟩, ⟨345, true, (126557/1000000)⟩, ⟨268, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨28, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked28 : references state27 [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 12, 13, 14, 16, 17, 18, 19, 20, 21, 22, 23, 25, 26, 28, 29, 33, 34, 37, 41, 46, 47, 64, 65, 66, 67, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115] = some kept28 := by decide +kernel

def steps28 : List Step := [⟨.polynomial 13, [17, 56, 74, 62, 44], ⟨139, true, (117597/1000000)⟩⟩, ⟨.polynomial 15, [13, 55, 10, 58, 31], ⟨478, true, (131827/1000000)⟩⟩, ⟨.polynomial 16, [20, 58, 2, 60, 41], ⟨149, true, (99777/1000000)⟩⟩, ⟨.polynomial 17, [22, 76, 11, 82, 4, 30, 41], ⟨46, true, (68409/500000)⟩⟩, ⟨.polynomial 20, [35, 65, 73, 68, 74, 66, 47], ⟨456, true, (93461/500000)⟩⟩, ⟨.polynomial 28, [73, 13, 14, 64, 16, 62, 46], ⟨578, true, (60107/500000)⟩⟩, ⟨.polynomial 57, [73, 3, 34, 25, 12, 63, 39], ⟨279, true, (9753/62500)⟩⟩, ⟨.polynomial 58, [38, 36, 65, 31, 17, 64, 47], ⟨157, true, (51527/500000)⟩⟩]
def state28 : List Endpoint := [⟨157, true, (51527/500000)⟩, ⟨279, true, (9753/62500)⟩, ⟨578, true, (60107/500000)⟩, ⟨456, true, (93461/500000)⟩, ⟨46, true, (68409/500000)⟩, ⟨149, true, (99777/1000000)⟩, ⟨478, true, (131827/1000000)⟩, ⟨139, true, (117597/1000000)⟩] ++ kept28
theorem checked28 : replayWithCorners facts clauses kept28 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.polynomial 30, [87, 4, 78], ⟨24, true, (161409/500000)⟩⟩, ⟨.polynomial 32, [81, 78, 12], ⟨235, true, (357141/1000000)⟩⟩, ⟨.polynomial 33, [82, 15, 71], ⟨123, true, (16983/50000)⟩⟩, ⟨.polynomial 34, [81, 80, 6], ⟨245, true, (186461/500000)⟩⟩, ⟨.polynomial 65, [53, 24, 69], ⟨127, false, (457347/1000000)⟩⟩, ⟨.polynomial 37, [70, 11, 67], ⟨148, true, (317827/1000000)⟩⟩, ⟨.polynomial 38, [6, 8, 68], ⟨158, true, (79067/250000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 0,5, false⟩, [68, 85, 11, 94, 67, 61], ⟨56, false, (74237/125000)⟩⟩]
def state29 : List Endpoint := [⟨56, false, (74237/125000)⟩, ⟨158, true, (79067/250000)⟩, ⟨148, true, (317827/1000000)⟩, ⟨127, false, (457347/1000000)⟩, ⟨245, true, (186461/500000)⟩, ⟨123, true, (16983/50000)⟩, ⟨235, true, (357141/1000000)⟩, ⟨24, true, (161409/500000)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.barycentric ⟨(0,2,4), 6, 3,8, false⟩, [69, 86, 12, 95, 32, 87, 79], ⟨368, true, (12237/100000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 3,5, false⟩, [69, 85, 92, 42, 37, 7], ⟨357, true, (145313/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,1, false⟩, [69, 84, 91, 97, 33, 37, 4], ⟨146, true, (196171/500000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [70, 85, 92, 98, 95, 31, 17], ⟨467, true, (27997/200000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [69, 23, 34, 97, 94, 19, 76], ⟨169, true, (20353/200000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [70, 3, 96, 44, 95, 20, 77], ⟨179, true, (47809/500000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 5,8, true⟩, [70, 83, 49, 99, 43, 26, 7], ⟨568, true, (191643/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 3,8, false⟩, [7, 78, 45, 98, 39, 27, 6], ⟨378, true, (15239/100000)⟩⟩]
def state30 : List Endpoint := [⟨378, true, (15239/100000)⟩, ⟨568, true, (191643/1000000)⟩, ⟨179, true, (47809/500000)⟩, ⟨169, true, (20353/200000)⟩, ⟨467, true, (27997/200000)⟩, ⟨146, true, (196171/500000)⟩, ⟨357, true, (145313/1000000)⟩, ⟨368, true, (12237/100000)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

def steps31 : List Step := [⟨.barycentric ⟨(2,3,1), 6, 7,8, true⟩, [67, 85, 29, 96, 33, 0, 78], ⟨678, true, (139809/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,9, false⟩, [68, 86, 30, 97, 18, 85, 3], ⟨679, true, (51149/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 4,9, false⟩, [67, 83, 50, 38, 44, 23], ⟨479, true, (893/8000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 0,1, true⟩, [40, 7, 94, 97, 107, 42, 53], ⟨16, true, (71223/500000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 0,1, true⟩, [64, 1, 88, 30, 45, 43, 102], ⟨17, true, (38071/250000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 1,6, false⟩, [65, 2, 89, 31, 90, 10, 8], ⟨167, true, (128649/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [63, 0, 10, 87, 88, 86, 37], ⟨579, true, (63609/500000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 0,2, false⟩, [66, 85, 29, 88, 22, 111, 109], ⟨27, true, (5823/40000)⟩⟩]
def state31 : List Endpoint := [⟨27, true, (5823/40000)⟩, ⟨579, true, (63609/500000)⟩, ⟨167, true, (128649/1000000)⟩, ⟨17, true, (38071/250000)⟩, ⟨16, true, (71223/500000)⟩, ⟨479, true, (893/8000)⟩, ⟨679, true, (51149/500000)⟩, ⟨678, true, (139809/1000000)⟩] ++ state30
theorem checked31 : replayWithCorners facts clauses state30 steps31 = some state31 := by
  decide +kernel

def kept32 : List Endpoint := [⟨27, true, (5823/40000)⟩, ⟨579, true, (63609/500000)⟩, ⟨167, true, (128649/1000000)⟩, ⟨17, true, (38071/250000)⟩, ⟨16, true, (71223/500000)⟩, ⟨479, true, (893/8000)⟩, ⟨679, true, (51149/500000)⟩, ⟨678, true, (139809/1000000)⟩, ⟨568, true, (191643/1000000)⟩, ⟨179, true, (47809/500000)⟩, ⟨467, true, (27997/200000)⟩, ⟨368, true, (12237/100000)⟩, ⟨148, true, (317827/1000000)⟩, ⟨127, false, (457347/1000000)⟩, ⟨245, true, (186461/500000)⟩, ⟨123, true, (16983/50000)⟩, ⟨157, true, (51527/500000)⟩, ⟨279, true, (9753/62500)⟩, ⟨578, true, (60107/500000)⟩, ⟨149, true, (99777/1000000)⟩, ⟨129, true, (25599/250000)⟩, ⟨248, true, (31173/250000)⟩, ⟨356, true, (171141/1000000)⟩, ⟨126, true, (7683/50000)⟩, ⟨56, true, (249/800)⟩, ⟨38, true, (154153/500000)⟩, ⟨13, true, (327453/1000000)⟩, ⟨124, true, (728221/1000000)⟩, ⟨35, true, (352791/500000)⟩, ⟨469, false, (156891/250000)⟩, ⟨146, false, (622723/1000000)⟩, ⟨158, false, (402681402763/500000000000)⟩, ⟨349, false, (824890843073/1000000000000)⟩, ⟨134, false, (218657500691/250000000000)⟩, ⟨128, false, (369080190727/440000000000)⟩, ⟨259, false, (93721/125000)⟩, ⟨249, false, (35053/40000)⟩, ⟨124, false, (17513131939/20000000000)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (82096690649/125000000000)⟩, ⟨15, false, (328387491267/500000000000)⟩, ⟨14, false, (375969/500000)⟩, ⟨45, false, (69/100)⟩, ⟨38, false, (622580463591/1100000000000)⟩, ⟨13, false, (328387491267/500000000000)⟩, ⟨35, false, (873443/1000000)⟩, ⟨34, false, (826147003859/1000000000000)⟩, ⟨28, false, (118068114733/220000000000)⟩, ⟨25, false, (34006983627/50000000000)⟩, ⟨24, false, (136349009617/200000000000)⟩, ⟨178, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨145, true, (31322996063/250000000000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (125758143351/250000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (22216067867/50000000000)⟩, ⟨345, true, (126557/1000000)⟩, ⟨268, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked32 : references state31 [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 12, 15, 18, 19, 20, 21, 24, 25, 26, 29, 32, 33, 35, 37, 46, 48, 49, 51, 52, 64, 65, 66, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 111, 112, 113] = some kept32 := by decide +kernel

def steps32 : List Step := [⟨.barycentric ⟨(4,9,6), 7, 2,1, true⟩, [29, 6, 5, 10, 27, 23, 20], ⟨127, true, (26691/125000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 0,3, false⟩, [32, 51, 19, 17, 29, 27, 26], ⟨37, true, (357039/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 0,6, false⟩, [33, 52, 20, 18, 26, 6, 71], ⟨67, true, (125583/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 3,6, true⟩, [34, 53, 21, 19, 25, 60, 14], ⟨367, true, (105781/1000000)⟩⟩, ⟨.polynomial 40, [32, 47], ⟨58, true, (396129/1000000)⟩⟩, ⟨.polynomial 41, [1, 56], ⟨35, true, (705631/1000000)⟩⟩, ⟨.polynomial 42, [69, 8], ⟨124, true, (728499/1000000)⟩⟩, ⟨.polynomial 43, [70, 13], ⟨249, true, (175537/250000)⟩⟩]
def state32 : List Endpoint := [⟨249, true, (175537/250000)⟩, ⟨124, true, (728499/1000000)⟩, ⟨35, true, (705631/1000000)⟩, ⟨58, true, (396129/1000000)⟩, ⟨367, true, (105781/1000000)⟩, ⟨67, true, (125583/1000000)⟩, ⟨37, true, (357039/1000000)⟩, ⟨127, true, (26691/125000)⟩] ++ kept32
theorem checked32 : replayWithCorners facts clauses kept32 steps32 = some state32 := by
  decide +kernel

def steps33 : List Step := [⟨.polynomial 44, [81, 12, 65], ⟨13, true, (164223/500000)⟩⟩, ⟨.polynomial 45, [82, 78, 20], ⟨38, true, (30837/100000)⟩⟩, ⟨.polynomial 46, [82, 13, 63], ⟨14, true, (84571/250000)⟩⟩, ⟨.polynomial 47, [82, 8, 62], ⟨56, true, (311583/1000000)⟩⟩, ⟨.polynomial 2, [49, 11, 65], ⟨247, false, (569129/1000000)⟩⟩, ⟨.polynomial 49, [79, 76, 23], ⟨247, true, (65197/200000)⟩⟩, ⟨.polynomial 51, [79, 76, 22], ⟨258, true, (377643/1000000)⟩⟩, ⟨.polynomial 52, [79, 32, 16], ⟨259, true, (188133/500000)⟩⟩]
def state33 : List Endpoint := [⟨259, true, (188133/500000)⟩, ⟨258, true, (377643/1000000)⟩, ⟨247, true, (65197/200000)⟩, ⟨247, false, (569129/1000000)⟩, ⟨56, true, (311583/1000000)⟩, ⟨14, true, (84571/250000)⟩, ⟨38, true, (30837/100000)⟩, ⟨13, true, (164223/500000)⟩] ++ state32
theorem checked33 : replayWithCorners facts clauses state32 steps33 = some state33 := by
  decide +kernel

def steps34 : List Step := [⟨.polynomial 53, [79, 78, 23], ⟨278, true, (325809/1000000)⟩⟩, ⟨.polynomial 55, [68, 18, 23], ⟨569, true, (80629/250000)⟩⟩, ⟨.polynomial 4, [33, 39, 85, 11, 52], ⟨234, true, (131259/1000000)⟩⟩, ⟨.polynomial 6, [85, 3, 11, 84, 57], ⟨269, true, (145351/1000000)⟩⟩, ⟨.polynomial 63, [13, 83, 86, 19, 7], ⟨126, true, (76967/500000)⟩⟩, ⟨.polynomial 7, [15, 80, 11, 82, 67], ⟨358, true, (7917/62500)⟩⟩, ⟨.polynomial 8, [16, 79, 95, 80, 66], ⟨356, true, (171147/1000000)⟩⟩, ⟨.polynomial 10, [4, 76, 9, 83, 60], ⟨347, true, (3587/20000)⟩⟩]
def state34 : List Endpoint := [⟨347, true, (3587/20000)⟩, ⟨356, true, (171147/1000000)⟩, ⟨358, true, (7917/62500)⟩, ⟨126, true, (76967/500000)⟩, ⟨269, true, (145351/1000000)⟩, ⟨234, true, (131259/1000000)⟩, ⟨569, true, (80629/250000)⟩, ⟨278, true, (325809/1000000)⟩] ++ state33
theorem checked34 : replayWithCorners facts clauses state33 steps34 = some state34 := by
  decide +kernel

def steps35 : List Step := [⟨.polynomial 11, [5, 36, 17, 83, 57], ⟨248, true, (125159/1000000)⟩⟩, ⟨.polynomial 12, [100, 44, 95, 18, 66], ⟨129, true, (102441/1000000)⟩⟩, ⟨.polynomial 13, [17, 78, 96, 84, 66], ⟨139, true, (58869/500000)⟩⟩, ⟨.polynomial 15, [13, 77, 10, 80, 40], ⟨478, true, (6627/50000)⟩⟩, ⟨.polynomial 16, [20, 80, 2, 82, 63], ⟨149, true, (99799/1000000)⟩⟩, ⟨.polynomial 17, [22, 98, 41, 103, 4, 33, 63], ⟨46, true, (6863/50000)⟩⟩, ⟨.polynomial 20, [44, 87, 95, 90, 96, 88, 69], ⟨456, true, (23369/125000)⟩⟩, ⟨.polynomial 28, [95, 43, 14, 86, 16, 84, 68], ⟨578, true, (753/6250)⟩⟩]
def state35 : List Endpoint := [⟨578, true, (753/6250)⟩, ⟨456, true, (23369/125000)⟩, ⟨46, true, (6863/50000)⟩, ⟨149, true, (99799/1000000)⟩, ⟨478, true, (6627/50000)⟩, ⟨139, true, (58869/500000)⟩, ⟨129, true, (102441/1000000)⟩, ⟨248, true, (125159/1000000)⟩] ++ state34
theorem checked35 : replayWithCorners facts clauses state34 steps35 = some state35 := by
  decide +kernel

def steps36 : List Step := [⟨.polynomial 57, [95, 3, 38, 25, 12, 85, 62], ⟨279, true, (78143/500000)⟩⟩, ⟨.polynomial 58, [47, 42, 87, 32, 17, 86, 69], ⟨157, true, (51641/500000)⟩⟩, ⟨.polynomial 32, [102, 99, 11], ⟨235, true, (357147/1000000)⟩⟩, ⟨.polynomial 33, [103, 14, 92], ⟨123, true, (169967/500000)⟩⟩, ⟨.polynomial 34, [102, 101, 5], ⟨245, true, (46619/125000)⟩⟩, ⟨.polynomial 65, [74, 23, 90], ⟨127, false, (14271/31250)⟩⟩, ⟨.polynomial 37, [91, 10, 88], ⟨148, true, (15927/50000)⟩⟩, ⟨.polynomial 38, [5, 7, 89], ⟨158, true, (158381/500000)⟩⟩]
def state36 : List Endpoint := [⟨158, true, (158381/500000)⟩, ⟨148, true, (15927/50000)⟩, ⟨127, false, (14271/31250)⟩, ⟨245, true, (46619/125000)⟩, ⟨123, true, (169967/500000)⟩, ⟨235, true, (357147/1000000)⟩, ⟨157, true, (51641/500000)⟩, ⟨279, true, (78143/500000)⟩] ++ state35
theorem checked36 : replayWithCorners facts clauses state35 steps36 = some state36 := by
  decide +kernel

def kept37 : List Endpoint := [⟨158, true, (158381/500000)⟩, ⟨148, true, (15927/50000)⟩, ⟨127, false, (14271/31250)⟩, ⟨245, true, (46619/125000)⟩, ⟨123, true, (169967/500000)⟩, ⟨235, true, (357147/1000000)⟩, ⟨157, true, (51641/500000)⟩, ⟨279, true, (78143/500000)⟩, ⟨578, true, (753/6250)⟩, ⟨46, true, (6863/50000)⟩, ⟨149, true, (99799/1000000)⟩, ⟨478, true, (6627/50000)⟩, ⟨139, true, (58869/500000)⟩, ⟨129, true, (102441/1000000)⟩, ⟨248, true, (125159/1000000)⟩, ⟨347, true, (3587/20000)⟩, ⟨356, true, (171147/1000000)⟩, ⟨358, true, (7917/62500)⟩, ⟨126, true, (76967/500000)⟩, ⟨569, true, (80629/250000)⟩, ⟨278, true, (325809/1000000)⟩, ⟨247, true, (65197/200000)⟩, ⟨247, false, (569129/1000000)⟩, ⟨56, true, (311583/1000000)⟩, ⟨14, true, (84571/250000)⟩, ⟨38, true, (30837/100000)⟩, ⟨13, true, (164223/500000)⟩, ⟨249, true, (175537/250000)⟩, ⟨124, true, (728499/1000000)⟩, ⟨35, true, (705631/1000000)⟩, ⟨58, true, (396129/1000000)⟩, ⟨67, true, (125583/1000000)⟩, ⟨37, true, (357039/1000000)⟩, ⟨127, true, (26691/125000)⟩, ⟨27, true, (5823/40000)⟩, ⟨17, true, (38071/250000)⟩, ⟨16, true, (71223/500000)⟩, ⟨469, false, (156891/250000)⟩, ⟨146, false, (622723/1000000)⟩, ⟨158, false, (402681402763/500000000000)⟩, ⟨349, false, (824890843073/1000000000000)⟩, ⟨134, false, (218657500691/250000000000)⟩, ⟨128, false, (369080190727/440000000000)⟩, ⟨259, false, (93721/125000)⟩, ⟨249, false, (35053/40000)⟩, ⟨124, false, (17513131939/20000000000)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (82096690649/125000000000)⟩, ⟨15, false, (328387491267/500000000000)⟩, ⟨14, false, (375969/500000)⟩, ⟨45, false, (69/100)⟩, ⟨38, false, (622580463591/1100000000000)⟩, ⟨13, false, (328387491267/500000000000)⟩, ⟨35, false, (873443/1000000)⟩, ⟨34, false, (826147003859/1000000000000)⟩, ⟨28, false, (118068114733/220000000000)⟩, ⟨25, false, (34006983627/50000000000)⟩, ⟨24, false, (136349009617/200000000000)⟩, ⟨178, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨145, true, (31322996063/250000000000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (125758143351/250000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (22216067867/50000000000)⟩, ⟨345, true, (126557/1000000)⟩, ⟨268, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked37 : references state36 [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 22, 23, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 37, 38, 39, 40, 43, 44, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116] = some kept37 := by decide +kernel

def steps37 : List Step := [⟨.barycentric ⟨(0,2,4), 6, 0,5, false⟩, [57, 74, 9, 82, 56, 50], ⟨56, false, (593889/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 3,8, false⟩, [58, 75, 10, 83, 26, 76, 68], ⟨368, true, (122379/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 3,5, false⟩, [58, 74, 81, 36, 31, 7], ⟨357, true, (3633/25000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,1, false⟩, [58, 73, 80, 85, 27, 31, 4], ⟨146, true, (393003/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [59, 74, 81, 86, 84, 25, 15], ⟨467, true, (5609/40000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [58, 21, 28, 86, 83, 17, 65], ⟨169, true, (1591/15625)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [59, 3, 85, 38, 84, 18, 66], ⟨179, true, (95633/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 5,8, true⟩, [59, 72, 43, 88, 37, 24, 7], ⟨568, true, (2996/15625)⟩⟩]
def state37 : List Endpoint := [⟨568, true, (2996/15625)⟩, ⟨179, true, (95633/1000000)⟩, ⟨169, true, (1591/15625)⟩, ⟨467, true, (5609/40000)⟩, ⟨146, true, (393003/1000000)⟩, ⟨357, true, (3633/25000)⟩, ⟨368, true, (122379/1000000)⟩, ⟨56, false, (593889/1000000)⟩] ++ kept37
theorem checked37 : replayWithCorners facts clauses kept37 steps37 = some state37 := by
  decide +kernel

def steps38 : List Step := [⟨.barycentric ⟨(0,6,5), 7, 3,8, false⟩, [7, 67, 39, 87, 33, 25, 6], ⟨378, true, (38103/250000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,8, true⟩, [56, 74, 27, 85, 29, 0, 67], ⟨678, true, (13989/100000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,9, false⟩, [57, 75, 28, 86, 17, 74, 3], ⟨679, true, (51167/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 4,9, false⟩, [56, 72, 44, 32, 38, 21], ⟨479, true, (4469/40000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 0,1, true⟩, [34, 7, 83, 86, 95, 36, 47], ⟨16, true, (8923/62500)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 0,1, true⟩, [53, 1, 77, 28, 39, 37, 91], ⟨17, true, (152543/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 1,6, false⟩, [54, 2, 78, 29, 79, 10, 8], ⟨167, true, (128741/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [53, 0, 10, 76, 77, 75, 34], ⟨579, true, (31819/250000)⟩⟩]
def state38 : List Endpoint := [⟨579, true, (31819/250000)⟩, ⟨167, true, (128741/1000000)⟩, ⟨17, true, (152543/1000000)⟩, ⟨16, true, (8923/62500)⟩, ⟨479, true, (4469/40000)⟩, ⟨679, true, (51167/500000)⟩, ⟨678, true, (13989/100000)⟩, ⟨378, true, (38103/250000)⟩] ++ state37
theorem checked38 : replayWithCorners facts clauses state37 steps38 = some state38 := by
  decide +kernel

def steps39 : List Step := [⟨.barycentric ⟨(4,9,6), 7, 2,1, true⟩, [53, 5, 4, 11, 44, 34, 29], ⟨127, true, (3339/15625)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 0,3, false⟩, [56, 75, 25, 23, 46, 43, 42], ⟨37, true, (357247/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 0,6, false⟩, [57, 76, 26, 24, 41, 5, 95], ⟨67, true, (62843/500000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 3,6, true⟩, [58, 77, 27, 25, 35, 84, 17], ⟨367, true, (105791/1000000)⟩⟩, ⟨.polynomial 40, [49, 71], ⟨58, true, (396157/1000000)⟩⟩, ⟨.polynomial 41, [1, 80], ⟨35, true, (705641/1000000)⟩⟩, ⟨.polynomial 42, [93, 7], ⟨124, true, (728591/1000000)⟩⟩, ⟨.polynomial 43, [94, 12], ⟨249, true, (87773/125000)⟩⟩]
def state39 : List Endpoint := [⟨249, true, (87773/125000)⟩, ⟨124, true, (728591/1000000)⟩, ⟨35, true, (705641/1000000)⟩, ⟨58, true, (396157/1000000)⟩, ⟨367, true, (105791/1000000)⟩, ⟨67, true, (62843/500000)⟩, ⟨37, true, (357247/1000000)⟩, ⟨127, true, (3339/15625)⟩] ++ state38
theorem checked39 : replayWithCorners facts clauses state38 steps39 = some state39 := by
  decide +kernel

def kept40 : List Endpoint := [⟨249, true, (87773/125000)⟩, ⟨124, true, (728591/1000000)⟩, ⟨35, true, (705641/1000000)⟩, ⟨58, true, (396157/1000000)⟩, ⟨67, true, (62843/500000)⟩, ⟨37, true, (357247/1000000)⟩, ⟨127, true, (3339/15625)⟩, ⟨579, true, (31819/250000)⟩, ⟨17, true, (152543/1000000)⟩, ⟨16, true, (8923/62500)⟩, ⟨679, true, (51167/500000)⟩, ⟨678, true, (13989/100000)⟩, ⟨568, true, (2996/15625)⟩, ⟨179, true, (95633/1000000)⟩, ⟨467, true, (5609/40000)⟩, ⟨368, true, (122379/1000000)⟩, ⟨148, true, (15927/50000)⟩, ⟨127, false, (14271/31250)⟩, ⟨245, true, (46619/125000)⟩, ⟨123, true, (169967/500000)⟩, ⟨235, true, (357147/1000000)⟩, ⟨279, true, (78143/500000)⟩, ⟨149, true, (99799/1000000)⟩, ⟨248, true, (125159/1000000)⟩, ⟨469, false, (156891/250000)⟩, ⟨146, false, (622723/1000000)⟩, ⟨158, false, (402681402763/500000000000)⟩, ⟨349, false, (824890843073/1000000000000)⟩, ⟨134, false, (218657500691/250000000000)⟩, ⟨128, false, (369080190727/440000000000)⟩, ⟨259, false, (93721/125000)⟩, ⟨249, false, (35053/40000)⟩, ⟨124, false, (17513131939/20000000000)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (82096690649/125000000000)⟩, ⟨15, false, (328387491267/500000000000)⟩, ⟨14, false, (375969/500000)⟩, ⟨45, false, (69/100)⟩, ⟨38, false, (622580463591/1100000000000)⟩, ⟨13, false, (328387491267/500000000000)⟩, ⟨35, false, (873443/1000000)⟩, ⟨34, false, (826147003859/1000000000000)⟩, ⟨28, false, (118068114733/220000000000)⟩, ⟨25, false, (34006983627/50000000000)⟩, ⟨24, false, (136349009617/200000000000)⟩, ⟨178, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨145, true, (31322996063/250000000000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (125758143351/250000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (22216067867/50000000000)⟩, ⟨345, true, (126557/1000000)⟩, ⟨268, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked40 : references state39 [0, 1, 2, 3, 5, 6, 7, 8, 10, 11, 13, 14, 16, 17, 19, 22, 25, 26, 27, 28, 29, 31, 34, 38, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108] = some kept40 := by decide +kernel

def steps40 : List Step := [⟨.polynomial 44, [68, 9, 52], ⟨13, true, (5137/15625)⟩⟩, ⟨.polynomial 45, [69, 65, 16], ⟨38, true, (308379/1000000)⟩⟩, ⟨.polynomial 46, [69, 10, 50], ⟨14, true, (338543/1000000)⟩⟩, ⟨.polynomial 47, [69, 7, 49], ⟨56, true, (155843/500000)⟩⟩, ⟨.polynomial 2, [36, 10, 52], ⟨247, false, (568961/1000000)⟩⟩, ⟨.polynomial 49, [66, 63, 19], ⟨247, true, (13049/40000)⟩⟩, ⟨.polynomial 51, [66, 63, 18], ⟨258, true, (23609/62500)⟩⟩, ⟨.polynomial 52, [66, 28, 14], ⟨259, true, (188281/500000)⟩⟩]
def state40 : List Endpoint := [⟨259, true, (188281/500000)⟩, ⟨258, true, (23609/62500)⟩, ⟨247, true, (13049/40000)⟩, ⟨247, false, (568961/1000000)⟩, ⟨56, true, (155843/500000)⟩, ⟨14, true, (338543/1000000)⟩, ⟨38, true, (308379/1000000)⟩, ⟨13, true, (5137/15625)⟩] ++ kept40
theorem checked40 : replayWithCorners facts clauses kept40 steps40 = some state40 := by
  decide +kernel

def steps41 : List Step := [⟨.polynomial 53, [66, 65, 19], ⟨278, true, (32589/100000)⟩⟩, ⟨.polynomial 55, [55, 16, 19], ⟨569, true, (32261/100000)⟩⟩, ⟨.polynomial 4, [29, 33, 72, 11, 39], ⟨234, true, (263/2000)⟩⟩, ⟨.polynomial 6, [72, 3, 11, 71, 44], ⟨269, true, (36349/250000)⟩⟩, ⟨.polynomial 63, [13, 70, 73, 18, 7], ⟨126, true, (77011/500000)⟩⟩, ⟨.polynomial 7, [15, 67, 11, 69, 54], ⟨358, true, (63337/500000)⟩⟩, ⟨.polynomial 8, [16, 66, 82, 67, 53], ⟨356, true, (171149/1000000)⟩⟩, ⟨.polynomial 10, [4, 63, 9, 70, 47], ⟨347, true, (179497/1000000)⟩⟩]
def state41 : List Endpoint := [⟨347, true, (179497/1000000)⟩, ⟨356, true, (171149/1000000)⟩, ⟨358, true, (63337/500000)⟩, ⟨126, true, (77011/500000)⟩, ⟨269, true, (36349/250000)⟩, ⟨234, true, (263/2000)⟩, ⟨569, true, (32261/100000)⟩, ⟨278, true, (32589/100000)⟩] ++ state40
theorem checked41 : replayWithCorners facts clauses state40 steps41 = some state41 := by
  decide +kernel

def steps42 : List Step := [⟨.polynomial 11, [5, 32, 17, 70, 44], ⟨248, true, (125363/1000000)⟩⟩, ⟨.polynomial 66, [19, 76, 83, 37, 60], ⟨357, true, (72661/500000)⟩⟩, ⟨.polynomial 12, [88, 40, 83, 19, 54], ⟨129, true, (20491/200000)⟩⟩, ⟨.polynomial 13, [18, 66, 84, 72, 54], ⟨139, true, (117783/1000000)⟩⟩, ⟨.polynomial 15, [14, 65, 11, 68, 37], ⟨478, true, (132801/1000000)⟩⟩, ⟨.polynomial 16, [21, 68, 2, 70, 51], ⟨149, true, (49903/500000)⟩⟩, ⟨.polynomial 17, [23, 86, 38, 91, 5, 31, 51], ⟨46, true, (17179/125000)⟩⟩, ⟨.polynomial 20, [41, 75, 83, 78, 84, 76, 57], ⟨456, true, (186957/1000000)⟩⟩]
def state42 : List Endpoint := [⟨456, true, (186957/1000000)⟩, ⟨46, true, (17179/125000)⟩, ⟨149, true, (49903/500000)⟩, ⟨478, true, (132801/1000000)⟩, ⟨139, true, (117783/1000000)⟩, ⟨129, true, (20491/200000)⟩, ⟨357, true, (72661/500000)⟩, ⟨248, true, (125363/1000000)⟩] ++ state41
theorem checked42 : replayWithCorners facts clauses state41 steps42 = some state42 := by
  decide +kernel

def steps43 : List Step := [⟨.polynomial 28, [83, 40, 15, 74, 17, 72, 56], ⟨578, true, (120579/1000000)⟩⟩, ⟨.polynomial 57, [83, 3, 35, 26, 13, 73, 50], ⟨279, true, (156351/1000000)⟩⟩, ⟨.polynomial 58, [44, 39, 75, 32, 18, 74, 57], ⟨157, true, (103341/1000000)⟩⟩, ⟨.polynomial 33, [90, 14, 79], ⟨123, true, (170011/500000)⟩⟩, ⟨.polynomial 34, [89, 88, 4], ⟨245, true, (372957/1000000)⟩⟩, ⟨.polynomial 65, [61, 23, 77], ⟨127, false, (28527/62500)⟩⟩, ⟨.polynomial 37, [78, 9, 75], ⟨148, true, (318801/1000000)⟩⟩, ⟨.polynomial 38, [4, 6, 76], ⟨158, true, (7923/25000)⟩⟩]
def state43 : List Endpoint := [⟨158, true, (7923/25000)⟩, ⟨148, true, (318801/1000000)⟩, ⟨127, false, (28527/62500)⟩, ⟨245, true, (372957/1000000)⟩, ⟨123, true, (170011/500000)⟩, ⟨157, true, (103341/1000000)⟩, ⟨279, true, (156351/1000000)⟩, ⟨578, true, (120579/1000000)⟩] ++ state42
theorem checked43 : replayWithCorners facts clauses state42 steps43 = some state43 := by
  decide +kernel

def steps44 : List Step := [⟨.barycentric ⟨(0,2,4), 6, 0,5, false⟩, [76, 93, 9, 101, 75, 69], ⟨56, false, (593887/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 3,8, false⟩, [77, 94, 10, 102, 31, 95, 87], ⟨368, true, (6119/50000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,1, false⟩, [76, 91, 98, 103, 31, 35, 3], ⟨146, true, (196617/500000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [77, 92, 99, 104, 102, 29, 14], ⟨467, true, (17539/125000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [76, 21, 32, 104, 101, 16, 83], ⟨169, true, (101843/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [77, 19, 103, 42, 102, 17, 84], ⟨179, true, (47819/500000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 5,8, true⟩, [77, 90, 47, 106, 41, 24, 6], ⟨568, true, (47943/250000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 3,8, false⟩, [6, 85, 43, 105, 37, 25, 5], ⟨378, true, (30483/200000)⟩⟩]
def state44 : List Endpoint := [⟨378, true, (30483/200000)⟩, ⟨568, true, (47943/250000)⟩, ⟨179, true, (47819/500000)⟩, ⟨169, true, (101843/1000000)⟩, ⟨467, true, (17539/125000)⟩, ⟨146, true, (196617/500000)⟩, ⟨368, true, (6119/50000)⟩, ⟨56, false, (593887/1000000)⟩] ++ state43
theorem checked44 : replayWithCorners facts clauses state43 steps44 = some state44 := by
  decide +kernel

def steps45 : List Step := [⟨.barycentric ⟨(2,3,1), 6, 7,8, true⟩, [74, 92, 27, 103, 31, 0, 85], ⟨678, true, (139911/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,9, false⟩, [75, 93, 28, 104, 15, 92, 3], ⟨679, true, (12793/125000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 4,9, false⟩, [74, 90, 48, 36, 42, 20], ⟨479, true, (55879/500000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 0,1, true⟩, [38, 7, 101, 104, 113, 40, 51], ⟨16, true, (35717/250000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 0,1, true⟩, [71, 1, 95, 28, 43, 41, 109], ⟨17, true, (1221/8000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 1,6, false⟩, [72, 2, 96, 29, 97, 10, 8], ⟨167, true, (128773/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [71, 0, 10, 94, 95, 93, 36], ⟨579, true, (12729/100000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 2,1, true⟩, [71, 5, 4, 11, 48, 34, 28], ⟨127, true, (213749/1000000)⟩⟩]
def state45 : List Endpoint := [⟨127, true, (213749/1000000)⟩, ⟨579, true, (12729/100000)⟩, ⟨167, true, (128773/1000000)⟩, ⟨17, true, (1221/8000)⟩, ⟨16, true, (35717/250000)⟩, ⟨479, true, (55879/500000)⟩, ⟨679, true, (12793/125000)⟩, ⟨678, true, (139911/1000000)⟩] ++ state44
theorem checked45 : replayWithCorners facts clauses state44 steps45 = some state45 := by
  decide +kernel

def kept46 : List Endpoint := [⟨127, true, (213749/1000000)⟩, ⟨579, true, (12729/100000)⟩, ⟨167, true, (128773/1000000)⟩, ⟨17, true, (1221/8000)⟩, ⟨16, true, (35717/250000)⟩, ⟨679, true, (12793/125000)⟩, ⟨678, true, (139911/1000000)⟩, ⟨568, true, (47943/250000)⟩, ⟨179, true, (47819/500000)⟩, ⟨467, true, (17539/125000)⟩, ⟨368, true, (6119/50000)⟩, ⟨148, true, (318801/1000000)⟩, ⟨127, false, (28527/62500)⟩, ⟨245, true, (372957/1000000)⟩, ⟨123, true, (170011/500000)⟩, ⟨157, true, (103341/1000000)⟩, ⟨279, true, (156351/1000000)⟩, ⟨578, true, (120579/1000000)⟩, ⟨456, true, (186957/1000000)⟩, ⟨149, true, (49903/500000)⟩, ⟨357, true, (72661/500000)⟩, ⟨248, true, (125363/1000000)⟩, ⟨356, true, (171149/1000000)⟩, ⟨56, true, (155843/500000)⟩, ⟨38, true, (308379/1000000)⟩, ⟨13, true, (5137/15625)⟩, ⟨35, true, (705641/1000000)⟩, ⟨469, false, (156891/250000)⟩, ⟨146, false, (622723/1000000)⟩, ⟨158, false, (402681402763/500000000000)⟩, ⟨349, false, (824890843073/1000000000000)⟩, ⟨134, false, (218657500691/250000000000)⟩, ⟨128, false, (369080190727/440000000000)⟩, ⟨259, false, (93721/125000)⟩, ⟨249, false, (35053/40000)⟩, ⟨124, false, (17513131939/20000000000)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (82096690649/125000000000)⟩, ⟨15, false, (328387491267/500000000000)⟩, ⟨14, false, (375969/500000)⟩, ⟨45, false, (69/100)⟩, ⟨38, false, (622580463591/1100000000000)⟩, ⟨13, false, (328387491267/500000000000)⟩, ⟨35, false, (873443/1000000)⟩, ⟨34, false, (826147003859/1000000000000)⟩, ⟨28, false, (118068114733/220000000000)⟩, ⟨25, false, (34006983627/50000000000)⟩, ⟨24, false, (136349009617/200000000000)⟩, ⟨178, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨145, true, (31322996063/250000000000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (125758143351/250000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (22216067867/50000000000)⟩, ⟨345, true, (126557/1000000)⟩, ⟨268, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked46 : references state45 [0, 1, 2, 3, 4, 6, 7, 9, 10, 12, 14, 17, 18, 19, 20, 21, 22, 23, 24, 26, 30, 31, 33, 44, 46, 47, 50, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119] = some kept46 := by decide +kernel

def steps46 : List Step := [⟨.barycentric ⟨(5,1,8), 7, 0,3, false⟩, [29, 48, 17, 15, 26, 25, 24], ⟨37, true, (71461/200000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 0,6, false⟩, [30, 49, 18, 16, 24, 5, 68], ⟨67, true, (125719/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 3,6, true⟩, [31, 50, 19, 17, 24, 57, 12], ⟨367, true, (52897/500000)⟩⟩, ⟨.polynomial 40, [29, 44], ⟨58, true, (198081/500000)⟩⟩, ⟨.polynomial 41, [1, 53], ⟨35, true, (176411/250000)⟩⟩, ⟨.polynomial 42, [66, 7], ⟨124, true, (728623/1000000)⟩⟩, ⟨.polynomial 43, [67, 11], ⟨249, true, (351097/500000)⟩⟩, ⟨.polynomial 44, [78, 11, 62], ⟨13, true, (82217/250000)⟩⟩]
def state46 : List Endpoint := [⟨13, true, (82217/250000)⟩, ⟨249, true, (351097/500000)⟩, ⟨124, true, (728623/1000000)⟩, ⟨35, true, (176411/250000)⟩, ⟨58, true, (198081/500000)⟩, ⟨367, true, (52897/500000)⟩, ⟨67, true, (125719/1000000)⟩, ⟨37, true, (71461/200000)⟩] ++ kept46
theorem checked46 : replayWithCorners facts clauses kept46 steps46 = some state46 := by
  decide +kernel

def steps47 : List Step := [⟨.polynomial 45, [79, 75, 18], ⟨38, true, (15419/50000)⟩⟩, ⟨.polynomial 46, [79, 12, 60], ⟨14, true, (2709/8000)⟩⟩, ⟨.polynomial 47, [79, 8, 59], ⟨56, true, (311719/1000000)⟩⟩, ⟨.polynomial 2, [46, 11, 62], ⟨247, false, (142227/250000)⟩⟩, ⟨.polynomial 49, [76, 73, 21], ⟨247, true, (40789/125000)⟩⟩, ⟨.polynomial 51, [76, 73, 20], ⟨258, true, (94443/250000)⟩⟩, ⟨.polynomial 52, [76, 30, 15], ⟨259, true, (376641/1000000)⟩⟩, ⟨.polynomial 53, [76, 75, 21], ⟨278, true, (325911/1000000)⟩⟩]
def state47 : List Endpoint := [⟨278, true, (325911/1000000)⟩, ⟨259, true, (376641/1000000)⟩, ⟨258, true, (94443/250000)⟩, ⟨247, true, (40789/125000)⟩, ⟨247, false, (142227/250000)⟩, ⟨56, true, (311719/1000000)⟩, ⟨14, true, (2709/8000)⟩, ⟨38, true, (15419/50000)⟩] ++ state46
theorem checked47 : replayWithCorners facts clauses state46 steps47 = some state47 := by
  decide +kernel

def steps48 : List Step := [⟨.polynomial 55, [65, 17, 21], ⟨569, true, (161317/500000)⟩⟩, ⟨.polynomial 4, [31, 38, 82, 11, 49], ⟨234, true, (131599/1000000)⟩⟩, ⟨.polynomial 6, [82, 3, 11, 81, 54], ⟨269, true, (2272/15625)⟩⟩, ⟨.polynomial 63, [13, 80, 83, 19, 7], ⟨126, true, (3081/20000)⟩⟩, ⟨.polynomial 7, [15, 77, 11, 79, 64], ⟨358, true, (5067/40000)⟩⟩, ⟨.polynomial 10, [3, 72, 8, 79, 56], ⟨347, true, (5611/31250)⟩⟩, ⟨.polynomial 11, [4, 33, 16, 79, 53], ⟨248, true, (62721/500000)⟩⟩, ⟨.polynomial 12, [96, 42, 91, 17, 62], ⟨129, true, (5123/50000)⟩⟩]
def state48 : List Endpoint := [⟨129, true, (5123/50000)⟩, ⟨248, true, (62721/500000)⟩, ⟨347, true, (5611/31250)⟩, ⟨358, true, (5067/40000)⟩, ⟨126, true, (3081/20000)⟩, ⟨269, true, (2272/15625)⟩, ⟨234, true, (131599/1000000)⟩, ⟨569, true, (161317/500000)⟩] ++ state47
theorem checked48 : replayWithCorners facts clauses state47 steps48 = some state48 := by
  decide +kernel

def steps49 : List Step := [⟨.polynomial 13, [16, 74, 92, 80, 62], ⟨139, true, (117797/1000000)⟩⟩, ⟨.polynomial 15, [12, 73, 9, 76, 37], ⟨478, true, (132893/1000000)⟩⟩, ⟨.polynomial 16, [19, 76, 2, 78, 59], ⟨149, true, (99807/1000000)⟩⟩, ⟨.polynomial 17, [21, 94, 38, 99, 4, 31, 59], ⟨46, true, (137493/1000000)⟩⟩, ⟨.polynomial 28, [90, 39, 12, 81, 14, 79, 63], ⟨578, true, (30153/250000)⟩⟩, ⟨.polynomial 57, [90, 2, 34, 23, 10, 80, 57], ⟨279, true, (156369/1000000)⟩⟩, ⟨.polynomial 58, [43, 38, 82, 30, 15, 81, 64], ⟨157, true, (103357/1000000)⟩⟩, ⟨.polynomial 33, [97, 11, 86], ⟨123, true, (6801/20000)⟩⟩]
def state49 : List Endpoint := [⟨123, true, (6801/20000)⟩, ⟨157, true, (103357/1000000)⟩, ⟨279, true, (156369/1000000)⟩, ⟨578, true, (30153/250000)⟩, ⟨46, true, (137493/1000000)⟩, ⟨149, true, (99807/1000000)⟩, ⟨478, true, (132893/1000000)⟩, ⟨139, true, (117797/1000000)⟩] ++ state48
theorem checked49 : replayWithCorners facts clauses state48 steps49 = some state49 := by
  decide +kernel

def steps50 : List Step := [⟨.polynomial 65, [67, 19, 83], ⟨127, false, (91269/200000)⟩⟩, ⟨.polynomial 37, [84, 7, 81], ⟨148, true, (318893/1000000)⟩⟩, ⟨.polynomial 38, [3, 5, 82], ⟨158, true, (316969/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 0,5, false⟩, [82, 99, 7, 107, 81, 75], ⟨56, false, (296943/500000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,1, false⟩, [81, 96, 103, 108, 26, 30, 2], ⟨146, true, (196657/500000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [82, 97, 104, 109, 107, 24, 11], ⟨467, true, (140343/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [81, 60, 27, 109, 106, 13, 88], ⟨169, true, (101849/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [82, 59, 108, 38, 107, 14, 89], ⟨179, true, (2391/25000)⟩⟩]
def state50 : List Endpoint := [⟨179, true, (2391/25000)⟩, ⟨169, true, (101849/1000000)⟩, ⟨467, true, (140343/1000000)⟩, ⟨146, true, (196657/500000)⟩, ⟨56, false, (296943/500000)⟩, ⟨158, true, (316969/1000000)⟩, ⟨148, true, (318893/1000000)⟩, ⟨127, false, (91269/200000)⟩] ++ state49
theorem checked50 : replayWithCorners facts clauses state49 steps50 = some state50 := by
  decide +kernel

def kept51 : List Endpoint := [⟨179, true, (2391/25000)⟩, ⟨169, true, (101849/1000000)⟩, ⟨467, true, (140343/1000000)⟩, ⟨146, true, (196657/500000)⟩, ⟨56, false, (296943/500000)⟩, ⟨158, true, (316969/1000000)⟩, ⟨148, true, (318893/1000000)⟩, ⟨127, false, (91269/200000)⟩, ⟨123, true, (6801/20000)⟩, ⟨157, true, (103357/1000000)⟩, ⟨279, true, (156369/1000000)⟩, ⟨578, true, (30153/250000)⟩, ⟨149, true, (99807/1000000)⟩, ⟨129, true, (5123/50000)⟩, ⟨248, true, (62721/500000)⟩, ⟨347, true, (5611/31250)⟩, ⟨358, true, (5067/40000)⟩, ⟨126, true, (3081/20000)⟩, ⟨569, true, (161317/500000)⟩, ⟨278, true, (325911/1000000)⟩, ⟨247, true, (40789/125000)⟩, ⟨247, false, (142227/250000)⟩, ⟨56, true, (311719/1000000)⟩, ⟨14, true, (2709/8000)⟩, ⟨38, true, (15419/50000)⟩, ⟨13, true, (82217/250000)⟩, ⟨249, true, (351097/500000)⟩, ⟨124, true, (728623/1000000)⟩, ⟨35, true, (176411/250000)⟩, ⟨58, true, (198081/500000)⟩, ⟨67, true, (125719/1000000)⟩, ⟨127, true, (213749/1000000)⟩, ⟨17, true, (1221/8000)⟩, ⟨16, true, (35717/250000)⟩, ⟨368, true, (6119/50000)⟩, ⟨245, true, (372957/1000000)⟩, ⟨456, true, (186957/1000000)⟩, ⟨356, true, (171149/1000000)⟩, ⟨469, false, (156891/250000)⟩, ⟨146, false, (622723/1000000)⟩, ⟨158, false, (402681402763/500000000000)⟩, ⟨349, false, (824890843073/1000000000000)⟩, ⟨134, false, (218657500691/250000000000)⟩, ⟨128, false, (369080190727/440000000000)⟩, ⟨259, false, (93721/125000)⟩, ⟨249, false, (35053/40000)⟩, ⟨124, false, (17513131939/20000000000)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (82096690649/125000000000)⟩, ⟨15, false, (328387491267/500000000000)⟩, ⟨14, false, (375969/500000)⟩, ⟨38, false, (622580463591/1100000000000)⟩, ⟨13, false, (328387491267/500000000000)⟩, ⟨35, false, (873443/1000000)⟩, ⟨28, false, (118068114733/220000000000)⟩, ⟨178, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨145, true, (31322996063/250000000000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (125758143351/250000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (22216067867/50000000000)⟩, ⟨268, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked51 : references state50 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 16, 17, 18, 19, 20, 23, 24, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 38, 40, 43, 44, 50, 53, 58, 62, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 81, 82, 83, 85, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114] = some kept51 := by decide +kernel

def steps51 : List Step := [⟨.barycentric ⟨(0,3,1), 6, 5,8, true⟩, [52, 62, 33, 77, 29, 16, 5], ⟨568, true, (9589/50000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 3,8, false⟩, [5, 57, 31, 76, 25, 17, 35], ⟨378, true, (4763/31250)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,8, true⟩, [50, 64, 19, 74, 21, 0, 57], ⟨678, true, (34979/250000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,9, false⟩, [51, 65, 20, 75, 13, 64, 3], ⟨679, true, (51173/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 4,9, false⟩, [50, 62, 35, 24, 30, 16], ⟨479, true, (11177/100000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 0,1, true⟩, [26, 7, 72, 75, 84, 28, 37], ⟨16, true, (142899/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 0,1, true⟩, [47, 1, 67, 21, 31, 29, 80], ⟨17, true, (152651/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 1,6, false⟩, [48, 2, 68, 22, 69, 10, 8], ⟨167, true, (8049/62500)⟩⟩]
def state51 : List Endpoint := [⟨167, true, (8049/62500)⟩, ⟨17, true, (152651/1000000)⟩, ⟨16, true, (142899/1000000)⟩, ⟨479, true, (11177/100000)⟩, ⟨679, true, (51173/500000)⟩, ⟨678, true, (34979/250000)⟩, ⟨378, true, (4763/31250)⟩, ⟨568, true, (9589/50000)⟩] ++ kept51
theorem checked51 : replayWithCorners facts clauses kept51 steps51 = some state51 := by
  decide +kernel

def steps52 : List Step := [⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [47, 0, 10, 66, 67, 65, 26], ⟨579, true, (63647/500000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 2,1, true⟩, [47, 5, 4, 11, 36, 26, 22], ⟨127, true, (42753/200000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 0,6, false⟩, [50, 65, 21, 19, 32, 4, 83], ⟨67, true, (125729/1000000)⟩⟩, ⟨.polynomial 40, [39, 62], ⟨58, true, (99041/250000)⟩⟩, ⟨.polynomial 42, [79, 4], ⟨124, true, (364317/500000)⟩⟩, ⟨.polynomial 43, [80, 9], ⟨249, true, (175549/250000)⟩⟩, ⟨.polynomial 44, [91, 8, 76], ⟨13, true, (328899/1000000)⟩⟩, ⟨.polynomial 46, [91, 8, 73], ⟨14, true, (338651/1000000)⟩⟩]
def state52 : List Endpoint := [⟨14, true, (338651/1000000)⟩, ⟨13, true, (328899/1000000)⟩, ⟨249, true, (175549/250000)⟩, ⟨124, true, (364317/500000)⟩, ⟨58, true, (99041/250000)⟩, ⟨67, true, (125729/1000000)⟩, ⟨127, true, (42753/200000)⟩, ⟨579, true, (63647/500000)⟩] ++ state51
theorem checked52 : replayWithCorners facts clauses state51 steps52 = some state52 := by
  decide +kernel

def steps53 : List Step := [⟨.polynomial 47, [91, 5, 72], ⟨56, true, (311729/1000000)⟩⟩, ⟨.polynomial 2, [63, 7, 75], ⟨247, false, (142223/250000)⟩⟩, ⟨.polynomial 49, [88, 85, 20], ⟨247, true, (326343/1000000)⟩⟩, ⟨.polynomial 51, [88, 85, 18], ⟨258, true, (18889/50000)⟩⟩, ⟨.polynomial 52, [88, 30, 11], ⟨259, true, (376663/1000000)⟩⟩, ⟨.polynomial 53, [88, 87, 18], ⟨278, true, (81479/250000)⟩⟩, ⟨.polynomial 55, [78, 13, 18], ⟨569, true, (4033/12500)⟩⟩, ⟨.polynomial 4, [31, 37, 94, 10, 66], ⟨234, true, (32909/250000)⟩⟩]
def state53 : List Endpoint := [⟨234, true, (32909/250000)⟩, ⟨569, true, (4033/12500)⟩, ⟨278, true, (81479/250000)⟩, ⟨259, true, (376663/1000000)⟩, ⟨258, true, (18889/50000)⟩, ⟨247, true, (326343/1000000)⟩, ⟨247, false, (142223/250000)⟩, ⟨56, true, (311729/1000000)⟩] ++ state52
theorem checked53 : replayWithCorners facts clauses state52 steps53 = some state53 := by
  decide +kernel

def kept54 : List Endpoint := [⟨234, true, (32909/250000)⟩, ⟨569, true, (4033/12500)⟩, ⟨278, true, (81479/250000)⟩, ⟨259, true, (376663/1000000)⟩, ⟨258, true, (18889/50000)⟩, ⟨247, true, (326343/1000000)⟩, ⟨247, false, (142223/250000)⟩, ⟨56, true, (311729/1000000)⟩, ⟨14, true, (338651/1000000)⟩, ⟨13, true, (328899/1000000)⟩, ⟨249, true, (175549/250000)⟩, ⟨124, true, (364317/500000)⟩, ⟨58, true, (99041/250000)⟩, ⟨127, true, (42753/200000)⟩, ⟨579, true, (63647/500000)⟩, ⟨17, true, (152651/1000000)⟩, ⟨16, true, (142899/1000000)⟩, ⟨679, true, (51173/500000)⟩, ⟨378, true, (4763/31250)⟩, ⟨179, true, (2391/25000)⟩, ⟨148, true, (318893/1000000)⟩, ⟨127, false, (91269/200000)⟩, ⟨149, true, (99807/1000000)⟩, ⟨358, true, (5067/40000)⟩, ⟨38, true, (15419/50000)⟩, ⟨368, true, (6119/50000)⟩, ⟨245, true, (372957/1000000)⟩, ⟨456, true, (186957/1000000)⟩, ⟨356, true, (171149/1000000)⟩, ⟨469, false, (156891/250000)⟩, ⟨146, false, (622723/1000000)⟩, ⟨158, false, (402681402763/500000000000)⟩, ⟨349, false, (824890843073/1000000000000)⟩, ⟨134, false, (218657500691/250000000000)⟩, ⟨128, false, (369080190727/440000000000)⟩, ⟨259, false, (93721/125000)⟩, ⟨249, false, (35053/40000)⟩, ⟨124, false, (17513131939/20000000000)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (82096690649/125000000000)⟩, ⟨15, false, (328387491267/500000000000)⟩, ⟨14, false, (375969/500000)⟩, ⟨13, false, (328387491267/500000000000)⟩, ⟨35, false, (873443/1000000)⟩, ⟨28, false, (118068114733/220000000000)⟩, ⟨178, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨145, true, (31322996063/250000000000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (125758143351/250000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (22216067867/50000000000)⟩, ⟨268, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked54 : references state53 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15, 17, 18, 20, 22, 24, 30, 31, 36, 40, 48, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104] = some kept54 := by decide +kernel

def steps54 : List Step := [⟨.polynomial 6, [60, 3, 10, 59, 38], ⟨269, true, (145411/1000000)⟩⟩, ⟨.polynomial 63, [12, 58, 61, 14, 7], ⟨126, true, (154059/1000000)⟩⟩, ⟨.polynomial 10, [2, 50, 7, 57, 39], ⟨347, true, (179571/1000000)⟩⟩, ⟨.polynomial 11, [3, 23, 14, 57, 36], ⟨248, true, (125471/1000000)⟩⟩, ⟨.polynomial 12, [73, 26, 68, 15, 45], ⟨129, true, (102461/1000000)⟩⟩, ⟨.polynomial 13, [14, 52, 69, 58, 45], ⟨139, true, (58901/500000)⟩⟩, ⟨.polynomial 15, [11, 51, 8, 54, 27], ⟨478, true, (5317/40000)⟩⟩, ⟨.polynomial 16, [17, 54, 2, 56, 42], ⟨149, true, (3119/31250)⟩⟩]
def state54 : List Endpoint := [⟨149, true, (3119/31250)⟩, ⟨478, true, (5317/40000)⟩, ⟨139, true, (58901/500000)⟩, ⟨129, true, (102461/1000000)⟩, ⟨248, true, (125471/1000000)⟩, ⟨347, true, (179571/1000000)⟩, ⟨126, true, (154059/1000000)⟩, ⟨269, true, (145411/1000000)⟩] ++ kept54
theorem checked54 : replayWithCorners facts clauses kept54 steps54 = some state54 := by
  decide +kernel

def steps55 : List Step := [⟨.polynomial 28, [66, 28, 10, 58, 12, 56, 45], ⟨578, true, (7539/62500)⟩⟩, ⟨.polynomial 57, [66, 1, 26, 20, 8, 57, 39], ⟨279, true, (78187/500000)⟩⟩, ⟨.polynomial 58, [36, 29, 59, 23, 13, 58, 46], ⟨157, true, (51681/500000)⟩⟩, ⟨.polynomial 33, [73, 9, 63], ⟨123, true, (340059/1000000)⟩⟩, ⟨.polynomial 65, [49, 17, 60], ⟨127, false, (228157/500000)⟩⟩, ⟨.polynomial 67, [71, 3, 27], ⟨259, true, (94167/250000)⟩⟩, ⟨.polynomial 37, [62, 7, 59], ⟨148, true, (12757/40000)⟩⟩, ⟨.polynomial 38, [4, 6, 60], ⟨158, true, (158493/500000)⟩⟩]
def state55 : List Endpoint := [⟨158, true, (158493/500000)⟩, ⟨148, true, (12757/40000)⟩, ⟨259, true, (94167/250000)⟩, ⟨127, false, (228157/500000)⟩, ⟨123, true, (340059/1000000)⟩, ⟨157, true, (51681/500000)⟩, ⟨279, true, (78187/500000)⟩, ⟨578, true, (7539/62500)⟩] ++ state54
theorem checked55 : replayWithCorners facts clauses state54 steps55 = some state55 := by
  decide +kernel

def steps56 : List Step := [⟨.barycentric ⟨(0,2,8), 6, 4,1, false⟩, [60, 72, 79, 84, 24, 27, 1], ⟨146, true, (393341/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [61, 73, 80, 85, 83, 22, 10], ⟨467, true, (70177/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [61, 46, 25, 85, 82, 12, 65], ⟨169, true, (101851/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 5,8, true⟩, [61, 71, 35, 86, 31, 42, 3], ⟨568, true, (191783/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,8, true⟩, [59, 72, 18, 82, 22, 38, 65], ⟨678, true, (69959/500000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,9, false⟩, [60, 73, 19, 83, 11, 72, 40], ⟨679, true, (102347/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 2,9, true⟩, [60, 49, 81, 82, 32, 8], ⟨269, true, (36353/250000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 4,9, false⟩, [60, 71, 36, 28, 33, 15], ⟨479, true, (55887/500000)⟩⟩]
def state56 : List Endpoint := [⟨479, true, (55887/500000)⟩, ⟨269, true, (36353/250000)⟩, ⟨679, true, (102347/1000000)⟩, ⟨678, true, (69959/500000)⟩, ⟨568, true, (191783/1000000)⟩, ⟨169, true, (101851/1000000)⟩, ⟨467, true, (70177/500000)⟩, ⟨146, true, (393341/1000000)⟩] ++ state55
theorem checked56 : replayWithCorners facts clauses state55 steps56 = some state56 := by
  decide +kernel

def steps57 : List Step := [⟨.barycentric ⟨(2,4,7), 6, 0,1, true⟩, [30, 6, 81, 84, 93, 32, 39], ⟨16, true, (142909/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 0,1, true⟩, [57, 1, 76, 22, 34, 33, 89], ⟨17, true, (152659/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 1,6, false⟩, [58, 2, 77, 23, 78, 9, 7], ⟨167, true, (128787/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [57, 0, 9, 75, 76, 74, 28], ⟨579, true, (25459/200000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 2,1, true⟩, [57, 6, 4, 10, 39, 26, 23], ⟨127, true, (213771/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 0,6, false⟩, [60, 74, 20, 18, 36, 4, 92], ⟨67, true, (125733/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 3,6, true⟩, [61, 75, 21, 19, 58, 82, 55], ⟨367, true, (21159/200000)⟩⟩, ⟨.polynomial 41, [0, 77], ⟨35, true, (141129/200000)⟩⟩]
def state57 : List Endpoint := [⟨35, true, (141129/200000)⟩, ⟨367, true, (21159/200000)⟩, ⟨67, true, (125733/1000000)⟩, ⟨127, true, (213771/1000000)⟩, ⟨579, true, (25459/200000)⟩, ⟨167, true, (128787/1000000)⟩, ⟨17, true, (152659/1000000)⟩, ⟨16, true, (142909/1000000)⟩] ++ state56
theorem checked57 : replayWithCorners facts clauses state56 steps57 = some state57 := by
  decide +kernel

def kept58 : List Endpoint := [⟨35, true, (141129/200000)⟩, ⟨367, true, (21159/200000)⟩, ⟨67, true, (125733/1000000)⟩, ⟨127, true, (213771/1000000)⟩, ⟨579, true, (25459/200000)⟩, ⟨167, true, (128787/1000000)⟩, ⟨17, true, (152659/1000000)⟩, ⟨16, true, (142909/1000000)⟩, ⟨269, true, (36353/250000)⟩, ⟨679, true, (102347/1000000)⟩, ⟨678, true, (69959/500000)⟩, ⟨568, true, (191783/1000000)⟩, ⟨467, true, (70177/500000)⟩, ⟨148, true, (12757/40000)⟩, ⟨127, false, (228157/500000)⟩, ⟨123, true, (340059/1000000)⟩, ⟨279, true, (78187/500000)⟩, ⟨149, true, (3119/31250)⟩, ⟨248, true, (125471/1000000)⟩, ⟨179, true, (2391/25000)⟩, ⟨38, true, (15419/50000)⟩, ⟨245, true, (372957/1000000)⟩, ⟨356, true, (171149/1000000)⟩, ⟨469, false, (156891/250000)⟩, ⟨146, false, (622723/1000000)⟩, ⟨158, false, (402681402763/500000000000)⟩, ⟨349, false, (824890843073/1000000000000)⟩, ⟨128, false, (369080190727/440000000000)⟩, ⟨249, false, (35053/40000)⟩, ⟨124, false, (17513131939/20000000000)⟩, ⟨15, false, (328387491267/500000000000)⟩, ⟨14, false, (375969/500000)⟩, ⟨35, false, (873443/1000000)⟩, ⟨28, false, (118068114733/220000000000)⟩, ⟨178, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨145, true, (31322996063/250000000000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (125758143351/250000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (22216067867/50000000000)⟩, ⟨268, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked58 : references state57 [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 12, 14, 17, 19, 20, 22, 24, 28, 51, 56, 58, 60, 61, 62, 63, 64, 66, 68, 69, 72, 73, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102] = some kept58 := by decide +kernel

def steps58 : List Step := [⟨.polynomial 42, [46, 5], ⟨124, true, (728637/1000000)⟩⟩, ⟨.polynomial 43, [47, 10], ⟨249, true, (702197/1000000)⟩⟩, ⟨.polynomial 44, [58, 9, 43], ⟨13, true, (328909/1000000)⟩⟩, ⟨.polynomial 46, [58, 9, 40], ⟨14, true, (338659/1000000)⟩⟩, ⟨.polynomial 47, [58, 6, 39], ⟨56, true, (311733/1000000)⟩⟩, ⟨.polynomial 48, [56, 51, 6], ⟨237, true, (58359/200000)⟩⟩, ⟨.polynomial 2, [35, 9, 43], ⟨247, false, (284443/500000)⟩⟩, ⟨.polynomial 49, [56, 53, 19], ⟨247, true, (163177/500000)⟩⟩]
def state58 : List Endpoint := [⟨247, true, (163177/500000)⟩, ⟨247, false, (284443/500000)⟩, ⟨237, true, (58359/200000)⟩, ⟨56, true, (311733/1000000)⟩, ⟨14, true, (338659/1000000)⟩, ⟨13, true, (328909/1000000)⟩, ⟨249, true, (702197/1000000)⟩, ⟨124, true, (728637/1000000)⟩] ++ kept58
theorem checked58 : replayWithCorners facts clauses kept58 steps58 = some state58 := by
  decide +kernel

def steps59 : List Step := [⟨.polynomial 51, [56, 53, 19], ⟨258, true, (377783/1000000)⟩⟩, ⟨.polynomial 52, [56, 25, 13], ⟨259, true, (376669/1000000)⟩⟩, ⟨.polynomial 53, [56, 55, 20], ⟨278, true, (162959/500000)⟩⟩, ⟨.polynomial 4, [26, 29, 61, 10, 38], ⟨234, true, (2633/20000)⟩⟩, ⟨.polynomial 63, [11, 58, 61, 15, 5], ⟨126, true, (77031/500000)⟩⟩, ⟨.polynomial 10, [1, 50, 5, 57, 42], ⟨347, true, (89789/500000)⟩⟩, ⟨.polynomial 68, [6, 31, 12, 51, 43], ⟨479, true, (4471/40000)⟩⟩, ⟨.polynomial 12, [73, 32, 68, 14, 46], ⟨129, true, (51231/500000)⟩⟩]
def state59 : List Endpoint := [⟨129, true, (51231/500000)⟩, ⟨479, true, (4471/40000)⟩, ⟨347, true, (89789/500000)⟩, ⟨126, true, (77031/500000)⟩, ⟨234, true, (2633/20000)⟩, ⟨278, true, (162959/500000)⟩, ⟨259, true, (376669/1000000)⟩, ⟨258, true, (377783/1000000)⟩] ++ state58
theorem checked59 : replayWithCorners facts clauses state58 steps59 = some state59 := by
  decide +kernel

def steps60 : List Step := [⟨.polynomial 13, [13, 52, 69, 58, 46], ⟨139, true, (117803/1000000)⟩⟩, ⟨.polynomial 15, [9, 51, 6, 54, 31], ⟨478, true, (132937/1000000)⟩⟩, ⟨.polynomial 28, [65, 31, 7, 57, 9, 55, 47], ⟨578, true, (30157/250000)⟩⟩, ⟨.polynomial 57, [65, 36, 28, 18, 27, 56, 43], ⟨279, true, (19547/125000)⟩⟩, ⟨.polynomial 58, [41, 39, 58, 23, 10, 57, 48], ⟨157, true, (25841/250000)⟩⟩, ⟨.polynomial 65, [50, 13, 58], ⟨127, false, (456303/1000000)⟩⟩, ⟨.polynomial 67, [69, 2, 26], ⟨259, true, (376671/1000000)⟩⟩, ⟨.polynomial 37, [60, 5, 57], ⟨148, true, (318937/1000000)⟩⟩]
def state60 : List Endpoint := [⟨148, true, (318937/1000000)⟩, ⟨259, true, (376671/1000000)⟩, ⟨127, false, (456303/1000000)⟩, ⟨157, true, (25841/250000)⟩, ⟨279, true, (19547/125000)⟩, ⟨578, true, (30157/250000)⟩, ⟨478, true, (132937/1000000)⟩, ⟨139, true, (117803/1000000)⟩] ++ state59
theorem checked60 : replayWithCorners facts clauses state59 steps60 = some state60 := by
  decide +kernel

def kept61 : List Endpoint := [⟨148, true, (318937/1000000)⟩, ⟨259, true, (376671/1000000)⟩, ⟨127, false, (456303/1000000)⟩, ⟨157, true, (25841/250000)⟩, ⟨279, true, (19547/125000)⟩, ⟨578, true, (30157/250000)⟩, ⟨478, true, (132937/1000000)⟩, ⟨139, true, (117803/1000000)⟩, ⟨129, true, (51231/500000)⟩, ⟨479, true, (4471/40000)⟩, ⟨347, true, (89789/500000)⟩, ⟨126, true, (77031/500000)⟩, ⟨278, true, (162959/500000)⟩, ⟨247, true, (163177/500000)⟩, ⟨247, false, (284443/500000)⟩, ⟨237, true, (58359/200000)⟩, ⟨56, true, (311733/1000000)⟩, ⟨14, true, (338659/1000000)⟩, ⟨13, true, (328909/1000000)⟩, ⟨249, true, (702197/1000000)⟩, ⟨124, true, (728637/1000000)⟩, ⟨35, true, (141129/200000)⟩, ⟨17, true, (152659/1000000)⟩, ⟨269, true, (36353/250000)⟩, ⟨679, true, (102347/1000000)⟩, ⟨38, true, (15419/50000)⟩, ⟨356, true, (171149/1000000)⟩, ⟨469, false, (156891/250000)⟩, ⟨158, false, (402681402763/500000000000)⟩, ⟨349, false, (824890843073/1000000000000)⟩, ⟨124, false, (17513131939/20000000000)⟩, ⟨35, false, (873443/1000000)⟩, ⟨28, false, (118068114733/220000000000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked61 : references state60 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 16, 17, 18, 19, 20, 21, 22, 23, 24, 30, 32, 33, 44, 46, 47, 49, 50, 53, 56, 57, 58, 60, 61, 64, 65, 67, 69, 70, 71, 73, 75, 76, 77, 79, 80, 81, 82, 83] = some kept61 := by decide +kernel

def steps61 : List Step := [⟨.barycentric ⟨(0,2,8), 6, 4,1, false⟩, [32, 39, 44, 48, 17, 20, 0], ⟨146, true, (393351/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [33, 40, 45, 49, 47, 14, 7], ⟨467, true, (70179/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [33, 28, 18, 49, 47, 9, 36], ⟨169, true, (25463/250000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 0,1, true⟩, [17, 1, 43, 45, 52, 20, 25], ⟨16, true, (2233/15625)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 1,6, false⟩, [33, 13, 40, 14, 41, 3, 1], ⟨167, true, (128789/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 2,1, true⟩, [32, 29, 14, 3, 25, 16, 13], ⟨127, true, (53443/250000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 0,3, false⟩, [34, 39, 11, 9, 27, 24, 31], ⟨37, true, (357329/1000000)⟩⟩, ⟨.polynomial 42, [47, 2], ⟨124, true, (728639/1000000)⟩⟩]
def state61 : List Endpoint := [⟨124, true, (728639/1000000)⟩, ⟨37, true, (357329/1000000)⟩, ⟨127, true, (53443/250000)⟩, ⟨167, true, (128789/1000000)⟩, ⟨16, true, (2233/15625)⟩, ⟨169, true, (25463/250000)⟩, ⟨467, true, (70179/500000)⟩, ⟨146, true, (393351/1000000)⟩] ++ kept61
theorem checked61 : replayWithCorners facts clauses kept61 steps61 = some state61 := by
  decide +kernel

def kept62 : List Endpoint := [⟨124, true, (728639/1000000)⟩, ⟨37, true, (357329/1000000)⟩, ⟨127, true, (53443/250000)⟩, ⟨16, true, (2233/15625)⟩, ⟨467, true, (70179/500000)⟩, ⟨259, true, (376671/1000000)⟩, ⟨127, false, (456303/1000000)⟩, ⟨279, true, (19547/125000)⟩, ⟨278, true, (162959/500000)⟩, ⟨237, true, (58359/200000)⟩, ⟨249, true, (702197/1000000)⟩, ⟨35, true, (141129/200000)⟩, ⟨269, true, (36353/250000)⟩, ⟨38, true, (15419/50000)⟩, ⟨124, false, (17513131939/20000000000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked62 : references state61 [0, 1, 2, 4, 6, 9, 10, 12, 20, 23, 27, 29, 31, 33, 38, 41, 42, 43, 45, 46, 48, 49, 50, 51, 52, 55, 58] = some kept62 := by decide +kernel

def steps62 : List Step := [⟨.polynomial 44, [25, 3, 18], ⟨13, true, (20557/62500)⟩⟩, ⟨.polynomial 2, [15, 3, 18], ⟨247, false, (113777/200000)⟩⟩, ⟨.polynomial 49, [24, 22, 6], ⟨247, true, (163179/500000)⟩⟩, ⟨.polynomial 63, [3, 23, 25, 5, 1], ⟨126, true, (154063/1000000)⟩⟩, ⟨.polynomial 15, [1, 19, 12, 21, 10], ⟨478, true, (132941/1000000)⟩⟩, ⟨.polynomial 33, [28, 1, 23], ⟨123, true, (340063/1000000)⟩⟩, ⟨.polynomial 37, [23, 1, 21], ⟨148, true, (318941/1000000)⟩⟩]
def state62 : List Endpoint := [⟨148, true, (318941/1000000)⟩, ⟨123, true, (340063/1000000)⟩, ⟨478, true, (132941/1000000)⟩, ⟨126, true, (154063/1000000)⟩, ⟨247, true, (163179/500000)⟩, ⟨247, false, (113777/200000)⟩, ⟨13, true, (20557/62500)⟩] ++ kept62
theorem checked62 : replayWithCorners facts clauses kept62 steps62 = some state62 := by
  decide +kernel

def factor0 : Polynomial := [(1,[2, 11]), (-1,[0, 2]), (1,[0, 10]), ((-15419/50000),[])]
def factor1 : Polynomial := [(1,[2]), (-1,[0, 2]), (1,[0, 4]), ((-141129/200000),[])]
def factor2 : Polynomial := [(1,[2, 5]), (-1,[0, 2]), ((-20557/62500),[])]
def factor3 : Polynomial := [(1,[2, 5]), (-1,[1, 5]), ((-340063/1000000),[])]
def factor4 : Polynomial := [(1,[13]), (-1,[1, 13]), (-1,[3, 12]), (1,[1, 3]), ((-702197/1000000),[])]
def factor5 : Polynomial := [(1,[5]), (-1,[1, 5]), (1,[1, 3]), ((-728639/1000000),[])]
def factor6 : Polynomial := [(1,[4, 13]), (-1,[1, 13]), (-1,[12]), (1,[1]), ((-376671/1000000),[])]
def factor7 : Polynomial := [(-1,[11]), (1,[2, 11]), (1,[3, 10]), (-1,[2, 3]), ((-93/1000),[])]
def factor8 : Polynomial := [(-1,[11]), (-1,[5, 10]), (1,[5]), (1,[3, 10]), ((-318941/1000000),[])]
def factor9 : Polynomial := [(1,[4, 13]), (1,[5, 12]), (-1,[4, 5]), (-1,[12]), ((-93/1000),[])]
def factor10 : Polynomial := [(1,[2, 7]), (-1,[1, 7]), ((-93/1000),[])]
def factor11 : Polynomial := [(-1,[2, 7]), (-1,[5, 6]), (1,[2, 5]), ((-93/1000),[])]
def factor12 : Polynomial := [(1,[6, 13]), (-1,[1, 13]), (-1,[7, 12]), (1,[1, 7]), ((-36353/250000),[])]
def factor13 : Polynomial := [(1,[2, 9]), (-1,[1, 9]), ((-58359/200000),[])]
def factor14 : Polynomial := [(1,[8, 13]), (-1,[1, 13]), (-1,[9, 12]), (1,[1, 9]), ((-19547/125000),[])]
def factor15 : Polynomial := [(-1,[9]), (-1,[5, 8]), (1,[5]), (1,[3, 8]), ((-93/1000),[])]
def factor16 : Polynomial := [(1,[6, 11]), (-1,[0, 6]), (-1,[7, 10]), (1,[0, 10]), ((-93/1000),[])]
def factor17 : Polynomial := [(1,[2, 9]), (-1,[0, 2]), (1,[0, 8]), ((-357329/1000000),[])]
def factor18 : Polynomial := [(1,[4, 9]), (-1,[1, 9]), (-1,[8]), (1,[1]), ((-93/1000),[])]
def factor19 : Polynomial := [(1,[2]),(-1,[4])]
def factor20 : Polynomial := [(1,[0, 2]), (-1,[0, 1]), ((-93/1000),[])]
def factor21 : Polynomial := [(1,[4]), (-1,[12]), (-1,[4, 5]), (1,[5, 12]), ((-93/1000),[])]
def factor22 : Polynomial := [(1,[4]),(-1,[3])]
def factor23 : Polynomial := [(1,[5, 12]), (-1,[0, 12]), ((-93/1000),[])]
def factor24 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor25 : Polynomial := [(1,[3]),(-1,[3,1]),(-93/250,[])]
def factor26 : Polynomial := [(-1,[0, 1]), (1,[0, 2]), ((-93/1000),[])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13, factor14, factor15, factor16, factor17, factor18, factor19, factor20, factor21, factor22, factor23, factor24, factor25, factor26]
theorem coordinateFactors_hold (p : MixedPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state62, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
  · have he := hb (⟨38, true, (15419/50000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,8) true hs (by decide) (by decide +kernel)
    change (((15419/50000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,8)) at he
    rw [← hsg] at he
    unfold factor0
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨35, true, (141129/200000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,5) true hs (by decide) (by decide +kernel)
    change (((141129/200000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,5)) at he
    rw [← hsg] at he
    unfold factor1
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨13, true, (20557/62500)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,1) true hs (by decide) (by decide +kernel)
    change (((20557/62500):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,1)) at he
    rw [← hsg] at he
    unfold factor2
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨123, true, (340063/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,1) true hs (by decide) (by decide +kernel)
    change (((340063/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,1)) at he
    rw [← hsg] at he
    unfold factor3
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨249, true, (702197/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,9) true hs (by decide) (by decide +kernel)
    change (((702197/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,9)) at he
    rw [← hsg] at he
    unfold factor4
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨124, true, (728639/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,1) true hs (by decide) (by decide +kernel)
    change (((728639/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,1)) at he
    rw [← hsg] at he
    unfold factor5
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨259, true, (376671/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,5,9) true hs (by decide) (by decide +kernel)
    change (((376671/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,5,9)) at he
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
  · have he := hb (⟨148, true, (318941/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,8) true hs (by decide) (by decide +kernel)
    change (((318941/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,8)) at he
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
  · have he := hb (⟨236, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,6)) at he
    rw [← hsg] at he
    unfold factor10
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨136, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,1,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,1,6)) at he
    rw [← hsg] at he
    unfold factor11
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨269, true, (36353/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,6,9) true hs (by decide) (by decide +kernel)
    change (((36353/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,6,9)) at he
    rw [← hsg] at he
    unfold factor12
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨237, true, (58359/200000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,7) true hs (by decide) (by decide +kernel)
    change (((58359/200000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,7)) at he
    rw [← hsg] at he
    unfold factor13
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨279, true, (19547/125000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,7,9) true hs (by decide) (by decide +kernel)
    change (((19547/125000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,7,9)) at he
    rw [← hsg] at he
    unfold factor14
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨147, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,7)) at he
    rw [← hsg] at he
    unfold factor15
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨68, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,6,8) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,6,8)) at he
    rw [← hsg] at he
    unfold factor16
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨37, true, (357329/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,7) true hs (by decide) (by decide +kernel)
    change (((357329/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,7)) at he
    rw [← hsg] at he
    unfold factor17
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨257, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,5,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,5,7)) at he
    rw [← hsg] at he
    unfold factor18
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.2.2
    unfold factor19
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.projected_budgets.2.t2
    unfold factor20
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t7
    unfold factor21
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.contact_order
    unfold factor22
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.projected_budgets.2.t8
    unfold factor23
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t1
    unfold factor24
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.simple_cap_costs.1
    unfold factor25
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    nlinarith only [he]
  · have he := hb (⟨23, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,3) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,3)) at he
    rw [← hsg] at he
    unfold factor26
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]

def terminalBox : Box := [((15531/125000),(498793/1000000)), ((123751/1000000),(121037/250000)), ((269633/500000),(174447/200000)), ((42453/100000),(174447/200000)), ((62551/125000),(174447/200000)), ((593677/1000000),(109469/125000)), ((269149/1000000),(642301/1000000)), ((15531/125000),(441529/1000000)), ((280113/1000000),(173683/250000)), ((13587/31250),(97731/125000)), ((722197/1000000),1), ((4517/31250),(55443/100000)), ((123751/1000000),(495767/1000000)), ((757903/1000000),1)]

def box0 : Box := [((124031/1000000),(2497/5000)), ((4947/40000),(48523/100000)), ((134507/250000),(873443/1000000)), ((849/2000),(873443/1000000)), ((250173/500000),(873443/1000000)), ((37009/62500),(875969/1000000)), ((268911/1000000),(321801/500000)), ((124031/1000000),(455549/1000000)), ((278943/1000000),(696347/1000000)), ((74423/200000),(195569/250000)), ((35557/50000),1), ((111/800),(31657/55000)), ((4947/40000),(124193/250000)), ((1201/1600),1)]
def cutGroup0 : List Cut := [⟨0,11,true,(111/800)⟩, ⟨1,2,true,(134507/250000)⟩, ⟨2,0,false,(2497/5000)⟩, ⟨3,1,false,(48523/100000)⟩, ⟨4,13,true,(1201/1600)⟩, ⟨5,5,true,(37009/62500)⟩, ⟨6,4,true,(250173/500000)⟩, ⟨6,12,false,(124193/250000)⟩]
theorem cutCheck0 : refineBox coordinateFactors BoundsRpmmpmpppmp.Stage1.terminalBox cutGroup0 = some box0 := by
  decide +kernel

def box1 : Box := [((124031/1000000),(2497/5000)), ((4947/40000),(48523/100000)), ((134507/250000),(873417/1000000)), ((849/2000),(873443/1000000)), ((250173/500000),(873443/1000000)), ((37009/62500),(875969/1000000)), ((269087/1000000),(643569/1000000)), ((62021/500000),(455549/1000000)), ((278943/1000000),(696347/1000000)), ((389193/1000000),(195569/250000)), ((717889/1000000),1), ((111/800),(111043/200000)), ((4947/40000),(124193/250000)), ((756369/1000000),1)]
def cutGroup1 : List Cut := [⟨7,2,false,(873417/1000000)⟩, ⟨7,10,true,(717889/1000000)⟩, ⟨8,11,false,(111043/200000)⟩, ⟨9,13,true,(756369/1000000)⟩, ⟨10,7,true,(62021/500000)⟩, ⟨11,6,false,(643569/1000000)⟩, ⟨12,6,true,(269087/1000000)⟩, ⟨13,9,true,(389193/1000000)⟩]
theorem cutCheck1 : refineBox coordinateFactors box0 cutGroup1 = some box1 := by
  decide +kernel

def box2 : Box := [((62021/500000),(2497/5000)), ((4947/40000),(48523/100000)), ((134507/250000),(873417/1000000)), ((849/2000),(873443/1000000)), ((250173/500000),(873417/1000000)), ((37009/62500),(437979/500000)), ((269087/1000000),(643569/1000000)), ((62021/500000),(442321/1000000)), ((280051/1000000),(139183/200000)), ((434261/1000000),(391131/500000)), ((717889/1000000),1), ((111/800),(111043/200000)), ((4947/40000),(124193/250000)), ((756369/1000000),1)]
def cutGroup2 : List Cut := [⟨14,8,true,(280051/1000000)⟩, ⟨15,9,false,(391131/500000)⟩, ⟨16,7,false,(442321/1000000)⟩, ⟨17,9,true,(434261/1000000)⟩, ⟨18,8,false,(139183/200000)⟩, ⟨19,4,false,(873417/1000000)⟩, ⟨20,0,true,(62021/500000)⟩, ⟨21,5,false,(437979/500000)⟩]
theorem cutCheck2 : refineBox coordinateFactors box1 cutGroup2 = some box2 := by
  decide +kernel

def box3 : Box := [((62021/500000),(249689/500000)), ((4947/40000),(485199/1000000)), ((21531/40000),(436219/500000)), ((849/2000),(873417/1000000)), ((250173/500000),(873417/1000000)), ((296093/500000),(437979/500000)), ((269087/1000000),(643569/1000000)), ((62021/500000),(442321/1000000)), ((280051/1000000),(139183/200000)), ((434261/1000000),(391131/500000)), ((717889/1000000),1), ((72181/500000),(111043/200000)), ((4947/40000),(248373/500000)), ((756369/1000000),1)]
def cutGroup3 : List Cut := [⟨22,3,false,(873417/1000000)⟩, ⟨0,11,true,(72181/500000)⟩, ⟨1,2,true,(21531/40000)⟩, ⟨2,0,false,(249689/500000)⟩, ⟨3,1,false,(485199/1000000)⟩, ⟨5,5,true,(296093/500000)⟩, ⟨6,12,false,(248373/500000)⟩, ⟨7,2,false,(436219/500000)⟩]
theorem cutCheck3 : refineBox coordinateFactors box2 cutGroup3 = some box3 := by
  decide +kernel

def box4 : Box := [((62021/500000),(249689/500000)), ((4947/40000),(485199/1000000)), ((21531/40000),(436219/500000)), ((849/2000),(873417/1000000)), ((250173/500000),(873417/1000000)), ((296093/500000),(437979/500000)), ((269087/1000000),(160641/250000)), ((31051/250000),(221119/500000)), ((280051/1000000),(139183/200000)), ((434673/1000000),(782247/1000000)), ((721069/1000000),1), ((72181/500000),(111037/200000)), ((4947/40000),(248373/500000)), ((75641/100000),1)]
def cutGroup4 : List Cut := [⟨7,10,true,(721069/1000000)⟩, ⟨8,11,false,(111037/200000)⟩, ⟨9,13,true,(75641/100000)⟩, ⟨10,7,true,(31051/250000)⟩, ⟨11,6,false,(160641/250000)⟩, ⟨15,9,false,(782247/1000000)⟩, ⟨16,7,false,(221119/500000)⟩, ⟨17,9,true,(434673/1000000)⟩]
theorem cutCheck4 : refineBox coordinateFactors box3 cutGroup4 = some box4 := by
  decide +kernel

def box5 : Box := [((31051/250000),(249689/500000)), ((123737/1000000),(485199/1000000)), ((21531/40000),(436219/500000)), ((42453/100000),(436219/500000)), ((250173/500000),(436219/500000)), ((296093/500000),(218949/250000)), ((269087/1000000),(160641/250000)), ((31051/250000),(221119/500000)), ((280051/1000000),(347941/500000)), ((434673/1000000),(782247/1000000)), ((721069/1000000),1), ((72181/500000),(111037/200000)), ((123737/1000000),(248373/500000)), ((75641/100000),1)]
def cutGroup5 : List Cut := [⟨18,8,false,(347941/500000)⟩, ⟨19,4,false,(436219/500000)⟩, ⟨20,0,true,(31051/250000)⟩, ⟨21,5,false,(218949/250000)⟩, ⟨23,12,true,(123737/1000000)⟩, ⟨24,1,true,(123737/1000000)⟩, ⟨22,3,false,(436219/500000)⟩, ⟨25,3,true,(42453/100000)⟩]
theorem cutCheck5 : refineBox coordinateFactors box4 cutGroup5 = some box5 := by
  decide +kernel

def box6 : Box := [((24843/200000),(498793/1000000)), ((123737/1000000),(121037/250000)), ((269633/500000),(436219/500000)), ((42453/100000),(436219/500000)), ((62551/125000),(436219/500000)), ((593677/1000000),(218949/250000)), ((269087/1000000),(160641/250000)), ((31051/250000),(221119/500000)), ((280051/1000000),(347941/500000)), ((434673/1000000),(782247/1000000)), ((721069/1000000),1), ((4517/31250),(111037/200000)), ((123737/1000000),(495767/1000000)), ((75641/100000),1)]
def cutGroup6 : List Cut := [⟨26,0,true,(24843/200000)⟩, ⟨0,11,true,(4517/31250)⟩, ⟨1,2,true,(269633/500000)⟩, ⟨2,0,false,(498793/1000000)⟩, ⟨3,1,false,(121037/250000)⟩, ⟨5,5,true,(593677/1000000)⟩, ⟨6,4,true,(62551/125000)⟩, ⟨6,12,false,(495767/1000000)⟩]
theorem cutCheck6 : refineBox coordinateFactors box5 cutGroup6 = some box6 := by
  decide +kernel

def box7 : Box := [((24843/200000),(498793/1000000)), ((123737/1000000),(121037/250000)), ((269633/500000),(174447/200000)), ((42453/100000),(436219/500000)), ((62551/125000),(436219/500000)), ((593677/1000000),(175157/200000)), ((269149/1000000),(642301/1000000)), ((15531/125000),(221119/500000)), ((280051/1000000),(347941/500000)), ((434673/1000000),(782247/1000000)), ((722197/1000000),1), ((4517/31250),(55443/100000)), ((123737/1000000),(495767/1000000)), ((757903/1000000),1)]
def cutGroup7 : List Cut := [⟨7,2,false,(174447/200000)⟩, ⟨7,10,true,(722197/1000000)⟩, ⟨8,11,false,(55443/100000)⟩, ⟨9,5,false,(175157/200000)⟩, ⟨9,13,true,(757903/1000000)⟩, ⟨10,7,true,(15531/125000)⟩, ⟨11,6,false,(642301/1000000)⟩, ⟨12,6,true,(269149/1000000)⟩]
theorem cutCheck7 : refineBox coordinateFactors box6 cutGroup7 = some box7 := by
  decide +kernel

def box8 : Box := [((15531/125000),(498793/1000000)), ((123737/1000000),(121037/250000)), ((269633/500000),(174447/200000)), ((42453/100000),(436219/500000)), ((62551/125000),(174447/200000)), ((593677/1000000),(109469/125000)), ((269149/1000000),(642301/1000000)), ((15531/125000),(441529/1000000)), ((280113/1000000),(173683/250000)), ((13587/31250),(97731/125000)), ((722197/1000000),1), ((4517/31250),(55443/100000)), ((123737/1000000),(495767/1000000)), ((757903/1000000),1)]
def cutGroup8 : List Cut := [⟨14,8,true,(280113/1000000)⟩, ⟨15,9,false,(97731/125000)⟩, ⟨16,7,false,(441529/1000000)⟩, ⟨17,9,true,(13587/31250)⟩, ⟨18,8,false,(173683/250000)⟩, ⟨19,4,false,(174447/200000)⟩, ⟨20,0,true,(15531/125000)⟩, ⟨21,5,false,(109469/125000)⟩]
theorem cutCheck8 : refineBox coordinateFactors box7 cutGroup8 = some box8 := by
  decide +kernel

def cutGroup9 : List Cut := [⟨23,12,true,(123751/1000000)⟩, ⟨24,1,true,(123751/1000000)⟩, ⟨22,3,false,(174447/200000)⟩]
theorem cutCheck9 : refineBox coordinateFactors box8 cutGroup9 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : MixedPlacement a h b c e f X) (hbox : BoundsRpmmpmpppmp.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state62, e.Holds (areaVars W)) :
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

theorem phaseOne_box (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 1 5)
    (hbox : BoundsRpmmpmpppmp.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds false (Bracket.eval W (0,5,7)))
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAEQ : OrientHolds true (Bracket.eval W (0,4,7)))
    (hAPR : OrientHolds true (Bracket.eval W (0,6,8)))
    (hBEP : OrientHolds true (Bracket.eval W (2,4,6)))
    (hBFP : OrientHolds false (Bracket.eval W (2,5,6)))
    (hCQS : OrientHolds true (Bracket.eval W (3,7,9)))
    (hHQR : OrientHolds false (Bracket.eval W (1,7,8))) : terminalBox.Holds (coords a h b c e f X) := by
  have hs := signs_hold p hc hbox hEHQ hAFP hAFQ hACP hAEP hAEQ hAPR hBEP hBFP hCQS hHQR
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
  have hstate13 := replayWithCorners_sound hs hx hr hstate12 checked13
  have hstate14 := replayWithCorners_sound hs hx hr hstate13 checked14
  have hkept15 := retain_endpoints hstate14 retainChecked15
  have hstate15 := replayWithCorners_sound hs hx hr hkept15 checked15
  have hstate16 := replayWithCorners_sound hs hx hr hstate15 checked16
  have hstate17 := replayWithCorners_sound hs hx hr hstate16 checked17
  have hkept18 := retain_endpoints hstate17 retainChecked18
  have hstate18 := replayWithCorners_sound hs hx hr hkept18 checked18
  have hstate19 := replayWithCorners_sound hs hx hr hstate18 checked19
  have hstate20 := replayWithCorners_sound hs hx hr hstate19 checked20
  have hstate21 := replayWithCorners_sound hs hx hr hstate20 checked21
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
  have hkept40 := retain_endpoints hstate39 retainChecked40
  have hstate40 := replayWithCorners_sound hs hx hr hkept40 checked40
  have hstate41 := replayWithCorners_sound hs hx hr hstate40 checked41
  have hstate42 := replayWithCorners_sound hs hx hr hstate41 checked42
  have hstate43 := replayWithCorners_sound hs hx hr hstate42 checked43
  have hstate44 := replayWithCorners_sound hs hx hr hstate43 checked44
  have hstate45 := replayWithCorners_sound hs hx hr hstate44 checked45
  have hkept46 := retain_endpoints hstate45 retainChecked46
  have hstate46 := replayWithCorners_sound hs hx hr hkept46 checked46
  have hstate47 := replayWithCorners_sound hs hx hr hstate46 checked47
  have hstate48 := replayWithCorners_sound hs hx hr hstate47 checked48
  have hstate49 := replayWithCorners_sound hs hx hr hstate48 checked49
  have hstate50 := replayWithCorners_sound hs hx hr hstate49 checked50
  have hkept51 := retain_endpoints hstate50 retainChecked51
  have hstate51 := replayWithCorners_sound hs hx hr hkept51 checked51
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
  have hkept62 := retain_endpoints hstate61 retainChecked62
  have hstate62 := replayWithCorners_sound hs hx hr hkept62 checked62
  exact coordinate_bounds p hbox hs hstate62


end Stage0

namespace Stage1

def facts : List SFact := [Bracket.fact (5,2,7) false, Bracket.fact (7,9,4) false, Bracket.fact (6,9,3) false, Bracket.fact (6,8,2) false, Bracket.fact (7,8,5) true, Bracket.fact (6,9,8) false, Bracket.fact (7,0,8) true, Bracket.fact (1,6,8) true, Bracket.fact (7,0,9) false, Bracket.fact (2,7,4) false, Bracket.fact (5,6,8) true, Bracket.fact (4,6,9) false, Bracket.fact (4,1,6) true, Bracket.fact (2,7,8) false, Bracket.fact (2,1,7) false, Bracket.fact (0,6,9) true, Bracket.fact (0,3,7) true, Bracket.fact (4,1,7) true, Bracket.fact (0,5,6) false, Bracket.fact (0,5,7) false, Bracket.fact (0,3,6) true, Bracket.fact (0,4,6) false, Bracket.fact (0,4,7) true, Bracket.fact (0,6,8) true, Bracket.fact (2,4,6) true, Bracket.fact (2,5,6) false, Bracket.fact (3,7,9) true, Bracket.fact (1,7,8) false] ++ base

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
    (hBEP : OrientHolds true (Bracket.eval W (2,4,6)))
    (hBFP : OrientHolds false (Bracket.eval W (2,5,6)))
    (hCQS : OrientHolds true (Bracket.eval W (3,7,9)))
    (hHQR : OrientHolds false (Bracket.eval W (1,7,8))) : AllHold (SFact.Holds W) facts := by
  have hP := p.lower_in_radial_octagon
  have hQ := p.upper_in_radial_octagon
  let tb0 := Bracket.fact (4,1,7) true :: Bracket.fact (0,5,6) false :: Bracket.fact (0,5,7) false :: Bracket.fact (0,3,6) true :: Bracket.fact (0,4,6) false :: Bracket.fact (0,4,7) true :: Bracket.fact (0,6,8) true :: Bracket.fact (2,4,6) true :: Bracket.fact (2,5,6) false :: Bracket.fact (3,7,9) true :: Bracket.fact (1,7,8) false :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) true hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) false hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,7) false hAFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,3,6) true hACP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,6) false hAEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,7) true hAEQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,8) true hAPR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,4,6) true hBEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,5,6) false hBFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,7,9) true hCQS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (1,7,8) false hHQR, base_holds p hc⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  have hf0 : SFact.Holds W (Bracket.fact (0,3,7) true) := by
    apply Bracket.fact_intro (0,3,7) true
    have hl := p.domain.abs_clearance (a := 0) (b := 3) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 7 false
            [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((-41943756747/500000000000))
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
            [(-1,[6, 13]), (1,[0, 6]), (1,[7, 12]), (-1,[0, 12])] ((-3312540017/250000000000))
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
            [(-1,[1, 9]), (-1,[5, 8]), (1,[1, 5])] ((-3976968089/125000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb3 := (Bracket.fact (2,1,7) false) :: tb2
  have ht3 : AllHold (SFact.Holds W) tb3 :=
    List.forall_mem_cons.mpr ⟨hf2,ht2⟩
  have hf3 : SFact.Holds W (Bracket.fact (2,7,8) false) := by
    apply Bracket.fact_intro (2,7,8) false
    have hl := p.domain.abs_clearance (a := 2) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 7 8 true
            [(1,[8, 11]), (-1,[1, 11]), (-1,[9, 10]), (1,[1, 9])] ((28187125083/500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb4 := (Bracket.fact (2,7,8) false) :: tb3
  have ht4 : AllHold (SFact.Holds W) tb4 :=
    List.forall_mem_cons.mpr ⟨hf3,ht3⟩
  have hf4 : SFact.Holds W (Bracket.fact (4,1,6) true) := by
    apply Bracket.fact_intro (4,1,6) true
    have hl := p.domain.abs_clearance (a := 4) (b := 1) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 1 6 false
            [(1,[7]), (1,[5, 6]), (-1,[5]), (-1,[3, 6])] ((-43504712753/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb5 := (Bracket.fact (4,1,6) true) :: tb4
  have ht5 : AllHold (SFact.Holds W) tb5 :=
    List.forall_mem_cons.mpr ⟨hf4,ht4⟩
  have hf5 : SFact.Holds W (Bracket.fact (4,6,9) false) := by
    apply Bracket.fact_intro (4,6,9) false
    have hl := p.domain.abs_clearance (a := 4) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 6 9 true
            [(1,[6, 13]), (-1,[3, 6]), (-1,[13]), (-1,[7, 12]), (1,[7]), (1,[3, 12])] ((-13043978997/125000000000))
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
            [(-1,[6, 11]), (1,[6]), (1,[4, 11]), (1,[7, 10]), (-1,[4, 7]), (-1,[10])] ((7236096549/250000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb7 := (Bracket.fact (5,6,8) true) :: tb6
  have ht7 : AllHold (SFact.Holds W) tb7 :=
    List.forall_mem_cons.mpr ⟨hf6,ht6⟩
  let tb15 := (Bracket.fact (6,9,3) false) :: (Bracket.fact (6,8,2) false) :: (Bracket.fact (7,8,5) true) :: (Bracket.fact (6,9,8) false) :: (Bracket.fact (7,0,8) true) :: (Bracket.fact (1,6,8) true) :: (Bracket.fact (7,0,9) false) :: (Bracket.fact (2,7,4) false) :: tb7
  have ht15 : AllHold (SFact.Holds W) tb15 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨4, .hull 5, .central true, .hull 4, false, false⟩, ⟨6, .central true, .hull 2, .hull 3, false, false⟩, ⟨3, .central false, .hull 4, .hull 5, false, true⟩, ⟨3, .hull 5, .central true, .hull 4, false, true⟩, ⟨3, .central false, .hull 3, .hull 5, false, false⟩, ⟨5, .hull 6, .central true, .hull 5, false, true⟩, ⟨1, .central false, .hull 2, .hull 3, false, false⟩, ⟨2, .central false, .hull 4, .hull 5, false, false⟩]) ht7 (by rfl)
  let tb16 := (Bracket.fact (7,9,4) false) :: tb15
  have ht16 : AllHold (SFact.Holds W) tb16 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨4, .central true, .hull 2, .hull 3, false, false⟩]) ht15 (by rfl)
  have hf16 : SFact.Holds W (Bracket.fact (5,2,7) false) := by
    have hp : InTriangle (W 6) (W 5) (W 2) (W 4) := ⟨Bracket.read_sound (b := (5,2,6)) (sg := true) ht16 (by decide), Bracket.read_sound (b := (2,4,6)) (sg := true) ht16 (by decide), Bracket.read_sound (b := (4,5,6)) (sg := true) ht16 (by decide)⟩
    have hout : ¬ InTriangle (W 7) (W 5) (W 2) (W 4) := by
      intro hq
      have hc := p.two_triangle_cost (i := 5) (j := 1) (k := 4) (by decide) (by decide) (by decide) hp hq
      have hcap := p.long_triangle_caps.2.1
      rw [← sarea_cycle (V 5) (V 1) (V 4)] at hc
      exact (hcap.trans (by norm_num : (69/100:ℝ) < 347/500)).not_ge hc
    have h := negative_of_triangle_outside hout
      (p.actual_noncollinear 5 2 7 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (2,4,7)) (sg := true) ht16 (by decide)) (Bracket.read_sound (b := (4,5,7)) (sg := true) ht16 (by decide))
    apply Bracket.fact_intro (5,2,7) false
    exact h
  let tb17 := (Bracket.fact (5,2,7) false) :: tb16
  have ht17 : AllHold (SFact.Holds W) tb17 :=
    List.forall_mem_cons.mpr ⟨hf16,ht16⟩
  exact ht17

def seeds : List Endpoint := [⟨158, false, (159614504451/200000000000)⟩, ⟨148, false, (728668033151/1000000000000)⟩, ⟨359, false, (187121/250000)⟩, ⟨135, false, (174447/200000)⟩, ⟨349, false, (32926429041/40000000000)⟩, ⟨134, false, (436927700739/500000000000)⟩, ⟨128, false, (417994040589/500000000000)⟩, ⟨259, false, (187121/250000)⟩, ⟨249, false, (876249/1000000)⟩, ⟨124, false, (875316767733/1000000000000)⟩, ⟨245, false, (69/100)⟩, ⟨239, false, (187121/250000)⟩, ⟨123, false, (20483948749/31250000000)⟩, ⟨235, false, (187121/250000)⟩, ⟨15, false, (8193601143/12500000000)⟩, ⟨14, false, (46969/62500)⟩, ⟨45, false, (69/100)⟩, ⟨38, false, (109464307739/200000000000)⟩, ⟨13, false, (8193601143/12500000000)⟩, ⟨35, false, (174447/200000)⟩, ⟨34, false, (82452218287/100000000000)⟩, ⟨28, false, (131432385569/250000000000)⟩, ⟨25, false, (677723078991/1000000000000)⟩, ⟨24, false, (84949274677/125000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨156, true, (279/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨148, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨456, true, (4029222593/40000000000)⟩, ⟨145, true, (15750991867/125000000000)⟩, ⟨379, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (31577251799/62500000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (89228213291/200000000000)⟩, ⟨345, true, (25553/200000)⟩, ⟨278, true, (279/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨259, true, (279/1000)⟩, ⟨258, true, (279/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨125, true, (347363597789/1000000000000)⟩, ⟨249, true, (347/500)⟩, ⟨248, true, (93/1000)⟩, ⟨247, true, (279/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨239, true, (279/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (279/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨56, true, (279/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨14, true, (279/1000)⟩, ⟨39, true, (279/1000)⟩, ⟨38, true, (279/1000)⟩, ⟨37, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨35, true, (347/500)⟩, ⟨28, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (279/1000)⟩]
theorem seeds_hold (p : MixedPlacement a h b c e f X) (hbox : Stage0.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (5,1,8) true (159614504451/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 1 8 true
              [(-1,[4, 11]), (-1,[5, 10]), (1,[4, 5]), (1,[10])] ((159614504451/200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,1,8) true (728668033151/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 1 8 true
              [(-1,[11]), (-1,[5, 10]), (1,[5]), (1,[3, 10])] ((728668033151/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,9) true (187121/250000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 9 true
              [(1,[4, 13]), (-1,[2, 13]), (-1,[12]), (1,[2])] ((187121/250000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,1) true (174447/200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 1 true
              [(1,[4, 5]), (-1,[2, 5]), (1,[2])] ((174447/200000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,9) true (32926429041/40000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 9 true
              [(1,[13]), (-1,[2, 13]), (-1,[3, 12]), (1,[2, 3])] ((32926429041/40000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,1) true (436927700739/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 1 true
              [(1,[5]), (-1,[2, 5]), (1,[2, 3])] ((436927700739/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,1,8) false (417994040589/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 1 8 false
              [(1,[1, 11]), (1,[5, 10]), (-1,[1, 5])] ((417994040589/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,9) true (187121/250000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 5 9 true
              [(1,[4, 13]), (-1,[1, 13]), (-1,[12]), (1,[1])] ((187121/250000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,9) true (876249/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 9 true
              [(1,[13]), (-1,[1, 13]), (-1,[3, 12]), (1,[1, 3])] ((876249/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,1) true (875316767733/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 1 true
              [(1,[5]), (-1,[1, 5]), (1,[1, 3])] ((875316767733/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,5) true (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cap_seed hs (2,3,9) true (187121/250000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 3 9 true
              [(1,[2, 13]), (-1,[1, 13])] ((187121/250000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,1) true (20483948749/31250000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 3 1 true
              [(1,[2, 5]), (-1,[1, 5])] ((20483948749/31250000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,5) true (187121/250000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 3 5 true
              [(1,[2]), (-1,[1])] ((187121/250000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,1) true (8193601143/12500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 5 1 true
              [(1,[4, 5]), (-1,[0, 4])] ((8193601143/12500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,1) true (46969/62500) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 4 1 true
              [(1,[5]), (-1,[0])] ((46969/62500))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,5) true (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cap_seed hs (0,3,8) true (109464307739/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 8 true
              [(1,[2, 11]), (-1,[0, 2]), (1,[0, 10])] ((109464307739/200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,1) true (8193601143/12500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 1 true
              [(1,[2, 5]), (-1,[0, 2])] ((8193601143/12500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,5) true (174447/200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 5 true
              [(1,[2]), (-1,[0, 2]), (1,[0, 4])] ((174447/200000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,4) true (82452218287/100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 4 true
              [(1,[2, 3]), (-1,[0, 2]), (1,[0])] ((82452218287/100000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,8) true (131432385569/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 8 true
              [(1,[1, 11]), (-1,[0, 1]), (1,[0, 10])] ((131432385569/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,5) true (677723078991/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 5 true
              [(1,[1]), (-1,[0, 1]), (1,[0, 4])] ((677723078991/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,4) true (84949274677/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 4 true
              [(1,[1, 3]), (-1,[0, 1]), (1,[0])] ((84949274677/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cost_seed p.domain hs (6,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,6) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (4,5,6) true (4029222593/40000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 5 6 false
              [(-1,[4, 7]), (1,[3, 4]), (1,[7]), (1,[6]), (-1,[]), (-1,[3, 6])] ((-4029222593/40000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (4,5,1) true (15750991867/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 5 1 false
              [(-1,[4, 5]), (1,[3, 4]), (1,[5]), (-1,[])] ((-15750991867/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,5,1) true (31577251799/62500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 1 false
              [(-1,[4, 5]), (1,[2, 5]), (-1,[2])] ((-31577251799/62500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,4,1) true (89228213291/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 1 false
              [(-1,[5]), (1,[2, 5]), (-1,[2, 3])] ((-89228213291/200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,4,5) true (25553/200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 5 false
              [(-1,[]), (1,[2]), (1,[3, 4]), (-1,[2, 3])] ((-25553/200000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,7,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,5,1) true (347363597789/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 5 1 false
              [(-1,[4, 5]), (1,[1, 5]), (-1,[1])] ((-347363597789/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,4,9) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,1) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,1) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,6) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,8) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,1) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,5) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,8) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def rel : Relation := Relation.fan (0,3,5) 6
def clause : Clause := [[(1,[35]), (-1,[36]), (-1,[356]), (-1,[56])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C0

namespace C1
def rel : Relation := Relation.fan (2,4,5) 6
def clause : Clause := [[(1,[245]), (-1,[246]), (-1,[456]), (-1,[256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.fan (2,4,1) 7
def clause : Clause := [[(1,[124]), (-1,[247]), (-1,[147]), (-1,[127])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.fan (2,4,9) 6
def clause : Clause := [[(1,[249]), (-1,[246]), (-1,[469]), (-1,[269])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨2,3,4,1,8⟩
def clause : Clause := [[(1,[234, 128]), (-1,[123, 248]), (-1,[238, 124])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨2,4,5,1,6⟩
def clause : Clause := [[(1,[245, 126]), (-1,[124, 256]), (-1,[246, 125])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨2,4,5,6,9⟩
def clause : Clause := [[(1,[245, 269]), (-1,[246, 259]), (-1,[249, 256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨3,0,4,5,8⟩
def clause : Clause := [[(1,[34, 358]), (-1,[35, 348]), (-1,[38, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨3,0,5,1,6⟩
def clause : Clause := [[(-1,[35, 136]), (1,[13, 356]), (-1,[36, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨3,0,5,1,8⟩
def clause : Clause := [[(1,[35, 138]), (-1,[13, 358]), (-1,[38, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨4,2,3,1,7⟩
def clause : Clause := [[(-1,[234, 147]), (1,[124, 347]), (-1,[247, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.plucker ⟨4,2,3,1,8⟩
def clause : Clause := [[(-1,[234, 148]), (-1,[124, 348]), (1,[248, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.plucker ⟨1,0,2,4,9⟩
def clause : Clause := [[(-1,[12, 149]), (1,[14, 129]), (-1,[19, 124])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.plucker ⟨1,0,3,5,9⟩
def clause : Clause := [[(-1,[13, 159]), (1,[15, 139]), (-1,[19, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.plucker ⟨6,0,3,5,1⟩
def clause : Clause := [[(-1,[36, 156]), (-1,[56, 136]), (1,[16, 356])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.plucker ⟨7,2,4,1,8⟩
def clause : Clause := [[(-1,[247, 178]), (1,[127, 478]), (-1,[278, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.plucker ⟨9,2,4,5,1⟩
def clause : Clause := [[(-1,[249, 159]), (1,[259, 149]), (-1,[129, 459])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.six 0 6 2 4 1 8
def clause : Clause := [[(-1,[124, 68]), (-1,[148, 26]), (1,[128, 46]), (-1,[248, 16])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.six 2 4 3 1 7 9
def clause : Clause := [[(1,[137, 249]), (-1,[179, 234]), (-1,[379, 124]), (-1,[139, 247])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.six 2 5 0 3 1 6
def clause : Clause := [[(-1,[13, 256]), (-1,[136, 25]), (1,[16, 235]), (-1,[36, 125])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.six 3 1 2 4 5 6
def clause : Clause := [[(-1,[245, 136]), (1,[456, 123]), (-1,[256, 134]), (-1,[246, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.six 3 1 2 4 6 7
def clause : Clause := [[(-1,[246, 137]), (1,[467, 123]), (-1,[267, 134]), (-1,[247, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.six 3 1 2 5 6 8
def clause : Clause := [[(-1,[256, 138]), (1,[568, 123]), (-1,[268, 135]), (-1,[258, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.six 3 6 2 4 1 8
def clause : Clause := [[(-1,[124, 368]), (-1,[148, 236]), (1,[128, 346]), (-1,[248, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.six 3 6 2 4 1 9
def clause : Clause := [[(1,[124, 369]), (-1,[149, 236]), (-1,[129, 346]), (-1,[249, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.six 3 7 2 4 1 9
def clause : Clause := [[(-1,[124, 379]), (-1,[149, 237]), (-1,[129, 347]), (1,[249, 137])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.six 3 9 0 2 5 7
def clause : Clause := [[(-1,[25, 379]), (-1,[257, 39]), (-1,[57, 239]), (1,[27, 359])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.six 4 1 2 3 7 9
def clause : Clause := [[(-1,[237, 149]), (-1,[379, 124]), (1,[279, 134]), (-1,[239, 147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.six 4 1 2 5 7 8
def clause : Clause := [[(-1,[257, 148]), (1,[578, 124]), (-1,[278, 145]), (-1,[258, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.six 6 9 2 4 1 7
def clause : Clause := [[(-1,[124, 679]), (-1,[147, 269]), (1,[127, 469]), (-1,[247, 169])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.affine (0,2,4,6)
def clause : Clause := [[(1,[24]), (-1,[46]), (-1,[26]), (-1,[246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.affine (0,3,1,6)
def clause : Clause := [[(1,[13]), (-1,[16]), (-1,[36]), (-1,[136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.affine (2,3,5,6)
def clause : Clause := [[(1,[235]), (-1,[256]), (-1,[236]), (-1,[356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.affine (2,3,1,6)
def clause : Clause := [[(1,[123]), (-1,[126]), (-1,[236]), (-1,[136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.affine (2,4,5,6)
def clause : Clause := [[(1,[245]), (-1,[256]), (-1,[246]), (-1,[456])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.affine (2,4,6,7)
def clause : Clause := [[(-1,[246]), (-1,[267]), (1,[247]), (-1,[467])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.affine (2,5,6,8)
def clause : Clause := [[(-1,[256]), (-1,[268]), (1,[258]), (-1,[568])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.affine (4,1,7,8)
def clause : Clause := [[(-1,[147]), (-1,[478]), (1,[148]), (-1,[178])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C37

namespace C38
def rel : Relation := Relation.affine (5,1,7,8)
def clause : Clause := [[(-1,[157]), (-1,[578]), (1,[158]), (-1,[178])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C38

namespace C39
def rel : Relation := Relation.supportPent (2,3,8,4,5) true
def clause : Clause := [(rel.index facts true).getD []]
end C39

namespace C40
def terms : SignedPoly := earSupportTerms (0,5,4,8,3) false (20164/15625)
def clause : Clause := [(terms.index facts).getD []]
end C40

namespace C41
def terms : SignedPoly := [((-10137/20000),[]), (1,[(0,3,5)]), (1,[(3,6,7)]), (1,[(5,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C41

namespace C42
def terms : SignedPoly := [((-10137/20000),[]), (1,[(4,1,2)]), (-1,[(1,6,7)]), (-1,[(2,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C42

namespace C43
def terms : SignedPoly := [((-10137/20000),[]), (1,[(4,9,2)]), (-1,[(9,6,7)]), (-1,[(2,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C43

namespace C44
def rel : Relation := Relation.fan (0,3,1) 6
def clause : Clause := [[(1,[13]), (-1,[36]), (-1,[136]), (-1,[16])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C44

namespace C45
def rel : Relation := Relation.fan (0,3,8) 6
def clause : Clause := [[(1,[38]), (-1,[36]), (-1,[368]), (-1,[68])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C45

namespace C46
def rel : Relation := Relation.fan (0,4,1) 7
def clause : Clause := [[(1,[14]), (-1,[47]), (-1,[147]), (-1,[17])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C46

namespace C47
def rel : Relation := Relation.fan (0,5,6) 7
def clause : Clause := [[(1,[56]), (-1,[57]), (-1,[567]), (-1,[67])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C47

namespace C48
def rel : Relation := Relation.fan (2,3,7) 6
def clause : Clause := [[(1,[237]), (-1,[236]), (-1,[367]), (-1,[267])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C48

namespace C49
def rel : Relation := Relation.fan (2,4,7) 6
def clause : Clause := [[(1,[247]), (-1,[246]), (-1,[467]), (-1,[267])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C49

namespace C50
def rel : Relation := Relation.fan (2,5,1) 7
def clause : Clause := [[(1,[125]), (-1,[257]), (-1,[157]), (-1,[127])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C50

namespace C51
def rel : Relation := Relation.fan (2,5,8) 6
def clause : Clause := [[(1,[258]), (-1,[256]), (-1,[568]), (-1,[268])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C51

namespace C52
def rel : Relation := Relation.fan (2,5,9) 7
def clause : Clause := [[(1,[259]), (-1,[257]), (-1,[579]), (-1,[279])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C52

namespace C53
def rel : Relation := Relation.fan (2,7,8) 6
def clause : Clause := [[(1,[278]), (-1,[267]), (-1,[678]), (-1,[268])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C53

namespace C54
def rel : Relation := Relation.fan (4,1,8) 7
def clause : Clause := [[(1,[148]), (-1,[147]), (-1,[178]), (-1,[478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C54

namespace C55
def rel : Relation := Relation.fan (5,6,9) 7
def clause : Clause := [[(1,[569]), (-1,[567]), (-1,[679]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C55

namespace C56
def rel : Relation := Relation.plucker ⟨4,2,1,7,8⟩
def clause : Clause := [[(1,[124, 478]), (-1,[247, 148]), (-1,[248, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C56

namespace C57
def rel : Relation := Relation.six 4 1 2 6 7 9
def clause : Clause := [[(-1,[267, 149]), (-1,[679, 124]), (1,[279, 146]), (-1,[269, 147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C57

namespace C58
def rel : Relation := Relation.six 1 7 2 4 5 9
def clause : Clause := [[(-1,[245, 179]), (-1,[459, 127]), (-1,[259, 147]), (1,[249, 157])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C58

namespace C59
def rel : Relation := Relation.affine (2,5,1,7)
def clause : Clause := [[(1,[125]), (-1,[127]), (-1,[257]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C59

namespace C60
def rel : Relation := Relation.supportPent (2,3,8,4,7) true
def clause : Clause := [(rel.index facts true).getD []]
end C60

namespace C61
def rel : Relation := Relation.fan (2,3,1) 6
def clause : Clause := [[(1,[123]), (-1,[236]), (-1,[136]), (-1,[126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C61

namespace C62
def rel : Relation := Relation.plucker ⟨2,4,1,6,7⟩
def clause : Clause := [[(-1,[124, 267]), (-1,[246, 127]), (1,[247, 126])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C62

namespace C63
def rel : Relation := Relation.affine (2,4,1,7)
def clause : Clause := [[(1,[124]), (-1,[127]), (-1,[247]), (-1,[147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C63

namespace C64
def rel : Relation := Relation.plucker ⟨5,0,2,3,7⟩
def clause : Clause := [[(1,[25, 357]), (-1,[35, 257]), (-1,[57, 235])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C64

namespace C65
def rel : Relation := Relation.plucker ⟨4,2,1,7,9⟩
def clause : Clause := [[(1,[124, 479]), (-1,[247, 149]), (-1,[249, 147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C65

namespace C66
def rel : Relation := Relation.affine (2,5,7,9)
def clause : Clause := [[(-1,[257]), (-1,[279]), (1,[259]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C66

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause, C63.clause, C64.clause, C65.clause, C66.clause]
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
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel true (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel true (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel true (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel false (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel false (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel false (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel false (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel false (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel false (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel true (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel false (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel false (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel true (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel false (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel true (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel false (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel true (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel false (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel false (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel true (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel true (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel false (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel true (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel true (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel true (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel true (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel true (by decide) (by decide +kernel)),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel true (by decide) (by decide +kernel)),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel false (by decide) (by decide +kernel)),
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel true (by decide) (by decide +kernel)),
    (by rw [← C37.index_eq]; exact equation_clause hs C37.rel false (by decide) (by decide +kernel)),
    (by rw [← C38.index_eq]; exact equation_clause hs C38.rel false (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (2,3,8,4,5) true (by decide +kernel) (by decide +kernel),
    ear_support_clause hs 0 5 4 8 3 false (66/125) (38/125) (38/125) (20164/15625) (by decide +kernel) (by norm_num)
      (square_floor hs (0,5,4) false (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (0,5,4) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (5,4,8) false (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (5,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (4,8,3) false (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (4,8,3) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]))) (by decide +kernel),
    signed_clause hs C41.terms (by
      have hS := p.triangle_spread (i := 0) (j := 2) (k := 5) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 0) (b := 3) (c := 5) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 0) (b := 3) (c := 5) (x := 7) hs (by decide +kernel)) (Or.inl ⟨Bracket.read_sound (b := (6,7,0)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,3)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,5)) (sg := false) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 3)|+|sarea (W 6) (W 7) (W 5)| ≤ sarea (W 0) (W 3) (W 5) at hS
      have hb : sarea (W 6) (W 7) (W 3) < 0 := Bracket.read_sound (b := (6,7,3)) (sg := false) hs (by decide +kernel)
      have hc : sarea (W 6) (W 7) (W 5) < 0 := Bracket.read_sound (b := (6,7,5)) (sg := false) hs (by decide +kernel)
      rw [abs_of_neg hb,abs_of_neg hc] at hS
      norm_num [C41.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 3) (W 6) (W 7),sarea_cycle (W 5) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    signed_clause hs C42.terms (by
      have hS := p.triangle_spread (i := 4) (j := 7) (k := 1) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 4) (b := 1) (c := 2) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 4) (b := 1) (c := 2) (x := 7) hs (by decide +kernel)) (Or.inr ⟨Bracket.read_sound (b := (6,7,4)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,1)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,2)) (sg := true) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 1)|+|sarea (W 6) (W 7) (W 2)| ≤ sarea (W 4) (W 1) (W 2) at hS
      have hb : 0 < sarea (W 6) (W 7) (W 1) := Bracket.read_sound (b := (6,7,1)) (sg := true) hs (by decide +kernel)
      have hc : 0 < sarea (W 6) (W 7) (W 2) := Bracket.read_sound (b := (6,7,2)) (sg := true) hs (by decide +kernel)
      rw [abs_of_pos hb,abs_of_pos hc] at hS
      norm_num [C42.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 1) (W 6) (W 7),sarea_cycle (W 2) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    signed_clause hs C43.terms (by
      have hS := p.triangle_spread (i := 4) (j := 6) (k := 1) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 4) (b := 9) (c := 2) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 4) (b := 9) (c := 2) (x := 7) hs (by decide +kernel)) (Or.inr ⟨Bracket.read_sound (b := (6,7,4)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,9)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,2)) (sg := true) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 9)|+|sarea (W 6) (W 7) (W 2)| ≤ sarea (W 4) (W 9) (W 2) at hS
      have hb : 0 < sarea (W 6) (W 7) (W 9) := Bracket.read_sound (b := (6,7,9)) (sg := true) hs (by decide +kernel)
      have hc : 0 < sarea (W 6) (W 7) (W 2) := Bracket.read_sound (b := (6,7,2)) (sg := true) hs (by decide +kernel)
      rw [abs_of_pos hb,abs_of_pos hc] at hS
      norm_num [C43.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 9) (W 6) (W 7),sarea_cycle (W 2) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    (by rw [← C44.index_eq]; exact equation_clause hs C44.rel true (by decide) (by decide +kernel)),
    (by rw [← C45.index_eq]; exact equation_clause hs C45.rel true (by decide) (by decide +kernel)),
    (by rw [← C46.index_eq]; exact equation_clause hs C46.rel true (by decide) (by decide +kernel)),
    (by rw [← C47.index_eq]; exact equation_clause hs C47.rel false (by decide) (by decide +kernel)),
    (by rw [← C48.index_eq]; exact equation_clause hs C48.rel true (by decide) (by decide +kernel)),
    (by rw [← C49.index_eq]; exact equation_clause hs C49.rel true (by decide) (by decide +kernel)),
    (by rw [← C50.index_eq]; exact equation_clause hs C50.rel true (by decide) (by decide +kernel)),
    (by rw [← C51.index_eq]; exact equation_clause hs C51.rel false (by decide) (by decide +kernel)),
    (by rw [← C52.index_eq]; exact equation_clause hs C52.rel true (by decide) (by decide +kernel)),
    (by rw [← C53.index_eq]; exact equation_clause hs C53.rel false (by decide) (by decide +kernel)),
    (by rw [← C54.index_eq]; exact equation_clause hs C54.rel true (by decide) (by decide +kernel)),
    (by rw [← C55.index_eq]; exact equation_clause hs C55.rel false (by decide) (by decide +kernel)),
    (by rw [← C56.index_eq]; exact equation_clause hs C56.rel false (by decide) (by decide +kernel)),
    (by rw [← C57.index_eq]; exact equation_clause hs C57.rel true (by decide) (by decide +kernel)),
    (by rw [← C58.index_eq]; exact equation_clause hs C58.rel false (by decide) (by decide +kernel)),
    (by rw [← C59.index_eq]; exact equation_clause hs C59.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (2,3,8,4,7) true (by decide +kernel) (by decide +kernel),
    (by rw [← C61.index_eq]; exact equation_clause hs C61.rel true (by decide) (by decide +kernel)),
    (by rw [← C62.index_eq]; exact equation_clause hs C62.rel false (by decide) (by decide +kernel)),
    (by rw [← C63.index_eq]; exact equation_clause hs C63.rel true (by decide) (by decide +kernel)),
    (by rw [← C64.index_eq]; exact equation_clause hs C64.rel false (by decide) (by decide +kernel)),
    (by rw [← C65.index_eq]; exact equation_clause hs C65.rel true (by decide) (by decide +kernel)),
    (by rw [← C66.index_eq]; exact equation_clause hs C66.rel false (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [19, 76, 70], ⟨356, false, (100047/200000)⟩⟩, ⟨.polynomial 1, [60, 55, 39], ⟨245, true, (28673/100000)⟩⟩, ⟨.polynomial 2, [11, 60, 37], ⟨127, false, (503317/1000000)⟩⟩, ⟨.polynomial 3, [11, 62, 51], ⟨469, false, (690249/1000000)⟩⟩, ⟨.polynomial 4, [69, 61, 66, 64, 10], ⟨234, true, (108241/1000000)⟩⟩, ⟨.polynomial 5, [65, 59, 64, 60, 15], ⟨126, true, (140357/1000000)⟩⟩, ⟨.polynomial 6, [65, 57, 62, 60, 16], ⟨269, true, (131143/1000000)⟩⟩, ⟨.polynomial 7, [85, 51, 81, 53, 27], ⟨358, true, (12151/100000)⟩⟩]
def state0 : List Endpoint := [⟨358, true, (12151/100000)⟩, ⟨269, true, (131143/1000000)⟩, ⟨126, true, (140357/1000000)⟩, ⟨234, true, (108241/1000000)⟩, ⟨469, false, (690249/1000000)⟩, ⟨127, false, (503317/1000000)⟩, ⟨245, true, (28673/100000)⟩, ⟨356, false, (100047/200000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [86, 50, 84, 51, 26], ⟨356, true, (85073/500000)⟩⟩, ⟨.polynomial 9, [86, 1, 83, 52, 28], ⟨138, true, (8019/40000)⟩⟩, ⟨.polynomial 10, [5, 45, 68, 55, 19], ⟨347, true, (19213/125000)⟩⟩, ⟨.polynomial 11, [6, 45, 71, 55, 16], ⟨248, true, (108417/1000000)⟩⟩, ⟨.polynomial 12, [93, 45, 80, 72, 27], ⟨129, true, (6087/62500)⟩⟩, ⟨.polynomial 13, [90, 43, 81, 56, 27], ⟨139, true, (55633/500000)⟩⟩, ⟨.polynomial 14, [90, 46, 84, 56, 13], ⟨16, true, (103739/1000000)⟩⟩, ⟨.polynomial 15, [73, 41, 62, 50, 12], ⟨478, true, (1611/15625)⟩⟩]
def state1 : List Endpoint := [⟨478, true, (1611/15625)⟩, ⟨16, true, (103739/1000000)⟩, ⟨139, true, (55633/500000)⟩, ⟨129, true, (6087/62500)⟩, ⟨248, true, (108417/1000000)⟩, ⟨347, true, (19213/125000)⟩, ⟨138, true, (8019/40000)⟩, ⟨356, true, (85073/500000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 16, [72, 46, 3, 52, 23], ⟨149, true, (98331/1000000)⟩⟩, ⟨.polynomial 17, [77, 83, 51, 97, 5, 2, 23], ⟨46, true, (24339/200000)⟩⟩, ⟨.polynomial 18, [43, 13, 58, 78, 4, 76, 26], ⟨137, true, (30143/250000)⟩⟩, ⟨.polynomial 19, [96, 73, 61, 101, 95, 74, 32], ⟨16, true, (28123/250000)⟩⟩, ⟨.polynomial 20, [18, 62, 74, 65, 79, 63, 32], ⟨456, true, (175661/1000000)⟩⟩, ⟨.polynomial 21, [80, 2, 71, 66, 79, 63, 33], ⟨467, true, (119989/1000000)⟩⟩, ⟨.polynomial 22, [76, 12, 71, 65, 74, 64, 34], ⟨568, true, (13971/100000)⟩⟩, ⟨.polynomial 23, [83, 64, 57, 87, 11, 65, 29], ⟨346, true, (60151/500000)⟩⟩]
def state2 : List Endpoint := [⟨346, true, (60151/500000)⟩, ⟨568, true, (13971/100000)⟩, ⟨467, true, (119989/1000000)⟩, ⟨456, true, (175661/1000000)⟩, ⟨16, true, (28123/250000)⟩, ⟨137, true, (30143/250000)⟩, ⟨46, true, (24339/200000)⟩, ⟨149, true, (98331/1000000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 24, [7, 88, 11, 0, 80, 66, 33], ⟨369, true, (3049/31250)⟩⟩, ⟨.polynomial 25, [85, 65, 8, 88, 12, 14, 33], ⟨137, true, (122049/1000000)⟩⟩, ⟨.polynomial 26, [108, 66, 79, 99, 95, 87, 28], ⟨27, true, (51999/500000)⟩⟩, ⟨.polynomial 27, [90, 10, 67, 87, 88, 62, 32], ⟨279, true, (67473/500000)⟩⟩, ⟨.polynomial 28, [81, 62, 75, 67, 80, 63, 37], ⟨578, true, (99449/1000000)⟩⟩, ⟨.polynomial 29, [89, 53, 64, 22, 87, 56, 25], ⟨127, true, (29753/200000)⟩⟩, ⟨.polynomial 30, [110, 12, 89], ⟨24, true, (61539/200000)⟩⟩, ⟨.polynomial 31, [107, 11, 73], ⟨13, true, (74623/250000)⟩⟩]
def state3 : List Endpoint := [⟨13, true, (74623/250000)⟩, ⟨24, true, (61539/200000)⟩, ⟨127, true, (29753/200000)⟩, ⟨578, true, (99449/1000000)⟩, ⟨279, true, (67473/500000)⟩, ⟨27, true, (51999/500000)⟩, ⟨137, true, (122049/1000000)⟩, ⟨369, true, (3049/31250)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def kept4 : List Endpoint := [⟨13, true, (74623/250000)⟩, ⟨24, true, (61539/200000)⟩, ⟨127, true, (29753/200000)⟩, ⟨578, true, (99449/1000000)⟩, ⟨279, true, (67473/500000)⟩, ⟨27, true, (51999/500000)⟩, ⟨137, true, (122049/1000000)⟩, ⟨369, true, (3049/31250)⟩, ⟨568, true, (13971/100000)⟩, ⟨467, true, (119989/1000000)⟩, ⟨456, true, (175661/1000000)⟩, ⟨46, true, (24339/200000)⟩, ⟨149, true, (98331/1000000)⟩, ⟨478, true, (1611/15625)⟩, ⟨139, true, (55633/500000)⟩, ⟨129, true, (6087/62500)⟩, ⟨248, true, (108417/1000000)⟩, ⟨356, true, (85073/500000)⟩, ⟨358, true, (12151/100000)⟩, ⟨269, true, (131143/1000000)⟩, ⟨126, true, (140357/1000000)⟩, ⟨158, false, (159614504451/200000000000)⟩, ⟨148, false, (728668033151/1000000000000)⟩, ⟨135, false, (174447/200000)⟩, ⟨349, false, (32926429041/40000000000)⟩, ⟨134, false, (436927700739/500000000000)⟩, ⟨128, false, (417994040589/500000000000)⟩, ⟨259, false, (187121/250000)⟩, ⟨249, false, (876249/1000000)⟩, ⟨124, false, (875316767733/1000000000000)⟩, ⟨245, false, (69/100)⟩, ⟨239, false, (187121/250000)⟩, ⟨123, false, (20483948749/31250000000)⟩, ⟨15, false, (8193601143/12500000000)⟩, ⟨14, false, (46969/62500)⟩, ⟨45, false, (69/100)⟩, ⟨38, false, (109464307739/200000000000)⟩, ⟨13, false, (8193601143/12500000000)⟩, ⟨35, false, (174447/200000)⟩, ⟨34, false, (82452218287/100000000000)⟩, ⟨28, false, (131432385569/250000000000)⟩, ⟨25, false, (677723078991/1000000000000)⟩, ⟨24, false, (84949274677/125000000000)⟩, ⟨178, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (15750991867/125000000000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (31577251799/62500000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (89228213291/200000000000)⟩, ⟨345, true, (25553/200000)⟩, ⟨278, true, (279/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨56, true, (279/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨14, true, (279/1000)⟩, ⟨38, true, (279/1000)⟩, ⟨37, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨28, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked4 : references state3 [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 14, 15, 16, 18, 19, 20, 23, 24, 25, 26, 32, 33, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 58, 60, 61, 62, 63, 67, 68, 69, 71, 72, 74, 75, 76, 77, 78, 79, 81, 82, 85, 86, 88, 91, 92, 94, 96, 98, 99, 100, 101, 102, 103, 104, 106, 107, 108, 110, 111, 112, 113] = some kept4 := by decide +kernel

def steps4 : List Step := [⟨.polynomial 32, [67, 62, 17], ⟨235, true, (178073/500000)⟩⟩, ⟨.polynomial 33, [68, 21, 54], ⟨123, true, (326357/1000000)⟩⟩, ⟨.polynomial 34, [66, 64, 12], ⟨245, true, (361661/1000000)⟩⟩, ⟨.polynomial 35, [67, 63, 12], ⟨247, true, (305989/1000000)⟩⟩, ⟨.polynomial 36, [66, 63, 12], ⟨258, true, (32571/100000)⟩⟩, ⟨.polynomial 37, [53, 18, 48], ⟨148, true, (18069/62500)⟩⟩, ⟨.polynomial 38, [53, 9, 49], ⟨158, true, (285449/1000000)⟩⟩, ⟨.polynomial 39, [6, 37], ⟨234, true, (11593/100000)⟩⟩]
def state4 : List Endpoint := [⟨234, true, (11593/100000)⟩, ⟨158, true, (285449/1000000)⟩, ⟨148, true, (18069/62500)⟩, ⟨258, true, (32571/100000)⟩, ⟨247, true, (305989/1000000)⟩, ⟨245, true, (361661/1000000)⟩, ⟨123, true, (326357/1000000)⟩, ⟨235, true, (178073/500000)⟩] ++ kept4
theorem checked4 : replayWithCorners facts clauses kept4 steps4 = some state4 := by
  decide +kernel

def steps5 : List Step := [⟨.barycentric ⟨(0,2,4), 6, 0,5, false⟩, [50, 72, 19, 88, 49, 43], ⟨56, false, (296689/500000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 3,8, false⟩, [51, 73, 20, 89, 84, 75, 64], ⟨368, true, (118453/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 3,5, false⟩, [51, 71, 81, 15, 88, 9], ⟨357, true, (28821/200000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,1, false⟩, [51, 70, 79, 91, 85, 76, 5], ⟨146, true, (354199/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [52, 71, 80, 92, 85, 8, 25], ⟨467, true, (8279/62500)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [51, 30, 85, 90, 83, 27, 59], ⟨169, true, (49421/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [52, 3, 85, 90, 84, 28, 60], ⟨179, true, (94947/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 3,8, false⟩, [6, 60, 84, 86, 90, 33, 5], ⟨378, true, (72047/500000)⟩⟩]
def state5 : List Endpoint := [⟨378, true, (72047/500000)⟩, ⟨179, true, (94947/1000000)⟩, ⟨169, true, (49421/500000)⟩, ⟨467, true, (8279/62500)⟩, ⟨146, true, (354199/1000000)⟩, ⟨357, true, (28821/200000)⟩, ⟨368, true, (118453/1000000)⟩, ⟨56, false, (296689/500000)⟩] ++ state4
theorem checked5 : replayWithCorners facts clauses state4 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.barycentric ⟨(2,3,1), 6, 5,8, true⟩, [48, 69, 36, 83, 11, 34, 9], ⟨568, true, (173741/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,8, true⟩, [49, 70, 37, 84, 75, 1, 60], ⟨678, true, (13033/100000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,9, false⟩, [50, 71, 38, 85, 22, 70, 3], ⟨679, true, (99227/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 6, 0,1, true⟩, [50, 26, 38, 86, 100, 19, 89], ⟨16, true, (32251/250000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 4,1, true⟩, [50, 30, 82, 84, 49, 71], ⟨146, false, (622379/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 4,9, true⟩, [51, 31, 83, 85, 49, 70], ⟨469, false, (156877/250000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,4, false⟩, [51, 70, 24, 18, 14, 78], ⟨347, true, (168277/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 4,9, false⟩, [52, 71, 25, 19, 86, 35], ⟨479, true, (108109/1000000)⟩⟩]
def state6 : List Endpoint := [⟨479, true, (108109/1000000)⟩, ⟨347, true, (168277/1000000)⟩, ⟨469, false, (156877/250000)⟩, ⟨146, false, (622379/1000000)⟩, ⟨16, true, (32251/250000)⟩, ⟨679, true, (99227/1000000)⟩, ⟨678, true, (13033/100000)⟩, ⟨568, true, (173741/1000000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.barycentric ⟨(3,4,9), 7, 0,1, true⟩, [48, 0, 76, 1, 24, 98, 94], ⟨17, true, (70501/500000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 1,6, false⟩, [49, 1, 77, 2, 78, 13, 11], ⟨167, true, (15463/125000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 4,8, true⟩, [49, 73, 32, 15, 81, 76, 20], ⟨478, true, (125399/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [6, 1, 14, 75, 76, 73, 71], ⟨579, true, (120793/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 0,2, false⟩, [50, 71, 1, 76, 29, 109, 107], ⟨27, true, (7207/50000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 2,1, true⟩, [7, 10, 5, 16, 94, 49, 44], ⟨127, true, (99567/500000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 0,3, false⟩, [51, 73, 33, 77, 108, 30, 105], ⟨37, true, (329789/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 0,6, false⟩, [52, 74, 34, 78, 103, 11, 99], ⟨67, true, (119161/1000000)⟩⟩]
def state7 : List Endpoint := [⟨67, true, (119161/1000000)⟩, ⟨37, true, (329789/1000000)⟩, ⟨127, true, (99567/500000)⟩, ⟨27, true, (7207/50000)⟩, ⟨579, true, (120793/1000000)⟩, ⟨478, true, (125399/1000000)⟩, ⟨167, true, (15463/125000)⟩, ⟨17, true, (70501/500000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def kept8 : List Endpoint := [⟨67, true, (119161/1000000)⟩, ⟨37, true, (329789/1000000)⟩, ⟨127, true, (99567/500000)⟩, ⟨27, true, (7207/50000)⟩, ⟨579, true, (120793/1000000)⟩, ⟨478, true, (125399/1000000)⟩, ⟨167, true, (15463/125000)⟩, ⟨17, true, (70501/500000)⟩, ⟨469, false, (156877/250000)⟩, ⟨146, false, (622379/1000000)⟩, ⟨16, true, (32251/250000)⟩, ⟨679, true, (99227/1000000)⟩, ⟨678, true, (13033/100000)⟩, ⟨568, true, (173741/1000000)⟩, ⟨179, true, (94947/1000000)⟩, ⟨467, true, (8279/62500)⟩, ⟨368, true, (118453/1000000)⟩, ⟨245, true, (361661/1000000)⟩, ⟨123, true, (326357/1000000)⟩, ⟨578, true, (99449/1000000)⟩, ⟨279, true, (67473/500000)⟩, ⟨149, true, (98331/1000000)⟩, ⟨248, true, (108417/1000000)⟩, ⟨356, true, (85073/500000)⟩, ⟨158, false, (159614504451/200000000000)⟩, ⟨148, false, (728668033151/1000000000000)⟩, ⟨135, false, (174447/200000)⟩, ⟨349, false, (32926429041/40000000000)⟩, ⟨134, false, (436927700739/500000000000)⟩, ⟨128, false, (417994040589/500000000000)⟩, ⟨259, false, (187121/250000)⟩, ⟨249, false, (876249/1000000)⟩, ⟨124, false, (875316767733/1000000000000)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (20483948749/31250000000)⟩, ⟨15, false, (8193601143/12500000000)⟩, ⟨14, false, (46969/62500)⟩, ⟨45, false, (69/100)⟩, ⟨38, false, (109464307739/200000000000)⟩, ⟨13, false, (8193601143/12500000000)⟩, ⟨35, false, (174447/200000)⟩, ⟨34, false, (82452218287/100000000000)⟩, ⟨28, false, (131432385569/250000000000)⟩, ⟨25, false, (677723078991/1000000000000)⟩, ⟨24, false, (84949274677/125000000000)⟩, ⟨178, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (15750991867/125000000000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (31577251799/62500000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (89228213291/200000000000)⟩, ⟨345, true, (25553/200000)⟩, ⟨268, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨28, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked8 : references state7 [0, 1, 2, 3, 4, 5, 6, 7, 10, 11, 12, 13, 14, 15, 17, 19, 22, 29, 30, 35, 36, 44, 48, 49, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 91, 92, 93, 94, 96, 98, 99, 100, 102, 103, 105, 109, 110, 111, 112, 113] = some kept8 := by decide +kernel

def steps8 : List Step := [⟨.barycentric ⟨(5,1,8), 7, 3,6, true⟩, [24, 45, 19, 48, 23, 54, 16], ⟨367, true, (20991/200000)⟩⟩, ⟨.polynomial 40, [72, 39], ⟨58, true, (199831/500000)⟩⟩, ⟨.polynomial 41, [1, 48], ⟨35, true, (140961/200000)⟩⟩, ⟨.polynomial 42, [63, 9], ⟨124, true, (361777/500000)⟩⟩, ⟨.polynomial 43, [64, 15], ⟨249, true, (699077/1000000)⟩⟩, ⟨.polynomial 44, [75, 15, 59], ⟨13, true, (78751/250000)⟩⟩, ⟨.polynomial 45, [76, 72, 22], ⟨38, true, (304453/1000000)⟩⟩, ⟨.polynomial 46, [76, 14, 56], ⟨14, true, (163501/500000)⟩⟩]
def state8 : List Endpoint := [⟨14, true, (163501/500000)⟩, ⟨38, true, (304453/1000000)⟩, ⟨13, true, (78751/250000)⟩, ⟨249, true, (699077/1000000)⟩, ⟨124, true, (361777/500000)⟩, ⟨35, true, (140961/200000)⟩, ⟨58, true, (199831/500000)⟩, ⟨367, true, (20991/200000)⟩] ++ kept8
theorem checked8 : replayWithCorners facts clauses kept8 steps8 = some state8 := by
  decide +kernel

def steps9 : List Step := [⟨.polynomial 47, [76, 8, 54], ⟨56, true, (305161/1000000)⟩⟩, ⟨.polynomial 48, [74, 69, 8], ⟨237, true, (58191/200000)⟩⟩, ⟨.polynomial 2, [42, 12, 59], ⟨247, false, (583183/1000000)⟩⟩, ⟨.polynomial 49, [74, 71, 26], ⟨247, true, (4976/15625)⟩⟩, ⟨.polynomial 50, [73, 14, 60], ⟨125, true, (192567/500000)⟩⟩, ⟨.polynomial 51, [75, 72, 26], ⟨258, true, (359741/1000000)⟩⟩, ⟨.polynomial 52, [75, 34, 18], ⟨259, true, (348739/1000000)⟩⟩, ⟨.polynomial 53, [75, 74, 27], ⟨278, true, (31633/100000)⟩⟩]
def state9 : List Endpoint := [⟨278, true, (31633/100000)⟩, ⟨259, true, (348739/1000000)⟩, ⟨258, true, (359741/1000000)⟩, ⟨125, true, (192567/500000)⟩, ⟨247, true, (4976/15625)⟩, ⟨247, false, (583183/1000000)⟩, ⟨237, true, (58191/200000)⟩, ⟨56, true, (305161/1000000)⟩] ++ state8
theorem checked9 : replayWithCorners facts clauses state8 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.polynomial 54, [65, 21, 61], ⟨148, true, (311399/1000000)⟩⟩, ⟨.polynomial 55, [63, 21, 28], ⟨569, true, (15651/50000)⟩⟩, ⟨.polynomial 4, [36, 40, 82, 14, 47], ⟨234, true, (1919/15625)⟩⟩, ⟨.polynomial 5, [15, 81, 82, 6, 52], ⟨126, true, (149431/1000000)⟩⟩, ⟨.polynomial 6, [83, 5, 15, 82, 53], ⟨269, true, (141227/1000000)⟩⟩, ⟨.polynomial 7, [18, 77, 14, 79, 62], ⟨358, true, (126673/1000000)⟩⟩, ⟨.polynomial 8, [19, 76, 92, 77, 61], ⟨356, true, (171679/1000000)⟩⟩, ⟨.polynomial 11, [4, 6, 19, 79, 51], ⟨248, true, (120769/1000000)⟩⟩]
def state10 : List Endpoint := [⟨248, true, (120769/1000000)⟩, ⟨356, true, (171679/1000000)⟩, ⟨358, true, (126673/1000000)⟩, ⟨269, true, (141227/1000000)⟩, ⟨126, true, (149431/1000000)⟩, ⟨234, true, (1919/15625)⟩, ⟨569, true, (15651/50000)⟩, ⟨148, true, (311399/1000000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.polynomial 56, [12, 7, 0, 73, 56], ⟨478, true, (63063/500000)⟩⟩, ⟨.polynomial 12, [99, 46, 92, 21, 61], ⟨129, true, (101709/1000000)⟩⟩, ⟨.polynomial 13, [20, 73, 93, 81, 61], ⟨139, true, (58187/500000)⟩⟩, ⟨.polynomial 16, [22, 74, 1, 77, 57], ⟨149, true, (49749/500000)⟩⟩, ⟨.polynomial 17, [24, 94, 11, 101, 4, 38, 57], ⟨46, true, (13377/100000)⟩⟩, ⟨.polynomial 18, [43, 10, 82, 25, 2, 17, 60], ⟨137, true, (33099/250000)⟩⟩, ⟨.polynomial 20, [47, 84, 92, 87, 93, 85, 64], ⟨456, true, (186293/1000000)⟩⟩, ⟨.polynomial 28, [92, 14, 15, 83, 17, 80, 63], ⟨578, true, (29211/250000)⟩⟩]
def state11 : List Endpoint := [⟨578, true, (29211/250000)⟩, ⟨456, true, (186293/1000000)⟩, ⟨137, true, (33099/250000)⟩, ⟨46, true, (13377/100000)⟩, ⟨149, true, (49749/500000)⟩, ⟨139, true, (58187/500000)⟩, ⟨129, true, (101709/1000000)⟩, ⟨478, true, (63063/500000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.polynomial 57, [92, 4, 43, 28, 11, 81, 41], ⟨279, true, (4729/31250)⟩⟩, ⟨.polynomial 58, [50, 47, 83, 35, 18, 82, 64], ⟨157, true, (12167/125000)⟩⟩, ⟨.polynomial 30, [107, 5, 97], ⟨24, true, (31977/100000)⟩⟩, ⟨.polynomial 32, [100, 97, 12], ⟨235, true, (357679/1000000)⟩⟩, ⟨.polynomial 34, [99, 98, 5], ⟨245, true, (372293/1000000)⟩⟩, ⟨.polynomial 59, [98, 39, 3], ⟨125, true, (38947/100000)⟩⟩, ⟨.polynomial 37, [87, 13, 83], ⟨148, true, (156063/500000)⟩⟩, ⟨.polynomial 38, [5, 7, 84], ⟨158, true, (15359/50000)⟩⟩]
def state12 : List Endpoint := [⟨158, true, (15359/50000)⟩, ⟨148, true, (156063/500000)⟩, ⟨125, true, (38947/100000)⟩, ⟨245, true, (372293/1000000)⟩, ⟨235, true, (357679/1000000)⟩, ⟨24, true, (31977/100000)⟩, ⟨157, true, (12167/125000)⟩, ⟨279, true, (4729/31250)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.polynomial 60, [30, 29], ⟨234, true, (125089/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 0,5, false⟩, [85, 104, 12, 114, 84, 78], ⟨56, false, (14829/25000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 3,8, false⟩, [86, 105, 13, 115, 35, 106, 98], ⟨368, true, (7621/62500)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 3,5, false⟩, [86, 104, 111, 46, 40, 7], ⟨357, true, (72899/500000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,1, false⟩, [86, 103, 110, 117, 36, 40, 5], ⟨146, true, (387537/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [87, 104, 111, 118, 114, 33, 20], ⟨467, true, (138743/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [86, 23, 37, 116, 113, 19, 93], ⟨169, true, (101177/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [87, 3, 115, 48, 114, 20, 94], ⟨179, true, (23873/250000)⟩⟩]
def state13 : List Endpoint := [⟨179, true, (23873/250000)⟩, ⟨169, true, (101177/1000000)⟩, ⟨467, true, (138743/1000000)⟩, ⟨146, true, (387537/1000000)⟩, ⟨357, true, (72899/500000)⟩, ⟨368, true, (7621/62500)⟩, ⟨56, false, (14829/25000)⟩, ⟨234, true, (125089/1000000)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def kept14 : List Endpoint := [⟨179, true, (23873/250000)⟩, ⟨169, true, (101177/1000000)⟩, ⟨467, true, (138743/1000000)⟩, ⟨146, true, (387537/1000000)⟩, ⟨357, true, (72899/500000)⟩, ⟨368, true, (7621/62500)⟩, ⟨56, false, (14829/25000)⟩, ⟨234, true, (125089/1000000)⟩, ⟨158, true, (15359/50000)⟩, ⟨148, true, (156063/500000)⟩, ⟨125, true, (38947/100000)⟩, ⟨245, true, (372293/1000000)⟩, ⟨24, true, (31977/100000)⟩, ⟨157, true, (12167/125000)⟩, ⟨279, true, (4729/31250)⟩, ⟨578, true, (29211/250000)⟩, ⟨456, true, (186293/1000000)⟩, ⟨137, true, (33099/250000)⟩, ⟨149, true, (49749/500000)⟩, ⟨129, true, (101709/1000000)⟩, ⟨248, true, (120769/1000000)⟩, ⟨356, true, (171679/1000000)⟩, ⟨358, true, (126673/1000000)⟩, ⟨126, true, (149431/1000000)⟩, ⟨569, true, (15651/50000)⟩, ⟨278, true, (31633/100000)⟩, ⟨247, true, (4976/15625)⟩, ⟨247, false, (583183/1000000)⟩, ⟨56, true, (305161/1000000)⟩, ⟨14, true, (163501/500000)⟩, ⟨38, true, (304453/1000000)⟩, ⟨13, true, (78751/250000)⟩, ⟨249, true, (699077/1000000)⟩, ⟨124, true, (361777/500000)⟩, ⟨35, true, (140961/200000)⟩, ⟨58, true, (199831/500000)⟩, ⟨67, true, (119161/1000000)⟩, ⟨127, true, (99567/500000)⟩, ⟨17, true, (70501/500000)⟩, ⟨469, false, (156877/250000)⟩, ⟨146, false, (622379/1000000)⟩, ⟨16, true, (32251/250000)⟩, ⟨158, false, (159614504451/200000000000)⟩, ⟨148, false, (728668033151/1000000000000)⟩, ⟨135, false, (174447/200000)⟩, ⟨349, false, (32926429041/40000000000)⟩, ⟨134, false, (436927700739/500000000000)⟩, ⟨128, false, (417994040589/500000000000)⟩, ⟨259, false, (187121/250000)⟩, ⟨249, false, (876249/1000000)⟩, ⟨124, false, (875316767733/1000000000000)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (20483948749/31250000000)⟩, ⟨15, false, (8193601143/12500000000)⟩, ⟨14, false, (46969/62500)⟩, ⟨45, false, (69/100)⟩, ⟨38, false, (109464307739/200000000000)⟩, ⟨13, false, (8193601143/12500000000)⟩, ⟨35, false, (174447/200000)⟩, ⟨34, false, (82452218287/100000000000)⟩, ⟨28, false, (131432385569/250000000000)⟩, ⟨25, false, (677723078991/1000000000000)⟩, ⟨24, false, (84949274677/125000000000)⟩, ⟨178, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (15750991867/125000000000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (31577251799/62500000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (89228213291/200000000000)⟩, ⟨345, true, (25553/200000)⟩, ⟨268, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨28, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked14 : references state13 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 14, 15, 16, 17, 18, 20, 22, 24, 25, 26, 28, 30, 32, 36, 37, 39, 40, 41, 42, 43, 44, 45, 46, 48, 50, 55, 56, 57, 58, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 120, 121, 122] = some kept14 := by decide +kernel

def steps14 : List Step := [⟨.barycentric ⟨(0,3,1), 6, 5,8, true⟩, [57, 71, 41, 87, 35, 22, 8], ⟨568, true, (95507/500000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 3,8, false⟩, [7, 65, 37, 86, 31, 23, 6], ⟨378, true, (151503/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,8, true⟩, [54, 73, 25, 84, 27, 0, 65], ⟨678, true, (69011/500000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,9, false⟩, [55, 74, 26, 85, 17, 73, 3], ⟨679, true, (101629/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 2,1, true⟩, [55, 20, 83, 84, 37, 14], ⟨126, true, (2344/15625)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,4, false⟩, [55, 71, 42, 31, 12, 79], ⟨347, true, (21951/125000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 4,9, false⟩, [56, 72, 43, 32, 38, 24], ⟨479, true, (4419/40000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 0,1, true⟩, [34, 9, 84, 87, 97, 36, 45], ⟨16, true, (137971/1000000)⟩⟩]
def state14 : List Endpoint := [⟨16, true, (137971/1000000)⟩, ⟨479, true, (4419/40000)⟩, ⟨347, true, (21951/125000)⟩, ⟨126, true, (2344/15625)⟩, ⟨679, true, (101629/1000000)⟩, ⟨678, true, (69011/500000)⟩, ⟨378, true, (151503/1000000)⟩, ⟨568, true, (95507/500000)⟩] ++ kept14
theorem checked14 : replayWithCorners facts clauses kept14 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.barycentric ⟨(3,4,9), 7, 0,1, true⟩, [53, 1, 78, 2, 39, 37, 92], ⟨17, true, (9327/62500)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 1,6, false⟩, [54, 2, 79, 3, 80, 12, 10], ⟨167, true, (6401/50000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 4,8, true⟩, [54, 23, 27, 14, 83, 78, 19], ⟨478, true, (129627/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [51, 1, 13, 77, 78, 76, 35], ⟨579, true, (31469/250000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 0,2, false⟩, [55, 75, 1, 78, 24, 102, 100], ⟨27, true, (145681/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 2,1, true⟩, [52, 9, 6, 15, 46, 8, 32], ⟨127, true, (8437/40000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 0,3, false⟩, [56, 77, 29, 27, 48, 45, 44], ⟨37, true, (352651/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 0,6, false⟩, [57, 78, 30, 28, 43, 7, 98], ⟨67, true, (124307/1000000)⟩⟩]
def state15 : List Endpoint := [⟨67, true, (124307/1000000)⟩, ⟨37, true, (352651/1000000)⟩, ⟨127, true, (8437/40000)⟩, ⟨27, true, (145681/1000000)⟩, ⟨579, true, (31469/250000)⟩, ⟨478, true, (129627/1000000)⟩, ⟨167, true, (6401/50000)⟩, ⟨17, true, (9327/62500)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def kept16 : List Endpoint := [⟨67, true, (124307/1000000)⟩, ⟨37, true, (352651/1000000)⟩, ⟨127, true, (8437/40000)⟩, ⟨27, true, (145681/1000000)⟩, ⟨579, true, (31469/250000)⟩, ⟨478, true, (129627/1000000)⟩, ⟨167, true, (6401/50000)⟩, ⟨17, true, (9327/62500)⟩, ⟨16, true, (137971/1000000)⟩, ⟨126, true, (2344/15625)⟩, ⟨679, true, (101629/1000000)⟩, ⟨678, true, (69011/500000)⟩, ⟨568, true, (95507/500000)⟩, ⟨179, true, (23873/250000)⟩, ⟨467, true, (138743/1000000)⟩, ⟨368, true, (7621/62500)⟩, ⟨245, true, (372293/1000000)⟩, ⟨157, true, (12167/125000)⟩, ⟨279, true, (4729/31250)⟩, ⟨578, true, (29211/250000)⟩, ⟨149, true, (49749/500000)⟩, ⟨248, true, (120769/1000000)⟩, ⟨356, true, (171679/1000000)⟩, ⟨35, true, (140961/200000)⟩, ⟨469, false, (156877/250000)⟩, ⟨146, false, (622379/1000000)⟩, ⟨158, false, (159614504451/200000000000)⟩, ⟨148, false, (728668033151/1000000000000)⟩, ⟨349, false, (32926429041/40000000000)⟩, ⟨134, false, (436927700739/500000000000)⟩, ⟨128, false, (417994040589/500000000000)⟩, ⟨259, false, (187121/250000)⟩, ⟨249, false, (876249/1000000)⟩, ⟨124, false, (875316767733/1000000000000)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (20483948749/31250000000)⟩, ⟨15, false, (8193601143/12500000000)⟩, ⟨14, false, (46969/62500)⟩, ⟨45, false, (69/100)⟩, ⟨38, false, (109464307739/200000000000)⟩, ⟨13, false, (8193601143/12500000000)⟩, ⟨35, false, (174447/200000)⟩, ⟨34, false, (82452218287/100000000000)⟩, ⟨28, false, (131432385569/250000000000)⟩, ⟨25, false, (677723078991/1000000000000)⟩, ⟨24, false, (84949274677/125000000000)⟩, ⟨178, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨145, true, (15750991867/125000000000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (31577251799/62500000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (89228213291/200000000000)⟩, ⟨345, true, (25553/200000)⟩, ⟨268, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨28, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked16 : references state15 [0, 1, 2, 3, 4, 5, 6, 7, 8, 11, 12, 13, 15, 16, 18, 21, 27, 29, 30, 31, 34, 36, 37, 50, 55, 56, 58, 59, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106] = some kept16 := by decide +kernel

def steps16 : List Step := [⟨.barycentric ⟨(5,1,8), 7, 3,6, true⟩, [26, 46, 19, 17, 22, 53, 15], ⟨367, true, (105697/1000000)⟩⟩, ⟨.polynomial 40, [24, 40], ⟨58, true, (81177/200000)⟩⟩, ⟨.polynomial 41, [1, 49], ⟨35, true, (705547/1000000)⟩⟩, ⟨.polynomial 42, [62, 9], ⟨124, true, (72787/100000)⟩⟩, ⟨.polynomial 43, [63, 14], ⟨249, true, (701479/1000000)⟩⟩, ⟨.polynomial 44, [74, 13, 58], ⟨13, true, (323971/1000000)⟩⟩, ⟨.polynomial 45, [75, 71, 21], ⟨38, true, (9623/31250)⟩⟩, ⟨.polynomial 46, [75, 14, 56], ⟨14, true, (5238/15625)⟩⟩]
def state16 : List Endpoint := [⟨14, true, (5238/15625)⟩, ⟨38, true, (9623/31250)⟩, ⟨13, true, (323971/1000000)⟩, ⟨249, true, (701479/1000000)⟩, ⟨124, true, (72787/100000)⟩, ⟨35, true, (705547/1000000)⟩, ⟨58, true, (81177/200000)⟩, ⟨367, true, (105697/1000000)⟩] ++ kept16
theorem checked16 : replayWithCorners facts clauses kept16 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.polynomial 47, [75, 8, 55], ⟨56, true, (310307/1000000)⟩⟩, ⟨.polynomial 61, [73, 18, 62], ⟨123, true, (21001/62500)⟩⟩, ⟨.polynomial 2, [43, 12, 59], ⟨247, false, (8928/15625)⟩⟩, ⟨.polynomial 49, [73, 70, 25], ⟨247, true, (324743/1000000)⟩⟩, ⟨.polynomial 51, [73, 70, 24], ⟨258, true, (188507/500000)⟩⟩, ⟨.polynomial 52, [73, 31, 17], ⟨259, true, (92551/250000)⟩⟩, ⟨.polynomial 53, [73, 72, 25], ⟨278, true, (162011/500000)⟩⟩, ⟨.polynomial 54, [64, 20, 61], ⟨148, true, (315627/1000000)⟩⟩]
def state17 : List Endpoint := [⟨148, true, (315627/1000000)⟩, ⟨278, true, (162011/500000)⟩, ⟨259, true, (92551/250000)⟩, ⟨258, true, (188507/500000)⟩, ⟨247, true, (324743/1000000)⟩, ⟨247, false, (8928/15625)⟩, ⟨123, true, (21001/62500)⟩, ⟨56, true, (310307/1000000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def steps18 : List Step := [⟨.polynomial 55, [63, 20, 26], ⟨569, true, (64101/200000)⟩⟩, ⟨.polynomial 4, [7, 38, 80, 13, 47], ⟨234, true, (64757/500000)⟩⟩, ⟨.polynomial 6, [80, 4, 13, 79, 52], ⟨269, true, (36111/250000)⟩⟩, ⟨.polynomial 62, [15, 78, 81, 21, 8], ⟨126, true, (76399/500000)⟩⟩, ⟨.polynomial 7, [17, 75, 13, 77, 62], ⟨358, true, (127297/1000000)⟩⟩, ⟨.polynomial 8, [18, 74, 90, 75, 61], ⟨356, true, (21473/125000)⟩⟩, ⟨.polynomial 10, [4, 71, 10, 78, 55], ⟨347, true, (179279/1000000)⟩⟩, ⟨.polynomial 11, [5, 7, 19, 78, 52], ⟨248, true, (62121/500000)⟩⟩]
def state18 : List Endpoint := [⟨248, true, (62121/500000)⟩, ⟨347, true, (179279/1000000)⟩, ⟨356, true, (21473/125000)⟩, ⟨358, true, (127297/1000000)⟩, ⟨126, true, (76399/500000)⟩, ⟨269, true, (36111/250000)⟩, ⟨234, true, (64757/500000)⟩, ⟨569, true, (64101/200000)⟩] ++ state17
theorem checked18 : replayWithCorners facts clauses state17 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.polynomial 56, [12, 8, 0, 73, 57], ⟨478, true, (65149/500000)⟩⟩, ⟨.polynomial 12, [97, 45, 91, 21, 62], ⟨129, true, (25597/250000)⟩⟩, ⟨.polynomial 13, [20, 74, 92, 80, 62], ⟨139, true, (117647/1000000)⟩⟩, ⟨.polynomial 16, [22, 75, 1, 77, 58], ⟨149, true, (99881/1000000)⟩⟩, ⟨.polynomial 17, [24, 93, 12, 99, 4, 36, 58], ⟨46, true, (136589/1000000)⟩⟩, ⟨.polynomial 20, [45, 82, 90, 85, 91, 83, 64], ⟨456, true, (187801/1000000)⟩⟩, ⟨.polynomial 28, [90, 14, 15, 81, 17, 79, 63], ⟨578, true, (30059/250000)⟩⟩, ⟨.polynomial 57, [90, 3, 41, 27, 12, 80, 56], ⟨279, true, (155363/1000000)⟩⟩]
def state19 : List Endpoint := [⟨279, true, (155363/1000000)⟩, ⟨578, true, (30059/250000)⟩, ⟨456, true, (187801/1000000)⟩, ⟨46, true, (136589/1000000)⟩, ⟨149, true, (99881/1000000)⟩, ⟨139, true, (117647/1000000)⟩, ⟨129, true, (25597/250000)⟩, ⟨478, true, (65149/500000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.polynomial 58, [48, 45, 82, 34, 18, 81, 64], ⟨157, true, (102249/1000000)⟩⟩, ⟨.polynomial 30, [104, 4, 95], ⟨24, true, (322589/1000000)⟩⟩, ⟨.polynomial 32, [98, 95, 12], ⟨235, true, (44723/125000)⟩⟩, ⟨.polynomial 34, [97, 96, 5], ⟨245, true, (373801/1000000)⟩⟩, ⟨.polynomial 63, [69, 24, 85], ⟨127, false, (228787/500000)⟩⟩, ⟨.polynomial 59, [97, 39, 4], ⟨125, true, (203087/500000)⟩⟩, ⟨.polynomial 37, [87, 13, 84], ⟨148, true, (158149/500000)⟩⟩, ⟨.polynomial 38, [6, 8, 85], ⟨158, true, (63097/200000)⟩⟩]
def state20 : List Endpoint := [⟨158, true, (63097/200000)⟩, ⟨148, true, (158149/500000)⟩, ⟨125, true, (203087/500000)⟩, ⟨127, false, (228787/500000)⟩, ⟨245, true, (373801/1000000)⟩, ⟨235, true, (44723/125000)⟩, ⟨24, true, (322589/1000000)⟩, ⟨157, true, (102249/1000000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.barycentric ⟨(0,2,4), 6, 0,5, false⟩, [85, 102, 11, 111, 84, 78], ⟨56, false, (593109/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 3,8, false⟩, [86, 103, 12, 112, 34, 104, 96], ⟨368, true, (122413/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 3,5, false⟩, [86, 102, 109, 45, 39, 7], ⟨357, true, (72957/500000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,1, false⟩, [86, 101, 108, 114, 35, 39, 4], ⟨146, true, (392453/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [87, 102, 109, 115, 112, 32, 19], ⟨467, true, (8787/62500)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [86, 23, 36, 114, 111, 18, 93], ⟨169, true, (12721/125000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [87, 3, 113, 47, 112, 19, 94], ⟨179, true, (95627/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 5,8, true⟩, [87, 100, 55, 116, 45, 26, 7], ⟨568, true, (96761/500000)⟩⟩]
def state21 : List Endpoint := [⟨568, true, (96761/500000)⟩, ⟨179, true, (95627/1000000)⟩, ⟨169, true, (12721/125000)⟩, ⟨467, true, (8787/62500)⟩, ⟨146, true, (392453/1000000)⟩, ⟨357, true, (72957/500000)⟩, ⟨368, true, (122413/1000000)⟩, ⟨56, false, (593109/1000000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def kept22 : List Endpoint := [⟨568, true, (96761/500000)⟩, ⟨179, true, (95627/1000000)⟩, ⟨169, true, (12721/125000)⟩, ⟨467, true, (8787/62500)⟩, ⟨146, true, (392453/1000000)⟩, ⟨368, true, (122413/1000000)⟩, ⟨56, false, (593109/1000000)⟩, ⟨148, true, (158149/500000)⟩, ⟨125, true, (203087/500000)⟩, ⟨127, false, (228787/500000)⟩, ⟨245, true, (373801/1000000)⟩, ⟨24, true, (322589/1000000)⟩, ⟨157, true, (102249/1000000)⟩, ⟨279, true, (155363/1000000)⟩, ⟨578, true, (30059/250000)⟩, ⟨456, true, (187801/1000000)⟩, ⟨149, true, (99881/1000000)⟩, ⟨129, true, (25597/250000)⟩, ⟨248, true, (62121/500000)⟩, ⟨347, true, (179279/1000000)⟩, ⟨356, true, (21473/125000)⟩, ⟨358, true, (127297/1000000)⟩, ⟨126, true, (76399/500000)⟩, ⟨569, true, (64101/200000)⟩, ⟨278, true, (162011/500000)⟩, ⟨247, true, (324743/1000000)⟩, ⟨247, false, (8928/15625)⟩, ⟨56, true, (310307/1000000)⟩, ⟨14, true, (5238/15625)⟩, ⟨38, true, (9623/31250)⟩, ⟨13, true, (323971/1000000)⟩, ⟨249, true, (701479/1000000)⟩, ⟨124, true, (72787/100000)⟩, ⟨35, true, (705547/1000000)⟩, ⟨67, true, (124307/1000000)⟩, ⟨127, true, (8437/40000)⟩, ⟨17, true, (9327/62500)⟩, ⟨469, false, (156877/250000)⟩, ⟨146, false, (622379/1000000)⟩, ⟨158, false, (159614504451/200000000000)⟩, ⟨148, false, (728668033151/1000000000000)⟩, ⟨349, false, (32926429041/40000000000)⟩, ⟨134, false, (436927700739/500000000000)⟩, ⟨128, false, (417994040589/500000000000)⟩, ⟨259, false, (187121/250000)⟩, ⟨249, false, (876249/1000000)⟩, ⟨124, false, (875316767733/1000000000000)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (20483948749/31250000000)⟩, ⟨15, false, (8193601143/12500000000)⟩, ⟨14, false, (46969/62500)⟩, ⟨45, false, (69/100)⟩, ⟨38, false, (109464307739/200000000000)⟩, ⟨13, false, (8193601143/12500000000)⟩, ⟨35, false, (174447/200000)⟩, ⟨34, false, (82452218287/100000000000)⟩, ⟨28, false, (131432385569/250000000000)⟩, ⟨25, false, (677723078991/1000000000000)⟩, ⟨24, false, (84949274677/125000000000)⟩, ⟨178, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨145, true, (15750991867/125000000000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (31577251799/62500000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (89228213291/200000000000)⟩, ⟨345, true, (25553/200000)⟩, ⟨268, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨28, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked22 : references state21 [0, 1, 2, 3, 4, 6, 7, 9, 10, 11, 12, 14, 15, 16, 17, 18, 20, 22, 24, 25, 26, 27, 28, 31, 33, 36, 37, 39, 40, 41, 42, 43, 44, 45, 48, 50, 55, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120] = some kept22 := by decide +kernel

def steps22 : List Step := [⟨.barycentric ⟨(0,6,5), 7, 3,8, false⟩, [6, 60, 34, 80, 29, 21, 5], ⟨378, true, (76263/500000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,8, true⟩, [49, 67, 23, 78, 25, 0, 60], ⟨678, true, (139653/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,9, false⟩, [50, 68, 24, 79, 15, 67, 3], ⟨679, true, (5111/50000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 2,1, true⟩, [50, 18, 77, 78, 35, 11], ⟨126, true, (152849/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 4,8, true⟩, [50, 66, 39, 29, 22, 11], ⟨478, true, (130547/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 4,9, false⟩, [51, 67, 40, 30, 36, 21], ⟨479, true, (55793/500000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 0,1, true⟩, [32, 9, 78, 81, 91, 34, 42], ⟨16, true, (70789/500000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 0,1, true⟩, [48, 1, 72, 26, 37, 35, 86], ⟨17, true, (151677/1000000)⟩⟩]
def state22 : List Endpoint := [⟨17, true, (151677/1000000)⟩, ⟨16, true, (70789/500000)⟩, ⟨479, true, (55793/500000)⟩, ⟨478, true, (130547/1000000)⟩, ⟨126, true, (152849/1000000)⟩, ⟨679, true, (5111/50000)⟩, ⟨678, true, (139653/1000000)⟩, ⟨378, true, (76263/500000)⟩] ++ kept22
theorem checked22 : replayWithCorners facts clauses kept22 steps22 = some state22 := by
  decide +kernel

def steps23 : List Step := [⟨.barycentric ⟨(3,4,9), 7, 1,6, false⟩, [49, 2, 73, 27, 74, 12, 10], ⟨167, true, (128741/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [47, 0, 12, 71, 72, 70, 32], ⟨579, true, (25399/200000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 0,2, false⟩, [50, 69, 5, 72, 21, 95, 93], ⟨27, true, (146041/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 2,1, true⟩, [48, 8, 5, 14, 43, 7, 28], ⟨127, true, (213251/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 0,3, false⟩, [51, 71, 26, 24, 45, 42, 41], ⟨37, true, (71337/200000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 0,6, false⟩, [52, 72, 27, 25, 40, 6, 91], ⟨67, true, (125641/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 3,6, true⟩, [53, 73, 28, 26, 34, 80, 19], ⟨367, true, (105949/1000000)⟩⟩, ⟨.polynomial 40, [48, 67], ⟨58, true, (50789/125000)⟩⟩]
def state23 : List Endpoint := [⟨58, true, (50789/125000)⟩, ⟨367, true, (105949/1000000)⟩, ⟨67, true, (125641/1000000)⟩, ⟨37, true, (71337/200000)⟩, ⟨127, true, (213251/1000000)⟩, ⟨27, true, (146041/1000000)⟩, ⟨579, true, (25399/200000)⟩, ⟨167, true, (128741/1000000)⟩] ++ state22
theorem checked23 : replayWithCorners facts clauses state22 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.polynomial 41, [1, 76], ⟨35, true, (705799/1000000)⟩⟩, ⟨.polynomial 42, [89, 8], ⟨124, true, (728591/1000000)⟩⟩, ⟨.polynomial 43, [90, 15], ⟨249, true, (70207/100000)⟩⟩, ⟨.polynomial 44, [101, 12, 85], ⟨13, true, (163789/500000)⟩⟩, ⟨.polynomial 45, [102, 98, 25], ⟨38, true, (308413/1000000)⟩⟩, ⟨.polynomial 46, [102, 13, 83], ⟨14, true, (337677/1000000)⟩⟩, ⟨.polynomial 47, [102, 8, 82], ⟨56, true, (311641/1000000)⟩⟩, ⟨.polynomial 61, [100, 19, 89], ⟨123, true, (338849/1000000)⟩⟩]
def state24 : List Endpoint := [⟨123, true, (338849/1000000)⟩, ⟨56, true, (311641/1000000)⟩, ⟨14, true, (337677/1000000)⟩, ⟨38, true, (308413/1000000)⟩, ⟨13, true, (163789/500000)⟩, ⟨249, true, (70207/100000)⟩, ⟨124, true, (728591/1000000)⟩, ⟨35, true, (705799/1000000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def kept25 : List Endpoint := [⟨123, true, (338849/1000000)⟩, ⟨56, true, (311641/1000000)⟩, ⟨14, true, (337677/1000000)⟩, ⟨38, true, (308413/1000000)⟩, ⟨13, true, (163789/500000)⟩, ⟨249, true, (70207/100000)⟩, ⟨124, true, (728591/1000000)⟩, ⟨35, true, (705799/1000000)⟩, ⟨58, true, (50789/125000)⟩, ⟨67, true, (125641/1000000)⟩, ⟨37, true, (71337/200000)⟩, ⟨127, true, (213251/1000000)⟩, ⟨27, true, (146041/1000000)⟩, ⟨579, true, (25399/200000)⟩, ⟨17, true, (151677/1000000)⟩, ⟨16, true, (70789/500000)⟩, ⟨478, true, (130547/1000000)⟩, ⟨679, true, (5111/50000)⟩, ⟨678, true, (139653/1000000)⟩, ⟨568, true, (96761/500000)⟩, ⟨179, true, (95627/1000000)⟩, ⟨467, true, (8787/62500)⟩, ⟨127, false, (228787/500000)⟩, ⟨245, true, (373801/1000000)⟩, ⟨279, true, (155363/1000000)⟩, ⟨149, true, (99881/1000000)⟩, ⟨248, true, (62121/500000)⟩, ⟨469, false, (156877/250000)⟩, ⟨146, false, (622379/1000000)⟩, ⟨158, false, (159614504451/200000000000)⟩, ⟨148, false, (728668033151/1000000000000)⟩, ⟨349, false, (32926429041/40000000000)⟩, ⟨134, false, (436927700739/500000000000)⟩, ⟨128, false, (417994040589/500000000000)⟩, ⟨259, false, (187121/250000)⟩, ⟨249, false, (876249/1000000)⟩, ⟨124, false, (875316767733/1000000000000)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (20483948749/31250000000)⟩, ⟨15, false, (8193601143/12500000000)⟩, ⟨14, false, (46969/62500)⟩, ⟨45, false, (69/100)⟩, ⟨38, false, (109464307739/200000000000)⟩, ⟨13, false, (8193601143/12500000000)⟩, ⟨35, false, (174447/200000)⟩, ⟨34, false, (82452218287/100000000000)⟩, ⟨28, false, (131432385569/250000000000)⟩, ⟨25, false, (677723078991/1000000000000)⟩, ⟨24, false, (84949274677/125000000000)⟩, ⟨178, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨145, true, (15750991867/125000000000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (31577251799/62500000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (89228213291/200000000000)⟩, ⟨345, true, (25553/200000)⟩, ⟨268, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨28, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked25 : references state24 [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 12, 13, 14, 16, 17, 19, 21, 22, 24, 25, 27, 33, 34, 37, 40, 42, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109] = some kept25 := by decide +kernel

def steps25 : List Step := [⟨.polynomial 2, [36, 11, 52], ⟨247, false, (284533/500000)⟩⟩, ⟨.polynomial 49, [66, 63, 22], ⟨247, true, (5103/15625)⟩⟩, ⟨.polynomial 51, [66, 63, 21], ⟨258, true, (189761/500000)⟩⟩, ⟨.polynomial 52, [66, 27, 16], ⟨259, true, (187679/500000)⟩⟩, ⟨.polynomial 53, [66, 65, 22], ⟨278, true, (325653/1000000)⟩⟩, ⟨.polynomial 54, [57, 21, 54], ⟨148, true, (316547/1000000)⟩⟩, ⟨.polynomial 55, [56, 19, 23], ⟨569, true, (64443/200000)⟩⟩, ⟨.polynomial 4, [7, 33, 73, 13, 40], ⟨234, true, (131411/1000000)⟩⟩]
def state25 : List Endpoint := [⟨234, true, (131411/1000000)⟩, ⟨569, true, (64443/200000)⟩, ⟨148, true, (316547/1000000)⟩, ⟨278, true, (325653/1000000)⟩, ⟨259, true, (187679/500000)⟩, ⟨258, true, (189761/500000)⟩, ⟨247, true, (5103/15625)⟩, ⟨247, false, (284533/500000)⟩] ++ kept25
theorem checked25 : replayWithCorners facts clauses kept25 steps25 = some state25 := by
  decide +kernel

def steps26 : List Step := [⟨.polynomial 6, [73, 4, 13, 72, 45], ⟨269, true, (72609/500000)⟩⟩, ⟨.polynomial 62, [15, 71, 74, 20, 8], ⟨126, true, (153921/1000000)⟩⟩, ⟨.polynomial 7, [17, 68, 13, 70, 55], ⟨358, true, (127399/1000000)⟩⟩, ⟨.polynomial 8, [18, 67, 83, 68, 54], ⟨356, true, (8591/50000)⟩⟩, ⟨.polynomial 10, [4, 64, 10, 71, 48], ⟨347, true, (180423/1000000)⟩⟩, ⟨.polynomial 11, [5, 7, 19, 71, 45], ⟨248, true, (62571/500000)⟩⟩, ⟨.polynomial 12, [89, 39, 83, 20, 54], ⟨129, true, (25631/250000)⟩⟩, ⟨.polynomial 13, [19, 66, 84, 72, 54], ⟨139, true, (59079/500000)⟩⟩]
def state26 : List Endpoint := [⟨139, true, (59079/500000)⟩, ⟨129, true, (25631/250000)⟩, ⟨248, true, (62571/500000)⟩, ⟨347, true, (180423/1000000)⟩, ⟨356, true, (8591/50000)⟩, ⟨358, true, (127399/1000000)⟩, ⟨126, true, (153921/1000000)⟩, ⟨269, true, (72609/500000)⟩] ++ state25
theorem checked26 : replayWithCorners facts clauses state25 steps26 = some state26 := by
  decide +kernel

def steps27 : List Step := [⟨.polynomial 15, [14, 65, 11, 68, 38], ⟨478, true, (66283/500000)⟩⟩, ⟨.polynomial 16, [22, 68, 2, 70, 51], ⟨149, true, (99971/1000000)⟩⟩, ⟨.polynomial 17, [24, 86, 12, 92, 4, 33, 51], ⟨46, true, (6873/50000)⟩⟩, ⟨.polynomial 20, [42, 75, 83, 78, 84, 76, 57], ⟨456, true, (37603/200000)⟩⟩, ⟨.polynomial 28, [83, 14, 15, 74, 17, 72, 56], ⟨578, true, (24167/200000)⟩⟩, ⟨.polynomial 57, [83, 3, 38, 27, 12, 73, 49], ⟨279, true, (78151/500000)⟩⟩, ⟨.polynomial 58, [45, 42, 75, 33, 18, 74, 57], ⟨157, true, (20653/200000)⟩⟩, ⟨.polynomial 30, [97, 4, 88], ⟨24, true, (16173/50000)⟩⟩]
def state27 : List Endpoint := [⟨24, true, (16173/50000)⟩, ⟨157, true, (20653/200000)⟩, ⟨279, true, (78151/500000)⟩, ⟨578, true, (24167/200000)⟩, ⟨456, true, (37603/200000)⟩, ⟨46, true, (6873/50000)⟩, ⟨149, true, (99971/1000000)⟩, ⟨478, true, (66283/500000)⟩] ++ state26
theorem checked27 : replayWithCorners facts clauses state26 steps27 = some state27 := by
  decide +kernel

def steps28 : List Step := [⟨.polynomial 32, [91, 88, 12], ⟨235, true, (17891/50000)⟩⟩, ⟨.polynomial 33, [92, 15, 81], ⟨123, true, (339921/1000000)⟩⟩, ⟨.polynomial 34, [91, 90, 6], ⟨245, true, (74803/200000)⟩⟩, ⟨.polynomial 63, [63, 25, 79], ⟨127, false, (18229/40000)⟩⟩, ⟨.polynomial 37, [80, 11, 77], ⟨148, true, (159283/500000)⟩⟩, ⟨.polynomial 38, [6, 8, 78], ⟨158, true, (3171/10000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 0,5, false⟩, [78, 95, 11, 104, 77, 71], ⟨56, false, (593093/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 3,8, false⟩, [79, 96, 12, 105, 34, 97, 89], ⟨368, true, (61239/500000)⟩⟩]
def state28 : List Endpoint := [⟨368, true, (61239/500000)⟩, ⟨56, false, (593093/1000000)⟩, ⟨158, true, (3171/10000)⟩, ⟨148, true, (159283/500000)⟩, ⟨127, false, (18229/40000)⟩, ⟨245, true, (74803/200000)⟩, ⟨123, true, (339921/1000000)⟩, ⟨235, true, (17891/50000)⟩] ++ state27
theorem checked28 : replayWithCorners facts clauses state27 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.barycentric ⟨(0,2,5), 7, 3,5, false⟩, [79, 95, 102, 44, 39, 7], ⟨357, true, (72977/500000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,1, false⟩, [79, 94, 101, 107, 35, 39, 4], ⟨146, true, (197239/500000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [80, 95, 102, 108, 105, 32, 17], ⟨467, true, (3533/25000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [79, 23, 36, 107, 104, 19, 86], ⟨169, true, (25497/250000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [80, 3, 106, 46, 105, 20, 87], ⟨179, true, (47841/500000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 5,8, true⟩, [80, 93, 52, 109, 45, 26, 7], ⟨568, true, (38777/200000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 3,8, false⟩, [7, 88, 47, 108, 41, 27, 6], ⟨378, true, (38169/250000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,8, true⟩, [77, 95, 29, 106, 34, 0, 88], ⟨678, true, (140021/1000000)⟩⟩]
def state29 : List Endpoint := [⟨678, true, (140021/1000000)⟩, ⟨378, true, (38169/250000)⟩, ⟨568, true, (38777/200000)⟩, ⟨179, true, (47841/500000)⟩, ⟨169, true, (25497/250000)⟩, ⟨467, true, (3533/25000)⟩, ⟨146, true, (197239/500000)⟩, ⟨357, true, (72977/500000)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def kept30 : List Endpoint := [⟨678, true, (140021/1000000)⟩, ⟨568, true, (38777/200000)⟩, ⟨179, true, (47841/500000)⟩, ⟨169, true, (25497/250000)⟩, ⟨467, true, (3533/25000)⟩, ⟨146, true, (197239/500000)⟩, ⟨368, true, (61239/500000)⟩, ⟨148, true, (159283/500000)⟩, ⟨127, false, (18229/40000)⟩, ⟨245, true, (74803/200000)⟩, ⟨123, true, (339921/1000000)⟩, ⟨24, true, (16173/50000)⟩, ⟨157, true, (20653/200000)⟩, ⟨279, true, (78151/500000)⟩, ⟨578, true, (24167/200000)⟩, ⟨149, true, (99971/1000000)⟩, ⟨478, true, (66283/500000)⟩, ⟨129, true, (25631/250000)⟩, ⟨248, true, (62571/500000)⟩, ⟨347, true, (180423/1000000)⟩, ⟨356, true, (8591/50000)⟩, ⟨126, true, (153921/1000000)⟩, ⟨569, true, (64443/200000)⟩, ⟨247, true, (5103/15625)⟩, ⟨247, false, (284533/500000)⟩, ⟨56, true, (311641/1000000)⟩, ⟨14, true, (337677/1000000)⟩, ⟨38, true, (308413/1000000)⟩, ⟨13, true, (163789/500000)⟩, ⟨249, true, (70207/100000)⟩, ⟨124, true, (728591/1000000)⟩, ⟨35, true, (705799/1000000)⟩, ⟨127, true, (213251/1000000)⟩, ⟨17, true, (151677/1000000)⟩, ⟨469, false, (156877/250000)⟩, ⟨146, false, (622379/1000000)⟩, ⟨158, false, (159614504451/200000000000)⟩, ⟨148, false, (728668033151/1000000000000)⟩, ⟨349, false, (32926429041/40000000000)⟩, ⟨134, false, (436927700739/500000000000)⟩, ⟨128, false, (417994040589/500000000000)⟩, ⟨259, false, (187121/250000)⟩, ⟨249, false, (876249/1000000)⟩, ⟨124, false, (875316767733/1000000000000)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (20483948749/31250000000)⟩, ⟨15, false, (8193601143/12500000000)⟩, ⟨14, false, (46969/62500)⟩, ⟨45, false, (69/100)⟩, ⟨38, false, (109464307739/200000000000)⟩, ⟨13, false, (8193601143/12500000000)⟩, ⟨35, false, (174447/200000)⟩, ⟨34, false, (82452218287/100000000000)⟩, ⟨28, false, (131432385569/250000000000)⟩, ⟨25, false, (677723078991/1000000000000)⟩, ⟨24, false, (84949274677/125000000000)⟩, ⟨178, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨145, true, (15750991867/125000000000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (31577251799/62500000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (89228213291/200000000000)⟩, ⟨345, true, (25553/200000)⟩, ⟨268, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨28, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked30 : references state29 [0, 2, 3, 4, 5, 6, 8, 11, 12, 13, 14, 16, 17, 18, 19, 22, 23, 25, 26, 27, 28, 30, 33, 38, 39, 41, 42, 43, 44, 45, 46, 47, 51, 54, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115] = some kept30 := by decide +kernel

def steps30 : List Step := [⟨.barycentric ⟨(2,3,1), 6, 7,9, false⟩, [45, 63, 21, 74, 13, 62, 2], ⟨679, true, (102361/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 4,9, false⟩, [44, 60, 33, 24, 30, 16], ⟨479, true, (111893/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 0,1, true⟩, [26, 6, 71, 74, 84, 28, 35], ⟨16, true, (5703/40000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 0,1, true⟩, [41, 1, 65, 22, 31, 29, 79], ⟨17, true, (152529/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 1,6, false⟩, [42, 2, 66, 23, 67, 9, 7], ⟨167, true, (12903/100000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [40, 0, 9, 64, 65, 63, 27], ⟨579, true, (509/4000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 0,2, false⟩, [43, 62, 22, 65, 17, 88, 86], ⟨27, true, (18269/125000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 2,1, true⟩, [41, 6, 5, 11, 37, 28, 24], ⟨127, true, (106907/500000)⟩⟩]
def state30 : List Endpoint := [⟨127, true, (106907/500000)⟩, ⟨27, true, (18269/125000)⟩, ⟨579, true, (509/4000)⟩, ⟨167, true, (12903/100000)⟩, ⟨17, true, (152529/1000000)⟩, ⟨16, true, (5703/40000)⟩, ⟨479, true, (111893/1000000)⟩, ⟨679, true, (102361/1000000)⟩] ++ kept30
theorem checked30 : replayWithCorners facts clauses kept30 steps30 = some state30 := by
  decide +kernel

def steps31 : List Step := [⟨.barycentric ⟨(5,1,8), 7, 0,3, false⟩, [44, 64, 22, 20, 39, 36, 35], ⟨37, true, (178811/500000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 0,6, false⟩, [45, 65, 23, 21, 34, 6, 84], ⟨67, true, (3937/31250)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 3,6, true⟩, [46, 66, 24, 22, 30, 73, 16], ⟨367, true, (105999/1000000)⟩⟩, ⟨.polynomial 40, [42, 60], ⟨58, true, (406457/1000000)⟩⟩, ⟨.polynomial 41, [1, 69], ⟨35, true, (705849/1000000)⟩⟩, ⟨.polynomial 42, [82, 8], ⟨124, true, (9111/12500)⟩⟩, ⟨.polynomial 43, [83, 13], ⟨249, true, (702211/1000000)⟩⟩, ⟨.polynomial 44, [94, 12, 78], ⟨13, true, (13143/40000)⟩⟩]
def state31 : List Endpoint := [⟨13, true, (13143/40000)⟩, ⟨249, true, (702211/1000000)⟩, ⟨124, true, (9111/12500)⟩, ⟨35, true, (705849/1000000)⟩, ⟨58, true, (406457/1000000)⟩, ⟨367, true, (105999/1000000)⟩, ⟨67, true, (3937/31250)⟩, ⟨37, true, (178811/500000)⟩] ++ state30
theorem checked31 : replayWithCorners facts clauses state30 steps31 = some state31 := by
  decide +kernel

def steps32 : List Step := [⟨.polynomial 45, [95, 91, 22], ⟨38, true, (154239/500000)⟩⟩, ⟨.polynomial 46, [95, 13, 76], ⟨14, true, (338529/1000000)⟩⟩, ⟨.polynomial 47, [95, 8, 75], ⟨56, true, (19499/62500)⟩⟩, ⟨.polynomial 2, [62, 11, 78], ⟨247, false, (568503/1000000)⟩⟩, ⟨.polynomial 49, [92, 89, 24], ⟨247, true, (8183/25000)⟩⟩, ⟨.polynomial 51, [92, 89, 22], ⟨258, true, (75977/200000)⟩⟩, ⟨.polynomial 52, [92, 35, 16], ⟨259, true, (47069/125000)⟩⟩, ⟨.polynomial 53, [92, 91, 23], ⟨278, true, (326021/1000000)⟩⟩]
def state32 : List Endpoint := [⟨278, true, (326021/1000000)⟩, ⟨259, true, (47069/125000)⟩, ⟨258, true, (75977/200000)⟩, ⟨247, true, (8183/25000)⟩, ⟨247, false, (568503/1000000)⟩, ⟨56, true, (19499/62500)⟩, ⟨14, true, (338529/1000000)⟩, ⟨38, true, (154239/500000)⟩] ++ state31
theorem checked32 : replayWithCorners facts clauses state31 steps32 = some state32 := by
  decide +kernel

def steps33 : List Step := [⟨.polynomial 55, [81, 18, 23], ⟨569, true, (322611/1000000)⟩⟩, ⟨.polynomial 4, [35, 43, 98, 11, 65], ⟨234, true, (2062/15625)⟩⟩, ⟨.polynomial 6, [98, 3, 11, 97, 70], ⟨269, true, (72699/500000)⟩⟩, ⟨.polynomial 62, [13, 96, 99, 19, 7], ⟨126, true, (38553/250000)⟩⟩, ⟨.polynomial 7, [15, 93, 11, 95, 80], ⟨358, true, (25483/200000)⟩⟩, ⟨.polynomial 8, [16, 92, 108, 93, 79], ⟨356, true, (171827/1000000)⟩⟩, ⟨.polynomial 10, [4, 89, 9, 96, 73], ⟨347, true, (180853/1000000)⟩⟩, ⟨.polynomial 11, [5, 38, 17, 96, 70], ⟨248, true, (1571/12500)⟩⟩]
def state33 : List Endpoint := [⟨248, true, (1571/12500)⟩, ⟨347, true, (180853/1000000)⟩, ⟨356, true, (171827/1000000)⟩, ⟨358, true, (25483/200000)⟩, ⟨126, true, (38553/250000)⟩, ⟨269, true, (72699/500000)⟩, ⟨234, true, (2062/15625)⟩, ⟨569, true, (322611/1000000)⟩] ++ state32
theorem checked33 : replayWithCorners facts clauses state32 steps33 = some state33 := by
  decide +kernel

def kept34 : List Endpoint := [⟨248, true, (1571/12500)⟩, ⟨347, true, (180853/1000000)⟩, ⟨356, true, (171827/1000000)⟩, ⟨358, true, (25483/200000)⟩, ⟨126, true, (38553/250000)⟩, ⟨269, true, (72699/500000)⟩, ⟨569, true, (322611/1000000)⟩, ⟨278, true, (326021/1000000)⟩, ⟨259, true, (47069/125000)⟩, ⟨258, true, (75977/200000)⟩, ⟨247, true, (8183/25000)⟩, ⟨247, false, (568503/1000000)⟩, ⟨56, true, (19499/62500)⟩, ⟨14, true, (338529/1000000)⟩, ⟨38, true, (154239/500000)⟩, ⟨13, true, (13143/40000)⟩, ⟨249, true, (702211/1000000)⟩, ⟨124, true, (9111/12500)⟩, ⟨35, true, (705849/1000000)⟩, ⟨58, true, (406457/1000000)⟩, ⟨67, true, (3937/31250)⟩, ⟨37, true, (178811/500000)⟩, ⟨127, true, (106907/500000)⟩, ⟨27, true, (18269/125000)⟩, ⟨17, true, (152529/1000000)⟩, ⟨16, true, (5703/40000)⟩, ⟨679, true, (102361/1000000)⟩, ⟨179, true, (47841/500000)⟩, ⟨148, true, (159283/500000)⟩, ⟨127, false, (18229/40000)⟩, ⟨245, true, (74803/200000)⟩, ⟨149, true, (99971/1000000)⟩, ⟨469, false, (156877/250000)⟩, ⟨146, false, (622379/1000000)⟩, ⟨158, false, (159614504451/200000000000)⟩, ⟨148, false, (728668033151/1000000000000)⟩, ⟨349, false, (32926429041/40000000000)⟩, ⟨134, false, (436927700739/500000000000)⟩, ⟨128, false, (417994040589/500000000000)⟩, ⟨259, false, (187121/250000)⟩, ⟨249, false, (876249/1000000)⟩, ⟨124, false, (875316767733/1000000000000)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (20483948749/31250000000)⟩, ⟨15, false, (8193601143/12500000000)⟩, ⟨14, false, (46969/62500)⟩, ⟨45, false, (69/100)⟩, ⟨38, false, (109464307739/200000000000)⟩, ⟨13, false, (8193601143/12500000000)⟩, ⟨35, false, (174447/200000)⟩, ⟨34, false, (82452218287/100000000000)⟩, ⟨28, false, (131432385569/250000000000)⟩, ⟨25, false, (677723078991/1000000000000)⟩, ⟨24, false, (84949274677/125000000000)⟩, ⟨178, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨145, true, (15750991867/125000000000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (31577251799/62500000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (89228213291/200000000000)⟩, ⟨345, true, (25553/200000)⟩, ⟨268, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨28, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked34 : references state33 [0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 22, 23, 24, 25, 28, 29, 31, 34, 39, 40, 41, 47, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114] = some kept34 := by decide +kernel

def steps34 : List Step := [⟨.polynomial 12, [80, 31, 74, 17, 45], ⟨129, true, (102571/1000000)⟩⟩, ⟨.polynomial 13, [16, 57, 75, 63, 45], ⟨139, true, (1183/10000)⟩⟩, ⟨.polynomial 15, [12, 56, 9, 59, 31], ⟨478, true, (133327/1000000)⟩⟩, ⟨.polynomial 16, [19, 59, 2, 61, 42], ⟨149, true, (19999/200000)⟩⟩, ⟨.polynomial 17, [21, 77, 32, 83, 4, 29, 42], ⟨46, true, (68979/500000)⟩⟩, ⟨.polynomial 20, [35, 66, 74, 69, 75, 67, 48], ⟨456, true, (37609/200000)⟩⟩, ⟨.polynomial 28, [74, 34, 13, 65, 15, 63, 47], ⟨578, true, (121141/1000000)⟩⟩, ⟨.polynomial 57, [74, 3, 33, 24, 12, 64, 40], ⟨279, true, (31309/200000)⟩⟩]
def state34 : List Endpoint := [⟨279, true, (31309/200000)⟩, ⟨578, true, (121141/1000000)⟩, ⟨456, true, (37609/200000)⟩, ⟨46, true, (68979/500000)⟩, ⟨149, true, (19999/200000)⟩, ⟨478, true, (133327/1000000)⟩, ⟨139, true, (1183/10000)⟩, ⟨129, true, (102571/1000000)⟩] ++ kept34
theorem checked34 : replayWithCorners facts clauses kept34 steps34 = some state34 := by
  decide +kernel

def steps35 : List Step := [⟨.polynomial 58, [38, 35, 66, 30, 16, 65, 48], ⟨157, true, (51749/500000)⟩⟩, ⟨.polynomial 32, [81, 78, 11], ⟨235, true, (357827/1000000)⟩⟩, ⟨.polynomial 33, [82, 14, 71], ⟨123, true, (85053/250000)⟩⟩, ⟨.polynomial 34, [81, 80, 5], ⟨245, true, (74809/200000)⟩⟩, ⟨.polynomial 63, [53, 22, 69], ⟨127, false, (454997/1000000)⟩⟩, ⟨.polynomial 37, [70, 10, 67], ⟨148, true, (319327/1000000)⟩⟩, ⟨.polynomial 38, [5, 7, 68], ⟨158, true, (317639/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 0,5, false⟩, [68, 85, 10, 94, 67, 61], ⟨56, false, (148271/250000)⟩⟩]
def state35 : List Endpoint := [⟨56, false, (148271/250000)⟩, ⟨158, true, (317639/1000000)⟩, ⟨148, true, (319327/1000000)⟩, ⟨127, false, (454997/1000000)⟩, ⟨245, true, (74809/200000)⟩, ⟨123, true, (85053/250000)⟩, ⟨235, true, (357827/1000000)⟩, ⟨157, true, (51749/500000)⟩] ++ state34
theorem checked35 : replayWithCorners facts clauses state34 steps35 = some state35 := by
  decide +kernel

def steps36 : List Step := [⟨.barycentric ⟨(0,2,4), 6, 3,8, false⟩, [69, 86, 11, 95, 30, 87, 79], ⟨368, true, (122487/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 3,5, false⟩, [69, 85, 92, 40, 35, 7], ⟨357, true, (72981/500000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,1, false⟩, [69, 84, 91, 97, 31, 35, 4], ⟨146, true, (98793/250000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [70, 85, 92, 98, 95, 29, 16], ⟨467, true, (8849/62500)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [69, 22, 32, 97, 94, 18, 76], ⟨169, true, (102049/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [70, 3, 96, 42, 95, 19, 77], ⟨179, true, (95697/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 5,8, true⟩, [70, 83, 47, 99, 41, 25, 7], ⟨568, true, (193993/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 3,8, false⟩, [7, 78, 43, 98, 37, 26, 6], ⟨378, true, (76349/500000)⟩⟩]
def state36 : List Endpoint := [⟨378, true, (76349/500000)⟩, ⟨568, true, (193993/1000000)⟩, ⟨179, true, (95697/1000000)⟩, ⟨169, true, (102049/1000000)⟩, ⟨467, true, (8849/62500)⟩, ⟨146, true, (98793/250000)⟩, ⟨357, true, (72981/500000)⟩, ⟨368, true, (122487/1000000)⟩] ++ state35
theorem checked36 : replayWithCorners facts clauses state35 steps36 = some state36 := by
  decide +kernel

def steps37 : List Step := [⟨.barycentric ⟨(2,3,1), 6, 7,8, true⟩, [67, 85, 28, 96, 31, 0, 78], ⟨678, true, (28021/200000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,9, false⟩, [68, 86, 29, 97, 17, 85, 3], ⟨679, true, (51199/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 4,9, false⟩, [67, 83, 48, 36, 42, 22], ⟨479, true, (14/125)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 0,1, true⟩, [38, 7, 94, 97, 107, 40, 51], ⟨16, true, (142903/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 0,1, true⟩, [64, 1, 88, 29, 43, 41, 102], ⟨17, true, (19099/125000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 1,6, false⟩, [65, 2, 89, 30, 90, 10, 8], ⟨167, true, (129127/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [63, 0, 10, 87, 88, 86, 36], ⟨579, true, (127309/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 2,1, true⟩, [63, 5, 4, 11, 48, 35, 30], ⟨127, true, (21399/100000)⟩⟩]
def state37 : List Endpoint := [⟨127, true, (21399/100000)⟩, ⟨579, true, (127309/1000000)⟩, ⟨167, true, (129127/1000000)⟩, ⟨17, true, (19099/125000)⟩, ⟨16, true, (142903/1000000)⟩, ⟨479, true, (14/125)⟩, ⟨679, true, (51199/500000)⟩, ⟨678, true, (28021/200000)⟩] ++ state36
theorem checked37 : replayWithCorners facts clauses state36 steps37 = some state37 := by
  decide +kernel

def kept38 : List Endpoint := [⟨127, true, (21399/100000)⟩, ⟨579, true, (127309/1000000)⟩, ⟨167, true, (129127/1000000)⟩, ⟨17, true, (19099/125000)⟩, ⟨16, true, (142903/1000000)⟩, ⟨679, true, (51199/500000)⟩, ⟨678, true, (28021/200000)⟩, ⟨568, true, (193993/1000000)⟩, ⟨179, true, (95697/1000000)⟩, ⟨467, true, (8849/62500)⟩, ⟨368, true, (122487/1000000)⟩, ⟨148, true, (319327/1000000)⟩, ⟨127, false, (454997/1000000)⟩, ⟨245, true, (74809/200000)⟩, ⟨123, true, (85053/250000)⟩, ⟨235, true, (357827/1000000)⟩, ⟨157, true, (51749/500000)⟩, ⟨279, true, (31309/200000)⟩, ⟨578, true, (121141/1000000)⟩, ⟨149, true, (19999/200000)⟩, ⟨248, true, (1571/12500)⟩, ⟨356, true, (171827/1000000)⟩, ⟨56, true, (19499/62500)⟩, ⟨38, true, (154239/500000)⟩, ⟨13, true, (13143/40000)⟩, ⟨35, true, (705849/1000000)⟩, ⟨469, false, (156877/250000)⟩, ⟨146, false, (622379/1000000)⟩, ⟨158, false, (159614504451/200000000000)⟩, ⟨148, false, (728668033151/1000000000000)⟩, ⟨349, false, (32926429041/40000000000)⟩, ⟨134, false, (436927700739/500000000000)⟩, ⟨128, false, (417994040589/500000000000)⟩, ⟨259, false, (187121/250000)⟩, ⟨249, false, (876249/1000000)⟩, ⟨124, false, (875316767733/1000000000000)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (20483948749/31250000000)⟩, ⟨15, false, (8193601143/12500000000)⟩, ⟨14, false, (46969/62500)⟩, ⟨45, false, (69/100)⟩, ⟨38, false, (109464307739/200000000000)⟩, ⟨13, false, (8193601143/12500000000)⟩, ⟨35, false, (174447/200000)⟩, ⟨34, false, (82452218287/100000000000)⟩, ⟨28, false, (131432385569/250000000000)⟩, ⟨25, false, (677723078991/1000000000000)⟩, ⟨24, false, (84949274677/125000000000)⟩, ⟨178, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨145, true, (15750991867/125000000000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (31577251799/62500000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (89228213291/200000000000)⟩, ⟨345, true, (25553/200000)⟩, ⟨268, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨28, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked38 : references state37 [0, 1, 2, 3, 4, 6, 7, 9, 10, 12, 15, 18, 19, 20, 21, 22, 23, 24, 25, 28, 32, 34, 44, 46, 47, 50, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112] = some kept38 := by decide +kernel

def steps38 : List Step := [⟨.barycentric ⟨(5,1,8), 7, 0,3, false⟩, [28, 48, 18, 16, 25, 24, 23], ⟨37, true, (178917/500000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 0,6, false⟩, [29, 49, 19, 17, 23, 5, 68], ⟨67, true, (126093/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 3,6, true⟩, [30, 50, 20, 18, 23, 57, 12], ⟨367, true, (106009/1000000)⟩⟩, ⟨.polynomial 40, [28, 44], ⟨58, true, (203243/500000)⟩⟩, ⟨.polynomial 41, [1, 53], ⟨35, true, (705859/1000000)⟩⟩, ⟨.polynomial 42, [66, 7], ⟨124, true, (728977/1000000)⟩⟩, ⟨.polynomial 43, [67, 11], ⟨249, true, (87781/125000)⟩⟩, ⟨.polynomial 44, [78, 11, 62], ⟨13, true, (328903/1000000)⟩⟩]
def state38 : List Endpoint := [⟨13, true, (328903/1000000)⟩, ⟨249, true, (87781/125000)⟩, ⟨124, true, (728977/1000000)⟩, ⟨35, true, (705859/1000000)⟩, ⟨58, true, (203243/500000)⟩, ⟨367, true, (106009/1000000)⟩, ⟨67, true, (126093/1000000)⟩, ⟨37, true, (178917/500000)⟩] ++ kept38
theorem checked38 : replayWithCorners facts clauses kept38 steps38 = some state38 := by
  decide +kernel

def steps39 : List Step := [⟨.polynomial 45, [79, 75, 18], ⟨38, true, (308487/1000000)⟩⟩, ⟨.polynomial 46, [79, 12, 60], ⟨14, true, (42349/125000)⟩⟩, ⟨.polynomial 47, [79, 8, 59], ⟨56, true, (312093/1000000)⟩⟩, ⟨.polynomial 2, [46, 11, 62], ⟨247, false, (568327/1000000)⟩⟩, ⟨.polynomial 49, [76, 73, 21], ⟨247, true, (10237/31250)⟩⟩, ⟨.polynomial 51, [76, 73, 20], ⟨258, true, (379993/1000000)⟩⟩, ⟨.polynomial 52, [76, 31, 15], ⟨259, true, (188427/500000)⟩⟩, ⟨.polynomial 53, [76, 75, 21], ⟨278, true, (65221/200000)⟩⟩]
def state39 : List Endpoint := [⟨278, true, (65221/200000)⟩, ⟨259, true, (188427/500000)⟩, ⟨258, true, (379993/1000000)⟩, ⟨247, true, (10237/31250)⟩, ⟨247, false, (568327/1000000)⟩, ⟨56, true, (312093/1000000)⟩, ⟨14, true, (42349/125000)⟩, ⟨38, true, (308487/1000000)⟩] ++ state38
theorem checked39 : replayWithCorners facts clauses state38 steps39 = some state39 := by
  decide +kernel

def steps40 : List Step := [⟨.polynomial 55, [65, 17, 21], ⟨569, true, (322707/1000000)⟩⟩, ⟨.polynomial 4, [31, 37, 82, 11, 49], ⟨234, true, (132241/1000000)⟩⟩, ⟨.polynomial 6, [82, 3, 11, 81, 54], ⟨269, true, (36361/250000)⟩⟩, ⟨.polynomial 62, [13, 80, 83, 19, 7], ⟨126, true, (30861/200000)⟩⟩, ⟨.polynomial 7, [15, 77, 11, 79, 64], ⟨358, true, (127417/1000000)⟩⟩, ⟨.polynomial 8, [16, 76, 92, 77, 63], ⟨356, true, (42957/250000)⟩⟩, ⟨.polynomial 10, [4, 73, 9, 80, 57], ⟨347, true, (22627/125000)⟩⟩, ⟨.polynomial 11, [5, 34, 17, 80, 54], ⟨248, true, (25181/200000)⟩⟩]
def state40 : List Endpoint := [⟨248, true, (25181/200000)⟩, ⟨347, true, (22627/125000)⟩, ⟨356, true, (42957/250000)⟩, ⟨358, true, (127417/1000000)⟩, ⟨126, true, (30861/200000)⟩, ⟨269, true, (36361/250000)⟩, ⟨234, true, (132241/1000000)⟩, ⟨569, true, (322707/1000000)⟩] ++ state39
theorem checked40 : replayWithCorners facts clauses state39 steps40 = some state40 := by
  decide +kernel

def steps41 : List Step := [⟨.polynomial 64, [19, 86, 93, 39, 70], ⟨357, true, (145963/1000000)⟩⟩, ⟨.polynomial 12, [99, 44, 93, 19, 64], ⟨129, true, (51293/500000)⟩⟩, ⟨.polynomial 13, [18, 76, 94, 82, 64], ⟨139, true, (59173/500000)⟩⟩, ⟨.polynomial 15, [14, 75, 11, 78, 39], ⟨478, true, (33403/250000)⟩⟩, ⟨.polynomial 16, [21, 78, 2, 80, 61], ⟨149, true, (100001/1000000)⟩⟩, ⟨.polynomial 17, [23, 96, 40, 102, 5, 33, 61], ⟨46, true, (138141/1000000)⟩⟩, ⟨.polynomial 20, [43, 85, 93, 88, 94, 86, 67], ⟨456, true, (3761/20000)⟩⟩, ⟨.polynomial 28, [93, 42, 15, 84, 17, 82, 66], ⟨578, true, (24249/200000)⟩⟩]
def state41 : List Endpoint := [⟨578, true, (24249/200000)⟩, ⟨456, true, (3761/20000)⟩, ⟨46, true, (138141/1000000)⟩, ⟨149, true, (100001/1000000)⟩, ⟨478, true, (33403/250000)⟩, ⟨139, true, (59173/500000)⟩, ⟨129, true, (51293/500000)⟩, ⟨357, true, (145963/1000000)⟩] ++ state40
theorem checked41 : replayWithCorners facts clauses state40 steps41 = some state41 := by
  decide +kernel

def steps42 : List Step := [⟨.polynomial 57, [93, 3, 37, 26, 13, 83, 59], ⟨279, true, (39153/250000)⟩⟩, ⟨.polynomial 58, [46, 41, 85, 33, 18, 84, 67], ⟨157, true, (103559/1000000)⟩⟩, ⟨.polynomial 30, [107, 4, 98], ⟨24, true, (324141/1000000)⟩⟩, ⟨.polynomial 33, [101, 15, 90], ⟨123, true, (68061/200000)⟩⟩, ⟨.polynomial 34, [100, 99, 5], ⟨245, true, (7481/20000)⟩⟩, ⟨.polynomial 63, [72, 24, 88], ⟨127, false, (454733/1000000)⟩⟩, ⟨.polynomial 37, [89, 10, 86], ⟨148, true, (79903/250000)⟩⟩, ⟨.polynomial 38, [5, 7, 87], ⟨158, true, (79451/250000)⟩⟩]
def state42 : List Endpoint := [⟨158, true, (79451/250000)⟩, ⟨148, true, (79903/250000)⟩, ⟨127, false, (454733/1000000)⟩, ⟨245, true, (7481/20000)⟩, ⟨123, true, (68061/200000)⟩, ⟨24, true, (324141/1000000)⟩, ⟨157, true, (103559/1000000)⟩, ⟨279, true, (39153/250000)⟩] ++ state41
theorem checked42 : replayWithCorners facts clauses state41 steps42 = some state42 := by
  decide +kernel

def steps43 : List Step := [⟨.barycentric ⟨(0,2,4), 6, 0,5, false⟩, [87, 104, 10, 113, 86, 80], ⟨56, false, (593081/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 3,8, false⟩, [88, 105, 11, 114, 32, 106, 98], ⟨368, true, (15311/125000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,1, false⟩, [87, 102, 109, 115, 32, 36, 3], ⟨146, true, (19771/50000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [88, 103, 110, 116, 113, 30, 15], ⟨467, true, (141681/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [87, 22, 33, 115, 112, 17, 94], ⟨169, true, (102069/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [88, 20, 114, 44, 113, 18, 95], ⟨179, true, (47851/500000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 5,8, true⟩, [88, 101, 50, 117, 42, 25, 6], ⟨568, true, (97011/500000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 3,8, false⟩, [6, 96, 45, 116, 38, 26, 5], ⟨378, true, (76351/500000)⟩⟩]
def state43 : List Endpoint := [⟨378, true, (76351/500000)⟩, ⟨568, true, (97011/500000)⟩, ⟨179, true, (47851/500000)⟩, ⟨169, true, (102069/1000000)⟩, ⟨467, true, (141681/1000000)⟩, ⟨146, true, (19771/50000)⟩, ⟨368, true, (15311/125000)⟩, ⟨56, false, (593081/1000000)⟩] ++ state42
theorem checked43 : replayWithCorners facts clauses state42 steps43 = some state43 := by
  decide +kernel

def kept44 : List Endpoint := [⟨378, true, (76351/500000)⟩, ⟨568, true, (97011/500000)⟩, ⟨179, true, (47851/500000)⟩, ⟨169, true, (102069/1000000)⟩, ⟨467, true, (141681/1000000)⟩, ⟨146, true, (19771/50000)⟩, ⟨368, true, (15311/125000)⟩, ⟨148, true, (79903/250000)⟩, ⟨127, false, (454733/1000000)⟩, ⟨245, true, (7481/20000)⟩, ⟨123, true, (68061/200000)⟩, ⟨24, true, (324141/1000000)⟩, ⟨157, true, (103559/1000000)⟩, ⟨279, true, (39153/250000)⟩, ⟨578, true, (24249/200000)⟩, ⟨149, true, (100001/1000000)⟩, ⟨478, true, (33403/250000)⟩, ⟨129, true, (51293/500000)⟩, ⟨248, true, (25181/200000)⟩, ⟨347, true, (22627/125000)⟩, ⟨356, true, (42957/250000)⟩, ⟨126, true, (30861/200000)⟩, ⟨569, true, (322707/1000000)⟩, ⟨278, true, (65221/200000)⟩, ⟨247, true, (10237/31250)⟩, ⟨247, false, (568327/1000000)⟩, ⟨56, true, (312093/1000000)⟩, ⟨14, true, (42349/125000)⟩, ⟨38, true, (308487/1000000)⟩, ⟨13, true, (328903/1000000)⟩, ⟨249, true, (87781/125000)⟩, ⟨124, true, (728977/1000000)⟩, ⟨35, true, (705859/1000000)⟩, ⟨127, true, (21399/100000)⟩, ⟨17, true, (19099/125000)⟩, ⟨469, false, (156877/250000)⟩, ⟨146, false, (622379/1000000)⟩, ⟨158, false, (159614504451/200000000000)⟩, ⟨148, false, (728668033151/1000000000000)⟩, ⟨349, false, (32926429041/40000000000)⟩, ⟨134, false, (436927700739/500000000000)⟩, ⟨128, false, (417994040589/500000000000)⟩, ⟨259, false, (187121/250000)⟩, ⟨249, false, (876249/1000000)⟩, ⟨124, false, (875316767733/1000000000000)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (20483948749/31250000000)⟩, ⟨15, false, (8193601143/12500000000)⟩, ⟨14, false, (46969/62500)⟩, ⟨38, false, (109464307739/200000000000)⟩, ⟨13, false, (8193601143/12500000000)⟩, ⟨35, false, (174447/200000)⟩, ⟨34, false, (82452218287/100000000000)⟩, ⟨28, false, (131432385569/250000000000)⟩, ⟨25, false, (677723078991/1000000000000)⟩, ⟨178, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨145, true, (15750991867/125000000000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (31577251799/62500000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (89228213291/200000000000)⟩, ⟨345, true, (25553/200000)⟩, ⟨268, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨28, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked44 : references state43 [0, 1, 2, 3, 4, 5, 6, 9, 10, 11, 12, 13, 14, 15, 16, 19, 20, 22, 24, 25, 26, 28, 31, 32, 35, 36, 37, 38, 39, 40, 41, 42, 43, 48, 51, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 89, 90, 91, 92, 93, 94, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122] = some kept44 := by decide +kernel

def steps44 : List Step := [⟨.barycentric ⟨(2,3,1), 6, 7,8, true⟩, [46, 62, 21, 73, 23, 0, 55], ⟨678, true, (70063/500000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,9, false⟩, [47, 63, 22, 74, 14, 62, 3], ⟨679, true, (12801/125000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 4,9, false⟩, [46, 60, 35, 26, 32, 17], ⟨479, true, (28009/250000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 0,1, true⟩, [28, 7, 71, 74, 84, 30, 37], ⟨16, true, (28601/200000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 0,1, true⟩, [43, 1, 65, 23, 33, 31, 79], ⟨17, true, (38219/250000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 1,6, false⟩, [44, 2, 66, 24, 67, 10, 8], ⟨167, true, (129161/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [42, 0, 10, 64, 65, 63, 28], ⟨579, true, (31831/250000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 0,2, false⟩, [45, 62, 23, 65, 18, 88, 86], ⟨27, true, (146239/1000000)⟩⟩]
def state44 : List Endpoint := [⟨27, true, (146239/1000000)⟩, ⟨579, true, (31831/250000)⟩, ⟨167, true, (129161/1000000)⟩, ⟨17, true, (38219/250000)⟩, ⟨16, true, (28601/200000)⟩, ⟨479, true, (28009/250000)⟩, ⟨679, true, (12801/125000)⟩, ⟨678, true, (70063/500000)⟩] ++ kept44
theorem checked44 : replayWithCorners facts clauses kept44 steps44 = some state44 := by
  decide +kernel

def steps45 : List Step := [⟨.barycentric ⟨(4,9,6), 7, 2,1, true⟩, [43, 6, 5, 12, 39, 29, 25], ⟨127, true, (42809/200000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 0,3, false⟩, [46, 64, 23, 21, 41, 38, 37], ⟨37, true, (178947/500000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 0,6, false⟩, [47, 65, 24, 22, 36, 6, 84], ⟨67, true, (126127/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 3,6, true⟩, [48, 66, 25, 23, 31, 73, 17], ⟨367, true, (26503/250000)⟩⟩, ⟨.polynomial 40, [44, 61], ⟨58, true, (101623/250000)⟩⟩, ⟨.polynomial 41, [1, 69], ⟨35, true, (352931/500000)⟩⟩, ⟨.polynomial 42, [82, 8], ⟨124, true, (729011/1000000)⟩⟩, ⟨.polynomial 43, [83, 13], ⟨249, true, (351129/500000)⟩⟩]
def state45 : List Endpoint := [⟨249, true, (351129/500000)⟩, ⟨124, true, (729011/1000000)⟩, ⟨35, true, (352931/500000)⟩, ⟨58, true, (101623/250000)⟩, ⟨367, true, (26503/250000)⟩, ⟨67, true, (126127/1000000)⟩, ⟨37, true, (178947/500000)⟩, ⟨127, true, (42809/200000)⟩] ++ state44
theorem checked45 : replayWithCorners facts clauses state44 steps45 = some state45 := by
  decide +kernel

def steps46 : List Step := [⟨.polynomial 44, [94, 12, 78], ⟨13, true, (65801/200000)⟩⟩, ⟨.polynomial 45, [95, 91, 23], ⟨38, true, (38561/125000)⟩⟩, ⟨.polynomial 46, [95, 13, 76], ⟨14, true, (84719/250000)⟩⟩, ⟨.polynomial 47, [95, 8, 75], ⟨56, true, (312127/1000000)⟩⟩, ⟨.polynomial 2, [64, 11, 78], ⟨247, false, (35517/62500)⟩⟩, ⟨.polynomial 49, [92, 89, 25], ⟨247, true, (327681/1000000)⟩⟩, ⟨.polynomial 51, [92, 89, 23], ⟨258, true, (190011/500000)⟩⟩, ⟨.polynomial 52, [92, 36, 16], ⟨259, true, (47117/125000)⟩⟩]
def state46 : List Endpoint := [⟨259, true, (47117/125000)⟩, ⟨258, true, (190011/500000)⟩, ⟨247, true, (327681/1000000)⟩, ⟨247, false, (35517/62500)⟩, ⟨56, true, (312127/1000000)⟩, ⟨14, true, (84719/250000)⟩, ⟨38, true, (38561/125000)⟩, ⟨13, true, (65801/200000)⟩] ++ state45
theorem checked46 : replayWithCorners facts clauses state45 steps46 = some state46 := by
  decide +kernel

def kept47 : List Endpoint := [⟨259, true, (47117/125000)⟩, ⟨258, true, (190011/500000)⟩, ⟨247, true, (327681/1000000)⟩, ⟨247, false, (35517/62500)⟩, ⟨56, true, (312127/1000000)⟩, ⟨14, true, (84719/250000)⟩, ⟨38, true, (38561/125000)⟩, ⟨13, true, (65801/200000)⟩, ⟨249, true, (351129/500000)⟩, ⟨124, true, (729011/1000000)⟩, ⟨35, true, (352931/500000)⟩, ⟨58, true, (101623/250000)⟩, ⟨37, true, (178947/500000)⟩, ⟨127, true, (42809/200000)⟩, ⟨27, true, (146239/1000000)⟩, ⟨579, true, (31831/250000)⟩, ⟨17, true, (38219/250000)⟩, ⟨16, true, (28601/200000)⟩, ⟨679, true, (12801/125000)⟩, ⟨678, true, (70063/500000)⟩, ⟨378, true, (76351/500000)⟩, ⟨179, true, (47851/500000)⟩, ⟨368, true, (15311/125000)⟩, ⟨148, true, (79903/250000)⟩, ⟨127, false, (454733/1000000)⟩, ⟨245, true, (7481/20000)⟩, ⟨123, true, (68061/200000)⟩, ⟨149, true, (100001/1000000)⟩, ⟨248, true, (25181/200000)⟩, ⟨469, false, (156877/250000)⟩, ⟨146, false, (622379/1000000)⟩, ⟨158, false, (159614504451/200000000000)⟩, ⟨349, false, (32926429041/40000000000)⟩, ⟨134, false, (436927700739/500000000000)⟩, ⟨128, false, (417994040589/500000000000)⟩, ⟨259, false, (187121/250000)⟩, ⟨249, false, (876249/1000000)⟩, ⟨124, false, (875316767733/1000000000000)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (20483948749/31250000000)⟩, ⟨15, false, (8193601143/12500000000)⟩, ⟨14, false, (46969/62500)⟩, ⟨38, false, (109464307739/200000000000)⟩, ⟨13, false, (8193601143/12500000000)⟩, ⟨35, false, (174447/200000)⟩, ⟨34, false, (82452218287/100000000000)⟩, ⟨28, false, (131432385569/250000000000)⟩, ⟨25, false, (677723078991/1000000000000)⟩, ⟨178, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨145, true, (15750991867/125000000000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (31577251799/62500000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (89228213291/200000000000)⟩, ⟨345, true, (25553/200000)⟩, ⟨268, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked47 : references state46 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 14, 15, 16, 17, 19, 20, 22, 23, 24, 26, 30, 31, 32, 33, 34, 39, 42, 59, 60, 61, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 104, 105] = some kept47 := by decide +kernel

def steps47 : List Step := [⟨.polynomial 53, [61, 60, 19], ⟨278, true, (163063/500000)⟩⟩, ⟨.polynomial 55, [50, 16, 19], ⟨569, true, (80683/250000)⟩⟩, ⟨.polynomial 4, [28, 30, 67, 11, 36], ⟨234, true, (132351/1000000)⟩⟩, ⟨.polynomial 6, [67, 3, 11, 66, 41], ⟨269, true, (9091/62500)⟩⟩, ⟨.polynomial 62, [13, 65, 68, 17, 7], ⟨126, true, (77167/500000)⟩⟩, ⟨.polynomial 7, [15, 62, 11, 64, 50], ⟨358, true, (63709/500000)⟩⟩, ⟨.polynomial 8, [16, 61, 77, 62, 49], ⟨356, true, (171829/1000000)⟩⟩, ⟨.polynomial 10, [4, 58, 9, 65, 44], ⟨347, true, (181077/1000000)⟩⟩]
def state47 : List Endpoint := [⟨347, true, (181077/1000000)⟩, ⟨356, true, (171829/1000000)⟩, ⟨358, true, (63709/500000)⟩, ⟨126, true, (77167/500000)⟩, ⟨269, true, (9091/62500)⟩, ⟨234, true, (132351/1000000)⟩, ⟨569, true, (80683/250000)⟩, ⟨278, true, (163063/500000)⟩] ++ kept47
theorem checked47 : replayWithCorners facts clauses kept47 steps47 = some state47 := by
  decide +kernel

def steps48 : List Step := [⟨.polynomial 11, [5, 31, 17, 65, 41], ⟨248, true, (15749/125000)⟩⟩, ⟨.polynomial 65, [11, 36, 17, 60, 46], ⟨479, true, (112049/1000000)⟩⟩, ⟨.polynomial 12, [83, 37, 78, 19, 51], ⟨129, true, (102591/1000000)⟩⟩, ⟨.polynomial 13, [18, 61, 79, 67, 51], ⟨139, true, (118361/1000000)⟩⟩, ⟨.polynomial 15, [14, 60, 11, 63, 36], ⟨478, true, (133713/1000000)⟩⟩, ⟨.polynomial 16, [21, 63, 2, 65, 48], ⟨149, true, (100003/1000000)⟩⟩, ⟨.polynomial 28, [76, 37, 13, 67, 15, 65, 51], ⟨578, true, (60641/500000)⟩⟩, ⟨.polynomial 57, [76, 1, 33, 24, 11, 66, 45], ⟨279, true, (156631/1000000)⟩⟩]
def state48 : List Endpoint := [⟨279, true, (156631/1000000)⟩, ⟨578, true, (60641/500000)⟩, ⟨149, true, (100003/1000000)⟩, ⟨478, true, (133713/1000000)⟩, ⟨139, true, (118361/1000000)⟩, ⟨129, true, (102591/1000000)⟩, ⟨479, true, (112049/1000000)⟩, ⟨248, true, (15749/125000)⟩] ++ state47
theorem checked48 : replayWithCorners facts clauses state47 steps48 = some state48 := by
  decide +kernel

def steps49 : List Step := [⟨.polynomial 58, [41, 37, 68, 29, 16, 67, 52], ⟨157, true, (12947/125000)⟩⟩, ⟨.polynomial 32, [83, 80, 10], ⟨235, true, (357829/1000000)⟩⟩, ⟨.polynomial 33, [84, 13, 73], ⟨123, true, (170167/500000)⟩⟩, ⟨.polynomial 63, [56, 21, 70], ⟨127, false, (113659/250000)⟩⟩, ⟨.polynomial 37, [71, 7, 68], ⟨148, true, (319713/1000000)⟩⟩, ⟨.polynomial 38, [4, 6, 69], ⟨158, true, (158929/500000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 3,5, false⟩, [69, 84, 91, 36, 32, 4], ⟨357, true, (36491/250000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,1, false⟩, [69, 83, 90, 95, 28, 32, 2], ⟨146, true, (197753/500000)⟩⟩]
def state49 : List Endpoint := [⟨146, true, (197753/500000)⟩, ⟨357, true, (36491/250000)⟩, ⟨158, true, (158929/500000)⟩, ⟨148, true, (319713/1000000)⟩, ⟨127, false, (113659/250000)⟩, ⟨123, true, (170167/500000)⟩, ⟨235, true, (357829/1000000)⟩, ⟨157, true, (12947/125000)⟩] ++ state48
theorem checked49 : replayWithCorners facts clauses state48 steps49 = some state49 := by
  decide +kernel

def steps50 : List Step := [⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [70, 84, 91, 96, 94, 26, 11], ⟨467, true, (35429/250000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [69, 18, 29, 96, 93, 13, 75], ⟨169, true, (4083/40000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [70, 3, 95, 38, 94, 14, 76], ⟨179, true, (11963/125000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 5,8, true⟩, [70, 82, 44, 98, 38, 21, 5], ⟨568, true, (12127/62500)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,8, true⟩, [67, 83, 23, 94, 27, 48, 76], ⟨678, true, (35033/250000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,9, false⟩, [68, 84, 24, 95, 13, 83, 2], ⟨679, true, (102411/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 0,1, true⟩, [33, 5, 91, 94, 103, 35, 46], ⟨16, true, (143037/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 0,1, true⟩, [63, 21, 85, 23, 38, 36, 99], ⟨17, true, (152903/1000000)⟩⟩]
def state50 : List Endpoint := [⟨17, true, (152903/1000000)⟩, ⟨16, true, (143037/1000000)⟩, ⟨679, true, (102411/1000000)⟩, ⟨678, true, (35033/250000)⟩, ⟨568, true, (12127/62500)⟩, ⟨179, true, (11963/125000)⟩, ⟨169, true, (4083/40000)⟩, ⟨467, true, (35429/250000)⟩] ++ state49
theorem checked50 : replayWithCorners facts clauses state49 steps50 = some state50 := by
  decide +kernel

def kept51 : List Endpoint := [⟨17, true, (152903/1000000)⟩, ⟨16, true, (143037/1000000)⟩, ⟨679, true, (102411/1000000)⟩, ⟨678, true, (35033/250000)⟩, ⟨568, true, (12127/62500)⟩, ⟨179, true, (11963/125000)⟩, ⟨169, true, (4083/40000)⟩, ⟨467, true, (35429/250000)⟩, ⟨146, true, (197753/500000)⟩, ⟨148, true, (319713/1000000)⟩, ⟨127, false, (113659/250000)⟩, ⟨123, true, (170167/500000)⟩, ⟨157, true, (12947/125000)⟩, ⟨279, true, (156631/1000000)⟩, ⟨578, true, (60641/500000)⟩, ⟨149, true, (100003/1000000)⟩, ⟨129, true, (102591/1000000)⟩, ⟨479, true, (112049/1000000)⟩, ⟨248, true, (15749/125000)⟩, ⟨347, true, (181077/1000000)⟩, ⟨356, true, (171829/1000000)⟩, ⟨358, true, (63709/500000)⟩, ⟨126, true, (77167/500000)⟩, ⟨569, true, (80683/250000)⟩, ⟨56, true, (312127/1000000)⟩, ⟨38, true, (38561/125000)⟩, ⟨124, true, (729011/1000000)⟩, ⟨35, true, (352931/500000)⟩, ⟨378, true, (76351/500000)⟩, ⟨368, true, (15311/125000)⟩, ⟨245, true, (7481/20000)⟩, ⟨469, false, (156877/250000)⟩, ⟨146, false, (622379/1000000)⟩, ⟨158, false, (159614504451/200000000000)⟩, ⟨349, false, (32926429041/40000000000)⟩, ⟨134, false, (436927700739/500000000000)⟩, ⟨128, false, (417994040589/500000000000)⟩, ⟨259, false, (187121/250000)⟩, ⟨249, false, (876249/1000000)⟩, ⟨124, false, (875316767733/1000000000000)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (20483948749/31250000000)⟩, ⟨15, false, (8193601143/12500000000)⟩, ⟨14, false, (46969/62500)⟩, ⟨38, false, (109464307739/200000000000)⟩, ⟨13, false, (8193601143/12500000000)⟩, ⟨35, false, (174447/200000)⟩, ⟨28, false, (131432385569/250000000000)⟩, ⟨178, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨145, true, (15750991867/125000000000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (31577251799/62500000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (89228213291/200000000000)⟩, ⟨268, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked51 : references state50 [0, 1, 2, 3, 4, 5, 6, 7, 8, 11, 12, 13, 15, 16, 17, 18, 21, 22, 23, 24, 25, 26, 27, 30, 36, 38, 41, 42, 52, 54, 57, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 78, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105] = some kept51 := by decide +kernel

def steps51 : List Step := [⟨.barycentric ⟨(3,4,9), 7, 1,6, false⟩, [34, 17, 54, 19, 55, 8, 6], ⟨167, true, (129173/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [33, 0, 8, 52, 53, 51, 24], ⟨579, true, (3979/31250)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 2,1, true⟩, [33, 4, 19, 9, 28, 24, 18], ⟨127, true, (214063/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 0,6, false⟩, [36, 51, 17, 15, 27, 4, 69], ⟨67, true, (126139/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 3,6, true⟩, [37, 52, 18, 16, 24, 59, 33], ⟨367, true, (106013/1000000)⟩⟩, ⟨.polynomial 40, [32, 49], ⟨58, true, (406493/1000000)⟩⟩, ⟨.polynomial 41, [1, 55], ⟨35, true, (705863/1000000)⟩⟩, ⟨.polynomial 42, [67, 6], ⟨124, true, (729023/1000000)⟩⟩]
def state51 : List Endpoint := [⟨124, true, (729023/1000000)⟩, ⟨35, true, (705863/1000000)⟩, ⟨58, true, (406493/1000000)⟩, ⟨367, true, (106013/1000000)⟩, ⟨67, true, (126139/1000000)⟩, ⟨127, true, (214063/1000000)⟩, ⟨579, true, (3979/31250)⟩, ⟨167, true, (129173/1000000)⟩] ++ kept51
theorem checked51 : replayWithCorners facts clauses kept51 steps51 = some state51 := by
  decide +kernel

def steps52 : List Step := [⟨.polynomial 43, [68, 10], ⟨249, true, (702261/1000000)⟩⟩, ⟨.polynomial 44, [79, 10, 64], ⟨13, true, (329037/1000000)⟩⟩, ⟨.polynomial 46, [79, 10, 61], ⟨14, true, (338903/1000000)⟩⟩, ⟨.polynomial 47, [79, 7, 60], ⟨56, true, (312139/1000000)⟩⟩, ⟨.polynomial 2, [51, 9, 63], ⟨247, false, (284127/500000)⟩⟩, ⟨.polynomial 49, [76, 73, 20], ⟨247, true, (81929/250000)⟩⟩, ⟨.polynomial 51, [76, 73, 18], ⟨258, true, (5938/15625)⟩⟩, ⟨.polynomial 52, [76, 28, 13], ⟨259, true, (376959/1000000)⟩⟩]
def state52 : List Endpoint := [⟨259, true, (376959/1000000)⟩, ⟨258, true, (5938/15625)⟩, ⟨247, true, (81929/250000)⟩, ⟨247, false, (284127/500000)⟩, ⟨56, true, (312139/1000000)⟩, ⟨14, true, (338903/1000000)⟩, ⟨13, true, (329037/1000000)⟩, ⟨249, true, (702261/1000000)⟩] ++ state51
theorem checked52 : replayWithCorners facts clauses state51 steps52 = some state52 := by
  decide +kernel

def steps53 : List Step := [⟨.polynomial 53, [76, 75, 19], ⟨278, true, (81533/250000)⟩⟩, ⟨.polynomial 55, [66, 15, 19], ⟨569, true, (322739/1000000)⟩⟩, ⟨.polynomial 4, [29, 36, 82, 10, 54], ⟨234, true, (16549/125000)⟩⟩, ⟨.polynomial 6, [82, 3, 10, 81, 59], ⟨269, true, (7273/50000)⟩⟩, ⟨.polynomial 62, [12, 80, 83, 17, 7], ⟨126, true, (19293/125000)⟩⟩, ⟨.polynomial 10, [2, 72, 7, 79, 60], ⟨347, true, (1811/10000)⟩⟩, ⟨.polynomial 11, [3, 31, 14, 79, 57], ⟨248, true, (126023/1000000)⟩⟩, ⟨.polynomial 65, [9, 38, 14, 74, 62], ⟨479, true, (56027/500000)⟩⟩]
def state53 : List Endpoint := [⟨479, true, (56027/500000)⟩, ⟨248, true, (126023/1000000)⟩, ⟨347, true, (1811/10000)⟩, ⟨126, true, (19293/125000)⟩, ⟨269, true, (7273/50000)⟩, ⟨234, true, (16549/125000)⟩, ⟨569, true, (322739/1000000)⟩, ⟨278, true, (81533/250000)⟩] ++ state52
theorem checked53 : replayWithCorners facts clauses state52 steps53 = some state53 := by
  decide +kernel

def steps54 : List Step := [⟨.polynomial 12, [96, 39, 91, 16, 67], ⟨129, true, (102593/1000000)⟩⟩, ⟨.polynomial 13, [15, 75, 92, 81, 67], ⟨139, true, (23673/200000)⟩⟩, ⟨.polynomial 15, [12, 74, 9, 77, 36], ⟨478, true, (107/800)⟩⟩, ⟨.polynomial 16, [18, 77, 2, 79, 64], ⟨149, true, (25001/250000)⟩⟩, ⟨.polynomial 28, [89, 37, 11, 81, 13, 79, 67], ⟨578, true, (60647/500000)⟩⟩, ⟨.polynomial 57, [89, 1, 31, 21, 9, 80, 61], ⟨279, true, (156637/1000000)⟩⟩, ⟨.polynomial 58, [60, 35, 82, 27, 14, 81, 68], ⟨157, true, (103581/1000000)⟩⟩, ⟨.polynomial 33, [96, 10, 86], ⟨123, true, (42543/125000)⟩⟩]
def state54 : List Endpoint := [⟨123, true, (42543/125000)⟩, ⟨157, true, (103581/1000000)⟩, ⟨279, true, (156637/1000000)⟩, ⟨578, true, (60647/500000)⟩, ⟨149, true, (25001/250000)⟩, ⟨478, true, (107/800)⟩, ⟨139, true, (23673/200000)⟩, ⟨129, true, (102593/1000000)⟩] ++ state53
theorem checked54 : replayWithCorners facts clauses state53 steps54 = some state54 := by
  decide +kernel

def kept55 : List Endpoint := [⟨123, true, (42543/125000)⟩, ⟨157, true, (103581/1000000)⟩, ⟨279, true, (156637/1000000)⟩, ⟨578, true, (60647/500000)⟩, ⟨149, true, (25001/250000)⟩, ⟨478, true, (107/800)⟩, ⟨139, true, (23673/200000)⟩, ⟨129, true, (102593/1000000)⟩, ⟨479, true, (56027/500000)⟩, ⟨248, true, (126023/1000000)⟩, ⟨347, true, (1811/10000)⟩, ⟨126, true, (19293/125000)⟩, ⟨569, true, (322739/1000000)⟩, ⟨278, true, (81533/250000)⟩, ⟨247, true, (81929/250000)⟩, ⟨247, false, (284127/500000)⟩, ⟨56, true, (312139/1000000)⟩, ⟨14, true, (338903/1000000)⟩, ⟨13, true, (329037/1000000)⟩, ⟨124, true, (729023/1000000)⟩, ⟨35, true, (705863/1000000)⟩, ⟨58, true, (406493/1000000)⟩, ⟨17, true, (152903/1000000)⟩, ⟨16, true, (143037/1000000)⟩, ⟨179, true, (11963/125000)⟩, ⟨356, true, (171829/1000000)⟩, ⟨358, true, (63709/500000)⟩, ⟨38, true, (38561/125000)⟩, ⟨378, true, (76351/500000)⟩, ⟨245, true, (7481/20000)⟩, ⟨469, false, (156877/250000)⟩, ⟨146, false, (622379/1000000)⟩, ⟨158, false, (159614504451/200000000000)⟩, ⟨349, false, (32926429041/40000000000)⟩, ⟨128, false, (417994040589/500000000000)⟩, ⟨249, false, (876249/1000000)⟩, ⟨124, false, (875316767733/1000000000000)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (20483948749/31250000000)⟩, ⟨14, false, (46969/62500)⟩, ⟨13, false, (8193601143/12500000000)⟩, ⟨35, false, (174447/200000)⟩, ⟨28, false, (131432385569/250000000000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨145, true, (15750991867/125000000000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (89228213291/200000000000)⟩, ⟨268, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked55 : references state54 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 14, 15, 18, 19, 20, 21, 22, 24, 25, 26, 32, 33, 37, 52, 53, 57, 60, 62, 63, 64, 65, 66, 68, 70, 71, 72, 73, 75, 77, 78, 79, 80, 82, 83, 84, 85, 86, 87, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 101, 102, 103, 104] = some kept55 := by decide +kernel

def steps55 : List Step := [⟨.polynomial 63, [36, 14, 45], ⟨127, false, (454601/1000000)⟩⟩, ⟨.polynomial 37, [46, 6, 44], ⟨148, true, (1279/4000)⟩⟩, ⟨.polynomial 38, [3, 5, 45], ⟨158, true, (2543/8000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,1, false⟩, [45, 55, 62, 66, 20, 22, 1], ⟨146, true, (395537/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [46, 56, 63, 67, 65, 18, 9], ⟨467, true, (141729/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [46, 30, 21, 67, 65, 11, 49], ⟨169, true, (102077/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 5,8, true⟩, [46, 55, 29, 68, 27, 32, 3], ⟨568, true, (97017/500000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,8, true⟩, [45, 56, 18, 65, 20, 35, 50], ⟨678, true, (70067/500000)⟩⟩]
def state55 : List Endpoint := [⟨678, true, (70067/500000)⟩, ⟨568, true, (97017/500000)⟩, ⟨169, true, (102077/1000000)⟩, ⟨467, true, (141729/1000000)⟩, ⟨146, true, (395537/1000000)⟩, ⟨158, true, (2543/8000)⟩, ⟨148, true, (1279/4000)⟩, ⟨127, false, (454601/1000000)⟩] ++ kept55
theorem checked55 : replayWithCorners facts clauses kept55 steps55 = some state55 := by
  decide +kernel

def steps56 : List Step := [⟨.barycentric ⟨(2,3,1), 6, 7,9, false⟩, [46, 57, 19, 66, 10, 56, 32], ⟨679, true, (25603/250000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 0,1, true⟩, [24, 4, 62, 65, 73, 26, 31], ⟨16, true, (143047/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 0,1, true⟩, [43, 18, 58, 20, 28, 27, 70], ⟨17, true, (9557/62500)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 1,6, false⟩, [44, 19, 59, 21, 60, 7, 5], ⟨167, true, (129177/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [43, 0, 7, 57, 58, 56, 24], ⟨579, true, (127329/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 2,1, true⟩, [43, 4, 21, 8, 32, 24, 20], ⟨127, true, (21407/100000)⟩⟩, ⟨.polynomial 42, [67, 2], ⟨124, true, (729027/1000000)⟩⟩, ⟨.polynomial 43, [68, 6], ⟨249, true, (351131/500000)⟩⟩]
def state56 : List Endpoint := [⟨249, true, (351131/500000)⟩, ⟨124, true, (729027/1000000)⟩, ⟨127, true, (21407/100000)⟩, ⟨579, true, (127329/1000000)⟩, ⟨167, true, (129177/1000000)⟩, ⟨17, true, (9557/62500)⟩, ⟨16, true, (143047/1000000)⟩, ⟨679, true, (25603/250000)⟩] ++ state55
theorem checked56 : replayWithCorners facts clauses state55 steps56 = some state56 := by
  decide +kernel

def steps57 : List Step := [⟨.polynomial 44, [78, 6, 65], ⟨13, true, (329047/1000000)⟩⟩, ⟨.polynomial 46, [78, 6, 62], ⟨14, true, (10591/31250)⟩⟩, ⟨.polynomial 2, [54, 4, 63], ⟨247, false, (568247/1000000)⟩⟩, ⟨.polynomial 49, [75, 72, 14], ⟨247, true, (327729/1000000)⟩⟩, ⟨.polynomial 51, [75, 72, 13], ⟨258, true, (190017/500000)⟩⟩, ⟨.polynomial 52, [75, 23, 8], ⟨259, true, (188483/500000)⟩⟩, ⟨.polynomial 53, [75, 74, 14], ⟨278, true, (163067/500000)⟩⟩, ⟨.polynomial 4, [23, 32, 80, 8, 57], ⟨234, true, (132407/1000000)⟩⟩]
def state57 : List Endpoint := [⟨234, true, (132407/1000000)⟩, ⟨278, true, (163067/500000)⟩, ⟨259, true, (188483/500000)⟩, ⟨258, true, (190017/500000)⟩, ⟨247, true, (327729/1000000)⟩, ⟨247, false, (568247/1000000)⟩, ⟨14, true, (10591/31250)⟩, ⟨13, true, (329047/1000000)⟩] ++ state56
theorem checked57 : replayWithCorners facts clauses state56 steps57 = some state57 := by
  decide +kernel

def kept58 : List Endpoint := [⟨234, true, (132407/1000000)⟩, ⟨278, true, (163067/500000)⟩, ⟨259, true, (188483/500000)⟩, ⟨258, true, (190017/500000)⟩, ⟨247, true, (327729/1000000)⟩, ⟨247, false, (568247/1000000)⟩, ⟨14, true, (10591/31250)⟩, ⟨13, true, (329047/1000000)⟩, ⟨249, true, (351131/500000)⟩, ⟨124, true, (729027/1000000)⟩, ⟨127, true, (21407/100000)⟩, ⟨579, true, (127329/1000000)⟩, ⟨17, true, (9557/62500)⟩, ⟨679, true, (25603/250000)⟩, ⟨169, true, (102077/1000000)⟩, ⟨148, true, (1279/4000)⟩, ⟨127, false, (454601/1000000)⟩, ⟨149, true, (25001/250000)⟩, ⟨35, true, (705863/1000000)⟩, ⟨179, true, (11963/125000)⟩, ⟨38, true, (38561/125000)⟩, ⟨245, true, (7481/20000)⟩, ⟨469, false, (156877/250000)⟩, ⟨146, false, (622379/1000000)⟩, ⟨158, false, (159614504451/200000000000)⟩, ⟨349, false, (32926429041/40000000000)⟩, ⟨249, false, (876249/1000000)⟩, ⟨124, false, (875316767733/1000000000000)⟩, ⟨245, false, (69/100)⟩, ⟨14, false, (46969/62500)⟩, ⟨28, false, (131432385569/250000000000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨145, true, (15750991867/125000000000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (89228213291/200000000000)⟩, ⟨268, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked58 : references state57 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 15, 18, 22, 23, 28, 44, 48, 51, 53, 54, 55, 56, 57, 59, 60, 61, 63, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 82, 83, 84, 85, 86, 87, 88] = some kept58 := by decide +kernel

def steps58 : List Step := [⟨.polynomial 6, [44, 2, 8, 43, 28], ⟨269, true, (145461/1000000)⟩⟩, ⟨.polynomial 62, [10, 42, 45, 11, 6], ⟨126, true, (38587/250000)⟩⟩, ⟨.polynomial 10, [2, 35, 6, 41, 29], ⟨347, true, (45277/250000)⟩⟩, ⟨.polynomial 65, [7, 20, 11, 36, 30], ⟨479, true, (14007/125000)⟩⟩, ⟨.polynomial 12, [55, 21, 51, 13, 33], ⟨129, true, (51297/500000)⟩⟩, ⟨.polynomial 15, [9, 36, 6, 38, 21], ⟨478, true, (33441/250000)⟩⟩, ⟨.polynomial 28, [48, 21, 7, 41, 9, 39, 33], ⟨578, true, (121299/1000000)⟩⟩, ⟨.polynomial 58, [28, 26, 41, 17, 9, 40, 33], ⟨157, true, (51791/500000)⟩⟩]
def state58 : List Endpoint := [⟨157, true, (51791/500000)⟩, ⟨578, true, (121299/1000000)⟩, ⟨478, true, (33441/250000)⟩, ⟨129, true, (51297/500000)⟩, ⟨479, true, (14007/125000)⟩, ⟨347, true, (45277/250000)⟩, ⟨126, true, (38587/250000)⟩, ⟨269, true, (145461/1000000)⟩] ++ kept58
theorem checked58 : replayWithCorners facts clauses kept58 steps58 = some state58 := by
  decide +kernel

def steps59 : List Step := [⟨.polynomial 63, [35, 12, 41], ⟨127, false, (113647/250000)⟩⟩, ⟨.polynomial 37, [42, 3, 40], ⟨148, true, (79941/250000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,1, false⟩, [40, 50, 56, 60, 16, 19, 0], ⟨146, true, (98887/250000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [41, 51, 57, 61, 59, 15, 5], ⟨467, true, (141733/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 0,1, true⟩, [17, 0, 53, 56, 63, 18, 24], ⟨16, true, (143051/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 1,6, false⟩, [38, 9, 49, 10, 50, 2, 27], ⟨167, true, (64589/500000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 2,1, true⟩, [36, 27, 10, 2, 23, 12, 9], ⟨127, true, (26759/125000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 0,3, false⟩, [39, 46, 8, 7, 33, 22, 35], ⟨37, true, (357919/1000000)⟩⟩]
def state59 : List Endpoint := [⟨37, true, (357919/1000000)⟩, ⟨127, true, (26759/125000)⟩, ⟨167, true, (64589/500000)⟩, ⟨16, true, (143051/1000000)⟩, ⟨467, true, (141733/1000000)⟩, ⟨146, true, (98887/250000)⟩, ⟨148, true, (79941/250000)⟩, ⟨127, false, (113647/250000)⟩] ++ state58
theorem checked59 : replayWithCorners facts clauses state58 steps59 = some state59 := by
  decide +kernel

def kept60 : List Endpoint := [⟨37, true, (357919/1000000)⟩, ⟨127, true, (26759/125000)⟩, ⟨167, true, (64589/500000)⟩, ⟨16, true, (143051/1000000)⟩, ⟨467, true, (141733/1000000)⟩, ⟨127, false, (113647/250000)⟩, ⟨269, true, (145461/1000000)⟩, ⟨278, true, (163067/500000)⟩, ⟨579, true, (127329/1000000)⟩, ⟨679, true, (25603/250000)⟩, ⟨149, true, (25001/250000)⟩, ⟨35, true, (705863/1000000)⟩, ⟨38, true, (38561/125000)⟩, ⟨146, false, (622379/1000000)⟩, ⟨124, false, (875316767733/1000000000000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩]
theorem retainChecked60 : references state59 [0, 1, 2, 3, 4, 7, 15, 17, 27, 29, 33, 34, 36, 39, 43, 47, 48, 49, 53, 54, 57, 58, 60, 61, 62, 65] = some kept60 := by decide +kernel

def steps60 : List Step := [⟨.polynomial 42, [20, 2], ⟨124, true, (182257/250000)⟩⟩, ⟨.polynomial 44, [26, 4, 19], ⟨13, true, (329051/1000000)⟩⟩, ⟨.polynomial 2, [16, 3, 19], ⟨247, false, (113649/200000)⟩⟩, ⟨.polynomial 49, [25, 23, 7], ⟨247, true, (327733/1000000)⟩⟩, ⟨.polynomial 62, [3, 24, 26, 5, 1], ⟨126, true, (154349/1000000)⟩⟩, ⟨.polynomial 15, [1, 20, 12, 22, 10], ⟨478, true, (16721/125000)⟩⟩, ⟨.polynomial 57, [26, 16, 15, 5, 12, 23, 19], ⟨279, true, (979/6250)⟩⟩, ⟨.polynomial 33, [30, 2, 25], ⟨123, true, (340349/1000000)⟩⟩]
def state60 : List Endpoint := [⟨123, true, (340349/1000000)⟩, ⟨279, true, (979/6250)⟩, ⟨478, true, (16721/125000)⟩, ⟨126, true, (154349/1000000)⟩, ⟨247, true, (327733/1000000)⟩, ⟨247, false, (113649/200000)⟩, ⟨13, true, (329051/1000000)⟩, ⟨124, true, (182257/250000)⟩] ++ kept60
theorem checked60 : replayWithCorners facts clauses kept60 steps60 = some state60 := by
  decide +kernel

def steps61 : List Step := [⟨.polynomial 66, [29, 1, 16], ⟨259, true, (376969/1000000)⟩⟩, ⟨.polynomial 37, [26, 3, 24], ⟨148, true, (39971/125000)⟩⟩]
def state61 : List Endpoint := [⟨148, true, (39971/125000)⟩, ⟨259, true, (376969/1000000)⟩] ++ state60
theorem checked61 : replayWithCorners facts clauses state60 steps61 = some state61 := by
  decide +kernel

def factor0 : Polynomial := [(1,[2, 11]), (-1,[0, 2]), (1,[0, 10]), ((-38561/125000),[])]
def factor1 : Polynomial := [(1,[2]), (-1,[0, 2]), (1,[0, 4]), ((-705863/1000000),[])]
def factor2 : Polynomial := [(1,[2, 5]), (-1,[0, 2]), ((-329051/1000000),[])]
def factor3 : Polynomial := [(1,[2, 5]), (-1,[1, 5]), ((-340349/1000000),[])]
def factor4 : Polynomial := [(1,[5]), (-1,[1, 5]), (1,[1, 3]), ((-182257/250000),[])]
def factor5 : Polynomial := [(1,[4, 13]), (-1,[1, 13]), (-1,[12]), (1,[1]), ((-376969/1000000),[])]
def factor6 : Polynomial := [(-1,[11]), (1,[2, 11]), (1,[3, 10]), (-1,[2, 3]), ((-93/1000),[])]
def factor7 : Polynomial := [(-1,[11]), (-1,[5, 10]), (1,[5]), (1,[3, 10]), ((-39971/125000),[])]
def factor8 : Polynomial := [(1,[4, 13]), (1,[5, 12]), (-1,[4, 5]), (-1,[12]), ((-93/1000),[])]
def factor9 : Polynomial := [(1,[2, 7]), (-1,[1, 7]), ((-93/1000),[])]
def factor10 : Polynomial := [(-1,[2, 7]), (-1,[5, 6]), (1,[2, 5]), ((-93/1000),[])]
def factor11 : Polynomial := [(1,[6, 13]), (-1,[1, 13]), (-1,[7, 12]), (1,[1, 7]), ((-145461/1000000),[])]
def factor12 : Polynomial := [(1,[8, 13]), (-1,[1, 13]), (-1,[9, 12]), (1,[1, 9]), ((-979/6250),[])]
def factor13 : Polynomial := [(-1,[9]), (-1,[5, 8]), (1,[5]), (1,[3, 8]), ((-93/1000),[])]
def factor14 : Polynomial := [(1,[6, 11]), (-1,[0, 6]), (-1,[7, 10]), (1,[0, 10]), ((-93/1000),[])]
def factor15 : Polynomial := [(1,[2, 9]), (-1,[0, 2]), (1,[0, 8]), ((-357919/1000000),[])]
def factor16 : Polynomial := [(1,[4, 9]), (-1,[1, 9]), (-1,[8]), (1,[1]), ((-93/1000),[])]
def factor17 : Polynomial := [(1,[2]),(-1,[4])]
def factor18 : Polynomial := [(1,[0, 2]), (-1,[0, 1]), ((-93/1000),[])]
def factor19 : Polynomial := [(1,[4]), (-1,[12]), (-1,[4, 5]), (1,[5, 12]), ((-93/1000),[])]
def factor20 : Polynomial := [(1,[5, 12]), (-1,[0, 12]), ((-93/1000),[])]
def factor21 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor22 : Polynomial := [(1,[4]),(-1,[3])]
def factor23 : Polynomial := [(1,[3]),(-1,[3,1]),(-93/250,[])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13, factor14, factor15, factor16, factor17, factor18, factor19, factor20, factor21, factor22, factor23]
theorem coordinateFactors_hold (p : MixedPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state61, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
  · have he := hb (⟨38, true, (38561/125000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,8) true hs (by decide) (by decide +kernel)
    change (((38561/125000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,8)) at he
    rw [← hsg] at he
    unfold factor0
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨35, true, (705863/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,5) true hs (by decide) (by decide +kernel)
    change (((705863/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,5)) at he
    rw [← hsg] at he
    unfold factor1
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨13, true, (329051/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,1) true hs (by decide) (by decide +kernel)
    change (((329051/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,1)) at he
    rw [← hsg] at he
    unfold factor2
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨123, true, (340349/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,1) true hs (by decide) (by decide +kernel)
    change (((340349/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,1)) at he
    rw [← hsg] at he
    unfold factor3
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨124, true, (182257/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,1) true hs (by decide) (by decide +kernel)
    change (((182257/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,1)) at he
    rw [← hsg] at he
    unfold factor4
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨259, true, (376969/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,5,9) true hs (by decide) (by decide +kernel)
    change (((376969/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,5,9)) at he
    rw [← hsg] at he
    unfold factor5
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨348, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,8) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,8)) at he
    rw [← hsg] at he
    unfold factor6
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨148, true, (39971/125000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,8) true hs (by decide) (by decide +kernel)
    change (((39971/125000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,8)) at he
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
  · have he := hb (⟨269, true, (145461/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,6,9) true hs (by decide) (by decide +kernel)
    change (((145461/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,6,9)) at he
    rw [← hsg] at he
    unfold factor11
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨279, true, (979/6250)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,7,9) true hs (by decide) (by decide +kernel)
    change (((979/6250):ℚ):ℝ) ≤ areaVars W (areaIndex (2,7,9)) at he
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
  · have he := hb (⟨68, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,6,8) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,6,8)) at he
    rw [← hsg] at he
    unfold factor14
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨37, true, (357919/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,7) true hs (by decide) (by decide +kernel)
    change (((357919/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,7)) at he
    rw [← hsg] at he
    unfold factor15
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨257, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,5,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,5,7)) at he
    rw [← hsg] at he
    unfold factor16
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.2.2
    unfold factor17
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.projected_budgets.2.t2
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

def terminalBox : Box := [((24871/200000),(498207/1000000)), ((6189/50000),(483077/1000000)), ((21643/40000),(174327/200000)), ((13267/31250),(174327/200000)), ((500749/1000000),(174327/200000)), ((595649/1000000),(175129/200000)), ((269241/1000000),(40103/62500)), ((24871/200000),(440403/1000000)), ((14021/50000),(693853/1000000)), ((435953/1000000),(781569/1000000)), ((362639/500000),1), ((147257/1000000),(553059/1000000)), ((6189/50000),(247391/500000)), ((11871/15625),1)]

def box0 : Box := [((15531/125000),(249251/500000)), ((123751/1000000),(483599/1000000)), ((135073/250000),(871961/1000000)), ((42453/100000),(174447/200000)), ((6259/12500),(174447/200000)), ((594917/1000000),(109469/125000)), ((269149/1000000),(642301/1000000)), ((15531/125000),(441529/1000000)), ((280113/1000000),(173683/250000)), ((13587/31250),(97731/125000)), ((722197/1000000),1), ((18237/125000),(55443/100000)), ((123751/1000000),(247633/500000)), ((757903/1000000),1)]
def cutGroup0 : List Cut := [⟨0,11,true,(18237/125000)⟩, ⟨1,2,true,(135073/250000)⟩, ⟨2,0,false,(249251/500000)⟩, ⟨3,1,false,(483599/1000000)⟩, ⟨4,5,true,(594917/1000000)⟩, ⟨5,4,true,(6259/12500)⟩, ⟨5,12,false,(247633/500000)⟩, ⟨6,2,false,(871961/1000000)⟩]
theorem cutCheck0 : refineBox coordinateFactors Stage0.terminalBox cutGroup0 = some box0 := by
  decide +kernel

def box1 : Box := [((15531/125000),(249251/500000)), ((123751/1000000),(483599/1000000)), ((135073/250000),(871961/1000000)), ((42453/100000),(174447/200000)), ((6259/12500),(174447/200000)), ((594917/1000000),(109469/125000)), ((67303/250000),(642009/1000000)), ((15537/125000),(441529/1000000)), ((280391/1000000),(173683/250000)), ((13587/31250),(390883/500000)), ((22619/31250),1), ((18237/125000),(553439/1000000)), ((123751/1000000),(247633/500000)), ((189753/250000),1)]
def cutGroup1 : List Cut := [⟨6,10,true,(22619/31250)⟩, ⟨7,11,false,(553439/1000000)⟩, ⟨8,13,true,(189753/250000)⟩, ⟨9,7,true,(15537/125000)⟩, ⟨10,6,false,(642009/1000000)⟩, ⟨11,6,true,(67303/250000)⟩, ⟨12,8,true,(280391/1000000)⟩, ⟨13,9,false,(390883/500000)⟩]
theorem cutCheck1 : refineBox coordinateFactors box0 cutGroup1 = some box1 := by
  decide +kernel

def box2 : Box := [((15537/125000),(249251/500000)), ((123767/1000000),(483599/1000000)), ((135073/250000),(871961/1000000)), ((42453/100000),(174447/200000)), ((6259/12500),(871961/1000000)), ((594917/1000000),(109463/125000)), ((67303/250000),(642009/1000000)), ((15537/125000),(440773/1000000)), ((280391/1000000),(347211/500000)), ((435729/1000000),(390883/500000)), ((22619/31250),1), ((18237/125000),(553439/1000000)), ((123767/1000000),(247633/500000)), ((189753/250000),1)]
def cutGroup2 : List Cut := [⟨14,7,false,(440773/1000000)⟩, ⟨15,9,true,(435729/1000000)⟩, ⟨16,8,false,(347211/500000)⟩, ⟨17,4,false,(871961/1000000)⟩, ⟨18,0,true,(15537/125000)⟩, ⟨19,5,false,(109463/125000)⟩, ⟨20,12,true,(123767/1000000)⟩, ⟨21,1,true,(123767/1000000)⟩]
theorem cutCheck2 : refineBox coordinateFactors box1 cutGroup2 = some box2 := by
  decide +kernel

def box3 : Box := [((15537/125000),(15573/31250)), ((123767/1000000),(60413/125000)), ((540757/1000000),(871961/1000000)), ((13267/31250),(871961/1000000)), ((7824/15625),(871961/1000000)), ((148833/250000),(109463/125000)), ((67303/250000),(642009/1000000)), ((15537/125000),(440773/1000000)), ((280391/1000000),(347211/500000)), ((435729/1000000),(390883/500000)), ((22619/31250),1), ((73407/500000),(553439/1000000)), ((123767/1000000),(247633/500000)), ((189753/250000),1)]
def cutGroup3 : List Cut := [⟨22,3,false,(871961/1000000)⟩, ⟨23,3,true,(13267/31250)⟩, ⟨0,11,true,(73407/500000)⟩, ⟨1,2,true,(540757/1000000)⟩, ⟨2,0,false,(15573/31250)⟩, ⟨3,1,false,(60413/125000)⟩, ⟨4,5,true,(148833/250000)⟩, ⟨5,4,true,(7824/15625)⟩]
theorem cutCheck3 : refineBox coordinateFactors box2 cutGroup3 = some box3 := by
  decide +kernel

def box4 : Box := [((15537/125000),(15573/31250)), ((123767/1000000),(60413/125000)), ((540757/1000000),(871751/1000000)), ((13267/31250),(871961/1000000)), ((7824/15625),(871961/1000000)), ((148833/250000),(109463/125000)), ((67307/250000),(320889/500000)), ((62167/500000),(440773/1000000)), ((280391/1000000),(347211/500000)), ((435729/1000000),(390883/500000)), ((11324/15625),1), ((73407/500000),(69153/125000)), ((123767/1000000),(30937/62500)), ((759427/1000000),1)]
def cutGroup4 : List Cut := [⟨5,12,false,(30937/62500)⟩, ⟨6,2,false,(871751/1000000)⟩, ⟨6,10,true,(11324/15625)⟩, ⟨7,11,false,(69153/125000)⟩, ⟨8,13,true,(759427/1000000)⟩, ⟨9,7,true,(62167/500000)⟩, ⟨10,6,false,(320889/500000)⟩, ⟨11,6,true,(67307/250000)⟩]
theorem cutCheck4 : refineBox coordinateFactors box3 cutGroup4 = some box4 := by
  decide +kernel

def box5 : Box := [((62167/500000),(15573/31250)), ((123767/1000000),(60413/125000)), ((540757/1000000),(871751/1000000)), ((13267/31250),(871961/1000000)), ((7824/15625),(871751/1000000)), ((148833/250000),(437833/500000)), ((67307/250000),(320889/500000)), ((62167/500000),(220281/500000)), ((280407/1000000),(6941/10000)), ((217929/500000),(156331/200000)), ((11324/15625),1), ((73407/500000),(69153/125000)), ((123767/1000000),(30937/62500)), ((759427/1000000),1)]
def cutGroup5 : List Cut := [⟨12,8,true,(280407/1000000)⟩, ⟨13,9,false,(156331/200000)⟩, ⟨14,7,false,(220281/500000)⟩, ⟨15,9,true,(217929/500000)⟩, ⟨16,8,false,(6941/10000)⟩, ⟨17,4,false,(871751/1000000)⟩, ⟨18,0,true,(62167/500000)⟩, ⟨19,5,false,(437833/500000)⟩]
theorem cutCheck5 : refineBox coordinateFactors box4 cutGroup5 = some box5 := by
  decide +kernel

def box6 : Box := [((62167/500000),(498207/1000000)), ((6189/50000),(483077/1000000)), ((21643/40000),(871751/1000000)), ((13267/31250),(871751/1000000)), ((7824/15625),(871751/1000000)), ((595649/1000000),(437833/500000)), ((67307/250000),(320889/500000)), ((62167/500000),(220281/500000)), ((280407/1000000),(6941/10000)), ((217929/500000),(156331/200000)), ((11324/15625),1), ((147257/1000000),(69153/125000)), ((6189/50000),(30937/62500)), ((759427/1000000),1)]
def cutGroup6 : List Cut := [⟨20,12,true,(6189/50000)⟩, ⟨21,1,true,(6189/50000)⟩, ⟨22,3,false,(871751/1000000)⟩, ⟨0,11,true,(147257/1000000)⟩, ⟨1,2,true,(21643/40000)⟩, ⟨2,0,false,(498207/1000000)⟩, ⟨3,1,false,(483077/1000000)⟩, ⟨4,5,true,(595649/1000000)⟩]
theorem cutCheck6 : refineBox coordinateFactors box5 cutGroup6 = some box6 := by
  decide +kernel

def box7 : Box := [((62167/500000),(498207/1000000)), ((6189/50000),(483077/1000000)), ((21643/40000),(174327/200000)), ((13267/31250),(871751/1000000)), ((500749/1000000),(871751/1000000)), ((595649/1000000),(437833/500000)), ((67307/250000),(40103/62500)), ((24871/200000),(220281/500000)), ((280407/1000000),(6941/10000)), ((217929/500000),(156331/200000)), ((362639/500000),1), ((147257/1000000),(553059/1000000)), ((6189/50000),(247391/500000)), ((11871/15625),1)]
def cutGroup7 : List Cut := [⟨5,4,true,(500749/1000000)⟩, ⟨5,12,false,(247391/500000)⟩, ⟨6,2,false,(174327/200000)⟩, ⟨6,10,true,(362639/500000)⟩, ⟨7,11,false,(553059/1000000)⟩, ⟨8,13,true,(11871/15625)⟩, ⟨9,7,true,(24871/200000)⟩, ⟨10,6,false,(40103/62500)⟩]
theorem cutCheck7 : refineBox coordinateFactors box6 cutGroup7 = some box7 := by
  decide +kernel

def box8 : Box := [((24871/200000),(498207/1000000)), ((6189/50000),(483077/1000000)), ((21643/40000),(174327/200000)), ((13267/31250),(871751/1000000)), ((500749/1000000),(174327/200000)), ((595649/1000000),(437833/500000)), ((269241/1000000),(40103/62500)), ((24871/200000),(440403/1000000)), ((14021/50000),(693853/1000000)), ((435953/1000000),(781569/1000000)), ((362639/500000),1), ((147257/1000000),(553059/1000000)), ((6189/50000),(247391/500000)), ((11871/15625),1)]
def cutGroup8 : List Cut := [⟨11,6,true,(269241/1000000)⟩, ⟨12,8,true,(14021/50000)⟩, ⟨13,9,false,(781569/1000000)⟩, ⟨14,7,false,(440403/1000000)⟩, ⟨15,9,true,(435953/1000000)⟩, ⟨16,8,false,(693853/1000000)⟩, ⟨17,4,false,(174327/200000)⟩, ⟨18,0,true,(24871/200000)⟩]
theorem cutCheck8 : refineBox coordinateFactors box7 cutGroup8 = some box8 := by
  decide +kernel

def cutGroup9 : List Cut := [⟨19,5,false,(175129/200000)⟩, ⟨22,3,false,(174327/200000)⟩]
theorem cutCheck9 : refineBox coordinateFactors box8 cutGroup9 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : MixedPlacement a h b c e f X) (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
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
    (hBEP : OrientHolds true (Bracket.eval W (2,4,6)))
    (hBFP : OrientHolds false (Bracket.eval W (2,5,6)))
    (hCQS : OrientHolds true (Bracket.eval W (3,7,9)))
    (hHQR : OrientHolds false (Bracket.eval W (1,7,8))) : terminalBox.Holds (coords a h b c e f X) := by
  have hs := signs_hold p hc hbox hEHQ hAFP hAFQ hACP hAEP hAEQ hAPR hBEP hBFP hCQS hHQR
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
  have hstate13 := replayWithCorners_sound hs hx hr hstate12 checked13
  have hkept14 := retain_endpoints hstate13 retainChecked14
  have hstate14 := replayWithCorners_sound hs hx hr hkept14 checked14
  have hstate15 := replayWithCorners_sound hs hx hr hstate14 checked15
  have hkept16 := retain_endpoints hstate15 retainChecked16
  have hstate16 := replayWithCorners_sound hs hx hr hkept16 checked16
  have hstate17 := replayWithCorners_sound hs hx hr hstate16 checked17
  have hstate18 := replayWithCorners_sound hs hx hr hstate17 checked18
  have hstate19 := replayWithCorners_sound hs hx hr hstate18 checked19
  have hstate20 := replayWithCorners_sound hs hx hr hstate19 checked20
  have hstate21 := replayWithCorners_sound hs hx hr hstate20 checked21
  have hkept22 := retain_endpoints hstate21 retainChecked22
  have hstate22 := replayWithCorners_sound hs hx hr hkept22 checked22
  have hstate23 := replayWithCorners_sound hs hx hr hstate22 checked23
  have hstate24 := replayWithCorners_sound hs hx hr hstate23 checked24
  have hkept25 := retain_endpoints hstate24 retainChecked25
  have hstate25 := replayWithCorners_sound hs hx hr hkept25 checked25
  have hstate26 := replayWithCorners_sound hs hx hr hstate25 checked26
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
  have hkept38 := retain_endpoints hstate37 retainChecked38
  have hstate38 := replayWithCorners_sound hs hx hr hkept38 checked38
  have hstate39 := replayWithCorners_sound hs hx hr hstate38 checked39
  have hstate40 := replayWithCorners_sound hs hx hr hstate39 checked40
  have hstate41 := replayWithCorners_sound hs hx hr hstate40 checked41
  have hstate42 := replayWithCorners_sound hs hx hr hstate41 checked42
  have hstate43 := replayWithCorners_sound hs hx hr hstate42 checked43
  have hkept44 := retain_endpoints hstate43 retainChecked44
  have hstate44 := replayWithCorners_sound hs hx hr hkept44 checked44
  have hstate45 := replayWithCorners_sound hs hx hr hstate44 checked45
  have hstate46 := replayWithCorners_sound hs hx hr hstate45 checked46
  have hkept47 := retain_endpoints hstate46 retainChecked47
  have hstate47 := replayWithCorners_sound hs hx hr hkept47 checked47
  have hstate48 := replayWithCorners_sound hs hx hr hstate47 checked48
  have hstate49 := replayWithCorners_sound hs hx hr hstate48 checked49
  have hstate50 := replayWithCorners_sound hs hx hr hstate49 checked50
  have hkept51 := retain_endpoints hstate50 retainChecked51
  have hstate51 := replayWithCorners_sound hs hx hr hkept51 checked51
  have hstate52 := replayWithCorners_sound hs hx hr hstate51 checked52
  have hstate53 := replayWithCorners_sound hs hx hr hstate52 checked53
  have hstate54 := replayWithCorners_sound hs hx hr hstate53 checked54
  have hkept55 := retain_endpoints hstate54 retainChecked55
  have hstate55 := replayWithCorners_sound hs hx hr hkept55 checked55
  have hstate56 := replayWithCorners_sound hs hx hr hstate55 checked56
  have hstate57 := replayWithCorners_sound hs hx hr hstate56 checked57
  have hkept58 := retain_endpoints hstate57 retainChecked58
  have hstate58 := replayWithCorners_sound hs hx hr hkept58 checked58
  have hstate59 := replayWithCorners_sound hs hx hr hstate58 checked59
  have hkept60 := retain_endpoints hstate59 retainChecked60
  have hstate60 := replayWithCorners_sound hs hx hr hkept60 checked60
  have hstate61 := replayWithCorners_sound hs hx hr hstate60 checked61
  exact coordinate_bounds p hbox hs hstate61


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
    (hBEP : OrientHolds true (Bracket.eval W (2,4,6)))
    (hBFP : OrientHolds false (Bracket.eval W (2,5,6)))
    (hCQS : OrientHolds true (Bracket.eval W (3,7,9)))
    (hHQR : OrientHolds false (Bracket.eval W (1,7,8))) : Stage1.terminalBox.Holds (coords a h b c e f X) := by
  have hbox := BoundsRpmmpmpppmp.bounds_hold p hc  hEHQ hAFP hAFQ hACP hAEP hAEQ hAPR hBEP hBFP hCQS
  have hbox := Stage0.phaseOne_box p hc hbox hEHQ hAFP hAFQ hACP hAEP hAEQ hAPR hBEP hBFP hCQS hHQR
  exact Stage1.phaseOne_box p hc hbox hEHQ hAFP hAFQ hACP hAEP hAEQ hAPR hBEP hBFP hCQS hHQR

end Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.BC_FS.BoundsRpmmpmpppmpm
