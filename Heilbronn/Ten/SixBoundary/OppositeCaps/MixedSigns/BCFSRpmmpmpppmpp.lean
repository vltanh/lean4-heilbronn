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

/-! The scalar contradiction of the BC/FS route Rpmmpmpppmpp. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.BC_FS.Rpmmpmpppmpp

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

def facts : List SFact := [Bracket.fact (5,2,7) false, Bracket.fact (7,9,4) false, Bracket.fact (7,9,8) false, Bracket.fact (6,9,3) false, Bracket.fact (7,8,2) false, Bracket.fact (7,8,0) false, Bracket.fact (6,8,2) false, Bracket.fact (7,8,5) true, Bracket.fact (6,9,8) false, Bracket.fact (1,6,8) true, Bracket.fact (7,0,9) false, Bracket.fact (2,7,4) false, Bracket.fact (5,6,8) true, Bracket.fact (4,6,9) false, Bracket.fact (4,1,6) true, Bracket.fact (2,1,7) false, Bracket.fact (0,6,9) true, Bracket.fact (0,3,7) true, Bracket.fact (4,1,7) true, Bracket.fact (0,5,6) false, Bracket.fact (0,5,7) false, Bracket.fact (0,3,6) true, Bracket.fact (0,4,6) false, Bracket.fact (0,4,7) true, Bracket.fact (0,6,8) true, Bracket.fact (2,4,6) true, Bracket.fact (2,5,6) false, Bracket.fact (3,7,9) true, Bracket.fact (1,7,8) true] ++ base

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
    (hHQR : OrientHolds true (Bracket.eval W (1,7,8))) : AllHold (SFact.Holds W) facts := by
  have hP := p.lower_in_radial_octagon
  have hQ := p.upper_in_radial_octagon
  let tb0 := Bracket.fact (4,1,7) true :: Bracket.fact (0,5,6) false :: Bracket.fact (0,5,7) false :: Bracket.fact (0,3,6) true :: Bracket.fact (0,4,6) false :: Bracket.fact (0,4,7) true :: Bracket.fact (0,6,8) true :: Bracket.fact (2,4,6) true :: Bracket.fact (2,5,6) false :: Bracket.fact (3,7,9) true :: Bracket.fact (1,7,8) true :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) true hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) false hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,7) false hAFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,3,6) true hACP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,6) false hAEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,7) true hAEQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,8) true hAPR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,4,6) true hBEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,5,6) false hBFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,7,9) true hCQS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (1,7,8) true hHQR, base_holds p hc⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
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
  let tb14 := (Bracket.fact (7,8,2) false) :: (Bracket.fact (7,8,0) false) :: (Bracket.fact (6,8,2) false) :: (Bracket.fact (7,8,5) true) :: (Bracket.fact (6,9,8) false) :: (Bracket.fact (1,6,8) true) :: (Bracket.fact (7,0,9) false) :: (Bracket.fact (2,7,4) false) :: tb6
  have ht14 : AllHold (SFact.Holds W) tb14 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨4, .hull 5, .central true, .hull 4, false, false⟩, ⟨6, .central true, .hull 2, .hull 3, false, false⟩, ⟨3, .central false, .hull 4, .hull 5, false, true⟩, ⟨3, .central false, .hull 3, .hull 5, false, false⟩, ⟨5, .hull 6, .central true, .hull 5, false, true⟩, ⟨1, .central false, .hull 2, .hull 3, false, false⟩, ⟨0, .central true, .hull 3, .hull 4, false, false⟩, ⟨1, .central true, .hull 2, .hull 3, false, false⟩]) ht6 (by rfl)
  let tb17 := (Bracket.fact (7,9,4) false) :: (Bracket.fact (7,9,8) false) :: (Bracket.fact (6,9,3) false) :: tb14
  have ht17 : AllHold (SFact.Holds W) tb17 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨2, .central false, .hull 4, .hull 5, false, false⟩, ⟨3, .central true, .hull 3, .hull 4, false, false⟩, ⟨4, .central true, .hull 2, .hull 3, false, false⟩]) ht14 (by rfl)
  have hf17 : SFact.Holds W (Bracket.fact (5,2,7) false) := by
    have hp : InTriangle (W 6) (W 5) (W 2) (W 4) := ⟨Bracket.read_sound (b := (5,2,6)) (sg := true) ht17 (by decide), Bracket.read_sound (b := (2,4,6)) (sg := true) ht17 (by decide), Bracket.read_sound (b := (4,5,6)) (sg := true) ht17 (by decide)⟩
    have hout : ¬ InTriangle (W 7) (W 5) (W 2) (W 4) := by
      intro hq
      have hc := p.two_triangle_cost (i := 5) (j := 1) (k := 4) (by decide) (by decide) (by decide) hp hq
      have hcap := p.long_triangle_caps.2.1
      rw [← sarea_cycle (V 5) (V 1) (V 4)] at hc
      exact (hcap.trans (by norm_num : (69/100:ℝ) < 347/500)).not_ge hc
    have h := negative_of_triangle_outside hout
      (p.actual_noncollinear 5 2 7 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (2,4,7)) (sg := true) ht17 (by decide)) (Bracket.read_sound (b := (4,5,7)) (sg := true) ht17 (by decide))
    apply Bracket.fact_intro (5,2,7) false
    exact h
  let tb18 := (Bracket.fact (5,2,7) false) :: tb17
  have ht18 : AllHold (SFact.Holds W) tb18 :=
    List.forall_mem_cons.mpr ⟨hf17,ht17⟩
  exact ht18

def seeds : List Endpoint := [⟨389, false, (69/100)⟩, ⟨138, false, (69/100)⟩, ⟨359, false, (93721/125000)⟩, ⟨358, false, (6705741197/13750000000)⟩, ⟨349, false, (824890843073/1000000000000)⟩, ⟨289, false, (35053/40000)⟩, ⟨128, false, (369080190727/440000000000)⟩, ⟨259, false, (93721/125000)⟩, ⟨125, false, (412758834831/500000000000)⟩, ⟨249, false, (35053/40000)⟩, ⟨124, false, (17513131939/20000000000)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (82096690649/125000000000)⟩, ⟨235, false, (93721/125000)⟩, ⟨18, false, (375969/500000)⟩, ⟨15, false, (328387491267/500000000000)⟩, ⟨14, false, (375969/500000)⟩, ⟨38, false, (622580463591/1100000000000)⟩, ⟨13, false, (328387491267/500000000000)⟩, ⟨35, false, (873443/1000000)⟩, ⟨28, false, (118068114733/220000000000)⟩, ⟨25, false, (34006983627/50000000000)⟩, ⟨24, false, (136349009617/200000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (119078643639/500000000000)⟩, ⟨478, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨456, true, (24498018161/250000000000)⟩, ⟨145, true, (31322996063/250000000000)⟩, ⟨389, true, (279/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨138, true, (279/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (125758143351/250000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (22216067867/50000000000)⟩, ⟨289, true, (347/500)⟩, ⟨278, true, (279/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨128, true, (347/500)⟩, ⟨259, true, (279/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨125, true, (1068441407/3125000000)⟩, ⟨249, true, (347/500)⟩, ⟨248, true, (93/1000)⟩, ⟨247, true, (279/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨239, true, (279/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (279/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨235, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨18, true, (279/1000)⟩, ⟨58, true, (279/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨56, true, (279/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨39, true, (279/1000)⟩, ⟨38, true, (279/1000)⟩, ⟨37, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨35, true, (347/500)⟩, ⟨28, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : MixedPlacement a h b c e f X) (hbox : BoundsRpmmpmpppmp.Stage1.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (3,8,9) true (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.2.2.2.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cap_seed hs (3,1,8) false (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.2.2.2.2.2.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cap_seed hs (3,5,9) true (93721/125000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmpppmp.Stage1.terminalBox 3 5 9 true
              [(1,[4, 13]), (-1,[2, 13]), (-1,[12]), (1,[2])] ((93721/125000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,8) false (6705741197/13750000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmpppmp.Stage1.terminalBox 3 5 8 false
              [(-1,[4, 11]), (1,[2, 11]), (1,[10]), (-1,[2])] ((6705741197/13750000000))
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
    cap_seed hs (2,8,9) true (35053/40000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmpppmp.Stage1.terminalBox 2 8 9 true
              [(1,[10, 13]), (-1,[1, 13]), (-1,[11, 12]), (1,[1, 11])] ((35053/40000))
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
    cap_seed hs (0,1,8) false (375969/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmpppmp.Stage1.terminalBox 0 1 8 false
              [(1,[5, 10]), (-1,[0, 10])] ((375969/500000))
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
    cost_seed p.domain hs (1,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (5,1,8) true (119078643639/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmpppmp.Stage1.terminalBox 5 1 8 false
              [(1,[4, 11]), (1,[5, 10]), (-1,[4, 5]), (-1,[10])] ((-119078643639/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (4,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    cost_seed p.domain hs (3,8,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    cost_seed p.domain hs (2,8,9) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,7,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,8) false [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    cost_seed p.domain hs (2,3,5) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,6) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
def rel : Relation := Relation.fan (2,4,5) 6
def clause : Clause := [[(1,[245]), (-1,[246]), (-1,[456]), (-1,[256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C0

namespace C1
def rel : Relation := Relation.fan (2,1,8) 7
def clause : Clause := [[(1,[128]), (-1,[127]), (-1,[178]), (-1,[278])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.plucker ⟨2,0,1,8,9⟩
def clause : Clause := [[(-1,[12, 289]), (-1,[28, 129]), (1,[29, 128])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.plucker ⟨2,3,4,1,8⟩
def clause : Clause := [[(1,[234, 128]), (-1,[123, 248]), (-1,[238, 124])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨2,4,5,1,6⟩
def clause : Clause := [[(1,[245, 126]), (-1,[124, 256]), (-1,[246, 125])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨3,0,5,1,6⟩
def clause : Clause := [[(-1,[35, 136]), (1,[13, 356]), (-1,[36, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨4,2,3,1,7⟩
def clause : Clause := [[(-1,[234, 147]), (1,[124, 347]), (-1,[247, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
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
def rel : Relation := Relation.plucker ⟨1,2,5,8,9⟩
def clause : Clause := [[(1,[125, 189]), (-1,[128, 159]), (-1,[129, 158])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.plucker ⟨1,3,5,7,8⟩
def clause : Clause := [[(-1,[135, 178]), (-1,[137, 158]), (1,[138, 157])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.plucker ⟨7,2,3,1,8⟩
def clause : Clause := [[(-1,[237, 178]), (1,[127, 378]), (-1,[278, 137])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.plucker ⟨8,0,3,4,5⟩
def clause : Clause := [[(-1,[38, 458]), (1,[48, 358]), (-1,[58, 348])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.plucker ⟨8,2,3,4,1⟩
def clause : Clause := [[(-1,[238, 148]), (1,[248, 138]), (-1,[128, 348])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.plucker ⟨8,2,1,7,9⟩
def clause : Clause := [[(1,[128, 789]), (-1,[278, 189]), (-1,[289, 178])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.plucker ⟨9,2,3,7,8⟩
def clause : Clause := [[(-1,[239, 789]), (1,[279, 389]), (-1,[289, 379])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.plucker ⟨9,2,4,5,1⟩
def clause : Clause := [[(-1,[249, 159]), (1,[259, 149]), (-1,[129, 459])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.plucker ⟨9,2,4,5,8⟩
def clause : Clause := [[(1,[249, 589]), (-1,[259, 489]), (-1,[289, 459])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.six 0 1 3 7 8 9
def clause : Clause := [[(-1,[378, 19]), (-1,[789, 13]), (1,[389, 17]), (-1,[379, 18])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.six 2 4 3 1 7 9
def clause : Clause := [[(1,[137, 249]), (-1,[179, 234]), (-1,[379, 124]), (-1,[139, 247])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.six 2 4 3 7 8 9
def clause : Clause := [[(1,[378, 249]), (-1,[789, 234]), (-1,[389, 247]), (-1,[379, 248])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.six 2 4 1 7 8 9
def clause : Clause := [[(-1,[178, 249]), (1,[789, 124]), (-1,[189, 247]), (-1,[179, 248])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.six 2 5 0 3 1 6
def clause : Clause := [[(-1,[13, 256]), (-1,[136, 25]), (1,[16, 235]), (-1,[36, 125])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.six 2 1 0 4 6 8
def clause : Clause := [[(1,[46, 128]), (-1,[468, 12]), (-1,[68, 124]), (-1,[48, 126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.six 2 1 3 7 8 9
def clause : Clause := [[(-1,[378, 129]), (-1,[789, 123]), (1,[389, 127]), (-1,[379, 128])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.six 2 8 3 1 6 9
def clause : Clause := [[(-1,[136, 289]), (-1,[169, 238]), (1,[369, 128]), (-1,[139, 268])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.six 2 9 0 4 7 8
def clause : Clause := [[(-1,[47, 289]), (-1,[478, 29]), (1,[78, 249]), (-1,[48, 279])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.six 2 9 4 1 7 8
def clause : Clause := [[(1,[147, 289]), (-1,[178, 249]), (-1,[478, 129]), (-1,[148, 279])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.six 3 1 2 4 5 6
def clause : Clause := [[(-1,[245, 136]), (1,[456, 123]), (-1,[256, 134]), (-1,[246, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.six 3 1 2 4 6 7
def clause : Clause := [[(-1,[246, 137]), (1,[467, 123]), (-1,[267, 134]), (-1,[247, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.six 3 1 2 6 7 8
def clause : Clause := [[(-1,[267, 138]), (1,[678, 123]), (-1,[278, 136]), (-1,[268, 137])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.six 3 7 2 4 1 9
def clause : Clause := [[(-1,[124, 379]), (-1,[149, 237]), (-1,[129, 347]), (1,[249, 137])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.six 3 8 2 4 1 7
def clause : Clause := [[(1,[124, 378]), (-1,[147, 238]), (-1,[127, 348]), (-1,[247, 138])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.six 3 9 0 2 5 7
def clause : Clause := [[(-1,[25, 379]), (-1,[257, 39]), (-1,[57, 239]), (1,[27, 359])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.six 3 9 2 1 7 8
def clause : Clause := [[(1,[127, 389]), (-1,[178, 239]), (-1,[278, 139]), (-1,[128, 379])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.six 1 7 2 4 8 9
def clause : Clause := [[(-1,[248, 179]), (-1,[489, 127]), (1,[289, 147]), (-1,[249, 178])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C37

namespace C38
def rel : Relation := Relation.six 1 8 2 3 5 7
def clause : Clause := [[(-1,[235, 178]), (1,[357, 128]), (-1,[257, 138]), (-1,[237, 158])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C38

namespace C39
def rel : Relation := Relation.six 1 8 2 3 7 9
def clause : Clause := [[(-1,[237, 189]), (-1,[379, 128]), (1,[279, 138]), (-1,[239, 178])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C39

namespace C40
def rel : Relation := Relation.six 1 8 2 4 7 9
def clause : Clause := [[(-1,[247, 189]), (1,[479, 128]), (-1,[279, 148]), (-1,[249, 178])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C40

namespace C41
def rel : Relation := Relation.six 6 7 2 4 1 9
def clause : Clause := [[(-1,[124, 679]), (-1,[149, 267]), (-1,[129, 467]), (1,[249, 167])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C41

namespace C42
def rel : Relation := Relation.affine (0,3,5,7)
def clause : Clause := [[(1,[35]), (-1,[57]), (-1,[37]), (-1,[357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C42

namespace C43
def rel : Relation := Relation.affine (0,3,1,6)
def clause : Clause := [[(1,[13]), (-1,[16]), (-1,[36]), (-1,[136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C43

namespace C44
def rel : Relation := Relation.affine (0,4,1,7)
def clause : Clause := [[(1,[14]), (-1,[17]), (-1,[47]), (-1,[147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C44

namespace C45
def rel : Relation := Relation.affine (0,1,7,8)
def clause : Clause := [[(-1,[17]), (-1,[78]), (1,[18]), (-1,[178])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C45

namespace C46
def rel : Relation := Relation.affine (2,3,5,6)
def clause : Clause := [[(1,[235]), (-1,[256]), (-1,[236]), (-1,[356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C46

namespace C47
def rel : Relation := Relation.affine (2,3,1,6)
def clause : Clause := [[(1,[123]), (-1,[126]), (-1,[236]), (-1,[136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C47

namespace C48
def rel : Relation := Relation.affine (2,4,5,6)
def clause : Clause := [[(1,[245]), (-1,[256]), (-1,[246]), (-1,[456])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C48

namespace C49
def rel : Relation := Relation.affine (2,4,6,7)
def clause : Clause := [[(-1,[246]), (-1,[267]), (1,[247]), (-1,[467])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C49

namespace C50
def rel : Relation := Relation.affine (2,4,7,9)
def clause : Clause := [[(-1,[247]), (-1,[279]), (1,[249]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C50

namespace C51
def rel : Relation := Relation.affine (2,5,1,7)
def clause : Clause := [[(1,[125]), (-1,[127]), (-1,[257]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C51

namespace C52
def rel : Relation := Relation.affine (2,1,7,8)
def clause : Clause := [[(-1,[127]), (-1,[278]), (1,[128]), (-1,[178])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C52

namespace C53
def rel : Relation := Relation.affine (2,6,7,8)
def clause : Clause := [[(-1,[267]), (1,[278]), (-1,[268]), (-1,[678])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C53

namespace C54
def rel : Relation := Relation.affine (3,5,7,9)
def clause : Clause := [[(-1,[357]), (-1,[379]), (1,[359]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C54

namespace C55
def rel : Relation := Relation.affine (3,1,7,8)
def clause : Clause := [[(-1,[137]), (-1,[378]), (1,[138]), (-1,[178])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C55

namespace C56
def rel : Relation := Relation.affine (1,6,7,8)
def clause : Clause := [[(-1,[167]), (-1,[178]), (1,[168]), (-1,[678])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C56

namespace C57
def rel : Relation := Relation.supportPent (0,7,4,8,3) false
def clause : Clause := [(rel.index facts true).getD []]
end C57

namespace C58
def rel : Relation := Relation.supportPent (0,1,9,7,3) false
def clause : Clause := [(rel.index facts true).getD []]
end C58

namespace C59
def rel : Relation := Relation.supportPent (2,3,8,4,7) true
def clause : Clause := [(rel.index facts true).getD []]
end C59

namespace C60
def terms : SignedPoly := earSupportTerms (0,5,4,8,3) false (20164/15625)
def clause : Clause := [(terms.index facts).getD []]
end C60

namespace C61
def terms : SignedPoly := [((-10137/20000),[]), (1,[(4,1,2)]), (-1,[(1,6,7)]), (-1,[(2,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C61

namespace C62
def terms : SignedPoly := [((-10137/20000),[]), (1,[(4,9,2)]), (-1,[(9,6,7)]), (-1,[(2,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C62

namespace C63
def terms : SignedPoly := [((-10137/20000),[]), (1,[(8,1,2)]), (-1,[(1,6,7)]), (-1,[(2,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C63

namespace C64
def terms : SignedPoly := [((-10137/20000),[]), (1,[(8,9,2)]), (-1,[(9,6,7)]), (-1,[(2,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C64

namespace C65
def rel : Relation := Relation.fan (0,3,1) 6
def clause : Clause := [[(1,[13]), (-1,[36]), (-1,[136]), (-1,[16])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C65

namespace C66
def rel : Relation := Relation.fan (0,3,8) 6
def clause : Clause := [[(1,[38]), (-1,[36]), (-1,[368]), (-1,[68])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C66

namespace C67
def rel : Relation := Relation.fan (0,1,8) 7
def clause : Clause := [[(1,[18]), (-1,[17]), (-1,[178]), (-1,[78])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C67

namespace C68
def rel : Relation := Relation.fan (2,3,9) 6
def clause : Clause := [[(1,[239]), (-1,[236]), (-1,[369]), (-1,[269])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C68

namespace C69
def rel : Relation := Relation.fan (2,4,7) 6
def clause : Clause := [[(1,[247]), (-1,[246]), (-1,[467]), (-1,[267])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C69

namespace C70
def rel : Relation := Relation.fan (2,4,9) 7
def clause : Clause := [[(1,[249]), (-1,[247]), (-1,[479]), (-1,[279])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C70

namespace C71
def rel : Relation := Relation.fan (2,7,8) 6
def clause : Clause := [[(1,[278]), (-1,[267]), (-1,[678]), (-1,[268])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C71

namespace C72
def rel : Relation := Relation.fan (3,1,8) 7
def clause : Clause := [[(1,[138]), (-1,[137]), (-1,[178]), (-1,[378])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C72

namespace C73
def rel : Relation := Relation.fan (3,8,9) 7
def clause : Clause := [[(1,[389]), (-1,[378]), (-1,[789]), (-1,[379])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C73

namespace C74
def rel : Relation := Relation.fan (4,6,9) 7
def clause : Clause := [[(1,[469]), (-1,[467]), (-1,[679]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C74

namespace C75
def rel : Relation := Relation.fan (5,6,9) 7
def clause : Clause := [[(1,[569]), (-1,[567]), (-1,[679]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C75

namespace C76
def rel : Relation := Relation.plucker ⟨2,4,1,6,7⟩
def clause : Clause := [[(-1,[124, 267]), (-1,[246, 127]), (1,[247, 126])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C76

namespace C77
def rel : Relation := Relation.plucker ⟨2,4,1,6,8⟩
def clause : Clause := [[(1,[124, 268]), (-1,[246, 128]), (-1,[248, 126])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C77

namespace C78
def rel : Relation := Relation.plucker ⟨2,1,6,7,8⟩
def clause : Clause := [[(1,[126, 278]), (-1,[127, 268]), (-1,[128, 267])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C78

namespace C79
def rel : Relation := Relation.plucker ⟨1,0,2,8,9⟩
def clause : Clause := [[(-1,[12, 189]), (1,[18, 129]), (-1,[19, 128])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C79

namespace C80
def rel : Relation := Relation.plucker ⟨8,3,4,5,1⟩
def clause : Clause := [[(-1,[348, 158]), (1,[358, 148]), (-1,[138, 458])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C80

namespace C81
def rel : Relation := Relation.six 3 6 2 1 8 9
def clause : Clause := [[(1,[128, 369]), (-1,[189, 236]), (-1,[289, 136]), (-1,[129, 368])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C81

namespace C82
def rel : Relation := Relation.six 3 7 2 1 8 9
def clause : Clause := [[(-1,[128, 379]), (-1,[189, 237]), (1,[289, 137]), (-1,[129, 378])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C82

namespace C83
def rel : Relation := Relation.six 3 8 2 4 7 9
def clause : Clause := [[(-1,[247, 389]), (-1,[479, 238]), (-1,[279, 348]), (1,[249, 378])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C83

namespace C84
def rel : Relation := Relation.six 6 7 0 2 1 8
def clause : Clause := [[(-1,[12, 678]), (1,[128, 67]), (-1,[18, 267]), (-1,[28, 167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C84

namespace C85
def rel : Relation := Relation.affine (0,2,4,6)
def clause : Clause := [[(1,[24]), (-1,[46]), (-1,[26]), (-1,[246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C85

namespace C86
def rel : Relation := Relation.affine (0,3,6,7)
def clause : Clause := [[(-1,[36]), (-1,[67]), (1,[37]), (-1,[367])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C86

namespace C87
def rel : Relation := Relation.affine (0,5,6,7)
def clause : Clause := [[(1,[56]), (-1,[67]), (-1,[57]), (-1,[567])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C87

namespace C88
def rel : Relation := Relation.affine (4,1,6,7)
def clause : Clause := [[(1,[146]), (-1,[467]), (-1,[147]), (-1,[167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C88

namespace C89
def rel : Relation := Relation.supportPent (9,5,4,8,6) false
def clause : Clause := [(rel.index facts true).getD []]
end C89

namespace C90
def rel : Relation := Relation.fan (0,2,8) 6
def clause : Clause := [[(1,[28]), (-1,[26]), (-1,[268]), (-1,[68])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C90

namespace C91
def rel : Relation := Relation.plucker ⟨2,6,7,8,9⟩
def clause : Clause := [[(-1,[267, 289]), (-1,[268, 279]), (1,[269, 278])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C91

namespace C92
def rel : Relation := Relation.affine (2,4,1,6)
def clause : Clause := [[(1,[124]), (-1,[126]), (-1,[246]), (-1,[146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C92

namespace C93
def rel : Relation := Relation.plucker ⟨8,3,4,5,9⟩
def clause : Clause := [[(-1,[348, 589]), (1,[358, 489]), (-1,[389, 458])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C93

namespace C94
def rel : Relation := Relation.six 1 8 2 3 4 7
def clause : Clause := [[(-1,[234, 178]), (1,[347, 128]), (-1,[247, 138]), (-1,[237, 148])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C94

namespace C95
def rel : Relation := Relation.fan (3,4,1) 7
def clause : Clause := [[(1,[134]), (-1,[347]), (-1,[147]), (-1,[137])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C95

namespace C96
def rel : Relation := Relation.plucker ⟨1,2,4,7,8⟩
def clause : Clause := [[(-1,[124, 178]), (-1,[127, 148]), (1,[128, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C96

namespace C97
def rel : Relation := Relation.affine (2,5,7,9)
def clause : Clause := [[(-1,[257]), (-1,[279]), (1,[259]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C97

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause, C63.clause, C64.clause, C65.clause, C66.clause, C67.clause, C68.clause, C69.clause, C70.clause, C71.clause, C72.clause, C73.clause, C74.clause, C75.clause, C76.clause, C77.clause, C78.clause, C79.clause, C80.clause, C81.clause, C82.clause, C83.clause, C84.clause, C85.clause, C86.clause, C87.clause, C88.clause, C89.clause, C90.clause, C91.clause, C92.clause, C93.clause, C94.clause, C95.clause, C96.clause, C97.clause]
theorem clauses_hold (p : MixedPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel true (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel false (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel true (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel false (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel false (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel true (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel false (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel false (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel true (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel false (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel false (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel true (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel false (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel true (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel false (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel false (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel true (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel false (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel true (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel false (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel false (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel false (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel false (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel false (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel true (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel true (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel false (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel false (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel true (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel false (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel false (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel true (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel true (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel false (by decide) (by decide +kernel)),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel true (by decide) (by decide +kernel)),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel true (by decide) (by decide +kernel)),
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel true (by decide) (by decide +kernel)),
    (by rw [← C37.index_eq]; exact equation_clause hs C37.rel true (by decide) (by decide +kernel)),
    (by rw [← C38.index_eq]; exact equation_clause hs C38.rel true (by decide) (by decide +kernel)),
    (by rw [← C39.index_eq]; exact equation_clause hs C39.rel false (by decide) (by decide +kernel)),
    (by rw [← C40.index_eq]; exact equation_clause hs C40.rel false (by decide) (by decide +kernel)),
    (by rw [← C41.index_eq]; exact equation_clause hs C41.rel false (by decide) (by decide +kernel)),
    (by rw [← C42.index_eq]; exact equation_clause hs C42.rel true (by decide) (by decide +kernel)),
    (by rw [← C43.index_eq]; exact equation_clause hs C43.rel true (by decide) (by decide +kernel)),
    (by rw [← C44.index_eq]; exact equation_clause hs C44.rel true (by decide) (by decide +kernel)),
    (by rw [← C45.index_eq]; exact equation_clause hs C45.rel true (by decide) (by decide +kernel)),
    (by rw [← C46.index_eq]; exact equation_clause hs C46.rel true (by decide) (by decide +kernel)),
    (by rw [← C47.index_eq]; exact equation_clause hs C47.rel true (by decide) (by decide +kernel)),
    (by rw [← C48.index_eq]; exact equation_clause hs C48.rel true (by decide) (by decide +kernel)),
    (by rw [← C49.index_eq]; exact equation_clause hs C49.rel false (by decide) (by decide +kernel)),
    (by rw [← C50.index_eq]; exact equation_clause hs C50.rel false (by decide) (by decide +kernel)),
    (by rw [← C51.index_eq]; exact equation_clause hs C51.rel true (by decide) (by decide +kernel)),
    (by rw [← C52.index_eq]; exact equation_clause hs C52.rel true (by decide) (by decide +kernel)),
    (by rw [← C53.index_eq]; exact equation_clause hs C53.rel false (by decide) (by decide +kernel)),
    (by rw [← C54.index_eq]; exact equation_clause hs C54.rel false (by decide) (by decide +kernel)),
    (by rw [← C55.index_eq]; exact equation_clause hs C55.rel true (by decide) (by decide +kernel)),
    (by rw [← C56.index_eq]; exact equation_clause hs C56.rel false (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (0,7,4,8,3) false (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (0,1,9,7,3) false (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (2,3,8,4,7) true (by decide +kernel) (by decide +kernel),
    ear_support_clause hs 0 5 4 8 3 false (66/125) (38/125) (38/125) (20164/15625) (by decide +kernel) (by norm_num)
      (square_floor hs (0,5,4) false (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (0,5,4) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (5,4,8) false (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (5,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (4,8,3) false (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (4,8,3) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]))) (by decide +kernel),
    signed_clause hs C61.terms (by
      have hS := p.triangle_spread (i := 4) (j := 7) (k := 1) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 4) (b := 1) (c := 2) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 4) (b := 1) (c := 2) (x := 7) hs (by decide +kernel)) (Or.inr ⟨Bracket.read_sound (b := (6,7,4)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,1)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,2)) (sg := true) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 1)|+|sarea (W 6) (W 7) (W 2)| ≤ sarea (W 4) (W 1) (W 2) at hS
      have hb : 0 < sarea (W 6) (W 7) (W 1) := Bracket.read_sound (b := (6,7,1)) (sg := true) hs (by decide +kernel)
      have hc : 0 < sarea (W 6) (W 7) (W 2) := Bracket.read_sound (b := (6,7,2)) (sg := true) hs (by decide +kernel)
      rw [abs_of_pos hb,abs_of_pos hc] at hS
      norm_num [C61.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 1) (W 6) (W 7),sarea_cycle (W 2) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    signed_clause hs C62.terms (by
      have hS := p.triangle_spread (i := 4) (j := 6) (k := 1) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 4) (b := 9) (c := 2) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 4) (b := 9) (c := 2) (x := 7) hs (by decide +kernel)) (Or.inr ⟨Bracket.read_sound (b := (6,7,4)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,9)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,2)) (sg := true) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 9)|+|sarea (W 6) (W 7) (W 2)| ≤ sarea (W 4) (W 9) (W 2) at hS
      have hb : 0 < sarea (W 6) (W 7) (W 9) := Bracket.read_sound (b := (6,7,9)) (sg := true) hs (by decide +kernel)
      have hc : 0 < sarea (W 6) (W 7) (W 2) := Bracket.read_sound (b := (6,7,2)) (sg := true) hs (by decide +kernel)
      rw [abs_of_pos hb,abs_of_pos hc] at hS
      norm_num [C62.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 9) (W 6) (W 7),sarea_cycle (W 2) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    signed_clause hs C63.terms (by
      have hS := p.triangle_spread (i := 3) (j := 7) (k := 1) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 8) (b := 1) (c := 2) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 8) (b := 1) (c := 2) (x := 7) hs (by decide +kernel)) (Or.inr ⟨Bracket.read_sound (b := (6,7,8)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,1)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,2)) (sg := true) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 1)|+|sarea (W 6) (W 7) (W 2)| ≤ sarea (W 8) (W 1) (W 2) at hS
      have hb : 0 < sarea (W 6) (W 7) (W 1) := Bracket.read_sound (b := (6,7,1)) (sg := true) hs (by decide +kernel)
      have hc : 0 < sarea (W 6) (W 7) (W 2) := Bracket.read_sound (b := (6,7,2)) (sg := true) hs (by decide +kernel)
      rw [abs_of_pos hb,abs_of_pos hc] at hS
      norm_num [C63.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 1) (W 6) (W 7),sarea_cycle (W 2) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    signed_clause hs C64.terms (by
      have hS := p.triangle_spread (i := 3) (j := 6) (k := 1) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 8) (b := 9) (c := 2) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 8) (b := 9) (c := 2) (x := 7) hs (by decide +kernel)) (Or.inr ⟨Bracket.read_sound (b := (6,7,8)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,9)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,2)) (sg := true) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 9)|+|sarea (W 6) (W 7) (W 2)| ≤ sarea (W 8) (W 9) (W 2) at hS
      have hb : 0 < sarea (W 6) (W 7) (W 9) := Bracket.read_sound (b := (6,7,9)) (sg := true) hs (by decide +kernel)
      have hc : 0 < sarea (W 6) (W 7) (W 2) := Bracket.read_sound (b := (6,7,2)) (sg := true) hs (by decide +kernel)
      rw [abs_of_pos hb,abs_of_pos hc] at hS
      norm_num [C64.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 9) (W 6) (W 7),sarea_cycle (W 2) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    (by rw [← C65.index_eq]; exact equation_clause hs C65.rel true (by decide) (by decide +kernel)),
    (by rw [← C66.index_eq]; exact equation_clause hs C66.rel true (by decide) (by decide +kernel)),
    (by rw [← C67.index_eq]; exact equation_clause hs C67.rel false (by decide) (by decide +kernel)),
    (by rw [← C68.index_eq]; exact equation_clause hs C68.rel true (by decide) (by decide +kernel)),
    (by rw [← C69.index_eq]; exact equation_clause hs C69.rel true (by decide) (by decide +kernel)),
    (by rw [← C70.index_eq]; exact equation_clause hs C70.rel true (by decide) (by decide +kernel)),
    (by rw [← C71.index_eq]; exact equation_clause hs C71.rel false (by decide) (by decide +kernel)),
    (by rw [← C72.index_eq]; exact equation_clause hs C72.rel false (by decide) (by decide +kernel)),
    (by rw [← C73.index_eq]; exact equation_clause hs C73.rel true (by decide) (by decide +kernel)),
    (by rw [← C74.index_eq]; exact equation_clause hs C74.rel false (by decide) (by decide +kernel)),
    (by rw [← C75.index_eq]; exact equation_clause hs C75.rel false (by decide) (by decide +kernel)),
    (by rw [← C76.index_eq]; exact equation_clause hs C76.rel false (by decide) (by decide +kernel)),
    (by rw [← C77.index_eq]; exact equation_clause hs C77.rel false (by decide) (by decide +kernel)),
    (by rw [← C78.index_eq]; exact equation_clause hs C78.rel true (by decide) (by decide +kernel)),
    (by rw [← C79.index_eq]; exact equation_clause hs C79.rel false (by decide) (by decide +kernel)),
    (by rw [← C80.index_eq]; exact equation_clause hs C80.rel true (by decide) (by decide +kernel)),
    (by rw [← C81.index_eq]; exact equation_clause hs C81.rel true (by decide) (by decide +kernel)),
    (by rw [← C82.index_eq]; exact equation_clause hs C82.rel true (by decide) (by decide +kernel)),
    (by rw [← C83.index_eq]; exact equation_clause hs C83.rel false (by decide) (by decide +kernel)),
    (by rw [← C84.index_eq]; exact equation_clause hs C84.rel true (by decide) (by decide +kernel)),
    (by rw [← C85.index_eq]; exact equation_clause hs C85.rel true (by decide) (by decide +kernel)),
    (by rw [← C86.index_eq]; exact equation_clause hs C86.rel false (by decide) (by decide +kernel)),
    (by rw [← C87.index_eq]; exact equation_clause hs C87.rel false (by decide) (by decide +kernel)),
    (by rw [← C88.index_eq]; exact equation_clause hs C88.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (9,5,4,8,6) false (by decide +kernel) (by decide +kernel),
    (by rw [← C90.index_eq]; exact equation_clause hs C90.rel true (by decide) (by decide +kernel)),
    (by rw [← C91.index_eq]; exact equation_clause hs C91.rel false (by decide) (by decide +kernel)),
    (by rw [← C92.index_eq]; exact equation_clause hs C92.rel true (by decide) (by decide +kernel)),
    (by rw [← C93.index_eq]; exact equation_clause hs C93.rel true (by decide) (by decide +kernel)),
    (by rw [← C94.index_eq]; exact equation_clause hs C94.rel true (by decide) (by decide +kernel)),
    (by rw [← C95.index_eq]; exact equation_clause hs C95.rel true (by decide) (by decide +kernel)),
    (by rw [← C96.index_eq]; exact equation_clause hs C96.rel false (by decide) (by decide +kernel)),
    (by rw [← C97.index_eq]; exact equation_clause hs C97.rel false (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [61, 56, 37], ⟨245, true, (35499/125000)⟩⟩, ⟨.polynomial 1, [7, 50, 26], ⟨127, false, (466819/1000000)⟩⟩, ⟨.polynomial 2, [86, 50, 84, 54, 8], ⟨29, true, (26969/250000)⟩⟩, ⟨.polynomial 3, [70, 62, 67, 65, 9], ⟨234, true, (26969/250000)⟩⟩, ⟨.polynomial 4, [66, 60, 65, 61, 15], ⟨126, true, (139621/1000000)⟩⟩, ⟨.polynomial 5, [86, 49, 84, 50, 23], ⟨356, true, (169501/1000000)⟩⟩, ⟨.polynomial 6, [2, 40, 66, 53, 16], ⟨347, true, (6121/40000)⟩⟩, ⟨.polynomial 7, [69, 43, 66, 45, 18], ⟨148, true, (55213/500000)⟩⟩]
def state0 : List Endpoint := [⟨148, true, (55213/500000)⟩, ⟨347, true, (6121/40000)⟩, ⟨356, true, (169501/1000000)⟩, ⟨126, true, (139621/1000000)⟩, ⟨234, true, (26969/250000)⟩, ⟨29, true, (26969/250000)⟩, ⟨127, false, (466819/1000000)⟩, ⟨245, true, (35499/125000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [67, 43, 66, 44, 19], ⟨489, true, (106073/1000000)⟩⟩, ⟨.polynomial 9, [93, 42, 79, 71, 25], ⟨129, true, (12167/125000)⟩⟩, ⟨.polynomial 10, [90, 39, 80, 55, 25], ⟨139, true, (6921/62500)⟩⟩, ⟨.polynomial 11, [64, 40, 1, 41, 19], ⟨189, true, (13283/125000)⟩⟩, ⟨.polynomial 12, [57, 37, 55, 42, 13], ⟨157, true, (99899/1000000)⟩⟩, ⟨.polynomial 13, [78, 38, 62, 56, 11], ⟨378, true, (22233/200000)⟩⟩, ⟨.polynomial 14, [91, 50, 86, 60, 17], ⟨48, true, (106407/1000000)⟩⟩, ⟨.polynomial 15, [79, 7, 68, 61, 16], ⟨248, true, (54211/500000)⟩⟩]
def state1 : List Endpoint := [⟨248, true, (54211/500000)⟩, ⟨48, true, (106407/1000000)⟩, ⟨378, true, (22233/200000)⟩, ⟨157, true, (99899/1000000)⟩, ⟨189, true, (13283/125000)⟩, ⟨139, true, (6921/62500)⟩, ⟨129, true, (12167/125000)⟩, ⟨489, true, (106073/1000000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 16, [65, 4, 64, 41, 22], ⟨789, true, (3509/31250)⟩⟩, ⟨.polynomial 17, [80, 0, 65, 57, 17], ⟨279, true, (69471/500000)⟩⟩, ⟨.polynomial 18, [76, 47, 8, 53, 25], ⟨149, true, (24539/250000)⟩⟩, ⟨.polynomial 19, [73, 10, 67, 54, 28], ⟨589, true, (107421/1000000)⟩⟩, ⟨.polynomial 20, [6, 90, 3, 100, 60, 91, 20], ⟨17, true, (9799/100000)⟩⟩, ⟨.polynomial 21, [45, 17, 61, 83, 10, 81, 30], ⟨137, true, (60177/500000)⟩⟩, ⟨.polynomial 22, [5, 18, 61, 82, 62, 6, 31], ⟨378, true, (22831/200000)⟩⟩, ⟨.polynomial 23, [48, 81, 11, 83, 47, 7, 33], ⟨789, true, (119079/1000000)⟩⟩]
def state2 : List Endpoint := [⟨789, true, (119079/1000000)⟩, ⟨378, true, (22831/200000)⟩, ⟨137, true, (60177/500000)⟩, ⟨17, true, (9799/100000)⟩, ⟨589, true, (107421/1000000)⟩, ⟨149, true, (24539/250000)⟩, ⟨279, true, (69471/500000)⟩, ⟨789, true, (3509/31250)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 24, [104, 80, 68, 109, 103, 81, 37], ⟨16, true, (55811/500000)⟩⟩, ⟨.polynomial 25, [57, 109, 94, 87, 10, 20, 31], ⟨46, true, (52483/500000)⟩⟩, ⟨.polynomial 26, [3, 16, 2, 93, 66, 79, 26], ⟨127, true, (157791/1000000)⟩⟩, ⟨.polynomial 27, [71, 75, 53, 91, 16, 77, 33], ⟨369, true, (24883/250000)⟩⟩, ⟨.polynomial 28, [103, 76, 59, 25, 13, 10, 37], ⟨78, true, (10197/100000)⟩⟩, ⟨.polynomial 29, [54, 87, 60, 19, 21, 11, 34], ⟨147, true, (6343/62500)⟩⟩, ⟨.polynomial 30, [29, 74, 86, 77, 91, 75, 42], ⟨456, true, (4359/25000)⟩⟩, ⟨.polynomial 31, [92, 9, 82, 78, 91, 75, 43], ⟨467, true, (23893/200000)⟩⟩]
def state3 : List Endpoint := [⟨467, true, (23893/200000)⟩, ⟨456, true, (4359/25000)⟩, ⟨147, true, (6343/62500)⟩, ⟨78, true, (10197/100000)⟩, ⟨369, true, (24883/250000)⟩, ⟨127, true, (157791/1000000)⟩, ⟨46, true, (52483/500000)⟩, ⟨16, true, (55811/500000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.polynomial 32, [83, 74, 81, 76, 82, 10, 44], ⟨678, true, (19211/200000)⟩⟩, ⟨.polynomial 33, [95, 73, 14, 98, 23, 26, 42], ⟨137, true, (60949/500000)⟩⟩, ⟨.polynomial 34, [4, 98, 7, 80, 94, 76, 44], ⟨378, true, (116431/1000000)⟩⟩, ⟨.polynomial 35, [120, 75, 90, 111, 108, 98, 37], ⟨27, true, (5191/50000)⟩⟩, ⟨.polynomial 36, [61, 99, 85, 25, 89, 76, 36], ⟨127, true, (175919/1000000)⟩⟩, ⟨.polynomial 37, [21, 61, 28, 0, 95, 62, 42], ⟨147, true, (2129/20000)⟩⟩, ⟨.polynomial 38, [106, 63, 93, 80, 103, 68, 44], ⟨357, true, (141079/1000000)⟩⟩, ⟨.polynomial 39, [104, 27, 79, 92, 102, 64, 40], ⟨279, true, (174111/1000000)⟩⟩]
def state4 : List Endpoint := [⟨279, true, (174111/1000000)⟩, ⟨357, true, (141079/1000000)⟩, ⟨147, true, (2129/20000)⟩, ⟨127, true, (175919/1000000)⟩, ⟨27, true, (5191/50000)⟩, ⟨378, true, (116431/1000000)⟩, ⟨137, true, (60949/500000)⟩, ⟨678, true, (19211/200000)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def kept5 : List Endpoint := [⟨279, true, (174111/1000000)⟩, ⟨357, true, (141079/1000000)⟩, ⟨147, true, (2129/20000)⟩, ⟨127, true, (175919/1000000)⟩, ⟨27, true, (5191/50000)⟩, ⟨378, true, (116431/1000000)⟩, ⟨137, true, (60949/500000)⟩, ⟨678, true, (19211/200000)⟩, ⟨467, true, (23893/200000)⟩, ⟨456, true, (4359/25000)⟩, ⟨78, true, (10197/100000)⟩, ⟨369, true, (24883/250000)⟩, ⟨46, true, (52483/500000)⟩, ⟨16, true, (55811/500000)⟩, ⟨789, true, (119079/1000000)⟩, ⟨17, true, (9799/100000)⟩, ⟨589, true, (107421/1000000)⟩, ⟨149, true, (24539/250000)⟩, ⟨248, true, (54211/500000)⟩, ⟨48, true, (106407/1000000)⟩, ⟨157, true, (99899/1000000)⟩, ⟨189, true, (13283/125000)⟩, ⟨139, true, (6921/62500)⟩, ⟨129, true, (12167/125000)⟩, ⟨489, true, (106073/1000000)⟩, ⟨148, true, (55213/500000)⟩, ⟨356, true, (169501/1000000)⟩, ⟨126, true, (139621/1000000)⟩, ⟨389, false, (69/100)⟩, ⟨138, false, (69/100)⟩, ⟨358, false, (6705741197/13750000000)⟩, ⟨349, false, (824890843073/1000000000000)⟩, ⟨289, false, (35053/40000)⟩, ⟨128, false, (369080190727/440000000000)⟩, ⟨259, false, (93721/125000)⟩, ⟨125, false, (412758834831/500000000000)⟩, ⟨249, false, (35053/40000)⟩, ⟨124, false, (17513131939/20000000000)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (82096690649/125000000000)⟩, ⟨18, false, (375969/500000)⟩, ⟨15, false, (328387491267/500000000000)⟩, ⟨14, false, (375969/500000)⟩, ⟨38, false, (622580463591/1100000000000)⟩, ⟨13, false, (328387491267/500000000000)⟩, ⟨35, false, (873443/1000000)⟩, ⟨28, false, (118068114733/220000000000)⟩, ⟨25, false, (34006983627/50000000000)⟩, ⟨24, false, (136349009617/200000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (119078643639/500000000000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31322996063/250000000000)⟩, ⟨379, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (125758143351/250000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (22216067867/50000000000)⟩, ⟨268, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨128, true, (347/500)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨247, true, (279/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (279/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨56, true, (279/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨38, true, (279/1000)⟩, ⟨37, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨28, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked5 : references state4 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 14, 15, 16, 19, 20, 21, 24, 25, 27, 28, 29, 30, 31, 32, 34, 35, 40, 41, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 65, 67, 68, 69, 70, 75, 76, 78, 80, 81, 84, 85, 86, 87, 90, 91, 93, 95, 96, 98, 100, 101, 102, 104, 105, 106, 109, 110, 113, 114, 115, 117, 118, 119, 121, 122, 123, 124, 126] = some kept5 := by decide +kernel

def steps5 : List Step := [⟨.polynomial 40, [70, 21, 0, 25, 69, 50, 33], ⟨479, true, (135209/1000000)⟩⟩, ⟨.polynomial 41, [73, 50, 18, 66, 24, 9, 37], ⟨167, true, (12167/125000)⟩⟩, ⟨.polynomial 42, [47, 80, 3], ⟨37, false, (159841/250000)⟩⟩, ⟨.polynomial 43, [86, 16, 63], ⟨13, true, (148811/500000)⟩⟩, ⟨.polynomial 44, [84, 19, 6], ⟨14, true, (1859/6250)⟩⟩, ⟨.polynomial 45, [20, 15, 55], ⟨18, true, (1831/6250)⟩⟩, ⟨.polynomial 46, [81, 74, 32], ⟨235, true, (355501/1000000)⟩⟩, ⟨.polynomial 47, [82, 34, 67], ⟨123, true, (325621/1000000)⟩⟩]
def state5 : List Endpoint := [⟨123, true, (325621/1000000)⟩, ⟨235, true, (355501/1000000)⟩, ⟨18, true, (1831/6250)⟩, ⟨14, true, (1859/6250)⟩, ⟨13, true, (148811/500000)⟩, ⟨37, false, (159841/250000)⟩, ⟨167, true, (12167/125000)⟩, ⟨479, true, (135209/1000000)⟩] ++ kept5
theorem checked5 : replayWithCorners facts clauses kept5 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.polynomial 48, [79, 76, 17], ⟨245, true, (9009/25000)⟩⟩, ⟨.polynomial 49, [80, 74, 17], ⟨247, true, (61093/200000)⟩⟩, ⟨.polynomial 50, [46, 10, 9], ⟨247, false, (113401/200000)⟩⟩, ⟨.polynomial 51, [78, 14, 31], ⟨125, true, (184409/500000)⟩⟩, ⟨.polynomial 52, [15, 45, 62], ⟨278, false, (5699/10000)⟩⟩, ⟨.polynomial 53, [78, 77, 20], ⟨278, true, (56411/200000)⟩⟩, ⟨.polynomial 54, [15, 72, 65], ⟨359, true, (327079/1000000)⟩⟩, ⟨.polynomial 55, [21, 20, 65], ⟨138, true, (331329/1000000)⟩⟩]
def state6 : List Endpoint := [⟨138, true, (331329/1000000)⟩, ⟨359, true, (327079/1000000)⟩, ⟨278, true, (56411/200000)⟩, ⟨278, false, (5699/10000)⟩, ⟨125, true, (184409/500000)⟩, ⟨247, false, (113401/200000)⟩, ⟨247, true, (61093/200000)⟩, ⟨245, true, (9009/25000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.polynomial 56, [14, 66, 23], ⟨168, true, (286391/1000000)⟩⟩, ⟨.polynomial 57, [99, 60], ⟨78, true, (124641/1000000)⟩⟩, ⟨.polynomial 58, [14, 15], ⟨17, true, (111611/1000000)⟩⟩, ⟨.polynomial 59, [93, 8], ⟨234, true, (62181/500000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 3,8, false⟩, [68, 91, 32, 106, 101, 93, 82], ⟨368, true, (118373/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 3,5, false⟩, [68, 88, 99, 25, 105, 14], ⟨357, true, (28701/200000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 4,8, true⟩, [69, 89, 100, 26, 41, 40, 78], ⟨478, true, (96941/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [69, 87, 99, 109, 103, 13, 0], ⟨467, true, (261/2000)⟩⟩]
def state7 : List Endpoint := [⟨467, true, (261/2000)⟩, ⟨478, true, (96941/1000000)⟩, ⟨357, true, (28701/200000)⟩, ⟨368, true, (118373/1000000)⟩, ⟨234, true, (62181/500000)⟩, ⟨17, true, (111611/1000000)⟩, ⟨78, true, (124641/1000000)⟩, ⟨168, true, (286391/1000000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [69, 50, 103, 107, 101, 46, 77], ⟨169, true, (19733/200000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [70, 3, 103, 107, 102, 47, 78], ⟨179, true, (11861/125000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,8, true⟩, [70, 86, 39, 109, 45, 88, 51], ⟨468, true, (19473/200000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 6,8, false⟩, [69, 29, 8, 107, 103, 0, 10], ⟨678, true, (58783/500000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,8, true⟩, [67, 88, 55, 103, 46, 90, 53], ⟨468, true, (97651/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,9, false⟩, [68, 89, 56, 104, 29, 87, 3], ⟨679, true, (6547/62500)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 2,1, true⟩, [68, 39, 98, 101, 102, 18], ⟨126, true, (143249/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 1,8, false⟩, [69, 40, 99, 102, 64, 56, 85], ⟨168, false, (14143/25000)⟩⟩]
def state8 : List Endpoint := [⟨168, false, (14143/25000)⟩, ⟨126, true, (143249/1000000)⟩, ⟨679, true, (6547/62500)⟩, ⟨468, true, (97651/1000000)⟩, ⟨678, true, (58783/500000)⟩, ⟨468, true, (19473/200000)⟩, ⟨179, true, (11861/125000)⟩, ⟨169, true, (19733/200000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def steps9 : List Step := [⟨.barycentric ⟨(2,4,5), 6, 8,9, true⟩, [70, 41, 100, 103, 64, 56, 48], ⟨689, false, (611323/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,4, false⟩, [70, 35, 36, 23, 13, 96], ⟨347, true, (34023/200000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,8, false⟩, [71, 36, 37, 24, 107, 96, 18], ⟨378, true, (88069/500000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 2,9, true⟩, [24, 11, 100, 106, 104, 35], ⟨269, true, (142387/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 0,1, true⟩, [72, 35, 36, 26, 123, 31, 113], ⟨17, true, (66809/500000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 6, 4,5, false⟩, [70, 20, 101, 6, 28, 94, 93], ⟨456, true, (93931/500000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 7, 4,9, false⟩, [71, 88, 24, 41, 107, 55, 62], ⟨479, true, (165877/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,7), 6, 0,1, true⟩, [26, 11, 103, 104, 126, 2, 33], ⟨16, true, (132259/1000000)⟩⟩]
def state9 : List Endpoint := [⟨16, true, (132259/1000000)⟩, ⟨479, true, (165877/1000000)⟩, ⟨456, true, (93931/500000)⟩, ⟨17, true, (66809/500000)⟩, ⟨269, true, (142387/1000000)⟩, ⟨378, true, (88069/500000)⟩, ⟨347, true, (34023/200000)⟩, ⟨689, false, (611323/1000000)⟩] ++ state8
theorem checked9 : replayWithCorners facts clauses state8 steps9 = some state9 := by
  decide +kernel

def kept10 : List Endpoint := [⟨16, true, (132259/1000000)⟩, ⟨479, true, (165877/1000000)⟩, ⟨456, true, (93931/500000)⟩, ⟨269, true, (142387/1000000)⟩, ⟨378, true, (88069/500000)⟩, ⟨347, true, (34023/200000)⟩, ⟨689, false, (611323/1000000)⟩, ⟨168, false, (14143/25000)⟩, ⟨679, true, (6547/62500)⟩, ⟨468, true, (97651/1000000)⟩, ⟨678, true, (58783/500000)⟩, ⟨179, true, (11861/125000)⟩, ⟨169, true, (19733/200000)⟩, ⟨467, true, (261/2000)⟩, ⟨368, true, (118373/1000000)⟩, ⟨234, true, (62181/500000)⟩, ⟨78, true, (124641/1000000)⟩, ⟨168, true, (286391/1000000)⟩, ⟨359, true, (327079/1000000)⟩, ⟨123, true, (325621/1000000)⟩, ⟨235, true, (355501/1000000)⟩, ⟨14, true, (1859/6250)⟩, ⟨13, true, (148811/500000)⟩, ⟨279, true, (174111/1000000)⟩, ⟨137, true, (60949/500000)⟩, ⟨369, true, (24883/250000)⟩, ⟨789, true, (119079/1000000)⟩, ⟨589, true, (107421/1000000)⟩, ⟨248, true, (54211/500000)⟩, ⟨189, true, (13283/125000)⟩, ⟨129, true, (12167/125000)⟩, ⟨356, true, (169501/1000000)⟩, ⟨389, false, (69/100)⟩, ⟨138, false, (69/100)⟩, ⟨358, false, (6705741197/13750000000)⟩, ⟨349, false, (824890843073/1000000000000)⟩, ⟨289, false, (35053/40000)⟩, ⟨128, false, (369080190727/440000000000)⟩, ⟨259, false, (93721/125000)⟩, ⟨125, false, (412758834831/500000000000)⟩, ⟨249, false, (35053/40000)⟩, ⟨124, false, (17513131939/20000000000)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (82096690649/125000000000)⟩, ⟨18, false, (375969/500000)⟩, ⟨15, false, (328387491267/500000000000)⟩, ⟨14, false, (375969/500000)⟩, ⟨38, false, (622580463591/1100000000000)⟩, ⟨13, false, (328387491267/500000000000)⟩, ⟨35, false, (873443/1000000)⟩, ⟨28, false, (118068114733/220000000000)⟩, ⟨25, false, (34006983627/50000000000)⟩, ⟨178, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (119078643639/500000000000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31322996063/250000000000)⟩, ⟨379, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (125758143351/250000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨128, true, (347/500)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (279/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨28, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked10 : references state9 [0, 1, 2, 4, 5, 6, 7, 8, 10, 11, 12, 14, 15, 16, 19, 20, 22, 23, 25, 32, 33, 35, 36, 40, 46, 51, 54, 56, 58, 61, 63, 66, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 90, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 104, 105, 106, 107, 108, 111, 113, 114, 115, 116, 117, 118, 120, 123, 124, 125, 126, 127, 128] = some kept10 := by decide +kernel

def steps10 : List Step := [⟨.barycentric ⟨(3,4,9), 7, 0,1, true⟩, [35, 1, 59, 5, 22, 21, 74], ⟨17, true, (39299/250000)⟩⟩, ⟨.barycentric ⟨(3,8,1), 7, 5,9, false⟩, [34, 53, 5, 25, 19, 55, 28], ⟨579, true, (127097/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,9), 7, 2,1, true⟩, [34, 28, 61, 6, 21, 68, 32], ⟨127, true, (3393/15625)⟩⟩, ⟨.barycentric ⟨(3,8,9), 7, 1,6, false⟩, [35, 29, 62, 7, 64, 20, 15], ⟨167, true, (120511/1000000)⟩⟩, ⟨.barycentric ⟨(1,6,8), 7, 0,2, false⟩, [11, 14, 56, 0, 85, 84, 83], ⟨27, true, (66311/500000)⟩⟩, ⟨.polynomial 60, [83, 52], ⟨58, true, (389627/1000000)⟩⟩, ⟨.polynomial 61, [71, 2], ⟨124, true, (720361/1000000)⟩⟩, ⟨.polynomial 62, [72, 15], ⟨249, true, (352301/500000)⟩⟩]
def state10 : List Endpoint := [⟨249, true, (352301/500000)⟩, ⟨124, true, (720361/1000000)⟩, ⟨58, true, (389627/1000000)⟩, ⟨27, true, (66311/500000)⟩, ⟨167, true, (120511/1000000)⟩, ⟨127, true, (3393/15625)⟩, ⟨579, true, (127097/1000000)⟩, ⟨17, true, (39299/250000)⟩] ++ kept10
theorem checked10 : replayWithCorners facts clauses kept10 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.polynomial 63, [73, 4], ⟨128, true, (720361/1000000)⟩⟩, ⟨.polynomial 64, [74, 17], ⟨289, true, (352301/500000)⟩⟩, ⟨.polynomial 65, [87, 10, 71], ⟨13, true, (318259/1000000)⟩⟩, ⟨.polynomial 66, [88, 84, 25], ⟨38, true, (304373/1000000)⟩⟩, ⟨.polynomial 67, [11, 28, 64], ⟨18, true, (374837/1000000)⟩⟩, ⟨.polynomial 68, [85, 16, 38], ⟨239, true, (334919/1000000)⟩⟩, ⟨.polynomial 69, [83, 79, 27], ⟨247, true, (633/2000)⟩⟩, ⟨.polynomial 70, [55, 38, 16], ⟨247, false, (536337/1000000)⟩⟩]
def state11 : List Endpoint := [⟨247, false, (536337/1000000)⟩, ⟨247, true, (633/2000)⟩, ⟨239, true, (334919/1000000)⟩, ⟨18, true, (374837/1000000)⟩, ⟨38, true, (304373/1000000)⟩, ⟨13, true, (318259/1000000)⟩, ⟨289, true, (352301/500000)⟩, ⟨128, true, (720361/1000000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.polynomial 1, [53, 13, 68], ⟨278, false, (528667/1000000)⟩⟩, ⟨.polynomial 71, [82, 81, 27], ⟨278, true, (151783/500000)⟩⟩, ⟨.polynomial 72, [42, 22, 70], ⟨138, true, (97759/250000)⟩⟩, ⟨.polynomial 73, [23, 78, 45], ⟨389, true, (388217/1000000)⟩⟩, ⟨.polynomial 74, [33, 21, 28], ⟨469, true, (401129/1000000)⟩⟩, ⟨.polynomial 75, [74, 19, 29], ⟨569, true, (324849/1000000)⟩⟩, ⟨.polynomial 76, [15, 87, 91, 19, 6], ⟨126, true, (162563/1000000)⟩⟩, ⟨.polynomial 77, [92, 14, 51, 0, 64], ⟨268, true, (48317/500000)⟩⟩]
def state12 : List Endpoint := [⟨268, true, (48317/500000)⟩, ⟨126, true, (162563/1000000)⟩, ⟨569, true, (324849/1000000)⟩, ⟨469, true, (401129/1000000)⟩, ⟨389, true, (388217/1000000)⟩, ⟨138, true, (97759/250000)⟩, ⟨278, true, (151783/500000)⟩, ⟨278, false, (528667/1000000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.polynomial 78, [21, 0, 15, 89, 7], ⟨126, true, (83207/500000)⟩⟩, ⟨.polynomial 7, [18, 82, 53, 83, 67], ⟨148, true, (116779/1000000)⟩⟩, ⟨.polynomial 8, [54, 82, 18, 83, 68], ⟨489, true, (109581/1000000)⟩⟩, ⟨.polynomial 79, [108, 56, 101, 18, 71], ⟨129, true, (102237/1000000)⟩⟩, ⟨.polynomial 10, [17, 82, 102, 90, 73], ⟨139, true, (23259/200000)⟩⟩, ⟨.polynomial 11, [20, 83, 1, 84, 68], ⟨189, true, (13831/125000)⟩⟩, ⟨.polynomial 14, [18, 87, 24, 93, 64], ⟨48, true, (66171/500000)⟩⟩, ⟨.polynomial 15, [101, 5, 22, 94, 64], ⟨248, true, (112831/1000000)⟩⟩]
def state13 : List Endpoint := [⟨248, true, (112831/1000000)⟩, ⟨48, true, (66171/500000)⟩, ⟨189, true, (13831/125000)⟩, ⟨139, true, (23259/200000)⟩, ⟨129, true, (102237/1000000)⟩, ⟨489, true, (109581/1000000)⟩, ⟨148, true, (116779/1000000)⟩, ⟨126, true, (83207/500000)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def steps14 : List Step := [⟨.polynomial 80, [95, 87, 13, 89, 66], ⟨148, true, (119983/1000000)⟩⟩, ⟨.polynomial 18, [25, 87, 5, 89, 71], ⟨149, true, (50039/500000)⟩⟩, ⟨.polynomial 21, [45, 49, 93, 27, 5, 19, 74], ⟨137, true, (32979/250000)⟩⟩, ⟨.polynomial 23, [87, 27, 5, 20, 46, 3, 76], ⟨789, true, (31763/250000)⟩⟩, ⟨.polynomial 25, [45, 117, 109, 29, 5, 11, 73], ⟨46, true, (29237/250000)⟩⟩, ⟨.polynomial 32, [102, 18, 19, 98, 13, 2, 80], ⟨678, true, (23553/200000)⟩⟩, ⟨.polynomial 81, [8, 110, 28, 99, 10, 52, 75], ⟨369, true, (52407/500000)⟩⟩, ⟨.polynomial 82, [30, 98, 9, 110, 11, 43, 75], ⟨137, true, (5289/40000)⟩⟩]
def state14 : List Endpoint := [⟨137, true, (5289/40000)⟩, ⟨369, true, (52407/500000)⟩, ⟨678, true, (23553/200000)⟩, ⟨46, true, (29237/250000)⟩, ⟨789, true, (31763/250000)⟩, ⟨137, true, (32979/250000)⟩, ⟨149, true, (50039/500000)⟩, ⟨148, true, (119983/1000000)⟩] ++ state13
theorem checked14 : replayWithCorners facts clauses state13 steps14 = some state14 := by
  decide +kernel

def kept15 : List Endpoint := [⟨137, true, (5289/40000)⟩, ⟨369, true, (52407/500000)⟩, ⟨678, true, (23553/200000)⟩, ⟨46, true, (29237/250000)⟩, ⟨789, true, (31763/250000)⟩, ⟨149, true, (50039/500000)⟩, ⟨148, true, (119983/1000000)⟩, ⟨248, true, (112831/1000000)⟩, ⟨48, true, (66171/500000)⟩, ⟨189, true, (13831/125000)⟩, ⟨139, true, (23259/200000)⟩, ⟨129, true, (102237/1000000)⟩, ⟨489, true, (109581/1000000)⟩, ⟨126, true, (83207/500000)⟩, ⟨268, true, (48317/500000)⟩, ⟨569, true, (324849/1000000)⟩, ⟨469, true, (401129/1000000)⟩, ⟨389, true, (388217/1000000)⟩, ⟨138, true, (97759/250000)⟩, ⟨278, false, (528667/1000000)⟩, ⟨247, true, (633/2000)⟩, ⟨239, true, (334919/1000000)⟩, ⟨18, true, (374837/1000000)⟩, ⟨13, true, (318259/1000000)⟩, ⟨289, true, (352301/500000)⟩, ⟨128, true, (720361/1000000)⟩, ⟨249, true, (352301/500000)⟩, ⟨58, true, (389627/1000000)⟩, ⟨27, true, (66311/500000)⟩, ⟨167, true, (120511/1000000)⟩, ⟨127, true, (3393/15625)⟩, ⟨17, true, (39299/250000)⟩, ⟨16, true, (132259/1000000)⟩, ⟨479, true, (165877/1000000)⟩, ⟨456, true, (93931/500000)⟩, ⟨689, false, (611323/1000000)⟩, ⟨179, true, (11861/125000)⟩, ⟨467, true, (261/2000)⟩, ⟨235, true, (355501/1000000)⟩, ⟨279, true, (174111/1000000)⟩, ⟨356, true, (169501/1000000)⟩, ⟨389, false, (69/100)⟩, ⟨138, false, (69/100)⟩, ⟨358, false, (6705741197/13750000000)⟩, ⟨289, false, (35053/40000)⟩, ⟨128, false, (369080190727/440000000000)⟩, ⟨259, false, (93721/125000)⟩, ⟨125, false, (412758834831/500000000000)⟩, ⟨249, false, (35053/40000)⟩, ⟨124, false, (17513131939/20000000000)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (82096690649/125000000000)⟩, ⟨18, false, (375969/500000)⟩, ⟨15, false, (328387491267/500000000000)⟩, ⟨14, false, (375969/500000)⟩, ⟨38, false, (622580463591/1100000000000)⟩, ⟨13, false, (328387491267/500000000000)⟩, ⟨35, false, (873443/1000000)⟩, ⟨28, false, (118068114733/220000000000)⟩, ⟨25, false, (34006983627/50000000000)⟩, ⟨178, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (119078643639/500000000000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (125758143351/250000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (279/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨28, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked15 : references state14 [0, 1, 2, 3, 4, 6, 7, 8, 9, 10, 11, 12, 13, 15, 16, 18, 19, 20, 21, 23, 25, 26, 27, 29, 30, 31, 32, 34, 35, 36, 37, 39, 40, 41, 42, 46, 51, 53, 60, 63, 71, 72, 73, 74, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 99, 100, 101, 102, 103, 105, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 119, 120, 121, 122] = some kept15 := by decide +kernel

def steps15 : List Step := [⟨.polynomial 83, [20, 17, 33, 75, 39, 70, 48], ⟨378, true, (44073/250000)⟩⟩, ⟨.polynomial 37, [8, 37, 13, 31, 27, 61, 45], ⟨147, true, (114147/1000000)⟩⟩, ⟨.polynomial 38, [40, 62, 74, 20, 78, 65, 47], ⟨357, true, (80991/500000)⟩⟩, ⟨.polynomial 39, [79, 12, 69, 28, 24, 63, 45], ⟨279, true, (186973/1000000)⟩⟩, ⟨.polynomial 84, [89, 6, 26, 75, 87, 33, 49], ⟨67, true, (47349/500000)⟩⟩, ⟨.polynomial 85, [89, 8, 79], ⟨24, true, (75737/250000)⟩⟩, ⟨.polynomial 86, [88, 1, 73], ⟨37, true, (140349/500000)⟩⟩, ⟨.polynomial 87, [87, 2, 68], ⟨56, true, (140349/500000)⟩⟩]
def state15 : List Endpoint := [⟨56, true, (140349/500000)⟩, ⟨37, true, (140349/500000)⟩, ⟨24, true, (75737/250000)⟩, ⟨67, true, (47349/500000)⟩, ⟨279, true, (186973/1000000)⟩, ⟨357, true, (80991/500000)⟩, ⟨147, true, (114147/1000000)⟩, ⟨378, true, (44073/250000)⟩] ++ kept15
theorem checked15 : replayWithCorners facts clauses kept15 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.polynomial 47, [85, 21, 76], ⟨123, true, (176207/500000)⟩⟩, ⟨.polynomial 50, [57, 5, 42], ⟨247, false, (20939/40000)⟩⟩, ⟨.polynomial 53, [81, 24, 12], ⟨278, true, (307399/1000000)⟩⟩, ⟨.polynomial 55, [11, 10, 71], ⟨138, true, (401517/1000000)⟩⟩, ⟨.polynomial 88, [10, 49, 41], ⟨146, true, (182579/500000)⟩⟩, ⟨.polynomial 56, [42, 73, 15], ⟨168, true, (82819/250000)⟩⟩, ⟨.polynomial 57, [7, 69], ⟨78, true, (125399/1000000)⟩⟩, ⟨.polynomial 59, [91, 5], ⟨234, true, (68117/500000)⟩⟩]
def state16 : List Endpoint := [⟨234, true, (68117/500000)⟩, ⟨78, true, (125399/1000000)⟩, ⟨168, true, (82819/250000)⟩, ⟨146, true, (182579/500000)⟩, ⟨138, true, (401517/1000000)⟩, ⟨278, true, (307399/1000000)⟩, ⟨247, false, (20939/40000)⟩, ⟨123, true, (176207/500000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.polynomial 89, [31, 51], ⟨589, true, (65363/500000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 4,8, true⟩, [76, 89, 97, 45, 25, 24, 82], ⟨478, true, (101091/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [76, 32, 96, 102, 99, 38, 0], ⟨467, true, (33283/250000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [76, 59, 11, 101, 98, 29, 81], ⟨169, true, (50243/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [77, 17, 100, 13, 99, 30, 82], ⟨179, true, (2387/25000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,8, true⟩, [77, 89, 53, 103, 29, 91, 27], ⟨468, true, (102391/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 6,8, false⟩, [76, 20, 53, 103, 100, 0, 8], ⟨678, true, (124433/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,9, false⟩, [74, 91, 36, 100, 19, 89, 2], ⟨679, true, (106657/1000000)⟩⟩]
def state17 : List Endpoint := [⟨679, true, (106657/1000000)⟩, ⟨678, true, (124433/1000000)⟩, ⟨468, true, (102391/1000000)⟩, ⟨179, true, (2387/25000)⟩, ⟨169, true, (50243/500000)⟩, ⟨467, true, (33283/250000)⟩, ⟨478, true, (101091/1000000)⟩, ⟨589, true, (65363/500000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def steps18 : List Step := [⟨.barycentric ⟨(2,4,5), 6, 1,8, false⟩, [74, 58, 97, 98, 69, 30, 87], ⟨168, false, (35277/62500)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 2,8, false⟩, [74, 12, 38, 99, 32, 50], ⟨268, true, (97949/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [75, 13, 39, 100, 101, 96, 14], ⟨368, true, (62883/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,8, false⟩, [76, 25, 57, 47, 102, 97, 15], ⟨378, true, (204511/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 2,9, true⟩, [18, 9, 99, 102, 54, 24], ⟨269, true, (39599/250000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 4,1, true⟩, [77, 45, 0, 103, 78, 34], ⟨146, false, (76729/125000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 8,9, true⟩, [78, 46, 1, 104, 74, 42], ⟨689, false, (605123/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 7, 4,9, false⟩, [76, 91, 20, 61, 57, 36, 43], ⟨479, true, (169561/1000000)⟩⟩]
def state18 : List Endpoint := [⟨479, true, (169561/1000000)⟩, ⟨689, false, (605123/1000000)⟩, ⟨146, false, (76729/125000)⟩, ⟨269, true, (39599/250000)⟩, ⟨378, true, (204511/1000000)⟩, ⟨368, true, (62883/500000)⟩, ⟨268, true, (97949/1000000)⟩, ⟨168, false, (35277/62500)⟩] ++ state17
theorem checked18 : replayWithCorners facts clauses state17 steps18 = some state18 := by
  decide +kernel

def kept19 : List Endpoint := [⟨479, true, (169561/1000000)⟩, ⟨689, false, (605123/1000000)⟩, ⟨146, false, (76729/125000)⟩, ⟨378, true, (204511/1000000)⟩, ⟨368, true, (62883/500000)⟩, ⟨268, true, (97949/1000000)⟩, ⟨168, false, (35277/62500)⟩, ⟨679, true, (106657/1000000)⟩, ⟨678, true, (124433/1000000)⟩, ⟨468, true, (102391/1000000)⟩, ⟨179, true, (2387/25000)⟩, ⟨169, true, (50243/500000)⟩, ⟨467, true, (33283/250000)⟩, ⟨589, true, (65363/500000)⟩, ⟨234, true, (68117/500000)⟩, ⟨78, true, (125399/1000000)⟩, ⟨168, true, (82819/250000)⟩, ⟨123, true, (176207/500000)⟩, ⟨24, true, (75737/250000)⟩, ⟨279, true, (186973/1000000)⟩, ⟨147, true, (114147/1000000)⟩, ⟨137, true, (5289/40000)⟩, ⟨369, true, (52407/500000)⟩, ⟨789, true, (31763/250000)⟩, ⟨148, true, (119983/1000000)⟩, ⟨248, true, (112831/1000000)⟩, ⟨189, true, (13831/125000)⟩, ⟨129, true, (102237/1000000)⟩, ⟨569, true, (324849/1000000)⟩, ⟨278, false, (528667/1000000)⟩, ⟨18, true, (374837/1000000)⟩, ⟨13, true, (318259/1000000)⟩, ⟨289, true, (352301/500000)⟩, ⟨128, true, (720361/1000000)⟩, ⟨58, true, (389627/1000000)⟩, ⟨17, true, (39299/250000)⟩, ⟨235, true, (355501/1000000)⟩, ⟨356, true, (169501/1000000)⟩, ⟨389, false, (69/100)⟩, ⟨138, false, (69/100)⟩, ⟨358, false, (6705741197/13750000000)⟩, ⟨289, false, (35053/40000)⟩, ⟨128, false, (369080190727/440000000000)⟩, ⟨259, false, (93721/125000)⟩, ⟨125, false, (412758834831/500000000000)⟩, ⟨249, false, (35053/40000)⟩, ⟨124, false, (17513131939/20000000000)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (82096690649/125000000000)⟩, ⟨18, false, (375969/500000)⟩, ⟨15, false, (328387491267/500000000000)⟩, ⟨14, false, (375969/500000)⟩, ⟨38, false, (622580463591/1100000000000)⟩, ⟨13, false, (328387491267/500000000000)⟩, ⟨35, false, (873443/1000000)⟩, ⟨28, false, (118068114733/220000000000)⟩, ⟨25, false, (34006983627/50000000000)⟩, ⟨178, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (119078643639/500000000000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (125758143351/250000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (279/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked19 : references state18 [0, 1, 2, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 16, 17, 18, 23, 26, 28, 30, 32, 33, 36, 38, 39, 41, 43, 47, 51, 54, 55, 56, 57, 59, 63, 70, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 106, 107, 108, 109, 110, 111, 112, 113, 114, 116, 117, 118] = some kept19 := by decide +kernel

def steps19 : List Step := [⟨.barycentric ⟨(2,8,7), 6, 0,1, true⟩, [29, 8, 5, 68, 80, 35, 30], ⟨16, true, (154473/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,7), 6, 2,9, true⟩, [30, 9, 6, 69, 20, 33], ⟨269, true, (15859/100000)⟩⟩, ⟨.barycentric ⟨(3,8,9), 7, 0,1, true⟩, [40, 25, 65, 5, 33, 32, 77], ⟨17, true, (10779/62500)⟩⟩, ⟨.barycentric ⟨(3,8,9), 7, 2,1, true⟩, [41, 26, 66, 6, 20, 36, 30], ⟨127, true, (46323/200000)⟩⟩, ⟨.barycentric ⟨(3,8,9), 7, 1,6, false⟩, [42, 27, 67, 7, 69, 20, 15], ⟨167, true, (63667/500000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 0,2, false⟩, [7, 0, 17, 25, 23, 85, 84], ⟨27, true, (136551/1000000)⟩⟩, ⟨.barycentric ⟨(1,6,8), 7, 5,9, false⟩, [12, 14, 63, 1, 65, 34, 19], ⟨579, true, (2183/15625)⟩⟩, ⟨.polynomial 61, [75, 2], ⟨124, true, (45449/62500)⟩⟩]
def state19 : List Endpoint := [⟨124, true, (45449/62500)⟩, ⟨579, true, (2183/15625)⟩, ⟨27, true, (136551/1000000)⟩, ⟨167, true, (63667/500000)⟩, ⟨127, true, (46323/200000)⟩, ⟨17, true, (10779/62500)⟩, ⟨269, true, (15859/100000)⟩, ⟨16, true, (154473/1000000)⟩] ++ kept19
theorem checked19 : replayWithCorners facts clauses kept19 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.polynomial 62, [76, 15], ⟨249, true, (706507/1000000)⟩⟩, ⟨.polynomial 63, [77, 4], ⟨128, true, (45449/62500)⟩⟩, ⟨.polynomial 64, [78, 17], ⟨289, true, (706507/1000000)⟩⟩, ⟨.polynomial 90, [90, 85, 16], ⟨28, true, (283949/1000000)⟩⟩, ⟨.polynomial 65, [90, 11, 77], ⟨13, true, (340473/1000000)⟩⟩, ⟨.polynomial 66, [91, 87, 17], ⟨38, true, (155883/500000)⟩⟩, ⟨.polynomial 67, [11, 29, 71], ⟨18, true, (390863/1000000)⟩⟩, ⟨.polynomial 68, [88, 13, 37], ⟨239, true, (89101/250000)⟩⟩]
def state20 : List Endpoint := [⟨239, true, (89101/250000)⟩, ⟨18, true, (390863/1000000)⟩, ⟨38, true, (155883/500000)⟩, ⟨13, true, (340473/1000000)⟩, ⟨28, true, (283949/1000000)⟩, ⟨289, true, (706507/1000000)⟩, ⟨128, true, (45449/62500)⟩, ⟨249, true, (706507/1000000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.polynomial 69, [86, 84, 28], ⟨247, true, (79783/250000)⟩⟩, ⟨.polynomial 70, [62, 36, 17], ⟨247, false, (519791/1000000)⟩⟩, ⟨.polynomial 1, [60, 14, 75], ⟨278, false, (128551/250000)⟩⟩, ⟨.polynomial 71, [87, 24, 27], ⟨278, true, (157691/500000)⟩⟩, ⟨.polynomial 72, [41, 23, 77], ⟨138, true, (53717/125000)⟩⟩, ⟨.polynomial 74, [33, 21, 28], ⟨469, true, (8187/20000)⟩⟩, ⟨.polynomial 75, [80, 15, 29], ⟨569, true, (339369/1000000)⟩⟩, ⟨.polynomial 76, [15, 91, 93, 19, 5], ⟨126, true, (85773/500000)⟩⟩]
def state21 : List Endpoint := [⟨126, true, (85773/500000)⟩, ⟨569, true, (339369/1000000)⟩, ⟨469, true, (8187/20000)⟩, ⟨138, true, (53717/125000)⟩, ⟨278, true, (157691/500000)⟩, ⟨278, false, (128551/250000)⟩, ⟨247, false, (519791/1000000)⟩, ⟨247, true, (79783/250000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def steps22 : List Step := [⟨.polynomial 77, [94, 14, 49, 0, 70], ⟨268, true, (19867/200000)⟩⟩, ⟨.polynomial 78, [21, 0, 15, 93, 6], ⟨126, true, (176263/1000000)⟩⟩, ⟨.polynomial 91, [94, 15, 1, 45, 7], ⟨269, true, (1639/10000)⟩⟩, ⟨.polynomial 8, [52, 88, 18, 89, 74], ⟨489, true, (3451/31250)⟩⟩, ⟨.polynomial 79, [108, 54, 103, 18, 77], ⟨129, true, (103623/1000000)⟩⟩, ⟨.polynomial 10, [16, 88, 104, 95, 79], ⟨139, true, (119441/1000000)⟩⟩, ⟨.polynomial 11, [20, 89, 1, 90, 74], ⟨189, true, (13977/125000)⟩⟩, ⟨.polynomial 14, [17, 93, 65, 98, 71], ⟨48, true, (16719/125000)⟩⟩]
def state22 : List Endpoint := [⟨48, true, (16719/125000)⟩, ⟨189, true, (13977/125000)⟩, ⟨139, true, (119441/1000000)⟩, ⟨129, true, (103623/1000000)⟩, ⟨489, true, (3451/31250)⟩, ⟨269, true, (1639/10000)⟩, ⟨126, true, (176263/1000000)⟩, ⟨268, true, (19867/200000)⟩] ++ state21
theorem checked22 : replayWithCorners facts clauses state21 steps22 = some state22 := by
  decide +kernel

def kept23 : List Endpoint := [⟨48, true, (16719/125000)⟩, ⟨189, true, (13977/125000)⟩, ⟨139, true, (119441/1000000)⟩, ⟨129, true, (103623/1000000)⟩, ⟨489, true, (3451/31250)⟩, ⟨269, true, (1639/10000)⟩, ⟨126, true, (176263/1000000)⟩, ⟨268, true, (19867/200000)⟩, ⟨569, true, (339369/1000000)⟩, ⟨469, true, (8187/20000)⟩, ⟨138, true, (53717/125000)⟩, ⟨278, true, (157691/500000)⟩, ⟨278, false, (128551/250000)⟩, ⟨247, true, (79783/250000)⟩, ⟨239, true, (89101/250000)⟩, ⟨18, true, (390863/1000000)⟩, ⟨13, true, (340473/1000000)⟩, ⟨28, true, (283949/1000000)⟩, ⟨289, true, (706507/1000000)⟩, ⟨128, true, (45449/62500)⟩, ⟨249, true, (706507/1000000)⟩, ⟨124, true, (45449/62500)⟩, ⟨27, true, (136551/1000000)⟩, ⟨167, true, (63667/500000)⟩, ⟨127, true, (46323/200000)⟩, ⟨17, true, (10779/62500)⟩, ⟨16, true, (154473/1000000)⟩, ⟨689, false, (605123/1000000)⟩, ⟨378, true, (204511/1000000)⟩, ⟨368, true, (62883/500000)⟩, ⟨468, true, (102391/1000000)⟩, ⟨179, true, (2387/25000)⟩, ⟨467, true, (33283/250000)⟩, ⟨234, true, (68117/500000)⟩, ⟨148, true, (119983/1000000)⟩, ⟨58, true, (389627/1000000)⟩, ⟨235, true, (355501/1000000)⟩, ⟨356, true, (169501/1000000)⟩, ⟨389, false, (69/100)⟩, ⟨138, false, (69/100)⟩, ⟨358, false, (6705741197/13750000000)⟩, ⟨289, false, (35053/40000)⟩, ⟨128, false, (369080190727/440000000000)⟩, ⟨259, false, (93721/125000)⟩, ⟨125, false, (412758834831/500000000000)⟩, ⟨249, false, (35053/40000)⟩, ⟨124, false, (17513131939/20000000000)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (82096690649/125000000000)⟩, ⟨18, false, (375969/500000)⟩, ⟨15, false, (328387491267/500000000000)⟩, ⟨14, false, (375969/500000)⟩, ⟨38, false, (622580463591/1100000000000)⟩, ⟨13, false, (328387491267/500000000000)⟩, ⟨35, false, (873443/1000000)⟩, ⟨28, false, (118068114733/220000000000)⟩, ⟨25, false, (34006983627/50000000000)⟩, ⟨178, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (119078643639/500000000000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (125758143351/250000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (279/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked23 : references state22 [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 12, 13, 15, 16, 17, 19, 20, 21, 22, 23, 24, 26, 27, 28, 29, 31, 33, 35, 36, 41, 42, 44, 46, 56, 66, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113] = some kept23 := by decide +kernel

def steps23 : List Step := [⟨.polynomial 15, [71, 34, 19, 67, 39], ⟨248, true, (114183/1000000)⟩⟩, ⟨.polynomial 80, [68, 61, 11, 63, 41], ⟨148, true, (127363/1000000)⟩⟩, ⟨.polynomial 18, [22, 61, 5, 63, 45], ⟨149, true, (100487/1000000)⟩⟩, ⟨.polynomial 21, [34, 36, 66, 24, 5, 16, 48], ⟨137, true, (16939/125000)⟩⟩, ⟨.polynomial 23, [61, 24, 5, 17, 35, 3, 50], ⟨789, true, (32059/250000)⟩⟩, ⟨.polynomial 25, [35, 85, 79, 26, 5, 11, 47], ⟨46, true, (1501/12500)⟩⟩, ⟨.polynomial 32, [74, 16, 17, 71, 13, 2, 54], ⟨678, true, (25201/200000)⟩⟩, ⟨.polynomial 81, [8, 80, 25, 72, 10, 36, 49], ⟨369, true, (13283/125000)⟩⟩]
def state23 : List Endpoint := [⟨369, true, (13283/125000)⟩, ⟨678, true, (25201/200000)⟩, ⟨46, true, (1501/12500)⟩, ⟨789, true, (32059/250000)⟩, ⟨137, true, (16939/125000)⟩, ⟨149, true, (100487/1000000)⟩, ⟨148, true, (127363/1000000)⟩, ⟨248, true, (114183/1000000)⟩] ++ kept23
theorem checked23 : replayWithCorners facts clauses kept23 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.polynomial 82, [27, 71, 9, 80, 11, 36, 49], ⟨137, true, (68477/500000)⟩⟩, ⟨.polynomial 37, [8, 40, 13, 33, 29, 66, 50], ⟨147, true, (58303/500000)⟩⟩, ⟨.polynomial 38, [46, 67, 79, 20, 82, 70, 52], ⟨357, true, (166273/1000000)⟩⟩, ⟨.polynomial 39, [83, 12, 74, 30, 25, 68, 50], ⟨279, true, (191261/1000000)⟩⟩, ⟨.polynomial 84, [92, 5, 27, 80, 29, 35, 54], ⟨67, true, (100409/1000000)⟩⟩, ⟨.polynomial 85, [92, 7, 83], ⟨24, true, (1913/6250)⟩⟩, ⟨.polynomial 86, [92, 1, 78], ⟨37, true, (286409/1000000)⟩⟩, ⟨.polynomial 87, [91, 2, 73], ⟨56, true, (286409/1000000)⟩⟩]
def state24 : List Endpoint := [⟨56, true, (286409/1000000)⟩, ⟨37, true, (286409/1000000)⟩, ⟨24, true, (1913/6250)⟩, ⟨67, true, (100409/1000000)⟩, ⟨279, true, (191261/1000000)⟩, ⟨357, true, (166273/1000000)⟩, ⟨147, true, (58303/500000)⟩, ⟨137, true, (68477/500000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.polynomial 47, [89, 22, 81], ⟨123, true, (362263/1000000)⟩⟩, ⟨.polynomial 92, [63, 87, 23], ⟨146, false, (303197/500000)⟩⟩, ⟨.polynomial 53, [86, 25, 11], ⟨278, true, (15917/50000)⟩⟩, ⟨.polynomial 55, [10, 47, 76], ⟨138, true, (86893/200000)⟩⟩, ⟨.polynomial 88, [10, 52, 43], ⟨146, true, (23567/62500)⟩⟩, ⟨.polynomial 56, [44, 78, 14], ⟨168, true, (346339/1000000)⟩⟩, ⟨.polynomial 57, [7, 74], ⟨78, true, (127951/1000000)⟩⟩, ⟨.polynomial 89, [31, 50], ⟨589, true, (69313/500000)⟩⟩]
def state25 : List Endpoint := [⟨589, true, (69313/500000)⟩, ⟨78, true, (127951/1000000)⟩, ⟨168, true, (346339/1000000)⟩, ⟨146, true, (23567/62500)⟩, ⟨138, true, (86893/200000)⟩, ⟨278, true, (15917/50000)⟩, ⟨146, false, (303197/500000)⟩, ⟨123, true, (362263/1000000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def steps26 : List Step := [⟨.barycentric ⟨(0,2,5), 7, 4,8, true⟩, [80, 93, 100, 46, 24, 23, 86], ⟨478, true, (25367/250000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [80, 32, 99, 104, 102, 38, 0], ⟨467, true, (133653/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [80, 63, 10, 104, 101, 28, 85], ⟨169, true, (10167/100000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [81, 16, 103, 12, 102, 29, 86], ⟨179, true, (19163/200000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,8, true⟩, [81, 93, 54, 106, 28, 95, 26], ⟨468, true, (25909/250000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 6,8, false⟩, [80, 19, 54, 106, 103, 0, 7], ⟨678, true, (31693/250000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,9, false⟩, [78, 95, 36, 103, 18, 93, 2], ⟨679, true, (6707/62500)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 2,8, false⟩, [77, 10, 37, 101, 30, 50], ⟨268, true, (20043/200000)⟩⟩]
def state26 : List Endpoint := [⟨268, true, (20043/200000)⟩, ⟨679, true, (6707/62500)⟩, ⟨678, true, (31693/250000)⟩, ⟨468, true, (25909/250000)⟩, ⟨179, true, (19163/200000)⟩, ⟨169, true, (10167/100000)⟩, ⟨467, true, (133653/1000000)⟩, ⟨478, true, (25367/250000)⟩] ++ state25
theorem checked26 : replayWithCorners facts clauses state25 steps26 = some state26 := by
  decide +kernel

def steps27 : List Step := [⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [78, 11, 38, 102, 103, 99, 12], ⟨368, true, (25853/200000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 1,8, false⟩, [79, 12, 39, 103, 75, 31], ⟨168, false, (555247/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,8, false⟩, [80, 24, 58, 47, 105, 101, 14], ⟨378, true, (108723/500000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 8,9, true⟩, [80, 44, 40, 105, 76, 39], ⟨689, false, (598771/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 7, 2,4, true⟩, [78, 93, 17, 60, 82, 35], ⟨247, false, (252629/500000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 7, 4,9, false⟩, [79, 94, 18, 61, 57, 34, 41], ⟨479, true, (85211/500000)⟩⟩, ⟨.barycentric ⟨(2,8,7), 6, 0,1, true⟩, [50, 8, 6, 106, 118, 63, 53], ⟨16, true, (162359/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,7), 6, 2,9, true⟩, [51, 9, 7, 107, 27, 57], ⟨269, true, (33011/200000)⟩⟩]
def state27 : List Endpoint := [⟨269, true, (33011/200000)⟩, ⟨16, true, (162359/1000000)⟩, ⟨479, true, (85211/500000)⟩, ⟨247, false, (252629/500000)⟩, ⟨689, false, (598771/1000000)⟩, ⟨378, true, (108723/500000)⟩, ⟨168, false, (555247/1000000)⟩, ⟨368, true, (25853/200000)⟩] ++ state26
theorem checked27 : replayWithCorners facts clauses state26 steps27 = some state27 := by
  decide +kernel

def kept28 : List Endpoint := [⟨269, true, (33011/200000)⟩, ⟨16, true, (162359/1000000)⟩, ⟨479, true, (85211/500000)⟩, ⟨247, false, (252629/500000)⟩, ⟨689, false, (598771/1000000)⟩, ⟨378, true, (108723/500000)⟩, ⟨168, false, (555247/1000000)⟩, ⟨368, true, (25853/200000)⟩, ⟨268, true, (20043/200000)⟩, ⟨679, true, (6707/62500)⟩, ⟨678, true, (31693/250000)⟩, ⟨468, true, (25909/250000)⟩, ⟨179, true, (19163/200000)⟩, ⟨169, true, (10167/100000)⟩, ⟨467, true, (133653/1000000)⟩, ⟨589, true, (69313/500000)⟩, ⟨78, true, (127951/1000000)⟩, ⟨168, true, (346339/1000000)⟩, ⟨146, false, (303197/500000)⟩, ⟨123, true, (362263/1000000)⟩, ⟨24, true, (1913/6250)⟩, ⟨279, true, (191261/1000000)⟩, ⟨147, true, (58303/500000)⟩, ⟨137, true, (68477/500000)⟩, ⟨369, true, (13283/125000)⟩, ⟨789, true, (32059/250000)⟩, ⟨148, true, (127363/1000000)⟩, ⟨248, true, (114183/1000000)⟩, ⟨189, true, (13977/125000)⟩, ⟨129, true, (103623/1000000)⟩, ⟨569, true, (339369/1000000)⟩, ⟨18, true, (390863/1000000)⟩, ⟨13, true, (340473/1000000)⟩, ⟨128, true, (45449/62500)⟩, ⟨58, true, (389627/1000000)⟩, ⟨235, true, (355501/1000000)⟩, ⟨356, true, (169501/1000000)⟩, ⟨389, false, (69/100)⟩, ⟨138, false, (69/100)⟩, ⟨358, false, (6705741197/13750000000)⟩, ⟨289, false, (35053/40000)⟩, ⟨128, false, (369080190727/440000000000)⟩, ⟨259, false, (93721/125000)⟩, ⟨125, false, (412758834831/500000000000)⟩, ⟨249, false, (35053/40000)⟩, ⟨124, false, (17513131939/20000000000)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (82096690649/125000000000)⟩, ⟨18, false, (375969/500000)⟩, ⟨15, false, (328387491267/500000000000)⟩, ⟨38, false, (622580463591/1100000000000)⟩, ⟨35, false, (873443/1000000)⟩, ⟨28, false, (118068114733/220000000000)⟩, ⟨25, false, (34006983627/50000000000)⟩, ⟨178, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (119078643639/500000000000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (125758143351/250000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (279/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked28 : references state27 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 17, 18, 22, 23, 26, 28, 30, 31, 32, 35, 38, 39, 41, 43, 48, 55, 56, 59, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 92, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121] = some kept28 := by decide +kernel

def steps28 : List Step := [⟨.barycentric ⟨(3,8,9), 7, 0,1, true⟩, [37, 25, 60, 5, 32, 31, 72], ⟨17, true, (179139/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,9), 7, 2,1, true⟩, [38, 26, 61, 6, 20, 34, 30], ⟨127, true, (29467/125000)⟩⟩, ⟨.barycentric ⟨(3,8,9), 7, 1,6, false⟩, [39, 27, 62, 7, 64, 19, 15], ⟨167, true, (129877/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 0,2, false⟩, [21, 0, 17, 25, 23, 80, 79], ⟨27, true, (138637/1000000)⟩⟩, ⟨.barycentric ⟨(1,6,8), 7, 5,9, false⟩, [10, 14, 58, 1, 60, 34, 19], ⟨579, true, (144937/1000000)⟩⟩, ⟨.polynomial 61, [70, 2], ⟨124, true, (729727/1000000)⟩⟩, ⟨.polynomial 62, [71, 15], ⟨249, true, (353581/500000)⟩⟩, ⟨.polynomial 63, [72, 4], ⟨128, true, (729727/1000000)⟩⟩]
def state28 : List Endpoint := [⟨128, true, (729727/1000000)⟩, ⟨249, true, (353581/500000)⟩, ⟨124, true, (729727/1000000)⟩, ⟨579, true, (144937/1000000)⟩, ⟨27, true, (138637/1000000)⟩, ⟨167, true, (129877/1000000)⟩, ⟨127, true, (29467/125000)⟩, ⟨17, true, (179139/1000000)⟩] ++ kept28
theorem checked28 : replayWithCorners facts clauses kept28 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.polynomial 64, [73, 17], ⟨289, true, (353581/500000)⟩⟩, ⟨.polynomial 90, [85, 80, 17], ⟨28, true, (57243/200000)⟩⟩, ⟨.polynomial 65, [85, 11, 72], ⟨13, true, (348359/1000000)⟩⟩, ⟨.polynomial 66, [86, 82, 18], ⟨38, true, (63053/200000)⟩⟩, ⟨.polynomial 67, [11, 28, 66], ⟨18, true, (40009/100000)⟩⟩, ⟨.polynomial 68, [83, 13, 37], ⟨239, true, (364319/1000000)⟩⟩, ⟨.polynomial 69, [81, 79, 28], ⟨247, true, (319653/1000000)⟩⟩, ⟨.polynomial 1, [56, 13, 69], ⟨278, false, (510083/1000000)⟩⟩]
def state29 : List Endpoint := [⟨278, false, (510083/1000000)⟩, ⟨247, true, (319653/1000000)⟩, ⟨239, true, (364319/1000000)⟩, ⟨18, true, (40009/100000)⟩, ⟨38, true, (63053/200000)⟩, ⟨13, true, (348359/1000000)⟩, ⟨28, true, (57243/200000)⟩, ⟨289, true, (353581/500000)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.polynomial 71, [81, 24, 26], ⟨278, true, (319987/1000000)⟩⟩, ⟨.polynomial 72, [40, 22, 71], ⟨138, true, (2237/5000)⟩⟩, ⟨.polynomial 74, [32, 20, 27], ⟨469, true, (411387/1000000)⟩⟩, ⟨.polynomial 75, [74, 14, 28], ⟨569, true, (345249/1000000)⟩⟩, ⟨.polynomial 76, [14, 85, 87, 18, 23], ⟨126, true, (177707/1000000)⟩⟩, ⟨.polynomial 77, [88, 13, 48, 0, 66], ⟨268, true, (100673/1000000)⟩⟩, ⟨.polynomial 78, [20, 0, 14, 87, 6], ⟨126, true, (44893/250000)⟩⟩, ⟨.polynomial 91, [88, 14, 1, 44, 7], ⟨269, true, (4167/25000)⟩⟩]
def state30 : List Endpoint := [⟨269, true, (4167/25000)⟩, ⟨126, true, (44893/250000)⟩, ⟨268, true, (100673/1000000)⟩, ⟨126, true, (177707/1000000)⟩, ⟨569, true, (345249/1000000)⟩, ⟨469, true, (411387/1000000)⟩, ⟨138, true, (2237/5000)⟩, ⟨278, true, (319987/1000000)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

def steps31 : List Step := [⟨.polynomial 8, [51, 82, 17, 83, 70], ⟨489, true, (110703/1000000)⟩⟩, ⟨.polynomial 79, [102, 53, 97, 17, 73], ⟨129, true, (52041/500000)⟩⟩, ⟨.polynomial 10, [15, 82, 98, 89, 75], ⟨139, true, (120557/1000000)⟩⟩, ⟨.polynomial 11, [19, 83, 1, 84, 70], ⟨189, true, (22447/200000)⟩⟩, ⟨.polynomial 14, [16, 87, 62, 92, 67], ⟨48, true, (134419/1000000)⟩⟩, ⟨.polynomial 15, [97, 55, 21, 93, 67], ⟨248, true, (361/3125)⟩⟩, ⟨.polynomial 80, [94, 87, 12, 89, 69], ⟨148, true, (32683/250000)⟩⟩, ⟨.polynomial 18, [24, 87, 5, 89, 73], ⟨149, true, (161/1600)⟩⟩]
def state31 : List Endpoint := [⟨149, true, (161/1600)⟩, ⟨148, true, (32683/250000)⟩, ⟨248, true, (361/3125)⟩, ⟨48, true, (134419/1000000)⟩, ⟨189, true, (22447/200000)⟩, ⟨139, true, (120557/1000000)⟩, ⟨129, true, (52041/500000)⟩, ⟨489, true, (110703/1000000)⟩] ++ state30
theorem checked31 : replayWithCorners facts clauses state30 steps31 = some state31 := by
  decide +kernel

def steps32 : List Step := [⟨.polynomial 23, [86, 25, 4, 17, 44, 2, 77], ⟨789, true, (25743/200000)⟩⟩, ⟨.polynomial 25, [44, 110, 104, 27, 4, 10, 74], ⟨46, true, (121171/1000000)⟩⟩, ⟨.polynomial 32, [99, 16, 17, 96, 12, 57, 81], ⟨678, true, (25931/200000)⟩⟩, ⟨.polynomial 81, [7, 105, 26, 97, 9, 42, 76], ⟨369, true, (53443/500000)⟩⟩, ⟨.polynomial 82, [28, 96, 8, 105, 10, 41, 76], ⟨137, true, (139001/1000000)⟩⟩, ⟨.polynomial 37, [7, 49, 12, 35, 30, 91, 77], ⟨147, true, (117457/1000000)⟩⟩, ⟨.polynomial 38, [73, 92, 104, 20, 107, 95, 79], ⟨357, true, (168231/1000000)⟩⟩, ⟨.polynomial 39, [108, 11, 99, 31, 25, 93, 77], ⟨279, true, (4821/25000)⟩⟩]
def state32 : List Endpoint := [⟨279, true, (4821/25000)⟩, ⟨357, true, (168231/1000000)⟩, ⟨147, true, (117457/1000000)⟩, ⟨137, true, (139001/1000000)⟩, ⟨369, true, (53443/500000)⟩, ⟨678, true, (25931/200000)⟩, ⟨46, true, (121171/1000000)⟩, ⟨789, true, (25743/200000)⟩] ++ state31
theorem checked32 : replayWithCorners facts clauses state31 steps32 = some state32 := by
  decide +kernel

def kept33 : List Endpoint := [⟨279, true, (4821/25000)⟩, ⟨357, true, (168231/1000000)⟩, ⟨147, true, (117457/1000000)⟩, ⟨137, true, (139001/1000000)⟩, ⟨369, true, (53443/500000)⟩, ⟨678, true, (25931/200000)⟩, ⟨46, true, (121171/1000000)⟩, ⟨789, true, (25743/200000)⟩, ⟨149, true, (161/1600)⟩, ⟨148, true, (32683/250000)⟩, ⟨248, true, (361/3125)⟩, ⟨48, true, (134419/1000000)⟩, ⟨189, true, (22447/200000)⟩, ⟨139, true, (120557/1000000)⟩, ⟨129, true, (52041/500000)⟩, ⟨489, true, (110703/1000000)⟩, ⟨269, true, (4167/25000)⟩, ⟨126, true, (44893/250000)⟩, ⟨268, true, (100673/1000000)⟩, ⟨569, true, (345249/1000000)⟩, ⟨469, true, (411387/1000000)⟩, ⟨278, false, (510083/1000000)⟩, ⟨247, true, (319653/1000000)⟩, ⟨18, true, (40009/100000)⟩, ⟨13, true, (348359/1000000)⟩, ⟨28, true, (57243/200000)⟩, ⟨289, true, (353581/500000)⟩, ⟨128, true, (729727/1000000)⟩, ⟨249, true, (353581/500000)⟩, ⟨124, true, (729727/1000000)⟩, ⟨27, true, (138637/1000000)⟩, ⟨167, true, (129877/1000000)⟩, ⟨127, true, (29467/125000)⟩, ⟨17, true, (179139/1000000)⟩, ⟨479, true, (85211/500000)⟩, ⟨247, false, (252629/500000)⟩, ⟨689, false, (598771/1000000)⟩, ⟨378, true, (108723/500000)⟩, ⟨467, true, (133653/1000000)⟩, ⟨58, true, (389627/1000000)⟩, ⟨235, true, (355501/1000000)⟩, ⟨356, true, (169501/1000000)⟩, ⟨389, false, (69/100)⟩, ⟨138, false, (69/100)⟩, ⟨358, false, (6705741197/13750000000)⟩, ⟨289, false, (35053/40000)⟩, ⟨128, false, (369080190727/440000000000)⟩, ⟨259, false, (93721/125000)⟩, ⟨125, false, (412758834831/500000000000)⟩, ⟨249, false, (35053/40000)⟩, ⟨124, false, (17513131939/20000000000)⟩, ⟨123, false, (82096690649/125000000000)⟩, ⟨18, false, (375969/500000)⟩, ⟨15, false, (328387491267/500000000000)⟩, ⟨38, false, (622580463591/1100000000000)⟩, ⟨35, false, (873443/1000000)⟩, ⟨28, false, (118068114733/220000000000)⟩, ⟨25, false, (34006983627/50000000000)⟩, ⟨178, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (119078643639/500000000000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (125758143351/250000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (279/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked33 : references state32 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 20, 21, 24, 25, 27, 29, 30, 31, 32, 33, 34, 36, 37, 38, 39, 42, 43, 44, 45, 54, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118] = some kept33 := by decide +kernel

def steps33 : List Step := [⟨.polynomial 84, [81, 5, 23, 69, 25, 31, 46], ⟨67, true, (12881/125000)⟩⟩, ⟨.polynomial 85, [81, 7, 72], ⟨24, true, (307171/1000000)⟩⟩, ⟨.polynomial 86, [81, 1, 67], ⟨37, true, (36131/125000)⟩⟩, ⟨.polynomial 87, [80, 2, 62], ⟨56, true, (36131/125000)⟩⟩, ⟨.polynomial 47, [78, 21, 70], ⟨123, true, (91393/250000)⟩⟩, ⟨.polynomial 92, [55, 76, 22], ⟨146, false, (120617/200000)⟩⟩, ⟨.polynomial 53, [75, 24, 11], ⟨278, true, (5052/15625)⟩⟩, ⟨.polynomial 55, [10, 44, 65], ⟨138, true, (449447/1000000)⟩⟩]
def state33 : List Endpoint := [⟨138, true, (449447/1000000)⟩, ⟨278, true, (5052/15625)⟩, ⟨146, false, (120617/200000)⟩, ⟨123, true, (91393/250000)⟩, ⟨56, true, (36131/125000)⟩, ⟨37, true, (36131/125000)⟩, ⟨24, true, (307171/1000000)⟩, ⟨67, true, (12881/125000)⟩] ++ kept33
theorem checked33 : replayWithCorners facts clauses kept33 steps33 = some state33 := by
  decide +kernel

def steps34 : List Step := [⟨.polynomial 88, [10, 46, 39], ⟨146, true, (380987/1000000)⟩⟩, ⟨.polynomial 56, [40, 67, 14], ⟨168, true, (88133/250000)⟩⟩, ⟨.polynomial 57, [7, 64], ⟨78, true, (12913/100000)⟩⟩, ⟨.polynomial 59, [84, 46], ⟨234, true, (70601/500000)⟩⟩, ⟨.polynomial 89, [31, 48], ⟨589, true, (143171/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 4,8, true⟩, [70, 83, 90, 43, 24, 23, 76], ⟨478, true, (50871/500000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [70, 32, 89, 94, 92, 36, 0], ⟨467, true, (133791/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [70, 56, 11, 94, 91, 28, 75], ⟨169, true, (102119/1000000)⟩⟩]
def state34 : List Endpoint := [⟨169, true, (102119/1000000)⟩, ⟨467, true, (133791/1000000)⟩, ⟨478, true, (50871/500000)⟩, ⟨589, true, (143171/1000000)⟩, ⟨234, true, (70601/500000)⟩, ⟨78, true, (12913/100000)⟩, ⟨168, true, (88133/250000)⟩, ⟨146, true, (380987/1000000)⟩] ++ state33
theorem checked34 : replayWithCorners facts clauses state33 steps34 = some state34 := by
  decide +kernel

def steps35 : List Step := [⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [71, 17, 93, 13, 92, 29, 76], ⟨179, true, (47967/500000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,9, false⟩, [68, 83, 34, 91, 17, 81, 0], ⟨679, true, (3361/31250)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 2,8, false⟩, [68, 9, 35, 89, 28, 45], ⟨268, true, (101191/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [69, 10, 36, 90, 91, 87, 11], ⟨368, true, (16357/125000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 1,8, false⟩, [70, 11, 37, 91, 66, 29], ⟨168, false, (110181/200000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,8, false⟩, [71, 23, 53, 43, 93, 89, 13], ⟨378, true, (111559/500000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 8,9, true⟩, [71, 42, 38, 93, 67, 37], ⟨689, false, (595589/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 8,9, true⟩, [72, 57, 23, 45, 68, 38], ⟨789, false, (21217/62500)⟩⟩]
def state35 : List Endpoint := [⟨789, false, (21217/62500)⟩, ⟨689, false, (595589/1000000)⟩, ⟨378, true, (111559/500000)⟩, ⟨168, false, (110181/200000)⟩, ⟨368, true, (16357/125000)⟩, ⟨268, true, (101191/1000000)⟩, ⟨679, true, (3361/31250)⟩, ⟨179, true, (47967/500000)⟩] ++ state34
theorem checked35 : replayWithCorners facts clauses state34 steps35 = some state35 := by
  decide +kernel

def steps36 : List Step := [⟨.barycentric ⟨(2,8,1), 7, 2,4, true⟩, [70, 82, 17, 56, 74, 34], ⟨247, false, (500019/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 7, 4,1, false⟩, [71, 83, 18, 57, 54, 34], ⟨147, true, (23529/200000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 7, 4,9, false⟩, [72, 84, 19, 58, 54, 34, 41], ⟨479, true, (10669/62500)⟩⟩, ⟨.barycentric ⟨(2,8,7), 6, 0,1, true⟩, [48, 32, 8, 96, 108, 60, 50], ⟨16, true, (83039/500000)⟩⟩, ⟨.barycentric ⟨(2,8,7), 6, 2,9, true⟩, [49, 33, 9, 97, 28, 54], ⟨269, true, (167187/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,9), 7, 0,1, true⟩, [71, 36, 93, 7, 53, 52, 105], ⟨17, true, (7281/40000)⟩⟩, ⟨.barycentric ⟨(3,8,9), 7, 2,1, true⟩, [72, 37, 94, 8, 25, 57, 44], ⟨127, true, (237187/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,9), 7, 1,6, false⟩, [73, 38, 95, 9, 97, 21, 15], ⟨167, true, (130929/1000000)⟩⟩]
def state36 : List Endpoint := [⟨167, true, (130929/1000000)⟩, ⟨127, true, (237187/1000000)⟩, ⟨17, true, (7281/40000)⟩, ⟨269, true, (167187/1000000)⟩, ⟨16, true, (83039/500000)⟩, ⟨479, true, (10669/62500)⟩, ⟨147, true, (23529/200000)⟩, ⟨247, false, (500019/1000000)⟩] ++ state35
theorem checked36 : replayWithCorners facts clauses state35 steps36 = some state36 := by
  decide +kernel

def kept37 : List Endpoint := [⟨167, true, (130929/1000000)⟩, ⟨127, true, (237187/1000000)⟩, ⟨17, true, (7281/40000)⟩, ⟨269, true, (167187/1000000)⟩, ⟨16, true, (83039/500000)⟩, ⟨479, true, (10669/62500)⟩, ⟨147, true, (23529/200000)⟩, ⟨247, false, (500019/1000000)⟩, ⟨789, false, (21217/62500)⟩, ⟨689, false, (595589/1000000)⟩, ⟨378, true, (111559/500000)⟩, ⟨168, false, (110181/200000)⟩, ⟨368, true, (16357/125000)⟩, ⟨268, true, (101191/1000000)⟩, ⟨679, true, (3361/31250)⟩, ⟨179, true, (47967/500000)⟩, ⟨467, true, (133791/1000000)⟩, ⟨589, true, (143171/1000000)⟩, ⟨234, true, (70601/500000)⟩, ⟨78, true, (12913/100000)⟩, ⟨146, false, (120617/200000)⟩, ⟨24, true, (307171/1000000)⟩, ⟨137, true, (139001/1000000)⟩, ⟨369, true, (53443/500000)⟩, ⟨678, true, (25931/200000)⟩, ⟨789, true, (25743/200000)⟩, ⟨148, true, (32683/250000)⟩, ⟨248, true, (361/3125)⟩, ⟨189, true, (22447/200000)⟩, ⟨569, true, (345249/1000000)⟩, ⟨58, true, (389627/1000000)⟩, ⟨235, true, (355501/1000000)⟩, ⟨356, true, (169501/1000000)⟩, ⟨389, false, (69/100)⟩, ⟨138, false, (69/100)⟩, ⟨358, false, (6705741197/13750000000)⟩, ⟨289, false, (35053/40000)⟩, ⟨128, false, (369080190727/440000000000)⟩, ⟨259, false, (93721/125000)⟩, ⟨125, false, (412758834831/500000000000)⟩, ⟨249, false, (35053/40000)⟩, ⟨124, false, (17513131939/20000000000)⟩, ⟨123, false, (82096690649/125000000000)⟩, ⟨18, false, (375969/500000)⟩, ⟨15, false, (328387491267/500000000000)⟩, ⟨38, false, (622580463591/1100000000000)⟩, ⟨35, false, (873443/1000000)⟩, ⟨28, false, (118068114733/220000000000)⟩, ⟨25, false, (34006983627/50000000000)⟩, ⟨178, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (119078643639/500000000000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (125758143351/250000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (279/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked37 : references state36 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17, 19, 20, 21, 26, 30, 35, 36, 37, 39, 41, 42, 44, 51, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114] = some kept37 := by decide +kernel

def steps37 : List Step := [⟨.barycentric ⟨(4,1,6), 7, 0,2, false⟩, [20, 0, 16, 6, 21, 72, 71], ⟨27, true, (17437/125000)⟩⟩, ⟨.barycentric ⟨(1,6,8), 7, 5,9, false⟩, [12, 25, 50, 1, 52, 30, 18], ⟨579, true, (73753/500000)⟩⟩, ⟨.polynomial 61, [62, 2], ⟨124, true, (730779/1000000)⟩⟩, ⟨.polynomial 62, [63, 17], ⟨249, true, (353701/500000)⟩⟩, ⟨.polynomial 63, [64, 4], ⟨128, true, (730779/1000000)⟩⟩, ⟨.polynomial 64, [65, 19], ⟨289, true, (353701/500000)⟩⟩, ⟨.polynomial 90, [77, 72, 19], ⟨28, true, (287191/1000000)⟩⟩, ⟨.polynomial 65, [77, 11, 64], ⟨13, true, (176039/500000)⟩⟩]
def state37 : List Endpoint := [⟨13, true, (176039/500000)⟩, ⟨28, true, (287191/1000000)⟩, ⟨289, true, (353701/500000)⟩, ⟨128, true, (730779/1000000)⟩, ⟨249, true, (353701/500000)⟩, ⟨124, true, (730779/1000000)⟩, ⟨579, true, (73753/500000)⟩, ⟨27, true, (17437/125000)⟩] ++ kept37
theorem checked37 : replayWithCorners facts clauses kept37 steps37 = some state37 := by
  decide +kernel

def steps38 : List Step := [⟨.polynomial 66, [78, 74, 20], ⟨38, true, (39607/125000)⟩⟩, ⟨.polynomial 67, [11, 28, 58], ⟨18, true, (80831/200000)⟩⟩, ⟨.polynomial 68, [75, 13, 33], ⟨239, true, (367073/1000000)⟩⟩, ⟨.polynomial 69, [73, 71, 27], ⟨247, true, (319791/1000000)⟩⟩, ⟨.polynomial 1, [49, 13, 61], ⟨278, false, (63579/125000)⟩⟩, ⟨.polynomial 71, [73, 26, 37], ⟨278, true, (161923/500000)⟩⟩, ⟨.polynomial 72, [36, 24, 63], ⟨138, true, (455119/1000000)⟩⟩, ⟨.polynomial 73, [25, 70, 40], ⟨389, true, (444833/1000000)⟩⟩]
def state38 : List Endpoint := [⟨389, true, (444833/1000000)⟩, ⟨138, true, (455119/1000000)⟩, ⟨278, true, (161923/500000)⟩, ⟨278, false, (63579/125000)⟩, ⟨247, true, (319791/1000000)⟩, ⟨239, true, (367073/1000000)⟩, ⟨18, true, (80831/200000)⟩, ⟨38, true, (39607/125000)⟩] ++ state37
theorem checked38 : replayWithCorners facts clauses state37 steps38 = some state38 := by
  decide +kernel

def steps39 : List Step := [⟨.polynomial 75, [66, 14, 30], ⟨569, true, (174029/500000)⟩⟩, ⟨.polynomial 76, [14, 77, 79, 18, 24], ⟨126, true, (90017/500000)⟩⟩, ⟨.polynomial 77, [80, 13, 45, 0, 59], ⟨268, true, (101363/1000000)⟩⟩, ⟨.polynomial 78, [20, 0, 14, 79, 6], ⟨126, true, (90443/500000)⟩⟩, ⟨.polynomial 79, [92, 48, 87, 15, 63], ⟨129, true, (13033/125000)⟩⟩, ⟨.polynomial 10, [13, 72, 88, 79, 65], ⟨139, true, (30271/250000)⟩⟩, ⟨.polynomial 11, [17, 73, 1, 74, 61], ⟨189, true, (56203/500000)⟩⟩, ⟨.polynomial 14, [14, 77, 53, 82, 58], ⟨48, true, (67361/500000)⟩⟩]
def state39 : List Endpoint := [⟨48, true, (67361/500000)⟩, ⟨189, true, (56203/500000)⟩, ⟨139, true, (30271/250000)⟩, ⟨129, true, (13033/125000)⟩, ⟨126, true, (90443/500000)⟩, ⟨268, true, (101363/1000000)⟩, ⟨126, true, (90017/500000)⟩, ⟨569, true, (174029/500000)⟩] ++ state38
theorem checked39 : replayWithCorners facts clauses state38 steps39 = some state39 := by
  decide +kernel

def steps40 : List Step := [⟨.polynomial 15, [87, 50, 19, 83, 58], ⟨248, true, (29029/250000)⟩⟩, ⟨.polynomial 80, [84, 77, 10, 79, 60], ⟨148, true, (33051/250000)⟩⟩, ⟨.polynomial 93, [85, 43, 10, 80, 61], ⟨489, true, (112129/1000000)⟩⟩, ⟨.polynomial 18, [23, 78, 6, 80, 65], ⟨149, true, (100677/1000000)⟩⟩, ⟨.polynomial 23, [77, 24, 5, 16, 43, 3, 69], ⟨789, true, (64451/500000)⟩⟩, ⟨.polynomial 32, [89, 14, 15, 86, 10, 51, 71], ⟨678, true, (26351/200000)⟩⟩, ⟨.polynomial 81, [7, 95, 24, 87, 9, 42, 67], ⟨369, true, (107157/1000000)⟩⟩, ⟨.polynomial 82, [26, 86, 8, 95, 10, 41, 67], ⟨137, true, (139887/1000000)⟩⟩]
def state40 : List Endpoint := [⟨137, true, (139887/1000000)⟩, ⟨369, true, (107157/1000000)⟩, ⟨678, true, (26351/200000)⟩, ⟨789, true, (64451/500000)⟩, ⟨149, true, (100677/1000000)⟩, ⟨489, true, (112129/1000000)⟩, ⟨148, true, (33051/250000)⟩, ⟨248, true, (29029/250000)⟩] ++ state39
theorem checked40 : replayWithCorners facts clauses state39 steps40 = some state40 := by
  decide +kernel

def steps41 : List Step := [⟨.polynomial 37, [7, 47, 5, 33, 28, 81, 68], ⟨147, true, (118133/1000000)⟩⟩, ⟨.polynomial 94, [51, 82, 21, 18, 97, 7, 70], ⟨347, true, (233137/1000000)⟩⟩, ⟨.polynomial 38, [65, 83, 95, 19, 98, 86, 71], ⟨357, true, (169087/1000000)⟩⟩, ⟨.polynomial 39, [99, 12, 90, 30, 24, 84, 69], ⟨279, true, (96711/500000)⟩⟩, ⟨.polynomial 84, [108, 6, 26, 96, 29, 36, 73], ⟨67, true, (104243/1000000)⟩⟩, ⟨.polynomial 86, [107, 0, 93], ⟨37, true, (290243/1000000)⟩⟩, ⟨.polynomial 87, [106, 1, 88], ⟨56, true, (290243/1000000)⟩⟩, ⟨.polynomial 47, [104, 19, 96], ⟨123, true, (183443/500000)⟩⟩]
def state41 : List Endpoint := [⟨123, true, (183443/500000)⟩, ⟨56, true, (290243/1000000)⟩, ⟨37, true, (290243/1000000)⟩, ⟨67, true, (104243/1000000)⟩, ⟨279, true, (96711/500000)⟩, ⟨357, true, (169087/1000000)⟩, ⟨347, true, (233137/1000000)⟩, ⟨147, true, (118133/1000000)⟩] ++ state40
theorem checked41 : replayWithCorners facts clauses state40 steps41 = some state41 := by
  decide +kernel

def steps42 : List Step := [⟨.polynomial 53, [100, 21, 10], ⟨278, true, (163059/500000)⟩⟩, ⟨.polynomial 55, [9, 51, 90], ⟨138, true, (91201/200000)⟩⟩, ⟨.polynomial 88, [9, 58, 42], ⟨146, true, (382853/1000000)⟩⟩, ⟨.polynomial 56, [43, 92, 13], ⟨168, true, (88921/250000)⟩⟩, ⟨.polynomial 57, [6, 89], ⟨78, true, (129663/1000000)⟩⟩, ⟨.polynomial 59, [109, 52], ⟨234, true, (142631/1000000)⟩⟩, ⟨.polynomial 89, [29, 55], ⟨589, true, (145419/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 4,8, true⟩, [95, 108, 115, 46, 23, 22, 101], ⟨478, true, (20373/200000)⟩⟩]
def state42 : List Endpoint := [⟨478, true, (20373/200000)⟩, ⟨589, true, (145419/1000000)⟩, ⟨234, true, (142631/1000000)⟩, ⟨78, true, (129663/1000000)⟩, ⟨168, true, (88921/250000)⟩, ⟨146, true, (382853/1000000)⟩, ⟨138, true, (91201/200000)⟩, ⟨278, true, (163059/500000)⟩] ++ state41
theorem checked42 : replayWithCorners facts clauses state41 steps42 = some state42 := by
  decide +kernel

def kept43 : List Endpoint := [⟨478, true, (20373/200000)⟩, ⟨589, true, (145419/1000000)⟩, ⟨234, true, (142631/1000000)⟩, ⟨78, true, (129663/1000000)⟩, ⟨168, true, (88921/250000)⟩, ⟨146, true, (382853/1000000)⟩, ⟨138, true, (91201/200000)⟩, ⟨278, true, (163059/500000)⟩, ⟨123, true, (183443/500000)⟩, ⟨56, true, (290243/1000000)⟩, ⟨37, true, (290243/1000000)⟩, ⟨279, true, (96711/500000)⟩, ⟨357, true, (169087/1000000)⟩, ⟨347, true, (233137/1000000)⟩, ⟨147, true, (118133/1000000)⟩, ⟨137, true, (139887/1000000)⟩, ⟨369, true, (107157/1000000)⟩, ⟨678, true, (26351/200000)⟩, ⟨789, true, (64451/500000)⟩, ⟨149, true, (100677/1000000)⟩, ⟨489, true, (112129/1000000)⟩, ⟨148, true, (33051/250000)⟩, ⟨248, true, (29029/250000)⟩, ⟨189, true, (56203/500000)⟩, ⟨139, true, (30271/250000)⟩, ⟨129, true, (13033/125000)⟩, ⟨126, true, (90443/500000)⟩, ⟨268, true, (101363/1000000)⟩, ⟨569, true, (174029/500000)⟩, ⟨278, false, (63579/125000)⟩, ⟨247, true, (319791/1000000)⟩, ⟨18, true, (80831/200000)⟩, ⟨13, true, (176039/500000)⟩, ⟨289, true, (353701/500000)⟩, ⟨128, true, (730779/1000000)⟩, ⟨249, true, (353701/500000)⟩, ⟨124, true, (730779/1000000)⟩, ⟨127, true, (237187/1000000)⟩, ⟨17, true, (7281/40000)⟩, ⟨479, true, (10669/62500)⟩, ⟨247, false, (500019/1000000)⟩, ⟨789, false, (21217/62500)⟩, ⟨235, true, (355501/1000000)⟩, ⟨356, true, (169501/1000000)⟩, ⟨389, false, (69/100)⟩, ⟨138, false, (69/100)⟩, ⟨358, false, (6705741197/13750000000)⟩, ⟨289, false, (35053/40000)⟩, ⟨128, false, (369080190727/440000000000)⟩, ⟨259, false, (93721/125000)⟩, ⟨125, false, (412758834831/500000000000)⟩, ⟨249, false, (35053/40000)⟩, ⟨124, false, (17513131939/20000000000)⟩, ⟨123, false, (82096690649/125000000000)⟩, ⟨18, false, (375969/500000)⟩, ⟨15, false, (328387491267/500000000000)⟩, ⟨38, false, (622580463591/1100000000000)⟩, ⟨35, false, (873443/1000000)⟩, ⟨28, false, (118068114733/220000000000)⟩, ⟨178, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (119078643639/500000000000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (125758143351/250000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (279/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked43 : references state42 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 25, 26, 27, 28, 29, 31, 35, 36, 38, 40, 42, 43, 44, 45, 49, 50, 53, 55, 56, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121] = some kept43 := by decide +kernel

def steps43 : List Step := [⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [58, 27, 76, 81, 79, 30, 0], ⟨467, true, (33459/250000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [58, 44, 10, 81, 78, 25, 62], ⟨169, true, (25583/250000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [59, 14, 80, 12, 79, 26, 63], ⟨179, true, (9599/100000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,9, false⟩, [56, 70, 29, 78, 14, 68, 0], ⟨679, true, (107643/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 2,8, false⟩, [56, 9, 30, 76, 26, 38], ⟨268, true, (101599/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [57, 10, 31, 77, 78, 74, 11], ⟨368, true, (131553/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 1,8, false⟩, [58, 11, 32, 78, 54, 27], ⟨168, false, (274573/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,8, false⟩, [59, 21, 44, 37, 80, 76, 13], ⟨378, true, (225569/1000000)⟩⟩]
def state43 : List Endpoint := [⟨378, true, (225569/1000000)⟩, ⟨168, false, (274573/500000)⟩, ⟨368, true, (131553/1000000)⟩, ⟨268, true, (101599/1000000)⟩, ⟨679, true, (107643/1000000)⟩, ⟨179, true, (9599/100000)⟩, ⟨169, true, (25583/250000)⟩, ⟨467, true, (33459/250000)⟩] ++ kept43
theorem checked43 : replayWithCorners facts clauses kept43 steps43 = some state43 := by
  decide +kernel

def steps44 : List Step := [⟨.barycentric ⟨(2,4,7), 6, 8,9, true⟩, [48, 7, 78, 80, 55, 28, 49], ⟨689, false, (592629/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 8,9, true⟩, [60, 48, 20, 39, 56, 29], ⟨789, false, (338363/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 7, 2,4, true⟩, [58, 69, 17, 47, 62, 32], ⟨247, false, (62267/125000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 7, 4,1, false⟩, [59, 70, 18, 48, 47, 32], ⟨147, true, (29601/250000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 7, 4,9, false⟩, [60, 71, 19, 49, 47, 31, 32], ⟨479, true, (85591/500000)⟩⟩, ⟨.barycentric ⟨(2,8,7), 6, 0,1, true⟩, [42, 30, 8, 83, 95, 51, 44], ⟨16, true, (6707/40000)⟩⟩, ⟨.barycentric ⟨(2,8,7), 6, 2,1, true⟩, [43, 31, 9, 84, 51, 48], ⟨126, true, (45249/250000)⟩⟩, ⟨.barycentric ⟨(2,8,7), 6, 2,9, true⟩, [44, 32, 10, 85, 26, 48], ⟨269, true, (167979/1000000)⟩⟩]
def state44 : List Endpoint := [⟨269, true, (167979/1000000)⟩, ⟨126, true, (45249/250000)⟩, ⟨16, true, (6707/40000)⟩, ⟨479, true, (85591/500000)⟩, ⟨147, true, (29601/250000)⟩, ⟨247, false, (62267/125000)⟩, ⟨789, false, (338363/1000000)⟩, ⟨689, false, (592629/1000000)⟩] ++ state43
theorem checked44 : replayWithCorners facts clauses state43 steps44 = some state44 := by
  decide +kernel

def steps45 : List Step := [⟨.barycentric ⟨(3,8,9), 7, 0,1, true⟩, [60, 34, 81, 8, 48, 47, 93], ⟨17, true, (183337/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,9), 7, 2,1, true⟩, [61, 35, 82, 9, 25, 51, 42], ⟨127, true, (29721/125000)⟩⟩, ⟨.barycentric ⟨(3,8,9), 7, 1,6, false⟩, [62, 36, 83, 10, 85, 22, 16], ⟨167, true, (26291/200000)⟩⟩, ⟨.barycentric ⟨(1,6,8), 7, 5,9, false⟩, [12, 36, 78, 0, 80, 47, 20], ⟨579, true, (148743/1000000)⟩⟩, ⟨.polynomial 61, [90, 1], ⟨124, true, (146261/200000)⟩⟩, ⟨.polynomial 62, [91, 17], ⟨249, true, (707493/1000000)⟩⟩, ⟨.polynomial 63, [92, 3], ⟨128, true, (146261/200000)⟩⟩, ⟨.polynomial 64, [93, 19], ⟨289, true, (707493/1000000)⟩⟩]
def state45 : List Endpoint := [⟨289, true, (707493/1000000)⟩, ⟨128, true, (146261/200000)⟩, ⟨249, true, (707493/1000000)⟩, ⟨124, true, (146261/200000)⟩, ⟨579, true, (148743/1000000)⟩, ⟨167, true, (26291/200000)⟩, ⟨127, true, (29721/125000)⟩, ⟨17, true, (183337/1000000)⟩] ++ state44
theorem checked45 : replayWithCorners facts clauses state44 steps45 = some state45 := by
  decide +kernel

def kept46 : List Endpoint := [⟨289, true, (707493/1000000)⟩, ⟨128, true, (146261/200000)⟩, ⟨249, true, (707493/1000000)⟩, ⟨124, true, (146261/200000)⟩, ⟨579, true, (148743/1000000)⟩, ⟨167, true, (26291/200000)⟩, ⟨127, true, (29721/125000)⟩, ⟨17, true, (183337/1000000)⟩, ⟨269, true, (167979/1000000)⟩, ⟨126, true, (45249/250000)⟩, ⟨16, true, (6707/40000)⟩, ⟨479, true, (85591/500000)⟩, ⟨147, true, (29601/250000)⟩, ⟨247, false, (62267/125000)⟩, ⟨789, false, (338363/1000000)⟩, ⟨689, false, (592629/1000000)⟩, ⟨378, true, (225569/1000000)⟩, ⟨368, true, (131553/1000000)⟩, ⟨268, true, (101599/1000000)⟩, ⟨679, true, (107643/1000000)⟩, ⟨179, true, (9599/100000)⟩, ⟨467, true, (33459/250000)⟩, ⟨589, true, (145419/1000000)⟩, ⟨234, true, (142631/1000000)⟩, ⟨78, true, (129663/1000000)⟩, ⟨347, true, (233137/1000000)⟩, ⟨137, true, (139887/1000000)⟩, ⟨369, true, (107157/1000000)⟩, ⟨678, true, (26351/200000)⟩, ⟨789, true, (64451/500000)⟩, ⟨148, true, (33051/250000)⟩, ⟨248, true, (29029/250000)⟩, ⟨189, true, (56203/500000)⟩, ⟨235, true, (355501/1000000)⟩, ⟨356, true, (169501/1000000)⟩, ⟨389, false, (69/100)⟩, ⟨138, false, (69/100)⟩, ⟨358, false, (6705741197/13750000000)⟩, ⟨289, false, (35053/40000)⟩, ⟨128, false, (369080190727/440000000000)⟩, ⟨259, false, (93721/125000)⟩, ⟨125, false, (412758834831/500000000000)⟩, ⟨249, false, (35053/40000)⟩, ⟨124, false, (17513131939/20000000000)⟩, ⟨123, false, (82096690649/125000000000)⟩, ⟨18, false, (375969/500000)⟩, ⟨15, false, (328387491267/500000000000)⟩, ⟨38, false, (622580463591/1100000000000)⟩, ⟨35, false, (873443/1000000)⟩, ⟨178, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (119078643639/500000000000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (125758143351/250000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (279/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked46 : references state45 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 18, 19, 20, 21, 23, 25, 26, 27, 37, 39, 40, 41, 42, 45, 46, 47, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 104, 105, 106, 107] = some kept46 := by decide +kernel

def steps46 : List Step := [⟨.polynomial 90, [70, 66, 18], ⟨28, true, (287599/1000000)⟩⟩, ⟨.polynomial 65, [70, 11, 58], ⟨13, true, (14147/40000)⟩⟩, ⟨.polynomial 67, [9, 26, 51], ⟨18, true, (203/500)⟩⟩, ⟨.polynomial 68, [68, 11, 30], ⟨239, true, (46017/125000)⟩⟩, ⟨.polynomial 69, [66, 64, 25], ⟨247, true, (79959/250000)⟩⟩, ⟨.polynomial 1, [44, 11, 54], ⟨278, false, (508051/1000000)⟩⟩, ⟨.polynomial 71, [66, 24, 34], ⟨278, true, (163177/500000)⟩⟩, ⟨.polynomial 95, [32, 33, 19], ⟨134, true, (122857/250000)⟩⟩]
def state46 : List Endpoint := [⟨134, true, (122857/250000)⟩, ⟨278, true, (163177/500000)⟩, ⟨278, false, (508051/1000000)⟩, ⟨247, true, (79959/250000)⟩, ⟨239, true, (46017/125000)⟩, ⟨18, true, (203/500)⟩, ⟨13, true, (14147/40000)⟩, ⟨28, true, (287599/1000000)⟩] ++ kept46
theorem checked46 : replayWithCorners facts clauses kept46 steps46 = some state46 := by
  decide +kernel

def steps47 : List Step := [⟨.polynomial 72, [34, 24, 57], ⟨138, true, (57307/125000)⟩⟩, ⟨.polynomial 73, [25, 64, 38], ⟨389, true, (447471/1000000)⟩⟩, ⟨.polynomial 75, [60, 14, 29], ⟨569, true, (174693/500000)⟩⟩, ⟨.polynomial 77, [73, 12, 42, 20, 54], ⟨268, true, (101669/1000000)⟩⟩, ⟨.polynomial 78, [18, 0, 13, 72, 6], ⟨126, true, (22681/125000)⟩⟩, ⟨.polynomial 79, [84, 45, 80, 14, 58], ⟨129, true, (2087/20000)⟩⟩, ⟨.polynomial 10, [12, 65, 81, 72, 60], ⟨139, true, (12131/100000)⟩⟩, ⟨.polynomial 96, [18, 64, 21, 45, 54], ⟨147, true, (118553/1000000)⟩⟩]
def state47 : List Endpoint := [⟨147, true, (118553/1000000)⟩, ⟨139, true, (12131/100000)⟩, ⟨129, true, (2087/20000)⟩, ⟨126, true, (22681/125000)⟩, ⟨268, true, (101669/1000000)⟩, ⟨569, true, (174693/500000)⟩, ⟨389, true, (447471/1000000)⟩, ⟨138, true, (57307/125000)⟩] ++ state46
theorem checked47 : replayWithCorners facts clauses state46 steps47 = some state47 := by
  decide +kernel

def steps48 : List Step := [⟨.polynomial 11, [17, 67, 2, 68, 57], ⟨189, true, (11249/100000)⟩⟩, ⟨.polynomial 15, [80, 47, 18, 76, 53], ⟨248, true, (23277/200000)⟩⟩, ⟨.polynomial 80, [77, 70, 9, 72, 55], ⟨148, true, (3321/25000)⟩⟩, ⟨.polynomial 93, [78, 41, 9, 73, 56], ⟨489, true, (113061/1000000)⟩⟩, ⟨.polynomial 18, [22, 71, 6, 73, 60], ⟨149, true, (100699/1000000)⟩⟩, ⟨.polynomial 23, [70, 23, 4, 16, 41, 3, 64], ⟨789, true, (25797/200000)⟩⟩, ⟨.polynomial 31, [84, 48, 82, 14, 17, 79, 66], ⟨467, true, (33671/250000)⟩⟩, ⟨.polynomial 32, [83, 14, 16, 80, 11, 49, 67], ⟨678, true, (8299/62500)⟩⟩]
def state48 : List Endpoint := [⟨678, true, (8299/62500)⟩, ⟨467, true, (33671/250000)⟩, ⟨789, true, (25797/200000)⟩, ⟨149, true, (100699/1000000)⟩, ⟨489, true, (113061/1000000)⟩, ⟨148, true, (3321/25000)⟩, ⟨248, true, (23277/200000)⟩, ⟨189, true, (11249/100000)⟩] ++ state47
theorem checked48 : replayWithCorners facts clauses state47 steps48 = some state48 := by
  decide +kernel

def steps49 : List Step := [⟨.polynomial 81, [7, 89, 24, 81, 10, 41, 63], ⟨369, true, (107277/1000000)⟩⟩, ⟨.polynomial 82, [26, 80, 8, 89, 11, 41, 63], ⟨137, true, (140283/1000000)⟩⟩, ⟨.polynomial 94, [49, 75, 21, 17, 90, 7, 65], ⟨347, true, (234803/1000000)⟩⟩, ⟨.polynomial 38, [60, 76, 88, 18, 91, 79, 66], ⟨357, true, (169457/1000000)⟩⟩, ⟨.polynomial 39, [92, 11, 83, 29, 24, 77, 64], ⟨279, true, (19367/100000)⟩⟩, ⟨.polynomial 84, [100, 5, 26, 89, 28, 34, 68], ⟨67, true, (52403/500000)⟩⟩, ⟨.polynomial 86, [99, 0, 86], ⟨37, true, (145403/500000)⟩⟩, ⟨.polynomial 87, [99, 1, 81], ⟨56, true, (145403/500000)⟩⟩]
def state49 : List Endpoint := [⟨56, true, (145403/500000)⟩, ⟨37, true, (145403/500000)⟩, ⟨67, true, (52403/500000)⟩, ⟨279, true, (19367/100000)⟩, ⟨357, true, (169457/1000000)⟩, ⟨347, true, (234803/1000000)⟩, ⟨137, true, (140283/1000000)⟩, ⟨369, true, (107277/1000000)⟩] ++ state48
theorem checked49 : replayWithCorners facts clauses state48 steps49 = some state49 := by
  decide +kernel

def steps50 : List Step := [⟨.polynomial 47, [97, 19, 89], ⟨123, true, (45931/125000)⟩⟩, ⟨.polynomial 49, [95, 93, 10], ⟨247, true, (80171/250000)⟩⟩, ⟨.polynomial 53, [94, 22, 10], ⟨278, true, (327453/1000000)⟩⟩, ⟨.polynomial 55, [9, 51, 84], ⟨138, true, (114713/250000)⟩⟩, ⟨.polynomial 88, [20, 13, 41], ⟨146, true, (96173/250000)⟩⟩, ⟨.polynomial 56, [42, 86, 13], ⟨168, true, (357239/1000000)⟩⟩, ⟨.polynomial 57, [7, 85], ⟨78, true, (25983/200000)⟩⟩, ⟨.polynomial 59, [103, 52], ⟨234, true, (17893/125000)⟩⟩]
def state50 : List Endpoint := [⟨234, true, (17893/125000)⟩, ⟨78, true, (25983/200000)⟩, ⟨168, true, (357239/1000000)⟩, ⟨146, true, (96173/250000)⟩, ⟨138, true, (114713/250000)⟩, ⟨278, true, (327453/1000000)⟩, ⟨247, true, (80171/250000)⟩, ⟨123, true, (45931/125000)⟩] ++ state49
theorem checked50 : replayWithCorners facts clauses state49 steps50 = some state50 := by
  decide +kernel

def kept51 : List Endpoint := [⟨234, true, (17893/125000)⟩, ⟨78, true, (25983/200000)⟩, ⟨168, true, (357239/1000000)⟩, ⟨146, true, (96173/250000)⟩, ⟨138, true, (114713/250000)⟩, ⟨278, true, (327453/1000000)⟩, ⟨247, true, (80171/250000)⟩, ⟨123, true, (45931/125000)⟩, ⟨56, true, (145403/500000)⟩, ⟨37, true, (145403/500000)⟩, ⟨279, true, (19367/100000)⟩, ⟨357, true, (169457/1000000)⟩, ⟨347, true, (234803/1000000)⟩, ⟨137, true, (140283/1000000)⟩, ⟨369, true, (107277/1000000)⟩, ⟨678, true, (8299/62500)⟩, ⟨467, true, (33671/250000)⟩, ⟨789, true, (25797/200000)⟩, ⟨149, true, (100699/1000000)⟩, ⟨489, true, (113061/1000000)⟩, ⟨148, true, (3321/25000)⟩, ⟨248, true, (23277/200000)⟩, ⟨189, true, (11249/100000)⟩, ⟨147, true, (118553/1000000)⟩, ⟨139, true, (12131/100000)⟩, ⟨129, true, (2087/20000)⟩, ⟨126, true, (22681/125000)⟩, ⟨569, true, (174693/500000)⟩, ⟨278, false, (508051/1000000)⟩, ⟨18, true, (203/500)⟩, ⟨13, true, (14147/40000)⟩, ⟨289, true, (707493/1000000)⟩, ⟨128, true, (146261/200000)⟩, ⟨249, true, (707493/1000000)⟩, ⟨124, true, (146261/200000)⟩, ⟨127, true, (29721/125000)⟩, ⟨17, true, (183337/1000000)⟩, ⟨479, true, (85591/500000)⟩, ⟨247, false, (62267/125000)⟩, ⟨789, false, (338363/1000000)⟩, ⟨689, false, (592629/1000000)⟩, ⟨235, true, (355501/1000000)⟩, ⟨356, true, (169501/1000000)⟩, ⟨389, false, (69/100)⟩, ⟨138, false, (69/100)⟩, ⟨358, false, (6705741197/13750000000)⟩, ⟨289, false, (35053/40000)⟩, ⟨128, false, (369080190727/440000000000)⟩, ⟨125, false, (412758834831/500000000000)⟩, ⟨249, false, (35053/40000)⟩, ⟨124, false, (17513131939/20000000000)⟩, ⟨123, false, (82096690649/125000000000)⟩, ⟨18, false, (375969/500000)⟩, ⟨15, false, (328387491267/500000000000)⟩, ⟨38, false, (622580463591/1100000000000)⟩, ⟨35, false, (873443/1000000)⟩, ⟨178, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (119078643639/500000000000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (125758143351/250000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (279/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked51 : references state50 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 29, 34, 37, 38, 40, 41, 42, 43, 46, 47, 51, 53, 54, 55, 73, 74, 75, 76, 77, 78, 79, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112] = some kept51 := by decide +kernel

def steps51 : List Step := [⟨.polynomial 89, [27, 40], ⟨589, true, (18373/125000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [56, 43, 9, 76, 74, 25, 59], ⟨169, true, (4097/40000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [57, 13, 76, 11, 75, 26, 60], ⟨179, true, (48007/500000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,9, false⟩, [54, 66, 29, 74, 13, 64, 0], ⟨679, true, (107681/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 2,8, false⟩, [54, 7, 30, 72, 25, 36], ⟨268, true, (20357/200000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [55, 8, 31, 73, 74, 70, 9], ⟨368, true, (26371/200000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 1,8, false⟩, [56, 9, 32, 74, 53, 26], ⟨168, false, (548391/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,8, false⟩, [57, 30, 42, 13, 76, 72, 11], ⟨378, true, (113491/500000)⟩⟩]
def state51 : List Endpoint := [⟨378, true, (113491/500000)⟩, ⟨168, false, (548391/1000000)⟩, ⟨368, true, (26371/200000)⟩, ⟨268, true, (20357/200000)⟩, ⟨679, true, (107681/1000000)⟩, ⟨179, true, (48007/500000)⟩, ⟨169, true, (4097/40000)⟩, ⟨589, true, (18373/125000)⟩] ++ kept51
theorem checked51 : replayWithCorners facts clauses kept51 steps51 = some state51 := by
  decide +kernel

def steps52 : List Step := [⟨.barycentric ⟨(2,4,7), 6, 8,9, true⟩, [46, 24, 74, 76, 54, 27, 47], ⟨689, false, (73897/125000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 8,9, true⟩, [58, 46, 19, 15, 55, 28], ⟨789, false, (67397/200000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 7, 2,4, true⟩, [57, 66, 15, 45, 60, 31], ⟨247, false, (497373/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 7, 4,1, false⟩, [58, 67, 16, 46, 45, 31], ⟨147, true, (59367/500000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 7, 4,9, false⟩, [59, 68, 17, 47, 45, 30, 31], ⟨479, true, (85739/500000)⟩⟩, ⟨.barycentric ⟨(2,8,7), 6, 0,1, true⟩, [41, 28, 8, 79, 90, 49, 42], ⟨16, true, (168393/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,7), 6, 2,1, true⟩, [42, 29, 9, 80, 49, 46], ⟨126, true, (90751/500000)⟩⟩, ⟨.barycentric ⟨(2,8,7), 6, 2,9, true⟩, [43, 30, 10, 81, 25, 46], ⟨269, true, (42077/250000)⟩⟩]
def state52 : List Endpoint := [⟨269, true, (42077/250000)⟩, ⟨126, true, (90751/500000)⟩, ⟨16, true, (168393/1000000)⟩, ⟨479, true, (85739/500000)⟩, ⟨147, true, (59367/500000)⟩, ⟨247, false, (497373/1000000)⟩, ⟨789, false, (67397/200000)⟩, ⟨689, false, (73897/125000)⟩] ++ state51
theorem checked52 : replayWithCorners facts clauses state51 steps52 = some state52 := by
  decide +kernel

def steps53 : List Step := [⟨.barycentric ⟨(3,8,9), 7, 0,1, true⟩, [59, 33, 77, 8, 46, 45, 89], ⟨17, true, (45979/250000)⟩⟩, ⟨.barycentric ⟨(3,8,9), 7, 2,1, true⟩, [60, 34, 78, 9, 24, 49, 42], ⟨127, true, (119017/500000)⟩⟩, ⟨.barycentric ⟨(3,8,9), 7, 1,6, false⟩, [61, 35, 79, 10, 81, 20, 16], ⟨167, true, (26343/200000)⟩⟩, ⟨.barycentric ⟨(1,6,8), 7, 5,9, false⟩, [12, 34, 75, 0, 77, 46, 18], ⟨579, true, (29889/200000)⟩⟩, ⟨.polynomial 61, [86, 1], ⟨124, true, (146313/200000)⟩⟩, ⟨.polynomial 62, [87, 17], ⟨249, true, (707531/1000000)⟩⟩, ⟨.polynomial 63, [88, 3], ⟨128, true, (146313/200000)⟩⟩, ⟨.polynomial 64, [89, 19], ⟨289, true, (707531/1000000)⟩⟩]
def state53 : List Endpoint := [⟨289, true, (707531/1000000)⟩, ⟨128, true, (146313/200000)⟩, ⟨249, true, (707531/1000000)⟩, ⟨124, true, (146313/200000)⟩, ⟨579, true, (29889/200000)⟩, ⟨167, true, (26343/200000)⟩, ⟨127, true, (119017/500000)⟩, ⟨17, true, (45979/250000)⟩] ++ state52
theorem checked53 : replayWithCorners facts clauses state52 steps53 = some state53 := by
  decide +kernel

def kept54 : List Endpoint := [⟨289, true, (707531/1000000)⟩, ⟨128, true, (146313/200000)⟩, ⟨249, true, (707531/1000000)⟩, ⟨124, true, (146313/200000)⟩, ⟨579, true, (29889/200000)⟩, ⟨167, true, (26343/200000)⟩, ⟨127, true, (119017/500000)⟩, ⟨17, true, (45979/250000)⟩, ⟨269, true, (42077/250000)⟩, ⟨126, true, (90751/500000)⟩, ⟨16, true, (168393/1000000)⟩, ⟨479, true, (85739/500000)⟩, ⟨147, true, (59367/500000)⟩, ⟨247, false, (497373/1000000)⟩, ⟨789, false, (67397/200000)⟩, ⟨689, false, (73897/125000)⟩, ⟨378, true, (113491/500000)⟩, ⟨368, true, (26371/200000)⟩, ⟨268, true, (20357/200000)⟩, ⟨679, true, (107681/1000000)⟩, ⟨179, true, (48007/500000)⟩, ⟨589, true, (18373/125000)⟩, ⟨234, true, (17893/125000)⟩, ⟨78, true, (25983/200000)⟩, ⟨247, true, (80171/250000)⟩, ⟨347, true, (234803/1000000)⟩, ⟨137, true, (140283/1000000)⟩, ⟨369, true, (107277/1000000)⟩, ⟨678, true, (8299/62500)⟩, ⟨789, true, (25797/200000)⟩, ⟨148, true, (3321/25000)⟩, ⟨248, true, (23277/200000)⟩, ⟨189, true, (11249/100000)⟩, ⟨235, true, (355501/1000000)⟩, ⟨356, true, (169501/1000000)⟩, ⟨389, false, (69/100)⟩, ⟨138, false, (69/100)⟩, ⟨358, false, (6705741197/13750000000)⟩, ⟨289, false, (35053/40000)⟩, ⟨128, false, (369080190727/440000000000)⟩, ⟨125, false, (412758834831/500000000000)⟩, ⟨249, false, (35053/40000)⟩, ⟨124, false, (17513131939/20000000000)⟩, ⟨123, false, (82096690649/125000000000)⟩, ⟨18, false, (375969/500000)⟩, ⟨15, false, (328387491267/500000000000)⟩, ⟨38, false, (622580463591/1100000000000)⟩, ⟨35, false, (873443/1000000)⟩, ⟨178, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (119078643639/500000000000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (125758143351/250000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (279/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked54 : references state53 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 18, 19, 20, 21, 23, 24, 25, 30, 36, 37, 38, 39, 41, 44, 45, 46, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102] = some kept54 := by decide +kernel

def steps54 : List Step := [⟨.polynomial 90, [68, 64, 18], ⟨28, true, (57557/200000)⟩⟩, ⟨.polynomial 65, [68, 11, 56], ⟨13, true, (354393/1000000)⟩⟩, ⟨.polynomial 67, [9, 25, 50], ⟨18, true, (406831/1000000)⟩⟩, ⟨.polynomial 68, [66, 11, 30], ⟨239, true, (73717/200000)⟩⟩, ⟨.polynomial 1, [43, 10, 52], ⟨278, false, (101557/200000)⟩⟩, ⟨.polynomial 71, [63, 23, 33], ⟨278, true, (327569/1000000)⟩⟩, ⟨.polynomial 95, [31, 32, 18], ⟨134, true, (24691/50000)⟩⟩, ⟨.polynomial 72, [33, 23, 55], ⟨138, true, (92053/200000)⟩⟩]
def state54 : List Endpoint := [⟨138, true, (92053/200000)⟩, ⟨134, true, (24691/50000)⟩, ⟨278, true, (327569/1000000)⟩, ⟨278, false, (101557/200000)⟩, ⟨239, true, (73717/200000)⟩, ⟨18, true, (406831/1000000)⟩, ⟨13, true, (354393/1000000)⟩, ⟨28, true, (57557/200000)⟩] ++ kept54
theorem checked54 : replayWithCorners facts clauses kept54 steps54 = some state54 := by
  decide +kernel

def steps55 : List Step := [⟨.polynomial 73, [24, 61, 37], ⟨389, true, (448967/1000000)⟩⟩, ⟨.polynomial 75, [58, 13, 28], ⟨569, true, (175063/500000)⟩⟩, ⟨.polynomial 77, [70, 11, 41, 19, 52], ⟨268, true, (5091/50000)⟩⟩, ⟨.polynomial 78, [17, 0, 12, 69, 6], ⟨126, true, (36343/200000)⟩⟩, ⟨.polynomial 79, [81, 44, 77, 13, 56], ⟨129, true, (104393/1000000)⟩⟩, ⟨.polynomial 10, [11, 63, 78, 69, 58], ⟨139, true, (30353/250000)⟩⟩, ⟨.polynomial 96, [17, 62, 20, 44, 53], ⟨147, true, (23761/200000)⟩⟩, ⟨.polynomial 11, [16, 65, 2, 66, 55], ⟨189, true, (28133/250000)⟩⟩]
def state55 : List Endpoint := [⟨189, true, (28133/250000)⟩, ⟨147, true, (23761/200000)⟩, ⟨139, true, (30353/250000)⟩, ⟨129, true, (104393/1000000)⟩, ⟨126, true, (36343/200000)⟩, ⟨268, true, (5091/50000)⟩, ⟨569, true, (175063/500000)⟩, ⟨389, true, (448967/1000000)⟩] ++ state54
theorem checked55 : replayWithCorners facts clauses state54 steps55 = some state55 := by
  decide +kernel

def steps56 : List Step := [⟨.polynomial 15, [77, 46, 17, 73, 52], ⟨248, true, (58253/500000)⟩⟩, ⟨.polynomial 80, [74, 68, 9, 69, 54], ⟨148, true, (26637/200000)⟩⟩, ⟨.polynomial 93, [75, 39, 9, 70, 55], ⟨489, true, (28411/250000)⟩⟩, ⟨.polynomial 23, [67, 21, 3, 43, 39, 2, 61], ⟨789, true, (12913/100000)⟩⟩, ⟨.polynomial 31, [80, 46, 78, 13, 44, 75, 63], ⟨467, true, (135199/1000000)⟩⟩, ⟨.polynomial 32, [79, 13, 15, 76, 10, 47, 64], ⟨678, true, (66653/500000)⟩⟩, ⟨.polynomial 81, [6, 85, 22, 77, 9, 39, 61], ⟨369, true, (10733/100000)⟩⟩, ⟨.polynomial 82, [24, 76, 7, 85, 10, 39, 61], ⟨137, true, (17563/125000)⟩⟩]
def state56 : List Endpoint := [⟨137, true, (17563/125000)⟩, ⟨369, true, (10733/100000)⟩, ⟨678, true, (66653/500000)⟩, ⟨467, true, (135199/1000000)⟩, ⟨789, true, (12913/100000)⟩, ⟨489, true, (28411/250000)⟩, ⟨148, true, (26637/200000)⟩, ⟨248, true, (58253/500000)⟩] ++ state55
theorem checked56 : replayWithCorners facts clauses state55 steps56 = some state56 := by
  decide +kernel

def steps57 : List Step := [⟨.polynomial 94, [46, 72, 48, 16, 86, 6, 63], ⟨347, true, (23613/100000)⟩⟩, ⟨.polynomial 38, [58, 73, 84, 17, 87, 76, 64], ⟨357, true, (169657/1000000)⟩⟩, ⟨.polynomial 39, [88, 10, 79, 27, 22, 74, 62], ⟨279, true, (193783/1000000)⟩⟩, ⟨.polynomial 84, [96, 5, 24, 85, 26, 32, 66], ⟨67, true, (52537/500000)⟩⟩, ⟨.polynomial 86, [95, 0, 82], ⟨37, true, (145537/500000)⟩⟩, ⟨.polynomial 87, [95, 1, 78], ⟨56, true, (145537/500000)⟩⟩, ⟨.polynomial 47, [93, 18, 85], ⟨123, true, (73543/200000)⟩⟩, ⟨.polynomial 49, [91, 89, 10], ⟨247, true, (321199/1000000)⟩⟩]
def state57 : List Endpoint := [⟨247, true, (321199/1000000)⟩, ⟨123, true, (73543/200000)⟩, ⟨56, true, (145537/500000)⟩, ⟨37, true, (145537/500000)⟩, ⟨67, true, (52537/500000)⟩, ⟨279, true, (193783/1000000)⟩, ⟨357, true, (169657/1000000)⟩, ⟨347, true, (23613/100000)⟩] ++ state56
theorem checked57 : replayWithCorners facts clauses state56 steps57 = some state57 := by
  decide +kernel

def steps58 : List Step := [⟨.polynomial 53, [90, 21, 10], ⟨278, true, (164063/500000)⟩⟩, ⟨.polynomial 55, [9, 49, 81], ⟨138, true, (230243/500000)⟩⟩, ⟨.polynomial 88, [19, 13, 39], ⟨146, true, (385719/1000000)⟩⟩, ⟨.polynomial 56, [40, 83, 13], ⟨168, true, (358021/1000000)⟩⟩, ⟨.polynomial 57, [7, 82], ⟨78, true, (26007/200000)⟩⟩, ⟨.polynomial 59, [99, 50], ⟨234, true, (17919/125000)⟩⟩, ⟨.polynomial 89, [28, 53], ⟨589, true, (147793/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [86, 73, 9, 106, 104, 25, 89], ⟨169, true, (25617/250000)⟩⟩]
def state58 : List Endpoint := [⟨169, true, (25617/250000)⟩, ⟨589, true, (147793/1000000)⟩, ⟨234, true, (17919/125000)⟩, ⟨78, true, (26007/200000)⟩, ⟨168, true, (358021/1000000)⟩, ⟨146, true, (385719/1000000)⟩, ⟨138, true, (230243/500000)⟩, ⟨278, true, (164063/500000)⟩] ++ state57
theorem checked58 : replayWithCorners facts clauses state57 steps58 = some state58 := by
  decide +kernel

def kept59 : List Endpoint := [⟨169, true, (25617/250000)⟩, ⟨589, true, (147793/1000000)⟩, ⟨234, true, (17919/125000)⟩, ⟨78, true, (26007/200000)⟩, ⟨168, true, (358021/1000000)⟩, ⟨146, true, (385719/1000000)⟩, ⟨138, true, (230243/500000)⟩, ⟨278, true, (164063/500000)⟩, ⟨247, true, (321199/1000000)⟩, ⟨123, true, (73543/200000)⟩, ⟨37, true, (145537/500000)⟩, ⟨279, true, (193783/1000000)⟩, ⟨357, true, (169657/1000000)⟩, ⟨347, true, (23613/100000)⟩, ⟨137, true, (17563/125000)⟩, ⟨369, true, (10733/100000)⟩, ⟨678, true, (66653/500000)⟩, ⟨467, true, (135199/1000000)⟩, ⟨789, true, (12913/100000)⟩, ⟨489, true, (28411/250000)⟩, ⟨148, true, (26637/200000)⟩, ⟨248, true, (58253/500000)⟩, ⟨189, true, (28133/250000)⟩, ⟨147, true, (23761/200000)⟩, ⟨139, true, (30353/250000)⟩, ⟨129, true, (104393/1000000)⟩, ⟨126, true, (36343/200000)⟩, ⟨569, true, (175063/500000)⟩, ⟨278, false, (101557/200000)⟩, ⟨18, true, (406831/1000000)⟩, ⟨13, true, (354393/1000000)⟩, ⟨128, true, (146313/200000)⟩, ⟨249, true, (707531/1000000)⟩, ⟨124, true, (146313/200000)⟩, ⟨127, true, (119017/500000)⟩, ⟨17, true, (45979/250000)⟩, ⟨479, true, (85739/500000)⟩, ⟨247, false, (497373/1000000)⟩, ⟨789, false, (67397/200000)⟩, ⟨235, true, (355501/1000000)⟩, ⟨356, true, (169501/1000000)⟩, ⟨389, false, (69/100)⟩, ⟨138, false, (69/100)⟩, ⟨358, false, (6705741197/13750000000)⟩, ⟨289, false, (35053/40000)⟩, ⟨128, false, (369080190727/440000000000)⟩, ⟨125, false, (412758834831/500000000000)⟩, ⟨249, false, (35053/40000)⟩, ⟨124, false, (17513131939/20000000000)⟩, ⟨123, false, (82096690649/125000000000)⟩, ⟨18, false, (375969/500000)⟩, ⟨15, false, (328387491267/500000000000)⟩, ⟨38, false, (622580463591/1100000000000)⟩, ⟨35, false, (873443/1000000)⟩, ⟨178, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (119078643639/500000000000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (125758143351/250000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (279/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked59 : references state58 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 30, 35, 37, 38, 41, 42, 43, 46, 47, 51, 53, 54, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110] = some kept59 := by decide +kernel

def steps59 : List Step := [⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [53, 12, 72, 10, 71, 24, 56], ⟨179, true, (3841/40000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,9, false⟩, [50, 62, 27, 70, 12, 60, 0], ⟨679, true, (107699/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 2,8, false⟩, [50, 7, 28, 68, 23, 33], ⟨268, true, (101873/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [51, 8, 29, 69, 70, 66, 9], ⟨368, true, (132029/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 1,8, false⟩, [52, 9, 30, 70, 49, 24], ⟨168, false, (548023/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,8, false⟩, [53, 28, 39, 13, 72, 68, 11], ⟨378, true, (227797/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 2,9, true⟩, [43, 23, 70, 72, 38, 17], ⟨269, true, (168529/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 8,9, true⟩, [44, 24, 71, 73, 51, 26, 45], ⟨689, false, (147593/250000)⟩⟩]
def state59 : List Endpoint := [⟨689, false, (147593/250000)⟩, ⟨269, true, (168529/1000000)⟩, ⟨378, true, (227797/1000000)⟩, ⟨168, false, (548023/1000000)⟩, ⟨368, true, (132029/1000000)⟩, ⟨268, true, (101873/1000000)⟩, ⟨679, true, (107699/1000000)⟩, ⟨179, true, (3841/40000)⟩] ++ kept59
theorem checked59 : replayWithCorners facts clauses kept59 steps59 = some state59 := by
  decide +kernel

def steps60 : List Step := [⟨.barycentric ⟨(2,4,9), 7, 8,9, true⟩, [55, 44, 19, 16, 52, 27], ⟨789, false, (336213/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 7, 2,4, true⟩, [54, 63, 16, 43, 57, 30], ⟨247, false, (7766/15625)⟩⟩, ⟨.barycentric ⟨(2,8,1), 7, 4,1, false⟩, [55, 64, 17, 44, 43, 30], ⟨147, true, (118903/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,7), 6, 0,1, true⟩, [39, 27, 8, 75, 86, 46, 40], ⟨16, true, (168717/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,7), 6, 2,1, true⟩, [40, 28, 9, 76, 46, 43], ⟨126, true, (181739/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,9), 7, 0,1, true⟩, [54, 31, 72, 7, 43, 42, 84], ⟨17, true, (184217/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,9), 7, 2,1, true⟩, [55, 32, 73, 8, 23, 45, 39], ⟨127, true, (59551/250000)⟩⟩, ⟨.barycentric ⟨(3,8,9), 7, 1,6, false⟩, [56, 33, 74, 9, 76, 19, 15], ⟨167, true, (26369/200000)⟩⟩]
def state60 : List Endpoint := [⟨167, true, (26369/200000)⟩, ⟨127, true, (59551/250000)⟩, ⟨17, true, (184217/1000000)⟩, ⟨126, true, (181739/1000000)⟩, ⟨16, true, (168717/1000000)⟩, ⟨147, true, (118903/1000000)⟩, ⟨247, false, (7766/15625)⟩, ⟨789, false, (336213/1000000)⟩] ++ state59
theorem checked60 : replayWithCorners facts clauses state59 steps60 = some state60 := by
  decide +kernel

def steps61 : List Step := [⟨.barycentric ⟨(1,6,8), 7, 5,9, false⟩, [11, 32, 70, 0, 72, 43, 17], ⟨579, true, (18727/125000)⟩⟩, ⟨.polynomial 61, [81, 1], ⟨124, true, (146339/200000)⟩⟩, ⟨.polynomial 62, [82, 16], ⟨249, true, (707549/1000000)⟩⟩, ⟨.polynomial 63, [83, 3], ⟨128, true, (146339/200000)⟩⟩, ⟨.polynomial 64, [84, 18], ⟨289, true, (707549/1000000)⟩⟩, ⟨.polynomial 90, [95, 91, 18], ⟨28, true, (287873/1000000)⟩⟩, ⟨.polynomial 65, [95, 10, 83], ⟨13, true, (354717/1000000)⟩⟩, ⟨.polynomial 67, [9, 26, 77], ⟨18, true, (101813/250000)⟩⟩]
def state61 : List Endpoint := [⟨18, true, (101813/250000)⟩, ⟨13, true, (354717/1000000)⟩, ⟨28, true, (287873/1000000)⟩, ⟨289, true, (707549/1000000)⟩, ⟨128, true, (146339/200000)⟩, ⟨249, true, (707549/1000000)⟩, ⟨124, true, (146339/200000)⟩, ⟨579, true, (18727/125000)⟩] ++ state60
theorem checked61 : replayWithCorners facts clauses state60 steps61 = some state61 := by
  decide +kernel

def steps62 : List Step := [⟨.polynomial 68, [93, 17, 39], ⟨239, true, (368859/1000000)⟩⟩, ⟨.polynomial 1, [70, 10, 79], ⟨278, false, (101523/200000)⟩⟩, ⟨.polynomial 71, [90, 23, 42], ⟨278, true, (328179/1000000)⟩⟩, ⟨.polynomial 95, [40, 41, 16], ⟨134, true, (495537/1000000)⟩⟩, ⟨.polynomial 72, [42, 22, 82], ⟨138, true, (461301/1000000)⟩⟩, ⟨.polynomial 73, [23, 88, 47], ⟨389, true, (449927/1000000)⟩⟩, ⟨.polynomial 75, [85, 13, 28], ⟨569, true, (70103/200000)⟩⟩, ⟨.polynomial 77, [97, 11, 52, 18, 79], ⟨268, true, (10189/100000)⟩⟩]
def state62 : List Endpoint := [⟨268, true, (10189/100000)⟩, ⟨569, true, (70103/200000)⟩, ⟨389, true, (449927/1000000)⟩, ⟨138, true, (461301/1000000)⟩, ⟨134, true, (495537/1000000)⟩, ⟨278, true, (328179/1000000)⟩, ⟨278, false, (101523/200000)⟩, ⟨239, true, (368859/1000000)⟩] ++ state61
theorem checked62 : replayWithCorners facts clauses state61 steps62 = some state62 := by
  decide +kernel

def kept63 : List Endpoint := [⟨268, true, (10189/100000)⟩, ⟨569, true, (70103/200000)⟩, ⟨389, true, (449927/1000000)⟩, ⟨138, true, (461301/1000000)⟩, ⟨134, true, (495537/1000000)⟩, ⟨278, true, (328179/1000000)⟩, ⟨278, false, (101523/200000)⟩, ⟨239, true, (368859/1000000)⟩, ⟨18, true, (101813/250000)⟩, ⟨13, true, (354717/1000000)⟩, ⟨28, true, (287873/1000000)⟩, ⟨289, true, (707549/1000000)⟩, ⟨128, true, (146339/200000)⟩, ⟨249, true, (707549/1000000)⟩, ⟨124, true, (146339/200000)⟩, ⟨167, true, (26369/200000)⟩, ⟨127, true, (59551/250000)⟩, ⟨17, true, (184217/1000000)⟩, ⟨247, false, (7766/15625)⟩, ⟨789, false, (336213/1000000)⟩, ⟨689, false, (147593/250000)⟩, ⟨378, true, (227797/1000000)⟩, ⟨368, true, (132029/1000000)⟩, ⟨179, true, (3841/40000)⟩, ⟨589, true, (147793/1000000)⟩, ⟨234, true, (17919/125000)⟩, ⟨247, true, (321199/1000000)⟩, ⟨137, true, (17563/125000)⟩, ⟨148, true, (26637/200000)⟩, ⟨189, true, (28133/250000)⟩, ⟨235, true, (355501/1000000)⟩, ⟨356, true, (169501/1000000)⟩, ⟨389, false, (69/100)⟩, ⟨138, false, (69/100)⟩, ⟨358, false, (6705741197/13750000000)⟩, ⟨289, false, (35053/40000)⟩, ⟨128, false, (369080190727/440000000000)⟩, ⟨125, false, (412758834831/500000000000)⟩, ⟨124, false, (17513131939/20000000000)⟩, ⟨123, false, (82096690649/125000000000)⟩, ⟨18, false, (375969/500000)⟩, ⟨15, false, (328387491267/500000000000)⟩, ⟨38, false, (622580463591/1100000000000)⟩, ⟨35, false, (873443/1000000)⟩, ⟨178, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (119078643639/500000000000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (125758143351/250000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (279/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked63 : references state62 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 17, 18, 22, 23, 24, 26, 28, 31, 33, 34, 40, 46, 52, 54, 71, 72, 73, 74, 75, 76, 77, 78, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108] = some kept63 := by decide +kernel

def steps63 : List Step := [⟨.polynomial 78, [16, 0, 12, 54, 6], ⟨126, true, (90933/500000)⟩⟩, ⟨.polynomial 79, [66, 30, 62, 13, 41], ⟨129, true, (52207/500000)⟩⟩, ⟨.polynomial 10, [11, 48, 63, 54, 43], ⟨139, true, (60729/500000)⟩⟩, ⟨.polynomial 96, [17, 47, 19, 31, 39], ⟨147, true, (3717/31250)⟩⟩, ⟨.polynomial 11, [16, 50, 2, 51, 41], ⟨189, true, (112553/1000000)⟩⟩, ⟨.polynomial 15, [62, 33, 17, 58, 38], ⟨248, true, (11657/100000)⟩⟩, ⟨.polynomial 80, [59, 53, 9, 54, 40], ⟨148, true, (133383/1000000)⟩⟩, ⟨.polynomial 93, [60, 31, 9, 55, 41], ⟨489, true, (56991/500000)⟩⟩]
def state63 : List Endpoint := [⟨489, true, (56991/500000)⟩, ⟨148, true, (133383/1000000)⟩, ⟨248, true, (11657/100000)⟩, ⟨189, true, (112553/1000000)⟩, ⟨147, true, (3717/31250)⟩, ⟨139, true, (60729/500000)⟩, ⟨129, true, (52207/500000)⟩, ⟨126, true, (90933/500000)⟩] ++ kept63
theorem checked63 : replayWithCorners facts clauses kept63 steps63 = some state63 := by
  decide +kernel

def steps64 : List Step := [⟨.polynomial 23, [52, 21, 3, 34, 31, 2, 46], ⟨789, true, (64607/500000)⟩⟩, ⟨.polynomial 31, [65, 36, 63, 13, 35, 60, 48], ⟨467, true, (67773/500000)⟩⟩, ⟨.polynomial 32, [64, 13, 15, 61, 10, 37, 49], ⟨678, true, (33397/250000)⟩⟩, ⟨.polynomial 81, [6, 70, 22, 62, 9, 33, 47], ⟨369, true, (107359/1000000)⟩⟩, ⟨.polynomial 82, [24, 61, 7, 70, 10, 33, 47], ⟨137, true, (140627/1000000)⟩⟩, ⟨.polynomial 94, [38, 57, 39, 16, 71, 6, 49], ⟨347, true, (118449/500000)⟩⟩, ⟨.polynomial 38, [44, 58, 69, 17, 72, 61, 50], ⟨357, true, (42443/250000)⟩⟩, ⟨.polynomial 39, [73, 10, 64, 27, 22, 59, 48], ⟨279, true, (96923/500000)⟩⟩]
def state64 : List Endpoint := [⟨279, true, (96923/500000)⟩, ⟨357, true, (42443/250000)⟩, ⟨347, true, (118449/500000)⟩, ⟨137, true, (140627/1000000)⟩, ⟨369, true, (107359/1000000)⟩, ⟨678, true, (33397/250000)⟩, ⟨467, true, (67773/500000)⟩, ⟨789, true, (64607/500000)⟩] ++ state63
theorem checked64 : replayWithCorners facts clauses state63 steps64 = some state64 := by
  decide +kernel

def steps65 : List Step := [⟨.polynomial 84, [81, 5, 24, 70, 26, 31, 52], ⟨67, true, (10521/100000)⟩⟩, ⟨.polynomial 86, [80, 0, 67], ⟨37, true, (29121/100000)⟩⟩, ⟨.polynomial 87, [80, 1, 63], ⟨56, true, (29121/100000)⟩⟩, ⟨.polynomial 47, [78, 18, 70], ⟨123, true, (183933/500000)⟩⟩, ⟨.polynomial 49, [76, 74, 10], ⟨247, true, (160773/500000)⟩⟩, ⟨.polynomial 53, [75, 21, 10], ⟨278, true, (164239/500000)⟩⟩, ⟨.polynomial 55, [9, 43, 66], ⟨138, true, (28839/62500)⟩⟩, ⟨.polynomial 88, [19, 13, 38], ⟨146, true, (77267/200000)⟩⟩]
def state65 : List Endpoint := [⟨146, true, (77267/200000)⟩, ⟨138, true, (28839/62500)⟩, ⟨278, true, (164239/500000)⟩, ⟨247, true, (160773/500000)⟩, ⟨123, true, (183933/500000)⟩, ⟨56, true, (29121/100000)⟩, ⟨37, true, (29121/100000)⟩, ⟨67, true, (10521/100000)⟩] ++ state64
theorem checked65 : replayWithCorners facts clauses state64 steps65 = some state65 := by
  decide +kernel

def steps66 : List Step := [⟨.polynomial 56, [39, 68, 13], ⟨168, true, (358433/1000000)⟩⟩, ⟨.polynomial 57, [7, 67], ⟨78, true, (26019/200000)⟩⟩, ⟨.polynomial 59, [84, 44], ⟨234, true, (17931/125000)⟩⟩, ⟨.polynomial 89, [28, 47], ⟨589, true, (148233/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [71, 59, 9, 91, 89, 25, 74], ⟨169, true, (12811/125000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [72, 14, 91, 11, 90, 26, 75], ⟨179, true, (9603/100000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,9, false⟩, [69, 81, 29, 89, 14, 79, 0], ⟨679, true, (26927/250000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 2,8, false⟩, [69, 7, 30, 87, 25, 43], ⟨268, true, (637/6250)⟩⟩]
def state66 : List Endpoint := [⟨268, true, (637/6250)⟩, ⟨679, true, (26927/250000)⟩, ⟨179, true, (9603/100000)⟩, ⟨169, true, (12811/125000)⟩, ⟨589, true, (148233/1000000)⟩, ⟨234, true, (17931/125000)⟩, ⟨78, true, (26019/200000)⟩, ⟨168, true, (358433/1000000)⟩] ++ state65
theorem checked66 : replayWithCorners facts clauses state65 steps66 = some state66 := by
  decide +kernel

def steps67 : List Step := [⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [70, 8, 31, 88, 89, 85, 9], ⟨368, true, (4129/31250)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 1,8, false⟩, [71, 9, 32, 89, 69, 26], ⟨168, false, (273907/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,8, false⟩, [72, 30, 50, 13, 91, 87, 11], ⟨378, true, (228287/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 2,9, true⟩, [53, 25, 89, 91, 48, 19], ⟨269, true, (168663/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 8,9, true⟩, [54, 26, 90, 92, 71, 28, 55], ⟨689, false, (589963/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 7, 2,4, true⟩, [73, 81, 15, 53, 75, 31], ⟨247, false, (99361/200000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 7, 4,1, false⟩, [74, 82, 16, 54, 52, 31], ⟨147, true, (119/1000)⟩⟩, ⟨.barycentric ⟨(2,8,7), 6, 0,1, true⟩, [45, 28, 7, 93, 104, 56, 47], ⟨16, true, (21111/125000)⟩⟩]
def state67 : List Endpoint := [⟨16, true, (21111/125000)⟩, ⟨147, true, (119/1000)⟩, ⟨247, false, (99361/200000)⟩, ⟨689, false, (589963/1000000)⟩, ⟨269, true, (168663/1000000)⟩, ⟨378, true, (228287/1000000)⟩, ⟨168, false, (273907/500000)⟩, ⟨368, true, (4129/31250)⟩] ++ state66
theorem checked67 : replayWithCorners facts clauses state66 steps67 = some state67 := by
  decide +kernel

def kept68 : List Endpoint := [⟨16, true, (21111/125000)⟩, ⟨147, true, (119/1000)⟩, ⟨247, false, (99361/200000)⟩, ⟨689, false, (589963/1000000)⟩, ⟨269, true, (168663/1000000)⟩, ⟨378, true, (228287/1000000)⟩, ⟨168, false, (273907/500000)⟩, ⟨368, true, (4129/31250)⟩, ⟨268, true, (637/6250)⟩, ⟨679, true, (26927/250000)⟩, ⟨179, true, (9603/100000)⟩, ⟨169, true, (12811/125000)⟩, ⟨589, true, (148233/1000000)⟩, ⟨234, true, (17931/125000)⟩, ⟨78, true, (26019/200000)⟩, ⟨168, true, (358433/1000000)⟩, ⟨247, true, (160773/500000)⟩, ⟨123, true, (183933/500000)⟩, ⟨347, true, (118449/500000)⟩, ⟨137, true, (140627/1000000)⟩, ⟨369, true, (107359/1000000)⟩, ⟨678, true, (33397/250000)⟩, ⟨789, true, (64607/500000)⟩, ⟨148, true, (133383/1000000)⟩, ⟨248, true, (11657/100000)⟩, ⟨189, true, (112553/1000000)⟩, ⟨129, true, (52207/500000)⟩, ⟨569, true, (70103/200000)⟩, ⟨278, false, (101523/200000)⟩, ⟨18, true, (101813/250000)⟩, ⟨13, true, (354717/1000000)⟩, ⟨128, true, (146339/200000)⟩, ⟨127, true, (59551/250000)⟩, ⟨235, true, (355501/1000000)⟩, ⟨356, true, (169501/1000000)⟩, ⟨389, false, (69/100)⟩, ⟨138, false, (69/100)⟩, ⟨358, false, (6705741197/13750000000)⟩, ⟨289, false, (35053/40000)⟩, ⟨128, false, (369080190727/440000000000)⟩, ⟨125, false, (412758834831/500000000000)⟩, ⟨124, false, (17513131939/20000000000)⟩, ⟨123, false, (82096690649/125000000000)⟩, ⟨18, false, (375969/500000)⟩, ⟨15, false, (328387491267/500000000000)⟩, ⟨38, false, (622580463591/1100000000000)⟩, ⟨35, false, (873443/1000000)⟩, ⟨178, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (119078643639/500000000000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (125758143351/250000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (279/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked68 : references state67 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 19, 20, 26, 27, 28, 29, 31, 33, 34, 35, 38, 41, 46, 48, 49, 52, 56, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106] = some kept68 := by decide +kernel

def steps68 : List Step := [⟨.barycentric ⟨(2,8,7), 6, 2,1, true⟩, [28, 21, 8, 57, 32, 31], ⟨126, true, (4547/25000)⟩⟩, ⟨.barycentric ⟨(3,8,9), 7, 0,1, true⟩, [36, 23, 53, 6, 31, 30, 65], ⟨17, true, (92183/500000)⟩⟩, ⟨.barycentric ⟨(3,8,9), 7, 2,1, true⟩, [37, 24, 54, 7, 19, 33, 28], ⟨127, true, (29787/125000)⟩⟩, ⟨.barycentric ⟨(3,8,9), 7, 1,6, false⟩, [38, 25, 55, 8, 57, 18, 14], ⟨167, true, (65957/500000)⟩⟩, ⟨.barycentric ⟨(1,6,8), 7, 5,9, false⟩, [10, 25, 51, 0, 53, 31, 16], ⟨579, true, (150017/1000000)⟩⟩, ⟨.polynomial 61, [62, 1], ⟨124, true, (182941/250000)⟩⟩, ⟨.polynomial 62, [63, 15], ⟨249, true, (353779/500000)⟩⟩, ⟨.polynomial 63, [64, 3], ⟨128, true, (182941/250000)⟩⟩]
def state68 : List Endpoint := [⟨128, true, (182941/250000)⟩, ⟨249, true, (353779/500000)⟩, ⟨124, true, (182941/250000)⟩, ⟨579, true, (150017/1000000)⟩, ⟨167, true, (65957/500000)⟩, ⟨127, true, (29787/125000)⟩, ⟨17, true, (92183/500000)⟩, ⟨126, true, (4547/25000)⟩] ++ kept68
theorem checked68 : replayWithCorners facts clauses kept68 steps68 = some state68 := by
  decide +kernel

def steps69 : List Step := [⟨.polynomial 64, [65, 17], ⟨289, true, (353779/500000)⟩⟩, ⟨.polynomial 90, [76, 72, 17], ⟨28, true, (3599/12500)⟩⟩, ⟨.polynomial 65, [76, 10, 64], ⟨13, true, (44361/125000)⟩⟩, ⟨.polynomial 67, [9, 25, 58], ⟨18, true, (407461/1000000)⟩⟩, ⟨.polynomial 68, [74, 16, 32], ⟨239, true, (184511/500000)⟩⟩, ⟨.polynomial 1, [52, 10, 60], ⟨278, false, (507523/1000000)⟩⟩, ⟨.polynomial 71, [71, 22, 35], ⟨278, true, (82127/250000)⟩⟩, ⟨.polynomial 95, [33, 34, 16], ⟨134, true, (19861/40000)⟩⟩]
def state69 : List Endpoint := [⟨134, true, (19861/40000)⟩, ⟨278, true, (82127/250000)⟩, ⟨278, false, (507523/1000000)⟩, ⟨239, true, (184511/500000)⟩, ⟨18, true, (407461/1000000)⟩, ⟨13, true, (44361/125000)⟩, ⟨28, true, (3599/12500)⟩, ⟨289, true, (353779/500000)⟩] ++ state68
theorem checked69 : replayWithCorners facts clauses state68 steps69 = some state69 := by
  decide +kernel

def steps70 : List Step := [⟨.polynomial 72, [35, 21, 63], ⟨138, true, (230957/500000)⟩⟩, ⟨.polynomial 75, [65, 12, 26], ⟨569, true, (14029/40000)⟩⟩, ⟨.polynomial 77, [77, 10, 42, 17, 59], ⟨268, true, (10193/100000)⟩⟩, ⟨.polynomial 78, [16, 0, 11, 76, 5], ⟨126, true, (181949/1000000)⟩⟩, ⟨.polynomial 79, [88, 45, 84, 12, 63], ⟨129, true, (4177/40000)⟩⟩, ⟨.polynomial 10, [10, 70, 85, 76, 65], ⟨139, true, (60741/500000)⟩⟩, ⟨.polynomial 96, [16, 69, 19, 45, 61], ⟨147, true, (59511/500000)⟩⟩, ⟨.polynomial 11, [15, 72, 2, 73, 63], ⟨189, true, (28141/250000)⟩⟩]
def state70 : List Endpoint := [⟨189, true, (28141/250000)⟩, ⟨147, true, (59511/500000)⟩, ⟨139, true, (60741/500000)⟩, ⟨129, true, (4177/40000)⟩, ⟨126, true, (181949/1000000)⟩, ⟨268, true, (10193/100000)⟩, ⟨569, true, (14029/40000)⟩, ⟨138, true, (230957/500000)⟩] ++ state69
theorem checked70 : replayWithCorners facts clauses state69 steps70 = some state70 := by
  decide +kernel

def steps71 : List Step := [⟨.polynomial 15, [84, 47, 16, 80, 60], ⟨248, true, (58303/500000)⟩⟩, ⟨.polynomial 80, [81, 75, 8, 76, 62], ⟨148, true, (133499/1000000)⟩⟩, ⟨.polynomial 23, [73, 19, 2, 42, 36, 1, 67], ⟨789, true, (32317/250000)⟩⟩, ⟨.polynomial 31, [86, 46, 84, 11, 43, 81, 69], ⟨467, true, (16969/125000)⟩⟩, ⟨.polynomial 32, [85, 11, 13, 82, 9, 47, 70], ⟨678, true, (133749/1000000)⟩⟩, ⟨.polynomial 81, [5, 91, 20, 83, 8, 36, 68], ⟨369, true, (859/8000)⟩⟩, ⟨.polynomial 82, [22, 82, 6, 91, 9, 35, 68], ⟨137, true, (140699/1000000)⟩⟩, ⟨.polynomial 94, [44, 78, 47, 14, 92, 5, 70], ⟨347, true, (237373/1000000)⟩⟩]
def state71 : List Endpoint := [⟨347, true, (237373/1000000)⟩, ⟨137, true, (140699/1000000)⟩, ⟨369, true, (859/8000)⟩, ⟨678, true, (133749/1000000)⟩, ⟨467, true, (16969/125000)⟩, ⟨789, true, (32317/250000)⟩, ⟨148, true, (133499/1000000)⟩, ⟨248, true, (58303/500000)⟩] ++ state70
theorem checked71 : replayWithCorners facts clauses state70 steps71 = some state71 := by
  decide +kernel

def kept72 : List Endpoint := [⟨347, true, (237373/1000000)⟩, ⟨137, true, (140699/1000000)⟩, ⟨369, true, (859/8000)⟩, ⟨678, true, (133749/1000000)⟩, ⟨467, true, (16969/125000)⟩, ⟨789, true, (32317/250000)⟩, ⟨148, true, (133499/1000000)⟩, ⟨248, true, (58303/500000)⟩, ⟨189, true, (28141/250000)⟩, ⟨147, true, (59511/500000)⟩, ⟨139, true, (60741/500000)⟩, ⟨129, true, (4177/40000)⟩, ⟨126, true, (181949/1000000)⟩, ⟨268, true, (10193/100000)⟩, ⟨569, true, (14029/40000)⟩, ⟨138, true, (230957/500000)⟩, ⟨278, false, (507523/1000000)⟩, ⟨239, true, (184511/500000)⟩, ⟨18, true, (407461/1000000)⟩, ⟨13, true, (44361/125000)⟩, ⟨28, true, (3599/12500)⟩, ⟨128, true, (182941/250000)⟩, ⟨249, true, (353779/500000)⟩, ⟨124, true, (182941/250000)⟩, ⟨167, true, (65957/500000)⟩, ⟨127, true, (29787/125000)⟩, ⟨17, true, (92183/500000)⟩, ⟨247, false, (99361/200000)⟩, ⟨689, false, (589963/1000000)⟩, ⟨378, true, (228287/1000000)⟩, ⟨235, true, (355501/1000000)⟩, ⟨356, true, (169501/1000000)⟩, ⟨389, false, (69/100)⟩, ⟨138, false, (69/100)⟩, ⟨358, false, (6705741197/13750000000)⟩, ⟨128, false, (369080190727/440000000000)⟩, ⟨125, false, (412758834831/500000000000)⟩, ⟨124, false, (17513131939/20000000000)⟩, ⟨123, false, (82096690649/125000000000)⟩, ⟨18, false, (375969/500000)⟩, ⟨38, false, (622580463591/1100000000000)⟩, ⟨35, false, (873443/1000000)⟩, ⟨178, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (119078643639/500000000000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (279/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked72 : references state71 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 18, 19, 20, 21, 22, 24, 25, 26, 28, 29, 30, 34, 35, 37, 65, 66, 67, 68, 69, 71, 72, 73, 74, 75, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 100, 101] = some kept72 := by decide +kernel

def steps72 : List Step := [⟨.polynomial 38, [30, 42, 52, 15, 55, 45, 35], ⟨357, true, (2123/12500)⟩⟩, ⟨.polynomial 39, [56, 9, 48, 22, 18, 43, 34], ⟨279, true, (193881/1000000)⟩⟩, ⟨.polynomial 84, [63, 5, 20, 53, 22, 26, 37], ⟨67, true, (52641/500000)⟩⟩, ⟨.polynomial 86, [63, 0, 51], ⟨37, true, (145641/500000)⟩⟩, ⟨.polynomial 87, [63, 1, 47], ⟨56, true, (145641/500000)⟩⟩, ⟨.polynomial 47, [61, 17, 54], ⟨123, true, (367949/1000000)⟩⟩, ⟨.polynomial 49, [59, 57, 10], ⟨247, true, (40219/125000)⟩⟩, ⟨.polynomial 53, [58, 20, 10], ⟨278, true, (328679/1000000)⟩⟩]
def state72 : List Endpoint := [⟨278, true, (328679/1000000)⟩, ⟨247, true, (40219/125000)⟩, ⟨123, true, (367949/1000000)⟩, ⟨56, true, (145641/500000)⟩, ⟨37, true, (145641/500000)⟩, ⟨67, true, (52641/500000)⟩, ⟨279, true, (193881/1000000)⟩, ⟨357, true, (2123/12500)⟩] ++ kept72
theorem checked72 : replayWithCorners facts clauses kept72 steps72 = some state72 := by
  decide +kernel

def steps73 : List Step := [⟨.polynomial 55, [9, 37, 50], ⟨138, true, (230993/500000)⟩⟩, ⟨.polynomial 88, [18, 13, 33], ⟨146, true, (6042/15625)⟩⟩, ⟨.polynomial 56, [34, 52, 13], ⟨168, true, (358663/1000000)⟩⟩, ⟨.polynomial 57, [7, 51], ⟨78, true, (8133/62500)⟩⟩, ⟨.polynomial 89, [26, 40], ⟨589, true, (74231/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [54, 44, 8, 73, 71, 23, 57], ⟨169, true, (51249/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [55, 13, 73, 10, 72, 24, 58], ⟨179, true, (3001/31250)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,9, false⟩, [53, 64, 27, 71, 13, 62, 0], ⟨679, true, (53857/500000)⟩⟩]
def state73 : List Endpoint := [⟨679, true, (53857/500000)⟩, ⟨179, true, (3001/31250)⟩, ⟨169, true, (51249/500000)⟩, ⟨589, true, (74231/500000)⟩, ⟨78, true, (8133/62500)⟩, ⟨168, true, (358663/1000000)⟩, ⟨146, true, (6042/15625)⟩, ⟨138, true, (230993/500000)⟩] ++ state72
theorem checked73 : replayWithCorners facts clauses state72 steps73 = some state73 := by
  decide +kernel

def steps74 : List Step := [⟨.barycentric ⟨(2,4,1), 6, 2,8, false⟩, [53, 6, 28, 69, 23, 37], ⟨268, true, (50973/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [54, 7, 29, 70, 71, 67, 8], ⟨368, true, (33047/250000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 1,8, false⟩, [55, 8, 30, 71, 53, 24], ⟨168, false, (273849/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,8, false⟩, [56, 28, 44, 12, 73, 69, 10], ⟨378, true, (11429/50000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 2,9, true⟩, [47, 24, 71, 73, 42, 18], ⟨269, true, (33749/200000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 7, 2,4, true⟩, [56, 63, 13, 46, 58, 28], ⟨247, false, (248343/500000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 7, 4,1, false⟩, [57, 64, 14, 47, 45, 28], ⟨147, true, (23811/200000)⟩⟩, ⟨.barycentric ⟨(2,8,7), 6, 0,1, true⟩, [39, 26, 6, 74, 84, 49, 41], ⟨16, true, (6759/40000)⟩⟩]
def state74 : List Endpoint := [⟨16, true, (6759/40000)⟩, ⟨147, true, (23811/200000)⟩, ⟨247, false, (248343/500000)⟩, ⟨269, true, (33749/200000)⟩, ⟨378, true, (11429/50000)⟩, ⟨168, false, (273849/500000)⟩, ⟨368, true, (33047/250000)⟩, ⟨268, true, (50973/500000)⟩] ++ state73
theorem checked74 : replayWithCorners facts clauses state73 steps74 = some state74 := by
  decide +kernel

def kept75 : List Endpoint := [⟨16, true, (6759/40000)⟩, ⟨147, true, (23811/200000)⟩, ⟨247, false, (248343/500000)⟩, ⟨269, true, (33749/200000)⟩, ⟨378, true, (11429/50000)⟩, ⟨168, false, (273849/500000)⟩, ⟨368, true, (33047/250000)⟩, ⟨268, true, (50973/500000)⟩, ⟨679, true, (53857/500000)⟩, ⟨169, true, (51249/500000)⟩, ⟨589, true, (74231/500000)⟩, ⟨78, true, (8133/62500)⟩, ⟨168, true, (358663/1000000)⟩, ⟨247, true, (40219/125000)⟩, ⟨123, true, (367949/1000000)⟩, ⟨347, true, (237373/1000000)⟩, ⟨137, true, (140699/1000000)⟩, ⟨369, true, (859/8000)⟩, ⟨678, true, (133749/1000000)⟩, ⟨789, true, (32317/250000)⟩, ⟨248, true, (58303/500000)⟩, ⟨189, true, (28141/250000)⟩, ⟨129, true, (4177/40000)⟩, ⟨569, true, (14029/40000)⟩, ⟨278, false, (507523/1000000)⟩, ⟨18, true, (407461/1000000)⟩, ⟨13, true, (44361/125000)⟩, ⟨128, true, (182941/250000)⟩, ⟨127, true, (29787/125000)⟩, ⟨389, false, (69/100)⟩, ⟨138, false, (69/100)⟩, ⟨358, false, (6705741197/13750000000)⟩, ⟨128, false, (369080190727/440000000000)⟩, ⟨125, false, (412758834831/500000000000)⟩, ⟨124, false, (17513131939/20000000000)⟩, ⟨123, false, (82096690649/125000000000)⟩, ⟨18, false, (375969/500000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (119078643639/500000000000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨237, true, (279/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked75 : references state74 [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 12, 13, 17, 18, 24, 25, 26, 27, 29, 31, 32, 35, 38, 40, 42, 43, 45, 49, 56, 57, 58, 59, 60, 61, 62, 63, 66, 68, 69, 70, 71, 73, 74, 75, 76, 77, 79, 80, 81, 82, 84, 85, 86] = some kept75 := by decide +kernel

def steps75 : List Step := [⟨.barycentric ⟨(2,8,7), 6, 2,1, true⟩, [24, 18, 7, 44, 28, 27], ⟨126, true, (181957/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,9), 7, 0,1, true⟩, [30, 20, 42, 5, 27, 26, 51], ⟨17, true, (184447/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,9), 7, 2,1, true⟩, [31, 21, 43, 6, 16, 29, 24], ⟨127, true, (238349/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,9), 7, 1,6, false⟩, [32, 22, 44, 7, 45, 15, 12], ⟨167, true, (131953/1000000)⟩⟩, ⟨.barycentric ⟨(1,6,8), 7, 5,9, false⟩, [9, 22, 41, 0, 42, 27, 14], ⟨579, true, (37531/250000)⟩⟩, ⟨.polynomial 61, [49, 1], ⟨124, true, (731803/1000000)⟩⟩, ⟨.polynomial 62, [50, 14], ⟨249, true, (176891/250000)⟩⟩, ⟨.polynomial 63, [51, 3], ⟨128, true, (731803/1000000)⟩⟩]
def state75 : List Endpoint := [⟨128, true, (731803/1000000)⟩, ⟨249, true, (176891/250000)⟩, ⟨124, true, (731803/1000000)⟩, ⟨579, true, (37531/250000)⟩, ⟨167, true, (131953/1000000)⟩, ⟨127, true, (238349/1000000)⟩, ⟨17, true, (184447/1000000)⟩, ⟨126, true, (181957/1000000)⟩] ++ kept75
theorem checked75 : replayWithCorners facts clauses kept75 steps75 = some state75 := by
  decide +kernel

def steps76 : List Step := [⟨.polynomial 64, [52, 16], ⟨289, true, (176891/250000)⟩⟩, ⟨.polynomial 65, [60, 9, 51], ⟨13, true, (14199/40000)⟩⟩, ⟨.polynomial 66, [61, 59, 16], ⟨38, true, (79547/250000)⟩⟩, ⟨.polynomial 67, [9, 22, 48], ⟨18, true, (16303/40000)⟩⟩, ⟨.polynomial 68, [60, 15, 29], ⟨239, true, (2307/6250)⟩⟩, ⟨.polynomial 1, [45, 10, 50], ⟨278, false, (50747/100000)⟩⟩, ⟨.polynomial 71, [58, 21, 32], ⟨278, true, (65739/200000)⟩⟩, ⟨.polynomial 95, [30, 31, 16], ⟨134, true, (497127/1000000)⟩⟩]
def state76 : List Endpoint := [⟨134, true, (497127/1000000)⟩, ⟨278, true, (65739/200000)⟩, ⟨278, false, (50747/100000)⟩, ⟨239, true, (2307/6250)⟩, ⟨18, true, (16303/40000)⟩, ⟨38, true, (79547/250000)⟩, ⟨13, true, (14199/40000)⟩, ⟨289, true, (176891/250000)⟩] ++ state75
theorem checked76 : replayWithCorners facts clauses state75 steps76 = some state76 := by
  decide +kernel

def steps77 : List Step := [⟨.polynomial 72, [32, 20, 53], ⟨138, true, (462279/1000000)⟩⟩, ⟨.polynomial 77, [63, 9, 37, 16, 51], ⟨268, true, (1593/15625)⟩⟩, ⟨.polynomial 78, [15, 0, 10, 62, 4], ⟨126, true, (45499/250000)⟩⟩, ⟨.polynomial 79, [71, 40, 69, 11, 55], ⟨129, true, (104431/1000000)⟩⟩, ⟨.polynomial 11, [12, 58, 0, 59, 53], ⟨189, true, (11257/100000)⟩⟩, ⟨.polynomial 80, [64, 60, 4, 61, 52], ⟨148, true, (133569/1000000)⟩⟩, ⟨.polynomial 31, [68, 38, 66, 6, 35, 64, 57], ⟨467, true, (135877/1000000)⟩⟩, ⟨.polynomial 32, [67, 6, 8, 65, 5, 39, 58], ⟨678, true, (133843/1000000)⟩⟩]
def state77 : List Endpoint := [⟨678, true, (133843/1000000)⟩, ⟨467, true, (135877/1000000)⟩, ⟨148, true, (133569/1000000)⟩, ⟨189, true, (11257/100000)⟩, ⟨129, true, (104431/1000000)⟩, ⟨126, true, (45499/250000)⟩, ⟨268, true, (1593/15625)⟩, ⟨138, true, (462279/1000000)⟩] ++ state76
theorem checked77 : replayWithCorners facts clauses state76 steps77 = some state77 := by
  decide +kernel

def kept78 : List Endpoint := [⟨678, true, (133843/1000000)⟩, ⟨467, true, (135877/1000000)⟩, ⟨148, true, (133569/1000000)⟩, ⟨189, true, (11257/100000)⟩, ⟨126, true, (45499/250000)⟩, ⟨268, true, (1593/15625)⟩, ⟨239, true, (2307/6250)⟩, ⟨18, true, (16303/40000)⟩, ⟨38, true, (79547/250000)⟩, ⟨13, true, (14199/40000)⟩, ⟨289, true, (176891/250000)⟩, ⟨128, true, (731803/1000000)⟩, ⟨249, true, (176891/250000)⟩, ⟨124, true, (731803/1000000)⟩, ⟨579, true, (37531/250000)⟩, ⟨167, true, (131953/1000000)⟩, ⟨127, true, (238349/1000000)⟩, ⟨247, false, (248343/500000)⟩, ⟨138, false, (69/100)⟩, ⟨128, false, (369080190727/440000000000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨237, true, (279/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked78 : references state77 [0, 1, 2, 3, 5, 6, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 26, 54, 56, 61, 62, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 76, 77] = some kept78 := by decide +kernel

def steps78 : List Step := [⟨.polynomial 39, [28, 3, 22, 11, 6, 20, 18], ⟨279, true, (96951/500000)⟩⟩, ⟨.polynomial 47, [30, 5, 24], ⟨123, true, (91999/250000)⟩⟩, ⟨.polynomial 97, [28, 1, 16], ⟨259, true, (218513/500000)⟩⟩, ⟨.polynomial 53, [28, 8, 3], ⟨278, true, (65759/200000)⟩⟩, ⟨.polynomial 56, [19, 24, 4], ⟨168, true, (89699/250000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 2,9, true⟩, [22, 6, 30, 32, 17, 4], ⟨269, true, (168791/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 7, 4,1, false⟩, [25, 26, 2, 22, 19, 8], ⟨147, true, (7443/62500)⟩⟩]
def state78 : List Endpoint := [⟨147, true, (7443/62500)⟩, ⟨269, true, (168791/1000000)⟩, ⟨168, true, (89699/250000)⟩, ⟨278, true, (65759/200000)⟩, ⟨259, true, (218513/500000)⟩, ⟨123, true, (91999/250000)⟩, ⟨279, true, (96951/500000)⟩] ++ kept78
theorem checked78 : replayWithCorners facts clauses kept78 steps78 = some state78 := by
  decide +kernel

def factor0 : Polynomial := [(1,[2, 11]), (-1,[0, 2]), (1,[0, 10]), ((-79547/250000),[])]
def factor1 : Polynomial := [(1,[2, 5]), (-1,[0, 2]), ((-14199/40000),[])]
def factor2 : Polynomial := [(1,[5, 10]), (-1,[0, 10]), ((-16303/40000),[])]
def factor3 : Polynomial := [(1,[2, 5]), (-1,[1, 5]), ((-91999/250000),[])]
def factor4 : Polynomial := [(1,[10, 13]), (-1,[1, 13]), (-1,[11, 12]), (1,[1, 11]), ((-176891/250000),[])]
def factor5 : Polynomial := [(1,[1, 11]), (1,[5, 10]), (-1,[1, 5]), ((-731803/1000000),[])]
def factor6 : Polynomial := [(1,[4, 13]), (-1,[1, 13]), (-1,[12]), (1,[1]), ((-218513/500000),[])]
def factor7 : Polynomial := [(-1,[11]), (1,[2, 11]), (1,[3, 10]), (-1,[2, 3]), ((-93/1000),[])]
def factor8 : Polynomial := [(1,[4, 13]), (1,[5, 12]), (-1,[4, 5]), (-1,[12]), ((-93/1000),[])]
def factor9 : Polynomial := [(1,[2, 7]), (-1,[1, 7]), ((-93/1000),[])]
def factor10 : Polynomial := [(-1,[2, 7]), (-1,[5, 6]), (1,[2, 5]), ((-93/1000),[])]
def factor11 : Polynomial := [(1,[6, 13]), (-1,[1, 13]), (-1,[7, 12]), (1,[1, 7]), ((-168791/1000000),[])]
def factor12 : Polynomial := [(1,[2, 9]), (-1,[1, 9]), ((-279/1000),[])]
def factor13 : Polynomial := [(1,[8, 13]), (-1,[1, 13]), (-1,[9, 12]), (1,[1, 9]), ((-96951/500000),[])]
def factor14 : Polynomial := [(-1,[9]), (-1,[5, 8]), (1,[5]), (1,[3, 8]), ((-7443/62500),[])]
def factor15 : Polynomial := [(1,[6, 11]), (-1,[0, 6]), (-1,[7, 10]), (1,[0, 10]), ((-93/1000),[])]
def factor16 : Polynomial := [(1,[8, 11]), (-1,[5, 8]), (-1,[9, 10]), (1,[5, 10]), ((-93/1000),[])]
def factor17 : Polynomial := [(1,[6, 11]), (-1,[5, 6]), (-1,[7, 10]), (1,[5, 10]), ((-89699/250000),[])]
def factor18 : Polynomial := [(-1,[8, 11]), (1,[1, 11]), (1,[9, 10]), (-1,[1, 9]), ((-65759/200000),[])]
def factor19 : Polynomial := [(1,[4, 9]), (-1,[1, 9]), (-1,[8]), (1,[1]), ((-93/1000),[])]
def factor20 : Polynomial := [(1,[2]),(-1,[4])]
def factor21 : Polynomial := [(1,[0, 2]), (-1,[0, 1]), ((-93/1000),[])]
def factor22 : Polynomial := [(1,[4]), (-1,[12]), (-1,[4, 5]), (1,[5, 12]), ((-93/1000),[])]
def factor23 : Polynomial := [(1,[5, 12]), (-1,[0, 12]), ((-93/1000),[])]
def factor24 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor25 : Polynomial := [(1,[4]),(-1,[3])]
def factor26 : Polynomial := [(1,[3]),(-1,[3,1]),(-93/250,[])]
def factor27 : Polynomial := [(-1,[0, 1]), (1,[0, 2]), ((-93/1000),[])]
def factor28 : Polynomial := [(1,[6, 9]), (-1,[1, 9]), (-1,[7, 8]), (1,[1, 7]), ((-93/1000),[])]
def factor29 : Polynomial := [(1,[8, 13]), (-1,[2, 13]), (-1,[9, 12]), (1,[2, 9]), ((-93/1000),[])]
def factor30 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor31 : Polynomial := [(1,[5, 12]), (-1,[0, 12]), ((-93/1000),[])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13, factor14, factor15, factor16, factor17, factor18, factor19, factor20, factor21, factor22, factor23, factor24, factor25, factor26, factor27, factor28, factor29, factor30, factor31]
theorem coordinateFactors_hold (p : MixedPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state78, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
  · have he := hb (⟨38, true, (79547/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,8) true hs (by decide) (by decide +kernel)
    change (((79547/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,8)) at he
    rw [← hsg] at he
    unfold factor0
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨13, true, (14199/40000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,1) true hs (by decide) (by decide +kernel)
    change (((14199/40000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,1)) at he
    rw [← hsg] at he
    unfold factor1
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨18, true, (16303/40000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,8) false hs (by decide) (by decide +kernel)
    change (((16303/40000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,8)) at he
    rw [← hsg] at he
    unfold factor2
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨123, true, (91999/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,1) true hs (by decide) (by decide +kernel)
    change (((91999/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,1)) at he
    rw [← hsg] at he
    unfold factor3
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨289, true, (176891/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,8,9) true hs (by decide) (by decide +kernel)
    change (((176891/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,8,9)) at he
    rw [← hsg] at he
    unfold factor4
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨128, true, (731803/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,1,8) false hs (by decide) (by decide +kernel)
    change (((731803/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,1,8)) at he
    rw [← hsg] at he
    unfold factor5
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨259, true, (218513/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,5,9) true hs (by decide) (by decide +kernel)
    change (((218513/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,5,9)) at he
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
  · have he := hb (⟨269, true, (168791/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,6,9) true hs (by decide) (by decide +kernel)
    change (((168791/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,6,9)) at he
    rw [← hsg] at he
    unfold factor11
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨237, true, (279/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,7) true hs (by decide) (by decide +kernel)
    change (((279/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,7)) at he
    rw [← hsg] at he
    unfold factor12
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨279, true, (96951/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,7,9) true hs (by decide) (by decide +kernel)
    change (((96951/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,7,9)) at he
    rw [← hsg] at he
    unfold factor13
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨147, true, (7443/62500)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,7) true hs (by decide) (by decide +kernel)
    change (((7443/62500):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,7)) at he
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
  · have he := hb (⟨178, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (1,7,8) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (1,7,8)) at he
    rw [← hsg] at he
    unfold factor16
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨168, true, (89699/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (1,6,8) true hs (by decide) (by decide +kernel)
    change (((89699/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (1,6,8)) at he
    rw [← hsg] at he
    unfold factor17
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨278, true, (65759/200000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,7,8) false hs (by decide) (by decide +kernel)
    change (((65759/200000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,7,8)) at he
    rw [← hsg] at he
    unfold factor18
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨257, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,5,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,5,7)) at he
    rw [← hsg] at he
    unfold factor19
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.2.2
    unfold factor20
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.projected_budgets.2.t2
    unfold factor21
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t7
    unfold factor22
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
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
  · have he := p.contact_order
    unfold factor25
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.simple_cap_costs.1
    unfold factor26
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    nlinarith only [he]
  · have he := hb (⟨23, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,3) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,3)) at he
    rw [← hsg] at he
    unfold factor27
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨267, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,6,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,6,7)) at he
    rw [← hsg] at he
    unfold factor28
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨379, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,7,9) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,7,9)) at he
    rw [← hsg] at he
    unfold factor29
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨12, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,1) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,1)) at he
    rw [← hsg] at he
    unfold factor30
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨19, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,9)) at he
    rw [← hsg] at he
    unfold factor31
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]

def terminalBox : Box := [((126589/1000000),(461633/1000000)), ((124527/1000000),(88001/200000)), ((561419/1000000),(859049/1000000)), ((424913/1000000),(859049/1000000)), ((561419/1000000),(859049/1000000)), ((188499/250000),(873411/1000000)), ((149173/500000),(628157/1000000)), ((126589/1000000),(426009/1000000)), ((332011/1000000),(158527/250000)), ((10581/25000),(681767/1000000)), ((879899/1000000),1), ((5033/25000),(31657/55000)), ((124527/1000000),(84819/200000)), ((897531/1000000),1)]

def box0 : Box := [((124031/1000000),(234197/500000)), ((4947/40000),(226671/500000)), ((16993/31250),(873443/1000000)), ((849/2000),(873443/1000000)), ((249601/500000),(873443/1000000)), ((15077/20000),(875969/1000000)), ((268911/1000000),(321801/500000)), ((124031/1000000),(455549/1000000)), ((278943/1000000),(696347/1000000)), ((74423/200000),(195569/250000)), ((831239/1000000),1), ((157253/1000000),(31657/55000)), ((4947/40000),(124489/250000)), ((807421/1000000),1)]
def cutGroup0 : List Cut := [⟨0,11,true,(157253/1000000)⟩, ⟨1,0,false,(469561/1000000)⟩, ⟨2,0,false,(234197/500000)⟩, ⟨3,1,false,(226671/500000)⟩, ⟨3,2,true,(16993/31250)⟩, ⟨4,10,true,(831239/1000000)⟩, ⟨4,13,true,(807421/1000000)⟩, ⟨5,5,true,(15077/20000)⟩]
theorem cutCheck0 : refineBox coordinateFactors BoundsRpmmpmpppmp.Stage1.terminalBox cutGroup0 = some box0 := by
  decide +kernel

def box1 : Box := [((124031/1000000),(234197/500000)), ((4947/40000),(226671/500000)), ((16993/31250),(870147/1000000)), ((849/2000),(873443/1000000)), ((560701/1000000),(873443/1000000)), ((15077/20000),(875969/1000000)), ((146233/500000),(640221/1000000)), ((62293/500000),(455549/1000000)), ((278943/1000000),(696347/1000000)), ((74423/200000),(195569/250000)), ((877831/1000000),1), ((157253/1000000),(31657/55000)), ((4947/40000),(436417/1000000)), ((447589/500000),1)]
def cutGroup1 : List Cut := [⟨5,10,true,(877831/1000000)⟩, ⟨6,4,true,(560701/1000000)⟩, ⟨6,12,false,(436417/1000000)⟩, ⟨7,2,false,(870147/1000000)⟩, ⟨8,13,true,(447589/500000)⟩, ⟨9,7,true,(62293/500000)⟩, ⟨10,6,false,(640221/1000000)⟩, ⟨11,6,true,(146233/500000)⟩]
theorem cutCheck1 : refineBox coordinateFactors box0 cutGroup1 = some box1 := by
  decide +kernel

def box2 : Box := [((124031/1000000),(234197/500000)), ((4947/40000),(226671/500000)), ((16993/31250),(870147/1000000)), ((849/2000),(873443/1000000)), ((560701/1000000),(873443/1000000)), ((15077/20000),(875969/1000000)), ((146233/500000),(640221/1000000)), ((62293/500000),(10733/25000)), ((317577/1000000),(649193/1000000)), ((51249/125000),(687573/1000000)), ((877831/1000000),1), ((157253/1000000),(31657/55000)), ((4947/40000),(436417/1000000)), ((447589/500000),1)]
def cutGroup2 : List Cut := [⟨12,9,true,(186879/500000)⟩, ⟨13,8,true,(317577/1000000)⟩, ⟨14,9,false,(756079/1000000)⟩, ⟨15,7,false,(222009/500000)⟩, ⟨16,9,false,(687573/1000000)⟩, ⟨17,7,false,(10733/25000)⟩, ⟨18,9,true,(51249/125000)⟩, ⟨19,8,false,(649193/1000000)⟩]
theorem cutCheck2 : refineBox coordinateFactors box1 cutGroup2 = some box2 := by
  decide +kernel

def box3 : Box := [((62293/500000),(234197/500000)), ((123863/1000000),(226671/500000)), ((560701/1000000),(870147/1000000)), ((424591/1000000),(870147/1000000)), ((560701/1000000),(870147/1000000)), ((15077/20000),(437707/500000)), ((146233/500000),(640221/1000000)), ((62293/500000),(10733/25000)), ((317577/1000000),(649193/1000000)), ((51249/125000),(687573/1000000)), ((877831/1000000),1), ((157253/1000000),(31657/55000)), ((123863/1000000),(436417/1000000)), ((447589/500000),1)]
def cutGroup3 : List Cut := [⟨20,2,true,(560701/1000000)⟩, ⟨20,4,false,(870147/1000000)⟩, ⟨21,0,true,(62293/500000)⟩, ⟨22,5,false,(437707/500000)⟩, ⟨23,12,true,(123863/1000000)⟩, ⟨24,1,true,(123863/1000000)⟩, ⟨25,3,false,(870147/1000000)⟩, ⟨26,3,true,(424591/1000000)⟩]
theorem cutCheck3 : refineBox coordinateFactors box2 cutGroup3 = some box3 := by
  decide +kernel

def box4 : Box := [((124617/1000000),(233733/500000)), ((123863/1000000),(22489/50000)), ((560701/1000000),(870147/1000000)), ((424591/1000000),(870147/1000000)), ((560889/1000000),(870147/1000000)), ((23559/31250),(437707/500000)), ((146233/500000),(640221/1000000)), ((62293/500000),(10733/25000)), ((317577/1000000),(649193/1000000)), ((51249/125000),(687573/1000000)), ((439187/500000),1), ((25063/125000),(31657/55000)), ((123863/1000000),(433121/1000000)), ((447589/500000),1)]
def cutGroup4 : List Cut := [⟨27,0,true,(124617/1000000)⟩, ⟨0,11,true,(25063/125000)⟩, ⟨1,0,false,(233733/500000)⟩, ⟨3,1,false,(22489/50000)⟩, ⟨5,5,true,(23559/31250)⟩, ⟨5,10,true,(439187/500000)⟩, ⟨6,4,true,(560889/1000000)⟩, ⟨6,12,false,(433121/1000000)⟩]
theorem cutCheck4 : refineBox coordinateFactors box3 cutGroup4 = some box4 := by
  decide +kernel

def box5 : Box := [((124617/1000000),(233733/500000)), ((123863/1000000),(22489/50000)), ((560701/1000000),(861121/1000000)), ((424591/1000000),(870147/1000000)), ((560889/1000000),(870147/1000000)), ((23559/31250),(875383/1000000)), ((147347/500000),(315397/500000)), ((126143/1000000),(10733/25000)), ((63553/200000),(649193/1000000)), ((51249/125000),(687573/1000000)), ((439187/500000),1), ((25063/125000),(31657/55000)), ((123863/1000000),(433121/1000000)), ((895799/1000000),1)]
def cutGroup5 : List Cut := [⟨7,2,false,(861121/1000000)⟩, ⟨8,5,false,(875383/1000000)⟩, ⟨8,13,true,(895799/1000000)⟩, ⟨9,7,true,(126143/1000000)⟩, ⟨10,6,false,(315397/500000)⟩, ⟨11,6,true,(146327/500000)⟩, ⟨13,8,true,(63553/200000)⟩, ⟨28,6,true,(147347/500000)⟩]
theorem cutCheck5 : refineBox coordinateFactors box4 cutGroup5 = some box5 := by
  decide +kernel

def box6 : Box := [((126143/1000000),(233733/500000)), ((123863/1000000),(22489/50000)), ((560889/1000000),(861121/1000000)), ((424591/1000000),(870147/1000000)), ((560889/1000000),(861121/1000000)), ((23559/31250),(875383/1000000)), ((147347/500000),(315397/500000)), ((126143/1000000),(214119/500000)), ((164611/500000),(322089/500000)), ((211137/500000),(341841/500000)), ((439187/500000),1), ((25063/125000),(31657/55000)), ((123863/1000000),(433121/1000000)), ((895799/1000000),1)]
def cutGroup6 : List Cut := [⟨29,8,true,(164611/500000)⟩, ⟨16,9,false,(341841/500000)⟩, ⟨17,7,false,(214119/500000)⟩, ⟨18,9,true,(211137/500000)⟩, ⟨19,8,false,(322089/500000)⟩, ⟨20,2,true,(560889/1000000)⟩, ⟨20,4,false,(861121/1000000)⟩, ⟨21,0,true,(126143/1000000)⟩]
theorem cutCheck6 : refineBox coordinateFactors box5 cutGroup6 = some box6 := by
  decide +kernel

def box7 : Box := [((126231/1000000),(233733/500000)), ((124393/1000000),(22489/50000)), ((560889/1000000),(861121/1000000)), ((424841/1000000),(861121/1000000)), ((560889/1000000),(861121/1000000)), ((23559/31250),(873857/1000000)), ((147347/500000),(315397/500000)), ((126143/1000000),(214119/500000)), ((164611/500000),(322089/500000)), ((211137/500000),(341841/500000)), ((439187/500000),1), ((5033/25000),(31657/55000)), ((124379/1000000),(433121/1000000)), ((895799/1000000),1)]
def cutGroup7 : List Cut := [⟨22,5,false,(873857/1000000)⟩, ⟨23,12,true,(124379/1000000)⟩, ⟨24,1,true,(124379/1000000)⟩, ⟨25,3,false,(861121/1000000)⟩, ⟨26,3,true,(424841/1000000)⟩, ⟨27,0,true,(126231/1000000)⟩, ⟨30,1,true,(124393/1000000)⟩, ⟨0,11,true,(5033/25000)⟩]
theorem cutCheck7 : refineBox coordinateFactors box6 cutGroup7 = some box7 := by
  decide +kernel

def box8 : Box := [((126231/1000000),(461633/1000000)), ((124393/1000000),(88001/200000)), ((560889/1000000),(859049/1000000)), ((424841/1000000),(861121/1000000)), ((561419/1000000),(861121/1000000)), ((188499/250000),(873857/1000000)), ((147347/500000),(315397/500000)), ((126143/1000000),(214119/500000)), ((164611/500000),(322089/500000)), ((211137/500000),(341841/500000)), ((879899/1000000),1), ((5033/25000),(31657/55000)), ((124393/1000000),(84819/200000)), ((895799/1000000),1)]
def cutGroup8 : List Cut := [⟨1,0,false,(461633/1000000)⟩, ⟨31,12,true,(124393/1000000)⟩, ⟨3,1,false,(88001/200000)⟩, ⟨5,5,true,(188499/250000)⟩, ⟨5,10,true,(879899/1000000)⟩, ⟨6,4,true,(561419/1000000)⟩, ⟨6,12,false,(84819/200000)⟩, ⟨7,2,false,(859049/1000000)⟩]
theorem cutCheck8 : refineBox coordinateFactors box7 cutGroup8 = some box8 := by
  decide +kernel

def box9 : Box := [((126231/1000000),(461633/1000000)), ((124393/1000000),(88001/200000)), ((560889/1000000),(859049/1000000)), ((424841/1000000),(861121/1000000)), ((561419/1000000),(861121/1000000)), ((188499/250000),(873767/1000000)), ((149173/500000),(628157/1000000)), ((126589/1000000),(426009/1000000)), ((332011/1000000),(322089/500000)), ((211137/500000),(681767/1000000)), ((879899/1000000),1), ((5033/25000),(31657/55000)), ((124393/1000000),(84819/200000)), ((897531/1000000),1)]
def cutGroup9 : List Cut := [⟨8,5,false,(873767/1000000)⟩, ⟨8,13,true,(897531/1000000)⟩, ⟨9,7,true,(126589/1000000)⟩, ⟨10,6,false,(628157/1000000)⟩, ⟨28,6,true,(149173/500000)⟩, ⟨29,8,true,(332011/1000000)⟩, ⟨16,9,false,(681767/1000000)⟩, ⟨17,7,false,(426009/1000000)⟩]
theorem cutCheck9 : refineBox coordinateFactors box8 cutGroup9 = some box9 := by
  decide +kernel

def box10 : Box := [((126589/1000000),(461633/1000000)), ((124527/1000000),(88001/200000)), ((561419/1000000),(859049/1000000)), ((424841/1000000),(861121/1000000)), ((561419/1000000),(859049/1000000)), ((188499/250000),(873411/1000000)), ((149173/500000),(628157/1000000)), ((126589/1000000),(426009/1000000)), ((332011/1000000),(158527/250000)), ((10581/25000),(681767/1000000)), ((879899/1000000),1), ((5033/25000),(31657/55000)), ((124527/1000000),(84819/200000)), ((897531/1000000),1)]
def cutGroup10 : List Cut := [⟨18,9,true,(10581/25000)⟩, ⟨19,8,false,(158527/250000)⟩, ⟨20,2,true,(561419/1000000)⟩, ⟨20,4,false,(859049/1000000)⟩, ⟨21,0,true,(126589/1000000)⟩, ⟨22,5,false,(873411/1000000)⟩, ⟨23,12,true,(124527/1000000)⟩, ⟨24,1,true,(124527/1000000)⟩]
theorem cutCheck10 : refineBox coordinateFactors box9 cutGroup10 = some box10 := by
  decide +kernel

def cutGroup11 : List Cut := [⟨25,3,false,(859049/1000000)⟩, ⟨26,3,true,(424913/1000000)⟩]
theorem cutCheck11 : refineBox coordinateFactors box10 cutGroup11 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : MixedPlacement a h b c e f X) (hbox : BoundsRpmmpmpppmp.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state78, e.Holds (areaVars W)) :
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
    (hHQR : OrientHolds true (Bracket.eval W (1,7,8))) : terminalBox.Holds (coords a h b c e f X) := by
  have hs := signs_hold p hc hbox hEHQ hAFP hAFQ hACP hAEP hAEQ hAPR hBEP hBFP hCQS hHQR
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
  have hstate14 := replayWithCorners_sound hs hx hr hstate13 checked14
  have hkept15 := retain_endpoints hstate14 retainChecked15
  have hstate15 := replayWithCorners_sound hs hx hr hkept15 checked15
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
  have hkept37 := retain_endpoints hstate36 retainChecked37
  have hstate37 := replayWithCorners_sound hs hx hr hkept37 checked37
  have hstate38 := replayWithCorners_sound hs hx hr hstate37 checked38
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
  have hstate58 := replayWithCorners_sound hs hx hr hstate57 checked58
  have hkept59 := retain_endpoints hstate58 retainChecked59
  have hstate59 := replayWithCorners_sound hs hx hr hkept59 checked59
  have hstate60 := replayWithCorners_sound hs hx hr hstate59 checked60
  have hstate61 := replayWithCorners_sound hs hx hr hstate60 checked61
  have hstate62 := replayWithCorners_sound hs hx hr hstate61 checked62
  have hkept63 := retain_endpoints hstate62 retainChecked63
  have hstate63 := replayWithCorners_sound hs hx hr hkept63 checked63
  have hstate64 := replayWithCorners_sound hs hx hr hstate63 checked64
  have hstate65 := replayWithCorners_sound hs hx hr hstate64 checked65
  have hstate66 := replayWithCorners_sound hs hx hr hstate65 checked66
  have hstate67 := replayWithCorners_sound hs hx hr hstate66 checked67
  have hkept68 := retain_endpoints hstate67 retainChecked68
  have hstate68 := replayWithCorners_sound hs hx hr hkept68 checked68
  have hstate69 := replayWithCorners_sound hs hx hr hstate68 checked69
  have hstate70 := replayWithCorners_sound hs hx hr hstate69 checked70
  have hstate71 := replayWithCorners_sound hs hx hr hstate70 checked71
  have hkept72 := retain_endpoints hstate71 retainChecked72
  have hstate72 := replayWithCorners_sound hs hx hr hkept72 checked72
  have hstate73 := replayWithCorners_sound hs hx hr hstate72 checked73
  have hstate74 := replayWithCorners_sound hs hx hr hstate73 checked74
  have hkept75 := retain_endpoints hstate74 retainChecked75
  have hstate75 := replayWithCorners_sound hs hx hr hkept75 checked75
  have hstate76 := replayWithCorners_sound hs hx hr hstate75 checked76
  have hstate77 := replayWithCorners_sound hs hx hr hstate76 checked77
  have hkept78 := retain_endpoints hstate77 retainChecked78
  have hstate78 := replayWithCorners_sound hs hx hr hkept78 checked78
  exact coordinate_bounds p hbox hs hstate78


end Stage0

namespace Stage1

def facts : List SFact := [Bracket.fact (5,2,7) false, Bracket.fact (7,9,8) false, Bracket.fact (6,9,3) false, Bracket.fact (7,8,0) false, Bracket.fact (6,8,2) false, Bracket.fact (6,8,9) true, Bracket.fact (1,6,8) true, Bracket.fact (5,7,8) true, Bracket.fact (5,6,8) true, Bracket.fact (4,7,9) false, Bracket.fact (4,6,9) false, Bracket.fact (4,1,6) true, Bracket.fact (2,7,8) false, Bracket.fact (2,1,7) false, Bracket.fact (2,4,7) true, Bracket.fact (0,7,9) true, Bracket.fact (0,6,9) true, Bracket.fact (0,3,7) true, Bracket.fact (4,1,7) true, Bracket.fact (0,5,6) false, Bracket.fact (0,5,7) false, Bracket.fact (0,3,6) true, Bracket.fact (0,4,6) false, Bracket.fact (0,4,7) true, Bracket.fact (0,6,8) true, Bracket.fact (2,4,6) true, Bracket.fact (2,5,6) false, Bracket.fact (3,7,9) true, Bracket.fact (1,7,8) true] ++ base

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
    (hHQR : OrientHolds true (Bracket.eval W (1,7,8))) : AllHold (SFact.Holds W) facts := by
  have hP := p.lower_in_radial_octagon
  have hQ := p.upper_in_radial_octagon
  let tb0 := Bracket.fact (4,1,7) true :: Bracket.fact (0,5,6) false :: Bracket.fact (0,5,7) false :: Bracket.fact (0,3,6) true :: Bracket.fact (0,4,6) false :: Bracket.fact (0,4,7) true :: Bracket.fact (0,6,8) true :: Bracket.fact (2,4,6) true :: Bracket.fact (2,5,6) false :: Bracket.fact (3,7,9) true :: Bracket.fact (1,7,8) true :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) true hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) false hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,7) false hAFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,3,6) true hACP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,6) false hAEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,7) true hAEQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,8) true hAPR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,4,6) true hBEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,5,6) false hBFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,7,9) true hCQS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (1,7,8) true hHQR, base_holds p hc⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  have hf0 : SFact.Holds W (Bracket.fact (0,3,7) true) := by
    apply Bracket.fact_intro (0,3,7) true
    have hl := p.domain.abs_clearance (a := 0) (b := 3) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 7 false
            [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((-60142882853/500000000000))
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
            [(-1,[6, 13]), (1,[0, 6]), (1,[7, 12]), (-1,[0, 12])] ((-12878117129/125000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb2 := (Bracket.fact (0,6,9) true) :: tb1
  have ht2 : AllHold (SFact.Holds W) tb2 :=
    List.forall_mem_cons.mpr ⟨hf1,ht1⟩
  have hf2 : SFact.Holds W (Bracket.fact (0,7,9) true) := by
    apply Bracket.fact_intro (0,7,9) true
    have hl := p.domain.abs_clearance (a := 0) (b := 7) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 7 9 false
            [(-1,[8, 13]), (1,[0, 8]), (1,[9, 12]), (-1,[0, 12])] ((-5128252613/250000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb3 := (Bracket.fact (0,7,9) true) :: tb2
  have ht3 : AllHold (SFact.Holds W) tb3 :=
    List.forall_mem_cons.mpr ⟨hf2,ht2⟩
  have hf3 : SFact.Holds W (Bracket.fact (2,4,7) true) := by
    apply Bracket.fact_intro (2,4,7) true
    have hl := p.domain.abs_clearance (a := 2) (b := 4) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 7 false
            [(-1,[9]), (1,[1, 9]), (1,[3, 8]), (-1,[1, 3])] ((67219855949/1000000000000))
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
            [(-1,[1, 9]), (-1,[5, 8]), (1,[1, 5])] ((-45952284333/500000000000))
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
            [(1,[8, 11]), (-1,[1, 11]), (-1,[9, 10]), (1,[1, 9])] ((-7259473867/275000000000))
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
            [(1,[7]), (1,[5, 6]), (-1,[5]), (-1,[3, 6])] ((-121271209969/1000000000000))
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
            [(1,[6, 13]), (-1,[3, 6]), (-1,[13]), (-1,[7, 12]), (1,[7]), (1,[3, 12])] ((-87390088283/500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb8 := (Bracket.fact (4,6,9) false) :: tb7
  have ht8 : AllHold (SFact.Holds W) tb8 :=
    List.forall_mem_cons.mpr ⟨hf7,ht7⟩
  have hf8 : SFact.Holds W (Bracket.fact (4,7,9) false) := by
    apply Bracket.fact_intro (4,7,9) false
    have hl := p.domain.abs_clearance (a := 4) (b := 7) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 7 9 true
            [(1,[8, 13]), (-1,[3, 8]), (-1,[13]), (-1,[9, 12]), (1,[9]), (1,[3, 12])] ((25970798343/500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb9 := (Bracket.fact (4,7,9) false) :: tb8
  have ht9 : AllHold (SFact.Holds W) tb9 :=
    List.forall_mem_cons.mpr ⟨hf8,ht8⟩
  have hf9 : SFact.Holds W (Bracket.fact (5,6,8) true) := by
    apply Bracket.fact_intro (5,6,8) true
    have hl := p.domain.abs_clearance (a := 5) (b := 6) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 6 8 false
            [(-1,[6, 11]), (1,[6]), (1,[4, 11]), (1,[7, 10]), (-1,[4, 7]), (-1,[10])] ((-24191744541/220000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb10 := (Bracket.fact (5,6,8) true) :: tb9
  have ht10 : AllHold (SFact.Holds W) tb10 :=
    List.forall_mem_cons.mpr ⟨hf9,ht9⟩
  have hf10 : SFact.Holds W (Bracket.fact (5,7,8) true) := by
    apply Bracket.fact_intro (5,7,8) true
    have hl := p.domain.abs_clearance (a := 5) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 7 8 false
            [(-1,[8, 11]), (1,[8]), (1,[4, 11]), (1,[9, 10]), (-1,[4, 9]), (-1,[10])] ((-1082389883/25000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb11 := (Bracket.fact (5,7,8) true) :: tb10
  have ht11 : AllHold (SFact.Holds W) tb11 :=
    List.forall_mem_cons.mpr ⟨hf10,ht10⟩
  have hf11 : SFact.Holds W (Bracket.fact (1,6,8) true) := by
    apply Bracket.fact_intro (1,6,8) true
    have hl := p.domain.abs_clearance (a := 1) (b := 6) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 1 6 8 false
            [(-1,[6, 11]), (1,[5, 6]), (1,[7, 10]), (-1,[5, 10])] ((58571864819/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb12 := (Bracket.fact (1,6,8) true) :: tb11
  have ht12 : AllHold (SFact.Holds W) tb12 :=
    List.forall_mem_cons.mpr ⟨hf11,ht11⟩
  have hf12 : SFact.Holds W (Bracket.fact (6,8,9) true) := by
    apply Bracket.fact_intro (6,8,9) true
    have hl := p.domain.abs_clearance (a := 6) (b := 8) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 6 8 9 false
            [(-1,[10, 13]), (1,[7, 10]), (1,[6, 13]), (1,[11, 12]), (-1,[6, 11]), (-1,[7, 12])] ((-2770885127/500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb13 := (Bracket.fact (6,8,9) true) :: tb12
  have ht13 : AllHold (SFact.Holds W) tb13 :=
    List.forall_mem_cons.mpr ⟨hf12,ht12⟩
  let tb17 := (Bracket.fact (7,9,8) false) :: (Bracket.fact (6,9,3) false) :: (Bracket.fact (7,8,0) false) :: (Bracket.fact (6,8,2) false) :: tb13
  have ht17 : AllHold (SFact.Holds W) tb17 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨1, .central false, .hull 2, .hull 3, false, false⟩, ⟨0, .central true, .hull 3, .hull 4, false, false⟩, ⟨2, .central false, .hull 4, .hull 5, false, false⟩, ⟨3, .central true, .hull 3, .hull 4, false, false⟩]) ht13 (by rfl)
  have hf17 : SFact.Holds W (Bracket.fact (5,2,7) false) := by
    apply Bracket.fact_intro (5,2,7) false
    change sarea (W 5) (W 2) (W 7) < 0
    by_contra! hn
    have hne := p.actual_noncollinear 5 2 7 (by decide) (by decide) (by decide)
    have hp : OrientHolds true (Bracket.eval W (5,2,7)) :=
      lt_of_le_of_ne hn hne.symm
    let ts := (Bracket.fact (5,2,7) true) :: tb17
    have hts : AllHold (SFact.Holds W) ts :=
      List.forall_mem_cons.mpr ⟨Bracket.fact_intro (5,2,7) true hp,ht17⟩
    have hl := p.domain.triangle_checked (t := (2,4,5)) (sg := true) (ps := [6, 7]) hts (by decide +kernel)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 5 true
          [(1,[]), (-1,[1]), (-1,[3, 4]), (1,[1, 3])] ((172457977401/250000000000))
          (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
          (by decide +kernel) (by decide +kernel) hbox
    norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,sgArea,quadArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hl hu
    nlinarith only [hl,hu]
  let tb18 := (Bracket.fact (5,2,7) false) :: tb17
  have ht18 : AllHold (SFact.Holds W) tb18 :=
    List.forall_mem_cons.mpr ⟨hf17,ht17⟩
  exact ht18

def seeds : List Endpoint := [⟨389, false, (69/100)⟩, ⟨138, false, (69/100)⟩, ⟨359, false, (367261/500000)⟩, ⟨358, false, (438581/1000000)⟩, ⟨135, false, (859049/1000000)⟩, ⟨349, false, (203473158927/250000000000)⟩, ⟨345, false, (438581/1000000)⟩, ⟨289, false, (875473/1000000)⟩, ⟨128, false, (9199555480233/11000000000000)⟩, ⟨259, false, (367261/500000)⟩, ⟨125, false, (201500659771/250000000000)⟩, ⟨249, false, (875473/1000000)⟩, ⟨247, false, (508705951899/1000000000000)⟩, ⟨124, false, (435811271613/500000000000)⟩, ⟨245, false, (172457977401/250000000000)⟩, ⟨237, false, (250386430187/500000000000)⟩, ⟨123, false, (320769797271/500000000000)⟩, ⟨235, false, (367261/500000)⟩, ⟨15, false, (320778346139/500000000000)⟩, ⟨14, false, (373411/500000)⟩, ⟨38, false, (6154726801413/11000000000000)⟩, ⟨37, false, (278598101667/500000000000)⟩, ⟨13, false, (320778346139/500000000000)⟩, ⟨35, false, (859049/1000000)⟩, ⟨28, false, (1125896309437/2200000000000)⟩, ⟨25, false, (158362384713/250000000000)⟩, ⟨24, false, (15912450677/25000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨568, true, (24191744541/220000000000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (76612936383/275000000000)⟩, ⟨157, true, (24445353399/200000000000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨456, true, (113449063733/1000000000000)⟩, ⟨145, true, (67326049839/500000000000)⟩, ⟨389, true, (279/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨139, true, (122304677877/1000000000000)⟩, ⟨138, true, (279/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (561419/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (471297577933/1000000000000)⟩, ⟨289, true, (347/500)⟩, ⟨278, true, (279/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨129, true, (111766842837/1000000000000)⟩, ⟨128, true, (347/500)⟩, ⟨259, true, (279/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨125, true, (28371363777/62500000000)⟩, ⟨249, true, (347/500)⟩, ⟨248, true, (93/1000)⟩, ⟨247, true, (279/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨239, true, (279/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (279/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨235, true, (279/1000)⟩, ⟨78, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (97067731993/1000000000000)⟩, ⟨58, true, (82680612657/220000000000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨39, true, (302207191853/1000000000000)⟩, ⟨38, true, (279/1000)⟩, ⟨37, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨35, true, (347/500)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : MixedPlacement a h b c e f X) (hbox : Stage0.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (3,8,9) true (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.2.2.2.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cap_seed hs (3,1,8) false (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.2.2.2.2.2.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cap_seed hs (3,5,9) true (367261/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 9 true
              [(1,[4, 13]), (-1,[2, 13]), (-1,[12]), (1,[2])] ((367261/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,8) false (438581/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 8 false
              [(-1,[4, 11]), (1,[2, 11]), (1,[10]), (-1,[2])] ((438581/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,1) true (859049/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 1 true
              [(1,[4, 5]), (-1,[2, 5]), (1,[2])] ((859049/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,9) true (203473158927/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 9 true
              [(1,[13]), (-1,[2, 13]), (-1,[3, 12]), (1,[2, 3])] ((203473158927/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,5) true (438581/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 5 true
              [(1,[]), (-1,[2]), (-1,[3, 4]), (1,[2, 3])] ((438581/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,8,9) true (875473/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 8 9 true
              [(1,[10, 13]), (-1,[1, 13]), (-1,[11, 12]), (1,[1, 11])] ((875473/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,1,8) false (9199555480233/11000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 1 8 false
              [(1,[1, 11]), (1,[5, 10]), (-1,[1, 5])] ((9199555480233/11000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,9) true (367261/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 5 9 true
              [(1,[4, 13]), (-1,[1, 13]), (-1,[12]), (1,[1])] ((367261/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,1) true (201500659771/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 5 1 true
              [(1,[4, 5]), (-1,[1, 5]), (1,[1])] ((201500659771/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,9) true (875473/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 9 true
              [(1,[13]), (-1,[1, 13]), (-1,[3, 12]), (1,[1, 3])] ((875473/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,7) true (508705951899/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 7 true
              [(1,[9]), (-1,[1, 9]), (-1,[3, 8]), (1,[1, 3])] ((508705951899/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,1) true (435811271613/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 1 true
              [(1,[5]), (-1,[1, 5]), (1,[1, 3])] ((435811271613/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,5) true (172457977401/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 5 true
              [(1,[]), (-1,[1]), (-1,[3, 4]), (1,[1, 3])] ((172457977401/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,7) true (250386430187/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 3 7 true
              [(1,[2, 9]), (-1,[1, 9])] ((250386430187/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,1) true (320769797271/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 3 1 true
              [(1,[2, 5]), (-1,[1, 5])] ((320769797271/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,5) true (367261/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 3 5 true
              [(1,[2]), (-1,[1])] ((367261/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,1) true (320778346139/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 5 1 true
              [(1,[4, 5]), (-1,[0, 4])] ((320778346139/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,1) true (373411/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 4 1 true
              [(1,[5]), (-1,[0])] ((373411/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,8) true (6154726801413/11000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 8 true
              [(1,[2, 11]), (-1,[0, 2]), (1,[0, 10])] ((6154726801413/11000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,7) true (278598101667/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 7 true
              [(1,[2, 9]), (-1,[0, 2]), (1,[0, 8])] ((278598101667/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,1) true (320778346139/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 1 true
              [(1,[2, 5]), (-1,[0, 2])] ((320778346139/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,5) true (859049/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 5 true
              [(1,[2]), (-1,[0, 2]), (1,[0, 4])] ((859049/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,8) true (1125896309437/2200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 8 true
              [(1,[1, 11]), (-1,[0, 1]), (1,[0, 10])] ((1125896309437/2200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,5) true (158362384713/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 5 true
              [(1,[1]), (-1,[0, 1]), (1,[0, 4])] ((158362384713/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,4) true (15912450677/25000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 4 true
              [(1,[1, 3]), (-1,[0, 1]), (1,[0])] ((15912450677/25000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cost_seed p.domain hs (6,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (5,6,8) true (24191744541/220000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 6 8 false
              [(-1,[6, 11]), (1,[6]), (1,[4, 11]), (1,[7, 10]), (-1,[4, 7]), (-1,[10])] ((-24191744541/220000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (5,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (5,1,8) true (76612936383/275000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 1 8 false
              [(1,[4, 11]), (1,[5, 10]), (-1,[4, 5]), (-1,[10])] ((-76612936383/275000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (5,1,7) true (24445353399/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 1 7 false
              [(1,[4, 9]), (1,[5, 8]), (-1,[4, 5]), (-1,[8])] ((-24445353399/200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (4,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (4,5,6) true (113449063733/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 5 6 false
              [(-1,[4, 7]), (1,[3, 4]), (1,[7]), (1,[6]), (-1,[]), (-1,[3, 6])] ((-113449063733/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (4,5,1) true (67326049839/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 5 1 false
              [(-1,[4, 5]), (1,[3, 4]), (1,[5]), (-1,[])] ((-67326049839/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,8,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,1,9) false (122304677877/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 1 9 true
              [(-1,[2, 13]), (-1,[5, 12]), (1,[2, 5])] ((-122304677877/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,1,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,5,1) true (561419/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 1 false
              [(-1,[4, 5]), (1,[2, 5]), (-1,[2])] ((-561419/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,4,1) true (471297577933/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 1 false
              [(-1,[5]), (1,[2, 5]), (-1,[2, 3])] ((-471297577933/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,8,9) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,7,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,1,9) false (111766842837/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 1 9 true
              [(-1,[1, 13]), (-1,[5, 12]), (1,[1, 5])] ((-111766842837/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,1,8) false [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,5,1) true (28371363777/62500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 5 1 false
              [(-1,[4, 5]), (1,[1, 5]), (-1,[1])] ((-28371363777/62500000000))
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
    cost_seed p.domain hs (2,3,5) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,1,7) false (97067731993/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 1 7 true
              [(-1,[5, 8]), (1,[0, 8])] ((-97067731993/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,5,8) false (82680612657/220000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 5 8 true
              [(1,[4, 11]), (-1,[0, 4]), (-1,[10]), (1,[0, 10])] ((-82680612657/220000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,3,9) true (302207191853/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 9 false
              [(-1,[2, 13]), (1,[0, 2]), (-1,[0, 12])] ((-302207191853/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,3,8) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,1) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,5) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def rel : Relation := Relation.fan (0,1,8) 7
def clause : Clause := [[(1,[18]), (-1,[17]), (-1,[178]), (-1,[78])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C0

namespace C1
def rel : Relation := Relation.fan (2,4,5) 6
def clause : Clause := [[(1,[245]), (-1,[246]), (-1,[456]), (-1,[256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.fan (2,5,8) 6
def clause : Clause := [[(1,[258]), (-1,[256]), (-1,[568]), (-1,[268])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.fan (2,1,8) 7
def clause : Clause := [[(1,[128]), (-1,[127]), (-1,[178]), (-1,[278])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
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
def rel : Relation := Relation.plucker ⟨3,0,5,1,6⟩
def clause : Clause := [[(-1,[35, 136]), (1,[13, 356]), (-1,[36, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨4,2,3,1,7⟩
def clause : Clause := [[(-1,[234, 147]), (1,[124, 347]), (-1,[247, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨4,2,5,8,9⟩
def clause : Clause := [[(1,[245, 489]), (-1,[248, 459]), (-1,[249, 458])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨4,3,5,1,8⟩
def clause : Clause := [[(1,[345, 148]), (-1,[134, 458]), (-1,[348, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨1,2,5,8,9⟩
def clause : Clause := [[(1,[125, 189]), (-1,[128, 159]), (-1,[129, 158])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.plucker ⟨7,2,3,1,8⟩
def clause : Clause := [[(-1,[237, 178]), (1,[127, 378]), (-1,[278, 137])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.plucker ⟨8,0,3,4,5⟩
def clause : Clause := [[(-1,[38, 458]), (1,[48, 358]), (-1,[58, 348])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.plucker ⟨8,2,3,4,1⟩
def clause : Clause := [[(-1,[238, 148]), (1,[248, 138]), (-1,[128, 348])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.plucker ⟨8,2,1,7,9⟩
def clause : Clause := [[(1,[128, 789]), (-1,[278, 189]), (-1,[289, 178])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.plucker ⟨9,2,4,5,1⟩
def clause : Clause := [[(-1,[249, 159]), (1,[259, 149]), (-1,[129, 459])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.six 0 1 3 7 8 9
def clause : Clause := [[(-1,[378, 19]), (-1,[789, 13]), (1,[389, 17]), (-1,[379, 18])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.six 2 4 3 1 7 9
def clause : Clause := [[(1,[137, 249]), (-1,[179, 234]), (-1,[379, 124]), (-1,[139, 247])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.six 2 4 1 7 8 9
def clause : Clause := [[(-1,[178, 249]), (1,[789, 124]), (-1,[189, 247]), (-1,[179, 248])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.six 2 5 0 3 1 6
def clause : Clause := [[(-1,[13, 256]), (-1,[136, 25]), (1,[16, 235]), (-1,[36, 125])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.six 2 5 3 7 8 9
def clause : Clause := [[(1,[378, 259]), (-1,[789, 235]), (-1,[389, 257]), (-1,[379, 258])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.six 2 1 0 4 6 8
def clause : Clause := [[(1,[46, 128]), (-1,[468, 12]), (-1,[68, 124]), (-1,[48, 126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.six 3 1 2 4 5 6
def clause : Clause := [[(-1,[245, 136]), (1,[456, 123]), (-1,[256, 134]), (-1,[246, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.six 3 1 2 4 6 7
def clause : Clause := [[(-1,[246, 137]), (1,[467, 123]), (-1,[267, 134]), (-1,[247, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.six 3 1 2 6 7 8
def clause : Clause := [[(-1,[267, 138]), (1,[678, 123]), (-1,[278, 136]), (-1,[268, 137])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.six 3 6 2 1 8 9
def clause : Clause := [[(1,[128, 369]), (-1,[189, 236]), (-1,[289, 136]), (-1,[129, 368])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.six 3 7 2 4 1 9
def clause : Clause := [[(-1,[124, 379]), (-1,[149, 237]), (-1,[129, 347]), (1,[249, 137])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.six 3 9 0 2 5 7
def clause : Clause := [[(-1,[25, 379]), (-1,[257, 39]), (-1,[57, 239]), (1,[27, 359])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.six 3 9 2 1 7 8
def clause : Clause := [[(1,[127, 389]), (-1,[178, 239]), (-1,[278, 139]), (-1,[128, 379])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.six 1 7 2 4 8 9
def clause : Clause := [[(-1,[248, 179]), (-1,[489, 127]), (1,[289, 147]), (-1,[249, 178])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.six 1 8 2 3 5 7
def clause : Clause := [[(-1,[235, 178]), (1,[357, 128]), (-1,[257, 138]), (-1,[237, 158])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.six 1 8 2 3 7 9
def clause : Clause := [[(-1,[237, 189]), (-1,[379, 128]), (1,[279, 138]), (-1,[239, 178])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.six 1 8 2 4 7 9
def clause : Clause := [[(-1,[247, 189]), (1,[479, 128]), (-1,[279, 148]), (-1,[249, 178])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.six 1 8 2 5 7 9
def clause : Clause := [[(-1,[257, 189]), (1,[579, 128]), (-1,[279, 158]), (-1,[259, 178])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.six 6 7 2 4 1 9
def clause : Clause := [[(-1,[124, 679]), (-1,[149, 267]), (-1,[129, 467]), (1,[249, 167])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.affine (0,2,4,6)
def clause : Clause := [[(1,[24]), (-1,[46]), (-1,[26]), (-1,[246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.affine (0,3,1,6)
def clause : Clause := [[(1,[13]), (-1,[16]), (-1,[36]), (-1,[136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.affine (0,4,1,7)
def clause : Clause := [[(1,[14]), (-1,[17]), (-1,[47]), (-1,[147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C37

namespace C38
def rel : Relation := Relation.affine (2,3,5,6)
def clause : Clause := [[(1,[235]), (-1,[256]), (-1,[236]), (-1,[356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C38

namespace C39
def rel : Relation := Relation.affine (2,3,1,6)
def clause : Clause := [[(1,[123]), (-1,[126]), (-1,[236]), (-1,[136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C39

namespace C40
def rel : Relation := Relation.affine (2,4,5,6)
def clause : Clause := [[(1,[245]), (-1,[256]), (-1,[246]), (-1,[456])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C40

namespace C41
def rel : Relation := Relation.affine (2,4,6,7)
def clause : Clause := [[(-1,[246]), (-1,[267]), (1,[247]), (-1,[467])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C41

namespace C42
def rel : Relation := Relation.affine (2,5,7,9)
def clause : Clause := [[(-1,[257]), (-1,[279]), (1,[259]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C42

namespace C43
def rel : Relation := Relation.affine (2,6,7,8)
def clause : Clause := [[(-1,[267]), (1,[278]), (-1,[268]), (-1,[678])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C43

namespace C44
def rel : Relation := Relation.affine (3,5,7,9)
def clause : Clause := [[(-1,[357]), (-1,[379]), (1,[359]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C44

namespace C45
def rel : Relation := Relation.affine (3,1,7,8)
def clause : Clause := [[(-1,[137]), (-1,[378]), (1,[138]), (-1,[178])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C45

namespace C46
def rel : Relation := Relation.affine (4,6,7,9)
def clause : Clause := [[(-1,[467]), (-1,[479]), (1,[469]), (-1,[679])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C46

namespace C47
def rel : Relation := Relation.affine (5,1,6,7)
def clause : Clause := [[(1,[156]), (-1,[567]), (-1,[157]), (-1,[167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C47

namespace C48
def rel : Relation := Relation.affine (1,6,7,8)
def clause : Clause := [[(-1,[167]), (-1,[178]), (1,[168]), (-1,[678])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C48

namespace C49
def rel : Relation := Relation.supportPent (0,7,4,8,3) false
def clause : Clause := [(rel.index facts true).getD []]
end C49

namespace C50
def rel : Relation := Relation.supportPent (0,1,9,7,3) false
def clause : Clause := [(rel.index facts true).getD []]
end C50

namespace C51
def rel : Relation := Relation.supportPent (2,3,8,4,7) true
def clause : Clause := [(rel.index facts true).getD []]
end C51

namespace C52
def rel : Relation := Relation.supportPent (9,5,4,8,3) false
def clause : Clause := [(rel.index facts true).getD []]
end C52

namespace C53
def terms : SignedPoly := earSupportTerms (0,5,4,8,3) false (20164/15625)
def clause : Clause := [(terms.index facts).getD []]
end C53

namespace C54
def terms : SignedPoly := [((-10137/20000),[]), (1,[(4,1,2)]), (-1,[(1,6,7)]), (-1,[(2,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C54

namespace C55
def terms : SignedPoly := [((-10137/20000),[]), (1,[(4,9,2)]), (-1,[(9,6,7)]), (-1,[(2,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C55

namespace C56
def terms : SignedPoly := [((-10137/20000),[]), (1,[(8,1,2)]), (-1,[(1,6,7)]), (-1,[(2,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C56

namespace C57
def terms : SignedPoly := [((-10137/20000),[]), (1,[(8,9,2)]), (-1,[(9,6,7)]), (-1,[(2,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C57

namespace C58
def rel : Relation := Relation.fan (0,2,8) 6
def clause : Clause := [[(1,[28]), (-1,[26]), (-1,[268]), (-1,[68])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C58

namespace C59
def rel : Relation := Relation.fan (0,3,1) 6
def clause : Clause := [[(1,[13]), (-1,[36]), (-1,[136]), (-1,[16])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C59

namespace C60
def rel : Relation := Relation.fan (0,3,8) 6
def clause : Clause := [[(1,[38]), (-1,[36]), (-1,[368]), (-1,[68])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C60

namespace C61
def rel : Relation := Relation.fan (2,3,9) 6
def clause : Clause := [[(1,[239]), (-1,[236]), (-1,[369]), (-1,[269])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C61

namespace C62
def rel : Relation := Relation.fan (2,4,7) 6
def clause : Clause := [[(1,[247]), (-1,[246]), (-1,[467]), (-1,[267])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C62

namespace C63
def rel : Relation := Relation.fan (2,7,8) 6
def clause : Clause := [[(1,[278]), (-1,[267]), (-1,[678]), (-1,[268])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C63

namespace C64
def rel : Relation := Relation.fan (3,4,9) 7
def clause : Clause := [[(1,[349]), (-1,[347]), (-1,[479]), (-1,[379])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C64

namespace C65
def rel : Relation := Relation.fan (3,1,8) 7
def clause : Clause := [[(1,[138]), (-1,[137]), (-1,[178]), (-1,[378])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C65

namespace C66
def rel : Relation := Relation.fan (5,6,9) 7
def clause : Clause := [[(1,[569]), (-1,[567]), (-1,[679]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C66

namespace C67
def rel : Relation := Relation.plucker ⟨2,4,1,6,7⟩
def clause : Clause := [[(-1,[124, 267]), (-1,[246, 127]), (1,[247, 126])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C67

namespace C68
def rel : Relation := Relation.plucker ⟨2,4,1,6,8⟩
def clause : Clause := [[(1,[124, 268]), (-1,[246, 128]), (-1,[248, 126])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C68

namespace C69
def rel : Relation := Relation.plucker ⟨2,1,6,7,8⟩
def clause : Clause := [[(1,[126, 278]), (-1,[127, 268]), (-1,[128, 267])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C69

namespace C70
def rel : Relation := Relation.plucker ⟨4,3,5,8,9⟩
def clause : Clause := [[(1,[345, 489]), (-1,[348, 459]), (-1,[349, 458])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C70

namespace C71
def rel : Relation := Relation.plucker ⟨1,0,3,5,9⟩
def clause : Clause := [[(-1,[13, 159]), (1,[15, 139]), (-1,[19, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C71

namespace C72
def rel : Relation := Relation.plucker ⟨8,3,4,5,1⟩
def clause : Clause := [[(-1,[348, 158]), (1,[358, 148]), (-1,[138, 458])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C72

namespace C73
def rel : Relation := Relation.six 2 1 0 4 7 8
def clause : Clause := [[(-1,[47, 128]), (-1,[478, 12]), (1,[78, 124]), (-1,[48, 127])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C73

namespace C74
def rel : Relation := Relation.six 2 9 4 1 7 8
def clause : Clause := [[(1,[147, 289]), (-1,[178, 249]), (-1,[478, 129]), (-1,[148, 279])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C74

namespace C75
def rel : Relation := Relation.six 3 8 2 4 1 7
def clause : Clause := [[(1,[124, 378]), (-1,[147, 238]), (-1,[127, 348]), (-1,[247, 138])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C75

namespace C76
def rel : Relation := Relation.six 1 8 2 3 4 7
def clause : Clause := [[(-1,[234, 178]), (1,[347, 128]), (-1,[247, 138]), (-1,[237, 148])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C76

namespace C77
def rel : Relation := Relation.six 6 7 0 2 1 8
def clause : Clause := [[(-1,[12, 678]), (1,[128, 67]), (-1,[18, 267]), (-1,[28, 167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C77

namespace C78
def rel : Relation := Relation.affine (0,3,6,7)
def clause : Clause := [[(-1,[36]), (-1,[67]), (1,[37]), (-1,[367])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C78

namespace C79
def rel : Relation := Relation.affine (0,1,7,8)
def clause : Clause := [[(-1,[17]), (-1,[78]), (1,[18]), (-1,[178])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C79

namespace C80
def rel : Relation := Relation.affine (2,4,1,6)
def clause : Clause := [[(1,[124]), (-1,[126]), (-1,[246]), (-1,[146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C80

namespace C81
def rel : Relation := Relation.affine (4,1,6,7)
def clause : Clause := [[(1,[146]), (-1,[467]), (-1,[147]), (-1,[167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C81

namespace C82
def rel : Relation := Relation.supportPent (9,5,4,8,6) false
def clause : Clause := [(rel.index facts true).getD []]
end C82

namespace C83
def rel : Relation := Relation.fan (2,5,1) 7
def clause : Clause := [[(1,[125]), (-1,[257]), (-1,[157]), (-1,[127])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C83

namespace C84
def rel : Relation := Relation.fan (4,6,9) 7
def clause : Clause := [[(1,[469]), (-1,[467]), (-1,[679]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C84

namespace C85
def rel : Relation := Relation.plucker ⟨2,6,7,8,9⟩
def clause : Clause := [[(-1,[267, 289]), (-1,[268, 279]), (1,[269, 278])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C85

namespace C86
def rel : Relation := Relation.plucker ⟨1,2,4,7,8⟩
def clause : Clause := [[(-1,[124, 178]), (-1,[127, 148]), (1,[128, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C86

namespace C87
def rel : Relation := Relation.plucker ⟨1,2,5,7,8⟩
def clause : Clause := [[(-1,[125, 178]), (-1,[127, 158]), (1,[128, 157])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C87

namespace C88
def rel : Relation := Relation.six 2 4 5 1 7 8
def clause : Clause := [[(-1,[157, 248]), (-1,[178, 245]), (1,[578, 124]), (-1,[158, 247])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C88

namespace C89
def rel : Relation := Relation.six 3 7 2 1 8 9
def clause : Clause := [[(-1,[128, 379]), (-1,[189, 237]), (1,[289, 137]), (-1,[129, 378])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C89

namespace C90
def rel : Relation := Relation.six 6 9 5 1 7 8
def clause : Clause := [[(1,[157, 689]), (-1,[178, 569]), (-1,[578, 169]), (-1,[158, 679])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C90

namespace C91
def rel : Relation := Relation.fan (3,4,1) 7
def clause : Clause := [[(1,[134]), (-1,[347]), (-1,[147]), (-1,[137])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C91

namespace C92
def rel : Relation := Relation.six 1 8 2 6 7 9
def clause : Clause := [[(-1,[267, 189]), (-1,[679, 128]), (1,[279, 168]), (-1,[269, 178])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C92

namespace C93
def rel : Relation := Relation.affine (2,4,7,9)
def clause : Clause := [[(-1,[247]), (-1,[279]), (1,[249]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C93

namespace C94
def rel : Relation := Relation.plucker ⟨2,4,6,7,9⟩
def clause : Clause := [[(-1,[246, 279]), (1,[247, 269]), (-1,[249, 267])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C94

namespace C95
def rel : Relation := Relation.plucker ⟨4,2,3,5,8⟩
def clause : Clause := [[(-1,[234, 458]), (-1,[245, 348]), (1,[248, 345])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C95

namespace C96
def rel : Relation := Relation.affine (0,5,6,7)
def clause : Clause := [[(1,[56]), (-1,[67]), (-1,[57]), (-1,[567])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C96

namespace C97
def rel : Relation := Relation.fan (2,4,9) 7
def clause : Clause := [[(1,[249]), (-1,[247]), (-1,[479]), (-1,[279])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C97

namespace C98
def rel : Relation := Relation.fan (5,1,6) 7
def clause : Clause := [[(1,[156]), (-1,[157]), (-1,[167]), (-1,[567])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C98

namespace C99
def rel : Relation := Relation.fan (1,6,8) 7
def clause : Clause := [[(1,[168]), (-1,[167]), (-1,[678]), (-1,[178])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C99

namespace C100
def rel : Relation := Relation.six 2 4 5 1 6 8
def clause : Clause := [[(-1,[156, 248]), (-1,[168, 245]), (1,[568, 124]), (-1,[158, 246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C100

namespace C101
def rel : Relation := Relation.fan (0,5,8) 7
def clause : Clause := [[(1,[58]), (-1,[57]), (-1,[578]), (-1,[78])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C101

namespace C102
def rel : Relation := Relation.fan (2,5,9) 7
def clause : Clause := [[(1,[259]), (-1,[257]), (-1,[579]), (-1,[279])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C102

namespace C103
def rel : Relation := Relation.fan (3,8,9) 7
def clause : Clause := [[(1,[389]), (-1,[378]), (-1,[789]), (-1,[379])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C103

namespace C104
def rel : Relation := Relation.plucker ⟨8,3,4,5,9⟩
def clause : Clause := [[(-1,[348, 589]), (1,[358, 489]), (-1,[389, 458])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C104

namespace C105
def rel : Relation := Relation.six 1 7 2 5 8 9
def clause : Clause := [[(-1,[258, 179]), (-1,[589, 127]), (1,[289, 157]), (-1,[259, 178])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C105

namespace C106
def rel : Relation := Relation.plucker ⟨7,2,4,6,9⟩
def clause : Clause := [[(-1,[247, 679]), (-1,[267, 479]), (1,[279, 467])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C106

namespace C107
def rel : Relation := Relation.affine (0,5,7,8)
def clause : Clause := [[(-1,[57]), (-1,[78]), (1,[58]), (-1,[578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C107

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause, C63.clause, C64.clause, C65.clause, C66.clause, C67.clause, C68.clause, C69.clause, C70.clause, C71.clause, C72.clause, C73.clause, C74.clause, C75.clause, C76.clause, C77.clause, C78.clause, C79.clause, C80.clause, C81.clause, C82.clause, C83.clause, C84.clause, C85.clause, C86.clause, C87.clause, C88.clause, C89.clause, C90.clause, C91.clause, C92.clause, C93.clause, C94.clause, C95.clause, C96.clause, C97.clause, C98.clause, C99.clause, C100.clause, C101.clause, C102.clause, C103.clause, C104.clause, C105.clause, C106.clause, C107.clause]
theorem clauses_hold (p : MixedPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel false (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel true (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel false (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel false (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel false (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel false (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel true (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel false (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel true (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel false (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel true (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel true (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel false (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel false (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel true (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel true (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel false (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel false (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel false (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel true (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel false (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel true (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel false (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel true (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel true (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel true (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel false (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel true (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel true (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel true (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel true (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel false (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel false (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel false (by decide) (by decide +kernel)),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel false (by decide) (by decide +kernel)),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel true (by decide) (by decide +kernel)),
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel true (by decide) (by decide +kernel)),
    (by rw [← C37.index_eq]; exact equation_clause hs C37.rel true (by decide) (by decide +kernel)),
    (by rw [← C38.index_eq]; exact equation_clause hs C38.rel true (by decide) (by decide +kernel)),
    (by rw [← C39.index_eq]; exact equation_clause hs C39.rel true (by decide) (by decide +kernel)),
    (by rw [← C40.index_eq]; exact equation_clause hs C40.rel true (by decide) (by decide +kernel)),
    (by rw [← C41.index_eq]; exact equation_clause hs C41.rel false (by decide) (by decide +kernel)),
    (by rw [← C42.index_eq]; exact equation_clause hs C42.rel false (by decide) (by decide +kernel)),
    (by rw [← C43.index_eq]; exact equation_clause hs C43.rel false (by decide) (by decide +kernel)),
    (by rw [← C44.index_eq]; exact equation_clause hs C44.rel false (by decide) (by decide +kernel)),
    (by rw [← C45.index_eq]; exact equation_clause hs C45.rel true (by decide) (by decide +kernel)),
    (by rw [← C46.index_eq]; exact equation_clause hs C46.rel true (by decide) (by decide +kernel)),
    (by rw [← C47.index_eq]; exact equation_clause hs C47.rel true (by decide) (by decide +kernel)),
    (by rw [← C48.index_eq]; exact equation_clause hs C48.rel false (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (0,7,4,8,3) false (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (0,1,9,7,3) false (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (2,3,8,4,7) true (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (9,5,4,8,3) false (by decide +kernel) (by decide +kernel),
    ear_support_clause hs 0 5 4 8 3 false (66/125) (38/125) (38/125) (20164/15625) (by decide +kernel) (by norm_num)
      (square_floor hs (0,5,4) false (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (0,5,4) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (5,4,8) false (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (5,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (4,8,3) false (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (4,8,3) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]))) (by decide +kernel),
    signed_clause hs C54.terms (by
      have hS := p.triangle_spread (i := 4) (j := 7) (k := 1) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 4) (b := 1) (c := 2) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 4) (b := 1) (c := 2) (x := 7) hs (by decide +kernel)) (Or.inr ⟨Bracket.read_sound (b := (6,7,4)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,1)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,2)) (sg := true) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 1)|+|sarea (W 6) (W 7) (W 2)| ≤ sarea (W 4) (W 1) (W 2) at hS
      have hb : 0 < sarea (W 6) (W 7) (W 1) := Bracket.read_sound (b := (6,7,1)) (sg := true) hs (by decide +kernel)
      have hc : 0 < sarea (W 6) (W 7) (W 2) := Bracket.read_sound (b := (6,7,2)) (sg := true) hs (by decide +kernel)
      rw [abs_of_pos hb,abs_of_pos hc] at hS
      norm_num [C54.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 1) (W 6) (W 7),sarea_cycle (W 2) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    signed_clause hs C55.terms (by
      have hS := p.triangle_spread (i := 4) (j := 6) (k := 1) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 4) (b := 9) (c := 2) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 4) (b := 9) (c := 2) (x := 7) hs (by decide +kernel)) (Or.inr ⟨Bracket.read_sound (b := (6,7,4)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,9)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,2)) (sg := true) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 9)|+|sarea (W 6) (W 7) (W 2)| ≤ sarea (W 4) (W 9) (W 2) at hS
      have hb : 0 < sarea (W 6) (W 7) (W 9) := Bracket.read_sound (b := (6,7,9)) (sg := true) hs (by decide +kernel)
      have hc : 0 < sarea (W 6) (W 7) (W 2) := Bracket.read_sound (b := (6,7,2)) (sg := true) hs (by decide +kernel)
      rw [abs_of_pos hb,abs_of_pos hc] at hS
      norm_num [C55.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 9) (W 6) (W 7),sarea_cycle (W 2) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    signed_clause hs C56.terms (by
      have hS := p.triangle_spread (i := 3) (j := 7) (k := 1) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 8) (b := 1) (c := 2) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 8) (b := 1) (c := 2) (x := 7) hs (by decide +kernel)) (Or.inr ⟨Bracket.read_sound (b := (6,7,8)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,1)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,2)) (sg := true) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 1)|+|sarea (W 6) (W 7) (W 2)| ≤ sarea (W 8) (W 1) (W 2) at hS
      have hb : 0 < sarea (W 6) (W 7) (W 1) := Bracket.read_sound (b := (6,7,1)) (sg := true) hs (by decide +kernel)
      have hc : 0 < sarea (W 6) (W 7) (W 2) := Bracket.read_sound (b := (6,7,2)) (sg := true) hs (by decide +kernel)
      rw [abs_of_pos hb,abs_of_pos hc] at hS
      norm_num [C56.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 1) (W 6) (W 7),sarea_cycle (W 2) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    signed_clause hs C57.terms (by
      have hS := p.triangle_spread (i := 3) (j := 6) (k := 1) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 8) (b := 9) (c := 2) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 8) (b := 9) (c := 2) (x := 7) hs (by decide +kernel)) (Or.inr ⟨Bracket.read_sound (b := (6,7,8)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,9)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,2)) (sg := true) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 9)|+|sarea (W 6) (W 7) (W 2)| ≤ sarea (W 8) (W 9) (W 2) at hS
      have hb : 0 < sarea (W 6) (W 7) (W 9) := Bracket.read_sound (b := (6,7,9)) (sg := true) hs (by decide +kernel)
      have hc : 0 < sarea (W 6) (W 7) (W 2) := Bracket.read_sound (b := (6,7,2)) (sg := true) hs (by decide +kernel)
      rw [abs_of_pos hb,abs_of_pos hc] at hS
      norm_num [C57.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 9) (W 6) (W 7),sarea_cycle (W 2) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    (by rw [← C58.index_eq]; exact equation_clause hs C58.rel true (by decide) (by decide +kernel)),
    (by rw [← C59.index_eq]; exact equation_clause hs C59.rel true (by decide) (by decide +kernel)),
    (by rw [← C60.index_eq]; exact equation_clause hs C60.rel true (by decide) (by decide +kernel)),
    (by rw [← C61.index_eq]; exact equation_clause hs C61.rel true (by decide) (by decide +kernel)),
    (by rw [← C62.index_eq]; exact equation_clause hs C62.rel true (by decide) (by decide +kernel)),
    (by rw [← C63.index_eq]; exact equation_clause hs C63.rel false (by decide) (by decide +kernel)),
    (by rw [← C64.index_eq]; exact equation_clause hs C64.rel true (by decide) (by decide +kernel)),
    (by rw [← C65.index_eq]; exact equation_clause hs C65.rel false (by decide) (by decide +kernel)),
    (by rw [← C66.index_eq]; exact equation_clause hs C66.rel false (by decide) (by decide +kernel)),
    (by rw [← C67.index_eq]; exact equation_clause hs C67.rel false (by decide) (by decide +kernel)),
    (by rw [← C68.index_eq]; exact equation_clause hs C68.rel false (by decide) (by decide +kernel)),
    (by rw [← C69.index_eq]; exact equation_clause hs C69.rel true (by decide) (by decide +kernel)),
    (by rw [← C70.index_eq]; exact equation_clause hs C70.rel true (by decide) (by decide +kernel)),
    (by rw [← C71.index_eq]; exact equation_clause hs C71.rel false (by decide) (by decide +kernel)),
    (by rw [← C72.index_eq]; exact equation_clause hs C72.rel true (by decide) (by decide +kernel)),
    (by rw [← C73.index_eq]; exact equation_clause hs C73.rel true (by decide) (by decide +kernel)),
    (by rw [← C74.index_eq]; exact equation_clause hs C74.rel false (by decide) (by decide +kernel)),
    (by rw [← C75.index_eq]; exact equation_clause hs C75.rel true (by decide) (by decide +kernel)),
    (by rw [← C76.index_eq]; exact equation_clause hs C76.rel true (by decide) (by decide +kernel)),
    (by rw [← C77.index_eq]; exact equation_clause hs C77.rel true (by decide) (by decide +kernel)),
    (by rw [← C78.index_eq]; exact equation_clause hs C78.rel false (by decide) (by decide +kernel)),
    (by rw [← C79.index_eq]; exact equation_clause hs C79.rel true (by decide) (by decide +kernel)),
    (by rw [← C80.index_eq]; exact equation_clause hs C80.rel true (by decide) (by decide +kernel)),
    (by rw [← C81.index_eq]; exact equation_clause hs C81.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (9,5,4,8,6) false (by decide +kernel) (by decide +kernel),
    (by rw [← C83.index_eq]; exact equation_clause hs C83.rel true (by decide) (by decide +kernel)),
    (by rw [← C84.index_eq]; exact equation_clause hs C84.rel false (by decide) (by decide +kernel)),
    (by rw [← C85.index_eq]; exact equation_clause hs C85.rel false (by decide) (by decide +kernel)),
    (by rw [← C86.index_eq]; exact equation_clause hs C86.rel false (by decide) (by decide +kernel)),
    (by rw [← C87.index_eq]; exact equation_clause hs C87.rel false (by decide) (by decide +kernel)),
    (by rw [← C88.index_eq]; exact equation_clause hs C88.rel true (by decide) (by decide +kernel)),
    (by rw [← C89.index_eq]; exact equation_clause hs C89.rel true (by decide) (by decide +kernel)),
    (by rw [← C90.index_eq]; exact equation_clause hs C90.rel false (by decide) (by decide +kernel)),
    (by rw [← C91.index_eq]; exact equation_clause hs C91.rel true (by decide) (by decide +kernel)),
    (by rw [← C92.index_eq]; exact equation_clause hs C92.rel false (by decide) (by decide +kernel)),
    (by rw [← C93.index_eq]; exact equation_clause hs C93.rel false (by decide) (by decide +kernel)),
    (by rw [← C94.index_eq]; exact equation_clause hs C94.rel false (by decide) (by decide +kernel)),
    (by rw [← C95.index_eq]; exact equation_clause hs C95.rel false (by decide) (by decide +kernel)),
    (by rw [← C96.index_eq]; exact equation_clause hs C96.rel false (by decide) (by decide +kernel)),
    (by rw [← C97.index_eq]; exact equation_clause hs C97.rel true (by decide) (by decide +kernel)),
    (by rw [← C98.index_eq]; exact equation_clause hs C98.rel true (by decide) (by decide +kernel)),
    (by rw [← C99.index_eq]; exact equation_clause hs C99.rel true (by decide) (by decide +kernel)),
    (by rw [← C100.index_eq]; exact equation_clause hs C100.rel true (by decide) (by decide +kernel)),
    (by rw [← C101.index_eq]; exact equation_clause hs C101.rel false (by decide) (by decide +kernel)),
    (by rw [← C102.index_eq]; exact equation_clause hs C102.rel true (by decide) (by decide +kernel)),
    (by rw [← C103.index_eq]; exact equation_clause hs C103.rel true (by decide) (by decide +kernel)),
    (by rw [← C104.index_eq]; exact equation_clause hs C104.rel true (by decide) (by decide +kernel)),
    (by rw [← C105.index_eq]; exact equation_clause hs C105.rel true (by decide) (by decide +kernel)),
    (by rw [← C106.index_eq]; exact equation_clause hs C106.rel true (by decide) (by decide +kernel)),
    (by rw [← C107.index_eq]; exact equation_clause hs C107.rel true (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [76, 73, 29], ⟨18, true, (283067/1000000)⟩⟩, ⟨.polynomial 1, [66, 61, 40], ⟨245, true, (299449/1000000)⟩⟩, ⟨.polynomial 2, [62, 56, 32], ⟨258, true, (147981/500000)⟩⟩, ⟨.polynomial 3, [11, 56, 32], ⟨127, false, (116081/250000)⟩⟩, ⟨.polynomial 4, [75, 67, 72, 70, 12], ⟨234, true, (54099/500000)⟩⟩, ⟨.polynomial 5, [71, 65, 70, 66, 19], ⟨126, true, (3869/25000)⟩⟩, ⟨.polynomial 6, [91, 54, 89, 55, 28], ⟨356, true, (36397/200000)⟩⟩, ⟨.polynomial 7, [2, 43, 71, 58, 20], ⟨347, true, (162403/1000000)⟩⟩]
def state0 : List Endpoint := [⟨347, true, (162403/1000000)⟩, ⟨356, true, (36397/200000)⟩, ⟨126, true, (3869/25000)⟩, ⟨234, true, (54099/500000)⟩, ⟨127, false, (116081/250000)⟩, ⟨258, true, (147981/500000)⟩, ⟨245, true, (299449/1000000)⟩, ⟨18, true, (283067/1000000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [71, 45, 70, 46, 22], ⟨489, true, (106099/1000000)⟩⟩, ⟨.polynomial 9, [60, 47, 59, 49, 15], ⟨148, true, (12849/100000)⟩⟩, ⟨.polynomial 10, [67, 42, 66, 43, 20], ⟨189, true, (29677/250000)⟩⟩, ⟨.polynomial 11, [80, 40, 64, 58, 7], ⟨378, true, (55881/500000)⟩⟩, ⟨.polynomial 12, [93, 50, 89, 62, 15], ⟨48, true, (138853/1000000)⟩⟩, ⟨.polynomial 13, [81, 3, 70, 63, 14], ⟨248, true, (110857/1000000)⟩⟩, ⟨.polynomial 14, [67, 3, 66, 43, 22], ⟨789, true, (58387/500000)⟩⟩, ⟨.polynomial 15, [77, 47, 71, 52, 24], ⟨149, true, (5101/50000)⟩⟩]
def state1 : List Endpoint := [⟨149, true, (5101/50000)⟩, ⟨789, true, (58387/500000)⟩, ⟨248, true, (110857/1000000)⟩, ⟨48, true, (138853/1000000)⟩, ⟨378, true, (55881/500000)⟩, ⟨189, true, (29677/250000)⟩, ⟨148, true, (12849/100000)⟩, ⟨489, true, (106099/1000000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 16, [4, 91, 1, 100, 58, 15, 16], ⟨17, true, (100433/1000000)⟩⟩, ⟨.polynomial 17, [45, 12, 59, 83, 62, 81, 28], ⟨137, true, (3881/31250)⟩⟩, ⟨.polynomial 18, [47, 80, 7, 82, 46, 4, 31], ⟨789, true, (123873/1000000)⟩⟩, ⟨.polynomial 19, [103, 79, 67, 107, 102, 80, 36], ⟨16, true, (32031/250000)⟩⟩, ⟨.polynomial 20, [1, 92, 61, 79, 62, 17, 29], ⟨378, true, (119849/1000000)⟩⟩, ⟨.polynomial 21, [56, 108, 95, 87, 8, 15, 29], ⟨46, true, (113209/1000000)⟩⟩, ⟨.polynomial 22, [20, 70, 82, 73, 87, 71, 38], ⟨456, true, (38623/200000)⟩⟩, ⟨.polynomial 23, [88, 5, 78, 74, 87, 71, 39], ⟨467, true, (126769/1000000)⟩⟩]
def state2 : List Endpoint := [⟨467, true, (126769/1000000)⟩, ⟨456, true, (38623/200000)⟩, ⟨46, true, (113209/1000000)⟩, ⟨378, true, (119849/1000000)⟩, ⟨16, true, (32031/250000)⟩, ⟨789, true, (123873/1000000)⟩, ⟨137, true, (3881/31250)⟩, ⟨17, true, (100433/1000000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 24, [79, 70, 77, 72, 78, 6, 40], ⟨678, true, (98893/1000000)⟩⟩, ⟨.polynomial 25, [14, 95, 77, 73, 81, 68, 33], ⟨369, true, (51401/500000)⟩⟩, ⟨.polynomial 26, [92, 68, 10, 95, 82, 18, 37], ⟨137, true, (126967/1000000)⟩⟩, ⟨.polynomial 27, [115, 69, 86, 107, 105, 94, 29], ⟨27, true, (108913/1000000)⟩⟩, ⟨.polynomial 28, [57, 95, 81, 73, 85, 70, 28], ⟨127, true, (180597/1000000)⟩⟩, ⟨.polynomial 29, [15, 57, 20, 0, 91, 58, 36], ⟨147, true, (21477/200000)⟩⟩, ⟨.polynomial 30, [102, 59, 89, 76, 99, 63, 38], ⟨357, true, (154989/1000000)⟩⟩, ⟨.polynomial 31, [100, 20, 73, 88, 98, 60, 32], ⟨279, true, (89571/500000)⟩⟩]
def state3 : List Endpoint := [⟨279, true, (89571/500000)⟩, ⟨357, true, (154989/1000000)⟩, ⟨147, true, (21477/200000)⟩, ⟨127, true, (180597/1000000)⟩, ⟨27, true, (108913/1000000)⟩, ⟨137, true, (126967/1000000)⟩, ⟨369, true, (51401/500000)⟩, ⟨678, true, (98893/1000000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def kept4 : List Endpoint := [⟨279, true, (89571/500000)⟩, ⟨357, true, (154989/1000000)⟩, ⟨147, true, (21477/200000)⟩, ⟨127, true, (180597/1000000)⟩, ⟨27, true, (108913/1000000)⟩, ⟨137, true, (126967/1000000)⟩, ⟨369, true, (51401/500000)⟩, ⟨678, true, (98893/1000000)⟩, ⟨467, true, (126769/1000000)⟩, ⟨456, true, (38623/200000)⟩, ⟨46, true, (113209/1000000)⟩, ⟨378, true, (119849/1000000)⟩, ⟨16, true, (32031/250000)⟩, ⟨789, true, (123873/1000000)⟩, ⟨17, true, (100433/1000000)⟩, ⟨149, true, (5101/50000)⟩, ⟨248, true, (110857/1000000)⟩, ⟨48, true, (138853/1000000)⟩, ⟨189, true, (29677/250000)⟩, ⟨148, true, (12849/100000)⟩, ⟨489, true, (106099/1000000)⟩, ⟨356, true, (36397/200000)⟩, ⟨126, true, (3869/25000)⟩, ⟨389, false, (69/100)⟩, ⟨138, false, (69/100)⟩, ⟨359, false, (367261/500000)⟩, ⟨358, false, (438581/1000000)⟩, ⟨135, false, (859049/1000000)⟩, ⟨349, false, (203473158927/250000000000)⟩, ⟨345, false, (438581/1000000)⟩, ⟨289, false, (875473/1000000)⟩, ⟨128, false, (9199555480233/11000000000000)⟩, ⟨259, false, (367261/500000)⟩, ⟨125, false, (201500659771/250000000000)⟩, ⟨249, false, (875473/1000000)⟩, ⟨247, false, (508705951899/1000000000000)⟩, ⟨124, false, (435811271613/500000000000)⟩, ⟨237, false, (250386430187/500000000000)⟩, ⟨123, false, (320769797271/500000000000)⟩, ⟨15, false, (320778346139/500000000000)⟩, ⟨14, false, (373411/500000)⟩, ⟨38, false, (6154726801413/11000000000000)⟩, ⟨37, false, (278598101667/500000000000)⟩, ⟨13, false, (320778346139/500000000000)⟩, ⟨35, false, (859049/1000000)⟩, ⟨28, false, (1125896309437/2200000000000)⟩, ⟨25, false, (158362384713/250000000000)⟩, ⟨24, false, (15912450677/25000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (76612936383/275000000000)⟩, ⟨157, true, (24445353399/200000000000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (67326049839/500000000000)⟩, ⟨379, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨139, true, (122304677877/1000000000000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (561419/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (471297577933/1000000000000)⟩, ⟨289, true, (347/500)⟩, ⟨268, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨129, true, (111766842837/1000000000000)⟩, ⟨128, true, (347/500)⟩, ⟨259, true, (279/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨247, true, (279/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (279/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨38, true, (279/1000)⟩, ⟨37, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked4 : references state3 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 16, 18, 19, 21, 22, 23, 25, 26, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 47, 48, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 61, 63, 64, 65, 66, 69, 70, 72, 74, 76, 77, 80, 81, 82, 83, 84, 86, 87, 88, 89, 90, 91, 92, 94, 96, 97, 98, 100, 101, 102, 106, 107, 110, 111, 113, 114, 115, 117, 118, 119, 121] = some kept4 := by decide +kernel

def steps4 : List Step := [⟨.polynomial 32, [73, 18, 0, 19, 72, 49, 31], ⟨479, true, (144297/1000000)⟩⟩, ⟨.polynomial 33, [71, 19, 1, 53, 70, 50, 32], ⟨579, true, (1039/10000)⟩⟩, ⟨.polynomial 34, [77, 50, 17, 68, 69, 10, 36], ⟨167, true, (100743/1000000)⟩⟩, ⟨.polynomial 35, [90, 13, 77], ⟨24, true, (299209/1000000)⟩⟩, ⟨.polynomial 36, [89, 16, 64], ⟨13, true, (78531/250000)⟩⟩, ⟨.polynomial 37, [87, 19, 7], ⟨14, true, (150409/500000)⟩⟩, ⟨.polynomial 38, [84, 77, 27], ⟨235, true, (73597/200000)⟩⟩, ⟨.polynomial 39, [85, 29, 67], ⟨123, true, (8519/25000)⟩⟩]
def state4 : List Endpoint := [⟨123, true, (8519/25000)⟩, ⟨235, true, (73597/200000)⟩, ⟨14, true, (150409/500000)⟩, ⟨13, true, (78531/250000)⟩, ⟨24, true, (299209/1000000)⟩, ⟨167, true, (100743/1000000)⟩, ⟨579, true, (1039/10000)⟩, ⟨479, true, (144297/1000000)⟩] ++ kept4
theorem checked4 : replayWithCorners facts clauses kept4 steps4 = some state4 := by
  decide +kernel

def steps5 : List Step := [⟨.polynomial 40, [82, 79, 17], ⟨245, true, (75823/200000)⟩⟩, ⟨.polynomial 41, [83, 75, 17], ⟨247, true, (312769/1000000)⟩⟩, ⟨.polynomial 42, [80, 10, 8], ⟨259, true, (188021/500000)⟩⟩, ⟨.polynomial 43, [77, 76, 18], ⟨278, true, (284893/1000000)⟩⟩, ⟨.polynomial 44, [13, 69, 10], ⟨359, true, (351889/1000000)⟩⟩, ⟨.polynomial 45, [18, 24, 62], ⟨138, true, (42477/125000)⟩⟩, ⟨.polynomial 46, [22, 13, 62], ⟨469, true, (182033/500000)⟩⟩, ⟨.polynomial 47, [68, 65, 12], ⟨156, true, (315969/1000000)⟩⟩]
def state5 : List Endpoint := [⟨156, true, (315969/1000000)⟩, ⟨469, true, (182033/500000)⟩, ⟨138, true, (42477/125000)⟩, ⟨359, true, (351889/1000000)⟩, ⟨278, true, (284893/1000000)⟩, ⟨259, true, (188021/500000)⟩, ⟨247, true, (312769/1000000)⟩, ⟨245, true, (75823/200000)⟩] ++ state4
theorem checked5 : replayWithCorners facts clauses state4 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.polynomial 48, [13, 65, 23], ⟨168, true, (73159/250000)⟩⟩, ⟨.polynomial 49, [101, 58], ⟨78, true, (126403/1000000)⟩⟩, ⟨.polynomial 50, [13, 60], ⟨17, true, (14303/100000)⟩⟩, ⟨.polynomial 51, [96, 54], ⟨234, true, (70131/500000)⟩⟩, ⟨.polynomial 52, [7, 43], ⟨589, true, (7159/62500)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 3,8, false⟩, [68, 95, 31, 108, 104, 97, 83], ⟨368, true, (7511/62500)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 3,5, false⟩, [68, 92, 103, 26, 108, 15], ⟨357, true, (31183/200000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 4,8, true⟩, [69, 93, 104, 27, 40, 39, 78], ⟨478, true, (102353/1000000)⟩⟩]
def state6 : List Endpoint := [⟨478, true, (102353/1000000)⟩, ⟨357, true, (31183/200000)⟩, ⟨368, true, (7511/62500)⟩, ⟨589, true, (7159/62500)⟩, ⟨234, true, (70131/500000)⟩, ⟨17, true, (14303/100000)⟩, ⟨78, true, (126403/1000000)⟩, ⟨168, true, (73159/250000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [69, 89, 103, 111, 106, 14, 0], ⟨467, true, (33659/250000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [69, 2, 106, 109, 105, 84, 76], ⟨179, true, (24043/250000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,8, true⟩, [69, 86, 38, 111, 43, 88, 45], ⟨468, true, (104791/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 6,8, false⟩, [67, 29, 8, 109, 106, 0, 10], ⟨678, true, (60059/500000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,9, false⟩, [66, 88, 50, 106, 28, 85, 2], ⟨679, true, (105947/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,7), 6, 0,1, true⟩, [66, 87, 95, 107, 117, 24, 10], ⟨16, true, (35839/250000)⟩⟩, ⟨.barycentric ⟨(2,3,7), 6, 1,9, true⟩, [67, 88, 96, 108, 97, 89, 4], ⟨169, true, (103921/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,4, false⟩, [67, 33, 34, 21, 11, 94], ⟨347, true, (93199/500000)⟩⟩]
def state7 : List Endpoint := [⟨347, true, (93199/500000)⟩, ⟨169, true, (103921/1000000)⟩, ⟨16, true, (35839/250000)⟩, ⟨679, true, (105947/1000000)⟩, ⟨678, true, (60059/500000)⟩, ⟨468, true, (104791/1000000)⟩, ⟨179, true, (24043/250000)⟩, ⟨467, true, (33659/250000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.barycentric ⟨(2,4,1), 7, 3,8, false⟩, [68, 34, 35, 22, 108, 94, 18], ⟨378, true, (90783/500000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 2,1, true⟩, [68, 8, 99, 107, 108, 36], ⟨126, true, (159891/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 2,9, true⟩, [69, 9, 100, 108, 106, 34], ⟨269, true, (1277/8000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 2,8, false⟩, [69, 20, 0, 109, 51, 99], ⟨268, true, (46967/500000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 4,1, true⟩, [70, 21, 1, 110, 72, 51], ⟨146, false, (76159/125000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 8,9, true⟩, [71, 22, 2, 111, 67, 57], ⟨689, false, (603503/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 2,1, true⟩, [72, 37, 38, 28, 113, 105], ⟨127, true, (181937/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 6, 4,5, false⟩, [70, 22, 3, 5, 30, 95, 94], ⟨456, true, (6181/31250)⟩⟩]
def state8 : List Endpoint := [⟨456, true, (6181/31250)⟩, ⟨127, true, (181937/1000000)⟩, ⟨689, false, (603503/1000000)⟩, ⟨146, false, (76159/125000)⟩, ⟨268, true, (46967/500000)⟩, ⟨269, true, (1277/8000)⟩, ⟨126, true, (159891/1000000)⟩, ⟨378, true, (90783/500000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def kept9 : List Endpoint := [⟨456, true, (6181/31250)⟩, ⟨127, true, (181937/1000000)⟩, ⟨689, false, (603503/1000000)⟩, ⟨146, false, (76159/125000)⟩, ⟨268, true, (46967/500000)⟩, ⟨269, true, (1277/8000)⟩, ⟨378, true, (90783/500000)⟩, ⟨347, true, (93199/500000)⟩, ⟨169, true, (103921/1000000)⟩, ⟨16, true, (35839/250000)⟩, ⟨679, true, (105947/1000000)⟩, ⟨678, true, (60059/500000)⟩, ⟨468, true, (104791/1000000)⟩, ⟨179, true, (24043/250000)⟩, ⟨467, true, (33659/250000)⟩, ⟨478, true, (102353/1000000)⟩, ⟨357, true, (31183/200000)⟩, ⟨368, true, (7511/62500)⟩, ⟨589, true, (7159/62500)⟩, ⟨234, true, (70131/500000)⟩, ⟨78, true, (126403/1000000)⟩, ⟨156, true, (315969/1000000)⟩, ⟨359, true, (351889/1000000)⟩, ⟨278, true, (284893/1000000)⟩, ⟨259, true, (188021/500000)⟩, ⟨123, true, (8519/25000)⟩, ⟨235, true, (73597/200000)⟩, ⟨14, true, (150409/500000)⟩, ⟨13, true, (78531/250000)⟩, ⟨24, true, (299209/1000000)⟩, ⟨279, true, (89571/500000)⟩, ⟨147, true, (21477/200000)⟩, ⟨137, true, (126967/1000000)⟩, ⟨369, true, (51401/500000)⟩, ⟨789, true, (123873/1000000)⟩, ⟨149, true, (5101/50000)⟩, ⟨248, true, (110857/1000000)⟩, ⟨148, true, (12849/100000)⟩, ⟨489, true, (106099/1000000)⟩, ⟨356, true, (36397/200000)⟩, ⟨389, false, (69/100)⟩, ⟨138, false, (69/100)⟩, ⟨359, false, (367261/500000)⟩, ⟨358, false, (438581/1000000)⟩, ⟨135, false, (859049/1000000)⟩, ⟨349, false, (203473158927/250000000000)⟩, ⟨345, false, (438581/1000000)⟩, ⟨289, false, (875473/1000000)⟩, ⟨128, false, (9199555480233/11000000000000)⟩, ⟨259, false, (367261/500000)⟩, ⟨125, false, (201500659771/250000000000)⟩, ⟨249, false, (875473/1000000)⟩, ⟨247, false, (508705951899/1000000000000)⟩, ⟨124, false, (435811271613/500000000000)⟩, ⟨237, false, (250386430187/500000000000)⟩, ⟨123, false, (320769797271/500000000000)⟩, ⟨15, false, (320778346139/500000000000)⟩, ⟨14, false, (373411/500000)⟩, ⟨38, false, (6154726801413/11000000000000)⟩, ⟨13, false, (320778346139/500000000000)⟩, ⟨35, false, (859049/1000000)⟩, ⟨28, false, (1125896309437/2200000000000)⟩, ⟨25, false, (158362384713/250000000000)⟩, ⟨178, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (76612936383/275000000000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (67326049839/500000000000)⟩, ⟨379, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (561419/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (471297577933/1000000000000)⟩, ⟨267, true, (93/1000)⟩, ⟨129, true, (111766842837/1000000000000)⟩, ⟨128, true, (347/500)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (279/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked9 : references state8 [0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 22, 24, 27, 28, 29, 32, 33, 34, 35, 36, 40, 42, 45, 46, 53, 55, 56, 59, 60, 61, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 83, 84, 85, 86, 89, 90, 91, 92, 94, 95, 96, 97, 98, 100, 101, 102, 103, 106, 107, 108, 110, 111, 112, 114, 116, 117, 118, 119, 120, 121, 122, 125, 126, 127, 128, 129] = some kept9 := by decide +kernel

def steps9 : List Step := [⟨.barycentric ⟨(2,8,1), 7, 4,9, false⟩, [48, 63, 23, 1, 81, 35, 38], ⟨479, true, (5273/31250)⟩⟩, ⟨.barycentric ⟨(2,8,1), 7, 5,9, false⟩, [49, 64, 24, 2, 25, 66, 19], ⟨579, true, (129161/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 0,1, true⟩, [47, 1, 72, 9, 30, 29, 89], ⟨17, true, (162589/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 1,6, false⟩, [45, 1, 73, 19, 75, 24, 11], ⟨167, true, (30887/250000)⟩⟩, ⟨.barycentric ⟨(3,8,1), 7, 5,9, false⟩, [45, 67, 10, 36, 26, 69, 22], ⟨579, true, (65929/500000)⟩⟩, ⟨.barycentric ⟨(3,8,9), 7, 2,1, true⟩, [45, 39, 75, 11, 30, 83, 82], ⟨127, true, (231351/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 0,2, false⟩, [9, 2, 20, 37, 35, 99, 98], ⟨27, true, (26963/200000)⟩⟩, ⟨.polynomial 53, [98, 65], ⟨58, true, (196551/500000)⟩⟩]
def state9 : List Endpoint := [⟨58, true, (196551/500000)⟩, ⟨27, true, (26963/200000)⟩, ⟨127, true, (231351/1000000)⟩, ⟨579, true, (65929/500000)⟩, ⟨167, true, (30887/250000)⟩, ⟨17, true, (162589/1000000)⟩, ⟨579, true, (129161/1000000)⟩, ⟨479, true, (5273/31250)⟩] ++ kept9
theorem checked9 : replayWithCorners facts clauses kept9 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.polynomial 54, [84, 4], ⟨124, true, (361699/500000)⟩⟩, ⟨.polynomial 55, [85, 19], ⟨249, true, (705797/1000000)⟩⟩, ⟨.polynomial 56, [86, 6], ⟨128, true, (361699/500000)⟩⟩, ⟨.polynomial 57, [87, 21], ⟨289, true, (705797/1000000)⟩⟩, ⟨.polynomial 58, [104, 98, 16], ⟨28, true, (139967/500000)⟩⟩, ⟨.polynomial 59, [103, 22, 85], ⟨13, true, (82339/250000)⟩⟩, ⟨.polynomial 60, [104, 100, 31], ⟨38, true, (4784/15625)⟩⟩, ⟨.polynomial 0, [12, 35, 78], ⟨18, true, (47749/125000)⟩⟩]
def state10 : List Endpoint := [⟨18, true, (47749/125000)⟩, ⟨38, true, (4784/15625)⟩, ⟨13, true, (82339/250000)⟩, ⟨28, true, (139967/500000)⟩, ⟨289, true, (705797/1000000)⟩, ⟨128, true, (361699/500000)⟩, ⟨249, true, (705797/1000000)⟩, ⟨124, true, (361699/500000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.polynomial 61, [101, 21, 49], ⟨239, true, (355427/1000000)⟩⟩, ⟨.polynomial 1, [99, 97, 17], ⟨245, true, (23987/62500)⟩⟩, ⟨.polynomial 62, [100, 94, 32], ⟨247, true, (80159/250000)⟩⟩, ⟨.polynomial 3, [67, 13, 82], ⟨278, false, (511973/1000000)⟩⟩, ⟨.polynomial 63, [96, 24, 31], ⟨278, true, (76763/250000)⟩⟩, ⟨.polynomial 64, [28, 91, 20], ⟨349, true, (224067/500000)⟩⟩, ⟨.polynomial 65, [54, 28, 85], ⟨138, true, (401533/1000000)⟩⟩, ⟨.polynomial 66, [87, 18, 33], ⟨569, true, (66161/200000)⟩⟩]
def state11 : List Endpoint := [⟨569, true, (66161/200000)⟩, ⟨138, true, (401533/1000000)⟩, ⟨349, true, (224067/500000)⟩, ⟨278, true, (76763/250000)⟩, ⟨278, false, (511973/1000000)⟩, ⟨247, true, (80159/250000)⟩, ⟨245, true, (23987/62500)⟩, ⟨239, true, (355427/1000000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def kept12 : List Endpoint := [⟨569, true, (66161/200000)⟩, ⟨138, true, (401533/1000000)⟩, ⟨349, true, (224067/500000)⟩, ⟨278, true, (76763/250000)⟩, ⟨278, false, (511973/1000000)⟩, ⟨247, true, (80159/250000)⟩, ⟨245, true, (23987/62500)⟩, ⟨239, true, (355427/1000000)⟩, ⟨18, true, (47749/125000)⟩, ⟨38, true, (4784/15625)⟩, ⟨13, true, (82339/250000)⟩, ⟨28, true, (139967/500000)⟩, ⟨289, true, (705797/1000000)⟩, ⟨128, true, (361699/500000)⟩, ⟨249, true, (705797/1000000)⟩, ⟨124, true, (361699/500000)⟩, ⟨58, true, (196551/500000)⟩, ⟨27, true, (26963/200000)⟩, ⟨127, true, (231351/1000000)⟩, ⟨579, true, (65929/500000)⟩, ⟨167, true, (30887/250000)⟩, ⟨17, true, (162589/1000000)⟩, ⟨479, true, (5273/31250)⟩, ⟨689, false, (603503/1000000)⟩, ⟨16, true, (35839/250000)⟩, ⟨679, true, (105947/1000000)⟩, ⟨468, true, (104791/1000000)⟩, ⟨179, true, (24043/250000)⟩, ⟨478, true, (102353/1000000)⟩, ⟨368, true, (7511/62500)⟩, ⟨234, true, (70131/500000)⟩, ⟨235, true, (73597/200000)⟩, ⟨279, true, (89571/500000)⟩, ⟨248, true, (110857/1000000)⟩, ⟨148, true, (12849/100000)⟩, ⟨356, true, (36397/200000)⟩, ⟨389, false, (69/100)⟩, ⟨138, false, (69/100)⟩, ⟨358, false, (438581/1000000)⟩, ⟨135, false, (859049/1000000)⟩, ⟨345, false, (438581/1000000)⟩, ⟨289, false, (875473/1000000)⟩, ⟨128, false, (9199555480233/11000000000000)⟩, ⟨259, false, (367261/500000)⟩, ⟨125, false, (201500659771/250000000000)⟩, ⟨249, false, (875473/1000000)⟩, ⟨247, false, (508705951899/1000000000000)⟩, ⟨124, false, (435811271613/500000000000)⟩, ⟨237, false, (250386430187/500000000000)⟩, ⟨123, false, (320769797271/500000000000)⟩, ⟨15, false, (320778346139/500000000000)⟩, ⟨14, false, (373411/500000)⟩, ⟨38, false, (6154726801413/11000000000000)⟩, ⟨13, false, (320778346139/500000000000)⟩, ⟨35, false, (859049/1000000)⟩, ⟨28, false, (1125896309437/2200000000000)⟩, ⟨25, false, (158362384713/250000000000)⟩, ⟨178, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (76612936383/275000000000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (67326049839/500000000000)⟩, ⟨379, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (561419/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (471297577933/1000000000000)⟩, ⟨267, true, (93/1000)⟩, ⟨129, true, (111766842837/1000000000000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (279/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked12 : references state11 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 23, 26, 33, 34, 36, 37, 39, 41, 43, 50, 54, 60, 61, 63, 64, 65, 67, 68, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 103, 104, 106, 107, 108, 109, 110, 111, 112, 113, 114, 116, 117, 118] = some kept12 := by decide +kernel

def steps12 : List Step := [⟨.polynomial 67, [15, 70, 74, 18, 46], ⟨126, true, (10909/62500)⟩⟩, ⟨.polynomial 68, [75, 14, 34, 0, 48], ⟨268, true, (12423/125000)⟩⟩, ⟨.polynomial 69, [20, 0, 15, 72, 6], ⟨126, true, (35263/200000)⟩⟩, ⟨.polynomial 70, [71, 64, 5, 65, 43], ⟨489, true, (57373/500000)⟩⟩, ⟨.polynomial 71, [14, 63, 83, 71, 54], ⟨139, true, (64563/500000)⟩⟩, ⟨.polynomial 10, [18, 64, 76, 65, 49], ⟨189, true, (1221/10000)⟩⟩, ⟨.polynomial 12, [15, 68, 22, 74, 44], ⟨48, true, (3707/25000)⟩⟩, ⟨.polynomial 13, [82, 41, 20, 75, 44], ⟨248, true, (114819/1000000)⟩⟩]
def state12 : List Endpoint := [⟨248, true, (114819/1000000)⟩, ⟨48, true, (3707/25000)⟩, ⟨189, true, (1221/10000)⟩, ⟨139, true, (64563/500000)⟩, ⟨489, true, (57373/500000)⟩, ⟨126, true, (35263/200000)⟩, ⟨268, true, (12423/125000)⟩, ⟨126, true, (10909/62500)⟩] ++ kept12
theorem checked12 : replayWithCorners facts clauses kept12 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.polynomial 72, [76, 68, 9, 70, 46], ⟨148, true, (72109/500000)⟩⟩, ⟨.polynomial 15, [23, 68, 80, 70, 52], ⟨149, true, (51757/500000)⟩⟩, ⟨.polynomial 17, [37, 40, 74, 25, 5, 15, 55], ⟨137, true, (17443/125000)⟩⟩, ⟨.polynomial 18, [68, 25, 5, 16, 38, 3, 58], ⟨789, true, (132891/1000000)⟩⟩, ⟨.polynomial 21, [38, 96, 90, 27, 5, 9, 54], ⟨46, true, (30839/250000)⟩⟩, ⟨.polynomial 73, [94, 26, 41, 97, 6, 31, 60], ⟨78, true, (63731/500000)⟩⟩, ⟨.polynomial 74, [71, 28, 42, 85, 5, 46, 55], ⟨147, true, (7347/62500)⟩⟩, ⟨.polynomial 22, [21, 81, 88, 84, 89, 82, 64], ⟨456, true, (102671/500000)⟩⟩]
def state13 : List Endpoint := [⟨456, true, (102671/500000)⟩, ⟨147, true, (7347/62500)⟩, ⟨78, true, (63731/500000)⟩, ⟨46, true, (30839/250000)⟩, ⟨789, true, (132891/1000000)⟩, ⟨137, true, (17443/125000)⟩, ⟨149, true, (51757/500000)⟩, ⟨148, true, (72109/500000)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def steps14 : List Step := [⟨.polynomial 23, [90, 5, 86, 85, 21, 82, 65], ⟨467, true, (13503/100000)⟩⟩, ⟨.polynomial 24, [87, 18, 20, 83, 15, 6, 66], ⟨678, true, (7771/62500)⟩⟩, ⟨.polynomial 25, [12, 95, 30, 84, 89, 47, 60], ⟨369, true, (108123/1000000)⟩⟩, ⟨.polynomial 75, [4, 94, 37, 87, 24, 20, 66], ⟨378, true, (36987/200000)⟩⟩, ⟨.polynomial 29, [12, 47, 16, 38, 34, 77, 61], ⟨147, true, (117911/1000000)⟩⟩, ⟨.polynomial 76, [51, 78, 26, 22, 97, 12, 63], ⟨347, true, (217651/1000000)⟩⟩, ⟨.polynomial 30, [53, 79, 94, 23, 98, 82, 64], ⟨357, true, (17851/100000)⟩⟩, ⟨.polynomial 31, [99, 17, 87, 36, 30, 80, 60], ⟨279, true, (194777/1000000)⟩⟩]
def state14 : List Endpoint := [⟨279, true, (194777/1000000)⟩, ⟨357, true, (17851/100000)⟩, ⟨347, true, (217651/1000000)⟩, ⟨147, true, (117911/1000000)⟩, ⟨378, true, (36987/200000)⟩, ⟨369, true, (108123/1000000)⟩, ⟨678, true, (7771/62500)⟩, ⟨467, true, (13503/100000)⟩] ++ state13
theorem checked14 : replayWithCorners facts clauses state13 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.polynomial 77, [108, 6, 32, 94, 35, 44, 66], ⟨67, true, (48829/500000)⟩⟩, ⟨.polynomial 35, [108, 12, 99], ⟨24, true, (77339/250000)⟩⟩, ⟨.polynomial 78, [108, 1, 91], ⟨37, true, (141829/500000)⟩⟩, ⟨.polynomial 79, [48, 13, 84], ⟨18, true, (383051/1000000)⟩⟩, ⟨.polynomial 39, [105, 25, 94], ⟨123, true, (72463/200000)⟩⟩, ⟨.polynomial 40, [103, 102, 13], ⟨245, true, (195671/500000)⟩⟩, ⟨.polynomial 80, [77, 104, 27], ⟨146, false, (150577/250000)⟩⟩, ⟨.polynomial 41, [105, 101, 14], ⟨247, true, (32103/100000)⟩⟩]
def state15 : List Endpoint := [⟨247, true, (32103/100000)⟩, ⟨146, false, (150577/250000)⟩, ⟨245, true, (195671/500000)⟩, ⟨123, true, (72463/200000)⟩, ⟨18, true, (383051/1000000)⟩, ⟨37, true, (141829/500000)⟩, ⟨24, true, (77339/250000)⟩, ⟨67, true, (48829/500000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.polynomial 43, [102, 30, 14], ⟨278, true, (3959/12500)⟩⟩, ⟨.polynomial 44, [10, 97, 52], ⟨359, true, (50421/125000)⟩⟩, ⟨.polynomial 45, [23, 14, 91], ⟨138, true, (417479/1000000)⟩⟩, ⟨.polynomial 81, [14, 18, 55], ⟨146, true, (376489/1000000)⟩⟩, ⟨.polynomial 46, [19, 58, 61], ⟨469, true, (409713/1000000)⟩⟩, ⟨.polynomial 48, [57, 94, 19], ⟨168, true, (85221/250000)⟩⟩, ⟨.polynomial 49, [11, 90], ⟨78, true, (128513/1000000)⟩⟩, ⟨.polynomial 82, [39, 62], ⟨589, true, (135651/1000000)⟩⟩]
def state16 : List Endpoint := [⟨589, true, (135651/1000000)⟩, ⟨78, true, (128513/1000000)⟩, ⟨168, true, (85221/250000)⟩, ⟨469, true, (409713/1000000)⟩, ⟨146, true, (376489/1000000)⟩, ⟨138, true, (417479/1000000)⟩, ⟨359, true, (50421/125000)⟩, ⟨278, true, (3959/12500)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def kept17 : List Endpoint := [⟨589, true, (135651/1000000)⟩, ⟨78, true, (128513/1000000)⟩, ⟨168, true, (85221/250000)⟩, ⟨469, true, (409713/1000000)⟩, ⟨146, true, (376489/1000000)⟩, ⟨138, true, (417479/1000000)⟩, ⟨359, true, (50421/125000)⟩, ⟨278, true, (3959/12500)⟩, ⟨247, true, (32103/100000)⟩, ⟨146, false, (150577/250000)⟩, ⟨245, true, (195671/500000)⟩, ⟨123, true, (72463/200000)⟩, ⟨18, true, (383051/1000000)⟩, ⟨37, true, (141829/500000)⟩, ⟨24, true, (77339/250000)⟩, ⟨279, true, (194777/1000000)⟩, ⟨357, true, (17851/100000)⟩, ⟨347, true, (217651/1000000)⟩, ⟨147, true, (117911/1000000)⟩, ⟨369, true, (108123/1000000)⟩, ⟨789, true, (132891/1000000)⟩, ⟨137, true, (17443/125000)⟩, ⟨149, true, (51757/500000)⟩, ⟨148, true, (72109/500000)⟩, ⟨248, true, (114819/1000000)⟩, ⟨48, true, (3707/25000)⟩, ⟨139, true, (64563/500000)⟩, ⟨489, true, (57373/500000)⟩, ⟨126, true, (35263/200000)⟩, ⟨268, true, (12423/125000)⟩, ⟨278, false, (511973/1000000)⟩, ⟨13, true, (82339/250000)⟩, ⟨289, true, (705797/1000000)⟩, ⟨128, true, (361699/500000)⟩, ⟨249, true, (705797/1000000)⟩, ⟨124, true, (361699/500000)⟩, ⟨58, true, (196551/500000)⟩, ⟨27, true, (26963/200000)⟩, ⟨127, true, (231351/1000000)⟩, ⟨17, true, (162589/1000000)⟩, ⟨16, true, (35839/250000)⟩, ⟨234, true, (70131/500000)⟩, ⟨235, true, (73597/200000)⟩, ⟨356, true, (36397/200000)⟩, ⟨389, false, (69/100)⟩, ⟨138, false, (69/100)⟩, ⟨358, false, (438581/1000000)⟩, ⟨135, false, (859049/1000000)⟩, ⟨345, false, (438581/1000000)⟩, ⟨289, false, (875473/1000000)⟩, ⟨128, false, (9199555480233/11000000000000)⟩, ⟨259, false, (367261/500000)⟩, ⟨125, false, (201500659771/250000000000)⟩, ⟨249, false, (875473/1000000)⟩, ⟨247, false, (508705951899/1000000000000)⟩, ⟨124, false, (435811271613/500000000000)⟩, ⟨237, false, (250386430187/500000000000)⟩, ⟨123, false, (320769797271/500000000000)⟩, ⟨15, false, (320778346139/500000000000)⟩, ⟨14, false, (373411/500000)⟩, ⟨38, false, (6154726801413/11000000000000)⟩, ⟨13, false, (320778346139/500000000000)⟩, ⟨35, false, (859049/1000000)⟩, ⟨28, false, (1125896309437/2200000000000)⟩, ⟨25, false, (158362384713/250000000000)⟩, ⟨178, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (76612936383/275000000000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (67326049839/500000000000)⟩, ⟨379, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (561419/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨129, true, (111766842837/1000000000000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (279/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked17 : references state16 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 17, 18, 19, 21, 28, 29, 30, 31, 32, 33, 35, 36, 37, 38, 44, 50, 52, 53, 54, 55, 56, 57, 58, 61, 64, 70, 71, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125] = some kept17 := by decide +kernel

def steps17 : List Step := [⟨.barycentric ⟨(0,2,5), 7, 4,8, true⟩, [64, 79, 87, 37, 25, 24, 70], ⟨478, true, (104319/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [64, 30, 86, 91, 89, 9, 0], ⟨467, true, (68247/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 4,8, true⟩, [64, 18, 89, 15, 27, 78, 72], ⟨478, true, (104487/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [65, 19, 90, 16, 89, 29, 70], ⟨179, true, (9691/100000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,8, true⟩, [65, 78, 44, 93, 29, 80, 27], ⟨468, true, (108437/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 6,8, false⟩, [64, 23, 44, 93, 90, 0, 7], ⟨678, true, (127229/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,9, false⟩, [63, 80, 34, 90, 21, 78, 2], ⟨679, true, (677/6250)⟩⟩, ⟨.barycentric ⟨(2,3,7), 6, 1,9, true⟩, [63, 80, 84, 91, 85, 33, 3], ⟨169, true, (26413/250000)⟩⟩]
def state17 : List Endpoint := [⟨169, true, (26413/250000)⟩, ⟨679, true, (677/6250)⟩, ⟨678, true, (127229/1000000)⟩, ⟨468, true, (108437/1000000)⟩, ⟨179, true, (9691/100000)⟩, ⟨478, true, (104487/1000000)⟩, ⟨467, true, (68247/500000)⟩, ⟨478, true, (104319/1000000)⟩] ++ kept17
theorem checked17 : replayWithCorners facts clauses kept17 steps17 = some state17 := by
  decide +kernel

def steps18 : List Step := [⟨.barycentric ⟨(2,4,1), 6, 2,8, false⟩, [63, 12, 36, 89, 32, 41], ⟨268, true, (10041/100000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [64, 13, 37, 90, 91, 85, 14], ⟨368, true, (127621/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,8, false⟩, [65, 28, 48, 18, 92, 86, 15], ⟨378, true, (212509/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 2,9, true⟩, [65, 9, 88, 92, 45, 26], ⟨269, true, (1029/6250)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 8,9, true⟩, [65, 15, 0, 93, 61, 39], ⟨689, false, (119251/200000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 6, 4,5, false⟩, [63, 15, 4, 41, 23, 84, 83], ⟨456, true, (54901/250000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 7, 2,4, true⟩, [64, 79, 21, 52, 69, 38], ⟨247, false, (25091/50000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 7, 4,1, false⟩, [65, 80, 22, 53, 50, 38], ⟨147, true, (120337/1000000)⟩⟩]
def state18 : List Endpoint := [⟨147, true, (120337/1000000)⟩, ⟨247, false, (25091/50000)⟩, ⟨456, true, (54901/250000)⟩, ⟨689, false, (119251/200000)⟩, ⟨269, true, (1029/6250)⟩, ⟨378, true, (212509/1000000)⟩, ⟨368, true, (127621/1000000)⟩, ⟨268, true, (10041/100000)⟩] ++ state17
theorem checked18 : replayWithCorners facts clauses state17 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.barycentric ⟨(2,8,1), 7, 4,9, false⟩, [66, 81, 23, 54, 50, 38, 43], ⟨479, true, (34719/200000)⟩⟩, ⟨.barycentric ⟨(2,8,7), 6, 0,1, true⟩, [47, 11, 8, 94, 108, 56, 29], ⟨16, true, (31867/200000)⟩⟩, ⟨.barycentric ⟨(2,8,7), 6, 2,9, true⟩, [48, 12, 9, 95, 33, 50], ⟨269, true, (20801/125000)⟩⟩, ⟨.barycentric ⟨(3,8,1), 7, 5,1, false⟩, [64, 84, 8, 40, 94, 87], ⟨157, true, (132011/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,1), 7, 5,9, false⟩, [65, 85, 9, 41, 26, 87, 20], ⟨579, true, (143457/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,9), 7, 0,1, true⟩, [65, 41, 93, 10, 52, 33, 107], ⟨17, true, (88807/500000)⟩⟩, ⟨.barycentric ⟨(3,8,9), 7, 2,1, true⟩, [66, 42, 94, 11, 33, 55, 100], ⟨127, true, (121229/500000)⟩⟩, ⟨.barycentric ⟨(3,8,9), 7, 1,6, false⟩, [67, 43, 95, 12, 97, 25, 15], ⟨167, true, (130307/1000000)⟩⟩]
def state19 : List Endpoint := [⟨167, true, (130307/1000000)⟩, ⟨127, true, (121229/500000)⟩, ⟨17, true, (88807/500000)⟩, ⟨579, true, (143457/1000000)⟩, ⟨157, true, (132011/1000000)⟩, ⟨269, true, (20801/125000)⟩, ⟨16, true, (31867/200000)⟩, ⟨479, true, (34719/200000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def kept20 : List Endpoint := [⟨167, true, (130307/1000000)⟩, ⟨127, true, (121229/500000)⟩, ⟨17, true, (88807/500000)⟩, ⟨579, true, (143457/1000000)⟩, ⟨157, true, (132011/1000000)⟩, ⟨269, true, (20801/125000)⟩, ⟨16, true, (31867/200000)⟩, ⟨479, true, (34719/200000)⟩, ⟨147, true, (120337/1000000)⟩, ⟨247, false, (25091/50000)⟩, ⟨456, true, (54901/250000)⟩, ⟨689, false, (119251/200000)⟩, ⟨378, true, (212509/1000000)⟩, ⟨368, true, (127621/1000000)⟩, ⟨268, true, (10041/100000)⟩, ⟨169, true, (26413/250000)⟩, ⟨679, true, (677/6250)⟩, ⟨678, true, (127229/1000000)⟩, ⟨179, true, (9691/100000)⟩, ⟨478, true, (104487/1000000)⟩, ⟨467, true, (68247/500000)⟩, ⟨78, true, (128513/1000000)⟩, ⟨146, false, (150577/250000)⟩, ⟨24, true, (77339/250000)⟩, ⟨279, true, (194777/1000000)⟩, ⟨347, true, (217651/1000000)⟩, ⟨369, true, (108123/1000000)⟩, ⟨137, true, (17443/125000)⟩, ⟨148, true, (72109/500000)⟩, ⟨248, true, (114819/1000000)⟩, ⟨58, true, (196551/500000)⟩, ⟨234, true, (70131/500000)⟩, ⟨235, true, (73597/200000)⟩, ⟨356, true, (36397/200000)⟩, ⟨389, false, (69/100)⟩, ⟨138, false, (69/100)⟩, ⟨358, false, (438581/1000000)⟩, ⟨135, false, (859049/1000000)⟩, ⟨345, false, (438581/1000000)⟩, ⟨289, false, (875473/1000000)⟩, ⟨128, false, (9199555480233/11000000000000)⟩, ⟨259, false, (367261/500000)⟩, ⟨125, false, (201500659771/250000000000)⟩, ⟨249, false, (875473/1000000)⟩, ⟨124, false, (435811271613/500000000000)⟩, ⟨237, false, (250386430187/500000000000)⟩, ⟨123, false, (320769797271/500000000000)⟩, ⟨15, false, (320778346139/500000000000)⟩, ⟨38, false, (6154726801413/11000000000000)⟩, ⟨35, false, (859049/1000000)⟩, ⟨28, false, (1125896309437/2200000000000)⟩, ⟨25, false, (158362384713/250000000000)⟩, ⟨178, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (76612936383/275000000000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (67326049839/500000000000)⟩, ⟨379, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (561419/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨129, true, (111766842837/1000000000000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (279/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked20 : references state19 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 14, 15, 16, 17, 18, 20, 21, 22, 25, 33, 38, 39, 41, 43, 45, 47, 48, 60, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 79, 80, 81, 82, 84, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116] = some kept20 := by decide +kernel

def steps20 : List Step := [⟨.barycentric ⟨(4,1,6), 7, 0,2, false⟩, [22, 0, 20, 8, 23, 78, 77], ⟨27, true, (139807/1000000)⟩⟩, ⟨.polynomial 54, [65, 1], ⟨124, true, (730157/1000000)⟩⟩, ⟨.polynomial 55, [66, 18], ⟨249, true, (70817/100000)⟩⟩, ⟨.polynomial 56, [67, 3], ⟨128, true, (730157/1000000)⟩⟩, ⟨.polynomial 57, [68, 20], ⟨289, true, (70817/100000)⟩⟩, ⟨.polynomial 58, [82, 77, 19], ⟨28, true, (28641/100000)⟩⟩, ⟨.polynomial 59, [82, 12, 67], ⟨13, true, (69067/200000)⟩⟩, ⟨.polynomial 60, [83, 79, 20], ⟨38, true, (313621/1000000)⟩⟩]
def state20 : List Endpoint := [⟨38, true, (313621/1000000)⟩, ⟨13, true, (69067/200000)⟩, ⟨28, true, (28641/100000)⟩, ⟨289, true, (70817/100000)⟩, ⟨128, true, (730157/1000000)⟩, ⟨249, true, (70817/100000)⟩, ⟨124, true, (730157/1000000)⟩, ⟨27, true, (139807/1000000)⟩] ++ kept20
theorem checked20 : replayWithCorners facts clauses kept20 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.polynomial 0, [10, 29, 60], ⟨18, true, (399127/1000000)⟩⟩, ⟨.polynomial 61, [80, 14, 35], ⟨239, true, (367531/1000000)⟩⟩, ⟨.polynomial 1, [78, 77, 20], ⟨245, true, (101401/250000)⟩⟩, ⟨.polynomial 62, [79, 75, 31], ⟨247, true, (161247/500000)⟩⟩, ⟨.polynomial 83, [78, 13, 16], ⟨125, true, (467469/1000000)⟩⟩, ⟨.polynomial 3, [53, 14, 65], ⟨278, false, (250433/500000)⟩⟩, ⟨.polynomial 63, [78, 28, 31], ⟨278, true, (320639/1000000)⟩⟩, ⟨.polynomial 64, [40, 74, 22], ⟨349, true, (242123/500000)⟩⟩]
def state21 : List Endpoint := [⟨349, true, (242123/500000)⟩, ⟨278, true, (320639/1000000)⟩, ⟨278, false, (250433/500000)⟩, ⟨125, true, (467469/1000000)⟩, ⟨247, true, (161247/500000)⟩, ⟨245, true, (101401/250000)⟩, ⟨239, true, (367531/1000000)⟩, ⟨18, true, (399127/1000000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def steps22 : List Step := [⟨.polynomial 65, [43, 28, 68], ⟨138, true, (445053/1000000)⟩⟩, ⟨.polynomial 84, [37, 24, 33], ⟨469, true, (418409/1000000)⟩⟩, ⟨.polynomial 66, [71, 21, 34], ⟨569, true, (344777/1000000)⟩⟩, ⟨.polynomial 67, [17, 83, 87, 20, 28], ⟨126, true, (721/4000)⟩⟩, ⟨.polynomial 68, [88, 16, 49, 0, 64], ⟨268, true, (2033/20000)⟩⟩, ⟨.polynomial 69, [22, 0, 17, 85, 7], ⟨126, true, (9239/50000)⟩⟩, ⟨.polynomial 85, [86, 17, 1, 46, 8], ⟨269, true, (171021/1000000)⟩⟩, ⟨.polynomial 70, [86, 79, 7, 80, 61], ⟨489, true, (122403/1000000)⟩⟩]
def state22 : List Endpoint := [⟨489, true, (122403/1000000)⟩, ⟨269, true, (171021/1000000)⟩, ⟨126, true, (9239/50000)⟩, ⟨268, true, (2033/20000)⟩, ⟨126, true, (721/4000)⟩, ⟨569, true, (344777/1000000)⟩, ⟨469, true, (418409/1000000)⟩, ⟨138, true, (445053/1000000)⟩] ++ state21
theorem checked22 : replayWithCorners facts clauses state21 steps22 = some state22 := by
  decide +kernel

def steps23 : List Step := [⟨.polynomial 71, [17, 78, 97, 86, 71], ⟨139, true, (65721/500000)⟩⟩, ⟨.polynomial 86, [23, 77, 26, 53, 65], ⟨147, true, (30751/250000)⟩⟩, ⟨.polynomial 87, [13, 78, 27, 81, 66], ⟨157, true, (132749/1000000)⟩⟩, ⟨.polynomial 10, [23, 81, 92, 82, 69], ⟨189, true, (384/3125)⟩⟩, ⟨.polynomial 12, [20, 85, 58, 91, 64], ⟨48, true, (74929/500000)⟩⟩, ⟨.polynomial 13, [98, 57, 25, 92, 64], ⟨248, true, (2357/20000)⟩⟩, ⟨.polynomial 72, [93, 85, 13, 87, 66], ⟨148, true, (153447/1000000)⟩⟩, ⟨.polynomial 15, [28, 85, 96, 87, 72], ⟨149, true, (51907/500000)⟩⟩]
def state23 : List Endpoint := [⟨149, true, (51907/500000)⟩, ⟨148, true, (153447/1000000)⟩, ⟨248, true, (2357/20000)⟩, ⟨48, true, (74929/500000)⟩, ⟨189, true, (384/3125)⟩, ⟨157, true, (132749/1000000)⟩, ⟨147, true, (30751/250000)⟩, ⟨139, true, (65721/500000)⟩] ++ state22
theorem checked23 : replayWithCorners facts clauses state22 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.polynomial 17, [50, 63, 91, 30, 7, 20, 75], ⟨137, true, (35377/250000)⟩⟩, ⟨.polynomial 88, [6, 3, 85, 22, 88, 21, 77], ⟨578, true, (82151/500000)⟩⟩, ⟨.polynomial 18, [86, 31, 6, 22, 52, 4, 78], ⟨789, true, (134127/1000000)⟩⟩, ⟨.polynomial 73, [110, 31, 54, 113, 6, 36, 79], ⟨78, true, (6537/50000)⟩⟩, ⟨.polynomial 24, [100, 19, 21, 97, 15, 3, 82], ⟨678, true, (133419/1000000)⟩⟩, ⟨.polynomial 89, [33, 96, 9, 107, 102, 49, 76], ⟨137, true, (143853/1000000)⟩⟩, ⟨.polynomial 76, [69, 90, 26, 21, 108, 7, 78], ⟨347, true, (59601/250000)⟩⟩, ⟨.polynomial 30, [71, 91, 105, 22, 109, 94, 79], ⟨357, true, (183349/1000000)⟩⟩]
def state24 : List Endpoint := [⟨357, true, (183349/1000000)⟩, ⟨347, true, (59601/250000)⟩, ⟨137, true, (143853/1000000)⟩, ⟨678, true, (133419/1000000)⟩, ⟨78, true, (6537/50000)⟩, ⟨789, true, (134127/1000000)⟩, ⟨578, true, (82151/500000)⟩, ⟨137, true, (35377/250000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.polynomial 31, [110, 12, 99, 36, 30, 92, 75], ⟨279, true, (39527/200000)⟩⟩, ⟨.polynomial 77, [119, 4, 32, 105, 35, 41, 81], ⟨67, true, (20769/200000)⟩⟩, ⟨.polynomial 90, [94, 23, 8, 57, 97, 58, 53], ⟨157, true, (267/2000)⟩⟩, ⟨.polynomial 78, [119, 1, 103], ⟨37, true, (57969/200000)⟩⟩, ⟨.polynomial 79, [46, 8, 96], ⟨18, true, (200677/500000)⟩⟩, ⟨.polynomial 39, [116, 23, 106], ⟨123, true, (18539/50000)⟩⟩, ⟨.polynomial 43, [110, 25, 9], ⟨278, true, (328069/1000000)⟩⟩, ⟨.polynomial 45, [9, 59, 99], ⟨138, true, (224681/500000)⟩⟩]
def state25 : List Endpoint := [⟨138, true, (224681/500000)⟩, ⟨278, true, (328069/1000000)⟩, ⟨123, true, (18539/50000)⟩, ⟨18, true, (200677/500000)⟩, ⟨37, true, (57969/200000)⟩, ⟨157, true, (267/2000)⟩, ⟨67, true, (20769/200000)⟩, ⟨279, true, (39527/200000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def kept26 : List Endpoint := [⟨138, true, (224681/500000)⟩, ⟨278, true, (328069/1000000)⟩, ⟨123, true, (18539/50000)⟩, ⟨18, true, (200677/500000)⟩, ⟨37, true, (57969/200000)⟩, ⟨157, true, (267/2000)⟩, ⟨279, true, (39527/200000)⟩, ⟨357, true, (183349/1000000)⟩, ⟨347, true, (59601/250000)⟩, ⟨137, true, (143853/1000000)⟩, ⟨678, true, (133419/1000000)⟩, ⟨789, true, (134127/1000000)⟩, ⟨149, true, (51907/500000)⟩, ⟨148, true, (153447/1000000)⟩, ⟨248, true, (2357/20000)⟩, ⟨48, true, (74929/500000)⟩, ⟨147, true, (30751/250000)⟩, ⟨139, true, (65721/500000)⟩, ⟨489, true, (122403/1000000)⟩, ⟨269, true, (171021/1000000)⟩, ⟨126, true, (9239/50000)⟩, ⟨268, true, (2033/20000)⟩, ⟨569, true, (344777/1000000)⟩, ⟨469, true, (418409/1000000)⟩, ⟨278, false, (250433/500000)⟩, ⟨247, true, (161247/500000)⟩, ⟨245, true, (101401/250000)⟩, ⟨13, true, (69067/200000)⟩, ⟨128, true, (730157/1000000)⟩, ⟨249, true, (70817/100000)⟩, ⟨124, true, (730157/1000000)⟩, ⟨27, true, (139807/1000000)⟩, ⟨167, true, (130307/1000000)⟩, ⟨127, true, (121229/500000)⟩, ⟨17, true, (88807/500000)⟩, ⟨479, true, (34719/200000)⟩, ⟨247, false, (25091/50000)⟩, ⟨689, false, (119251/200000)⟩, ⟨467, true, (68247/500000)⟩, ⟨58, true, (196551/500000)⟩, ⟨235, true, (73597/200000)⟩, ⟨356, true, (36397/200000)⟩, ⟨389, false, (69/100)⟩, ⟨138, false, (69/100)⟩, ⟨358, false, (438581/1000000)⟩, ⟨135, false, (859049/1000000)⟩, ⟨345, false, (438581/1000000)⟩, ⟨289, false, (875473/1000000)⟩, ⟨128, false, (9199555480233/11000000000000)⟩, ⟨259, false, (367261/500000)⟩, ⟨125, false, (201500659771/250000000000)⟩, ⟨249, false, (875473/1000000)⟩, ⟨124, false, (435811271613/500000000000)⟩, ⟨237, false, (250386430187/500000000000)⟩, ⟨123, false, (320769797271/500000000000)⟩, ⟨15, false, (320778346139/500000000000)⟩, ⟨38, false, (6154726801413/11000000000000)⟩, ⟨35, false, (859049/1000000)⟩, ⟨28, false, (1125896309437/2200000000000)⟩, ⟨25, false, (158362384713/250000000000)⟩, ⟨178, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (76612936383/275000000000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (67326049839/500000000000)⟩, ⟨379, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (561419/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨129, true, (111766842837/1000000000000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (279/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked26 : references state25 [0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 11, 13, 16, 17, 18, 19, 22, 23, 24, 25, 26, 27, 29, 30, 34, 36, 37, 41, 44, 45, 46, 47, 48, 49, 50, 55, 57, 59, 68, 78, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127] = some kept26 := by decide +kernel

def steps26 : List Step := [⟨.polynomial 81, [16, 38, 32], ⟨146, true, (77961/200000)⟩⟩, ⟨.polynomial 48, [33, 61, 11], ⟨168, true, (178363/500000)⟩⟩, ⟨.polynomial 49, [6, 58], ⟨78, true, (32829/250000)⟩⟩, ⟨.polynomial 51, [81, 39], ⟨234, true, (7107/50000)⟩⟩, ⟨.polynomial 82, [26, 41], ⟨589, true, (143823/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 4,8, true⟩, [64, 79, 87, 36, 20, 19, 70], ⟨478, true, (20999/200000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [64, 27, 86, 91, 89, 31, 0], ⟨467, true, (136883/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [64, 14, 89, 11, 88, 24, 69], ⟨179, true, (97161/1000000)⟩⟩]
def state26 : List Endpoint := [⟨179, true, (97161/1000000)⟩, ⟨467, true, (136883/1000000)⟩, ⟨478, true, (20999/200000)⟩, ⟨589, true, (143823/1000000)⟩, ⟨234, true, (7107/50000)⟩, ⟨78, true, (32829/250000)⟩, ⟨168, true, (178363/500000)⟩, ⟨146, true, (77961/200000)⟩] ++ kept26
theorem checked26 : replayWithCorners facts clauses kept26 steps26 = some state26 := by
  decide +kernel

def steps27 : List Step := [⟨.barycentric ⟨(2,3,1), 6, 7,9, false⟩, [62, 77, 28, 87, 14, 75, 0], ⟨679, true, (108771/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,7), 6, 1,9, true⟩, [62, 77, 81, 88, 82, 26, 1], ⟨169, true, (106239/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 2,8, false⟩, [62, 9, 30, 86, 24, 38], ⟨268, true, (102889/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [63, 10, 31, 87, 88, 82, 11], ⟨368, true, (65511/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 1,8, false⟩, [64, 11, 32, 88, 60, 25], ⟨168, false, (537263/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,8, false⟩, [65, 29, 46, 38, 90, 84, 13], ⟨378, true, (224851/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 8,9, true⟩, [65, 37, 33, 90, 61, 32], ⟨689, false, (587541/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 8,9, true⟩, [66, 50, 21, 40, 62, 33], ⟨789, false, (10241/31250)⟩⟩]
def state27 : List Endpoint := [⟨789, false, (10241/31250)⟩, ⟨689, false, (587541/1000000)⟩, ⟨378, true, (224851/1000000)⟩, ⟨168, false, (537263/1000000)⟩, ⟨368, true, (65511/500000)⟩, ⟨268, true, (102889/1000000)⟩, ⟨169, true, (106239/1000000)⟩, ⟨679, true, (108771/1000000)⟩] ++ state26
theorem checked27 : replayWithCorners facts clauses state26 steps27 = some state27 := by
  decide +kernel

def steps28 : List Step := [⟨.barycentric ⟨(2,8,1), 6, 4,5, false⟩, [64, 14, 5, 36, 42, 82, 81], ⟨456, true, (115731/500000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 7, 2,4, true⟩, [65, 77, 18, 50, 69, 31], ⟨247, false, (3049/6250)⟩⟩, ⟨.barycentric ⟨(2,8,1), 7, 4,1, false⟩, [66, 78, 19, 51, 48, 31], ⟨147, true, (125679/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 7, 4,9, false⟩, [67, 79, 20, 52, 48, 31, 37], ⟨479, true, (22051/125000)⟩⟩, ⟨.barycentric ⟨(2,8,7), 6, 0,1, true⟩, [44, 30, 9, 92, 106, 54, 23], ⟨16, true, (41909/250000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 4,8, true⟩, [66, 26, 30, 28, 92, 86, 34], ⟨478, true, (105901/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,1), 7, 5,1, false⟩, [65, 82, 8, 31, 92, 85], ⟨157, true, (133751/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,9), 7, 0,1, true⟩, [65, 34, 90, 9, 50, 26, 104], ⟨17, true, (183611/1000000)⟩⟩]
def state28 : List Endpoint := [⟨17, true, (183611/1000000)⟩, ⟨157, true, (133751/1000000)⟩, ⟨478, true, (105901/1000000)⟩, ⟨16, true, (41909/250000)⟩, ⟨479, true, (22051/125000)⟩, ⟨147, true, (125679/1000000)⟩, ⟨247, false, (3049/6250)⟩, ⟨456, true, (115731/500000)⟩] ++ state27
theorem checked28 : replayWithCorners facts clauses state27 steps28 = some state28 := by
  decide +kernel

def kept29 : List Endpoint := [⟨17, true, (183611/1000000)⟩, ⟨157, true, (133751/1000000)⟩, ⟨478, true, (105901/1000000)⟩, ⟨16, true, (41909/250000)⟩, ⟨479, true, (22051/125000)⟩, ⟨147, true, (125679/1000000)⟩, ⟨247, false, (3049/6250)⟩, ⟨456, true, (115731/500000)⟩, ⟨789, false, (10241/31250)⟩, ⟨689, false, (587541/1000000)⟩, ⟨378, true, (224851/1000000)⟩, ⟨168, false, (537263/1000000)⟩, ⟨368, true, (65511/500000)⟩, ⟨268, true, (102889/1000000)⟩, ⟨169, true, (106239/1000000)⟩, ⟨679, true, (108771/1000000)⟩, ⟨179, true, (97161/1000000)⟩, ⟨467, true, (136883/1000000)⟩, ⟨589, true, (143823/1000000)⟩, ⟨234, true, (7107/50000)⟩, ⟨78, true, (32829/250000)⟩, ⟨168, true, (178363/500000)⟩, ⟨123, true, (18539/50000)⟩, ⟨279, true, (39527/200000)⟩, ⟨347, true, (59601/250000)⟩, ⟨137, true, (143853/1000000)⟩, ⟨678, true, (133419/1000000)⟩, ⟨789, true, (134127/1000000)⟩, ⟨148, true, (153447/1000000)⟩, ⟨248, true, (2357/20000)⟩, ⟨569, true, (344777/1000000)⟩, ⟨128, true, (730157/1000000)⟩, ⟨58, true, (196551/500000)⟩, ⟨235, true, (73597/200000)⟩, ⟨356, true, (36397/200000)⟩, ⟨389, false, (69/100)⟩, ⟨138, false, (69/100)⟩, ⟨358, false, (438581/1000000)⟩, ⟨135, false, (859049/1000000)⟩, ⟨345, false, (438581/1000000)⟩, ⟨289, false, (875473/1000000)⟩, ⟨128, false, (9199555480233/11000000000000)⟩, ⟨259, false, (367261/500000)⟩, ⟨125, false, (201500659771/250000000000)⟩, ⟨249, false, (875473/1000000)⟩, ⟨124, false, (435811271613/500000000000)⟩, ⟨237, false, (250386430187/500000000000)⟩, ⟨123, false, (320769797271/500000000000)⟩, ⟨15, false, (320778346139/500000000000)⟩, ⟨38, false, (6154726801413/11000000000000)⟩, ⟨35, false, (859049/1000000)⟩, ⟨178, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (76612936383/275000000000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (67326049839/500000000000)⟩, ⟨379, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (561419/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨129, true, (111766842837/1000000000000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (279/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked29 : references state28 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 19, 20, 21, 22, 26, 30, 32, 33, 34, 35, 37, 38, 46, 52, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111] = some kept29 := by decide +kernel

def steps29 : List Step := [⟨.barycentric ⟨(3,8,9), 7, 2,1, true⟩, [35, 27, 58, 10, 22, 31, 64], ⟨127, true, (245463/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,9), 7, 1,6, false⟩, [36, 28, 59, 11, 61, 22, 15], ⟨167, true, (132859/1000000)⟩⟩, ⟨.barycentric ⟨(1,6,8), 7, 5,9, false⟩, [13, 28, 53, 0, 55, 32, 20], ⟨579, true, (2983/20000)⟩⟩, ⟨.polynomial 54, [66, 1], ⟨124, true, (732709/1000000)⟩⟩, ⟨.polynomial 55, [67, 19], ⟨249, true, (708621/1000000)⟩⟩, ⟨.polynomial 56, [68, 3], ⟨128, true, (732709/1000000)⟩⟩, ⟨.polynomial 57, [69, 21], ⟨289, true, (708621/1000000)⟩⟩, ⟨.polynomial 58, [83, 78, 20], ⟨28, true, (288889/1000000)⟩⟩]
def state29 : List Endpoint := [⟨28, true, (288889/1000000)⟩, ⟨289, true, (708621/1000000)⟩, ⟨128, true, (732709/1000000)⟩, ⟨249, true, (708621/1000000)⟩, ⟨124, true, (732709/1000000)⟩, ⟨579, true, (2983/20000)⟩, ⟨167, true, (132859/1000000)⟩, ⟨127, true, (245463/1000000)⟩] ++ kept29
theorem checked29 : replayWithCorners facts clauses kept29 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.polynomial 59, [83, 11, 68], ⟨13, true, (88409/250000)⟩⟩, ⟨.polynomial 60, [84, 80, 21], ⟨38, true, (158511/500000)⟩⟩, ⟨.polynomial 0, [10, 30, 61], ⟨18, true, (407927/1000000)⟩⟩, ⟨.polynomial 1, [78, 77, 18], ⟨245, true, (208731/500000)⟩⟩, ⟨.polynomial 62, [79, 75, 29], ⟨247, true, (322883/1000000)⟩⟩, ⟨.polynomial 83, [78, 12, 14], ⟨125, true, (236107/500000)⟩⟩, ⟨.polynomial 3, [55, 13, 65], ⟨278, false, (497861/1000000)⟩⟩, ⟨.polynomial 63, [78, 28, 41], ⟨278, true, (82327/250000)⟩⟩]
def state30 : List Endpoint := [⟨278, true, (82327/250000)⟩, ⟨278, false, (497861/1000000)⟩, ⟨125, true, (236107/500000)⟩, ⟨247, true, (322883/1000000)⟩, ⟨245, true, (208731/500000)⟩, ⟨18, true, (407927/1000000)⟩, ⟨38, true, (158511/500000)⟩, ⟨13, true, (88409/250000)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

def steps31 : List Step := [⟨.polynomial 91, [40, 41, 21], ⟨134, true, (15873/31250)⟩⟩, ⟨.polynomial 64, [41, 75, 21], ⟨349, true, (126953/250000)⟩⟩, ⟨.polynomial 65, [43, 28, 69], ⟨138, true, (57713/125000)⟩⟩, ⟨.polynomial 66, [71, 16, 34], ⟨569, true, (350921/1000000)⟩⟩, ⟨.polynomial 67, [16, 83, 87, 19, 26], ⟨126, true, (7459/40000)⟩⟩, ⟨.polynomial 68, [88, 15, 50, 0, 66], ⟨268, true, (103391/1000000)⟩⟩, ⟨.polynomial 69, [21, 0, 16, 85, 7], ⟨126, true, (46961/250000)⟩⟩, ⟨.polynomial 85, [86, 16, 1, 46, 8], ⟨269, true, (43353/250000)⟩⟩]
def state31 : List Endpoint := [⟨269, true, (43353/250000)⟩, ⟨126, true, (46961/250000)⟩, ⟨268, true, (103391/1000000)⟩, ⟨126, true, (7459/40000)⟩, ⟨569, true, (350921/1000000)⟩, ⟨138, true, (57713/125000)⟩, ⟨349, true, (126953/250000)⟩, ⟨134, true, (15873/31250)⟩] ++ state30
theorem checked31 : replayWithCorners facts clauses state30 steps31 = some state31 := by
  decide +kernel

def steps32 : List Step := [⟨.polynomial 70, [86, 79, 6, 80, 63], ⟨489, true, (637/5000)⟩⟩, ⟨.polynomial 71, [16, 78, 97, 86, 73], ⟨139, true, (66323/500000)⟩⟩, ⟨.polynomial 86, [22, 77, 25, 54, 67], ⟨147, true, (25303/200000)⟩⟩, ⟨.polynomial 87, [13, 78, 26, 81, 68], ⟨157, true, (67139/500000)⟩⟩, ⟨.polynomial 10, [22, 81, 92, 82, 71], ⟨189, true, (61587/500000)⟩⟩, ⟨.polynomial 12, [19, 85, 61, 91, 66], ⟨48, true, (7529/50000)⟩⟩, ⟨.polynomial 13, [98, 58, 24, 92, 66], ⟨248, true, (59719/500000)⟩⟩, ⟨.polynomial 72, [93, 85, 12, 87, 68], ⟨148, true, (78489/500000)⟩⟩]
def state32 : List Endpoint := [⟨148, true, (78489/500000)⟩, ⟨248, true, (59719/500000)⟩, ⟨48, true, (7529/50000)⟩, ⟨189, true, (61587/500000)⟩, ⟨157, true, (67139/500000)⟩, ⟨147, true, (25303/200000)⟩, ⟨139, true, (66323/500000)⟩, ⟨489, true, (637/5000)⟩] ++ state31
theorem checked32 : replayWithCorners facts clauses state31 steps32 = some state32 := by
  decide +kernel

def steps33 : List Step := [⟨.polynomial 15, [27, 85, 96, 87, 74], ⟨149, true, (103871/1000000)⟩⟩, ⟨.polynomial 88, [5, 2, 84, 21, 87, 20, 78], ⟨578, true, (166143/1000000)⟩⟩, ⟨.polynomial 18, [85, 29, 5, 21, 50, 3, 79], ⟨789, true, (2691/20000)⟩⟩, ⟨.polynomial 73, [109, 29, 37, 112, 5, 34, 80], ⟨78, true, (131883/1000000)⟩⟩, ⟨.polynomial 23, [103, 61, 99, 19, 23, 96, 83], ⟨467, true, (35323/250000)⟩⟩, ⟨.polynomial 24, [100, 18, 21, 97, 15, 62, 84], ⟨678, true, (137851/1000000)⟩⟩, ⟨.polynomial 89, [32, 96, 9, 107, 102, 48, 78], ⟨137, true, (145793/1000000)⟩⟩, ⟨.polynomial 76, [58, 90, 26, 20, 108, 7, 80], ⟨347, true, (123213/500000)⟩⟩]
def state33 : List Endpoint := [⟨347, true, (123213/500000)⟩, ⟨137, true, (145793/1000000)⟩, ⟨678, true, (137851/1000000)⟩, ⟨467, true, (35323/250000)⟩, ⟨78, true, (131883/1000000)⟩, ⟨789, true, (2691/20000)⟩, ⟨578, true, (166143/1000000)⟩, ⟨149, true, (103871/1000000)⟩] ++ state32
theorem checked33 : replayWithCorners facts clauses state32 steps33 = some state33 := by
  decide +kernel

def kept34 : List Endpoint := [⟨347, true, (123213/500000)⟩, ⟨137, true, (145793/1000000)⟩, ⟨678, true, (137851/1000000)⟩, ⟨467, true, (35323/250000)⟩, ⟨78, true, (131883/1000000)⟩, ⟨789, true, (2691/20000)⟩, ⟨578, true, (166143/1000000)⟩, ⟨149, true, (103871/1000000)⟩, ⟨148, true, (78489/500000)⟩, ⟨248, true, (59719/500000)⟩, ⟨189, true, (61587/500000)⟩, ⟨147, true, (25303/200000)⟩, ⟨139, true, (66323/500000)⟩, ⟨489, true, (637/5000)⟩, ⟨269, true, (43353/250000)⟩, ⟨126, true, (46961/250000)⟩, ⟨268, true, (103391/1000000)⟩, ⟨569, true, (350921/1000000)⟩, ⟨138, true, (57713/125000)⟩, ⟨278, false, (497861/1000000)⟩, ⟨245, true, (208731/500000)⟩, ⟨18, true, (407927/1000000)⟩, ⟨13, true, (88409/250000)⟩, ⟨28, true, (288889/1000000)⟩, ⟨128, true, (732709/1000000)⟩, ⟨249, true, (708621/1000000)⟩, ⟨124, true, (732709/1000000)⟩, ⟨167, true, (132859/1000000)⟩, ⟨127, true, (245463/1000000)⟩, ⟨17, true, (183611/1000000)⟩, ⟨247, false, (3049/6250)⟩, ⟨789, false, (10241/31250)⟩, ⟨689, false, (587541/1000000)⟩, ⟨378, true, (224851/1000000)⟩, ⟨168, false, (537263/1000000)⟩, ⟨169, true, (106239/1000000)⟩, ⟨679, true, (108771/1000000)⟩, ⟨235, true, (73597/200000)⟩, ⟨356, true, (36397/200000)⟩, ⟨389, false, (69/100)⟩, ⟨358, false, (438581/1000000)⟩, ⟨135, false, (859049/1000000)⟩, ⟨345, false, (438581/1000000)⟩, ⟨289, false, (875473/1000000)⟩, ⟨128, false, (9199555480233/11000000000000)⟩, ⟨259, false, (367261/500000)⟩, ⟨125, false, (201500659771/250000000000)⟩, ⟨249, false, (875473/1000000)⟩, ⟨124, false, (435811271613/500000000000)⟩, ⟨237, false, (250386430187/500000000000)⟩, ⟨123, false, (320769797271/500000000000)⟩, ⟨15, false, (320778346139/500000000000)⟩, ⟨38, false, (6154726801413/11000000000000)⟩, ⟨35, false, (859049/1000000)⟩, ⟨178, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (76612936383/275000000000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (67326049839/500000000000)⟩, ⟨379, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (561419/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨129, true, (111766842837/1000000000000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (279/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked34 : references state33 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 13, 14, 15, 16, 17, 18, 20, 21, 25, 28, 29, 31, 32, 34, 35, 36, 38, 39, 40, 46, 48, 49, 50, 51, 54, 55, 73, 74, 75, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118] = some kept34 := by decide +kernel

def steps34 : List Step := [⟨.polynomial 30, [37, 54, 68, 18, 72, 57, 44], ⟨357, true, (185201/1000000)⟩⟩, ⟨.polynomial 92, [67, 11, 37, 25, 15, 55, 35], ⟨279, true, (99839/500000)⟩⟩, ⟨.polynomial 77, [82, 4, 23, 68, 25, 29, 46], ⟨67, true, (13323/125000)⟩⟩, ⟨.polynomial 90, [57, 20, 9, 38, 60, 39, 35], ⟨157, true, (137163/1000000)⟩⟩, ⟨.polynomial 78, [82, 1, 66], ⟨37, true, (36573/125000)⟩⟩, ⟨.polynomial 79, [34, 9, 59], ⟨18, true, (204247/500000)⟩⟩, ⟨.polynomial 39, [79, 21, 69], ⟨123, true, (93461/250000)⟩⟩, ⟨.polynomial 41, [77, 73, 10], ⟨247, true, (81823/250000)⟩⟩]
def state34 : List Endpoint := [⟨247, true, (81823/250000)⟩, ⟨123, true, (93461/250000)⟩, ⟨18, true, (204247/500000)⟩, ⟨37, true, (36573/125000)⟩, ⟨157, true, (137163/1000000)⟩, ⟨67, true, (13323/125000)⟩, ⟨279, true, (99839/500000)⟩, ⟨357, true, (185201/1000000)⟩] ++ kept34
theorem checked34 : replayWithCorners facts clauses kept34 steps34 = some state34 := by
  decide +kernel

def steps35 : List Step := [⟨.polynomial 93, [0, 55, 6], ⟨479, false, (348503/1000000)⟩⟩, ⟨.polynomial 43, [75, 25, 11], ⟨278, true, (167121/500000)⟩⟩, ⟨.polynomial 45, [11, 43, 64], ⟨138, true, (115911/250000)⟩⟩, ⟨.polynomial 81, [22, 14, 38], ⟨146, true, (200333/500000)⟩⟩, ⟨.polynomial 48, [39, 66, 14], ⟨168, true, (36371/100000)⟩⟩, ⟨.polynomial 49, [8, 65], ⟨78, true, (132557/1000000)⟩⟩, ⟨.polynomial 51, [86, 44], ⟨234, true, (4561/31250)⟩⟩, ⟨.polynomial 82, [32, 47], ⟨589, true, (2334/15625)⟩⟩]
def state35 : List Endpoint := [⟨589, true, (2334/15625)⟩, ⟨234, true, (4561/31250)⟩, ⟨78, true, (132557/1000000)⟩, ⟨168, true, (36371/100000)⟩, ⟨146, true, (200333/500000)⟩, ⟨138, true, (115911/250000)⟩, ⟨278, true, (167121/500000)⟩, ⟨479, false, (348503/1000000)⟩] ++ state34
theorem checked35 : replayWithCorners facts clauses state34 steps35 = some state35 := by
  decide +kernel

def steps36 : List Step := [⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [69, 15, 92, 11, 91, 28, 72], ⟨179, true, (24323/250000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,9, false⟩, [67, 80, 32, 90, 15, 78, 0], ⟨679, true, (54543/500000)⟩⟩, ⟨.barycentric ⟨(2,3,7), 6, 1,9, true⟩, [67, 80, 84, 91, 85, 30, 1], ⟨169, true, (21309/200000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 2,8, false⟩, [67, 7, 34, 89, 28, 43], ⟨268, true, (51959/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 1,8, false⟩, [68, 8, 35, 90, 64, 28], ⟨168, false, (533023/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,8, false⟩, [69, 32, 49, 13, 92, 86, 10], ⟨378, true, (9287/40000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 4,9, true⟩, [52, 25, 88, 92, 69, 13], ⟨469, false, (608117/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 8,9, true⟩, [53, 26, 89, 93, 66, 36, 54], ⟨689, false, (289933/500000)⟩⟩]
def state36 : List Endpoint := [⟨689, false, (289933/500000)⟩, ⟨469, false, (608117/1000000)⟩, ⟨378, true, (9287/40000)⟩, ⟨168, false, (533023/1000000)⟩, ⟨268, true, (51959/500000)⟩, ⟨169, true, (21309/200000)⟩, ⟨679, true, (54543/500000)⟩, ⟨179, true, (24323/250000)⟩] ++ state35
theorem checked36 : replayWithCorners facts clauses state35 steps36 = some state36 := by
  decide +kernel

def steps37 : List Step := [⟨.barycentric ⟨(2,8,1), 6, 4,5, false⟩, [68, 11, 4, 39, 44, 84, 83], ⟨456, true, (239281/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 7, 2,4, true⟩, [69, 79, 15, 53, 73, 34], ⟨247, false, (483819/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 7, 4,1, false⟩, [70, 80, 16, 54, 52, 34], ⟨147, true, (127551/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 7, 4,9, false⟩, [71, 81, 17, 55, 52, 34, 40], ⟨479, true, (7121/40000)⟩⟩, ⟨.barycentric ⟨(2,8,7), 6, 0,1, true⟩, [47, 30, 8, 94, 108, 57, 22], ⟨16, true, (170847/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,9), 7, 0,1, true⟩, [68, 34, 90, 7, 51, 23, 104], ⟨17, true, (186347/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,9), 7, 2,1, true⟩, [69, 35, 91, 8, 23, 54, 97], ⟨127, true, (61641/250000)⟩⟩, ⟨.barycentric ⟨(3,8,9), 7, 1,6, false⟩, [70, 36, 92, 9, 94, 18, 12], ⟨167, true, (33511/250000)⟩⟩]
def state37 : List Endpoint := [⟨167, true, (33511/250000)⟩, ⟨127, true, (61641/250000)⟩, ⟨17, true, (186347/1000000)⟩, ⟨16, true, (170847/1000000)⟩, ⟨479, true, (7121/40000)⟩, ⟨147, true, (127551/1000000)⟩, ⟨247, false, (483819/1000000)⟩, ⟨456, true, (239281/1000000)⟩] ++ state36
theorem checked37 : replayWithCorners facts clauses state36 steps37 = some state37 := by
  decide +kernel

def kept38 : List Endpoint := [⟨167, true, (33511/250000)⟩, ⟨127, true, (61641/250000)⟩, ⟨17, true, (186347/1000000)⟩, ⟨16, true, (170847/1000000)⟩, ⟨479, true, (7121/40000)⟩, ⟨147, true, (127551/1000000)⟩, ⟨247, false, (483819/1000000)⟩, ⟨456, true, (239281/1000000)⟩, ⟨689, false, (289933/500000)⟩, ⟨469, false, (608117/1000000)⟩, ⟨378, true, (9287/40000)⟩, ⟨168, false, (533023/1000000)⟩, ⟨268, true, (51959/500000)⟩, ⟨169, true, (21309/200000)⟩, ⟨679, true, (54543/500000)⟩, ⟨179, true, (24323/250000)⟩, ⟨589, true, (2334/15625)⟩, ⟨234, true, (4561/31250)⟩, ⟨78, true, (132557/1000000)⟩, ⟨247, true, (81823/250000)⟩, ⟨157, true, (137163/1000000)⟩, ⟨279, true, (99839/500000)⟩, ⟨347, true, (123213/500000)⟩, ⟨137, true, (145793/1000000)⟩, ⟨678, true, (137851/1000000)⟩, ⟨467, true, (35323/250000)⟩, ⟨148, true, (78489/500000)⟩, ⟨248, true, (59719/500000)⟩, ⟨489, true, (637/5000)⟩, ⟨569, true, (350921/1000000)⟩, ⟨235, true, (73597/200000)⟩, ⟨356, true, (36397/200000)⟩, ⟨389, false, (69/100)⟩, ⟨358, false, (438581/1000000)⟩, ⟨135, false, (859049/1000000)⟩, ⟨345, false, (438581/1000000)⟩, ⟨289, false, (875473/1000000)⟩, ⟨128, false, (9199555480233/11000000000000)⟩, ⟨259, false, (367261/500000)⟩, ⟨125, false, (201500659771/250000000000)⟩, ⟨249, false, (875473/1000000)⟩, ⟨124, false, (435811271613/500000000000)⟩, ⟨123, false, (320769797271/500000000000)⟩, ⟨15, false, (320778346139/500000000000)⟩, ⟨38, false, (6154726801413/11000000000000)⟩, ⟨35, false, (859049/1000000)⟩, ⟨178, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (76612936383/275000000000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (67326049839/500000000000)⟩, ⟨379, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (561419/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨129, true, (111766842837/1000000000000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (279/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked38 : references state37 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 24, 28, 30, 32, 33, 34, 35, 40, 41, 45, 49, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113] = some kept38 := by decide +kernel

def steps38 : List Step := [⟨.barycentric ⟨(4,9,6), 7, 8,9, true⟩, [9, 14, 4, 25, 28, 8], ⟨789, false, (318267/1000000)⟩⟩, ⟨.barycentric ⟨(1,6,8), 7, 5,9, false⟩, [12, 25, 47, 1, 49, 30, 17], ⟨579, true, (76089/500000)⟩⟩, ⟨.polynomial 54, [60, 2], ⟨124, true, (366947/500000)⟩⟩, ⟨.polynomial 55, [61, 17], ⟨249, true, (88617/125000)⟩⟩, ⟨.polynomial 56, [62, 4], ⟨128, true, (366947/500000)⟩⟩, ⟨.polynomial 58, [76, 71, 17], ⟨28, true, (144959/500000)⟩⟩, ⟨.polynomial 59, [76, 9, 61], ⟨13, true, (356847/1000000)⟩⟩, ⟨.polynomial 0, [9, 25, 53], ⟨18, true, (6436/15625)⟩⟩]
def state38 : List Endpoint := [⟨18, true, (6436/15625)⟩, ⟨13, true, (356847/1000000)⟩, ⟨28, true, (144959/500000)⟩, ⟨128, true, (366947/500000)⟩, ⟨249, true, (88617/125000)⟩, ⟨124, true, (366947/500000)⟩, ⟨579, true, (76089/500000)⟩, ⟨789, false, (318267/1000000)⟩] ++ kept38
theorem checked38 : replayWithCorners facts clauses kept38 steps38 = some state38 := by
  decide +kernel

def steps39 : List Step := [⟨.polynomial 1, [70, 69, 15], ⟨245, true, (425281/1000000)⟩⟩, ⟨.polynomial 3, [46, 10, 55], ⟨278, false, (12419/25000)⟩⟩, ⟨.polynomial 63, [68, 22, 34], ⟨278, true, (334769/1000000)⟩⟩, ⟨.polynomial 91, [33, 34, 16], ⟨134, true, (51977/100000)⟩⟩, ⟨.polynomial 64, [34, 65, 16], ⟨349, true, (517451/1000000)⟩⟩, ⟨.polynomial 65, [36, 23, 59], ⟨138, true, (58871/125000)⟩⟩, ⟨.polynomial 66, [61, 12, 28], ⟨569, true, (44283/125000)⟩⟩, ⟨.polynomial 67, [12, 73, 77, 16, 21], ⟨126, true, (11779/62500)⟩⟩]
def state39 : List Endpoint := [⟨126, true, (11779/62500)⟩, ⟨569, true, (44283/125000)⟩, ⟨138, true, (58871/125000)⟩, ⟨349, true, (517451/1000000)⟩, ⟨134, true, (51977/100000)⟩, ⟨278, true, (334769/1000000)⟩, ⟨278, false, (12419/25000)⟩, ⟨245, true, (425281/1000000)⟩] ++ state38
theorem checked39 : replayWithCorners facts clauses state38 steps39 = some state39 := by
  decide +kernel

def steps40 : List Step := [⟨.polynomial 68, [78, 11, 43, 0, 57], ⟨268, true, (104129/1000000)⟩⟩, ⟨.polynomial 94, [79, 38, 13, 75, 23], ⟨269, true, (87327/500000)⟩⟩, ⟨.polynomial 69, [19, 1, 13, 76, 8], ⟨126, true, (94539/500000)⟩⟩, ⟨.polynomial 95, [36, 70, 10, 76, 54], ⟨248, true, (15141/125000)⟩⟩, ⟨.polynomial 70, [77, 70, 7, 71, 55], ⟨489, true, (32361/250000)⟩⟩, ⟨.polynomial 71, [14, 69, 88, 77, 64], ⟨139, true, (133111/1000000)⟩⟩, ⟨.polynomial 86, [19, 68, 23, 48, 59], ⟨147, true, (127889/1000000)⟩⟩, ⟨.polynomial 10, [18, 71, 82, 72, 62], ⟨189, true, (123311/1000000)⟩⟩]
def state40 : List Endpoint := [⟨189, true, (123311/1000000)⟩, ⟨147, true, (127889/1000000)⟩, ⟨139, true, (133111/1000000)⟩, ⟨489, true, (32361/250000)⟩, ⟨248, true, (15141/125000)⟩, ⟨126, true, (94539/500000)⟩, ⟨269, true, (87327/500000)⟩, ⟨268, true, (104129/1000000)⟩] ++ state39
theorem checked40 : replayWithCorners facts clauses state39 steps40 = some state40 := by
  decide +kernel

def steps41 : List Step := [⟨.polynomial 72, [81, 73, 10, 75, 57], ⟨148, true, (79471/500000)⟩⟩, ⟨.polynomial 15, [21, 73, 84, 75, 63], ⟨149, true, (103911/1000000)⟩⟩, ⟨.polynomial 88, [46, 6, 72, 17, 75, 45, 67], ⟨578, true, (21131/125000)⟩⟩, ⟨.polynomial 18, [73, 23, 3, 46, 42, 7, 68], ⟨789, true, (27093/200000)⟩⟩, ⟨.polynomial 23, [90, 51, 86, 16, 47, 83, 70], ⟨467, true, (17991/125000)⟩⟩, ⟨.polynomial 24, [87, 15, 18, 84, 12, 52, 71], ⟨678, true, (70233/500000)⟩⟩, ⟨.polynomial 89, [25, 83, 6, 94, 89, 40, 66], ⟨137, true, (73449/500000)⟩⟩, ⟨.polynomial 76, [48, 77, 50, 17, 95, 6, 68], ⟨347, true, (50713/200000)⟩⟩]
def state41 : List Endpoint := [⟨347, true, (50713/200000)⟩, ⟨137, true, (73449/500000)⟩, ⟨678, true, (70233/500000)⟩, ⟨467, true, (17991/125000)⟩, ⟨789, true, (27093/200000)⟩, ⟨578, true, (21131/125000)⟩, ⟨149, true, (103911/1000000)⟩, ⟨148, true, (79471/500000)⟩] ++ state40
theorem checked41 : replayWithCorners facts clauses state40 steps41 = some state41 := by
  decide +kernel

def steps42 : List Step := [⟨.polynomial 30, [62, 78, 92, 18, 96, 81, 69], ⟨357, true, (186231/1000000)⟩⟩, ⟨.polynomial 92, [91, 9, 47, 28, 15, 79, 44], ⟨279, true, (202183/1000000)⟩⟩, ⟨.polynomial 77, [106, 4, 26, 92, 28, 34, 71], ⟨67, true, (107891/1000000)⟩⟩, ⟨.polynomial 90, [81, 20, 8, 48, 84, 49, 43], ⟨157, true, (2192/15625)⟩⟩, ⟨.polynomial 78, [106, 1, 90], ⟨37, true, (293891/1000000)⟩⟩, ⟨.polynomial 96, [105, 2, 84], ⟨56, true, (293891/1000000)⟩⟩, ⟨.polynomial 41, [100, 96, 9], ⟨247, true, (41241/125000)⟩⟩, ⟨.polynomial 93, [0, 5, 43], ⟨249, true, (88767/125000)⟩⟩]
def state42 : List Endpoint := [⟨249, true, (88767/125000)⟩, ⟨247, true, (41241/125000)⟩, ⟨56, true, (293891/1000000)⟩, ⟨37, true, (293891/1000000)⟩, ⟨157, true, (2192/15625)⟩, ⟨67, true, (107891/1000000)⟩, ⟨279, true, (202183/1000000)⟩, ⟨357, true, (186231/1000000)⟩] ++ state41
theorem checked42 : replayWithCorners facts clauses state41 steps42 = some state42 := by
  decide +kernel

def kept43 : List Endpoint := [⟨249, true, (88767/125000)⟩, ⟨247, true, (41241/125000)⟩, ⟨56, true, (293891/1000000)⟩, ⟨37, true, (293891/1000000)⟩, ⟨157, true, (2192/15625)⟩, ⟨279, true, (202183/1000000)⟩, ⟨357, true, (186231/1000000)⟩, ⟨347, true, (50713/200000)⟩, ⟨137, true, (73449/500000)⟩, ⟨678, true, (70233/500000)⟩, ⟨467, true, (17991/125000)⟩, ⟨789, true, (27093/200000)⟩, ⟨149, true, (103911/1000000)⟩, ⟨148, true, (79471/500000)⟩, ⟨147, true, (127889/1000000)⟩, ⟨139, true, (133111/1000000)⟩, ⟨489, true, (32361/250000)⟩, ⟨248, true, (15141/125000)⟩, ⟨126, true, (94539/500000)⟩, ⟨268, true, (104129/1000000)⟩, ⟨569, true, (44283/125000)⟩, ⟨278, false, (12419/25000)⟩, ⟨245, true, (425281/1000000)⟩, ⟨18, true, (6436/15625)⟩, ⟨13, true, (356847/1000000)⟩, ⟨128, true, (366947/500000)⟩, ⟨124, true, (366947/500000)⟩, ⟨789, false, (318267/1000000)⟩, ⟨167, true, (33511/250000)⟩, ⟨127, true, (61641/250000)⟩, ⟨17, true, (186347/1000000)⟩, ⟨247, false, (483819/1000000)⟩, ⟨689, false, (289933/500000)⟩, ⟨378, true, (9287/40000)⟩, ⟨235, true, (73597/200000)⟩, ⟨356, true, (36397/200000)⟩, ⟨389, false, (69/100)⟩, ⟨358, false, (438581/1000000)⟩, ⟨135, false, (859049/1000000)⟩, ⟨345, false, (438581/1000000)⟩, ⟨289, false, (875473/1000000)⟩, ⟨128, false, (9199555480233/11000000000000)⟩, ⟨259, false, (367261/500000)⟩, ⟨125, false, (201500659771/250000000000)⟩, ⟨249, false, (875473/1000000)⟩, ⟨124, false, (435811271613/500000000000)⟩, ⟨123, false, (320769797271/500000000000)⟩, ⟨15, false, (320778346139/500000000000)⟩, ⟨38, false, (6154726801413/11000000000000)⟩, ⟨35, false, (859049/1000000)⟩, ⟨178, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (76612936383/275000000000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (67326049839/500000000000)⟩, ⟨379, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (561419/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨129, true, (111766842837/1000000000000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (279/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked43 : references state42 [0, 1, 2, 3, 4, 6, 7, 8, 9, 10, 11, 12, 14, 15, 17, 18, 19, 20, 21, 23, 25, 30, 31, 32, 33, 35, 37, 39, 40, 41, 42, 46, 48, 50, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113] = some kept43 := by decide +kernel

def steps43 : List Step := [⟨.polynomial 93, [1, 44, 5], ⟨479, false, (171681/500000)⟩⟩, ⟨.polynomial 43, [63, 20, 10], ⟨278, true, (67519/200000)⟩⟩, ⟨.polynomial 45, [10, 35, 52], ⟨138, true, (472073/1000000)⟩⟩, ⟨.polynomial 81, [17, 13, 31], ⟨146, true, (405861/1000000)⟩⟩, ⟨.polynomial 48, [32, 54, 13], ⟨168, true, (36751/100000)⟩⟩, ⟨.polynomial 49, [8, 53], ⟨78, true, (133149/1000000)⟩⟩, ⟨.polynomial 51, [74, 37], ⟨234, true, (147049/1000000)⟩⟩, ⟨.polynomial 82, [27, 39], ⟨589, true, (9591/62500)⟩⟩]
def state43 : List Endpoint := [⟨589, true, (9591/62500)⟩, ⟨234, true, (147049/1000000)⟩, ⟨78, true, (133149/1000000)⟩, ⟨168, true, (36751/100000)⟩, ⟨146, true, (405861/1000000)⟩, ⟨138, true, (472073/1000000)⟩, ⟨278, true, (67519/200000)⟩, ⟨479, false, (171681/500000)⟩] ++ kept43
theorem checked43 : replayWithCorners facts clauses kept43 steps43 = some state43 := by
  decide +kernel

def steps44 : List Step := [⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [57, 43, 10, 82, 79, 23, 60], ⟨169, true, (53361/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [58, 15, 81, 12, 80, 24, 61], ⟨179, true, (48671/500000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,9, false⟩, [56, 69, 28, 79, 15, 67, 0], ⟨679, true, (109457/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 2,8, false⟩, [56, 7, 29, 77, 28, 36], ⟨268, true, (5229/50000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,8, false⟩, [57, 26, 41, 13, 79, 73, 9], ⟨378, true, (236487/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 1,8, false⟩, [58, 27, 42, 14, 54, 26], ⟨178, false, (238217/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 4,9, true⟩, [45, 24, 76, 80, 58, 13], ⟨469, false, (604907/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 1,8, false⟩, [46, 25, 77, 81, 56, 28, 1], ⟨168, false, (106009/200000)⟩⟩]
def state44 : List Endpoint := [⟨168, false, (106009/200000)⟩, ⟨469, false, (604907/1000000)⟩, ⟨178, false, (238217/1000000)⟩, ⟨378, true, (236487/1000000)⟩, ⟨268, true, (5229/50000)⟩, ⟨679, true, (109457/1000000)⟩, ⟨179, true, (48671/500000)⟩, ⟨169, true, (53361/500000)⟩] ++ state43
theorem checked44 : replayWithCorners facts clauses state43 steps44 = some state44 := by
  decide +kernel

def steps45 : List Step := [⟨.barycentric ⟨(2,4,7), 6, 8,9, true⟩, [47, 26, 78, 82, 56, 32, 43], ⟨689, false, (575201/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 6, 4,5, false⟩, [58, 12, 5, 35, 39, 73, 72], ⟨456, true, (3816/15625)⟩⟩, ⟨.barycentric ⟨(2,8,1), 7, 2,4, true⟩, [59, 68, 16, 47, 63, 35], ⟨247, false, (15063/31250)⟩⟩, ⟨.barycentric ⟨(2,8,1), 7, 4,1, false⟩, [60, 69, 17, 48, 45, 32], ⟨147, true, (32117/250000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 7, 4,9, false⟩, [61, 70, 18, 49, 20, 32, 36], ⟨479, true, (178851/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,7), 6, 0,1, true⟩, [42, 30, 9, 83, 97, 51, 44], ⟨16, true, (86177/500000)⟩⟩, ⟨.barycentric ⟨(2,8,7), 6, 2,1, true⟩, [43, 31, 10, 84, 51, 47], ⟨126, true, (94651/500000)⟩⟩, ⟨.barycentric ⟨(3,8,9), 7, 0,1, true⟩, [59, 34, 80, 10, 47, 46, 94], ⟨17, true, (93891/500000)⟩⟩]
def state45 : List Endpoint := [⟨17, true, (93891/500000)⟩, ⟨126, true, (94651/500000)⟩, ⟨16, true, (86177/500000)⟩, ⟨479, true, (178851/1000000)⟩, ⟨147, true, (32117/250000)⟩, ⟨247, false, (15063/31250)⟩, ⟨456, true, (3816/15625)⟩, ⟨689, false, (575201/1000000)⟩] ++ state44
theorem checked45 : replayWithCorners facts clauses state44 steps45 = some state45 := by
  decide +kernel

def steps46 : List Step := [⟨.barycentric ⟨(3,8,9), 7, 1,6, false⟩, [60, 35, 81, 11, 83, 19, 15], ⟨167, true, (67351/500000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 8,9, true⟩, [10, 14, 4, 35, 41, 8], ⟨789, false, (310837/1000000)⟩⟩, ⟨.barycentric ⟨(1,6,8), 7, 5,9, false⟩, [10, 35, 76, 1, 78, 46, 18], ⟨579, true, (38551/250000)⟩⟩, ⟨.barycentric ⟨(6,8,9), 7, 2,1, true⟩, [10, 38, 16, 36, 4, 52, 90], ⟨127, true, (248413/1000000)⟩⟩, ⟨.polynomial 54, [90, 3], ⟨124, true, (91819/125000)⟩⟩, ⟨.polynomial 56, [91, 4], ⟨128, true, (91819/125000)⟩⟩, ⟨.polynomial 58, [105, 100, 18], ⟨28, true, (14529/50000)⟩⟩, ⟨.polynomial 59, [105, 9, 90], ⟨13, true, (179177/500000)⟩⟩]
def state46 : List Endpoint := [⟨13, true, (179177/500000)⟩, ⟨28, true, (14529/50000)⟩, ⟨128, true, (91819/125000)⟩, ⟨124, true, (91819/125000)⟩, ⟨127, true, (248413/1000000)⟩, ⟨579, true, (38551/250000)⟩, ⟨789, false, (310837/1000000)⟩, ⟨167, true, (67351/500000)⟩] ++ state45
theorem checked46 : replayWithCorners facts clauses state45 steps46 = some state46 := by
  decide +kernel

def kept47 : List Endpoint := [⟨13, true, (179177/500000)⟩, ⟨28, true, (14529/50000)⟩, ⟨128, true, (91819/125000)⟩, ⟨124, true, (91819/125000)⟩, ⟨127, true, (248413/1000000)⟩, ⟨579, true, (38551/250000)⟩, ⟨789, false, (310837/1000000)⟩, ⟨167, true, (67351/500000)⟩, ⟨17, true, (93891/500000)⟩, ⟨479, true, (178851/1000000)⟩, ⟨147, true, (32117/250000)⟩, ⟨247, false, (15063/31250)⟩, ⟨456, true, (3816/15625)⟩, ⟨689, false, (575201/1000000)⟩, ⟨168, false, (106009/200000)⟩, ⟨378, true, (236487/1000000)⟩, ⟨268, true, (5229/50000)⟩, ⟨679, true, (109457/1000000)⟩, ⟨179, true, (48671/500000)⟩, ⟨169, true, (53361/500000)⟩, ⟨234, true, (147049/1000000)⟩, ⟨78, true, (133149/1000000)⟩, ⟨247, true, (41241/125000)⟩, ⟨157, true, (2192/15625)⟩, ⟨279, true, (202183/1000000)⟩, ⟨347, true, (50713/200000)⟩, ⟨137, true, (73449/500000)⟩, ⟨678, true, (70233/500000)⟩, ⟨148, true, (79471/500000)⟩, ⟨248, true, (15141/125000)⟩, ⟨235, true, (73597/200000)⟩, ⟨356, true, (36397/200000)⟩, ⟨389, false, (69/100)⟩, ⟨358, false, (438581/1000000)⟩, ⟨135, false, (859049/1000000)⟩, ⟨345, false, (438581/1000000)⟩, ⟨289, false, (875473/1000000)⟩, ⟨128, false, (9199555480233/11000000000000)⟩, ⟨259, false, (367261/500000)⟩, ⟨125, false, (201500659771/250000000000)⟩, ⟨249, false, (875473/1000000)⟩, ⟨124, false, (435811271613/500000000000)⟩, ⟨123, false, (320769797271/500000000000)⟩, ⟨15, false, (320778346139/500000000000)⟩, ⟨38, false, (6154726801413/11000000000000)⟩, ⟨35, false, (859049/1000000)⟩, ⟨178, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (76612936383/275000000000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (67326049839/500000000000)⟩, ⟨379, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (561419/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨129, true, (111766842837/1000000000000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (279/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked47 : references state46 [0, 1, 2, 3, 4, 5, 6, 7, 8, 11, 12, 13, 14, 15, 16, 19, 20, 21, 22, 23, 25, 26, 33, 36, 37, 39, 40, 41, 45, 49, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109] = some kept47 := by decide +kernel

def steps47 : List Step := [⟨.polynomial 0, [8, 21, 46], ⟨18, true, (413931/1000000)⟩⟩, ⟨.polynomial 1, [63, 62, 13], ⟨245, true, (26889/62500)⟩⟩, ⟨.polynomial 97, [24, 26, 11], ⟨249, true, (355481/500000)⟩⟩, ⟨.polynomial 3, [40, 7, 49], ⟨278, false, (494911/1000000)⟩⟩, ⟨.polynomial 63, [62, 20, 31], ⟨278, true, (169023/500000)⟩⟩, ⟨.polynomial 91, [30, 31, 15], ⟨134, true, (528931/1000000)⟩⟩, ⟨.polynomial 64, [31, 59, 15], ⟨349, true, (65677/125000)⟩⟩, ⟨.polynomial 65, [33, 22, 53], ⟨138, true, (95277/200000)⟩⟩]
def state47 : List Endpoint := [⟨138, true, (95277/200000)⟩, ⟨349, true, (65677/125000)⟩, ⟨134, true, (528931/1000000)⟩, ⟨278, true, (169023/500000)⟩, ⟨278, false, (494911/1000000)⟩, ⟨249, true, (355481/500000)⟩, ⟨245, true, (26889/62500)⟩, ⟨18, true, (413931/1000000)⟩] ++ kept47
theorem checked47 : replayWithCorners facts clauses kept47 steps47 = some state47 := by
  decide +kernel

def steps48 : List Step := [⟨.polynomial 98, [31, 55, 15], ⟨156, true, (36799/100000)⟩⟩, ⟨.polynomial 66, [56, 14, 26], ⟨569, true, (356661/1000000)⟩⟩, ⟨.polynomial 99, [17, 56, 37], ⟨168, true, (46021/125000)⟩⟩, ⟨.polynomial 67, [14, 69, 73, 15, 22], ⟨126, true, (47413/250000)⟩⟩, ⟨.polynomial 68, [74, 14, 41, 0, 53], ⟨268, true, (10473/100000)⟩⟩, ⟨.polynomial 94, [75, 37, 10, 71, 24], ⟨269, true, (176181/1000000)⟩⟩, ⟨.polynomial 69, [18, 1, 16, 72, 10], ⟨126, true, (190599/1000000)⟩⟩, ⟨.polynomial 95, [35, 66, 13, 72, 50], ⟨248, true, (122409/1000000)⟩⟩]
def state48 : List Endpoint := [⟨248, true, (122409/1000000)⟩, ⟨126, true, (190599/1000000)⟩, ⟨269, true, (176181/1000000)⟩, ⟨268, true, (10473/100000)⟩, ⟨126, true, (47413/250000)⟩, ⟨168, true, (46021/125000)⟩, ⟨569, true, (356661/1000000)⟩, ⟨156, true, (36799/100000)⟩] ++ state47
theorem checked48 : replayWithCorners facts clauses state47 steps48 = some state48 := by
  decide +kernel

def steps49 : List Step := [⟨.polynomial 70, [73, 66, 9, 67, 51], ⟨489, true, (131133/1000000)⟩⟩, ⟨.polynomial 71, [17, 65, 84, 73, 60], ⟨139, true, (13333/100000)⟩⟩, ⟨.polynomial 86, [21, 64, 22, 46, 55], ⟨147, true, (128893/1000000)⟩⟩, ⟨.polynomial 10, [21, 67, 78, 68, 58], ⟨189, true, (123387/1000000)⟩⟩, ⟨.polynomial 72, [77, 69, 12, 71, 53], ⟨148, true, (160091/1000000)⟩⟩, ⟨.polynomial 15, [18, 69, 80, 71, 59], ⟨149, true, (13021/125000)⟩⟩, ⟨.polynomial 100, [13, 6, 11, 20, 71, 84, 63], ⟨568, true, (32891/125000)⟩⟩, ⟨.polynomial 88, [46, 7, 69, 21, 72, 45, 64], ⟨578, true, (85529/500000)⟩⟩]
def state49 : List Endpoint := [⟨578, true, (85529/500000)⟩, ⟨568, true, (32891/125000)⟩, ⟨149, true, (13021/125000)⟩, ⟨148, true, (160091/1000000)⟩, ⟨189, true, (123387/1000000)⟩, ⟨147, true, (128893/1000000)⟩, ⟨139, true, (13333/100000)⟩, ⟨489, true, (131133/1000000)⟩] ++ state48
theorem checked49 : replayWithCorners facts clauses state48 steps49 = some state49 := by
  decide +kernel

def steps50 : List Step := [⟨.polynomial 18, [70, 21, 4, 46, 42, 8, 65], ⟨789, true, (136233/1000000)⟩⟩, ⟨.polynomial 23, [87, 51, 83, 19, 47, 80, 67], ⟨467, true, (72899/500000)⟩⟩, ⟨.polynomial 24, [84, 18, 21, 81, 13, 52, 68], ⟨678, true, (142043/1000000)⟩⟩, ⟨.polynomial 89, [29, 80, 7, 91, 86, 42, 63], ⟨137, true, (73771/500000)⟩⟩, ⟨.polynomial 76, [48, 74, 50, 20, 92, 7, 65], ⟨347, true, (257691/1000000)⟩⟩, ⟨.polynomial 30, [59, 75, 89, 21, 93, 78, 66], ⟨357, true, (93417/500000)⟩⟩, ⟨.polynomial 92, [88, 10, 47, 32, 16, 76, 44], ⟨279, true, (204249/1000000)⟩⟩, ⟨.polynomial 77, [103, 4, 30, 89, 32, 38, 68], ⟨67, true, (108627/1000000)⟩⟩]
def state50 : List Endpoint := [⟨67, true, (108627/1000000)⟩, ⟨279, true, (204249/1000000)⟩, ⟨357, true, (93417/500000)⟩, ⟨347, true, (257691/1000000)⟩, ⟨137, true, (73771/500000)⟩, ⟨678, true, (142043/1000000)⟩, ⟨467, true, (72899/500000)⟩, ⟨789, true, (136233/1000000)⟩] ++ state49
theorem checked50 : replayWithCorners facts clauses state49 steps50 = some state50 := by
  decide +kernel

def steps51 : List Step := [⟨.polynomial 90, [78, 22, 8, 51, 81, 49, 45], ⟨157, true, (71209/500000)⟩⟩, ⟨.polynomial 78, [103, 1, 87], ⟨37, true, (294627/1000000)⟩⟩, ⟨.polynomial 96, [102, 2, 81], ⟨56, true, (294627/1000000)⟩⟩, ⟨.polynomial 41, [97, 93, 9], ⟨247, true, (165899/500000)⟩⟩, ⟨.polynomial 93, [0, 5, 45], ⟨249, true, (357449/500000)⟩⟩, ⟨.polynomial 93, [1, 77, 6], ⟨479, false, (169713/500000)⟩⟩, ⟨.polynomial 43, [96, 25, 11], ⟨278, true, (339773/1000000)⟩⟩, ⟨.polynomial 45, [11, 54, 85], ⟨138, true, (477029/1000000)⟩⟩]
def state51 : List Endpoint := [⟨138, true, (477029/1000000)⟩, ⟨278, true, (339773/1000000)⟩, ⟨479, false, (169713/500000)⟩, ⟨249, true, (357449/500000)⟩, ⟨247, true, (165899/500000)⟩, ⟨56, true, (294627/1000000)⟩, ⟨37, true, (294627/1000000)⟩, ⟨157, true, (71209/500000)⟩] ++ state50
theorem checked51 : replayWithCorners facts clauses state50 steps51 = some state51 := by
  decide +kernel

def kept52 : List Endpoint := [⟨138, true, (477029/1000000)⟩, ⟨278, true, (339773/1000000)⟩, ⟨479, false, (169713/500000)⟩, ⟨249, true, (357449/500000)⟩, ⟨247, true, (165899/500000)⟩, ⟨56, true, (294627/1000000)⟩, ⟨37, true, (294627/1000000)⟩, ⟨157, true, (71209/500000)⟩, ⟨279, true, (204249/1000000)⟩, ⟨357, true, (93417/500000)⟩, ⟨347, true, (257691/1000000)⟩, ⟨137, true, (73771/500000)⟩, ⟨678, true, (142043/1000000)⟩, ⟨467, true, (72899/500000)⟩, ⟨789, true, (136233/1000000)⟩, ⟨578, true, (85529/500000)⟩, ⟨568, true, (32891/125000)⟩, ⟨149, true, (13021/125000)⟩, ⟨148, true, (160091/1000000)⟩, ⟨147, true, (128893/1000000)⟩, ⟨139, true, (13333/100000)⟩, ⟨489, true, (131133/1000000)⟩, ⟨248, true, (122409/1000000)⟩, ⟨126, true, (190599/1000000)⟩, ⟨569, true, (356661/1000000)⟩, ⟨278, false, (494911/1000000)⟩, ⟨245, true, (26889/62500)⟩, ⟨18, true, (413931/1000000)⟩, ⟨13, true, (179177/500000)⟩, ⟨128, true, (91819/125000)⟩, ⟨124, true, (91819/125000)⟩, ⟨127, true, (248413/1000000)⟩, ⟨789, false, (310837/1000000)⟩, ⟨167, true, (67351/500000)⟩, ⟨17, true, (93891/500000)⟩, ⟨247, false, (15063/31250)⟩, ⟨689, false, (575201/1000000)⟩, ⟨235, true, (73597/200000)⟩, ⟨356, true, (36397/200000)⟩, ⟨389, false, (69/100)⟩, ⟨358, false, (438581/1000000)⟩, ⟨135, false, (859049/1000000)⟩, ⟨345, false, (438581/1000000)⟩, ⟨289, false, (875473/1000000)⟩, ⟨128, false, (9199555480233/11000000000000)⟩, ⟨259, false, (367261/500000)⟩, ⟨125, false, (201500659771/250000000000)⟩, ⟨249, false, (875473/1000000)⟩, ⟨124, false, (435811271613/500000000000)⟩, ⟨123, false, (320769797271/500000000000)⟩, ⟨15, false, (320778346139/500000000000)⟩, ⟨38, false, (6154726801413/11000000000000)⟩, ⟨35, false, (859049/1000000)⟩, ⟨178, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (76612936383/275000000000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (67326049839/500000000000)⟩, ⟨379, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (561419/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨129, true, (111766842837/1000000000000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (279/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked52 : references state51 [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 21, 22, 23, 24, 25, 30, 36, 38, 39, 40, 42, 43, 44, 46, 47, 48, 51, 53, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113] = some kept52 := by decide +kernel

def steps52 : List Step := [⟨.polynomial 81, [19, 13, 33], ⟨146, true, (409393/1000000)⟩⟩, ⟨.polynomial 48, [34, 54, 13], ⟨168, true, (73949/200000)⟩⟩, ⟨.polynomial 49, [8, 53], ⟨78, true, (133483/1000000)⟩⟩, ⟨.polynomial 51, [74, 38], ⟨234, true, (147541/1000000)⟩⟩, ⟨.polynomial 82, [28, 40], ⟨589, true, (156121/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [57, 43, 10, 82, 79, 25, 60], ⟨169, true, (106831/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [58, 15, 81, 12, 80, 26, 61], ⟨179, true, (48683/500000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,9, false⟩, [56, 69, 30, 79, 15, 67, 0], ⟨679, true, (109759/1000000)⟩⟩]
def state52 : List Endpoint := [⟨679, true, (109759/1000000)⟩, ⟨179, true, (48683/500000)⟩, ⟨169, true, (106831/1000000)⟩, ⟨589, true, (156121/1000000)⟩, ⟨234, true, (147541/1000000)⟩, ⟨78, true, (133483/1000000)⟩, ⟨168, true, (73949/200000)⟩, ⟨146, true, (409393/1000000)⟩] ++ kept52
theorem checked52 : replayWithCorners facts clauses kept52 steps52 = some state52 := by
  decide +kernel

def steps53 : List Step := [⟨.barycentric ⟨(2,4,1), 6, 2,8, false⟩, [56, 7, 31, 77, 30, 37], ⟨268, true, (52571/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [57, 8, 32, 78, 79, 73, 9], ⟨368, true, (66987/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,8, false⟩, [58, 29, 41, 14, 80, 74, 10], ⟨378, true, (239187/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 1,8, false⟩, [59, 30, 42, 15, 55, 29], ⟨178, false, (3656/15625)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 4,9, true⟩, [47, 25, 77, 81, 59, 14], ⟨469, false, (120627/200000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 1,8, false⟩, [48, 26, 78, 82, 57, 31, 1], ⟨168, false, (527861/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 8,9, true⟩, [49, 27, 79, 83, 57, 35, 46], ⟨689, false, (572319/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 6, 4,5, false⟩, [59, 13, 6, 38, 41, 74, 73], ⟨456, true, (9893/40000)⟩⟩]
def state53 : List Endpoint := [⟨456, true, (9893/40000)⟩, ⟨689, false, (572319/1000000)⟩, ⟨168, false, (527861/1000000)⟩, ⟨469, false, (120627/200000)⟩, ⟨178, false, (3656/15625)⟩, ⟨378, true, (239187/1000000)⟩, ⟨368, true, (66987/500000)⟩, ⟨268, true, (52571/500000)⟩] ++ state52
theorem checked53 : replayWithCorners facts clauses state52 steps53 = some state53 := by
  decide +kernel

def steps54 : List Step := [⟨.barycentric ⟨(2,8,1), 7, 2,4, true⟩, [60, 69, 17, 47, 64, 38], ⟨247, false, (479441/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 7, 4,1, false⟩, [61, 70, 18, 48, 47, 35], ⟨147, true, (64617/500000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 7, 4,9, false⟩, [62, 71, 19, 49, 21, 35, 39], ⟨479, true, (180091/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,7), 6, 0,1, true⟩, [44, 31, 10, 84, 98, 53, 46], ⟨16, true, (173443/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,7), 6, 2,1, true⟩, [45, 32, 11, 85, 51, 49], ⟨126, true, (38161/200000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 4,8, true⟩, [62, 28, 32, 30, 85, 79, 39], ⟨478, true, (107591/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,9), 7, 0,1, true⟩, [61, 36, 82, 11, 50, 49, 96], ⟨17, true, (188647/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,9), 7, 1,6, false⟩, [62, 37, 83, 12, 85, 21, 17], ⟨167, true, (67547/500000)⟩⟩]
def state54 : List Endpoint := [⟨167, true, (67547/500000)⟩, ⟨17, true, (188647/1000000)⟩, ⟨478, true, (107591/1000000)⟩, ⟨126, true, (38161/200000)⟩, ⟨16, true, (173443/1000000)⟩, ⟨479, true, (180091/1000000)⟩, ⟨147, true, (64617/500000)⟩, ⟨247, false, (479441/1000000)⟩] ++ state53
theorem checked54 : replayWithCorners facts clauses state53 steps54 = some state54 := by
  decide +kernel

def steps55 : List Step := [⟨.barycentric ⟨(4,9,6), 7, 8,9, true⟩, [11, 16, 5, 37, 45, 9], ⟨789, false, (76489/250000)⟩⟩, ⟨.barycentric ⟨(1,6,8), 7, 5,9, false⟩, [11, 37, 78, 1, 80, 49, 20], ⟨579, true, (77803/500000)⟩⟩, ⟨.barycentric ⟨(6,8,9), 7, 2,1, true⟩, [11, 40, 18, 38, 5, 55, 92], ⟨127, true, (125009/500000)⟩⟩, ⟨.polynomial 54, [92, 3], ⟨124, true, (22967/31250)⟩⟩, ⟨.polynomial 56, [93, 4], ⟨128, true, (22967/31250)⟩⟩, ⟨.polynomial 58, [107, 102, 20], ⟨28, true, (145571/500000)⟩⟩, ⟨.polynomial 59, [107, 10, 92], ⟨13, true, (359443/1000000)⟩⟩, ⟨.polynomial 60, [108, 104, 21], ⟨38, true, (159987/500000)⟩⟩]
def state55 : List Endpoint := [⟨38, true, (159987/500000)⟩, ⟨13, true, (359443/1000000)⟩, ⟨28, true, (145571/500000)⟩, ⟨128, true, (22967/31250)⟩, ⟨124, true, (22967/31250)⟩, ⟨127, true, (125009/500000)⟩, ⟨579, true, (77803/500000)⟩, ⟨789, false, (76489/250000)⟩] ++ state54
theorem checked55 : replayWithCorners facts clauses state54 steps55 = some state55 := by
  decide +kernel

def kept56 : List Endpoint := [⟨38, true, (159987/500000)⟩, ⟨13, true, (359443/1000000)⟩, ⟨28, true, (145571/500000)⟩, ⟨128, true, (22967/31250)⟩, ⟨124, true, (22967/31250)⟩, ⟨127, true, (125009/500000)⟩, ⟨579, true, (77803/500000)⟩, ⟨789, false, (76489/250000)⟩, ⟨167, true, (67547/500000)⟩, ⟨17, true, (188647/1000000)⟩, ⟨478, true, (107591/1000000)⟩, ⟨479, true, (180091/1000000)⟩, ⟨147, true, (64617/500000)⟩, ⟨247, false, (479441/1000000)⟩, ⟨456, true, (9893/40000)⟩, ⟨689, false, (572319/1000000)⟩, ⟨168, false, (527861/1000000)⟩, ⟨378, true, (239187/1000000)⟩, ⟨268, true, (52571/500000)⟩, ⟨679, true, (109759/1000000)⟩, ⟨179, true, (48683/500000)⟩, ⟨589, true, (156121/1000000)⟩, ⟨234, true, (147541/1000000)⟩, ⟨78, true, (133483/1000000)⟩, ⟨247, true, (165899/500000)⟩, ⟨157, true, (71209/500000)⟩, ⟨279, true, (204249/1000000)⟩, ⟨347, true, (257691/1000000)⟩, ⟨137, true, (73771/500000)⟩, ⟨678, true, (142043/1000000)⟩, ⟨789, true, (136233/1000000)⟩, ⟨578, true, (85529/500000)⟩, ⟨568, true, (32891/125000)⟩, ⟨148, true, (160091/1000000)⟩, ⟨248, true, (122409/1000000)⟩, ⟨235, true, (73597/200000)⟩, ⟨356, true, (36397/200000)⟩, ⟨389, false, (69/100)⟩, ⟨358, false, (438581/1000000)⟩, ⟨135, false, (859049/1000000)⟩, ⟨345, false, (438581/1000000)⟩, ⟨289, false, (875473/1000000)⟩, ⟨128, false, (9199555480233/11000000000000)⟩, ⟨259, false, (367261/500000)⟩, ⟨125, false, (201500659771/250000000000)⟩, ⟨249, false, (875473/1000000)⟩, ⟨124, false, (435811271613/500000000000)⟩, ⟨123, false, (320769797271/500000000000)⟩, ⟨15, false, (320778346139/500000000000)⟩, ⟨38, false, (6154726801413/11000000000000)⟩, ⟨35, false, (859049/1000000)⟩, ⟨178, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (76612936383/275000000000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (67326049839/500000000000)⟩, ⟨379, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (561419/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨129, true, (111766842837/1000000000000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (279/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked56 : references state55 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 13, 14, 15, 16, 17, 18, 21, 23, 24, 25, 27, 28, 29, 36, 39, 40, 42, 43, 44, 46, 47, 48, 50, 54, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112] = some kept56 := by decide +kernel

def steps56 : List Step := [⟨.polynomial 101, [73, 23, 31], ⟨58, true, (397541/1000000)⟩⟩, ⟨.polynomial 0, [10, 24, 52], ⟨18, true, (41513/100000)⟩⟩, ⟨.polynomial 1, [69, 68, 16], ⟨245, true, (17333/40000)⟩⟩, ⟨.polynomial 97, [27, 29, 14], ⟨249, true, (358069/500000)⟩⟩, ⟨.polynomial 2, [70, 22, 36], ⟨258, true, (46127/100000)⟩⟩, ⟨.polynomial 102, [70, 31, 11], ⟨259, true, (90571/200000)⟩⟩, ⟨.polynomial 3, [48, 11, 57], ⟨278, false, (246653/500000)⟩⟩, ⟨.polynomial 63, [70, 25, 36], ⟨278, true, (68037/200000)⟩⟩]
def state56 : List Endpoint := [⟨278, true, (68037/200000)⟩, ⟨278, false, (246653/500000)⟩, ⟨259, true, (90571/200000)⟩, ⟨258, true, (46127/100000)⟩, ⟨249, true, (358069/500000)⟩, ⟨245, true, (17333/40000)⟩, ⟨18, true, (41513/100000)⟩, ⟨58, true, (397541/1000000)⟩] ++ kept56
theorem checked56 : replayWithCorners facts clauses kept56 steps56 = some state56 := by
  decide +kernel

def steps57 : List Step := [⟨.polynomial 91, [35, 36, 20], ⟨134, true, (534467/1000000)⟩⟩, ⟨.polynomial 65, [37, 26, 60], ⟨138, true, (479729/1000000)⟩⟩, ⟨.polynomial 103, [27, 68, 40], ⟨389, true, (23421/50000)⟩⟩, ⟨.polynomial 98, [36, 63, 19], ⟨156, true, (23157/62500)⟩⟩, ⟨.polynomial 66, [64, 18, 31], ⟨569, true, (71673/200000)⟩⟩, ⟨.polynomial 99, [21, 64, 42], ⟨168, true, (370137/1000000)⟩⟩, ⟨.polynomial 67, [18, 77, 81, 19, 27], ⟨126, true, (95529/500000)⟩⟩, ⟨.polynomial 68, [82, 18, 49, 0, 61], ⟨268, true, (3289/31250)⟩⟩]
def state57 : List Endpoint := [⟨268, true, (3289/31250)⟩, ⟨126, true, (95529/500000)⟩, ⟨168, true, (370137/1000000)⟩, ⟨569, true, (71673/200000)⟩, ⟨156, true, (23157/62500)⟩, ⟨389, true, (23421/50000)⟩, ⟨138, true, (479729/1000000)⟩, ⟨134, true, (534467/1000000)⟩] ++ state56
theorem checked57 : replayWithCorners facts clauses state56 steps57 = some state57 := by
  decide +kernel

def steps58 : List Step := [⟨.polynomial 94, [83, 42, 12, 79, 29], ⟨269, true, (44633/250000)⟩⟩, ⟨.polynomial 69, [22, 1, 20, 80, 10], ⟨126, true, (23987/125000)⟩⟩, ⟨.polynomial 95, [40, 74, 15, 80, 58], ⟨248, true, (123171/1000000)⟩⟩, ⟨.polynomial 71, [20, 72, 91, 80, 67], ⟨139, true, (8343/62500)⟩⟩, ⟨.polynomial 86, [24, 71, 25, 53, 62], ⟨147, true, (25917/200000)⟩⟩, ⟨.polynomial 10, [24, 74, 85, 75, 65], ⟨189, true, (15429/125000)⟩⟩, ⟨.polynomial 12, [22, 78, 21, 84, 60], ⟨48, true, (152147/1000000)⟩⟩, ⟨.polynomial 72, [85, 77, 13, 79, 61], ⟨148, true, (201/1250)⟩⟩]
def state58 : List Endpoint := [⟨148, true, (201/1250)⟩, ⟨48, true, (152147/1000000)⟩, ⟨189, true, (15429/125000)⟩, ⟨147, true, (25917/200000)⟩, ⟨139, true, (8343/62500)⟩, ⟨248, true, (123171/1000000)⟩, ⟨126, true, (23987/125000)⟩, ⟨269, true, (44633/250000)⟩] ++ state57
theorem checked58 : replayWithCorners facts clauses state57 steps58 = some state58 := by
  decide +kernel

def steps59 : List Step := [⟨.polynomial 104, [86, 45, 13, 80, 62], ⟨489, true, (8277/62500)⟩⟩, ⟨.polynomial 15, [21, 78, 89, 80, 68], ⟨149, true, (104823/1000000)⟩⟩, ⟨.polynomial 100, [14, 7, 12, 23, 80, 93, 72], ⟨568, true, (53219/200000)⟩⟩, ⟨.polynomial 88, [52, 8, 78, 24, 81, 51, 73], ⟨578, true, (172411/1000000)⟩⟩, ⟨.polynomial 18, [79, 24, 6, 52, 48, 9, 74], ⟨789, true, (27431/200000)⟩⟩, ⟨.polynomial 73, [103, 32, 39, 106, 6, 34, 75], ⟨78, true, (66769/500000)⟩⟩, ⟨.polynomial 23, [97, 58, 93, 21, 54, 90, 77], ⟨467, true, (29393/200000)⟩⟩, ⟨.polynomial 24, [94, 21, 23, 91, 15, 59, 78], ⟨678, true, (71531/500000)⟩⟩]
def state59 : List Endpoint := [⟨678, true, (71531/500000)⟩, ⟨467, true, (29393/200000)⟩, ⟨78, true, (66769/500000)⟩, ⟨789, true, (27431/200000)⟩, ⟨578, true, (172411/1000000)⟩, ⟨568, true, (53219/200000)⟩, ⟨149, true, (104823/1000000)⟩, ⟨489, true, (8277/62500)⟩] ++ state58
theorem checked59 : replayWithCorners facts clauses state58 steps59 = some state59 := by
  decide +kernel

def steps60 : List Step := [⟨.polynomial 89, [35, 90, 10, 101, 96, 49, 73], ⟨137, true, (147943/1000000)⟩⟩, ⟨.polynomial 105, [28, 53, 54, 38, 27, 84, 74], ⟨157, true, (143991/1000000)⟩⟩, ⟨.polynomial 30, [69, 85, 99, 24, 103, 88, 76], ⟨357, true, (37441/200000)⟩⟩, ⟨.polynomial 92, [98, 13, 54, 38, 18, 86, 51], ⟨279, true, (103009/500000)⟩⟩, ⟨.polynomial 77, [113, 4, 34, 99, 38, 44, 78], ⟨67, true, (1091/10000)⟩⟩, ⟨.polynomial 78, [112, 0, 96], ⟨37, true, (2951/10000)⟩⟩, ⟨.polynomial 96, [111, 1, 90], ⟨56, true, (2951/10000)⟩⟩, ⟨.polynomial 79, [48, 9, 90], ⟨18, true, (83037/200000)⟩⟩]
def state60 : List Endpoint := [⟨18, true, (83037/200000)⟩, ⟨56, true, (2951/10000)⟩, ⟨37, true, (2951/10000)⟩, ⟨67, true, (1091/10000)⟩, ⟨279, true, (103009/500000)⟩, ⟨357, true, (37441/200000)⟩, ⟨157, true, (143991/1000000)⟩, ⟨137, true, (147943/1000000)⟩] ++ state59
theorem checked60 : replayWithCorners facts clauses state59 steps60 = some state60 := by
  decide +kernel

def kept61 : List Endpoint := [⟨18, true, (83037/200000)⟩, ⟨56, true, (2951/10000)⟩, ⟨37, true, (2951/10000)⟩, ⟨279, true, (103009/500000)⟩, ⟨357, true, (37441/200000)⟩, ⟨157, true, (143991/1000000)⟩, ⟨137, true, (147943/1000000)⟩, ⟨678, true, (71531/500000)⟩, ⟨467, true, (29393/200000)⟩, ⟨789, true, (27431/200000)⟩, ⟨578, true, (172411/1000000)⟩, ⟨568, true, (53219/200000)⟩, ⟨149, true, (104823/1000000)⟩, ⟨489, true, (8277/62500)⟩, ⟨148, true, (201/1250)⟩, ⟨147, true, (25917/200000)⟩, ⟨139, true, (8343/62500)⟩, ⟨248, true, (123171/1000000)⟩, ⟨126, true, (23987/125000)⟩, ⟨268, true, (3289/31250)⟩, ⟨569, true, (71673/200000)⟩, ⟨278, false, (246653/500000)⟩, ⟨245, true, (17333/40000)⟩, ⟨13, true, (359443/1000000)⟩, ⟨128, true, (22967/31250)⟩, ⟨127, true, (125009/500000)⟩, ⟨789, false, (76489/250000)⟩, ⟨167, true, (67547/500000)⟩, ⟨17, true, (188647/1000000)⟩, ⟨479, true, (180091/1000000)⟩, ⟨247, false, (479441/1000000)⟩, ⟨689, false, (572319/1000000)⟩, ⟨378, true, (239187/1000000)⟩, ⟨235, true, (73597/200000)⟩, ⟨356, true, (36397/200000)⟩, ⟨389, false, (69/100)⟩, ⟨358, false, (438581/1000000)⟩, ⟨135, false, (859049/1000000)⟩, ⟨345, false, (438581/1000000)⟩, ⟨289, false, (875473/1000000)⟩, ⟨128, false, (9199555480233/11000000000000)⟩, ⟨259, false, (367261/500000)⟩, ⟨125, false, (201500659771/250000000000)⟩, ⟨249, false, (875473/1000000)⟩, ⟨124, false, (435811271613/500000000000)⟩, ⟨123, false, (320769797271/500000000000)⟩, ⟨15, false, (320778346139/500000000000)⟩, ⟨38, false, (6154726801413/11000000000000)⟩, ⟨35, false, (859049/1000000)⟩, ⟨178, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (76612936383/275000000000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (67326049839/500000000000)⟩, ⟨379, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (561419/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨129, true, (111766842837/1000000000000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (279/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked61 : references state60 [0, 1, 2, 4, 5, 6, 7, 8, 9, 11, 12, 13, 14, 15, 16, 19, 20, 21, 22, 24, 27, 33, 37, 41, 43, 45, 47, 48, 49, 51, 53, 55, 57, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118] = some kept61 := by decide +kernel

def steps61 : List Step := [⟨.polynomial 41, [65, 61, 8], ⟨247, true, (66593/200000)⟩⟩, ⟨.polynomial 93, [0, 4, 30], ⟨249, true, (359537/500000)⟩⟩, ⟨.polynomial 93, [1, 45, 5], ⟨479, false, (33649/100000)⟩⟩, ⟨.polynomial 43, [64, 22, 10], ⟨278, true, (34131/100000)⟩⟩, ⟨.polynomial 45, [10, 36, 53], ⟨138, true, (48013/100000)⟩⟩, ⟨.polynomial 81, [20, 13, 32], ⟨146, true, (102911/250000)⟩⟩, ⟨.polynomial 48, [33, 55, 13], ⟨168, true, (92789/250000)⟩⟩, ⟨.polynomial 49, [9, 54], ⟨78, true, (133697/1000000)⟩⟩]
def state61 : List Endpoint := [⟨78, true, (133697/1000000)⟩, ⟨168, true, (92789/250000)⟩, ⟨146, true, (102911/250000)⟩, ⟨138, true, (48013/100000)⟩, ⟨278, true, (34131/100000)⟩, ⟨479, false, (33649/100000)⟩, ⟨249, true, (359537/500000)⟩, ⟨247, true, (66593/200000)⟩] ++ kept61
theorem checked61 : replayWithCorners facts clauses kept61 steps61 = some state61 := by
  decide +kernel

def steps62 : List Step := [⟨.polynomial 51, [75, 38], ⟨234, true, (148243/1000000)⟩⟩, ⟨.polynomial 82, [29, 40], ⟨589, true, (157877/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [58, 44, 11, 83, 80, 26, 61], ⟨169, true, (26727/250000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [59, 15, 82, 13, 81, 27, 62], ⟨179, true, (97383/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,9, false⟩, [57, 70, 30, 80, 15, 68, 0], ⟨679, true, (55009/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 2,8, false⟩, [57, 7, 31, 78, 30, 37], ⟨268, true, (52767/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [58, 8, 32, 79, 80, 74, 9], ⟨368, true, (26861/200000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,8, false⟩, [59, 30, 40, 14, 81, 75, 10], ⟨378, true, (48177/200000)⟩⟩]
def state62 : List Endpoint := [⟨378, true, (48177/200000)⟩, ⟨368, true, (26861/200000)⟩, ⟨268, true, (52767/500000)⟩, ⟨679, true, (55009/500000)⟩, ⟨179, true, (97383/1000000)⟩, ⟨169, true, (26727/250000)⟩, ⟨589, true, (157877/1000000)⟩, ⟨234, true, (148243/1000000)⟩] ++ state61
theorem checked62 : replayWithCorners facts clauses state61 steps62 = some state62 := by
  decide +kernel

def steps63 : List Step := [⟨.barycentric ⟨(2,4,1), 7, 1,8, false⟩, [60, 31, 41, 15, 56, 30], ⟨178, false, (115413/500000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 4,9, true⟩, [47, 25, 78, 82, 60, 14], ⟨469, false, (601103/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 1,8, false⟩, [48, 26, 79, 83, 58, 32, 1], ⟨168, false, (262727/500000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 8,9, true⟩, [49, 27, 80, 84, 58, 32, 45], ⟨689, false, (142373/250000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 6, 4,5, false⟩, [60, 13, 6, 38, 42, 75, 74], ⟨456, true, (24929/100000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 7, 2,4, true⟩, [61, 70, 17, 46, 65, 38], ⟨247, false, (95461/200000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 7, 4,9, false⟩, [62, 71, 18, 47, 20, 34, 35], ⟨479, true, (90691/500000)⟩⟩, ⟨.barycentric ⟨(2,8,7), 6, 0,1, true⟩, [44, 30, 9, 84, 98, 51, 23], ⟨16, true, (174201/1000000)⟩⟩]
def state63 : List Endpoint := [⟨16, true, (174201/1000000)⟩, ⟨479, true, (90691/500000)⟩, ⟨247, false, (95461/200000)⟩, ⟨456, true, (24929/100000)⟩, ⟨689, false, (142373/250000)⟩, ⟨168, false, (262727/500000)⟩, ⟨469, false, (601103/1000000)⟩, ⟨178, false, (115413/500000)⟩] ++ state62
theorem checked63 : replayWithCorners facts clauses state62 steps63 = some state63 := by
  decide +kernel

def steps64 : List Step := [⟨.barycentric ⟨(2,8,7), 6, 2,1, true⟩, [45, 31, 10, 85, 49, 48], ⟨126, true, (192041/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 4,8, true⟩, [62, 30, 31, 29, 85, 79, 39], ⟨478, true, (4311/40000)⟩⟩, ⟨.barycentric ⟨(3,8,9), 7, 0,1, true⟩, [61, 35, 82, 10, 49, 26, 96], ⟨17, true, (189387/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,9), 7, 1,6, false⟩, [62, 36, 83, 11, 85, 20, 16], ⟨167, true, (27069/200000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 8,9, true⟩, [10, 15, 5, 36, 41, 8], ⟨789, false, (60357/200000)⟩⟩, ⟨.barycentric ⟨(1,6,8), 7, 5,9, false⟩, [10, 36, 78, 1, 80, 49, 19], ⟨579, true, (156677/1000000)⟩⟩, ⟨.barycentric ⟨(6,8,9), 7, 2,1, true⟩, [10, 39, 17, 37, 5, 54, 92], ⟨127, true, (251489/1000000)⟩⟩, ⟨.polynomial 54, [92, 3], ⟨124, true, (147039/200000)⟩⟩]
def state64 : List Endpoint := [⟨124, true, (147039/200000)⟩, ⟨127, true, (251489/1000000)⟩, ⟨579, true, (156677/1000000)⟩, ⟨789, false, (60357/200000)⟩, ⟨167, true, (27069/200000)⟩, ⟨17, true, (189387/1000000)⟩, ⟨478, true, (4311/40000)⟩, ⟨126, true, (192041/1000000)⟩] ++ state63
theorem checked64 : replayWithCorners facts clauses state63 steps64 = some state64 := by
  decide +kernel

def kept65 : List Endpoint := [⟨124, true, (147039/200000)⟩, ⟨127, true, (251489/1000000)⟩, ⟨579, true, (156677/1000000)⟩, ⟨789, false, (60357/200000)⟩, ⟨167, true, (27069/200000)⟩, ⟨17, true, (189387/1000000)⟩, ⟨478, true, (4311/40000)⟩, ⟨16, true, (174201/1000000)⟩, ⟨479, true, (90691/500000)⟩, ⟨247, false, (95461/200000)⟩, ⟨456, true, (24929/100000)⟩, ⟨689, false, (142373/250000)⟩, ⟨168, false, (262727/500000)⟩, ⟨378, true, (48177/200000)⟩, ⟨368, true, (26861/200000)⟩, ⟨268, true, (52767/500000)⟩, ⟨679, true, (55009/500000)⟩, ⟨179, true, (97383/1000000)⟩, ⟨589, true, (157877/1000000)⟩, ⟨234, true, (148243/1000000)⟩, ⟨78, true, (133697/1000000)⟩, ⟨247, true, (66593/200000)⟩, ⟨279, true, (103009/500000)⟩, ⟨157, true, (143991/1000000)⟩, ⟨137, true, (147943/1000000)⟩, ⟨678, true, (71531/500000)⟩, ⟨789, true, (27431/200000)⟩, ⟨578, true, (172411/1000000)⟩, ⟨568, true, (53219/200000)⟩, ⟨148, true, (201/1250)⟩, ⟨248, true, (123171/1000000)⟩, ⟨235, true, (73597/200000)⟩, ⟨356, true, (36397/200000)⟩, ⟨389, false, (69/100)⟩, ⟨358, false, (438581/1000000)⟩, ⟨135, false, (859049/1000000)⟩, ⟨345, false, (438581/1000000)⟩, ⟨289, false, (875473/1000000)⟩, ⟨128, false, (9199555480233/11000000000000)⟩, ⟨259, false, (367261/500000)⟩, ⟨125, false, (201500659771/250000000000)⟩, ⟨249, false, (875473/1000000)⟩, ⟨124, false, (435811271613/500000000000)⟩, ⟨123, false, (320769797271/500000000000)⟩, ⟨15, false, (320778346139/500000000000)⟩, ⟨35, false, (859049/1000000)⟩, ⟨178, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (76612936383/275000000000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (67326049839/500000000000)⟩, ⟨379, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (561419/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨129, true, (111766842837/1000000000000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (279/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked65 : references state64 [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 12, 13, 16, 17, 18, 19, 20, 22, 23, 24, 31, 35, 37, 38, 39, 41, 42, 43, 46, 49, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108] = some kept65 := by decide +kernel

def steps65 : List Step := [⟨.polynomial 56, [58, 4], ⟨128, true, (147039/200000)⟩⟩, ⟨.polynomial 58, [72, 67, 16], ⟨28, true, (145767/500000)⟩⟩, ⟨.polynomial 59, [72, 9, 57], ⟨13, true, (360201/1000000)⟩⟩, ⟨.polynomial 60, [73, 69, 17], ⟨38, true, (64061/200000)⟩⟩, ⟨.polynomial 101, [72, 24, 31], ⟨58, true, (99777/250000)⟩⟩, ⟨.polynomial 0, [10, 25, 51], ⟨18, true, (104021/250000)⟩⟩, ⟨.polynomial 1, [68, 67, 16], ⟨245, true, (43529/100000)⟩⟩, ⟨.polynomial 97, [28, 29, 15], ⟨249, true, (144073/200000)⟩⟩]
def state65 : List Endpoint := [⟨249, true, (144073/200000)⟩, ⟨245, true, (43529/100000)⟩, ⟨18, true, (104021/250000)⟩, ⟨58, true, (99777/250000)⟩, ⟨38, true, (64061/200000)⟩, ⟨13, true, (360201/1000000)⟩, ⟨28, true, (145767/500000)⟩, ⟨128, true, (147039/200000)⟩] ++ kept65
theorem checked65 : replayWithCorners facts clauses kept65 steps65 = some state65 := by
  decide +kernel

def steps66 : List Step := [⟨.polynomial 97, [49, 29, 16], ⟨279, false, (180563/500000)⟩⟩, ⟨.polynomial 2, [70, 24, 37], ⟨258, true, (464629/1000000)⟩⟩, ⟨.polynomial 102, [70, 32, 12], ⟨259, true, (91139/200000)⟩⟩, ⟨.polynomial 3, [49, 12, 57], ⟨278, false, (98367/200000)⟩⟩, ⟨.polynomial 63, [70, 27, 37], ⟨278, true, (85399/250000)⟩⟩, ⟨.polynomial 65, [37, 26, 59], ⟨138, true, (120457/250000)⟩⟩, ⟨.polynomial 103, [27, 67, 40], ⟨389, true, (1472/3125)⟩⟩, ⟨.polynomial 66, [62, 17, 31], ⟨569, true, (71939/200000)⟩⟩]
def state66 : List Endpoint := [⟨569, true, (71939/200000)⟩, ⟨389, true, (1472/3125)⟩, ⟨138, true, (120457/250000)⟩, ⟨278, true, (85399/250000)⟩, ⟨278, false, (98367/200000)⟩, ⟨259, true, (91139/200000)⟩, ⟨258, true, (464629/1000000)⟩, ⟨279, false, (180563/500000)⟩] ++ state65
theorem checked66 : replayWithCorners facts clauses state65 steps66 = some state66 := by
  decide +kernel

def steps67 : List Step := [⟨.polynomial 67, [16, 74, 78, 17, 25], ⟨126, true, (192249/1000000)⟩⟩, ⟨.polynomial 68, [79, 16, 47, 0, 59], ⟨268, true, (10561/100000)⟩⟩, ⟨.polynomial 94, [80, 40, 10, 76, 27], ⟨269, true, (361/2000)⟩⟩, ⟨.polynomial 69, [20, 1, 18, 77, 7], ⟨126, true, (193017/1000000)⟩⟩, ⟨.polynomial 95, [39, 71, 13, 77, 56], ⟨248, true, (15467/125000)⟩⟩, ⟨.polynomial 71, [18, 69, 88, 77, 65], ⟨139, true, (133597/1000000)⟩⟩, ⟨.polynomial 86, [22, 68, 23, 51, 60], ⟨147, true, (32527/250000)⟩⟩, ⟨.polynomial 10, [22, 71, 82, 72, 63], ⟨189, true, (123461/1000000)⟩⟩]
def state67 : List Endpoint := [⟨189, true, (123461/1000000)⟩, ⟨147, true, (32527/250000)⟩, ⟨139, true, (133597/1000000)⟩, ⟨248, true, (15467/125000)⟩, ⟨126, true, (193017/1000000)⟩, ⟨269, true, (361/2000)⟩, ⟨268, true, (10561/100000)⟩, ⟨126, true, (192249/1000000)⟩] ++ state66
theorem checked67 : replayWithCorners facts clauses state66 steps67 = some state67 := by
  decide +kernel

def steps68 : List Step := [⟨.polynomial 106, [45, 40, 82, 32, 15], ⟨467, true, (148149/1000000)⟩⟩, ⟨.polynomial 12, [21, 76, 20, 82, 59], ⟨48, true, (152549/1000000)⟩⟩, ⟨.polynomial 72, [83, 75, 12, 77, 60], ⟨148, true, (32249/200000)⟩⟩, ⟨.polynomial 104, [84, 45, 12, 78, 61], ⟨489, true, (1667/12500)⟩⟩, ⟨.polynomial 15, [20, 76, 87, 78, 67], ⟨149, true, (52679/500000)⟩⟩, ⟨.polynomial 88, [52, 8, 75, 22, 78, 50, 71], ⟨578, true, (173309/1000000)⟩⟩, ⟨.polynomial 18, [76, 22, 6, 51, 47, 9, 72], ⟨789, true, (17231/125000)⟩⟩, ⟨.polynomial 73, [100, 30, 37, 103, 5, 32, 73], ⟨78, true, (133957/1000000)⟩⟩]
def state68 : List Endpoint := [⟨78, true, (133957/1000000)⟩, ⟨789, true, (17231/125000)⟩, ⟨578, true, (173309/1000000)⟩, ⟨149, true, (52679/500000)⟩, ⟨489, true, (1667/12500)⟩, ⟨148, true, (32249/200000)⟩, ⟨48, true, (152549/1000000)⟩, ⟨467, true, (148149/1000000)⟩] ++ state67
theorem checked68 : replayWithCorners facts clauses state67 steps68 = some state68 := by
  decide +kernel

def steps69 : List Step := [⟨.polynomial 24, [90, 18, 19, 87, 14, 56, 75], ⟨678, true, (3593/25000)⟩⟩, ⟨.polynomial 89, [32, 86, 9, 97, 92, 46, 70], ⟨137, true, (37049/250000)⟩⟩, ⟨.polynomial 105, [24, 51, 52, 35, 23, 80, 71], ⟨157, true, (72721/500000)⟩⟩, ⟨.polynomial 30, [66, 81, 95, 21, 99, 84, 73], ⟨357, true, (187439/1000000)⟩⟩, ⟨.polynomial 92, [94, 12, 52, 35, 17, 82, 48], ⟨279, true, (20773/100000)⟩⟩, ⟨.polynomial 77, [109, 4, 31, 95, 35, 41, 75], ⟨67, true, (10943/100000)⟩⟩, ⟨.polynomial 78, [108, 0, 92], ⟨37, true, (29543/100000)⟩⟩, ⟨.polynomial 96, [107, 1, 86], ⟨56, true, (29543/100000)⟩⟩]
def state69 : List Endpoint := [⟨56, true, (29543/100000)⟩, ⟨37, true, (29543/100000)⟩, ⟨67, true, (10943/100000)⟩, ⟨279, true, (20773/100000)⟩, ⟨357, true, (187439/1000000)⟩, ⟨157, true, (72721/500000)⟩, ⟨137, true, (37049/250000)⟩, ⟨678, true, (3593/25000)⟩] ++ state68
theorem checked69 : replayWithCorners facts clauses state68 steps69 = some state69 := by
  decide +kernel

def kept70 : List Endpoint := [⟨56, true, (29543/100000)⟩, ⟨37, true, (29543/100000)⟩, ⟨279, true, (20773/100000)⟩, ⟨357, true, (187439/1000000)⟩, ⟨157, true, (72721/500000)⟩, ⟨137, true, (37049/250000)⟩, ⟨678, true, (3593/25000)⟩, ⟨78, true, (133957/1000000)⟩, ⟨789, true, (17231/125000)⟩, ⟨578, true, (173309/1000000)⟩, ⟨149, true, (52679/500000)⟩, ⟨489, true, (1667/12500)⟩, ⟨148, true, (32249/200000)⟩, ⟨467, true, (148149/1000000)⟩, ⟨147, true, (32527/250000)⟩, ⟨139, true, (133597/1000000)⟩, ⟨248, true, (15467/125000)⟩, ⟨126, true, (193017/1000000)⟩, ⟨268, true, (10561/100000)⟩, ⟨569, true, (71939/200000)⟩, ⟨278, false, (98367/200000)⟩, ⟨245, true, (43529/100000)⟩, ⟨13, true, (360201/1000000)⟩, ⟨128, true, (147039/200000)⟩, ⟨127, true, (251489/1000000)⟩, ⟨789, false, (60357/200000)⟩, ⟨167, true, (27069/200000)⟩, ⟨17, true, (189387/1000000)⟩, ⟨479, true, (90691/500000)⟩, ⟨247, false, (95461/200000)⟩, ⟨689, false, (142373/250000)⟩, ⟨378, true, (48177/200000)⟩, ⟨235, true, (73597/200000)⟩, ⟨356, true, (36397/200000)⟩, ⟨389, false, (69/100)⟩, ⟨358, false, (438581/1000000)⟩, ⟨135, false, (859049/1000000)⟩, ⟨345, false, (438581/1000000)⟩, ⟨289, false, (875473/1000000)⟩, ⟨128, false, (9199555480233/11000000000000)⟩, ⟨259, false, (367261/500000)⟩, ⟨125, false, (201500659771/250000000000)⟩, ⟨249, false, (875473/1000000)⟩, ⟨124, false, (435811271613/500000000000)⟩, ⟨123, false, (320769797271/500000000000)⟩, ⟨15, false, (320778346139/500000000000)⟩, ⟨35, false, (859049/1000000)⟩, ⟨178, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (76612936383/275000000000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (67326049839/500000000000)⟩, ⟨379, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (561419/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨129, true, (111766842837/1000000000000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (279/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked70 : references state69 [0, 1, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 17, 18, 19, 20, 22, 24, 28, 33, 37, 39, 41, 43, 44, 45, 48, 49, 51, 53, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113] = some kept70 := by decide +kernel

def steps70 : List Step := [⟨.polynomial 107, [69, 7, 9], ⟨58, true, (200133/500000)⟩⟩, ⟨.polynomial 79, [28, 8, 48], ⟨18, true, (52043/125000)⟩⟩, ⟨.polynomial 41, [65, 61, 15], ⟨247, true, (334149/1000000)⟩⟩, ⟨.polynomial 93, [0, 5, 31], ⟨249, true, (723261/1000000)⟩⟩, ⟨.polynomial 93, [1, 46, 6], ⟨479, false, (166797/500000)⟩⟩, ⟨.polynomial 43, [64, 23, 11], ⟨278, true, (34233/100000)⟩⟩, ⟨.polynomial 45, [11, 37, 53], ⟨138, true, (482081/1000000)⟩⟩, ⟨.polynomial 81, [21, 20, 33], ⟨146, true, (206801/500000)⟩⟩]
def state70 : List Endpoint := [⟨146, true, (206801/500000)⟩, ⟨138, true, (482081/1000000)⟩, ⟨278, true, (34233/100000)⟩, ⟨479, false, (166797/500000)⟩, ⟨249, true, (723261/1000000)⟩, ⟨247, true, (334149/1000000)⟩, ⟨18, true, (52043/125000)⟩, ⟨58, true, (200133/500000)⟩] ++ kept70
theorem checked70 : replayWithCorners facts clauses kept70 steps70 = some state70 := by
  decide +kernel

def steps71 : List Step := [⟨.polynomial 48, [34, 55, 14], ⟨168, true, (74413/200000)⟩⟩, ⟨.polynomial 51, [74, 38], ⟨234, true, (5953/40000)⟩⟩, ⟨.polynomial 82, [29, 40], ⟨589, true, (159457/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [57, 44, 11, 82, 79, 26, 60], ⟨169, true, (106961/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [58, 15, 81, 13, 80, 27, 61], ⟨179, true, (19479/200000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,9, false⟩, [57, 69, 30, 79, 15, 67, 0], ⟨679, true, (27567/250000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 2,8, false⟩, [57, 6, 31, 77, 30, 37], ⟨268, true, (26461/250000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [58, 7, 32, 78, 79, 73, 8], ⟨368, true, (134513/1000000)⟩⟩]
def state71 : List Endpoint := [⟨368, true, (134513/1000000)⟩, ⟨268, true, (26461/250000)⟩, ⟨679, true, (27567/250000)⟩, ⟨179, true, (19479/200000)⟩, ⟨169, true, (106961/1000000)⟩, ⟨589, true, (159457/1000000)⟩, ⟨234, true, (5953/40000)⟩, ⟨168, true, (74413/200000)⟩] ++ state70
theorem checked71 : replayWithCorners facts clauses state70 steps71 = some state71 := by
  decide +kernel

def steps72 : List Step := [⟨.barycentric ⟨(2,4,1), 7, 3,8, false⟩, [59, 30, 40, 13, 80, 74, 9], ⟨378, true, (242159/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 1,8, false⟩, [60, 31, 41, 14, 56, 29], ⟨178, false, (227879/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 4,9, true⟩, [47, 31, 77, 81, 60, 13], ⟨469, false, (599311/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 1,8, false⟩, [48, 32, 78, 82, 58, 31, 1], ⟨168, false, (261701/500000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 8,9, true⟩, [49, 33, 79, 83, 58, 31, 45], ⟨689, false, (567129/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 6, 4,5, false⟩, [60, 12, 6, 38, 42, 74, 73], ⟨456, true, (5011/20000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 7, 2,4, true⟩, [61, 69, 16, 46, 65, 38], ⟨247, false, (237693/500000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 7, 4,9, false⟩, [62, 70, 17, 47, 19, 33, 34], ⟨479, true, (182489/1000000)⟩⟩]
def state72 : List Endpoint := [⟨479, true, (182489/1000000)⟩, ⟨247, false, (237693/500000)⟩, ⟨456, true, (5011/20000)⟩, ⟨689, false, (567129/1000000)⟩, ⟨168, false, (261701/500000)⟩, ⟨469, false, (599311/1000000)⟩, ⟨178, false, (227879/1000000)⟩, ⟨378, true, (242159/1000000)⟩] ++ state71
theorem checked72 : replayWithCorners facts clauses state71 steps72 = some state72 := by
  decide +kernel

def steps73 : List Step := [⟨.barycentric ⟨(2,8,7), 6, 0,1, true⟩, [44, 30, 9, 83, 97, 51, 22], ⟨16, true, (174883/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,7), 6, 2,1, true⟩, [45, 31, 10, 84, 49, 48], ⟨126, true, (193137/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 4,8, true⟩, [62, 30, 31, 29, 84, 78, 38], ⟨478, true, (10789/100000)⟩⟩, ⟨.barycentric ⟨(3,8,9), 7, 0,1, true⟩, [61, 35, 81, 10, 49, 25, 95], ⟨17, true, (94981/500000)⟩⟩, ⟨.barycentric ⟨(3,8,9), 7, 1,6, false⟩, [62, 36, 82, 11, 84, 19, 16], ⟨167, true, (16939/125000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 8,9, true⟩, [10, 15, 5, 42, 40, 8], ⟨789, false, (74513/250000)⟩⟩, ⟨.barycentric ⟨(1,6,8), 7, 5,9, false⟩, [10, 36, 77, 1, 79, 49, 19], ⟨579, true, (157593/1000000)⟩⟩, ⟨.barycentric ⟨(6,8,9), 7, 2,1, true⟩, [10, 39, 17, 37, 5, 54, 91], ⟨127, true, (252759/1000000)⟩⟩]
def state73 : List Endpoint := [⟨127, true, (252759/1000000)⟩, ⟨579, true, (157593/1000000)⟩, ⟨789, false, (74513/250000)⟩, ⟨167, true, (16939/125000)⟩, ⟨17, true, (94981/500000)⟩, ⟨478, true, (10789/100000)⟩, ⟨126, true, (193137/1000000)⟩, ⟨16, true, (174883/1000000)⟩] ++ state72
theorem checked73 : replayWithCorners facts clauses state72 steps73 = some state73 := by
  decide +kernel

def kept74 : List Endpoint := [⟨127, true, (252759/1000000)⟩, ⟨579, true, (157593/1000000)⟩, ⟨789, false, (74513/250000)⟩, ⟨167, true, (16939/125000)⟩, ⟨17, true, (94981/500000)⟩, ⟨478, true, (10789/100000)⟩, ⟨16, true, (174883/1000000)⟩, ⟨479, true, (182489/1000000)⟩, ⟨247, false, (237693/500000)⟩, ⟨456, true, (5011/20000)⟩, ⟨689, false, (567129/1000000)⟩, ⟨168, false, (261701/500000)⟩, ⟨378, true, (242159/1000000)⟩, ⟨368, true, (134513/1000000)⟩, ⟨268, true, (26461/250000)⟩, ⟨679, true, (27567/250000)⟩, ⟨179, true, (19479/200000)⟩, ⟨589, true, (159457/1000000)⟩, ⟨234, true, (5953/40000)⟩, ⟨247, true, (334149/1000000)⟩, ⟨58, true, (200133/500000)⟩, ⟨279, true, (20773/100000)⟩, ⟨137, true, (37049/250000)⟩, ⟨678, true, (3593/25000)⟩, ⟨78, true, (133957/1000000)⟩, ⟨789, true, (17231/125000)⟩, ⟨148, true, (32249/200000)⟩, ⟨248, true, (15467/125000)⟩, ⟨235, true, (73597/200000)⟩, ⟨356, true, (36397/200000)⟩, ⟨389, false, (69/100)⟩, ⟨358, false, (438581/1000000)⟩, ⟨345, false, (438581/1000000)⟩, ⟨289, false, (875473/1000000)⟩, ⟨128, false, (9199555480233/11000000000000)⟩, ⟨259, false, (367261/500000)⟩, ⟨125, false, (201500659771/250000000000)⟩, ⟨249, false, (875473/1000000)⟩, ⟨124, false, (435811271613/500000000000)⟩, ⟨123, false, (320769797271/500000000000)⟩, ⟨15, false, (320778346139/500000000000)⟩, ⟨35, false, (859049/1000000)⟩, ⟨178, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (76612936383/275000000000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (561419/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨129, true, (111766842837/1000000000000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (279/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked74 : references state73 [0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 11, 12, 15, 16, 17, 18, 19, 21, 22, 29, 31, 34, 37, 38, 39, 40, 44, 48, 64, 65, 66, 67, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106] = some kept74 := by decide +kernel

def steps74 : List Step := [⟨.polynomial 54, [53, 3], ⟨124, true, (367681/500000)⟩⟩, ⟨.polynomial 56, [54, 4], ⟨128, true, (367681/500000)⟩⟩, ⟨.polynomial 58, [68, 63, 16], ⟨28, true, (72961/250000)⟩⟩, ⟨.polynomial 59, [68, 9, 53], ⟨13, true, (360883/1000000)⟩⟩, ⟨.polynomial 60, [69, 65, 17], ⟨38, true, (320513/1000000)⟩⟩, ⟨.polynomial 0, [9, 29, 47], ⟨18, true, (416919/1000000)⟩⟩, ⟨.polynomial 1, [63, 62, 15], ⟨245, true, (8731/20000)⟩⟩, ⟨.polynomial 97, [26, 28, 14], ⟨249, true, (45273/62500)⟩⟩]
def state74 : List Endpoint := [⟨249, true, (45273/62500)⟩, ⟨245, true, (8731/20000)⟩, ⟨18, true, (416919/1000000)⟩, ⟨38, true, (320513/1000000)⟩, ⟨13, true, (360883/1000000)⟩, ⟨28, true, (72961/250000)⟩, ⟨128, true, (367681/500000)⟩, ⟨124, true, (367681/500000)⟩] ++ kept74
theorem checked74 : replayWithCorners facts clauses kept74 steps74 = some state74 := by
  decide +kernel

def steps75 : List Step := [⟨.polynomial 97, [45, 27, 15], ⟨279, false, (71767/200000)⟩⟩, ⟨.polynomial 3, [43, 9, 51], ⟨278, false, (98113/200000)⟩⟩, ⟨.polynomial 63, [63, 24, 33], ⟨278, true, (85641/250000)⟩⟩, ⟨.polynomial 65, [33, 23, 53], ⟨138, true, (96671/200000)⟩⟩, ⟨.polynomial 103, [24, 60, 37], ⟨389, true, (473007/1000000)⟩⟩, ⟨.polynomial 66, [56, 14, 28], ⟨569, true, (360861/1000000)⟩⟩, ⟨.polynomial 67, [13, 67, 71, 14, 22], ⟨126, true, (96653/500000)⟩⟩, ⟨.polynomial 68, [72, 13, 42, 0, 53], ⟨268, true, (105903/1000000)⟩⟩]
def state75 : List Endpoint := [⟨268, true, (105903/1000000)⟩, ⟨126, true, (96653/500000)⟩, ⟨569, true, (360861/1000000)⟩, ⟨389, true, (473007/1000000)⟩, ⟨138, true, (96671/200000)⟩, ⟨278, true, (85641/250000)⟩, ⟨278, false, (98113/200000)⟩, ⟨279, false, (71767/200000)⟩] ++ state74
theorem checked75 : replayWithCorners facts clauses state74 steps75 = some state75 := by
  decide +kernel

def steps76 : List Step := [⟨.polynomial 94, [73, 37, 8, 69, 24], ⟨269, true, (91173/500000)⟩⟩, ⟨.polynomial 69, [17, 1, 15, 70, 7], ⟨126, true, (193973/1000000)⟩⟩, ⟨.polynomial 95, [36, 65, 11, 70, 50], ⟨248, true, (124127/1000000)⟩⟩, ⟨.polynomial 71, [15, 63, 81, 70, 59], ⟨139, true, (2089/15625)⟩⟩, ⟨.polynomial 86, [19, 62, 20, 46, 54], ⟨147, true, (26101/200000)⟩⟩, ⟨.polynomial 10, [19, 65, 75, 66, 57], ⟨189, true, (123481/1000000)⟩⟩, ⟨.polynomial 106, [41, 37, 75, 29, 13], ⟨467, true, (74989/500000)⟩⟩, ⟨.polynomial 12, [18, 70, 43, 75, 54], ⟨48, true, (152839/1000000)⟩⟩]
def state76 : List Endpoint := [⟨48, true, (152839/1000000)⟩, ⟨467, true, (74989/500000)⟩, ⟨189, true, (123481/1000000)⟩, ⟨147, true, (26101/200000)⟩, ⟨139, true, (2089/15625)⟩, ⟨248, true, (124127/1000000)⟩, ⟨126, true, (193973/1000000)⟩, ⟨269, true, (91173/500000)⟩] ++ state75
theorem checked76 : replayWithCorners facts clauses state75 steps76 = some state76 := by
  decide +kernel

def steps77 : List Step := [⟨.polynomial 72, [76, 69, 12, 71, 55], ⟨148, true, (161569/1000000)⟩⟩, ⟨.polynomial 104, [77, 42, 12, 72, 56], ⟨489, true, (4191/31250)⟩⟩, ⟨.polynomial 15, [18, 70, 80, 72, 61], ⟨149, true, (21173/200000)⟩⟩, ⟨.polynomial 18, [69, 19, 5, 46, 43, 8, 65], ⟨789, true, (2164/15625)⟩⟩, ⟨.polynomial 73, [92, 26, 33, 95, 4, 28, 66], ⟨78, true, (67147/500000)⟩⟩, ⟨.polynomial 24, [82, 17, 18, 79, 13, 51, 68], ⟨678, true, (144191/1000000)⟩⟩, ⟨.polynomial 89, [28, 78, 8, 89, 84, 42, 63], ⟨137, true, (74191/500000)⟩⟩, ⟨.polynomial 30, [59, 73, 86, 19, 90, 76, 65], ⟨357, true, (187609/1000000)⟩⟩]
def state77 : List Endpoint := [⟨357, true, (187609/1000000)⟩, ⟨137, true, (74191/500000)⟩, ⟨678, true, (144191/1000000)⟩, ⟨78, true, (67147/500000)⟩, ⟨789, true, (2164/15625)⟩, ⟨149, true, (21173/200000)⟩, ⟨489, true, (4191/31250)⟩, ⟨148, true, (161569/1000000)⟩] ++ state76
theorem checked77 : replayWithCorners facts clauses state76 steps77 = some state77 := by
  decide +kernel

def kept78 : List Endpoint := [⟨357, true, (187609/1000000)⟩, ⟨137, true, (74191/500000)⟩, ⟨678, true, (144191/1000000)⟩, ⟨78, true, (67147/500000)⟩, ⟨789, true, (2164/15625)⟩, ⟨149, true, (21173/200000)⟩, ⟨489, true, (4191/31250)⟩, ⟨148, true, (161569/1000000)⟩, ⟨467, true, (74989/500000)⟩, ⟨189, true, (123481/1000000)⟩, ⟨147, true, (26101/200000)⟩, ⟨139, true, (2089/15625)⟩, ⟨248, true, (124127/1000000)⟩, ⟨126, true, (193973/1000000)⟩, ⟨269, true, (91173/500000)⟩, ⟨268, true, (105903/1000000)⟩, ⟨569, true, (360861/1000000)⟩, ⟨278, false, (98113/200000)⟩, ⟨18, true, (416919/1000000)⟩, ⟨28, true, (72961/250000)⟩, ⟨128, true, (367681/500000)⟩, ⟨127, true, (252759/1000000)⟩, ⟨789, false, (74513/250000)⟩, ⟨167, true, (16939/125000)⟩, ⟨17, true, (94981/500000)⟩, ⟨479, true, (182489/1000000)⟩, ⟨247, false, (237693/500000)⟩, ⟨689, false, (567129/1000000)⟩, ⟨168, false, (261701/500000)⟩, ⟨378, true, (242159/1000000)⟩, ⟨679, true, (27567/250000)⟩, ⟨356, true, (36397/200000)⟩, ⟨389, false, (69/100)⟩, ⟨289, false, (875473/1000000)⟩, ⟨128, false, (9199555480233/11000000000000)⟩, ⟨125, false, (201500659771/250000000000)⟩, ⟨249, false, (875473/1000000)⟩, ⟨124, false, (435811271613/500000000000)⟩, ⟨123, false, (320769797271/500000000000)⟩, ⟨35, false, (859049/1000000)⟩, ⟨178, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (76612936383/275000000000)⟩, ⟨379, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨129, true, (111766842837/1000000000000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked78 : references state77 [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 12, 13, 14, 15, 16, 18, 22, 26, 29, 30, 32, 34, 35, 36, 39, 40, 42, 43, 44, 47, 61, 62, 65, 66, 68, 69, 70, 71, 73, 74, 75, 76, 77, 80, 81, 82, 84, 85, 86, 87, 89, 90, 92, 93, 94, 95, 97, 99, 100] = some kept78 := by decide +kernel

def steps78 : List Step := [⟨.polynomial 92, [48, 9, 30, 20, 14, 40, 28], ⟨279, true, (209263/1000000)⟩⟩, ⟨.polynomial 77, [59, 3, 19, 49, 20, 24, 35], ⟨67, true, (27421/250000)⟩⟩, ⟨.polynomial 78, [59, 0, 47], ⟨37, true, (73921/250000)⟩⟩, ⟨.polynomial 96, [59, 1, 44], ⟨56, true, (73921/250000)⟩⟩, ⟨.polynomial 79, [28, 7, 44], ⟨18, true, (52157/125000)⟩⟩, ⟨.polynomial 41, [56, 53, 13], ⟨247, true, (167989/500000)⟩⟩, ⟨.polynomial 93, [0, 5, 31], ⟨249, true, (72773/100000)⟩⟩, ⟨.polynomial 43, [55, 22, 9], ⟨278, true, (171547/500000)⟩⟩]
def state78 : List Endpoint := [⟨278, true, (171547/500000)⟩, ⟨249, true, (72773/100000)⟩, ⟨247, true, (167989/500000)⟩, ⟨18, true, (52157/125000)⟩, ⟨56, true, (73921/250000)⟩, ⟨37, true, (73921/250000)⟩, ⟨67, true, (27421/250000)⟩, ⟨279, true, (209263/1000000)⟩] ++ kept78
theorem checked78 : replayWithCorners facts clauses kept78 steps78 = some state78 := by
  decide +kernel

def steps79 : List Step := [⟨.polynomial 45, [9, 37, 48], ⟨138, true, (483541/1000000)⟩⟩, ⟨.polynomial 81, [19, 17, 32], ⟨146, true, (83199/200000)⟩⟩, ⟨.polynomial 48, [33, 50, 12], ⟨168, true, (372703/1000000)⟩⟩, ⟨.polynomial 82, [27, 38], ⟨589, true, (160807/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [51, 43, 8, 69, 67, 23, 54], ⟨169, true, (107007/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [52, 13, 69, 10, 68, 24, 55], ⟨179, true, (19481/200000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,9, false⟩, [52, 60, 27, 67, 13, 58, 0], ⟨679, true, (27623/250000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 2,8, false⟩, [52, 5, 28, 66, 27, 35], ⟨268, true, (26521/250000)⟩⟩]
def state79 : List Endpoint := [⟨268, true, (26521/250000)⟩, ⟨679, true, (27623/250000)⟩, ⟨179, true, (19481/200000)⟩, ⟨169, true, (107007/1000000)⟩, ⟨589, true, (160807/1000000)⟩, ⟨168, true, (372703/1000000)⟩, ⟨146, true, (83199/200000)⟩, ⟨138, true, (483541/1000000)⟩] ++ state78
theorem checked79 : replayWithCorners facts clauses state78 steps79 = some state79 := by
  decide +kernel

def steps80 : List Step := [⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [53, 6, 29, 67, 68, 63, 7], ⟨368, true, (134669/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,8, false⟩, [54, 27, 38, 11, 69, 64, 8], ⟨378, true, (121769/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 1,8, false⟩, [55, 28, 39, 12, 52, 25], ⟨178, false, (224577/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 1,8, false⟩, [45, 27, 67, 70, 53, 26, 0], ⟨168, false, (521429/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 8,9, true⟩, [46, 28, 68, 71, 53, 26, 42], ⟨689, false, (565007/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 7, 2,4, true⟩, [55, 61, 13, 42, 58, 33], ⟨247, false, (118439/250000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 7, 4,9, false⟩, [56, 62, 14, 43, 15, 27, 28], ⟨479, true, (91777/500000)⟩⟩, ⟨.barycentric ⟨(2,8,7), 6, 0,1, true⟩, [40, 25, 7, 71, 81, 47, 18], ⟨16, true, (175439/1000000)⟩⟩]
def state80 : List Endpoint := [⟨16, true, (175439/1000000)⟩, ⟨479, true, (91777/500000)⟩, ⟨247, false, (118439/250000)⟩, ⟨689, false, (565007/1000000)⟩, ⟨168, false, (521429/1000000)⟩, ⟨178, false, (224577/1000000)⟩, ⟨378, true, (121769/500000)⟩, ⟨368, true, (134669/1000000)⟩] ++ state79
theorem checked80 : replayWithCorners facts clauses state79 steps80 = some state80 := by
  decide +kernel

def kept81 : List Endpoint := [⟨16, true, (175439/1000000)⟩, ⟨479, true, (91777/500000)⟩, ⟨247, false, (118439/250000)⟩, ⟨689, false, (565007/1000000)⟩, ⟨168, false, (521429/1000000)⟩, ⟨378, true, (121769/500000)⟩, ⟨368, true, (134669/1000000)⟩, ⟨268, true, (26521/250000)⟩, ⟨679, true, (27623/250000)⟩, ⟨169, true, (107007/1000000)⟩, ⟨589, true, (160807/1000000)⟩, ⟨168, true, (372703/1000000)⟩, ⟨247, true, (167989/500000)⟩, ⟨279, true, (209263/1000000)⟩, ⟨137, true, (74191/500000)⟩, ⟨678, true, (144191/1000000)⟩, ⟨789, true, (2164/15625)⟩, ⟨248, true, (124127/1000000)⟩, ⟨569, true, (360861/1000000)⟩, ⟨278, false, (98113/200000)⟩, ⟨128, true, (367681/500000)⟩, ⟨127, true, (252759/1000000)⟩, ⟨389, false, (69/100)⟩, ⟨128, false, (9199555480233/11000000000000)⟩, ⟨125, false, (201500659771/250000000000)⟩, ⟨249, false, (875473/1000000)⟩, ⟨124, false, (435811271613/500000000000)⟩, ⟨123, false, (320769797271/500000000000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (76612936383/275000000000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨129, true, (111766842837/1000000000000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked81 : references state80 [0, 1, 2, 3, 4, 6, 7, 8, 9, 11, 12, 13, 18, 23, 25, 26, 28, 36, 40, 41, 44, 45, 56, 58, 59, 60, 61, 62, 64, 66, 67, 68, 70, 71, 72, 73, 74, 75, 77, 78, 81, 83] = some kept81 := by decide +kernel

def steps81 : List Step := [⟨.barycentric ⟨(2,8,7), 6, 2,1, true⟩, [19, 15, 7, 34, 21, 20], ⟨126, true, (97033/500000)⟩⟩, ⟨.barycentric ⟨(3,8,9), 7, 1,6, false⟩, [23, 17, 32, 6, 33, 12, 10], ⟨167, true, (67821/500000)⟩⟩, ⟨.barycentric ⟨(1,6,8), 7, 5,9, false⟩, [6, 17, 30, 0, 31, 20, 12], ⟨579, true, (158413/1000000)⟩⟩, ⟨.barycentric ⟨(6,8,9), 7, 2,1, true⟩, [6, 19, 11, 18, 2, 23, 38], ⟨127, true, (253889/1000000)⟩⟩, ⟨.polynomial 54, [38, 2], ⟨124, true, (183873/250000)⟩⟩, ⟨.polynomial 56, [39, 3], ⟨128, true, (183873/250000)⟩⟩, ⟨.polynomial 59, [46, 6, 38], ⟨13, true, (361439/1000000)⟩⟩, ⟨.polynomial 60, [47, 46, 13], ⟨38, true, (320669/1000000)⟩⟩]
def state81 : List Endpoint := [⟨38, true, (320669/1000000)⟩, ⟨13, true, (361439/1000000)⟩, ⟨128, true, (183873/250000)⟩, ⟨124, true, (183873/250000)⟩, ⟨127, true, (253889/1000000)⟩, ⟨579, true, (158413/1000000)⟩, ⟨167, true, (67821/500000)⟩, ⟨126, true, (97033/500000)⟩] ++ kept81
theorem checked81 : replayWithCorners facts clauses kept81 steps81 = some state81 := by
  decide +kernel

def steps82 : List Step := [⟨.polynomial 97, [20, 21, 9], ⟨249, true, (145759/200000)⟩⟩, ⟨.polynomial 97, [34, 21, 10], ⟨279, false, (355941/1000000)⟩⟩, ⟨.polynomial 3, [33, 6, 38], ⟨278, false, (97887/200000)⟩⟩, ⟨.polynomial 63, [45, 18, 26], ⟨278, true, (13731/40000)⟩⟩, ⟨.polynomial 65, [26, 17, 40], ⟨138, true, (12123/25000)⟩⟩, ⟨.polynomial 67, [8, 47, 50, 9, 15], ⟨126, true, (194219/1000000)⟩⟩, ⟨.polynomial 68, [51, 8, 31, 0, 40], ⟨268, true, (106133/1000000)⟩⟩, ⟨.polynomial 94, [52, 28, 6, 49, 17], ⟨269, true, (11509/62500)⟩⟩]
def state82 : List Endpoint := [⟨269, true, (11509/62500)⟩, ⟨268, true, (106133/1000000)⟩, ⟨126, true, (194219/1000000)⟩, ⟨138, true, (12123/25000)⟩, ⟨278, true, (13731/40000)⟩, ⟨278, false, (97887/200000)⟩, ⟨279, false, (355941/1000000)⟩, ⟨249, true, (145759/200000)⟩] ++ state81
theorem checked82 : replayWithCorners facts clauses state81 steps82 = some state82 := by
  decide +kernel

def steps83 : List Step := [⟨.polynomial 69, [12, 1, 10, 50, 5], ⟨126, true, (194809/1000000)⟩⟩, ⟨.polynomial 10, [11, 46, 52, 47, 41], ⟨189, true, (15437/125000)⟩⟩, ⟨.polynomial 106, [30, 26, 52, 19, 8], ⟨467, true, (152253/1000000)⟩⟩, ⟨.polynomial 24, [53, 6, 7, 51, 4, 33, 46], ⟨678, true, (28921/200000)⟩⟩, ⟨.polynomial 92, [54, 2, 28, 14, 4, 48, 24], ⟨279, true, (210721/1000000)⟩⟩, ⟨.polynomial 39, [59, 4, 53], ⟨123, true, (380809/1000000)⟩⟩, ⟨.polynomial 41, [59, 56, 3], ⟨247, true, (338253/1000000)⟩⟩, ⟨.polynomial 93, [0, 2, 24], ⟨249, true, (45783/62500)⟩⟩]
def state83 : List Endpoint := [⟨249, true, (45783/62500)⟩, ⟨247, true, (338253/1000000)⟩, ⟨123, true, (380809/1000000)⟩, ⟨279, true, (210721/1000000)⟩, ⟨678, true, (28921/200000)⟩, ⟨467, true, (152253/1000000)⟩, ⟨189, true, (15437/125000)⟩, ⟨126, true, (194809/1000000)⟩] ++ state82
theorem checked83 : replayWithCorners facts clauses state82 steps83 = some state83 := by
  decide +kernel

def kept84 : List Endpoint := [⟨249, true, (45783/62500)⟩, ⟨247, true, (338253/1000000)⟩, ⟨123, true, (380809/1000000)⟩, ⟨279, true, (210721/1000000)⟩, ⟨678, true, (28921/200000)⟩, ⟨467, true, (152253/1000000)⟩, ⟨38, true, (320669/1000000)⟩, ⟨13, true, (361439/1000000)⟩, ⟨128, true, (183873/250000)⟩, ⟨579, true, (158413/1000000)⟩, ⟨167, true, (67821/500000)⟩, ⟨247, false, (118439/250000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked84 : references state83 [0, 1, 2, 3, 4, 5, 16, 17, 18, 21, 22, 26, 52, 53, 55, 56, 57, 58, 60, 61, 62, 64, 65] = some kept84 := by decide +kernel

def steps84 : List Step := [⟨.polynomial 42, [18, 3, 9], ⟨259, true, (231067/500000)⟩⟩, ⟨.polynomial 48, [11, 13, 5], ⟨168, true, (373247/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 2,9, true⟩, [13, 7, 19, 21, 2, 5], ⟨269, true, (185163/1000000)⟩⟩]
def state84 : List Endpoint := [⟨269, true, (185163/1000000)⟩, ⟨168, true, (373247/1000000)⟩, ⟨259, true, (231067/500000)⟩] ++ kept84
theorem checked84 : replayWithCorners facts clauses kept84 steps84 = some state84 := by
  decide +kernel

def factor0 : Polynomial := [(-1,[0, 1]), (1,[0, 2]), ((-93/1000),[])]
def factor1 : Polynomial := [(1,[2, 11]), (-1,[0, 2]), (1,[0, 10]), ((-320669/1000000),[])]
def factor2 : Polynomial := [(1,[2, 5]), (-1,[0, 2]), ((-361439/1000000),[])]
def factor3 : Polynomial := [(1,[2, 5]), (-1,[1, 5]), ((-380809/1000000),[])]
def factor4 : Polynomial := [(1,[1, 11]), (1,[5, 10]), (-1,[1, 5]), ((-183873/250000),[])]
def factor5 : Polynomial := [(1,[4, 13]), (-1,[1, 13]), (-1,[12]), (1,[1]), ((-231067/500000),[])]
def factor6 : Polynomial := [(-1,[11]), (1,[2, 11]), (1,[3, 10]), (-1,[2, 3]), ((-93/1000),[])]
def factor7 : Polynomial := [(1,[4, 13]), (1,[5, 12]), (-1,[4, 5]), (-1,[12]), ((-93/1000),[])]
def factor8 : Polynomial := [(1,[2, 7]), (-1,[1, 7]), ((-93/1000),[])]
def factor9 : Polynomial := [(-1,[2, 7]), (-1,[5, 6]), (1,[2, 5]), ((-93/1000),[])]
def factor10 : Polynomial := [(1,[6, 13]), (-1,[1, 13]), (-1,[7, 12]), (1,[1, 7]), ((-185163/1000000),[])]
def factor11 : Polynomial := [(1,[8, 13]), (-1,[1, 13]), (-1,[9, 12]), (1,[1, 9]), ((-210721/1000000),[])]
def factor12 : Polynomial := [(1,[8, 11]), (-1,[5, 8]), (-1,[9, 10]), (1,[5, 10]), ((-93/1000),[])]
def factor13 : Polynomial := [(1,[9]), (-1,[1, 9]), (-1,[3, 8]), (1,[1, 3]), ((-338253/1000000),[])]
def factor14 : Polynomial := [(1,[6, 11]), (-1,[5, 6]), (-1,[7, 10]), (1,[5, 10]), ((-373247/1000000),[])]
def factor15 : Polynomial := [(1,[4, 9]), (-1,[1, 9]), (-1,[8]), (1,[1]), ((-93/1000),[])]
def factor16 : Polynomial := [(1,[2]),(-1,[4])]
def factor17 : Polynomial := [(1,[0, 2]), (-1,[0, 1]), ((-93/1000),[])]
def factor18 : Polynomial := [(1,[3]), (-1,[11]), (-1,[2, 3]), (1,[2, 11]), ((-93/1000),[])]
def factor19 : Polynomial := [(1,[4]), (-1,[12]), (-1,[4, 5]), (1,[5, 12]), ((-93/1000),[])]
def factor20 : Polynomial := [(1,[5, 12]), (-1,[0, 12]), ((-93/1000),[])]
def factor21 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor22 : Polynomial := [(1,[4]),(-1,[3])]
def factor23 : Polynomial := [(1,[2, 7]), (-1,[0, 2]), (1,[0, 6]), ((-93/1000),[])]
def factor24 : Polynomial := [(1,[8, 13]), (-1,[2, 13]), (-1,[9, 12]), (1,[2, 9]), ((-93/1000),[])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13, factor14, factor15, factor16, factor17, factor18, factor19, factor20, factor21, factor22, factor23, factor24]
theorem coordinateFactors_hold (p : MixedPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state84, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
  · have he := hb (⟨23, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,3) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,3)) at he
    rw [← hsg] at he
    unfold factor0
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨38, true, (320669/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,8) true hs (by decide) (by decide +kernel)
    change (((320669/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,8)) at he
    rw [← hsg] at he
    unfold factor1
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨13, true, (361439/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,1) true hs (by decide) (by decide +kernel)
    change (((361439/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,1)) at he
    rw [← hsg] at he
    unfold factor2
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨123, true, (380809/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,1) true hs (by decide) (by decide +kernel)
    change (((380809/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,1)) at he
    rw [← hsg] at he
    unfold factor3
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨128, true, (183873/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,1,8) false hs (by decide) (by decide +kernel)
    change (((183873/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,1,8)) at he
    rw [← hsg] at he
    unfold factor4
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨259, true, (231067/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,5,9) true hs (by decide) (by decide +kernel)
    change (((231067/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,5,9)) at he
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
  · have he := hb (⟨136, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,1,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,1,6)) at he
    rw [← hsg] at he
    unfold factor9
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨269, true, (185163/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,6,9) true hs (by decide) (by decide +kernel)
    change (((185163/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,6,9)) at he
    rw [← hsg] at he
    unfold factor10
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨279, true, (210721/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,7,9) true hs (by decide) (by decide +kernel)
    change (((210721/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,7,9)) at he
    rw [← hsg] at he
    unfold factor11
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨178, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (1,7,8) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (1,7,8)) at he
    rw [← hsg] at he
    unfold factor12
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨247, true, (338253/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,7) true hs (by decide) (by decide +kernel)
    change (((338253/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,7)) at he
    rw [← hsg] at he
    unfold factor13
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨168, true, (373247/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (1,6,8) true hs (by decide) (by decide +kernel)
    change (((373247/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (1,6,8)) at he
    rw [← hsg] at he
    unfold factor14
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨257, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,5,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,5,7)) at he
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
  · have he := p.projected_budgets.2.t4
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
  · have he := hb (⟨36, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,6)) at he
    rw [← hsg] at he
    unfold factor23
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨379, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,7,9) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,7,9)) at he
    rw [← hsg] at he
    unfold factor24
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]

def terminalBox : Box := [((2002/15625),(223999/500000)), ((125043/1000000),(415501/1000000)), ((587081/1000000),(42539/50000)), ((227057/500000),(42539/50000)), ((587081/1000000),(42539/50000)), ((30333/40000),(13623/15625)), ((31011/100000),(615097/1000000)), ((17111/125000),(406907/1000000)), ((342747/1000000),(309153/500000)), ((472639/1000000),(169369/250000)), ((88579/100000),1), ((228889/1000000),(31657/55000)), ((125043/1000000),(77999/200000)), ((9029/10000),1)]

def box0 : Box := [((31653/250000),(113167/250000)), ((124527/1000000),(423047/1000000)), ((561419/1000000),(859049/1000000)), ((424913/1000000),(859049/1000000)), ((586661/1000000),(859049/1000000)), ((758237/1000000),(873411/1000000)), ((149173/500000),(628157/1000000)), ((126589/1000000),(426009/1000000)), ((332011/1000000),(158527/250000)), ((10581/25000),(681767/1000000)), ((442277/500000),1), ((210547/1000000),(31657/55000)), ((124527/1000000),(79383/200000)), ((897531/1000000),1)]
def cutGroup0 : List Cut := [⟨0,0,true,(31653/250000)⟩, ⟨1,11,true,(210547/1000000)⟩, ⟨2,0,false,(113167/250000)⟩, ⟨3,1,false,(423047/1000000)⟩, ⟨4,5,true,(758237/1000000)⟩, ⟨4,10,true,(442277/500000)⟩, ⟨5,4,true,(586661/1000000)⟩, ⟨5,12,false,(79383/200000)⟩]
theorem cutCheck0 : refineBox coordinateFactors Stage0.terminalBox cutGroup0 = some box0 := by
  decide +kernel

def box1 : Box := [((31653/250000),(113167/250000)), ((124527/1000000),(423047/1000000)), ((561419/1000000),(856593/1000000)), ((424913/1000000),(859049/1000000)), ((586661/1000000),(859049/1000000)), ((758237/1000000),(218347/250000)), ((30969/100000),(312759/500000)), ((127037/1000000),(426009/1000000)), ((20953/62500),(158527/250000)), ((10581/25000),(13611/20000)), ((442277/500000),1), ((210547/1000000),(31657/55000)), ((124527/1000000),(79383/200000)), ((450771/500000),1)]
def cutGroup1 : List Cut := [⟨6,2,false,(856593/1000000)⟩, ⟨7,5,false,(218347/250000)⟩, ⟨7,13,true,(450771/500000)⟩, ⟨8,7,true,(127037/1000000)⟩, ⟨9,6,false,(312759/500000)⟩, ⟨10,6,true,(30969/100000)⟩, ⟨11,8,true,(20953/62500)⟩, ⟨12,9,false,(13611/20000)⟩]
theorem cutCheck1 : refineBox coordinateFactors box0 cutGroup1 = some box1 := by
  decide +kernel

def box2 : Box := [((127037/1000000),(113167/250000)), ((124527/1000000),(423047/1000000)), ((586661/1000000),(856593/1000000)), ((435543/1000000),(859049/1000000)), ((586661/1000000),(856593/1000000)), ((758237/1000000),(872963/1000000)), ((30969/100000),(312759/500000)), ((127037/1000000),(203957/500000)), ((20953/62500),(626769/1000000)), ((455547/1000000),(13611/20000)), ((442277/500000),1), ((210547/1000000),(31657/55000)), ((124527/1000000),(79383/200000)), ((450771/500000),1)]
def cutGroup2 : List Cut := [⟨13,9,true,(455547/1000000)⟩, ⟨14,7,false,(203957/500000)⟩, ⟨15,8,false,(626769/1000000)⟩, ⟨16,2,true,(586661/1000000)⟩, ⟨16,4,false,(856593/1000000)⟩, ⟨17,0,true,(127037/1000000)⟩, ⟨18,3,true,(435543/1000000)⟩, ⟨19,5,false,(872963/1000000)⟩]
theorem cutCheck2 : refineBox coordinateFactors box1 cutGroup2 = some box2 := by
  decide +kernel

def box3 : Box := [((127063/1000000),(225507/500000)), ((124677/1000000),(26273/62500)), ((586661/1000000),(856593/1000000)), ((435543/1000000),(856593/1000000)), ((586661/1000000),(856593/1000000)), ((189567/250000),(872963/1000000)), ((30969/100000),(312759/500000)), ((127037/1000000),(203957/500000)), ((20953/62500),(626769/1000000)), ((455547/1000000),(13611/20000)), ((442277/500000),1), ((227667/1000000),(31657/55000)), ((124677/1000000),(79383/200000)), ((450771/500000),1)]
def cutGroup3 : List Cut := [⟨20,12,true,(124677/1000000)⟩, ⟨21,1,true,(124677/1000000)⟩, ⟨22,3,false,(856593/1000000)⟩, ⟨0,0,true,(127063/1000000)⟩, ⟨1,11,true,(227667/1000000)⟩, ⟨2,0,false,(225507/500000)⟩, ⟨3,1,false,(26273/62500)⟩, ⟨4,5,true,(189567/250000)⟩]
theorem cutCheck3 : refineBox coordinateFactors box2 cutGroup3 = some box3 := by
  decide +kernel

def box4 : Box := [((127063/1000000),(225507/500000)), ((124677/1000000),(26273/62500)), ((586661/1000000),(852129/1000000)), ((452663/1000000),(856593/1000000)), ((586811/1000000),(856593/1000000)), ((189567/250000),(872937/1000000)), ((30969/100000),(312759/500000)), ((127843/1000000),(203957/500000)), ((20953/62500),(626769/1000000)), ((455547/1000000),(13611/20000)), ((176999/200000),1), ((227667/1000000),(31657/55000)), ((124677/1000000),(394459/1000000)), ((902021/1000000),1)]
def cutGroup4 : List Cut := [⟨4,10,true,(176999/200000)⟩, ⟨5,4,true,(586811/1000000)⟩, ⟨5,12,false,(394459/1000000)⟩, ⟨6,2,false,(852129/1000000)⟩, ⟨6,3,true,(452663/1000000)⟩, ⟨7,5,false,(872937/1000000)⟩, ⟨7,13,true,(902021/1000000)⟩, ⟨8,7,true,(127843/1000000)⟩]
theorem cutCheck4 : refineBox coordinateFactors box3 cutGroup4 = some box4 := by
  decide +kernel

def box5 : Box := [((127063/1000000),(225507/500000)), ((124677/1000000),(26273/62500)), ((586661/1000000),(852129/1000000)), ((452663/1000000),(856593/1000000)), ((586811/1000000),(856593/1000000)), ((189567/250000),(872937/1000000)), ((3873/12500),(620797/1000000)), ((132281/1000000),(203779/500000)), ((42651/125000),(626769/1000000)), ((23329/50000),(339239/500000)), ((176999/200000),1), ((227667/1000000),(31657/55000)), ((124677/1000000),(394459/1000000)), ((902021/1000000),1)]
def cutGroup5 : List Cut := [⟨9,6,false,(620797/1000000)⟩, ⟨10,6,true,(3873/12500)⟩, ⟨11,8,true,(167699/500000)⟩, ⟨23,7,true,(132281/1000000)⟩, ⟨24,8,true,(42651/125000)⟩, ⟨12,9,false,(339239/500000)⟩, ⟨13,9,true,(23329/50000)⟩, ⟨14,7,false,(203779/500000)⟩]
theorem cutCheck5 : refineBox coordinateFactors box4 cutGroup5 = some box5 := by
  decide +kernel

def box6 : Box := [((127843/1000000),(225507/500000)), ((124947/1000000),(26273/62500)), ((586811/1000000),(852129/1000000)), ((90549/200000),(856593/1000000)), ((586811/1000000),(852129/1000000)), ((189567/250000),(872157/1000000)), ((3873/12500),(620797/1000000)), ((132281/1000000),(203779/500000)), ((42651/125000),(311669/500000)), ((23329/50000),(339239/500000)), ((176999/200000),1), ((227667/1000000),(31657/55000)), ((124947/1000000),(394459/1000000)), ((902021/1000000),1)]
def cutGroup6 : List Cut := [⟨15,8,false,(311669/500000)⟩, ⟨16,2,true,(586811/1000000)⟩, ⟨16,4,false,(852129/1000000)⟩, ⟨17,0,true,(127843/1000000)⟩, ⟨18,3,true,(90549/200000)⟩, ⟨19,5,false,(872157/1000000)⟩, ⟨20,12,true,(124947/1000000)⟩, ⟨21,1,true,(124947/1000000)⟩]
theorem cutCheck6 : refineBox coordinateFactors box5 cutGroup6 = some box6 := by
  decide +kernel

def box7 : Box := [((12789/100000),(223999/500000)), ((124947/1000000),(415501/1000000)), ((586811/1000000),(852129/1000000)), ((90549/200000),(852129/1000000)), ((587081/1000000),(852129/1000000)), ((30333/40000),(872157/1000000)), ((3873/12500),(620797/1000000)), ((132281/1000000),(203779/500000)), ((42651/125000),(311669/500000)), ((23329/50000),(339239/500000)), ((88579/100000),1), ((228889/1000000),(31657/55000)), ((124947/1000000),(394459/1000000)), ((902021/1000000),1)]
def cutGroup7 : List Cut := [⟨22,3,false,(852129/1000000)⟩, ⟨0,0,true,(12789/100000)⟩, ⟨1,11,true,(228889/1000000)⟩, ⟨2,0,false,(223999/500000)⟩, ⟨3,1,false,(415501/1000000)⟩, ⟨4,5,true,(30333/40000)⟩, ⟨4,10,true,(88579/100000)⟩, ⟨5,4,true,(587081/1000000)⟩]
theorem cutCheck7 : refineBox coordinateFactors box6 cutGroup7 = some box7 := by
  decide +kernel

def box8 : Box := [((12789/100000),(223999/500000)), ((124947/1000000),(415501/1000000)), ((586811/1000000),(42539/50000)), ((453967/1000000),(852129/1000000)), ((587081/1000000),(852129/1000000)), ((30333/40000),(87211/100000)), ((31011/100000),(615097/1000000)), ((17111/125000),(203779/500000)), ((42651/125000),(311669/500000)), ((23329/50000),(339239/500000)), ((88579/100000),1), ((228889/1000000),(31657/55000)), ((124947/1000000),(77999/200000)), ((9029/10000),1)]
def cutGroup8 : List Cut := [⟨5,12,false,(77999/200000)⟩, ⟨6,2,false,(42539/50000)⟩, ⟨6,3,true,(453967/1000000)⟩, ⟨7,5,false,(87211/100000)⟩, ⟨7,13,true,(9029/10000)⟩, ⟨9,6,false,(615097/1000000)⟩, ⟨10,6,true,(31011/100000)⟩, ⟨23,7,true,(17111/125000)⟩]
theorem cutCheck8 : refineBox coordinateFactors box7 cutGroup8 = some box8 := by
  decide +kernel

def box9 : Box := [((2002/15625),(223999/500000)), ((124947/1000000),(415501/1000000)), ((587081/1000000),(42539/50000)), ((453967/1000000),(852129/1000000)), ((587081/1000000),(42539/50000)), ((30333/40000),(87211/100000)), ((31011/100000),(615097/1000000)), ((17111/125000),(406907/1000000)), ((342747/1000000),(309153/500000)), ((472639/1000000),(169369/250000)), ((88579/100000),1), ((228889/1000000),(31657/55000)), ((124947/1000000),(77999/200000)), ((9029/10000),1)]
def cutGroup9 : List Cut := [⟨24,8,true,(342747/1000000)⟩, ⟨12,9,false,(169369/250000)⟩, ⟨13,9,true,(472639/1000000)⟩, ⟨14,7,false,(406907/1000000)⟩, ⟨15,8,false,(309153/500000)⟩, ⟨16,2,true,(587081/1000000)⟩, ⟨16,4,false,(42539/50000)⟩, ⟨17,0,true,(2002/15625)⟩]
theorem cutCheck9 : refineBox coordinateFactors box8 cutGroup9 = some box9 := by
  decide +kernel

def cutGroup10 : List Cut := [⟨18,3,true,(227057/500000)⟩, ⟨19,5,false,(13623/15625)⟩, ⟨20,12,true,(125043/1000000)⟩, ⟨21,1,true,(125043/1000000)⟩, ⟨22,3,false,(42539/50000)⟩]
theorem cutCheck10 : refineBox coordinateFactors box9 cutGroup10 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : MixedPlacement a h b c e f X) (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state84, e.Holds (areaVars W)) :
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
    (hAFQ : OrientHolds false (Bracket.eval W (0,5,7)))
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAEQ : OrientHolds true (Bracket.eval W (0,4,7)))
    (hAPR : OrientHolds true (Bracket.eval W (0,6,8)))
    (hBEP : OrientHolds true (Bracket.eval W (2,4,6)))
    (hBFP : OrientHolds false (Bracket.eval W (2,5,6)))
    (hCQS : OrientHolds true (Bracket.eval W (3,7,9)))
    (hHQR : OrientHolds true (Bracket.eval W (1,7,8))) : terminalBox.Holds (coords a h b c e f X) := by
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
  have hstate8 := replayWithCorners_sound hs hx hr hstate7 checked8
  have hkept9 := retain_endpoints hstate8 retainChecked9
  have hstate9 := replayWithCorners_sound hs hx hr hkept9 checked9
  have hstate10 := replayWithCorners_sound hs hx hr hstate9 checked10
  have hstate11 := replayWithCorners_sound hs hx hr hstate10 checked11
  have hkept12 := retain_endpoints hstate11 retainChecked12
  have hstate12 := replayWithCorners_sound hs hx hr hkept12 checked12
  have hstate13 := replayWithCorners_sound hs hx hr hstate12 checked13
  have hstate14 := replayWithCorners_sound hs hx hr hstate13 checked14
  have hstate15 := replayWithCorners_sound hs hx hr hstate14 checked15
  have hstate16 := replayWithCorners_sound hs hx hr hstate15 checked16
  have hkept17 := retain_endpoints hstate16 retainChecked17
  have hstate17 := replayWithCorners_sound hs hx hr hkept17 checked17
  have hstate18 := replayWithCorners_sound hs hx hr hstate17 checked18
  have hstate19 := replayWithCorners_sound hs hx hr hstate18 checked19
  have hkept20 := retain_endpoints hstate19 retainChecked20
  have hstate20 := replayWithCorners_sound hs hx hr hkept20 checked20
  have hstate21 := replayWithCorners_sound hs hx hr hstate20 checked21
  have hstate22 := replayWithCorners_sound hs hx hr hstate21 checked22
  have hstate23 := replayWithCorners_sound hs hx hr hstate22 checked23
  have hstate24 := replayWithCorners_sound hs hx hr hstate23 checked24
  have hstate25 := replayWithCorners_sound hs hx hr hstate24 checked25
  have hkept26 := retain_endpoints hstate25 retainChecked26
  have hstate26 := replayWithCorners_sound hs hx hr hkept26 checked26
  have hstate27 := replayWithCorners_sound hs hx hr hstate26 checked27
  have hstate28 := replayWithCorners_sound hs hx hr hstate27 checked28
  have hkept29 := retain_endpoints hstate28 retainChecked29
  have hstate29 := replayWithCorners_sound hs hx hr hkept29 checked29
  have hstate30 := replayWithCorners_sound hs hx hr hstate29 checked30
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
  have hstate60 := replayWithCorners_sound hs hx hr hstate59 checked60
  have hkept61 := retain_endpoints hstate60 retainChecked61
  have hstate61 := replayWithCorners_sound hs hx hr hkept61 checked61
  have hstate62 := replayWithCorners_sound hs hx hr hstate61 checked62
  have hstate63 := replayWithCorners_sound hs hx hr hstate62 checked63
  have hstate64 := replayWithCorners_sound hs hx hr hstate63 checked64
  have hkept65 := retain_endpoints hstate64 retainChecked65
  have hstate65 := replayWithCorners_sound hs hx hr hkept65 checked65
  have hstate66 := replayWithCorners_sound hs hx hr hstate65 checked66
  have hstate67 := replayWithCorners_sound hs hx hr hstate66 checked67
  have hstate68 := replayWithCorners_sound hs hx hr hstate67 checked68
  have hstate69 := replayWithCorners_sound hs hx hr hstate68 checked69
  have hkept70 := retain_endpoints hstate69 retainChecked70
  have hstate70 := replayWithCorners_sound hs hx hr hkept70 checked70
  have hstate71 := replayWithCorners_sound hs hx hr hstate70 checked71
  have hstate72 := replayWithCorners_sound hs hx hr hstate71 checked72
  have hstate73 := replayWithCorners_sound hs hx hr hstate72 checked73
  have hkept74 := retain_endpoints hstate73 retainChecked74
  have hstate74 := replayWithCorners_sound hs hx hr hkept74 checked74
  have hstate75 := replayWithCorners_sound hs hx hr hstate74 checked75
  have hstate76 := replayWithCorners_sound hs hx hr hstate75 checked76
  have hstate77 := replayWithCorners_sound hs hx hr hstate76 checked77
  have hkept78 := retain_endpoints hstate77 retainChecked78
  have hstate78 := replayWithCorners_sound hs hx hr hkept78 checked78
  have hstate79 := replayWithCorners_sound hs hx hr hstate78 checked79
  have hstate80 := replayWithCorners_sound hs hx hr hstate79 checked80
  have hkept81 := retain_endpoints hstate80 retainChecked81
  have hstate81 := replayWithCorners_sound hs hx hr hkept81 checked81
  have hstate82 := replayWithCorners_sound hs hx hr hstate81 checked82
  have hstate83 := replayWithCorners_sound hs hx hr hstate82 checked83
  have hkept84 := retain_endpoints hstate83 retainChecked84
  have hstate84 := replayWithCorners_sound hs hx hr hkept84 checked84
  exact coordinate_bounds p hbox hs hstate84


end Stage1

namespace Stage2

def facts : List SFact := [Bracket.fact (5,2,7) false, Bracket.fact (7,9,8) false, Bracket.fact (6,9,3) false, Bracket.fact (6,8,2) false, Bracket.fact (6,8,9) true, Bracket.fact (1,6,8) true, Bracket.fact (5,7,8) true, Bracket.fact (5,6,8) true, Bracket.fact (4,7,9) false, Bracket.fact (4,6,9) false, Bracket.fact (4,1,6) true, Bracket.fact (2,7,8) false, Bracket.fact (2,1,7) false, Bracket.fact (2,4,7) true, Bracket.fact (0,7,9) true, Bracket.fact (0,7,8) false, Bracket.fact (0,6,9) true, Bracket.fact (0,3,7) true, Bracket.fact (4,1,7) true, Bracket.fact (0,5,6) false, Bracket.fact (0,5,7) false, Bracket.fact (0,3,6) true, Bracket.fact (0,4,6) false, Bracket.fact (0,4,7) true, Bracket.fact (0,6,8) true, Bracket.fact (2,4,6) true, Bracket.fact (2,5,6) false, Bracket.fact (3,7,9) true, Bracket.fact (1,7,8) true] ++ base

theorem signs_hold (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 1 5)
    (hbox : Stage1.terminalBox.Holds (coords a h b c e f X))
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
    (hHQR : OrientHolds true (Bracket.eval W (1,7,8))) : AllHold (SFact.Holds W) facts := by
  have hP := p.lower_in_radial_octagon
  have hQ := p.upper_in_radial_octagon
  let tb0 := Bracket.fact (4,1,7) true :: Bracket.fact (0,5,6) false :: Bracket.fact (0,5,7) false :: Bracket.fact (0,3,6) true :: Bracket.fact (0,4,6) false :: Bracket.fact (0,4,7) true :: Bracket.fact (0,6,8) true :: Bracket.fact (2,4,6) true :: Bracket.fact (2,5,6) false :: Bracket.fact (3,7,9) true :: Bracket.fact (1,7,8) true :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) true hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) false hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,7) false hAFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,3,6) true hACP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,6) false hAEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,7) true hAEQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,8) true hAPR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,4,6) true hBEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,5,6) false hBFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,7,9) true hCQS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (1,7,8) true hHQR, base_holds p hc⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  have hf0 : SFact.Holds W (Bracket.fact (0,3,7) true) := by
    apply Bracket.fact_intro (0,3,7) true
    have hl := p.domain.abs_clearance (a := 0) (b := 3) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 3 7 false
            [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((-168016233427/1000000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 6 9 false
            [(-1,[6, 13]), (1,[0, 6]), (1,[7, 12]), (-1,[0, 12])] ((-26308425763/200000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 7 8 true
            [(1,[8, 11]), (-1,[0, 8]), (-1,[9, 10]), (1,[0, 10])] ((313824988921/5500000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 7 9 false
            [(-1,[8, 13]), (1,[0, 8]), (1,[9, 12]), (-1,[0, 12])] ((-3206737839/62500000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 4 7 false
            [(-1,[9]), (1,[1, 9]), (1,[3, 8]), (-1,[1, 3])] ((6119493617/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb5 := (Bracket.fact (2,4,7) true) :: tb4
  have ht5 : AllHold (SFact.Holds W) tb5 :=
    List.forall_mem_cons.mpr ⟨hf4,ht4⟩
  have hf5 : SFact.Holds W (Bracket.fact (2,1,7) false) := by
    apply Bracket.fact_intro (2,1,7) false
    have hl := p.domain.abs_clearance (a := 2) (b := 1) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 1 7 true
            [(-1,[1, 9]), (-1,[5, 8]), (1,[1, 5])] ((-132949801651/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb6 := (Bracket.fact (2,1,7) false) :: tb5
  have ht6 : AllHold (SFact.Holds W) tb6 :=
    List.forall_mem_cons.mpr ⟨hf5,ht5⟩
  have hf6 : SFact.Holds W (Bracket.fact (2,7,8) false) := by
    apply Bracket.fact_intro (2,7,8) false
    have hl := p.domain.abs_clearance (a := 2) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 7 8 true
            [(1,[8, 11]), (-1,[1, 11]), (-1,[9, 10]), (1,[1, 9])] ((-832100356463/11000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb7 := (Bracket.fact (2,7,8) false) :: tb6
  have ht7 : AllHold (SFact.Holds W) tb7 :=
    List.forall_mem_cons.mpr ⟨hf6,ht6⟩
  have hf7 : SFact.Holds W (Bracket.fact (4,1,6) true) := by
    apply Bracket.fact_intro (4,1,6) true
    have hl := p.domain.abs_clearance (a := 4) (b := 1) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 4 1 6 false
            [(1,[7]), (1,[5, 6]), (-1,[5]), (-1,[3, 6])] ((-164298726533/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb8 := (Bracket.fact (4,1,6) true) :: tb7
  have ht8 : AllHold (SFact.Holds W) tb8 :=
    List.forall_mem_cons.mpr ⟨hf7,ht7⟩
  have hf8 : SFact.Holds W (Bracket.fact (4,6,9) false) := by
    apply Bracket.fact_intro (4,6,9) false
    have hl := p.domain.abs_clearance (a := 4) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 4 6 9 true
            [(1,[6, 13]), (-1,[3, 6]), (-1,[13]), (-1,[7, 12]), (1,[7]), (1,[3, 12])] ((-201535583793/1000000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 4 7 9 true
            [(1,[8, 13]), (-1,[3, 8]), (-1,[13]), (-1,[9, 12]), (1,[9]), (1,[3, 12])] ((482664439/20000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 5 6 8 false
            [(-1,[6, 11]), (1,[6]), (1,[4, 11]), (1,[7, 10]), (-1,[4, 7]), (-1,[10])] ((-132871569903/1100000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 5 7 8 false
            [(-1,[8, 11]), (1,[8]), (1,[4, 11]), (1,[9, 10]), (-1,[4, 9]), (-1,[10])] ((-72262880541/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb12 := (Bracket.fact (5,7,8) true) :: tb11
  have ht12 : AllHold (SFact.Holds W) tb12 :=
    List.forall_mem_cons.mpr ⟨hf11,ht11⟩
  have hf12 : SFact.Holds W (Bracket.fact (1,6,8) true) := by
    apply Bracket.fact_intro (1,6,8) true
    have hl := p.domain.abs_clearance (a := 1) (b := 6) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 1 6 8 false
            [(-1,[6, 11]), (1,[5, 6]), (1,[7, 10]), (-1,[5, 10])] ((898246567/62500000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb13 := (Bracket.fact (1,6,8) true) :: tb12
  have ht13 : AllHold (SFact.Holds W) tb13 :=
    List.forall_mem_cons.mpr ⟨hf12,ht12⟩
  have hf13 : SFact.Holds W (Bracket.fact (6,8,9) true) := by
    apply Bracket.fact_intro (6,8,9) true
    have hl := p.domain.abs_clearance (a := 6) (b := 8) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 6 8 9 false
            [(-1,[10, 13]), (1,[7, 10]), (1,[6, 13]), (1,[11, 12]), (-1,[6, 11]), (-1,[7, 12])] ((-47023400177/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb14 := (Bracket.fact (6,8,9) true) :: tb13
  have ht14 : AllHold (SFact.Holds W) tb14 :=
    List.forall_mem_cons.mpr ⟨hf13,ht13⟩
  let tb17 := (Bracket.fact (7,9,8) false) :: (Bracket.fact (6,9,3) false) :: (Bracket.fact (6,8,2) false) :: tb14
  have ht17 : AllHold (SFact.Holds W) tb17 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨1, .central false, .hull 2, .hull 3, false, false⟩, ⟨2, .central false, .hull 4, .hull 5, false, false⟩, ⟨3, .central true, .hull 3, .hull 4, false, false⟩]) ht14 (by rfl)
  have hf17 : SFact.Holds W (Bracket.fact (5,2,7) false) := by
    apply Bracket.fact_intro (5,2,7) false
    change sarea (W 5) (W 2) (W 7) < 0
    by_contra! hn
    have hne := p.actual_noncollinear 5 2 7 (by decide) (by decide) (by decide)
    have hp : OrientHolds true (Bracket.eval W (5,2,7)) :=
      lt_of_le_of_ne hn hne.symm
    let ts := (Bracket.fact (5,2,7) true) :: tb17
    have hts : AllHold (SFact.Holds W) ts :=
      List.forall_mem_cons.mpr ⟨Bracket.fact_intro (5,2,7) true hp,ht17⟩
    have hl := p.domain.triangle_checked (t := (2,4,5)) (sg := true) (ps := [6, 7]) hts (by decide +kernel)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 4 5 true
          [(1,[]), (-1,[1]), (-1,[3, 4]), (1,[1, 3])] ((166284768917/250000000000))
          (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
          (by decide +kernel) (by decide +kernel) hbox
    norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,sgArea,quadArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hl hu
    nlinarith only [hl,hu]
  let tb18 := (Bracket.fact (5,2,7) false) :: tb17
  have ht18 : AllHold (SFact.Holds W) tb18 :=
    List.forall_mem_cons.mpr ⟨hf17,ht17⟩
  exact ht18

def seeds : List Endpoint := [⟨789, false, (4059227288847/11000000000000)⟩, ⟨389, false, (18668640983/27500000000)⟩, ⟨138, false, (69/100)⟩, ⟨359, false, (725737/1000000)⟩, ⟨358, false, (412919/1000000)⟩, ⟨135, false, (42539/50000)⟩, ⟨349, false, (20150292241/25000000000)⟩, ⟨345, false, (412919/1000000)⟩, ⟨289, false, (874957/1000000)⟩, ⟨128, false, (1147881606843/1375000000000)⟩, ⟨259, false, (725737/1000000)⟩, ⟨125, false, (6211004471/7812500000)⟩, ⟨249, false, (874957/1000000)⟩, ⟨247, false, (123474983569/250000000000)⟩, ⟨124, false, (217308648261/250000000000)⟩, ⟨245, false, (166284768917/250000000000)⟩, ⟨237, false, (122917349953/250000000000)⟩, ⟨123, false, (9886715151/15625000000)⟩, ⟨235, false, (725737/1000000)⟩, ⟨15, false, (494345719/781250000)⟩, ⟨14, false, (11621/15625)⟩, ⟨45, false, (340245906567/500000000000)⟩, ⟨38, false, (153049534229/275000000000)⟩, ⟨37, false, (34162287663/62500000000)⟩, ⟨13, false, (494345719/781250000)⟩, ⟨35, false, (42539/50000)⟩, ⟨28, false, (2755550622211/5500000000000)⟩, ⟨25, false, (305252560721/500000000000)⟩, ⟨24, false, (307677161891/500000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨568, true, (132871569903/1100000000000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (35930104669/125000000000)⟩, ⟨157, true, (65149146497/500000000000)⟩, ⟨478, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨456, true, (772937217/6250000000)⟩, ⟨145, true, (35127678113/250000000000)⟩, ⟨389, true, (279/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨138, true, (279/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (587081/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (24975418271/50000000000)⟩, ⟨345, true, (7461/50000)⟩, ⟨289, true, (347/500)⟩, ⟨278, true, (279/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨129, true, (1129013247/10000000000)⟩, ⟨128, true, (347/500)⟩, ⟨259, true, (279/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨125, true, (9508359327/20000000000)⟩, ⟨249, true, (347/500)⟩, ⟨248, true, (93/1000)⟩, ⟨247, true, (279/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨239, true, (279/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (279/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨235, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (9623550597/100000000000)⟩, ⟨58, true, (209226649911/550000000000)⟩, ⟨57, true, (93/1000)⟩, ⟨56, true, (279/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨14, true, (310327/1000000)⟩, ⟨39, true, (5048177109/15625000000)⟩, ⟨38, true, (279/1000)⟩, ⟨37, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (279/1000)⟩]
theorem seeds_hold (p : MixedPlacement a h b c e f X) (hbox : Stage1.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (7,8,9) true (4059227288847/11000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 7 8 9 true
              [(1,[10, 13]), (-1,[9, 10]), (-1,[8, 13]), (-1,[11, 12]), (1,[8, 11]), (1,[9, 12])] ((4059227288847/11000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,8,9) true (18668640983/27500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 3 8 9 true
              [(1,[10, 13]), (-1,[2, 13]), (-1,[11, 12]), (1,[2, 11])] ((18668640983/27500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,1,8) false (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.2.2.2.2.2.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cap_seed hs (3,5,9) true (725737/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 3 5 9 true
              [(1,[4, 13]), (-1,[2, 13]), (-1,[12]), (1,[2])] ((725737/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,8) false (412919/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 3 5 8 false
              [(-1,[4, 11]), (1,[2, 11]), (1,[10]), (-1,[2])] ((412919/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,1) true (42539/50000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 3 5 1 true
              [(1,[4, 5]), (-1,[2, 5]), (1,[2])] ((42539/50000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,9) true (20150292241/25000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 3 4 9 true
              [(1,[13]), (-1,[2, 13]), (-1,[3, 12]), (1,[2, 3])] ((20150292241/25000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,5) true (412919/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 3 4 5 true
              [(1,[]), (-1,[2]), (-1,[3, 4]), (1,[2, 3])] ((412919/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,8,9) true (874957/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 8 9 true
              [(1,[10, 13]), (-1,[1, 13]), (-1,[11, 12]), (1,[1, 11])] ((874957/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,1,8) false (1147881606843/1375000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 1 8 false
              [(1,[1, 11]), (1,[5, 10]), (-1,[1, 5])] ((1147881606843/1375000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,9) true (725737/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 5 9 true
              [(1,[4, 13]), (-1,[1, 13]), (-1,[12]), (1,[1])] ((725737/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,1) true (6211004471/7812500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 5 1 true
              [(1,[4, 5]), (-1,[1, 5]), (1,[1])] ((6211004471/7812500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,9) true (874957/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 4 9 true
              [(1,[13]), (-1,[1, 13]), (-1,[3, 12]), (1,[1, 3])] ((874957/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,7) true (123474983569/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 4 7 true
              [(1,[9]), (-1,[1, 9]), (-1,[3, 8]), (1,[1, 3])] ((123474983569/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,1) true (217308648261/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 4 1 true
              [(1,[5]), (-1,[1, 5]), (1,[1, 3])] ((217308648261/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,5) true (166284768917/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 4 5 true
              [(1,[]), (-1,[1]), (-1,[3, 4]), (1,[1, 3])] ((166284768917/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,7) true (122917349953/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 3 7 true
              [(1,[2, 9]), (-1,[1, 9])] ((122917349953/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,1) true (9886715151/15625000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 3 1 true
              [(1,[2, 5]), (-1,[1, 5])] ((9886715151/15625000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,5) true (725737/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 3 5 true
              [(1,[2]), (-1,[1])] ((725737/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,1) true (494345719/781250000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 5 1 true
              [(1,[4, 5]), (-1,[0, 4])] ((494345719/781250000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,1) true (11621/15625) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 4 1 true
              [(1,[5]), (-1,[0])] ((11621/15625))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,5) true (340245906567/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 4 5 true
              [(1,[]), (-1,[0]), (-1,[3, 4]), (1,[0, 4])] ((340245906567/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,8) true (153049534229/275000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 3 8 true
              [(1,[2, 11]), (-1,[0, 2]), (1,[0, 10])] ((153049534229/275000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,7) true (34162287663/62500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 3 7 true
              [(1,[2, 9]), (-1,[0, 2]), (1,[0, 8])] ((34162287663/62500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,1) true (494345719/781250000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 3 1 true
              [(1,[2, 5]), (-1,[0, 2])] ((494345719/781250000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,5) true (42539/50000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 3 5 true
              [(1,[2]), (-1,[0, 2]), (1,[0, 4])] ((42539/50000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,8) true (2755550622211/5500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 2 8 true
              [(1,[1, 11]), (-1,[0, 1]), (1,[0, 10])] ((2755550622211/5500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,5) true (305252560721/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 2 5 true
              [(1,[1]), (-1,[0, 1]), (1,[0, 4])] ((305252560721/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,4) true (307677161891/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 2 4 true
              [(1,[1, 3]), (-1,[0, 1]), (1,[0])] ((307677161891/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cost_seed p.domain hs (6,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (5,6,8) true (132871569903/1100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 5 6 8 false
              [(-1,[6, 11]), (1,[6]), (1,[4, 11]), (1,[7, 10]), (-1,[4, 7]), (-1,[10])] ((-132871569903/1100000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (5,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (5,1,8) true (35930104669/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 5 1 8 false
              [(1,[4, 11]), (1,[5, 10]), (-1,[4, 5]), (-1,[10])] ((-35930104669/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (5,1,7) true (65149146497/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 5 1 7 false
              [(1,[4, 9]), (1,[5, 8]), (-1,[4, 5]), (-1,[8])] ((-65149146497/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (4,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (4,5,6) true (772937217/6250000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 4 5 6 false
              [(-1,[4, 7]), (1,[3, 4]), (1,[7]), (1,[6]), (-1,[]), (-1,[3, 6])] ((-772937217/6250000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (4,5,1) true (35127678113/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 4 5 1 false
              [(-1,[4, 5]), (1,[3, 4]), (1,[5]), (-1,[])] ((-35127678113/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,8,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,5,1) true (587081/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 3 5 1 false
              [(-1,[4, 5]), (1,[2, 5]), (-1,[2])] ((-587081/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,4,1) true (24975418271/50000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 3 4 1 false
              [(-1,[5]), (1,[2, 5]), (-1,[2, 3])] ((-24975418271/50000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,4,5) true (7461/50000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 3 4 5 false
              [(-1,[]), (1,[2]), (1,[3, 4]), (-1,[2, 3])] ((-7461/50000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,8,9) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,7,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,1,9) false (1129013247/10000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 1 9 true
              [(-1,[1, 13]), (-1,[5, 12]), (1,[1, 5])] ((-1129013247/10000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,1,8) false [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,5,1) true (9508359327/20000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 5 1 false
              [(-1,[4, 5]), (1,[1, 5]), (-1,[1])] ((-9508359327/20000000000))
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
    cost_seed p.domain hs (2,3,5) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,1,6) false (9623550597/100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 1 6 true
              [(-1,[5, 6]), (1,[0, 6])] ((-9623550597/100000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,5,8) false (209226649911/550000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 5 8 true
              [(1,[4, 11]), (-1,[0, 4]), (-1,[10]), (1,[0, 10])] ((-209226649911/550000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,6) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,4,1) true (310327/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 4 1 false
              [(-1,[5]), (1,[0])] ((-310327/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,3,9) true (5048177109/15625000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 3 9 false
              [(-1,[2, 13]), (1,[0, 2]), (-1,[0, 12])] ((-5048177109/15625000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,3,8) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,5) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def rel : Relation := Relation.fan (0,3,1) 6
def clause : Clause := [[(1,[13]), (-1,[36]), (-1,[136]), (-1,[16])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C0

namespace C1
def rel : Relation := Relation.fan (2,4,5) 6
def clause : Clause := [[(1,[245]), (-1,[246]), (-1,[456]), (-1,[256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.fan (2,5,8) 6
def clause : Clause := [[(1,[258]), (-1,[256]), (-1,[568]), (-1,[268])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.plucker ⟨2,3,4,1,8⟩
def clause : Clause := [[(1,[234, 128]), (-1,[123, 248]), (-1,[238, 124])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨2,4,5,1,6⟩
def clause : Clause := [[(1,[245, 126]), (-1,[124, 256]), (-1,[246, 125])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨3,0,5,1,6⟩
def clause : Clause := [[(-1,[35, 136]), (1,[13, 356]), (-1,[36, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨4,2,3,5,8⟩
def clause : Clause := [[(-1,[234, 458]), (-1,[245, 348]), (1,[248, 345])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨4,2,3,1,7⟩
def clause : Clause := [[(-1,[234, 147]), (1,[124, 347]), (-1,[247, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨4,2,5,8,9⟩
def clause : Clause := [[(1,[245, 489]), (-1,[248, 459]), (-1,[249, 458])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨4,3,5,1,8⟩
def clause : Clause := [[(1,[345, 148]), (-1,[134, 458]), (-1,[348, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨1,0,3,5,9⟩
def clause : Clause := [[(-1,[13, 159]), (1,[15, 139]), (-1,[19, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.plucker ⟨1,2,5,8,9⟩
def clause : Clause := [[(1,[125, 189]), (-1,[128, 159]), (-1,[129, 158])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.plucker ⟨8,0,3,4,5⟩
def clause : Clause := [[(-1,[38, 458]), (1,[48, 358]), (-1,[58, 348])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.plucker ⟨8,2,3,4,1⟩
def clause : Clause := [[(-1,[238, 148]), (1,[248, 138]), (-1,[128, 348])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.plucker ⟨8,2,1,7,9⟩
def clause : Clause := [[(1,[128, 789]), (-1,[278, 189]), (-1,[289, 178])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.plucker ⟨9,2,3,7,8⟩
def clause : Clause := [[(-1,[239, 789]), (1,[279, 389]), (-1,[289, 379])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.plucker ⟨9,2,4,5,1⟩
def clause : Clause := [[(-1,[249, 159]), (1,[259, 149]), (-1,[129, 459])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.six 0 6 3 4 5 8
def clause : Clause := [[(-1,[345, 68]), (-1,[458, 36]), (1,[358, 46]), (-1,[348, 56])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.six 2 4 3 1 7 9
def clause : Clause := [[(1,[137, 249]), (-1,[179, 234]), (-1,[379, 124]), (-1,[139, 247])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.six 2 4 1 7 8 9
def clause : Clause := [[(-1,[178, 249]), (1,[789, 124]), (-1,[189, 247]), (-1,[179, 248])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.six 2 5 0 3 1 6
def clause : Clause := [[(-1,[13, 256]), (-1,[136, 25]), (1,[16, 235]), (-1,[36, 125])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.six 2 5 3 7 8 9
def clause : Clause := [[(1,[378, 259]), (-1,[789, 235]), (-1,[389, 257]), (-1,[379, 258])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.six 2 9 4 1 7 8
def clause : Clause := [[(1,[147, 289]), (-1,[178, 249]), (-1,[478, 129]), (-1,[148, 279])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.six 3 1 2 4 5 6
def clause : Clause := [[(-1,[245, 136]), (1,[456, 123]), (-1,[256, 134]), (-1,[246, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.six 3 1 2 4 6 7
def clause : Clause := [[(-1,[246, 137]), (1,[467, 123]), (-1,[267, 134]), (-1,[247, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.six 3 1 2 6 7 8
def clause : Clause := [[(-1,[267, 138]), (1,[678, 123]), (-1,[278, 136]), (-1,[268, 137])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.six 3 6 2 1 8 9
def clause : Clause := [[(1,[128, 369]), (-1,[189, 236]), (-1,[289, 136]), (-1,[129, 368])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.six 3 7 2 4 1 9
def clause : Clause := [[(-1,[124, 379]), (-1,[149, 237]), (-1,[129, 347]), (1,[249, 137])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.six 3 9 0 2 5 7
def clause : Clause := [[(-1,[25, 379]), (-1,[257, 39]), (-1,[57, 239]), (1,[27, 359])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.six 3 9 2 1 7 8
def clause : Clause := [[(1,[127, 389]), (-1,[178, 239]), (-1,[278, 139]), (-1,[128, 379])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.six 1 8 2 3 5 7
def clause : Clause := [[(-1,[235, 178]), (1,[357, 128]), (-1,[257, 138]), (-1,[237, 158])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.six 1 8 2 3 7 9
def clause : Clause := [[(-1,[237, 189]), (-1,[379, 128]), (1,[279, 138]), (-1,[239, 178])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.six 1 8 2 4 7 9
def clause : Clause := [[(-1,[247, 189]), (1,[479, 128]), (-1,[279, 148]), (-1,[249, 178])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.six 1 8 2 5 7 9
def clause : Clause := [[(-1,[257, 189]), (1,[579, 128]), (-1,[279, 158]), (-1,[259, 178])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.six 6 7 2 4 1 9
def clause : Clause := [[(-1,[124, 679]), (-1,[149, 267]), (-1,[129, 467]), (1,[249, 167])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.affine (0,2,4,6)
def clause : Clause := [[(1,[24]), (-1,[46]), (-1,[26]), (-1,[246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.affine (0,3,1,6)
def clause : Clause := [[(1,[13]), (-1,[16]), (-1,[36]), (-1,[136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.affine (2,3,5,6)
def clause : Clause := [[(1,[235]), (-1,[256]), (-1,[236]), (-1,[356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C37

namespace C38
def rel : Relation := Relation.affine (2,3,1,6)
def clause : Clause := [[(1,[123]), (-1,[126]), (-1,[236]), (-1,[136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C38

namespace C39
def rel : Relation := Relation.affine (2,4,5,6)
def clause : Clause := [[(1,[245]), (-1,[256]), (-1,[246]), (-1,[456])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C39

namespace C40
def rel : Relation := Relation.affine (2,4,6,7)
def clause : Clause := [[(-1,[246]), (-1,[267]), (1,[247]), (-1,[467])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C40

namespace C41
def rel : Relation := Relation.affine (2,4,7,9)
def clause : Clause := [[(-1,[247]), (-1,[279]), (1,[249]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C41

namespace C42
def rel : Relation := Relation.affine (2,5,7,9)
def clause : Clause := [[(-1,[257]), (-1,[279]), (1,[259]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C42

namespace C43
def rel : Relation := Relation.affine (2,6,7,8)
def clause : Clause := [[(-1,[267]), (1,[278]), (-1,[268]), (-1,[678])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C43

namespace C44
def rel : Relation := Relation.affine (3,5,7,9)
def clause : Clause := [[(-1,[357]), (-1,[379]), (1,[359]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C44

namespace C45
def rel : Relation := Relation.affine (3,1,7,8)
def clause : Clause := [[(-1,[137]), (-1,[378]), (1,[138]), (-1,[178])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C45

namespace C46
def rel : Relation := Relation.affine (4,1,6,7)
def clause : Clause := [[(1,[146]), (-1,[467]), (-1,[147]), (-1,[167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C46

namespace C47
def rel : Relation := Relation.affine (4,6,7,9)
def clause : Clause := [[(-1,[467]), (-1,[479]), (1,[469]), (-1,[679])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C47

namespace C48
def rel : Relation := Relation.affine (5,1,6,7)
def clause : Clause := [[(1,[156]), (-1,[567]), (-1,[157]), (-1,[167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C48

namespace C49
def rel : Relation := Relation.affine (1,6,7,8)
def clause : Clause := [[(-1,[167]), (-1,[178]), (1,[168]), (-1,[678])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C49

namespace C50
def rel : Relation := Relation.supportPent (0,7,4,8,3) false
def clause : Clause := [(rel.index facts true).getD []]
end C50

namespace C51
def rel : Relation := Relation.supportPent (0,1,9,7,3) false
def clause : Clause := [(rel.index facts true).getD []]
end C51

namespace C52
def rel : Relation := Relation.supportPent (2,3,8,4,7) true
def clause : Clause := [(rel.index facts true).getD []]
end C52

namespace C53
def rel : Relation := Relation.supportPent (9,5,4,8,3) false
def clause : Clause := [(rel.index facts true).getD []]
end C53

namespace C54
def terms : SignedPoly := earSupportTerms (0,5,4,8,3) false (20164/15625)
def clause : Clause := [(terms.index facts).getD []]
end C54

namespace C55
def terms : SignedPoly := [((-10137/20000),[]), (1,[(4,1,2)]), (-1,[(1,6,7)]), (-1,[(2,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C55

namespace C56
def terms : SignedPoly := [((-10137/20000),[]), (1,[(4,9,2)]), (-1,[(9,6,7)]), (-1,[(2,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C56

namespace C57
def terms : SignedPoly := [((-10137/20000),[]), (1,[(8,1,2)]), (-1,[(1,6,7)]), (-1,[(2,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C57

namespace C58
def rel : Relation := Relation.fan (0,2,8) 6
def clause : Clause := [[(1,[28]), (-1,[26]), (-1,[268]), (-1,[68])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C58

namespace C59
def rel : Relation := Relation.fan (0,3,8) 6
def clause : Clause := [[(1,[38]), (-1,[36]), (-1,[368]), (-1,[68])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C59

namespace C60
def rel : Relation := Relation.fan (0,1,8) 7
def clause : Clause := [[(1,[18]), (-1,[17]), (-1,[178]), (-1,[78])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C60

namespace C61
def rel : Relation := Relation.fan (2,3,9) 6
def clause : Clause := [[(1,[239]), (-1,[236]), (-1,[369]), (-1,[269])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C61

namespace C62
def rel : Relation := Relation.fan (2,4,7) 6
def clause : Clause := [[(1,[247]), (-1,[246]), (-1,[467]), (-1,[267])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C62

namespace C63
def rel : Relation := Relation.fan (2,1,8) 7
def clause : Clause := [[(1,[128]), (-1,[127]), (-1,[178]), (-1,[278])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C63

namespace C64
def rel : Relation := Relation.fan (2,7,8) 6
def clause : Clause := [[(1,[278]), (-1,[267]), (-1,[678]), (-1,[268])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C64

namespace C65
def rel : Relation := Relation.fan (3,4,9) 7
def clause : Clause := [[(1,[349]), (-1,[347]), (-1,[479]), (-1,[379])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C65

namespace C66
def rel : Relation := Relation.fan (3,1,8) 7
def clause : Clause := [[(1,[138]), (-1,[137]), (-1,[178]), (-1,[378])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C66

namespace C67
def rel : Relation := Relation.fan (5,6,9) 7
def clause : Clause := [[(1,[569]), (-1,[567]), (-1,[679]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C67

namespace C68
def rel : Relation := Relation.plucker ⟨2,4,1,6,7⟩
def clause : Clause := [[(-1,[124, 267]), (-1,[246, 127]), (1,[247, 126])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C68

namespace C69
def rel : Relation := Relation.plucker ⟨2,4,1,6,8⟩
def clause : Clause := [[(1,[124, 268]), (-1,[246, 128]), (-1,[248, 126])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C69

namespace C70
def rel : Relation := Relation.plucker ⟨4,3,5,8,9⟩
def clause : Clause := [[(1,[345, 489]), (-1,[348, 459]), (-1,[349, 458])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C70

namespace C71
def rel : Relation := Relation.plucker ⟨1,2,4,7,8⟩
def clause : Clause := [[(-1,[124, 178]), (-1,[127, 148]), (1,[128, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C71

namespace C72
def rel : Relation := Relation.plucker ⟨8,3,4,5,1⟩
def clause : Clause := [[(-1,[348, 158]), (1,[358, 148]), (-1,[138, 458])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C72

namespace C73
def rel : Relation := Relation.six 2 1 0 4 7 8
def clause : Clause := [[(-1,[47, 128]), (-1,[478, 12]), (1,[78, 124]), (-1,[48, 127])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C73

namespace C74
def rel : Relation := Relation.six 3 8 2 4 1 7
def clause : Clause := [[(1,[124, 378]), (-1,[147, 238]), (-1,[127, 348]), (-1,[247, 138])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C74

namespace C75
def rel : Relation := Relation.six 1 7 2 4 8 9
def clause : Clause := [[(-1,[248, 179]), (-1,[489, 127]), (1,[289, 147]), (-1,[249, 178])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C75

namespace C76
def rel : Relation := Relation.six 1 8 2 3 4 7
def clause : Clause := [[(-1,[234, 178]), (1,[347, 128]), (-1,[247, 138]), (-1,[237, 148])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C76

namespace C77
def rel : Relation := Relation.six 1 8 5 6 7 9
def clause : Clause := [[(-1,[567, 189]), (-1,[679, 158]), (1,[579, 168]), (-1,[569, 178])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C77

namespace C78
def rel : Relation := Relation.six 6 7 0 2 1 8
def clause : Clause := [[(-1,[12, 678]), (1,[128, 67]), (-1,[18, 267]), (-1,[28, 167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C78

namespace C79
def rel : Relation := Relation.affine (0,3,6,7)
def clause : Clause := [[(-1,[36]), (-1,[67]), (1,[37]), (-1,[367])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C79

namespace C80
def rel : Relation := Relation.affine (0,1,7,8)
def clause : Clause := [[(-1,[17]), (-1,[78]), (1,[18]), (-1,[178])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C80

namespace C81
def rel : Relation := Relation.affine (5,6,7,9)
def clause : Clause := [[(-1,[567]), (-1,[579]), (1,[569]), (-1,[679])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C81

namespace C82
def rel : Relation := Relation.supportPent (9,5,4,8,6) false
def clause : Clause := [(rel.index facts true).getD []]
end C82

namespace C83
def terms : SignedPoly := [((-10137/20000),[]), (1,[(8,9,2)]), (-1,[(9,6,7)]), (-1,[(2,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C83

namespace C84
def rel : Relation := Relation.plucker ⟨2,1,6,7,8⟩
def clause : Clause := [[(1,[126, 278]), (-1,[127, 268]), (-1,[128, 267])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C84

namespace C85
def rel : Relation := Relation.plucker ⟨2,6,7,8,9⟩
def clause : Clause := [[(-1,[267, 289]), (-1,[268, 279]), (1,[269, 278])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C85

namespace C86
def rel : Relation := Relation.plucker ⟨1,2,4,5,9⟩
def clause : Clause := [[(-1,[124, 159]), (1,[125, 149]), (-1,[129, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C86

namespace C87
def rel : Relation := Relation.six 2 4 5 1 7 8
def clause : Clause := [[(-1,[157, 248]), (-1,[178, 245]), (1,[578, 124]), (-1,[158, 247])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C87

namespace C88
def rel : Relation := Relation.six 3 7 2 1 8 9
def clause : Clause := [[(-1,[128, 379]), (-1,[189, 237]), (1,[289, 137]), (-1,[129, 378])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C88

namespace C89
def rel : Relation := Relation.six 1 8 2 6 7 9
def clause : Clause := [[(-1,[267, 189]), (-1,[679, 128]), (1,[279, 168]), (-1,[269, 178])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C89

namespace C90
def rel : Relation := Relation.six 6 9 5 1 7 8
def clause : Clause := [[(1,[157, 689]), (-1,[178, 569]), (-1,[578, 169]), (-1,[158, 679])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C90

namespace C91
def rel : Relation := Relation.affine (0,5,6,7)
def clause : Clause := [[(1,[56]), (-1,[67]), (-1,[57]), (-1,[567])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C91

namespace C92
def rel : Relation := Relation.affine (0,5,7,8)
def clause : Clause := [[(-1,[57]), (-1,[78]), (1,[58]), (-1,[578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C92

namespace C93
def rel : Relation := Relation.affine (2,4,6,9)
def clause : Clause := [[(-1,[246]), (-1,[269]), (1,[249]), (-1,[469])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C93

namespace C94
def rel : Relation := Relation.fan (2,4,9) 7
def clause : Clause := [[(1,[249]), (-1,[247]), (-1,[479]), (-1,[279])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C94

namespace C95
def rel : Relation := Relation.fan (3,4,1) 7
def clause : Clause := [[(1,[134]), (-1,[347]), (-1,[147]), (-1,[137])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C95

namespace C96
def rel : Relation := Relation.plucker ⟨2,4,6,7,9⟩
def clause : Clause := [[(-1,[246, 279]), (1,[247, 269]), (-1,[249, 267])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C96

namespace C97
def rel : Relation := Relation.plucker ⟨7,2,4,6,9⟩
def clause : Clause := [[(-1,[247, 679]), (-1,[267, 479]), (1,[279, 467])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C97

namespace C98
def rel : Relation := Relation.six 2 1 0 4 6 8
def clause : Clause := [[(1,[46, 128]), (-1,[468, 12]), (-1,[68, 124]), (-1,[48, 126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C98

namespace C99
def rel : Relation := Relation.fan (0,4,1) 7
def clause : Clause := [[(1,[14]), (-1,[47]), (-1,[147]), (-1,[17])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C99

namespace C100
def rel : Relation := Relation.six 2 4 3 1 6 9
def clause : Clause := [[(-1,[136, 249]), (-1,[169, 234]), (1,[369, 124]), (-1,[139, 246])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C100

namespace C101
def rel : Relation := Relation.six 6 7 0 2 4 1
def clause : Clause := [[(-1,[24, 167]), (1,[124, 67]), (-1,[14, 267]), (-1,[12, 467])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C101

namespace C102
def rel : Relation := Relation.affine (0,2,6,8)
def clause : Clause := [[(-1,[26]), (-1,[68]), (1,[28]), (-1,[268])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C102

namespace C103
def rel : Relation := Relation.fan (2,4,1) 7
def clause : Clause := [[(1,[124]), (-1,[247]), (-1,[147]), (-1,[127])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C103

namespace C104
def rel : Relation := Relation.fan (3,8,9) 7
def clause : Clause := [[(1,[389]), (-1,[378]), (-1,[789]), (-1,[379])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C104

namespace C105
def rel : Relation := Relation.fan (5,1,6) 7
def clause : Clause := [[(1,[156]), (-1,[157]), (-1,[167]), (-1,[567])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C105

namespace C106
def rel : Relation := Relation.fan (1,6,8) 7
def clause : Clause := [[(1,[168]), (-1,[167]), (-1,[678]), (-1,[178])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C106

namespace C107
def rel : Relation := Relation.plucker ⟨2,0,4,6,7⟩
def clause : Clause := [[(-1,[24, 267]), (1,[26, 247]), (-1,[27, 246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C107

namespace C108
def rel : Relation := Relation.plucker ⟨7,2,6,8,9⟩
def clause : Clause := [[(-1,[267, 789]), (-1,[278, 679]), (1,[279, 678])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C108

namespace C109
def rel : Relation := Relation.plucker ⟨8,3,4,5,9⟩
def clause : Clause := [[(-1,[348, 589]), (1,[358, 489]), (-1,[389, 458])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C109

namespace C110
def rel : Relation := Relation.plucker ⟨9,2,3,1,7⟩
def clause : Clause := [[(-1,[239, 179]), (-1,[129, 379]), (1,[279, 139])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C110

namespace C111
def rel : Relation := Relation.six 2 4 5 1 6 8
def clause : Clause := [[(-1,[156, 248]), (-1,[168, 245]), (1,[568, 124]), (-1,[158, 246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C111

namespace C112
def rel : Relation := Relation.fan (0,2,4) 6
def clause : Clause := [[(1,[24]), (-1,[26]), (-1,[246]), (-1,[46])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C112

namespace C113
def rel : Relation := Relation.fan (2,5,9) 7
def clause : Clause := [[(1,[259]), (-1,[257]), (-1,[579]), (-1,[279])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C113

namespace C114
def rel : Relation := Relation.plucker ⟨7,2,1,8,9⟩
def clause : Clause := [[(1,[127, 789]), (-1,[278, 179]), (-1,[279, 178])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C114

namespace C115
def rel : Relation := Relation.six 1 7 2 5 8 9
def clause : Clause := [[(-1,[258, 179]), (-1,[589, 127]), (1,[289, 157]), (-1,[259, 178])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C115

namespace C116
def rel : Relation := Relation.six 1 7 3 4 5 8
def clause : Clause := [[(-1,[345, 178]), (-1,[458, 137]), (1,[358, 147]), (-1,[348, 157])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C116

namespace C117
def rel : Relation := Relation.affine (0,4,1,7)
def clause : Clause := [[(1,[14]), (-1,[17]), (-1,[47]), (-1,[147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C117

namespace C118
def rel : Relation := Relation.affine (2,4,1,7)
def clause : Clause := [[(1,[124]), (-1,[127]), (-1,[247]), (-1,[147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C118

namespace C119
def rel : Relation := Relation.fan (4,6,9) 7
def clause : Clause := [[(1,[469]), (-1,[467]), (-1,[679]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C119

namespace C120
def rel : Relation := Relation.plucker ⟨4,2,5,1,9⟩
def clause : Clause := [[(-1,[245, 149]), (-1,[124, 459]), (1,[249, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C120

namespace C121
def rel : Relation := Relation.plucker ⟨6,2,4,7,9⟩
def clause : Clause := [[(-1,[246, 679]), (-1,[267, 469]), (1,[269, 467])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C121

namespace C122
def rel : Relation := Relation.plucker ⟨7,2,3,1,9⟩
def clause : Clause := [[(-1,[237, 179]), (-1,[127, 379]), (1,[279, 137])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C122

namespace C123
def rel : Relation := Relation.six 2 6 3 4 5 8
def clause : Clause := [[(1,[345, 268]), (-1,[458, 236]), (-1,[358, 246]), (-1,[348, 256])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C123

namespace C124
def rel : Relation := Relation.six 6 9 2 4 1 7
def clause : Clause := [[(-1,[124, 679]), (-1,[147, 269]), (1,[127, 469]), (-1,[247, 169])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C124

namespace C125
def rel : Relation := Relation.six 7 9 2 4 5 6
def clause : Clause := [[(-1,[245, 679]), (1,[456, 279]), (-1,[256, 479]), (-1,[246, 579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C125

namespace C126
def rel : Relation := Relation.affine (2,1,7,8)
def clause : Clause := [[(-1,[127]), (-1,[278]), (1,[128]), (-1,[178])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C126

namespace C127
def rel : Relation := Relation.affine (2,7,8,9)
def clause : Clause := [[(-1,[278]), (1,[289]), (-1,[279]), (-1,[789])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C127

namespace C128
def terms : SignedPoly := [(1,[]),(-1,[(1,3,5)]),(-1,[(3,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C128

namespace C129
def rel : Relation := Relation.fan (4,1,6) 7
def clause : Clause := [[(1,[146]), (-1,[147]), (-1,[167]), (-1,[467])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C129

namespace C130
def rel : Relation := Relation.plucker ⟨2,3,4,7,8⟩
def clause : Clause := [[(1,[234, 278]), (-1,[237, 248]), (-1,[238, 247])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C130

namespace C131
def rel : Relation := Relation.plucker ⟨1,0,2,4,9⟩
def clause : Clause := [[(-1,[12, 149]), (1,[14, 129]), (-1,[19, 124])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C131

namespace C132
def rel : Relation := Relation.plucker ⟨6,2,4,1,7⟩
def clause : Clause := [[(-1,[246, 167]), (1,[126, 467]), (-1,[267, 146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C132

namespace C133
def rel : Relation := Relation.plucker ⟨7,2,4,1,9⟩
def clause : Clause := [[(-1,[247, 179]), (1,[127, 479]), (-1,[279, 147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C133

namespace C134
def rel : Relation := Relation.plucker ⟨7,4,1,6,8⟩
def clause : Clause := [[(1,[147, 678]), (-1,[467, 178]), (-1,[478, 167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C134

namespace C135
def rel : Relation := Relation.plucker ⟨7,4,1,6,9⟩
def clause : Clause := [[(-1,[147, 679]), (-1,[467, 179]), (1,[479, 167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C135

namespace C136
def rel : Relation := Relation.plucker ⟨9,2,1,6,7⟩
def clause : Clause := [[(-1,[129, 679]), (-1,[269, 179]), (1,[279, 169])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C136

namespace C137
def rel : Relation := Relation.six 2 1 4 6 7 9
def clause : Clause := [[(-1,[467, 129]), (-1,[679, 124]), (-1,[479, 126]), (1,[469, 127])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C137

namespace C138
def rel : Relation := Relation.six 6 9 4 1 7 8
def clause : Clause := [[(1,[147, 689]), (-1,[178, 469]), (-1,[478, 169]), (-1,[148, 679])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C138

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause, C63.clause, C64.clause, C65.clause, C66.clause, C67.clause, C68.clause, C69.clause, C70.clause, C71.clause, C72.clause, C73.clause, C74.clause, C75.clause, C76.clause, C77.clause, C78.clause, C79.clause, C80.clause, C81.clause, C82.clause, C83.clause, C84.clause, C85.clause, C86.clause, C87.clause, C88.clause, C89.clause, C90.clause, C91.clause, C92.clause, C93.clause, C94.clause, C95.clause, C96.clause, C97.clause, C98.clause, C99.clause, C100.clause, C101.clause, C102.clause, C103.clause, C104.clause, C105.clause, C106.clause, C107.clause, C108.clause, C109.clause, C110.clause, C111.clause, C112.clause, C113.clause, C114.clause, C115.clause, C116.clause, C117.clause, C118.clause, C119.clause, C120.clause, C121.clause, C122.clause, C123.clause, C124.clause, C125.clause, C126.clause, C127.clause, C128.clause, C129.clause, C130.clause, C131.clause, C132.clause, C133.clause, C134.clause, C135.clause, C136.clause, C137.clause, C138.clause]
theorem clauses_hold (p : MixedPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel true (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel true (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel false (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel false (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel false (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel true (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel false (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel false (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel true (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel false (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel false (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel true (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel false (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel false (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel true (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel false (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel true (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel false (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel false (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel false (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel true (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel false (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel false (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel false (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel true (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel true (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel true (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel false (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel true (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel true (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel true (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel false (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel false (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel false (by decide) (by decide +kernel)),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel false (by decide) (by decide +kernel)),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel true (by decide) (by decide +kernel)),
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel true (by decide) (by decide +kernel)),
    (by rw [← C37.index_eq]; exact equation_clause hs C37.rel true (by decide) (by decide +kernel)),
    (by rw [← C38.index_eq]; exact equation_clause hs C38.rel true (by decide) (by decide +kernel)),
    (by rw [← C39.index_eq]; exact equation_clause hs C39.rel true (by decide) (by decide +kernel)),
    (by rw [← C40.index_eq]; exact equation_clause hs C40.rel false (by decide) (by decide +kernel)),
    (by rw [← C41.index_eq]; exact equation_clause hs C41.rel false (by decide) (by decide +kernel)),
    (by rw [← C42.index_eq]; exact equation_clause hs C42.rel false (by decide) (by decide +kernel)),
    (by rw [← C43.index_eq]; exact equation_clause hs C43.rel false (by decide) (by decide +kernel)),
    (by rw [← C44.index_eq]; exact equation_clause hs C44.rel false (by decide) (by decide +kernel)),
    (by rw [← C45.index_eq]; exact equation_clause hs C45.rel true (by decide) (by decide +kernel)),
    (by rw [← C46.index_eq]; exact equation_clause hs C46.rel true (by decide) (by decide +kernel)),
    (by rw [← C47.index_eq]; exact equation_clause hs C47.rel true (by decide) (by decide +kernel)),
    (by rw [← C48.index_eq]; exact equation_clause hs C48.rel true (by decide) (by decide +kernel)),
    (by rw [← C49.index_eq]; exact equation_clause hs C49.rel false (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (0,7,4,8,3) false (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (0,1,9,7,3) false (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (2,3,8,4,7) true (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (9,5,4,8,3) false (by decide +kernel) (by decide +kernel),
    ear_support_clause hs 0 5 4 8 3 false (66/125) (38/125) (38/125) (20164/15625) (by decide +kernel) (by norm_num)
      (square_floor hs (0,5,4) false (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (0,5,4) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (5,4,8) false (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (5,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (4,8,3) false (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (4,8,3) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]))) (by decide +kernel),
    signed_clause hs C55.terms (by
      have hS := p.triangle_spread (i := 4) (j := 7) (k := 1) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 4) (b := 1) (c := 2) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 4) (b := 1) (c := 2) (x := 7) hs (by decide +kernel)) (Or.inr ⟨Bracket.read_sound (b := (6,7,4)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,1)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,2)) (sg := true) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 1)|+|sarea (W 6) (W 7) (W 2)| ≤ sarea (W 4) (W 1) (W 2) at hS
      have hb : 0 < sarea (W 6) (W 7) (W 1) := Bracket.read_sound (b := (6,7,1)) (sg := true) hs (by decide +kernel)
      have hc : 0 < sarea (W 6) (W 7) (W 2) := Bracket.read_sound (b := (6,7,2)) (sg := true) hs (by decide +kernel)
      rw [abs_of_pos hb,abs_of_pos hc] at hS
      norm_num [C55.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 1) (W 6) (W 7),sarea_cycle (W 2) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    signed_clause hs C56.terms (by
      have hS := p.triangle_spread (i := 4) (j := 6) (k := 1) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 4) (b := 9) (c := 2) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 4) (b := 9) (c := 2) (x := 7) hs (by decide +kernel)) (Or.inr ⟨Bracket.read_sound (b := (6,7,4)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,9)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,2)) (sg := true) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 9)|+|sarea (W 6) (W 7) (W 2)| ≤ sarea (W 4) (W 9) (W 2) at hS
      have hb : 0 < sarea (W 6) (W 7) (W 9) := Bracket.read_sound (b := (6,7,9)) (sg := true) hs (by decide +kernel)
      have hc : 0 < sarea (W 6) (W 7) (W 2) := Bracket.read_sound (b := (6,7,2)) (sg := true) hs (by decide +kernel)
      rw [abs_of_pos hb,abs_of_pos hc] at hS
      norm_num [C56.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 9) (W 6) (W 7),sarea_cycle (W 2) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    signed_clause hs C57.terms (by
      have hS := p.triangle_spread (i := 3) (j := 7) (k := 1) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 8) (b := 1) (c := 2) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 8) (b := 1) (c := 2) (x := 7) hs (by decide +kernel)) (Or.inr ⟨Bracket.read_sound (b := (6,7,8)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,1)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,2)) (sg := true) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 1)|+|sarea (W 6) (W 7) (W 2)| ≤ sarea (W 8) (W 1) (W 2) at hS
      have hb : 0 < sarea (W 6) (W 7) (W 1) := Bracket.read_sound (b := (6,7,1)) (sg := true) hs (by decide +kernel)
      have hc : 0 < sarea (W 6) (W 7) (W 2) := Bracket.read_sound (b := (6,7,2)) (sg := true) hs (by decide +kernel)
      rw [abs_of_pos hb,abs_of_pos hc] at hS
      norm_num [C57.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 1) (W 6) (W 7),sarea_cycle (W 2) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    (by rw [← C58.index_eq]; exact equation_clause hs C58.rel true (by decide) (by decide +kernel)),
    (by rw [← C59.index_eq]; exact equation_clause hs C59.rel true (by decide) (by decide +kernel)),
    (by rw [← C60.index_eq]; exact equation_clause hs C60.rel false (by decide) (by decide +kernel)),
    (by rw [← C61.index_eq]; exact equation_clause hs C61.rel true (by decide) (by decide +kernel)),
    (by rw [← C62.index_eq]; exact equation_clause hs C62.rel true (by decide) (by decide +kernel)),
    (by rw [← C63.index_eq]; exact equation_clause hs C63.rel false (by decide) (by decide +kernel)),
    (by rw [← C64.index_eq]; exact equation_clause hs C64.rel false (by decide) (by decide +kernel)),
    (by rw [← C65.index_eq]; exact equation_clause hs C65.rel true (by decide) (by decide +kernel)),
    (by rw [← C66.index_eq]; exact equation_clause hs C66.rel false (by decide) (by decide +kernel)),
    (by rw [← C67.index_eq]; exact equation_clause hs C67.rel false (by decide) (by decide +kernel)),
    (by rw [← C68.index_eq]; exact equation_clause hs C68.rel false (by decide) (by decide +kernel)),
    (by rw [← C69.index_eq]; exact equation_clause hs C69.rel false (by decide) (by decide +kernel)),
    (by rw [← C70.index_eq]; exact equation_clause hs C70.rel true (by decide) (by decide +kernel)),
    (by rw [← C71.index_eq]; exact equation_clause hs C71.rel false (by decide) (by decide +kernel)),
    (by rw [← C72.index_eq]; exact equation_clause hs C72.rel true (by decide) (by decide +kernel)),
    (by rw [← C73.index_eq]; exact equation_clause hs C73.rel true (by decide) (by decide +kernel)),
    (by rw [← C74.index_eq]; exact equation_clause hs C74.rel true (by decide) (by decide +kernel)),
    (by rw [← C75.index_eq]; exact equation_clause hs C75.rel true (by decide) (by decide +kernel)),
    (by rw [← C76.index_eq]; exact equation_clause hs C76.rel true (by decide) (by decide +kernel)),
    (by rw [← C77.index_eq]; exact equation_clause hs C77.rel true (by decide) (by decide +kernel)),
    (by rw [← C78.index_eq]; exact equation_clause hs C78.rel true (by decide) (by decide +kernel)),
    (by rw [← C79.index_eq]; exact equation_clause hs C79.rel false (by decide) (by decide +kernel)),
    (by rw [← C80.index_eq]; exact equation_clause hs C80.rel true (by decide) (by decide +kernel)),
    (by rw [← C81.index_eq]; exact equation_clause hs C81.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (9,5,4,8,6) false (by decide +kernel) (by decide +kernel),
    signed_clause hs C83.terms (by
      have hS := p.triangle_spread (i := 3) (j := 6) (k := 1) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 8) (b := 9) (c := 2) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 8) (b := 9) (c := 2) (x := 7) hs (by decide +kernel)) (Or.inr ⟨Bracket.read_sound (b := (6,7,8)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,9)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,2)) (sg := true) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 9)|+|sarea (W 6) (W 7) (W 2)| ≤ sarea (W 8) (W 9) (W 2) at hS
      have hb : 0 < sarea (W 6) (W 7) (W 9) := Bracket.read_sound (b := (6,7,9)) (sg := true) hs (by decide +kernel)
      have hc : 0 < sarea (W 6) (W 7) (W 2) := Bracket.read_sound (b := (6,7,2)) (sg := true) hs (by decide +kernel)
      rw [abs_of_pos hb,abs_of_pos hc] at hS
      norm_num [C83.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 9) (W 6) (W 7),sarea_cycle (W 2) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    (by rw [← C84.index_eq]; exact equation_clause hs C84.rel true (by decide) (by decide +kernel)),
    (by rw [← C85.index_eq]; exact equation_clause hs C85.rel false (by decide) (by decide +kernel)),
    (by rw [← C86.index_eq]; exact equation_clause hs C86.rel false (by decide) (by decide +kernel)),
    (by rw [← C87.index_eq]; exact equation_clause hs C87.rel true (by decide) (by decide +kernel)),
    (by rw [← C88.index_eq]; exact equation_clause hs C88.rel true (by decide) (by decide +kernel)),
    (by rw [← C89.index_eq]; exact equation_clause hs C89.rel false (by decide) (by decide +kernel)),
    (by rw [← C90.index_eq]; exact equation_clause hs C90.rel false (by decide) (by decide +kernel)),
    (by rw [← C91.index_eq]; exact equation_clause hs C91.rel false (by decide) (by decide +kernel)),
    (by rw [← C92.index_eq]; exact equation_clause hs C92.rel true (by decide) (by decide +kernel)),
    (by rw [← C93.index_eq]; exact equation_clause hs C93.rel false (by decide) (by decide +kernel)),
    (by rw [← C94.index_eq]; exact equation_clause hs C94.rel true (by decide) (by decide +kernel)),
    (by rw [← C95.index_eq]; exact equation_clause hs C95.rel true (by decide) (by decide +kernel)),
    (by rw [← C96.index_eq]; exact equation_clause hs C96.rel false (by decide) (by decide +kernel)),
    (by rw [← C97.index_eq]; exact equation_clause hs C97.rel true (by decide) (by decide +kernel)),
    (by rw [← C98.index_eq]; exact equation_clause hs C98.rel true (by decide) (by decide +kernel)),
    (by rw [← C99.index_eq]; exact equation_clause hs C99.rel true (by decide) (by decide +kernel)),
    (by rw [← C100.index_eq]; exact equation_clause hs C100.rel false (by decide) (by decide +kernel)),
    (by rw [← C101.index_eq]; exact equation_clause hs C101.rel false (by decide) (by decide +kernel)),
    (by rw [← C102.index_eq]; exact equation_clause hs C102.rel false (by decide) (by decide +kernel)),
    (by rw [← C103.index_eq]; exact equation_clause hs C103.rel true (by decide) (by decide +kernel)),
    (by rw [← C104.index_eq]; exact equation_clause hs C104.rel true (by decide) (by decide +kernel)),
    (by rw [← C105.index_eq]; exact equation_clause hs C105.rel true (by decide) (by decide +kernel)),
    (by rw [← C106.index_eq]; exact equation_clause hs C106.rel true (by decide) (by decide +kernel)),
    (by rw [← C107.index_eq]; exact equation_clause hs C107.rel true (by decide) (by decide +kernel)),
    (by rw [← C108.index_eq]; exact equation_clause hs C108.rel false (by decide) (by decide +kernel)),
    (by rw [← C109.index_eq]; exact equation_clause hs C109.rel true (by decide) (by decide +kernel)),
    (by rw [← C110.index_eq]; exact equation_clause hs C110.rel false (by decide) (by decide +kernel)),
    (by rw [← C111.index_eq]; exact equation_clause hs C111.rel true (by decide) (by decide +kernel)),
    (by rw [← C112.index_eq]; exact equation_clause hs C112.rel true (by decide) (by decide +kernel)),
    (by rw [← C113.index_eq]; exact equation_clause hs C113.rel true (by decide) (by decide +kernel)),
    (by rw [← C114.index_eq]; exact equation_clause hs C114.rel false (by decide) (by decide +kernel)),
    (by rw [← C115.index_eq]; exact equation_clause hs C115.rel true (by decide) (by decide +kernel)),
    (by rw [← C116.index_eq]; exact equation_clause hs C116.rel false (by decide) (by decide +kernel)),
    (by rw [← C117.index_eq]; exact equation_clause hs C117.rel true (by decide) (by decide +kernel)),
    (by rw [← C118.index_eq]; exact equation_clause hs C118.rel true (by decide) (by decide +kernel)),
    (by rw [← C119.index_eq]; exact equation_clause hs C119.rel false (by decide) (by decide +kernel)),
    (by rw [← C120.index_eq]; exact equation_clause hs C120.rel false (by decide) (by decide +kernel)),
    (by rw [← C121.index_eq]; exact equation_clause hs C121.rel false (by decide) (by decide +kernel)),
    (by rw [← C122.index_eq]; exact equation_clause hs C122.rel true (by decide) (by decide +kernel)),
    (by rw [← C123.index_eq]; exact equation_clause hs C123.rel false (by decide) (by decide +kernel)),
    (by rw [← C124.index_eq]; exact equation_clause hs C124.rel true (by decide) (by decide +kernel)),
    (by rw [← C125.index_eq]; exact equation_clause hs C125.rel false (by decide) (by decide +kernel)),
    (by rw [← C126.index_eq]; exact equation_clause hs C126.rel true (by decide) (by decide +kernel)),
    (by rw [← C127.index_eq]; exact equation_clause hs C127.rel true (by decide) (by decide +kernel)),
    signed_clause hs C128.terms (by
      have h := p.upper_area.2
      norm_num [C128.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    (by rw [← C129.index_eq]; exact equation_clause hs C129.rel true (by decide) (by decide +kernel)),
    (by rw [← C130.index_eq]; exact equation_clause hs C130.rel false (by decide) (by decide +kernel)),
    (by rw [← C131.index_eq]; exact equation_clause hs C131.rel false (by decide) (by decide +kernel)),
    (by rw [← C132.index_eq]; exact equation_clause hs C132.rel true (by decide) (by decide +kernel)),
    (by rw [← C133.index_eq]; exact equation_clause hs C133.rel true (by decide) (by decide +kernel)),
    (by rw [← C134.index_eq]; exact equation_clause hs C134.rel true (by decide) (by decide +kernel)),
    (by rw [← C135.index_eq]; exact equation_clause hs C135.rel true (by decide) (by decide +kernel)),
    (by rw [← C136.index_eq]; exact equation_clause hs C136.rel true (by decide) (by decide +kernel)),
    (by rw [← C137.index_eq]; exact equation_clause hs C137.rel false (by decide) (by decide +kernel)),
    (by rw [← C138.index_eq]; exact equation_clause hs C138.rel false (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [86, 77, 48], ⟨13, true, (56447/200000)⟩⟩, ⟨.polynomial 1, [67, 62, 42], ⟨245, true, (309669/1000000)⟩⟩, ⟨.polynomial 2, [63, 57, 34], ⟨258, true, (38349/125000)⟩⟩, ⟨.polynomial 3, [75, 67, 72, 70, 12], ⟨234, true, (108393/1000000)⟩⟩, ⟨.polynomial 4, [71, 65, 70, 66, 19], ⟨126, true, (40877/250000)⟩⟩, ⟨.polynomial 5, [92, 53, 91, 54, 29], ⟨356, true, (94143/500000)⟩⟩, ⟨.polynomial 6, [2, 46, 4, 56, 13], ⟨248, true, (47079/500000)⟩⟩, ⟨.polynomial 7, [3, 45, 72, 58, 21], ⟨347, true, (6877/40000)⟩⟩]
def state0 : List Endpoint := [⟨347, true, (6877/40000)⟩, ⟨248, true, (47079/500000)⟩, ⟨356, true, (94143/500000)⟩, ⟨126, true, (40877/250000)⟩, ⟨234, true, (108393/1000000)⟩, ⟨258, true, (38349/125000)⟩, ⟨245, true, (309669/1000000)⟩, ⟨13, true, (56447/200000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [1, 47, 71, 48, 23], ⟨489, true, (551/5000)⟩⟩, ⟨.polynomial 9, [60, 49, 59, 51, 16], ⟨148, true, (36037/250000)⟩⟩, ⟨.polynomial 10, [9, 44, 86, 59, 29], ⟨139, true, (127767/1000000)⟩⟩, ⟨.polynomial 11, [69, 45, 68, 46, 22], ⟨189, true, (30501/250000)⟩⟩, ⟨.polynomial 12, [96, 52, 90, 62, 16], ⟨48, true, (37129/250000)⟩⟩, ⟨.polynomial 13, [82, 3, 71, 63, 15], ⟨248, true, (112967/1000000)⟩⟩, ⟨.polynomial 14, [68, 2, 67, 45, 23], ⟨789, true, (59043/500000)⟩⟩, ⟨.polynomial 15, [83, 0, 68, 59, 16], ⟨279, true, (28721/200000)⟩⟩]
def state1 : List Endpoint := [⟨279, true, (28721/200000)⟩, ⟨789, true, (59043/500000)⟩, ⟨248, true, (112967/1000000)⟩, ⟨48, true, (37129/250000)⟩, ⟨189, true, (30501/250000)⟩, ⟨139, true, (127767/1000000)⟩, ⟨148, true, (36037/250000)⟩, ⟨489, true, (551/5000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 16, [79, 50, 73, 55, 26], ⟨149, true, (517/5000)⟩⟩, ⟨.polynomial 17, [69, 91, 57, 103, 67, 97, 21], ⟨46, true, (7337/62500)⟩⟩, ⟨.polynomial 18, [48, 14, 62, 85, 7, 83, 30], ⟨137, true, (31507/250000)⟩⟩, ⟨.polynomial 19, [50, 82, 7, 84, 49, 5, 33], ⟨789, true, (125497/1000000)⟩⟩, ⟨.polynomial 20, [19, 81, 68, 110, 106, 82, 38], ⟨16, true, (66421/500000)⟩⟩, ⟨.polynomial 21, [1, 94, 64, 81, 65, 18, 31], ⟨378, true, (7707/62500)⟩⟩, ⟨.polynomial 22, [53, 85, 59, 79, 12, 6, 30], ⟨147, true, (4377/40000)⟩⟩, ⟨.polynomial 23, [21, 71, 84, 74, 89, 72, 40], ⟨456, true, (102609/500000)⟩⟩]
def state2 : List Endpoint := [⟨456, true, (102609/500000)⟩, ⟨147, true, (4377/40000)⟩, ⟨378, true, (7707/62500)⟩, ⟨16, true, (66421/500000)⟩, ⟨789, true, (125497/1000000)⟩, ⟨137, true, (31507/250000)⟩, ⟨46, true, (7337/62500)⟩, ⟨149, true, (517/5000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 24, [90, 5, 80, 75, 89, 72, 41], ⟨467, true, (66473/500000)⟩⟩, ⟨.polynomial 25, [81, 72, 79, 73, 80, 6, 42], ⟨678, true, (12567/125000)⟩⟩, ⟨.polynomial 26, [14, 97, 79, 74, 83, 71, 35], ⟨369, true, (2587/25000)⟩⟩, ⟨.polynomial 27, [94, 71, 10, 97, 84, 19, 39], ⟨137, true, (128921/1000000)⟩⟩, ⟨.polynomial 28, [118, 72, 88, 111, 107, 96, 31], ⟨27, true, (56453/500000)⟩⟩, ⟨.polynomial 29, [60, 97, 83, 18, 87, 73, 30], ⟨127, true, (37161/200000)⟩⟩, ⟨.polynomial 30, [103, 61, 90, 77, 100, 65, 39], ⟨357, true, (6329/40000)⟩⟩, ⟨.polynomial 31, [101, 19, 75, 89, 99, 62, 33], ⟨279, true, (7219/40000)⟩⟩]
def state3 : List Endpoint := [⟨279, true, (7219/40000)⟩, ⟨357, true, (6329/40000)⟩, ⟨127, true, (37161/200000)⟩, ⟨27, true, (56453/500000)⟩, ⟨137, true, (128921/1000000)⟩, ⟨369, true, (2587/25000)⟩, ⟨678, true, (12567/125000)⟩, ⟨467, true, (66473/500000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.polynomial 32, [97, 20, 0, 22, 95, 63, 41], ⟨479, true, (2332/15625)⟩⟩, ⟨.polynomial 33, [93, 21, 1, 68, 92, 64, 42], ⟨579, true, (26703/250000)⟩⟩, ⟨.polynomial 34, [101, 63, 17, 90, 91, 9, 46], ⟨167, true, (101911/1000000)⟩⟩, ⟨.polynomial 35, [123, 17, 101], ⟨24, true, (9481/31250)⟩⟩, ⟨.polynomial 36, [122, 15, 84], ⟨13, true, (159421/500000)⟩⟩, ⟨.polynomial 37, [108, 98, 31], ⟨235, true, (187143/500000)⟩⟩, ⟨.polynomial 38, [109, 33, 86], ⟨123, true, (87377/250000)⟩⟩, ⟨.polynomial 39, [105, 100, 15], ⟨245, true, (195609/500000)⟩⟩]
def state4 : List Endpoint := [⟨245, true, (195609/500000)⟩, ⟨123, true, (87377/250000)⟩, ⟨235, true, (187143/500000)⟩, ⟨13, true, (159421/500000)⟩, ⟨24, true, (9481/31250)⟩, ⟨167, true, (101911/1000000)⟩, ⟨579, true, (26703/250000)⟩, ⟨479, true, (2332/15625)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def kept5 : List Endpoint := [⟨245, true, (195609/500000)⟩, ⟨123, true, (87377/250000)⟩, ⟨235, true, (187143/500000)⟩, ⟨13, true, (159421/500000)⟩, ⟨24, true, (9481/31250)⟩, ⟨167, true, (101911/1000000)⟩, ⟨579, true, (26703/250000)⟩, ⟨479, true, (2332/15625)⟩, ⟨279, true, (7219/40000)⟩, ⟨357, true, (6329/40000)⟩, ⟨127, true, (37161/200000)⟩, ⟨27, true, (56453/500000)⟩, ⟨137, true, (128921/1000000)⟩, ⟨369, true, (2587/25000)⟩, ⟨678, true, (12567/125000)⟩, ⟨467, true, (66473/500000)⟩, ⟨456, true, (102609/500000)⟩, ⟨147, true, (4377/40000)⟩, ⟨378, true, (7707/62500)⟩, ⟨16, true, (66421/500000)⟩, ⟨789, true, (125497/1000000)⟩, ⟨46, true, (7337/62500)⟩, ⟨149, true, (517/5000)⟩, ⟨248, true, (112967/1000000)⟩, ⟨48, true, (37129/250000)⟩, ⟨139, true, (127767/1000000)⟩, ⟨148, true, (36037/250000)⟩, ⟨489, true, (551/5000)⟩, ⟨356, true, (94143/500000)⟩, ⟨126, true, (40877/250000)⟩, ⟨789, false, (4059227288847/11000000000000)⟩, ⟨389, false, (18668640983/27500000000)⟩, ⟨138, false, (69/100)⟩, ⟨359, false, (725737/1000000)⟩, ⟨358, false, (412919/1000000)⟩, ⟨135, false, (42539/50000)⟩, ⟨349, false, (20150292241/25000000000)⟩, ⟨345, false, (412919/1000000)⟩, ⟨289, false, (874957/1000000)⟩, ⟨128, false, (1147881606843/1375000000000)⟩, ⟨259, false, (725737/1000000)⟩, ⟨125, false, (6211004471/7812500000)⟩, ⟨249, false, (874957/1000000)⟩, ⟨247, false, (123474983569/250000000000)⟩, ⟨124, false, (217308648261/250000000000)⟩, ⟨245, false, (166284768917/250000000000)⟩, ⟨237, false, (122917349953/250000000000)⟩, ⟨123, false, (9886715151/15625000000)⟩, ⟨15, false, (494345719/781250000)⟩, ⟨14, false, (11621/15625)⟩, ⟨45, false, (340245906567/500000000000)⟩, ⟨38, false, (153049534229/275000000000)⟩, ⟨37, false, (34162287663/62500000000)⟩, ⟨13, false, (494345719/781250000)⟩, ⟨35, false, (42539/50000)⟩, ⟨28, false, (2755550622211/5500000000000)⟩, ⟨25, false, (305252560721/500000000000)⟩, ⟨24, false, (307677161891/500000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (35930104669/125000000000)⟩, ⟨157, true, (65149146497/500000000000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (35127678113/250000000000)⟩, ⟨379, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (587081/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (24975418271/50000000000)⟩, ⟨345, true, (7461/50000)⟩, ⟨268, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨129, true, (1129013247/10000000000)⟩, ⟨128, true, (347/500)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (279/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨14, true, (310327/1000000)⟩, ⟨38, true, (279/1000)⟩, ⟨37, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked5 : references state4 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 22, 23, 26, 27, 29, 30, 31, 34, 35, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 71, 73, 74, 75, 76, 79, 80, 82, 84, 86, 88, 89, 90, 91, 92, 95, 96, 97, 98, 100, 101, 103, 106, 109, 110, 111, 114, 115, 116, 119, 121, 122, 124, 125, 126, 127, 128, 129] = some kept5 := by decide +kernel

def steps5 : List Step := [⟨.polynomial 40, [81, 75, 15], ⟨247, true, (159473/500000)⟩⟩, ⟨.polynomial 41, [0, 43, 9], ⟨479, false, (23471/62500)⟩⟩, ⟨.polynomial 42, [80, 10, 8], ⟨259, true, (380287/1000000)⟩⟩, ⟨.polynomial 43, [78, 77, 17], ⟨278, true, (35817/125000)⟩⟩, ⟨.polynomial 44, [13, 71, 10], ⟨359, true, (358037/1000000)⟩⟩, ⟨.polynomial 45, [17, 23, 64], ⟨138, true, (345233/1000000)⟩⟩, ⟨.polynomial 46, [23, 21, 11], ⟨146, true, (172141/500000)⟩⟩, ⟨.polynomial 47, [22, 14, 65], ⟨469, true, (187597/500000)⟩⟩]
def state5 : List Endpoint := [⟨469, true, (187597/500000)⟩, ⟨146, true, (172141/500000)⟩, ⟨138, true, (345233/1000000)⟩, ⟨359, true, (358037/1000000)⟩, ⟨278, true, (35817/125000)⟩, ⟨259, true, (380287/1000000)⟩, ⟨479, false, (23471/62500)⟩, ⟨247, true, (159473/500000)⟩] ++ kept5
theorem checked5 : replayWithCorners facts clauses kept5 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.polynomial 48, [71, 68, 13], ⟨156, true, (325209/1000000)⟩⟩, ⟨.polynomial 49, [14, 68, 23], ⟨168, true, (295447/1000000)⟩⟩, ⟨.polynomial 50, [102, 61], ⟨78, true, (25443/200000)⟩⟩, ⟨.polynomial 51, [14, 63], ⟨17, true, (74241/500000)⟩⟩, ⟨.polynomial 52, [95, 55], ⟨234, true, (1443/10000)⟩⟩, ⟨.polynomial 53, [8, 44], ⟨589, true, (30111/250000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 0,5, false⟩, [71, 95, 35, 109, 70, 64], ⟨56, false, (70537/125000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 3,8, false⟩, [72, 96, 36, 110, 106, 97, 86], ⟨368, true, (12111/100000)⟩⟩]
def state6 : List Endpoint := [⟨368, true, (12111/100000)⟩, ⟨56, false, (70537/125000)⟩, ⟨589, true, (30111/250000)⟩, ⟨234, true, (1443/10000)⟩, ⟨17, true, (74241/500000)⟩, ⟨78, true, (25443/200000)⟩, ⟨168, true, (295447/1000000)⟩, ⟨156, true, (325209/1000000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.barycentric ⟨(0,2,5), 7, 3,5, false⟩, [72, 94, 104, 27, 110, 18], ⟨357, true, (32547/200000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 4,8, true⟩, [73, 95, 105, 28, 41, 40, 82], ⟨478, true, (52249/500000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [73, 92, 103, 113, 107, 17, 0], ⟨467, true, (5483/40000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [73, 2, 107, 111, 106, 44, 80], ⟨179, true, (121/1250)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,8, true⟩, [73, 89, 39, 113, 44, 91, 46], ⟨468, true, (27169/250000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 6,8, false⟩, [70, 38, 9, 110, 106, 0, 11], ⟨678, true, (30361/250000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 4,8, true⟩, [7, 82, 108, 110, 46, 87, 1], ⟨478, true, (26183/250000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,9, false⟩, [70, 92, 52, 107, 31, 90, 3], ⟨679, true, (21283/200000)⟩⟩]
def state7 : List Endpoint := [⟨679, true, (21283/200000)⟩, ⟨478, true, (26183/250000)⟩, ⟨678, true, (30361/250000)⟩, ⟨468, true, (27169/250000)⟩, ⟨179, true, (121/1250)⟩, ⟨467, true, (5483/40000)⟩, ⟨478, true, (52249/500000)⟩, ⟨357, true, (32547/200000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.barycentric ⟨(2,3,7), 6, 0,1, true⟩, [70, 92, 99, 108, 120, 27, 12], ⟨16, true, (36553/250000)⟩⟩, ⟨.barycentric ⟨(2,3,7), 6, 1,9, true⟩, [71, 93, 100, 109, 101, 50, 5], ⟨169, true, (105703/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 1,8, false⟩, [71, 42, 105, 107, 65, 52, 88], ⟨168, false, (135257/250000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 2,8, false⟩, [71, 20, 56, 108, 50, 104], ⟨268, true, (95501/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,4, false⟩, [72, 45, 38, 27, 15, 100], ⟨347, true, (25181/125000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,8, false⟩, [73, 46, 39, 28, 111, 100, 23], ⟨378, true, (185551/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 2,9, true⟩, [73, 11, 105, 111, 110, 38], ⟨269, true, (164661/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 4,9, true⟩, [74, 12, 106, 112, 73, 29], ⟨469, false, (308083/500000)⟩⟩]
def state8 : List Endpoint := [⟨469, false, (308083/500000)⟩, ⟨269, true, (164661/1000000)⟩, ⟨378, true, (185551/1000000)⟩, ⟨347, true, (25181/125000)⟩, ⟨268, true, (95501/1000000)⟩, ⟨168, false, (135257/250000)⟩, ⟨169, true, (105703/1000000)⟩, ⟨16, true, (36553/250000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def kept9 : List Endpoint := [⟨469, false, (308083/500000)⟩, ⟨269, true, (164661/1000000)⟩, ⟨378, true, (185551/1000000)⟩, ⟨347, true, (25181/125000)⟩, ⟨268, true, (95501/1000000)⟩, ⟨168, false, (135257/250000)⟩, ⟨169, true, (105703/1000000)⟩, ⟨16, true, (36553/250000)⟩, ⟨679, true, (21283/200000)⟩, ⟨478, true, (26183/250000)⟩, ⟨678, true, (30361/250000)⟩, ⟨179, true, (121/1250)⟩, ⟨467, true, (5483/40000)⟩, ⟨357, true, (32547/200000)⟩, ⟨368, true, (12111/100000)⟩, ⟨589, true, (30111/250000)⟩, ⟨234, true, (1443/10000)⟩, ⟨78, true, (25443/200000)⟩, ⟨156, true, (325209/1000000)⟩, ⟨469, true, (187597/500000)⟩, ⟨359, true, (358037/1000000)⟩, ⟨278, true, (35817/125000)⟩, ⟨259, true, (380287/1000000)⟩, ⟨245, true, (195609/500000)⟩, ⟨123, true, (87377/250000)⟩, ⟨235, true, (187143/500000)⟩, ⟨13, true, (159421/500000)⟩, ⟨24, true, (9481/31250)⟩, ⟨127, true, (37161/200000)⟩, ⟨137, true, (128921/1000000)⟩, ⟨369, true, (2587/25000)⟩, ⟨147, true, (4377/40000)⟩, ⟨789, true, (125497/1000000)⟩, ⟨149, true, (517/5000)⟩, ⟨248, true, (112967/1000000)⟩, ⟨148, true, (36037/250000)⟩, ⟨489, true, (551/5000)⟩, ⟨356, true, (94143/500000)⟩, ⟨789, false, (4059227288847/11000000000000)⟩, ⟨389, false, (18668640983/27500000000)⟩, ⟨138, false, (69/100)⟩, ⟨359, false, (725737/1000000)⟩, ⟨358, false, (412919/1000000)⟩, ⟨135, false, (42539/50000)⟩, ⟨349, false, (20150292241/25000000000)⟩, ⟨345, false, (412919/1000000)⟩, ⟨289, false, (874957/1000000)⟩, ⟨128, false, (1147881606843/1375000000000)⟩, ⟨259, false, (725737/1000000)⟩, ⟨125, false, (6211004471/7812500000)⟩, ⟨249, false, (874957/1000000)⟩, ⟨247, false, (123474983569/250000000000)⟩, ⟨124, false, (217308648261/250000000000)⟩, ⟨237, false, (122917349953/250000000000)⟩, ⟨123, false, (9886715151/15625000000)⟩, ⟨15, false, (494345719/781250000)⟩, ⟨14, false, (11621/15625)⟩, ⟨38, false, (153049534229/275000000000)⟩, ⟨13, false, (494345719/781250000)⟩, ⟨35, false, (42539/50000)⟩, ⟨25, false, (305252560721/500000000000)⟩, ⟨178, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (35930104669/125000000000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (35127678113/250000000000)⟩, ⟨379, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (587081/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (24975418271/50000000000)⟩, ⟨345, true, (7461/50000)⟩, ⟨267, true, (93/1000)⟩, ⟨129, true, (1129013247/10000000000)⟩, ⟨128, true, (347/500)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (279/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨14, true, (310327/1000000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked9 : references state8 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 15, 16, 18, 19, 21, 23, 24, 27, 28, 29, 32, 33, 34, 35, 36, 42, 44, 45, 49, 52, 54, 55, 58, 59, 60, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 78, 79, 80, 81, 83, 85, 86, 88, 91, 92, 93, 94, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 119, 120, 121, 122, 125, 126, 127, 128] = some kept9 := by decide +kernel

def steps9 : List Step := [⟨.barycentric ⟨(2,4,7), 6, 8,9, true⟩, [51, 12, 75, 81, 46, 36, 38], ⟨689, false, (594189/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 4,1, true⟩, [51, 20, 2, 82, 53, 34], ⟨146, false, (602269/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 7, 4,9, false⟩, [49, 63, 23, 30, 82, 35, 38], ⟨479, true, (85353/500000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 7, 5,9, false⟩, [50, 64, 24, 31, 25, 66, 18], ⟨579, true, (16389/125000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 0,1, true⟩, [48, 1, 72, 7, 30, 93, 90], ⟨17, true, (165907/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 1,6, false⟩, [46, 1, 73, 18, 75, 23, 11], ⟨167, true, (25121/200000)⟩⟩, ⟨.barycentric ⟨(3,8,1), 7, 5,9, false⟩, [46, 67, 8, 35, 26, 69, 21], ⟨579, true, (2677/20000)⟩⟩, ⟨.barycentric ⟨(3,8,9), 7, 2,1, true⟩, [46, 39, 75, 9, 31, 84, 83], ⟨127, true, (29531/125000)⟩⟩]
def state9 : List Endpoint := [⟨127, true, (29531/125000)⟩, ⟨579, true, (2677/20000)⟩, ⟨167, true, (25121/200000)⟩, ⟨17, true, (165907/1000000)⟩, ⟨579, true, (16389/125000)⟩, ⟨479, true, (85353/500000)⟩, ⟨146, false, (602269/1000000)⟩, ⟨689, false, (594189/1000000)⟩] ++ kept9
theorem checked9 : replayWithCorners facts clauses kept9 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.barycentric ⟨(4,1,6), 7, 0,2, false⟩, [6, 2, 20, 39, 35, 101, 100], ⟨27, true, (136877/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 8,9, true⟩, [9, 17, 6, 21, 45, 8], ⟨789, false, (5318/15625)⟩⟩, ⟨.polynomial 54, [101, 67], ⟨58, true, (394703/1000000)⟩⟩, ⟨.polynomial 55, [86, 5], ⟨124, true, (145091/200000)⟩⟩, ⟨.polynomial 56, [87, 20], ⟨249, true, (141253/200000)⟩⟩, ⟨.polynomial 57, [88, 7], ⟨128, true, (145091/200000)⟩⟩, ⟨.polynomial 58, [106, 99, 18], ⟨28, true, (281501/1000000)⟩⟩, ⟨.polynomial 0, [105, 22, 85], ⟨13, true, (83053/250000)⟩⟩]
def state10 : List Endpoint := [⟨13, true, (83053/250000)⟩, ⟨28, true, (281501/1000000)⟩, ⟨128, true, (145091/200000)⟩, ⟨249, true, (141253/200000)⟩, ⟨124, true, (145091/200000)⟩, ⟨58, true, (394703/1000000)⟩, ⟨789, false, (5318/15625)⟩, ⟨27, true, (136877/1000000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.polynomial 59, [106, 101, 30], ⟨38, true, (30711/100000)⟩⟩, ⟨.polynomial 60, [12, 34, 78], ⟨18, true, (193061/500000)⟩⟩, ⟨.polynomial 61, [102, 19, 48], ⟨239, true, (361141/1000000)⟩⟩, ⟨.polynomial 62, [100, 94, 31], ⟨247, true, (12923/40000)⟩⟩, ⟨.polynomial 63, [67, 12, 81], ⟨278, false, (20223/40000)⟩⟩, ⟨.polynomial 64, [96, 25, 31], ⟨278, true, (61989/200000)⟩⟩, ⟨.polynomial 65, [25, 90, 19], ⟨349, true, (232577/500000)⟩⟩, ⟨.polynomial 66, [52, 25, 84], ⟨138, true, (25467/62500)⟩⟩]
def state11 : List Endpoint := [⟨138, true, (25467/62500)⟩, ⟨349, true, (232577/500000)⟩, ⟨278, true, (61989/200000)⟩, ⟨278, false, (20223/40000)⟩, ⟨247, true, (12923/40000)⟩, ⟨239, true, (361141/1000000)⟩, ⟨18, true, (193061/500000)⟩, ⟨38, true, (30711/100000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def kept12 : List Endpoint := [⟨138, true, (25467/62500)⟩, ⟨349, true, (232577/500000)⟩, ⟨278, true, (61989/200000)⟩, ⟨278, false, (20223/40000)⟩, ⟨247, true, (12923/40000)⟩, ⟨239, true, (361141/1000000)⟩, ⟨18, true, (193061/500000)⟩, ⟨38, true, (30711/100000)⟩, ⟨13, true, (83053/250000)⟩, ⟨28, true, (281501/1000000)⟩, ⟨128, true, (145091/200000)⟩, ⟨249, true, (141253/200000)⟩, ⟨124, true, (145091/200000)⟩, ⟨58, true, (394703/1000000)⟩, ⟨789, false, (5318/15625)⟩, ⟨27, true, (136877/1000000)⟩, ⟨127, true, (29531/125000)⟩, ⟨579, true, (2677/20000)⟩, ⟨167, true, (25121/200000)⟩, ⟨17, true, (165907/1000000)⟩, ⟨479, true, (85353/500000)⟩, ⟨689, false, (594189/1000000)⟩, ⟨168, false, (135257/250000)⟩, ⟨16, true, (36553/250000)⟩, ⟨679, true, (21283/200000)⟩, ⟨478, true, (26183/250000)⟩, ⟨179, true, (121/1250)⟩, ⟨234, true, (1443/10000)⟩, ⟨245, true, (195609/500000)⟩, ⟨235, true, (187143/500000)⟩, ⟨248, true, (112967/1000000)⟩, ⟨148, true, (36037/250000)⟩, ⟨356, true, (94143/500000)⟩, ⟨389, false, (18668640983/27500000000)⟩, ⟨138, false, (69/100)⟩, ⟨358, false, (412919/1000000)⟩, ⟨135, false, (42539/50000)⟩, ⟨349, false, (20150292241/25000000000)⟩, ⟨345, false, (412919/1000000)⟩, ⟨289, false, (874957/1000000)⟩, ⟨128, false, (1147881606843/1375000000000)⟩, ⟨259, false, (725737/1000000)⟩, ⟨125, false, (6211004471/7812500000)⟩, ⟨249, false, (874957/1000000)⟩, ⟨247, false, (123474983569/250000000000)⟩, ⟨124, false, (217308648261/250000000000)⟩, ⟨237, false, (122917349953/250000000000)⟩, ⟨123, false, (9886715151/15625000000)⟩, ⟨15, false, (494345719/781250000)⟩, ⟨14, false, (11621/15625)⟩, ⟨13, false, (494345719/781250000)⟩, ⟨35, false, (42539/50000)⟩, ⟨25, false, (305252560721/500000000000)⟩, ⟨178, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (35930104669/125000000000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (35127678113/250000000000)⟩, ⟨379, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (587081/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (24975418271/50000000000)⟩, ⟨345, true, (7461/50000)⟩, ⟨267, true, (93/1000)⟩, ⟨129, true, (1129013247/10000000000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (279/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked12 : references state11 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 21, 23, 29, 31, 32, 33, 35, 40, 47, 49, 58, 59, 61, 63, 64, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 102, 103, 105, 106, 107, 108, 109, 110, 111, 112, 114, 116, 117] = some kept12 := by decide +kernel

def steps12 : List Step := [⟨.polynomial 67, [54, 17, 24], ⟨569, true, (66653/200000)⟩⟩, ⟨.polynomial 68, [13, 68, 72, 17, 45], ⟨126, true, (90543/500000)⟩⟩, ⟨.polynomial 69, [73, 12, 32, 0, 47], ⟨268, true, (101151/1000000)⟩⟩, ⟨.polynomial 6, [30, 61, 31, 67, 41], ⟨248, true, (30153/250000)⟩⟩, ⟨.polynomial 70, [68, 61, 5, 62, 42], ⟨489, true, (12571/100000)⟩⟩, ⟨.polynomial 10, [13, 60, 81, 68, 53], ⟨139, true, (16889/125000)⟩⟩, ⟨.polynomial 71, [18, 59, 22, 37, 46], ⟨147, true, (121609/1000000)⟩⟩, ⟨.polynomial 11, [17, 62, 75, 63, 49], ⟨189, true, (125683/1000000)⟩⟩]
def state12 : List Endpoint := [⟨189, true, (125683/1000000)⟩, ⟨147, true, (121609/1000000)⟩, ⟨139, true, (16889/125000)⟩, ⟨489, true, (12571/100000)⟩, ⟨248, true, (30153/250000)⟩, ⟨268, true, (101151/1000000)⟩, ⟨126, true, (90543/500000)⟩, ⟨569, true, (66653/200000)⟩] ++ kept12
theorem checked12 : replayWithCorners facts clauses kept12 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.polynomial 12, [15, 66, 21, 72, 43], ⟨48, true, (79033/500000)⟩⟩, ⟨.polynomial 72, [73, 65, 9, 67, 44], ⟨148, true, (4891/31250)⟩⟩, ⟨.polynomial 16, [21, 65, 78, 67, 51], ⟨149, true, (26243/250000)⟩⟩, ⟨.polynomial 18, [37, 38, 71, 23, 5, 15, 54], ⟨137, true, (142963/1000000)⟩⟩, ⟨.polynomial 19, [65, 23, 4, 16, 38, 8, 57], ⟨789, true, (33927/250000)⟩⟩, ⟨.polynomial 73, [91, 23, 38, 94, 4, 29, 58], ⟨78, true, (65891/500000)⟩⟩, ⟨.polynomial 23, [42, 76, 84, 79, 85, 77, 61], ⟨456, true, (54301/250000)⟩⟩, ⟨.polynomial 24, [86, 3, 82, 80, 19, 77, 62], ⟨467, true, (141913/1000000)⟩⟩]
def state13 : List Endpoint := [⟨467, true, (141913/1000000)⟩, ⟨456, true, (54301/250000)⟩, ⟨78, true, (65891/500000)⟩, ⟨789, true, (33927/250000)⟩, ⟨137, true, (142963/1000000)⟩, ⟨149, true, (26243/250000)⟩, ⟨148, true, (4891/31250)⟩, ⟨48, true, (79033/500000)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def steps14 : List Step := [⟨.polynomial 25, [83, 16, 18, 78, 13, 4, 63], ⟨678, true, (64149/500000)⟩⟩, ⟨.polynomial 74, [10, 89, 33, 81, 21, 17, 62], ⟨378, true, (37947/200000)⟩⟩, ⟨.polynomial 75, [14, 44, 13, 34, 29, 71, 57], ⟨147, true, (30589/250000)⟩⟩, ⟨.polynomial 76, [46, 72, 23, 19, 92, 9, 59], ⟨347, true, (28259/125000)⟩⟩, ⟨.polynomial 30, [49, 73, 89, 20, 93, 76, 60], ⟨357, true, (183151/1000000)⟩⟩, ⟨.polynomial 31, [94, 13, 81, 31, 26, 74, 55], ⟨279, true, (197273/1000000)⟩⟩, ⟨.polynomial 77, [76, 14, 46, 78, 21, 75, 44], ⟨579, true, (135427/1000000)⟩⟩, ⟨.polynomial 78, [104, 6, 29, 90, 32, 41, 63], ⟨67, true, (4983/50000)⟩⟩]
def state14 : List Endpoint := [⟨67, true, (4983/50000)⟩, ⟨579, true, (135427/1000000)⟩, ⟨279, true, (197273/1000000)⟩, ⟨357, true, (183151/1000000)⟩, ⟨347, true, (28259/125000)⟩, ⟨147, true, (30589/250000)⟩, ⟨378, true, (37947/200000)⟩, ⟨678, true, (64149/500000)⟩] ++ state13
theorem checked14 : replayWithCorners facts clauses state13 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.polynomial 79, [103, 0, 85], ⟨37, true, (14283/50000)⟩⟩, ⟨.polynomial 80, [44, 11, 78], ⟨18, true, (390689/1000000)⟩⟩, ⟨.polynomial 38, [100, 24, 88], ⟨123, true, (183543/500000)⟩⟩, ⟨.polynomial 39, [98, 97, 12], ⟨245, true, (100801/250000)⟩⟩, ⟨.polynomial 40, [99, 95, 12], ⟨247, true, (327913/1000000)⟩⟩, ⟨.polynomial 43, [96, 26, 12], ⟨278, true, (322449/1000000)⟩⟩, ⟨.polynomial 45, [18, 12, 83], ⟨138, true, (212849/500000)⟩⟩, ⟨.polynomial 46, [12, 15, 49], ⟨146, true, (194937/500000)⟩⟩]
def state15 : List Endpoint := [⟨146, true, (194937/500000)⟩, ⟨138, true, (212849/500000)⟩, ⟨278, true, (322449/1000000)⟩, ⟨247, true, (327913/1000000)⟩, ⟨245, true, (100801/250000)⟩, ⟨123, true, (183543/500000)⟩, ⟨18, true, (390689/1000000)⟩, ⟨37, true, (14283/50000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.polynomial 81, [86, 9, 56], ⟨569, true, (167421/500000)⟩⟩, ⟨.polynomial 49, [51, 86, 16], ⟨168, true, (346903/1000000)⟩⟩, ⟨.polynomial 82, [1, 55], ⟨589, true, (28071/200000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 4,8, true⟩, [87, 104, 112, 50, 26, 31, 93], ⟨478, true, (107117/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [87, 15, 113, 11, 112, 30, 91], ⟨179, true, (97603/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,8, true⟩, [87, 99, 60, 116, 28, 101, 27], ⟨468, true, (111897/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 6,8, false⟩, [87, 19, 57, 116, 113, 0, 4], ⟨678, true, (32241/250000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,9, false⟩, [86, 101, 37, 113, 17, 99, 2], ⟨679, true, (54501/500000)⟩⟩]
def state16 : List Endpoint := [⟨679, true, (54501/500000)⟩, ⟨678, true, (32241/250000)⟩, ⟨468, true, (111897/1000000)⟩, ⟨179, true, (97603/1000000)⟩, ⟨478, true, (107117/1000000)⟩, ⟨589, true, (28071/200000)⟩, ⟨168, true, (346903/1000000)⟩, ⟨569, true, (167421/500000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def kept17 : List Endpoint := [⟨679, true, (54501/500000)⟩, ⟨678, true, (32241/250000)⟩, ⟨179, true, (97603/1000000)⟩, ⟨478, true, (107117/1000000)⟩, ⟨589, true, (28071/200000)⟩, ⟨168, true, (346903/1000000)⟩, ⟨569, true, (167421/500000)⟩, ⟨146, true, (194937/500000)⟩, ⟨138, true, (212849/500000)⟩, ⟨278, true, (322449/1000000)⟩, ⟨247, true, (327913/1000000)⟩, ⟨245, true, (100801/250000)⟩, ⟨123, true, (183543/500000)⟩, ⟨18, true, (390689/1000000)⟩, ⟨279, true, (197273/1000000)⟩, ⟨347, true, (28259/125000)⟩, ⟨147, true, (30589/250000)⟩, ⟨467, true, (141913/1000000)⟩, ⟨78, true, (65891/500000)⟩, ⟨789, true, (33927/250000)⟩, ⟨137, true, (142963/1000000)⟩, ⟨149, true, (26243/250000)⟩, ⟨148, true, (4891/31250)⟩, ⟨139, true, (16889/125000)⟩, ⟨489, true, (12571/100000)⟩, ⟨248, true, (30153/250000)⟩, ⟨126, true, (90543/500000)⟩, ⟨278, false, (20223/40000)⟩, ⟨13, true, (83053/250000)⟩, ⟨128, true, (145091/200000)⟩, ⟨249, true, (141253/200000)⟩, ⟨58, true, (394703/1000000)⟩, ⟨789, false, (5318/15625)⟩, ⟨127, true, (29531/125000)⟩, ⟨17, true, (165907/1000000)⟩, ⟨479, true, (85353/500000)⟩, ⟨234, true, (1443/10000)⟩, ⟨235, true, (187143/500000)⟩, ⟨356, true, (94143/500000)⟩, ⟨389, false, (18668640983/27500000000)⟩, ⟨138, false, (69/100)⟩, ⟨358, false, (412919/1000000)⟩, ⟨135, false, (42539/50000)⟩, ⟨349, false, (20150292241/25000000000)⟩, ⟨345, false, (412919/1000000)⟩, ⟨289, false, (874957/1000000)⟩, ⟨128, false, (1147881606843/1375000000000)⟩, ⟨259, false, (725737/1000000)⟩, ⟨125, false, (6211004471/7812500000)⟩, ⟨249, false, (874957/1000000)⟩, ⟨247, false, (123474983569/250000000000)⟩, ⟨124, false, (217308648261/250000000000)⟩, ⟨237, false, (122917349953/250000000000)⟩, ⟨123, false, (9886715151/15625000000)⟩, ⟨15, false, (494345719/781250000)⟩, ⟨14, false, (11621/15625)⟩, ⟨13, false, (494345719/781250000)⟩, ⟨35, false, (42539/50000)⟩, ⟨178, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (35930104669/125000000000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (35127678113/250000000000)⟩, ⟨379, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (587081/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (24975418271/50000000000)⟩, ⟨345, true, (7461/50000)⟩, ⟨267, true, (93/1000)⟩, ⟨129, true, (1129013247/10000000000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (279/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked17 : references state16 [0, 1, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 18, 20, 21, 24, 26, 27, 28, 29, 30, 34, 35, 36, 38, 43, 48, 50, 51, 53, 54, 56, 59, 60, 67, 69, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121] = some kept17 := by decide +kernel

def steps17 : List Step := [⟨.barycentric ⟨(2,3,7), 6, 1,9, true⟩, [52, 66, 72, 79, 73, 23, 2], ⟨169, true, (107591/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 2,8, false⟩, [52, 8, 27, 77, 26, 30], ⟨268, true, (102743/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [53, 9, 28, 78, 79, 71, 10], ⟨368, true, (25719/200000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,8, false⟩, [54, 19, 36, 13, 80, 72, 11], ⟨378, true, (54627/250000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 1,8, false⟩, [55, 20, 37, 14, 50, 26], ⟨178, false, (250459/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 1,8, false⟩, [55, 22, 77, 81, 51, 27, 0], ⟨168, false, (134531/250000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 8,9, true⟩, [56, 23, 78, 82, 51, 30, 38], ⟨689, false, (58587/100000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 8,9, true⟩, [56, 42, 21, 17, 52, 31], ⟨789, false, (80357/250000)⟩⟩]
def state17 : List Endpoint := [⟨789, false, (80357/250000)⟩, ⟨689, false, (58587/100000)⟩, ⟨168, false, (134531/250000)⟩, ⟨178, false, (250459/1000000)⟩, ⟨378, true, (54627/250000)⟩, ⟨368, true, (25719/200000)⟩, ⟨268, true, (102743/1000000)⟩, ⟨169, true, (107591/1000000)⟩] ++ kept17
theorem checked17 : replayWithCorners facts clauses kept17 steps17 = some state17 := by
  decide +kernel

def steps18 : List Step := [⟨.barycentric ⟨(2,8,1), 6, 4,5, false⟩, [54, 13, 6, 34, 19, 72, 71], ⟨456, true, (227749/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 7, 2,4, true⟩, [55, 67, 18, 42, 60, 34], ⟨247, false, (492283/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 7, 4,9, false⟩, [56, 68, 19, 43, 40, 31, 34], ⟨479, true, (7113/40000)⟩⟩, ⟨.barycentric ⟨(2,8,7), 6, 0,1, true⟩, [38, 12, 9, 83, 97, 45, 24], ⟨16, true, (6503/40000)⟩⟩, ⟨.barycentric ⟨(3,8,1), 7, 5,1, false⟩, [52, 70, 8, 32, 80, 73], ⟨157, true, (138683/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,9), 7, 0,1, true⟩, [52, 32, 78, 9, 41, 26, 94], ⟨17, true, (181601/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,9), 7, 2,1, true⟩, [53, 33, 79, 10, 26, 43, 87], ⟨127, true, (24763/100000)⟩⟩, ⟨.barycentric ⟨(3,8,9), 7, 1,6, false⟩, [54, 34, 80, 11, 82, 20, 14], ⟨167, true, (132479/1000000)⟩⟩]
def state18 : List Endpoint := [⟨167, true, (132479/1000000)⟩, ⟨127, true, (24763/100000)⟩, ⟨17, true, (181601/1000000)⟩, ⟨157, true, (138683/1000000)⟩, ⟨16, true, (6503/40000)⟩, ⟨479, true, (7113/40000)⟩, ⟨247, false, (492283/1000000)⟩, ⟨456, true, (227749/1000000)⟩] ++ state17
theorem checked18 : replayWithCorners facts clauses state17 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.barycentric ⟨(1,6,8), 7, 5,9, false⟩, [10, 17, 74, 0, 76, 22, 20], ⟨579, true, (146453/1000000)⟩⟩, ⟨.polynomial 55, [89, 1], ⟨124, true, (732329/1000000)⟩⟩, ⟨.polynomial 56, [90, 18], ⟨249, true, (177213/250000)⟩⟩, ⟨.polynomial 57, [91, 3], ⟨128, true, (732329/1000000)⟩⟩, ⟨.polynomial 83, [92, 20], ⟨289, true, (177213/250000)⟩⟩, ⟨.polynomial 58, [106, 101, 19], ⟨28, true, (288743/1000000)⟩⟩, ⟨.polynomial 0, [106, 10, 89], ⟨13, true, (13943/40000)⟩⟩, ⟨.polynomial 59, [107, 103, 20], ⟨38, true, (62919/200000)⟩⟩]
def state19 : List Endpoint := [⟨38, true, (62919/200000)⟩, ⟨13, true, (13943/40000)⟩, ⟨28, true, (288743/1000000)⟩, ⟨289, true, (177213/250000)⟩, ⟨128, true, (732329/1000000)⟩, ⟨249, true, (177213/250000)⟩, ⟨124, true, (732329/1000000)⟩, ⟨579, true, (146453/1000000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.polynomial 60, [10, 42, 82], ⟨18, true, (406383/1000000)⟩⟩, ⟨.polynomial 1, [101, 100, 16], ⟨245, true, (413749/1000000)⟩⟩, ⟨.polynomial 63, [72, 11, 84], ⟨278, false, (494193/1000000)⟩⟩, ⟨.polynomial 64, [99, 25, 28], ⟨278, true, (324707/1000000)⟩⟩, ⟨.polynomial 65, [43, 93, 17], ⟨349, true, (496897/1000000)⟩⟩, ⟨.polynomial 66, [49, 25, 87], ⟨138, true, (454471/1000000)⟩⟩, ⟨.polynomial 67, [89, 13, 30], ⟨569, true, (69691/200000)⟩⟩, ⟨.polynomial 68, [13, 103, 107, 16, 21], ⟨126, true, (185129/1000000)⟩⟩]
def state20 : List Endpoint := [⟨126, true, (185129/1000000)⟩, ⟨569, true, (69691/200000)⟩, ⟨138, true, (454471/1000000)⟩, ⟨349, true, (496897/1000000)⟩, ⟨278, true, (324707/1000000)⟩, ⟨278, false, (494193/1000000)⟩, ⟨245, true, (413749/1000000)⟩, ⟨18, true, (406383/1000000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def kept21 : List Endpoint := [⟨126, true, (185129/1000000)⟩, ⟨569, true, (69691/200000)⟩, ⟨138, true, (454471/1000000)⟩, ⟨349, true, (496897/1000000)⟩, ⟨278, true, (324707/1000000)⟩, ⟨278, false, (494193/1000000)⟩, ⟨245, true, (413749/1000000)⟩, ⟨18, true, (406383/1000000)⟩, ⟨38, true, (62919/200000)⟩, ⟨13, true, (13943/40000)⟩, ⟨28, true, (288743/1000000)⟩, ⟨289, true, (177213/250000)⟩, ⟨128, true, (732329/1000000)⟩, ⟨249, true, (177213/250000)⟩, ⟨124, true, (732329/1000000)⟩, ⟨167, true, (132479/1000000)⟩, ⟨127, true, (24763/100000)⟩, ⟨17, true, (181601/1000000)⟩, ⟨157, true, (138683/1000000)⟩, ⟨247, false, (492283/1000000)⟩, ⟨789, false, (80357/250000)⟩, ⟨689, false, (58587/100000)⟩, ⟨168, false, (134531/250000)⟩, ⟨378, true, (54627/250000)⟩, ⟨169, true, (107591/1000000)⟩, ⟨679, true, (54501/500000)⟩, ⟨179, true, (97603/1000000)⟩, ⟨478, true, (107117/1000000)⟩, ⟨247, true, (327913/1000000)⟩, ⟨279, true, (197273/1000000)⟩, ⟨148, true, (4891/31250)⟩, ⟨248, true, (30153/250000)⟩, ⟨58, true, (394703/1000000)⟩, ⟨234, true, (1443/10000)⟩, ⟨235, true, (187143/500000)⟩, ⟨356, true, (94143/500000)⟩, ⟨389, false, (18668640983/27500000000)⟩, ⟨358, false, (412919/1000000)⟩, ⟨135, false, (42539/50000)⟩, ⟨349, false, (20150292241/25000000000)⟩, ⟨345, false, (412919/1000000)⟩, ⟨289, false, (874957/1000000)⟩, ⟨128, false, (1147881606843/1375000000000)⟩, ⟨259, false, (725737/1000000)⟩, ⟨125, false, (6211004471/7812500000)⟩, ⟨249, false, (874957/1000000)⟩, ⟨124, false, (217308648261/250000000000)⟩, ⟨123, false, (9886715151/15625000000)⟩, ⟨15, false, (494345719/781250000)⟩, ⟨14, false, (11621/15625)⟩, ⟨13, false, (494345719/781250000)⟩, ⟨35, false, (42539/50000)⟩, ⟨178, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (35930104669/125000000000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (35127678113/250000000000)⟩, ⟨379, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (587081/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (24975418271/50000000000)⟩, ⟨345, true, (7461/50000)⟩, ⟨267, true, (93/1000)⟩, ⟨129, true, (1129013247/10000000000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (279/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked21 : references state20 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 17, 18, 19, 22, 24, 25, 26, 28, 31, 32, 34, 35, 42, 46, 54, 57, 63, 68, 69, 70, 71, 73, 74, 75, 76, 77, 78, 79, 80, 81, 83, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118] = some kept21 := by decide +kernel

def steps21 : List Step := [⟨.polynomial 69, [70, 12, 31, 0, 46], ⟨268, true, (2601/25000)⟩⟩, ⟨.polynomial 84, [17, 0, 13, 67, 6], ⟨126, true, (94973/500000)⟩⟩, ⟨.polynomial 85, [68, 13, 1, 31, 7], ⟨269, true, (87463/500000)⟩⟩, ⟨.polynomial 6, [36, 60, 9, 66, 43], ⟨248, true, (125687/1000000)⟩⟩, ⟨.polynomial 70, [67, 60, 7, 61, 44], ⟨489, true, (6643/50000)⟩⟩, ⟨.polynomial 10, [14, 59, 80, 67, 53], ⟨139, true, (137517/1000000)⟩⟩, ⟨.polynomial 86, [20, 60, 73, 64, 50], ⟨149, true, (52811/500000)⟩⟩, ⟨.polynomial 71, [21, 59, 23, 37, 49], ⟨147, true, (128007/1000000)⟩⟩]
def state21 : List Endpoint := [⟨147, true, (128007/1000000)⟩, ⟨149, true, (52811/500000)⟩, ⟨139, true, (137517/1000000)⟩, ⟨489, true, (6643/50000)⟩, ⟨248, true, (125687/1000000)⟩, ⟨269, true, (87463/500000)⟩, ⟨126, true, (94973/500000)⟩, ⟨268, true, (2601/25000)⟩] ++ kept21
theorem checked21 : replayWithCorners facts clauses kept21 steps21 = some state21 := by
  decide +kernel

def steps22 : List Step := [⟨.polynomial 11, [20, 62, 75, 63, 52], ⟨189, true, (15811/125000)⟩⟩, ⟨.polynomial 12, [17, 66, 41, 72, 46], ⟨48, true, (19969/125000)⟩⟩, ⟨.polynomial 72, [73, 65, 12, 67, 47], ⟨148, true, (167097/1000000)⟩⟩, ⟨.polynomial 18, [37, 44, 70, 25, 5, 39, 56], ⟨137, true, (72737/500000)⟩⟩, ⟨.polynomial 87, [30, 8, 64, 18, 67, 40, 58], ⟨578, true, (34551/200000)⟩⟩, ⟨.polynomial 19, [65, 26, 4, 41, 39, 9, 59], ⟨789, true, (13767/100000)⟩⟩, ⟨.polynomial 73, [91, 26, 41, 94, 4, 30, 60], ⟨78, true, (135323/1000000)⟩⟩, ⟨.polynomial 24, [85, 3, 81, 79, 43, 76, 62], ⟨467, true, (142993/1000000)⟩⟩]
def state22 : List Endpoint := [⟨467, true, (142993/1000000)⟩, ⟨78, true, (135323/1000000)⟩, ⟨789, true, (13767/100000)⟩, ⟨578, true, (34551/200000)⟩, ⟨137, true, (72737/500000)⟩, ⟨148, true, (167097/1000000)⟩, ⟨48, true, (19969/125000)⟩, ⟨189, true, (15811/125000)⟩] ++ state21
theorem checked22 : replayWithCorners facts clauses state21 steps22 = some state22 := by
  decide +kernel

def steps23 : List Step := [⟨.polynomial 25, [82, 18, 20, 77, 15, 4, 63], ⟨678, true, (138441/1000000)⟩⟩, ⟨.polynomial 88, [29, 76, 8, 89, 84, 40, 58], ⟨137, true, (146369/1000000)⟩⟩, ⟨.polynomial 76, [51, 70, 46, 20, 90, 7, 60], ⟨347, true, (3913/15625)⟩⟩, ⟨.polynomial 30, [53, 71, 87, 21, 91, 74, 61], ⟨357, true, (188387/1000000)⟩⟩, ⟨.polynomial 89, [86, 11, 45, 32, 17, 72, 42], ⟨279, true, (200431/1000000)⟩⟩, ⟨.polynomial 78, [101, 4, 28, 87, 31, 36, 63], ⟨67, true, (53257/500000)⟩⟩, ⟨.polynomial 90, [74, 23, 9, 46, 77, 47, 43], ⟨157, true, (140517/1000000)⟩⟩, ⟨.polynomial 79, [101, 1, 83], ⟨37, true, (146257/500000)⟩⟩]
def state23 : List Endpoint := [⟨37, true, (146257/500000)⟩, ⟨157, true, (140517/1000000)⟩, ⟨67, true, (53257/500000)⟩, ⟨279, true, (200431/1000000)⟩, ⟨357, true, (188387/1000000)⟩, ⟨347, true, (3913/15625)⟩, ⟨137, true, (146369/1000000)⟩, ⟨678, true, (138441/1000000)⟩] ++ state22
theorem checked23 : replayWithCorners facts clauses state22 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.polynomial 91, [100, 2, 77], ⟨56, true, (146257/500000)⟩⟩, ⟨.polynomial 92, [101, 10, 12], ⟨58, true, (200539/500000)⟩⟩, ⟨.polynomial 80, [43, 11, 78], ⟨18, true, (102481/250000)⟩⟩, ⟨.polynomial 38, [100, 25, 88], ⟨123, true, (187973/500000)⟩⟩, ⟨.polynomial 40, [98, 94, 12], ⟨247, true, (328993/1000000)⟩⟩, ⟨.polynomial 93, [99, 74, 26], ⟨469, false, (607031/1000000)⟩⟩, ⟨.polynomial 43, [96, 29, 13], ⟨278, true, (335481/1000000)⟩⟩, ⟨.polynomial 45, [13, 54, 83], ⟨138, true, (457877/1000000)⟩⟩]
def state24 : List Endpoint := [⟨138, true, (457877/1000000)⟩, ⟨278, true, (335481/1000000)⟩, ⟨469, false, (607031/1000000)⟩, ⟨247, true, (328993/1000000)⟩, ⟨123, true, (187973/500000)⟩, ⟨18, true, (102481/250000)⟩, ⟨58, true, (200539/500000)⟩, ⟨56, true, (146257/500000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.polynomial 46, [24, 16, 47], ⟨146, true, (403479/1000000)⟩⟩, ⟨.polynomial 49, [48, 85, 16], ⟨168, true, (4549/12500)⟩⟩, ⟨.polynomial 52, [106, 53], ⟨234, true, (144741/1000000)⟩⟩, ⟨.polynomial 82, [36, 56], ⟨589, true, (29779/200000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [87, 71, 11, 114, 111, 30, 90], ⟨169, true, (21661/200000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [88, 17, 113, 13, 112, 31, 91], ⟨179, true, (48933/500000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,9, false⟩, [85, 99, 36, 111, 17, 97, 0], ⟨679, true, (21901/200000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 2,8, false⟩, [85, 6, 37, 109, 35, 51], ⟨268, true, (105817/1000000)⟩⟩]
def state25 : List Endpoint := [⟨268, true, (105817/1000000)⟩, ⟨679, true, (21901/200000)⟩, ⟨179, true, (48933/500000)⟩, ⟨169, true, (21661/200000)⟩, ⟨589, true, (29779/200000)⟩, ⟨234, true, (144741/1000000)⟩, ⟨168, true, (4549/12500)⟩, ⟨146, true, (403479/1000000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def kept26 : List Endpoint := [⟨268, true, (105817/1000000)⟩, ⟨679, true, (21901/200000)⟩, ⟨179, true, (48933/500000)⟩, ⟨169, true, (21661/200000)⟩, ⟨589, true, (29779/200000)⟩, ⟨234, true, (144741/1000000)⟩, ⟨168, true, (4549/12500)⟩, ⟨146, true, (403479/1000000)⟩, ⟨138, true, (457877/1000000)⟩, ⟨278, true, (335481/1000000)⟩, ⟨469, false, (607031/1000000)⟩, ⟨247, true, (328993/1000000)⟩, ⟨123, true, (187973/500000)⟩, ⟨18, true, (102481/250000)⟩, ⟨58, true, (200539/500000)⟩, ⟨157, true, (140517/1000000)⟩, ⟨279, true, (200431/1000000)⟩, ⟨357, true, (188387/1000000)⟩, ⟨347, true, (3913/15625)⟩, ⟨137, true, (146369/1000000)⟩, ⟨678, true, (138441/1000000)⟩, ⟨467, true, (142993/1000000)⟩, ⟨78, true, (135323/1000000)⟩, ⟨789, true, (13767/100000)⟩, ⟨148, true, (167097/1000000)⟩, ⟨147, true, (128007/1000000)⟩, ⟨149, true, (52811/500000)⟩, ⟨489, true, (6643/50000)⟩, ⟨248, true, (125687/1000000)⟩, ⟨126, true, (94973/500000)⟩, ⟨569, true, (69691/200000)⟩, ⟨278, false, (494193/1000000)⟩, ⟨245, true, (413749/1000000)⟩, ⟨13, true, (13943/40000)⟩, ⟨128, true, (732329/1000000)⟩, ⟨249, true, (177213/250000)⟩, ⟨124, true, (732329/1000000)⟩, ⟨127, true, (24763/100000)⟩, ⟨17, true, (181601/1000000)⟩, ⟨247, false, (492283/1000000)⟩, ⟨789, false, (80357/250000)⟩, ⟨235, true, (187143/500000)⟩, ⟨356, true, (94143/500000)⟩, ⟨389, false, (18668640983/27500000000)⟩, ⟨358, false, (412919/1000000)⟩, ⟨135, false, (42539/50000)⟩, ⟨349, false, (20150292241/25000000000)⟩, ⟨345, false, (412919/1000000)⟩, ⟨289, false, (874957/1000000)⟩, ⟨128, false, (1147881606843/1375000000000)⟩, ⟨259, false, (725737/1000000)⟩, ⟨125, false, (6211004471/7812500000)⟩, ⟨249, false, (874957/1000000)⟩, ⟨124, false, (217308648261/250000000000)⟩, ⟨123, false, (9886715151/15625000000)⟩, ⟨15, false, (494345719/781250000)⟩, ⟨14, false, (11621/15625)⟩, ⟨13, false, (494345719/781250000)⟩, ⟨35, false, (42539/50000)⟩, ⟨178, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (35930104669/125000000000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (35127678113/250000000000)⟩, ⟨379, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (587081/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (7461/50000)⟩, ⟨267, true, (93/1000)⟩, ⟨129, true, (1129013247/10000000000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (279/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked26 : references state25 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 17, 19, 20, 21, 22, 23, 24, 25, 26, 29, 32, 33, 35, 36, 38, 41, 45, 46, 49, 52, 53, 54, 56, 57, 59, 60, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120] = some kept26 := by decide +kernel

def steps26 : List Step := [⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [53, 7, 29, 76, 77, 70, 8], ⟨368, true, (66019/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 1,8, false⟩, [54, 8, 30, 77, 50, 25], ⟨168, false, (105313/200000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,8, false⟩, [55, 27, 39, 13, 79, 72, 10], ⟨378, true, (2311/10000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 8,9, true⟩, [42, 24, 75, 79, 51, 30, 43], ⟨689, false, (115999/200000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 6, 4,5, false⟩, [53, 10, 4, 33, 36, 69, 68], ⟨456, true, (59711/250000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 7, 2,4, true⟩, [54, 64, 14, 42, 58, 33], ⟨247, false, (238641/500000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 7, 4,1, false⟩, [55, 65, 15, 43, 42, 30], ⟨147, true, (131147/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 7, 4,9, false⟩, [56, 66, 16, 44, 42, 33, 34], ⟨479, true, (180901/1000000)⟩⟩]
def state26 : List Endpoint := [⟨479, true, (180901/1000000)⟩, ⟨147, true, (131147/1000000)⟩, ⟨247, false, (238641/500000)⟩, ⟨456, true, (59711/250000)⟩, ⟨689, false, (115999/200000)⟩, ⟨378, true, (2311/10000)⟩, ⟨168, false, (105313/200000)⟩, ⟨368, true, (66019/500000)⟩] ++ kept26
theorem checked26 : replayWithCorners facts clauses kept26 steps26 = some state26 := by
  decide +kernel

def steps27 : List Step := [⟨.barycentric ⟨(2,8,7), 6, 0,1, true⟩, [39, 28, 8, 80, 94, 46, 21], ⟨16, true, (171611/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 4,8, true⟩, [54, 24, 28, 26, 79, 73, 33], ⟨478, true, (109407/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,9), 7, 0,1, true⟩, [53, 33, 76, 7, 43, 23, 91], ⟨17, true, (94123/500000)⟩⟩, ⟨.barycentric ⟨(3,8,9), 7, 2,1, true⟩, [54, 34, 77, 8, 23, 45, 84], ⟨127, true, (251103/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,9), 7, 1,6, false⟩, [55, 35, 78, 9, 80, 18, 15], ⟨167, true, (33831/250000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 8,9, true⟩, [23, 14, 5, 34, 40, 9], ⟨789, false, (39347/125000)⟩⟩, ⟨.barycentric ⟨(1,6,8), 7, 5,9, false⟩, [12, 34, 73, 1, 75, 44, 18], ⟨579, true, (76241/500000)⟩⟩, ⟨.polynomial 55, [87, 2], ⟨124, true, (367587/500000)⟩⟩]
def state27 : List Endpoint := [⟨124, true, (367587/500000)⟩, ⟨579, true, (76241/500000)⟩, ⟨789, false, (39347/125000)⟩, ⟨167, true, (33831/250000)⟩, ⟨127, true, (251103/1000000)⟩, ⟨17, true, (94123/500000)⟩, ⟨478, true, (109407/1000000)⟩, ⟨16, true, (171611/1000000)⟩] ++ state26
theorem checked27 : replayWithCorners facts clauses state26 steps27 = some state27 := by
  decide +kernel

def steps28 : List Step := [⟨.polynomial 57, [88, 3], ⟨128, true, (367587/500000)⟩⟩, ⟨.polynomial 83, [89, 18], ⟨289, true, (141871/200000)⟩⟩, ⟨.polynomial 58, [103, 98, 18], ⟨28, true, (291817/1000000)⟩⟩, ⟨.polynomial 0, [103, 10, 87], ⟨13, true, (357611/1000000)⟩⟩, ⟨.polynomial 59, [104, 100, 19], ⟨38, true, (159019/500000)⟩⟩, ⟨.polynomial 60, [10, 43, 80], ⟨18, true, (416569/1000000)⟩⟩, ⟨.polynomial 1, [98, 97, 17], ⟨245, true, (106211/250000)⟩⟩, ⟨.polynomial 94, [34, 39, 15], ⟨249, true, (28413/40000)⟩⟩]
def state28 : List Endpoint := [⟨249, true, (28413/40000)⟩, ⟨245, true, (106211/250000)⟩, ⟨18, true, (416569/1000000)⟩, ⟨38, true, (159019/500000)⟩, ⟨13, true, (357611/1000000)⟩, ⟨28, true, (291817/1000000)⟩, ⟨289, true, (141871/200000)⟩, ⟨128, true, (367587/500000)⟩] ++ state27
theorem checked28 : replayWithCorners facts clauses state27 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.polynomial 63, [73, 12, 83], ⟨278, false, (3067/6250)⟩⟩, ⟨.polynomial 64, [97, 25, 45], ⟨278, true, (168629/500000)⟩⟩, ⟨.polynomial 95, [44, 45, 19], ⟨134, true, (131987/250000)⟩⟩, ⟨.polynomial 65, [45, 93, 19], ⟨349, true, (524333/1000000)⟩⟩, ⟨.polynomial 66, [47, 25, 87], ⟨138, true, (470469/1000000)⟩⟩, ⟨.polynomial 67, [89, 14, 30], ⟨569, true, (354987/1000000)⟩⟩, ⟨.polynomial 68, [14, 102, 106, 18, 24], ⟨126, true, (192179/1000000)⟩⟩, ⟨.polynomial 69, [107, 14, 59, 0, 84], ⟨268, true, (26611/250000)⟩⟩]
def state29 : List Endpoint := [⟨268, true, (26611/250000)⟩, ⟨126, true, (192179/1000000)⟩, ⟨569, true, (354987/1000000)⟩, ⟨138, true, (470469/1000000)⟩, ⟨349, true, (524333/1000000)⟩, ⟨134, true, (131987/250000)⟩, ⟨278, true, (168629/500000)⟩, ⟨278, false, (3067/6250)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def kept30 : List Endpoint := [⟨268, true, (26611/250000)⟩, ⟨569, true, (354987/1000000)⟩, ⟨138, true, (470469/1000000)⟩, ⟨349, true, (524333/1000000)⟩, ⟨134, true, (131987/250000)⟩, ⟨278, true, (168629/500000)⟩, ⟨278, false, (3067/6250)⟩, ⟨249, true, (28413/40000)⟩, ⟨245, true, (106211/250000)⟩, ⟨18, true, (416569/1000000)⟩, ⟨38, true, (159019/500000)⟩, ⟨13, true, (357611/1000000)⟩, ⟨28, true, (291817/1000000)⟩, ⟨289, true, (141871/200000)⟩, ⟨128, true, (367587/500000)⟩, ⟨124, true, (367587/500000)⟩, ⟨789, false, (39347/125000)⟩, ⟨167, true, (33831/250000)⟩, ⟨127, true, (251103/1000000)⟩, ⟨17, true, (94123/500000)⟩, ⟨478, true, (109407/1000000)⟩, ⟨16, true, (171611/1000000)⟩, ⟨479, true, (180901/1000000)⟩, ⟨247, false, (238641/500000)⟩, ⟨689, false, (115999/200000)⟩, ⟨378, true, (2311/10000)⟩, ⟨168, false, (105313/200000)⟩, ⟨679, true, (21901/200000)⟩, ⟨179, true, (48933/500000)⟩, ⟨169, true, (21661/200000)⟩, ⟨234, true, (144741/1000000)⟩, ⟨247, true, (328993/1000000)⟩, ⟨58, true, (200539/500000)⟩, ⟨157, true, (140517/1000000)⟩, ⟨279, true, (200431/1000000)⟩, ⟨148, true, (167097/1000000)⟩, ⟨235, true, (187143/500000)⟩, ⟨356, true, (94143/500000)⟩, ⟨389, false, (18668640983/27500000000)⟩, ⟨358, false, (412919/1000000)⟩, ⟨135, false, (42539/50000)⟩, ⟨349, false, (20150292241/25000000000)⟩, ⟨345, false, (412919/1000000)⟩, ⟨289, false, (874957/1000000)⟩, ⟨128, false, (1147881606843/1375000000000)⟩, ⟨259, false, (725737/1000000)⟩, ⟨125, false, (6211004471/7812500000)⟩, ⟨249, false, (874957/1000000)⟩, ⟨124, false, (217308648261/250000000000)⟩, ⟨123, false, (9886715151/15625000000)⟩, ⟨15, false, (494345719/781250000)⟩, ⟨14, false, (11621/15625)⟩, ⟨13, false, (494345719/781250000)⟩, ⟨35, false, (42539/50000)⟩, ⟨178, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (35930104669/125000000000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (35127678113/250000000000)⟩, ⟨379, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (587081/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (7461/50000)⟩, ⟨267, true, (93/1000)⟩, ⟨129, true, (1129013247/10000000000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (279/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked30 : references state29 [0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 18, 19, 20, 21, 22, 23, 24, 26, 28, 29, 30, 33, 34, 35, 37, 43, 46, 47, 48, 56, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118] = some kept30 := by decide +kernel

def steps30 : List Step := [⟨.polynomial 84, [18, 0, 14, 67, 6], ⟨126, true, (48449/250000)⟩⟩, ⟨.polynomial 85, [68, 14, 1, 35, 7], ⟨269, true, (177911/1000000)⟩⟩, ⟨.polynomial 6, [32, 61, 10, 67, 44], ⟨248, true, (25657/200000)⟩⟩, ⟨.polynomial 70, [68, 61, 6, 62, 45], ⟨489, true, (139039/1000000)⟩⟩, ⟨.polynomial 10, [15, 60, 80, 68, 54], ⟨139, true, (27769/200000)⟩⟩, ⟨.polynomial 86, [20, 61, 73, 65, 51], ⟨149, true, (52977/500000)⟩⟩, ⟨.polynomial 71, [21, 60, 24, 41, 50], ⟨147, true, (132159/1000000)⟩⟩, ⟨.polynomial 11, [21, 63, 75, 64, 53], ⟨189, true, (6341/50000)⟩⟩]
def state30 : List Endpoint := [⟨189, true, (6341/50000)⟩, ⟨147, true, (132159/1000000)⟩, ⟨149, true, (52977/500000)⟩, ⟨139, true, (27769/200000)⟩, ⟨489, true, (139039/1000000)⟩, ⟨248, true, (25657/200000)⟩, ⟨269, true, (177911/1000000)⟩, ⟨126, true, (48449/250000)⟩] ++ kept30
theorem checked30 : replayWithCorners facts clauses kept30 steps30 = some state30 := by
  decide +kernel

def steps31 : List Step := [⟨.polynomial 12, [18, 67, 40, 73, 47], ⟨48, true, (161963/1000000)⟩⟩, ⟨.polynomial 72, [74, 66, 11, 68, 48], ⟨148, true, (1707/10000)⟩⟩, ⟨.polynomial 18, [38, 40, 71, 25, 5, 41, 57], ⟨137, true, (146539/1000000)⟩⟩, ⟨.polynomial 87, [44, 8, 65, 19, 68, 42, 59], ⟨578, true, (21873/125000)⟩⟩, ⟨.polynomial 19, [66, 19, 4, 43, 40, 9, 60], ⟨789, true, (138441/1000000)⟩⟩, ⟨.polynomial 73, [91, 27, 33, 94, 4, 31, 61], ⟨78, true, (137149/1000000)⟩⟩, ⟨.polynomial 24, [85, 3, 81, 18, 45, 77, 63], ⟨467, true, (147489/1000000)⟩⟩, ⟨.polynomial 25, [82, 17, 20, 78, 15, 4, 64], ⟨678, true, (143369/1000000)⟩⟩]
def state31 : List Endpoint := [⟨678, true, (143369/1000000)⟩, ⟨467, true, (147489/1000000)⟩, ⟨78, true, (137149/1000000)⟩, ⟨789, true, (138441/1000000)⟩, ⟨578, true, (21873/125000)⟩, ⟨137, true, (146539/1000000)⟩, ⟨148, true, (1707/10000)⟩, ⟨48, true, (161963/1000000)⟩] ++ state30
theorem checked31 : replayWithCorners facts clauses state30 steps31 = some state31 := by
  decide +kernel

def steps32 : List Step := [⟨.polynomial 88, [30, 77, 8, 89, 84, 41, 59], ⟨137, true, (74201/500000)⟩⟩, ⟨.polynomial 76, [47, 71, 48, 19, 90, 7, 61], ⟨347, true, (129289/500000)⟩⟩, ⟨.polynomial 30, [54, 72, 87, 20, 91, 75, 62], ⟨357, true, (190169/1000000)⟩⟩, ⟨.polynomial 89, [86, 11, 46, 33, 17, 73, 45], ⟨279, true, (51677/250000)⟩⟩, ⟨.polynomial 78, [101, 4, 29, 87, 32, 37, 64], ⟨67, true, (1371/12500)⟩⟩, ⟨.polynomial 90, [75, 22, 9, 50, 78, 48, 45], ⟨157, true, (71933/500000)⟩⟩, ⟨.polynomial 79, [101, 1, 84], ⟨37, true, (924/3125)⟩⟩, ⟨.polynomial 91, [100, 2, 78], ⟨56, true, (924/3125)⟩⟩]
def state32 : List Endpoint := [⟨56, true, (924/3125)⟩, ⟨37, true, (924/3125)⟩, ⟨157, true, (71933/500000)⟩, ⟨67, true, (1371/12500)⟩, ⟨279, true, (51677/250000)⟩, ⟨357, true, (190169/1000000)⟩, ⟨347, true, (129289/500000)⟩, ⟨137, true, (74201/500000)⟩] ++ state31
theorem checked32 : replayWithCorners facts clauses state31 steps32 = some state32 := by
  decide +kernel

def steps33 : List Step := [⟨.polynomial 92, [101, 10, 12], ⟨58, true, (405133/1000000)⟩⟩, ⟨.polynomial 80, [44, 11, 79], ⟨18, true, (83679/200000)⟩⟩, ⟨.polynomial 40, [97, 93, 11], ⟨247, true, (333489/1000000)⟩⟩, ⟨.polynomial 41, [0, 7, 49], ⟨249, true, (360549/500000)⟩⟩, ⟨.polynomial 41, [1, 75, 8], ⟨479, false, (8369/25000)⟩⟩, ⟨.polynomial 43, [96, 29, 13], ⟨278, true, (342813/1000000)⟩⟩, ⟨.polynomial 45, [13, 55, 84], ⟨138, true, (236251/500000)⟩⟩, ⟨.polynomial 46, [24, 16, 48], ⟨146, true, (103743/250000)⟩⟩]
def state33 : List Endpoint := [⟨146, true, (103743/250000)⟩, ⟨138, true, (236251/500000)⟩, ⟨278, true, (342813/1000000)⟩, ⟨479, false, (8369/25000)⟩, ⟨249, true, (360549/500000)⟩, ⟨247, true, (333489/1000000)⟩, ⟨18, true, (83679/200000)⟩, ⟨58, true, (405133/1000000)⟩] ++ state32
theorem checked33 : replayWithCorners facts clauses state32 steps33 = some state33 := by
  decide +kernel

def steps34 : List Step := [⟨.polynomial 49, [49, 86, 16], ⟨168, true, (371693/1000000)⟩⟩, ⟨.polynomial 52, [106, 56], ⟨234, true, (4651/31250)⟩⟩, ⟨.polynomial 82, [35, 58], ⟨589, true, (6149/40000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [88, 72, 11, 114, 111, 30, 91], ⟨169, true, (27233/250000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [89, 17, 113, 13, 112, 31, 92], ⟨179, true, (98011/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,8, true⟩, [89, 100, 58, 116, 28, 102, 27], ⟨468, true, (22911/200000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,9, false⟩, [87, 101, 37, 112, 18, 99, 1], ⟨679, true, (110449/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 2,8, false⟩, [87, 7, 38, 110, 36, 53], ⟨268, true, (107257/1000000)⟩⟩]
def state34 : List Endpoint := [⟨268, true, (107257/1000000)⟩, ⟨679, true, (110449/1000000)⟩, ⟨468, true, (22911/200000)⟩, ⟨179, true, (98011/1000000)⟩, ⟨169, true, (27233/250000)⟩, ⟨589, true, (6149/40000)⟩, ⟨234, true, (4651/31250)⟩, ⟨168, true, (371693/1000000)⟩] ++ state33
theorem checked34 : replayWithCorners facts clauses state33 steps34 = some state34 := by
  decide +kernel

def kept35 : List Endpoint := [⟨268, true, (107257/1000000)⟩, ⟨679, true, (110449/1000000)⟩, ⟨468, true, (22911/200000)⟩, ⟨179, true, (98011/1000000)⟩, ⟨169, true, (27233/250000)⟩, ⟨589, true, (6149/40000)⟩, ⟨234, true, (4651/31250)⟩, ⟨168, true, (371693/1000000)⟩, ⟨146, true, (103743/250000)⟩, ⟨138, true, (236251/500000)⟩, ⟨278, true, (342813/1000000)⟩, ⟨479, false, (8369/25000)⟩, ⟨249, true, (360549/500000)⟩, ⟨247, true, (333489/1000000)⟩, ⟨18, true, (83679/200000)⟩, ⟨58, true, (405133/1000000)⟩, ⟨157, true, (71933/500000)⟩, ⟨279, true, (51677/250000)⟩, ⟨357, true, (190169/1000000)⟩, ⟨347, true, (129289/500000)⟩, ⟨137, true, (74201/500000)⟩, ⟨678, true, (143369/1000000)⟩, ⟨467, true, (147489/1000000)⟩, ⟨78, true, (137149/1000000)⟩, ⟨789, true, (138441/1000000)⟩, ⟨148, true, (1707/10000)⟩, ⟨147, true, (132159/1000000)⟩, ⟨149, true, (52977/500000)⟩, ⟨489, true, (139039/1000000)⟩, ⟨248, true, (25657/200000)⟩, ⟨126, true, (48449/250000)⟩, ⟨569, true, (354987/1000000)⟩, ⟨278, false, (3067/6250)⟩, ⟨245, true, (106211/250000)⟩, ⟨13, true, (357611/1000000)⟩, ⟨128, true, (367587/500000)⟩, ⟨789, false, (39347/125000)⟩, ⟨127, true, (251103/1000000)⟩, ⟨17, true, (94123/500000)⟩, ⟨247, false, (238641/500000)⟩, ⟨235, true, (187143/500000)⟩, ⟨356, true, (94143/500000)⟩, ⟨389, false, (18668640983/27500000000)⟩, ⟨358, false, (412919/1000000)⟩, ⟨135, false, (42539/50000)⟩, ⟨349, false, (20150292241/25000000000)⟩, ⟨345, false, (412919/1000000)⟩, ⟨289, false, (874957/1000000)⟩, ⟨128, false, (1147881606843/1375000000000)⟩, ⟨259, false, (725737/1000000)⟩, ⟨125, false, (6211004471/7812500000)⟩, ⟨249, false, (874957/1000000)⟩, ⟨124, false, (217308648261/250000000000)⟩, ⟨123, false, (9886715151/15625000000)⟩, ⟨15, false, (494345719/781250000)⟩, ⟨14, false, (11621/15625)⟩, ⟨13, false, (494345719/781250000)⟩, ⟨35, false, (42539/50000)⟩, ⟨178, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (35930104669/125000000000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (35127678113/250000000000)⟩, ⟨379, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (587081/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (7461/50000)⟩, ⟨267, true, (93/1000)⟩, ⟨129, true, (1129013247/10000000000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (279/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked35 : references state34 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 18, 20, 21, 22, 23, 24, 25, 26, 27, 30, 33, 34, 36, 37, 39, 41, 46, 48, 51, 54, 56, 58, 59, 63, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121] = some kept35 := by decide +kernel

def steps35 : List Step := [⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [52, 8, 30, 75, 76, 69, 9], ⟨368, true, (133603/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,8, false⟩, [53, 27, 38, 14, 77, 70, 10], ⟨378, true, (238599/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 1,8, false⟩, [54, 28, 39, 15, 50, 27], ⟨178, false, (224063/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 4,9, true⟩, [42, 25, 74, 78, 54, 14], ⟨469, false, (59921/100000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 1,8, false⟩, [43, 26, 75, 79, 52, 29, 1], ⟨168, false, (103977/200000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 8,9, true⟩, [44, 27, 76, 80, 52, 33, 41], ⟨689, false, (17757/31250)⟩⟩, ⟨.barycentric ⟨(2,8,1), 6, 4,5, false⟩, [54, 13, 6, 36, 39, 70, 69], ⟨456, true, (61713/250000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 7, 2,4, true⟩, [55, 65, 17, 44, 59, 36], ⟨247, false, (236181/500000)⟩⟩]
def state35 : List Endpoint := [⟨247, false, (236181/500000)⟩, ⟨456, true, (61713/250000)⟩, ⟨689, false, (17757/31250)⟩, ⟨168, false, (103977/200000)⟩, ⟨469, false, (59921/100000)⟩, ⟨178, false, (224063/1000000)⟩, ⟨378, true, (238599/1000000)⟩, ⟨368, true, (133603/1000000)⟩] ++ kept35
theorem checked35 : replayWithCorners facts clauses kept35 steps35 = some state35 := by
  decide +kernel

def steps36 : List Step := [⟨.barycentric ⟨(2,8,1), 7, 4,9, false⟩, [56, 66, 18, 45, 20, 35, 36], ⟨479, true, (184433/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,7), 6, 0,1, true⟩, [41, 30, 9, 80, 94, 47, 23], ⟨16, true, (87743/500000)⟩⟩, ⟨.barycentric ⟨(2,8,7), 6, 2,1, true⟩, [42, 31, 10, 81, 47, 45], ⟨126, true, (48553/250000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 4,8, true⟩, [55, 27, 31, 29, 80, 74, 36], ⟨478, true, (110367/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,9), 7, 0,1, true⟩, [54, 36, 77, 10, 46, 26, 92], ⟨17, true, (191539/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,9), 7, 1,6, false⟩, [55, 37, 78, 11, 80, 20, 17], ⟨167, true, (136779/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 8,9, true⟩, [10, 15, 5, 36, 42, 8], ⟨789, false, (297997/1000000)⟩⟩, ⟨.barycentric ⟨(1,6,8), 7, 5,9, false⟩, [10, 36, 73, 1, 75, 46, 20], ⟨579, true, (77921/500000)⟩⟩]
def state36 : List Endpoint := [⟨579, true, (77921/500000)⟩, ⟨789, false, (297997/1000000)⟩, ⟨167, true, (136779/1000000)⟩, ⟨17, true, (191539/1000000)⟩, ⟨478, true, (110367/1000000)⟩, ⟨126, true, (48553/250000)⟩, ⟨16, true, (87743/500000)⟩, ⟨479, true, (184433/1000000)⟩] ++ state35
theorem checked36 : replayWithCorners facts clauses state35 steps36 = some state36 := by
  decide +kernel

def steps37 : List Step := [⟨.barycentric ⟨(6,8,9), 7, 2,1, true⟩, [10, 40, 17, 37, 5, 51, 88], ⟨127, true, (126833/500000)⟩⟩, ⟨.polynomial 55, [88, 3], ⟨124, true, (736629/1000000)⟩⟩, ⟨.polynomial 57, [89, 4], ⟨128, true, (736629/1000000)⟩⟩, ⟨.polynomial 58, [103, 98, 19], ⟨28, true, (293257/1000000)⟩⟩, ⟨.polynomial 0, [103, 10, 87], ⟨13, true, (180743/500000)⟩⟩, ⟨.polynomial 59, [104, 100, 20], ⟨38, true, (319603/1000000)⟩⟩, ⟨.polynomial 60, [9, 45, 80], ⟨18, true, (52711/125000)⟩⟩, ⟨.polynomial 1, [98, 97, 16], ⟨245, true, (108213/250000)⟩⟩]
def state37 : List Endpoint := [⟨245, true, (108213/250000)⟩, ⟨18, true, (52711/125000)⟩, ⟨38, true, (319603/1000000)⟩, ⟨13, true, (180743/500000)⟩, ⟨28, true, (293257/1000000)⟩, ⟨128, true, (736629/1000000)⟩, ⟨124, true, (736629/1000000)⟩, ⟨127, true, (126833/500000)⟩] ++ state36
theorem checked37 : replayWithCorners facts clauses state36 steps37 = some state37 := by
  decide +kernel

def steps38 : List Step := [⟨.polynomial 94, [37, 41, 15], ⟨249, true, (72463/100000)⟩⟩, ⟨.polynomial 94, [76, 38, 16], ⟨279, false, (71407/200000)⟩⟩, ⟨.polynomial 63, [74, 9, 84], ⟨278, false, (488157/1000000)⟩⟩, ⟨.polynomial 64, [98, 27, 48], ⟨278, true, (171813/500000)⟩⟩, ⟨.polynomial 65, [47, 93, 19], ⟨349, true, (536011/1000000)⟩⟩, ⟨.polynomial 66, [49, 27, 87], ⟨138, true, (480001/1000000)⟩⟩, ⟨.polynomial 67, [89, 14, 31], ⟨569, true, (359291/1000000)⟩⟩, ⟨.polynomial 68, [13, 102, 106, 14, 23], ⟨126, true, (48743/250000)⟩⟩]
def state38 : List Endpoint := [⟨126, true, (48743/250000)⟩, ⟨569, true, (359291/1000000)⟩, ⟨138, true, (480001/1000000)⟩, ⟨349, true, (536011/1000000)⟩, ⟨278, true, (171813/500000)⟩, ⟨278, false, (488157/1000000)⟩, ⟨279, false, (71407/200000)⟩, ⟨249, true, (72463/100000)⟩] ++ state37
theorem checked38 : replayWithCorners facts clauses state37 steps38 = some state38 := by
  decide +kernel

def kept39 : List Endpoint := [⟨126, true, (48743/250000)⟩, ⟨569, true, (359291/1000000)⟩, ⟨138, true, (480001/1000000)⟩, ⟨349, true, (536011/1000000)⟩, ⟨278, true, (171813/500000)⟩, ⟨278, false, (488157/1000000)⟩, ⟨279, false, (71407/200000)⟩, ⟨249, true, (72463/100000)⟩, ⟨245, true, (108213/250000)⟩, ⟨18, true, (52711/125000)⟩, ⟨38, true, (319603/1000000)⟩, ⟨13, true, (180743/500000)⟩, ⟨28, true, (293257/1000000)⟩, ⟨128, true, (736629/1000000)⟩, ⟨124, true, (736629/1000000)⟩, ⟨127, true, (126833/500000)⟩, ⟨789, false, (297997/1000000)⟩, ⟨167, true, (136779/1000000)⟩, ⟨17, true, (191539/1000000)⟩, ⟨478, true, (110367/1000000)⟩, ⟨16, true, (87743/500000)⟩, ⟨479, true, (184433/1000000)⟩, ⟨247, false, (236181/500000)⟩, ⟨689, false, (17757/31250)⟩, ⟨168, false, (103977/200000)⟩, ⟨378, true, (238599/1000000)⟩, ⟨679, true, (110449/1000000)⟩, ⟨468, true, (22911/200000)⟩, ⟨179, true, (98011/1000000)⟩, ⟨169, true, (27233/250000)⟩, ⟨234, true, (4651/31250)⟩, ⟨247, true, (333489/1000000)⟩, ⟨58, true, (405133/1000000)⟩, ⟨157, true, (71933/500000)⟩, ⟨279, true, (51677/250000)⟩, ⟨137, true, (74201/500000)⟩, ⟨148, true, (1707/10000)⟩, ⟨248, true, (25657/200000)⟩, ⟨235, true, (187143/500000)⟩, ⟨356, true, (94143/500000)⟩, ⟨389, false, (18668640983/27500000000)⟩, ⟨358, false, (412919/1000000)⟩, ⟨135, false, (42539/50000)⟩, ⟨349, false, (20150292241/25000000000)⟩, ⟨345, false, (412919/1000000)⟩, ⟨289, false, (874957/1000000)⟩, ⟨128, false, (1147881606843/1375000000000)⟩, ⟨259, false, (725737/1000000)⟩, ⟨125, false, (6211004471/7812500000)⟩, ⟨249, false, (874957/1000000)⟩, ⟨124, false, (217308648261/250000000000)⟩, ⟨123, false, (9886715151/15625000000)⟩, ⟨15, false, (494345719/781250000)⟩, ⟨14, false, (11621/15625)⟩, ⟨13, false, (494345719/781250000)⟩, ⟨35, false, (42539/50000)⟩, ⟨178, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (35930104669/125000000000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (35127678113/250000000000)⟩, ⟨379, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (587081/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (7461/50000)⟩, ⟨267, true, (93/1000)⟩, ⟨129, true, (1129013247/10000000000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (279/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked39 : references state38 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17, 18, 19, 20, 22, 23, 24, 26, 27, 30, 33, 34, 35, 36, 38, 45, 47, 48, 49, 52, 57, 61, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117] = some kept39 := by decide +kernel

def steps39 : List Step := [⟨.polynomial 69, [73, 13, 37, 0, 50], ⟨268, true, (107587/1000000)⟩⟩, ⟨.polynomial 96, [74, 35, 8, 70, 23], ⟨269, true, (45841/250000)⟩⟩, ⟨.polynomial 84, [17, 1, 15, 71, 7], ⟨126, true, (196243/1000000)⟩⟩, ⟨.polynomial 6, [33, 64, 11, 70, 47], ⟨248, true, (13101/100000)⟩⟩, ⟨.polynomial 70, [71, 64, 7, 65, 48], ⟨489, true, (141669/1000000)⟩⟩, ⟨.polynomial 10, [16, 63, 83, 71, 57], ⟨139, true, (27883/200000)⟩⟩, ⟨.polynomial 71, [20, 62, 21, 42, 52], ⟨147, true, (133929/1000000)⟩⟩, ⟨.polynomial 11, [20, 65, 77, 66, 55], ⟨189, true, (126991/1000000)⟩⟩]
def state39 : List Endpoint := [⟨189, true, (126991/1000000)⟩, ⟨147, true, (133929/1000000)⟩, ⟨139, true, (27883/200000)⟩, ⟨489, true, (141669/1000000)⟩, ⟨248, true, (13101/100000)⟩, ⟨126, true, (196243/1000000)⟩, ⟨269, true, (45841/250000)⟩, ⟨268, true, (107587/1000000)⟩] ++ kept39
theorem checked39 : replayWithCorners facts clauses kept39 steps39 = some state39 := by
  decide +kernel

def steps40 : List Step := [⟨.polynomial 97, [39, 34, 77, 29, 14], ⟨467, true, (30241/200000)⟩⟩, ⟨.polynomial 12, [19, 70, 41, 76, 50], ⟨48, true, (163229/1000000)⟩⟩, ⟨.polynomial 72, [77, 69, 12, 71, 51], ⟨148, true, (172847/1000000)⟩⟩, ⟨.polynomial 16, [18, 69, 81, 71, 58], ⟨149, true, (4293/40000)⟩⟩, ⟨.polynomial 87, [45, 8, 68, 20, 71, 43, 62], ⟨578, true, (178273/1000000)⟩⟩, ⟨.polynomial 19, [69, 20, 5, 44, 41, 9, 63], ⟨789, true, (141021/1000000)⟩⟩, ⟨.polynomial 98, [41, 97, 91, 28, 4, 11, 60], ⟨46, true, (133193/1000000)⟩⟩, ⟨.polynomial 73, [95, 28, 34, 98, 5, 30, 65], ⟨78, true, (27651/200000)⟩⟩]
def state40 : List Endpoint := [⟨78, true, (27651/200000)⟩, ⟨46, true, (133193/1000000)⟩, ⟨789, true, (141021/1000000)⟩, ⟨578, true, (178273/1000000)⟩, ⟨149, true, (4293/40000)⟩, ⟨148, true, (172847/1000000)⟩, ⟨48, true, (163229/1000000)⟩, ⟨467, true, (30241/200000)⟩] ++ state39
theorem checked40 : replayWithCorners facts clauses state39 steps40 = some state40 := by
  decide +kernel

def steps41 : List Step := [⟨.polynomial 25, [85, 18, 20, 81, 15, 51, 67], ⟨678, true, (146287/1000000)⟩⟩, ⟨.polynomial 88, [30, 80, 9, 92, 87, 42, 62], ⟨137, true, (74789/500000)⟩⟩, ⟨.polynomial 76, [48, 74, 49, 20, 93, 7, 64], ⟨347, true, (266093/1000000)⟩⟩, ⟨.polynomial 30, [57, 75, 90, 21, 94, 78, 65], ⟨357, true, (191231/1000000)⟩⟩, ⟨.polynomial 89, [89, 12, 46, 33, 18, 76, 44], ⟨279, true, (106007/500000)⟩⟩, ⟨.polynomial 78, [104, 4, 30, 90, 33, 38, 67], ⟨67, true, (2783/25000)⟩⟩, ⟨.polynomial 90, [78, 23, 9, 51, 81, 48, 45], ⟨157, true, (148851/1000000)⟩⟩, ⟨.polynomial 35, [105, 8, 96], ⟨24, true, (319193/1000000)⟩⟩]
def state41 : List Endpoint := [⟨24, true, (319193/1000000)⟩, ⟨157, true, (148851/1000000)⟩, ⟨67, true, (2783/25000)⟩, ⟨279, true, (106007/500000)⟩, ⟨357, true, (191231/1000000)⟩, ⟨347, true, (266093/1000000)⟩, ⟨137, true, (74789/500000)⟩, ⟨678, true, (146287/1000000)⟩] ++ state40
theorem checked41 : replayWithCorners facts clauses state40 steps41 = some state41 := by
  decide +kernel

def steps42 : List Step := [⟨.polynomial 79, [105, 2, 88], ⟨37, true, (7433/25000)⟩⟩, ⟨.polynomial 91, [104, 3, 82], ⟨56, true, (7433/25000)⟩⟩, ⟨.polynomial 92, [105, 10, 13], ⟨58, true, (51191/125000)⟩⟩, ⟨.polynomial 80, [45, 11, 83], ⟨18, true, (211397/500000)⟩⟩, ⟨.polynomial 40, [101, 97, 19], ⟨247, true, (67441/200000)⟩⟩, ⟨.polynomial 41, [0, 8, 50], ⟨249, true, (183413/250000)⟩⟩, ⟨.polynomial 41, [1, 79, 9], ⟨479, false, (162869/500000)⟩⟩, ⟨.polynomial 43, [100, 30, 14], ⟨278, true, (173437/500000)⟩⟩]
def state42 : List Endpoint := [⟨278, true, (173437/500000)⟩, ⟨479, false, (162869/500000)⟩, ⟨249, true, (183413/250000)⟩, ⟨247, true, (67441/200000)⟩, ⟨18, true, (211397/500000)⟩, ⟨58, true, (51191/125000)⟩, ⟨56, true, (7433/25000)⟩, ⟨37, true, (7433/25000)⟩] ++ state41
theorem checked42 : replayWithCorners facts clauses state41 steps42 = some state42 := by
  decide +kernel

def steps43 : List Step := [⟨.polynomial 45, [14, 57, 88], ⟨138, true, (481177/1000000)⟩⟩, ⟨.polynomial 46, [26, 24, 50], ⟨146, true, (421913/1000000)⟩⟩, ⟨.polynomial 49, [51, 90, 17], ⟨168, true, (188033/500000)⟩⟩, ⟨.polynomial 52, [110, 57], ⟨234, true, (75087/500000)⟩⟩, ⟨.polynomial 82, [37, 59], ⟨589, true, (159723/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [92, 76, 11, 118, 115, 31, 95], ⟨169, true, (5461/50000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [93, 18, 117, 13, 116, 32, 96], ⟨179, true, (98073/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,8, true⟩, [93, 104, 59, 120, 29, 106, 28], ⟨468, true, (115057/1000000)⟩⟩]
def state43 : List Endpoint := [⟨468, true, (115057/1000000)⟩, ⟨179, true, (98073/1000000)⟩, ⟨169, true, (5461/50000)⟩, ⟨589, true, (159723/1000000)⟩, ⟨234, true, (75087/500000)⟩, ⟨168, true, (188033/500000)⟩, ⟨146, true, (421913/1000000)⟩, ⟨138, true, (481177/1000000)⟩] ++ state42
theorem checked43 : replayWithCorners facts clauses state42 steps43 = some state43 := by
  decide +kernel

def kept44 : List Endpoint := [⟨468, true, (115057/1000000)⟩, ⟨179, true, (98073/1000000)⟩, ⟨169, true, (5461/50000)⟩, ⟨589, true, (159723/1000000)⟩, ⟨234, true, (75087/500000)⟩, ⟨168, true, (188033/500000)⟩, ⟨146, true, (421913/1000000)⟩, ⟨138, true, (481177/1000000)⟩, ⟨278, true, (173437/500000)⟩, ⟨479, false, (162869/500000)⟩, ⟨249, true, (183413/250000)⟩, ⟨247, true, (67441/200000)⟩, ⟨18, true, (211397/500000)⟩, ⟨58, true, (51191/125000)⟩, ⟨24, true, (319193/1000000)⟩, ⟨157, true, (148851/1000000)⟩, ⟨279, true, (106007/500000)⟩, ⟨357, true, (191231/1000000)⟩, ⟨347, true, (266093/1000000)⟩, ⟨137, true, (74789/500000)⟩, ⟨678, true, (146287/1000000)⟩, ⟨789, true, (141021/1000000)⟩, ⟨149, true, (4293/40000)⟩, ⟨148, true, (172847/1000000)⟩, ⟨467, true, (30241/200000)⟩, ⟨147, true, (133929/1000000)⟩, ⟨489, true, (141669/1000000)⟩, ⟨248, true, (13101/100000)⟩, ⟨126, true, (196243/1000000)⟩, ⟨569, true, (359291/1000000)⟩, ⟨278, false, (488157/1000000)⟩, ⟨245, true, (108213/250000)⟩, ⟨13, true, (180743/500000)⟩, ⟨128, true, (736629/1000000)⟩, ⟨124, true, (736629/1000000)⟩, ⟨127, true, (126833/500000)⟩, ⟨789, false, (297997/1000000)⟩, ⟨17, true, (191539/1000000)⟩, ⟨247, false, (236181/500000)⟩, ⟨235, true, (187143/500000)⟩, ⟨356, true, (94143/500000)⟩, ⟨389, false, (18668640983/27500000000)⟩, ⟨358, false, (412919/1000000)⟩, ⟨135, false, (42539/50000)⟩, ⟨349, false, (20150292241/25000000000)⟩, ⟨345, false, (412919/1000000)⟩, ⟨289, false, (874957/1000000)⟩, ⟨128, false, (1147881606843/1375000000000)⟩, ⟨259, false, (725737/1000000)⟩, ⟨125, false, (6211004471/7812500000)⟩, ⟨249, false, (874957/1000000)⟩, ⟨124, false, (217308648261/250000000000)⟩, ⟨123, false, (9886715151/15625000000)⟩, ⟨15, false, (494345719/781250000)⟩, ⟨14, false, (11621/15625)⟩, ⟨13, false, (494345719/781250000)⟩, ⟨35, false, (42539/50000)⟩, ⟨178, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (35930104669/125000000000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (35127678113/250000000000)⟩, ⟨379, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (587081/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (7461/50000)⟩, ⟨267, true, (93/1000)⟩, ⟨129, true, (1129013247/10000000000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (279/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked44 : references state43 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 16, 17, 19, 20, 21, 22, 23, 26, 28, 29, 31, 33, 35, 36, 37, 41, 45, 48, 51, 53, 54, 55, 56, 58, 62, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123] = some kept44 := by decide +kernel

def steps44 : List Step := [⟨.barycentric ⟨(2,3,1), 6, 7,9, false⟩, [52, 66, 28, 77, 16, 64, 1], ⟨679, true, (55619/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 2,8, false⟩, [52, 7, 29, 75, 28, 34], ⟨268, true, (108389/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [53, 8, 30, 76, 77, 70, 9], ⟨368, true, (134531/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,8, false⟩, [54, 28, 38, 14, 78, 71, 10], ⟨378, true, (121793/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 1,8, false⟩, [55, 29, 39, 15, 51, 27], ⟨178, false, (216903/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 4,9, true⟩, [43, 29, 75, 79, 55, 14], ⟨469, false, (297281/500000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 1,8, false⟩, [44, 30, 76, 80, 53, 29, 1], ⟨168, false, (514773/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 8,9, true⟩, [45, 31, 77, 81, 53, 33, 43], ⟨689, false, (70151/125000)⟩⟩]
def state44 : List Endpoint := [⟨689, false, (70151/125000)⟩, ⟨168, false, (514773/1000000)⟩, ⟨469, false, (297281/500000)⟩, ⟨178, false, (216903/1000000)⟩, ⟨378, true, (121793/500000)⟩, ⟨368, true, (134531/1000000)⟩, ⟨268, true, (108389/1000000)⟩, ⟨679, true, (55619/500000)⟩] ++ kept44
theorem checked44 : replayWithCorners facts clauses kept44 steps44 = some state44 := by
  decide +kernel

def steps45 : List Step := [⟨.barycentric ⟨(2,8,1), 6, 4,5, false⟩, [55, 13, 6, 36, 39, 71, 70], ⟨456, true, (252263/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 7, 2,4, true⟩, [56, 66, 17, 44, 60, 36], ⟨247, false, (468471/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 7, 4,1, false⟩, [57, 67, 18, 45, 44, 33], ⟨147, true, (134581/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 7, 4,9, false⟩, [58, 68, 19, 46, 21, 33, 37], ⟨479, true, (187533/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,7), 6, 0,1, true⟩, [42, 32, 10, 82, 96, 49, 24], ⟨16, true, (177709/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,7), 6, 2,1, true⟩, [43, 33, 11, 83, 48, 46], ⟨126, true, (9833/50000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 4,8, true⟩, [57, 29, 33, 31, 82, 76, 37], ⟨478, true, (110947/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,9), 7, 0,1, true⟩, [56, 36, 79, 11, 47, 27, 94], ⟨17, true, (193953/1000000)⟩⟩]
def state45 : List Endpoint := [⟨17, true, (193953/1000000)⟩, ⟨478, true, (110947/1000000)⟩, ⟨126, true, (9833/50000)⟩, ⟨16, true, (177709/1000000)⟩, ⟨479, true, (187533/1000000)⟩, ⟨147, true, (134581/1000000)⟩, ⟨247, false, (468471/1000000)⟩, ⟨456, true, (252263/1000000)⟩] ++ state44
theorem checked45 : replayWithCorners facts clauses state44 steps45 = some state45 := by
  decide +kernel

def steps46 : List Step := [⟨.barycentric ⟨(3,8,9), 7, 1,6, false⟩, [57, 37, 80, 12, 82, 21, 18], ⟨167, true, (68799/500000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 8,9, true⟩, [11, 16, 5, 41, 43, 9], ⟨789, false, (286983/1000000)⟩⟩, ⟨.barycentric ⟨(1,6,8), 7, 5,9, false⟩, [11, 38, 75, 1, 77, 47, 21], ⟨579, true, (158943/1000000)⟩⟩, ⟨.barycentric ⟨(6,8,9), 7, 2,1, true⟩, [11, 40, 18, 39, 5, 52, 90], ⟨127, true, (128789/500000)⟩⟩, ⟨.polynomial 55, [90, 3], ⟨124, true, (92181/125000)⟩⟩, ⟨.polynomial 57, [91, 4], ⟨128, true, (92181/125000)⟩⟩, ⟨.polynomial 0, [104, 9, 88], ⟨13, true, (363709/1000000)⟩⟩, ⟨.polynomial 59, [105, 101, 20], ⟨38, true, (320531/1000000)⟩⟩]
def state46 : List Endpoint := [⟨38, true, (320531/1000000)⟩, ⟨13, true, (363709/1000000)⟩, ⟨128, true, (92181/125000)⟩, ⟨124, true, (92181/125000)⟩, ⟨127, true, (128789/500000)⟩, ⟨579, true, (158943/1000000)⟩, ⟨789, false, (286983/1000000)⟩, ⟨167, true, (68799/500000)⟩] ++ state45
theorem checked46 : replayWithCorners facts clauses state45 steps46 = some state46 := by
  decide +kernel

def steps47 : List Step := [⟨.polynomial 99, [105, 8, 13], ⟨14, true, (210767/500000)⟩⟩, ⟨.polynomial 1, [99, 98, 16], ⟨245, true, (438263/1000000)⟩⟩, ⟨.polynomial 94, [37, 42, 14], ⟨249, true, (46047/62500)⟩⟩, ⟨.polynomial 94, [77, 38, 15], ⟨279, false, (350219/1000000)⟩⟩, ⟨.polynomial 63, [75, 8, 85], ⟨278, false, (96849/200000)⟩⟩, ⟨.polynomial 64, [99, 27, 49], ⟨278, true, (86919/250000)⟩⟩, ⟨.polynomial 65, [48, 94, 18], ⟨349, true, (273313/500000)⟩⟩, ⟨.polynomial 66, [50, 27, 88], ⟨138, true, (121541/250000)⟩⟩]
def state47 : List Endpoint := [⟨138, true, (121541/250000)⟩, ⟨349, true, (273313/500000)⟩, ⟨278, true, (86919/250000)⟩, ⟨278, false, (96849/200000)⟩, ⟨279, false, (350219/1000000)⟩, ⟨249, true, (46047/62500)⟩, ⟨245, true, (438263/1000000)⟩, ⟨14, true, (210767/500000)⟩] ++ state46
theorem checked47 : replayWithCorners facts clauses state46 steps47 = some state47 := by
  decide +kernel

def kept48 : List Endpoint := [⟨138, true, (121541/250000)⟩, ⟨349, true, (273313/500000)⟩, ⟨278, true, (86919/250000)⟩, ⟨278, false, (96849/200000)⟩, ⟨279, false, (350219/1000000)⟩, ⟨249, true, (46047/62500)⟩, ⟨245, true, (438263/1000000)⟩, ⟨14, true, (210767/500000)⟩, ⟨38, true, (320531/1000000)⟩, ⟨13, true, (363709/1000000)⟩, ⟨128, true, (92181/125000)⟩, ⟨124, true, (92181/125000)⟩, ⟨127, true, (128789/500000)⟩, ⟨579, true, (158943/1000000)⟩, ⟨789, false, (286983/1000000)⟩, ⟨167, true, (68799/500000)⟩, ⟨17, true, (193953/1000000)⟩, ⟨478, true, (110947/1000000)⟩, ⟨16, true, (177709/1000000)⟩, ⟨479, true, (187533/1000000)⟩, ⟨247, false, (468471/1000000)⟩, ⟨689, false, (70151/125000)⟩, ⟨168, false, (514773/1000000)⟩, ⟨378, true, (121793/500000)⟩, ⟨679, true, (55619/500000)⟩, ⟨468, true, (115057/1000000)⟩, ⟨179, true, (98073/1000000)⟩, ⟨169, true, (5461/50000)⟩, ⟨234, true, (75087/500000)⟩, ⟨247, true, (67441/200000)⟩, ⟨58, true, (51191/125000)⟩, ⟨24, true, (319193/1000000)⟩, ⟨157, true, (148851/1000000)⟩, ⟨279, true, (106007/500000)⟩, ⟨137, true, (74789/500000)⟩, ⟨248, true, (13101/100000)⟩, ⟨235, true, (187143/500000)⟩, ⟨356, true, (94143/500000)⟩, ⟨389, false, (18668640983/27500000000)⟩, ⟨358, false, (412919/1000000)⟩, ⟨135, false, (42539/50000)⟩, ⟨349, false, (20150292241/25000000000)⟩, ⟨345, false, (412919/1000000)⟩, ⟨289, false, (874957/1000000)⟩, ⟨128, false, (1147881606843/1375000000000)⟩, ⟨259, false, (725737/1000000)⟩, ⟨125, false, (6211004471/7812500000)⟩, ⟨249, false, (874957/1000000)⟩, ⟨124, false, (217308648261/250000000000)⟩, ⟨123, false, (9886715151/15625000000)⟩, ⟨15, false, (494345719/781250000)⟩, ⟨14, false, (11621/15625)⟩, ⟨13, false, (494345719/781250000)⟩, ⟨35, false, (42539/50000)⟩, ⟨178, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (35930104669/125000000000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (35127678113/250000000000)⟩, ⟨379, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (587081/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (7461/50000)⟩, ⟨267, true, (93/1000)⟩, ⟨129, true, (1129013247/10000000000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (279/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked48 : references state47 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 19, 20, 22, 24, 25, 28, 31, 32, 33, 34, 36, 43, 45, 46, 47, 48, 51, 59, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116] = some kept48 := by decide +kernel

def steps48 : List Step := [⟨.polynomial 67, [55, 13, 24], ⟨569, true, (363181/1000000)⟩⟩, ⟨.polynomial 68, [12, 68, 72, 13, 21], ⟨126, true, (19753/100000)⟩⟩, ⟨.polynomial 69, [73, 12, 37, 0, 50], ⟨268, true, (108671/1000000)⟩⟩, ⟨.polynomial 96, [74, 36, 8, 70, 23], ⟨269, true, (188347/1000000)⟩⟩, ⟨.polynomial 84, [16, 1, 14, 71, 7], ⟨126, true, (199431/1000000)⟩⟩, ⟨.polynomial 6, [33, 64, 11, 70, 47], ⟨248, true, (132531/1000000)⟩⟩, ⟨.polynomial 70, [71, 64, 7, 65, 48], ⟨489, true, (7203/50000)⟩⟩, ⟨.polynomial 10, [16, 63, 83, 71, 57], ⟨139, true, (139741/1000000)⟩⟩]
def state48 : List Endpoint := [⟨139, true, (139741/1000000)⟩, ⟨489, true, (7203/50000)⟩, ⟨248, true, (132531/1000000)⟩, ⟨126, true, (199431/1000000)⟩, ⟨269, true, (188347/1000000)⟩, ⟨268, true, (108671/1000000)⟩, ⟨126, true, (19753/100000)⟩, ⟨569, true, (363181/1000000)⟩] ++ kept48
theorem checked48 : replayWithCorners facts clauses kept48 steps48 = some state48 := by
  decide +kernel

def steps49 : List Step := [⟨.polynomial 11, [18, 64, 76, 65, 54], ⟨189, true, (63543/500000)⟩⟩, ⟨.polynomial 97, [38, 33, 76, 28, 13], ⟨467, true, (156903/1000000)⟩⟩, ⟨.polynomial 12, [18, 69, 40, 75, 49], ⟨48, true, (41107/250000)⟩⟩, ⟨.polynomial 72, [76, 68, 11, 70, 50], ⟨148, true, (34847/200000)⟩⟩, ⟨.polynomial 16, [17, 68, 80, 70, 57], ⟨149, true, (108879/1000000)⟩⟩, ⟨.polynomial 100, [76, 18, 40, 41, 5, 84, 61], ⟨369, true, (56323/500000)⟩⟩, ⟨.polynomial 87, [46, 8, 68, 20, 71, 43, 62], ⟨578, true, (181093/1000000)⟩⟩, ⟨.polynomial 19, [69, 20, 6, 44, 41, 9, 63], ⟨789, true, (143079/1000000)⟩⟩]
def state49 : List Endpoint := [⟨789, true, (143079/1000000)⟩, ⟨578, true, (181093/1000000)⟩, ⟨369, true, (56323/500000)⟩, ⟨149, true, (108879/1000000)⟩, ⟨148, true, (34847/200000)⟩, ⟨48, true, (41107/250000)⟩, ⟨467, true, (156903/1000000)⟩, ⟨189, true, (63543/500000)⟩] ++ state48
theorem checked49 : replayWithCorners facts clauses state48 steps49 = some state49 := by
  decide +kernel

def steps50 : List Step := [⟨.polynomial 98, [41, 97, 91, 27, 5, 11, 60], ⟨46, true, (537/4000)⟩⟩, ⟨.polynomial 73, [95, 27, 34, 98, 6, 29, 65], ⟨78, true, (69747/500000)⟩⟩, ⟨.polynomial 25, [85, 18, 20, 81, 15, 52, 67], ⟨678, true, (37061/250000)⟩⟩, ⟨.polynomial 88, [29, 80, 10, 92, 87, 42, 62], ⟨137, true, (150339/1000000)⟩⟩, ⟨.polynomial 75, [14, 46, 13, 32, 25, 74, 63], ⟨147, true, (5423/40000)⟩⟩, ⟨.polynomial 30, [57, 75, 90, 21, 94, 78, 65], ⟨357, true, (95959/500000)⟩⟩, ⟨.polynomial 89, [89, 13, 46, 32, 18, 76, 44], ⟨279, true, (108171/500000)⟩⟩, ⟨.polynomial 101, [54, 38, 30, 90, 104, 13, 71], ⟨67, true, (56207/500000)⟩⟩]
def state50 : List Endpoint := [⟨67, true, (56207/500000)⟩, ⟨279, true, (108171/500000)⟩, ⟨357, true, (95959/500000)⟩, ⟨147, true, (5423/40000)⟩, ⟨137, true, (150339/1000000)⟩, ⟨678, true, (37061/250000)⟩, ⟨78, true, (69747/500000)⟩, ⟨46, true, (537/4000)⟩] ++ state49
theorem checked50 : replayWithCorners facts clauses state49 steps50 = some state50 := by
  decide +kernel

def steps51 : List Step := [⟨.polynomial 90, [78, 23, 9, 51, 81, 48, 45], ⟨157, true, (152401/1000000)⟩⟩, ⟨.polynomial 35, [105, 8, 96], ⟨24, true, (1281/4000)⟩⟩, ⟨.polynomial 102, [106, 101, 23], ⟨28, true, (294671/1000000)⟩⟩, ⟨.polynomial 79, [106, 3, 89], ⟨37, true, (149207/500000)⟩⟩, ⟨.polynomial 91, [105, 4, 83], ⟨56, true, (149207/500000)⟩⟩, ⟨.polynomial 92, [106, 11, 14], ⟨58, true, (413587/1000000)⟩⟩, ⟨.polynomial 80, [46, 12, 84], ⟨18, true, (426447/1000000)⟩⟩, ⟨.polynomial 40, [102, 98, 21], ⟨247, true, (342903/1000000)⟩⟩]
def state51 : List Endpoint := [⟨247, true, (342903/1000000)⟩, ⟨18, true, (426447/1000000)⟩, ⟨58, true, (413587/1000000)⟩, ⟨56, true, (149207/500000)⟩, ⟨37, true, (149207/500000)⟩, ⟨28, true, (294671/1000000)⟩, ⟨24, true, (1281/4000)⟩, ⟨157, true, (152401/1000000)⟩] ++ state50
theorem checked51 : replayWithCorners facts clauses state50 steps51 = some state51 := by
  decide +kernel

def steps52 : List Step := [⟨.polynomial 41, [0, 9, 51], ⟨249, true, (373389/500000)⟩⟩, ⟨.polynomial 41, [1, 80, 10], ⟨479, false, (4933/15625)⟩⟩, ⟨.polynomial 43, [101, 31, 15], ⟨278, true, (69983/200000)⟩⟩, ⟨.polynomial 45, [15, 58, 89], ⟨138, true, (19477/40000)⟩⟩, ⟨.polynomial 46, [15, 26, 51], ⟨146, true, (107519/250000)⟩⟩, ⟨.polynomial 49, [52, 91, 18], ⟨168, true, (189421/500000)⟩⟩, ⟨.polynomial 52, [111, 58], ⟨234, true, (30247/200000)⟩⟩, ⟨.polynomial 82, [38, 60], ⟨589, true, (163943/1000000)⟩⟩]
def state52 : List Endpoint := [⟨589, true, (163943/1000000)⟩, ⟨234, true, (30247/200000)⟩, ⟨168, true, (189421/500000)⟩, ⟨146, true, (107519/250000)⟩, ⟨138, true, (19477/40000)⟩, ⟨278, true, (69983/200000)⟩, ⟨479, false, (4933/15625)⟩, ⟨249, true, (373389/500000)⟩] ++ state51
theorem checked52 : replayWithCorners facts clauses state51 steps52 = some state52 := by
  decide +kernel

def kept53 : List Endpoint := [⟨589, true, (163943/1000000)⟩, ⟨234, true, (30247/200000)⟩, ⟨168, true, (189421/500000)⟩, ⟨146, true, (107519/250000)⟩, ⟨138, true, (19477/40000)⟩, ⟨278, true, (69983/200000)⟩, ⟨479, false, (4933/15625)⟩, ⟨249, true, (373389/500000)⟩, ⟨247, true, (342903/1000000)⟩, ⟨18, true, (426447/1000000)⟩, ⟨58, true, (413587/1000000)⟩, ⟨56, true, (149207/500000)⟩, ⟨37, true, (149207/500000)⟩, ⟨28, true, (294671/1000000)⟩, ⟨24, true, (1281/4000)⟩, ⟨157, true, (152401/1000000)⟩, ⟨279, true, (108171/500000)⟩, ⟨357, true, (95959/500000)⟩, ⟨147, true, (5423/40000)⟩, ⟨137, true, (150339/1000000)⟩, ⟨678, true, (37061/250000)⟩, ⟨789, true, (143079/1000000)⟩, ⟨369, true, (56323/500000)⟩, ⟨149, true, (108879/1000000)⟩, ⟨148, true, (34847/200000)⟩, ⟨48, true, (41107/250000)⟩, ⟨467, true, (156903/1000000)⟩, ⟨139, true, (139741/1000000)⟩, ⟨489, true, (7203/50000)⟩, ⟨248, true, (132531/1000000)⟩, ⟨126, true, (199431/1000000)⟩, ⟨569, true, (363181/1000000)⟩, ⟨278, false, (96849/200000)⟩, ⟨245, true, (438263/1000000)⟩, ⟨13, true, (363709/1000000)⟩, ⟨128, true, (92181/125000)⟩, ⟨124, true, (92181/125000)⟩, ⟨127, true, (128789/500000)⟩, ⟨789, false, (286983/1000000)⟩, ⟨17, true, (193953/1000000)⟩, ⟨16, true, (177709/1000000)⟩, ⟨247, false, (468471/1000000)⟩, ⟨235, true, (187143/500000)⟩, ⟨356, true, (94143/500000)⟩, ⟨389, false, (18668640983/27500000000)⟩, ⟨358, false, (412919/1000000)⟩, ⟨135, false, (42539/50000)⟩, ⟨349, false, (20150292241/25000000000)⟩, ⟨345, false, (412919/1000000)⟩, ⟨289, false, (874957/1000000)⟩, ⟨128, false, (1147881606843/1375000000000)⟩, ⟨259, false, (725737/1000000)⟩, ⟨125, false, (6211004471/7812500000)⟩, ⟨249, false, (874957/1000000)⟩, ⟨124, false, (217308648261/250000000000)⟩, ⟨123, false, (9886715151/15625000000)⟩, ⟨14, false, (11621/15625)⟩, ⟨13, false, (494345719/781250000)⟩, ⟨35, false, (42539/50000)⟩, ⟨178, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (35930104669/125000000000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (35127678113/250000000000)⟩, ⟨379, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (7461/50000)⟩, ⟨267, true, (93/1000)⟩, ⟨129, true, (1129013247/10000000000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (279/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked53 : references state52 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17, 18, 19, 20, 21, 24, 26, 27, 28, 29, 30, 32, 33, 34, 35, 39, 43, 46, 49, 50, 51, 52, 54, 56, 58, 60, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121] = some kept53 := by decide +kernel

def steps53 : List Step := [⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [58, 43, 11, 83, 80, 27, 61], ⟨169, true, (54697/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [59, 18, 82, 13, 81, 28, 62], ⟨179, true, (98109/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,8, true⟩, [59, 70, 42, 85, 27, 71, 26], ⟨468, true, (115437/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,9, false⟩, [58, 71, 33, 81, 19, 69, 1], ⟨679, true, (111879/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 2,8, false⟩, [58, 7, 34, 79, 33, 39], ⟨268, true, (109307/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [59, 8, 35, 80, 81, 74, 9], ⟨368, true, (67573/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,8, false⟩, [60, 24, 43, 14, 82, 75, 10], ⟨378, true, (124199/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 1,8, false⟩, [61, 25, 44, 15, 57, 31], ⟨178, false, (51621/250000)⟩⟩]
def state53 : List Endpoint := [⟨178, false, (51621/250000)⟩, ⟨378, true, (124199/500000)⟩, ⟨368, true, (67573/500000)⟩, ⟨268, true, (109307/1000000)⟩, ⟨679, true, (111879/1000000)⟩, ⟨468, true, (115437/1000000)⟩, ⟨179, true, (98109/1000000)⟩, ⟨169, true, (54697/500000)⟩] ++ kept53
theorem checked53 : replayWithCorners facts clauses kept53 steps53 = some state53 := by
  decide +kernel

def steps54 : List Step := [⟨.barycentric ⟨(2,4,7), 6, 2,9, true⟩, [49, 34, 79, 83, 15, 24], ⟨269, true, (47799/250000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 4,9, true⟩, [50, 35, 80, 84, 62, 15], ⟨469, false, (295121/500000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 1,8, false⟩, [51, 36, 81, 85, 60, 34, 2], ⟨168, false, (50977/100000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 8,9, true⟩, [52, 37, 82, 86, 60, 39, 49], ⟨689, false, (555941/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 6, 4,5, false⟩, [62, 14, 7, 42, 45, 77, 76], ⟨456, true, (2559/10000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 7, 2,4, true⟩, [63, 72, 18, 50, 67, 42], ⟨247, false, (92663/200000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 7, 4,1, false⟩, [64, 73, 19, 51, 50, 38], ⟨147, true, (135911/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 7, 4,9, false⟩, [65, 74, 20, 52, 22, 38, 43], ⟨479, true, (47699/250000)⟩⟩]
def state54 : List Endpoint := [⟨479, true, (47699/250000)⟩, ⟨147, true, (135911/1000000)⟩, ⟨247, false, (92663/200000)⟩, ⟨456, true, (2559/10000)⟩, ⟨689, false, (555941/1000000)⟩, ⟨168, false, (50977/100000)⟩, ⟨469, false, (295121/500000)⟩, ⟨269, true, (47799/250000)⟩] ++ state53
theorem checked54 : replayWithCorners facts clauses state53 steps54 = some state54 := by
  decide +kernel

def steps55 : List Step := [⟨.barycentric ⟨(2,8,7), 6, 0,1, true⟩, [48, 36, 11, 87, 101, 55, 25], ⟨16, true, (89913/500000)⟩⟩, ⟨.barycentric ⟨(2,8,7), 6, 2,1, true⟩, [49, 37, 12, 88, 54, 52], ⟨126, true, (19977/100000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 4,8, true⟩, [64, 33, 37, 35, 87, 82, 42], ⟨478, true, (27831/250000)⟩⟩, ⟨.barycentric ⟨(3,8,9), 7, 0,1, true⟩, [63, 40, 85, 12, 53, 28, 99], ⟨17, true, (24467/125000)⟩⟩, ⟨.barycentric ⟨(3,8,9), 7, 1,6, false⟩, [64, 41, 86, 13, 88, 22, 19], ⟨167, true, (138157/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 8,9, true⟩, [11, 17, 5, 47, 49, 9], ⟨789, false, (275473/1000000)⟩⟩, ⟨.barycentric ⟨(1,6,8), 7, 0,2, false⟩, [11, 42, 81, 1, 107, 106, 35], ⟨27, true, (18457/125000)⟩⟩, ⟨.barycentric ⟨(1,6,8), 7, 5,9, false⟩, [12, 43, 82, 2, 84, 54, 23], ⟨579, true, (161517/1000000)⟩⟩]
def state55 : List Endpoint := [⟨579, true, (161517/1000000)⟩, ⟨27, true, (18457/125000)⟩, ⟨789, false, (275473/1000000)⟩, ⟨167, true, (138157/1000000)⟩, ⟨17, true, (24467/125000)⟩, ⟨478, true, (27831/250000)⟩, ⟨126, true, (19977/100000)⟩, ⟨16, true, (89913/500000)⟩] ++ state54
theorem checked55 : replayWithCorners facts clauses state54 steps55 = some state55 := by
  decide +kernel

def kept56 : List Endpoint := [⟨579, true, (161517/1000000)⟩, ⟨27, true, (18457/125000)⟩, ⟨789, false, (275473/1000000)⟩, ⟨167, true, (138157/1000000)⟩, ⟨17, true, (24467/125000)⟩, ⟨478, true, (27831/250000)⟩, ⟨126, true, (19977/100000)⟩, ⟨16, true, (89913/500000)⟩, ⟨479, true, (47699/250000)⟩, ⟨147, true, (135911/1000000)⟩, ⟨247, false, (92663/200000)⟩, ⟨456, true, (2559/10000)⟩, ⟨689, false, (555941/1000000)⟩, ⟨168, false, (50977/100000)⟩, ⟨269, true, (47799/250000)⟩, ⟨378, true, (124199/500000)⟩, ⟨368, true, (67573/500000)⟩, ⟨268, true, (109307/1000000)⟩, ⟨679, true, (111879/1000000)⟩, ⟨468, true, (115437/1000000)⟩, ⟨179, true, (98109/1000000)⟩, ⟨169, true, (54697/500000)⟩, ⟨589, true, (163943/1000000)⟩, ⟨234, true, (30247/200000)⟩, ⟨247, true, (342903/1000000)⟩, ⟨58, true, (413587/1000000)⟩, ⟨24, true, (1281/4000)⟩, ⟨157, true, (152401/1000000)⟩, ⟨279, true, (108171/500000)⟩, ⟨137, true, (150339/1000000)⟩, ⟨678, true, (37061/250000)⟩, ⟨789, true, (143079/1000000)⟩, ⟨369, true, (56323/500000)⟩, ⟨248, true, (132531/1000000)⟩, ⟨128, true, (92181/125000)⟩, ⟨235, true, (187143/500000)⟩, ⟨356, true, (94143/500000)⟩, ⟨389, false, (18668640983/27500000000)⟩, ⟨358, false, (412919/1000000)⟩, ⟨349, false, (20150292241/25000000000)⟩, ⟨345, false, (412919/1000000)⟩, ⟨289, false, (874957/1000000)⟩, ⟨128, false, (1147881606843/1375000000000)⟩, ⟨259, false, (725737/1000000)⟩, ⟨125, false, (6211004471/7812500000)⟩, ⟨249, false, (874957/1000000)⟩, ⟨124, false, (217308648261/250000000000)⟩, ⟨123, false, (9886715151/15625000000)⟩, ⟨14, false, (11621/15625)⟩, ⟨13, false, (494345719/781250000)⟩, ⟨35, false, (42539/50000)⟩, ⟨178, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (35930104669/125000000000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (35127678113/250000000000)⟩, ⟨379, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (7461/50000)⟩, ⟨267, true, (93/1000)⟩, ⟨129, true, (1129013247/10000000000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (279/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked56 : references state55 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 17, 18, 19, 20, 21, 22, 23, 24, 25, 32, 34, 38, 39, 40, 43, 44, 45, 46, 53, 59, 66, 67, 68, 69, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 109] = some kept56 := by decide +kernel

def steps56 : List Step := [⟨.barycentric ⟨(6,8,9), 7, 2,1, true⟩, [12, 31, 18, 30, 6, 34, 64], ⟨127, true, (260943/1000000)⟩⟩, ⟨.polynomial 57, [64, 4], ⟨128, true, (738007/1000000)⟩⟩, ⟨.polynomial 0, [77, 9, 62], ⟨13, true, (182913/500000)⟩⟩, ⟨.polynomial 59, [78, 74, 19], ⟨38, true, (160573/500000)⟩⟩, ⟨.polynomial 99, [78, 8, 13], ⟨14, true, (424647/1000000)⟩⟩, ⟨.polynomial 61, [75, 19, 37], ⟨239, true, (198421/500000)⟩⟩, ⟨.polynomial 1, [73, 72, 17], ⟨245, true, (4419/10000)⟩⟩, ⟨.polynomial 103, [31, 6, 16], ⟨124, true, (739757/1000000)⟩⟩]
def state56 : List Endpoint := [⟨124, true, (739757/1000000)⟩, ⟨245, true, (4419/10000)⟩, ⟨239, true, (198421/500000)⟩, ⟨14, true, (424647/1000000)⟩, ⟨38, true, (160573/500000)⟩, ⟨13, true, (182913/500000)⟩, ⟨128, true, (738007/1000000)⟩, ⟨127, true, (260943/1000000)⟩] ++ kept56
theorem checked56 : replayWithCorners facts clauses kept56 steps56 = some state56 := by
  decide +kernel

def steps57 : List Step := [⟨.polynomial 94, [32, 36, 16], ⟨249, true, (750041/1000000)⟩⟩, ⟨.polynomial 94, [54, 33, 17], ⟨279, false, (170629/500000)⟩⟩, ⟨.polynomial 63, [52, 9, 61], ⟨278, false, (6011/12500)⟩⟩, ⟨.polynomial 64, [74, 28, 41], ⟨278, true, (350551/1000000)⟩⟩, ⟨.polynomial 66, [41, 27, 63], ⟨138, true, (491737/1000000)⟩⟩, ⟨.polynomial 104, [28, 71, 44], ⟨389, true, (484477/1000000)⟩⟩, ⟨.polynomial 105, [41, 66, 17], ⟨156, true, (191779/500000)⟩⟩, ⟨.polynomial 67, [67, 15, 33], ⟨569, true, (91599/250000)⟩⟩]
def state57 : List Endpoint := [⟨569, true, (91599/250000)⟩, ⟨156, true, (191779/500000)⟩, ⟨389, true, (484477/1000000)⟩, ⟨138, true, (491737/1000000)⟩, ⟨278, true, (350551/1000000)⟩, ⟨278, false, (6011/12500)⟩, ⟨279, false, (170629/500000)⟩, ⟨249, true, (750041/1000000)⟩] ++ state56
theorem checked57 : replayWithCorners facts clauses state56 steps57 = some state57 := by
  decide +kernel

def steps58 : List Step := [⟨.polynomial 106, [19, 67, 46], ⟨168, true, (379401/1000000)⟩⟩, ⟨.polynomial 107, [43, 80, 18, 84, 27], ⟨26, true, (93921/1000000)⟩⟩, ⟨.polynomial 68, [10, 81, 85, 17, 28], ⟨126, true, (200867/1000000)⟩⟩, ⟨.polynomial 69, [86, 17, 52, 0, 65], ⟨268, true, (21917/200000)⟩⟩, ⟨.polynomial 96, [87, 48, 11, 83, 30], ⟨269, true, (193979/1000000)⟩⟩, ⟨.polynomial 84, [20, 1, 19, 84, 10], ⟨126, true, (12637/62500)⟩⟩, ⟨.polynomial 6, [45, 78, 15, 83, 62], ⟨248, true, (133589/1000000)⟩⟩, ⟨.polynomial 11, [21, 76, 87, 77, 67], ⟨189, true, (7947/62500)⟩⟩]
def state58 : List Endpoint := [⟨189, true, (7947/62500)⟩, ⟨248, true, (133589/1000000)⟩, ⟨126, true, (12637/62500)⟩, ⟨269, true, (193979/1000000)⟩, ⟨268, true, (21917/200000)⟩, ⟨126, true, (200867/1000000)⟩, ⟨26, true, (93921/1000000)⟩, ⟨168, true, (379401/1000000)⟩] ++ state57
theorem checked58 : replayWithCorners facts clauses state57 steps58 = some state58 := by
  decide +kernel

def steps59 : List Step := [⟨.polynomial 97, [48, 42, 87, 32, 14], ⟨467, true, (82207/500000)⟩⟩, ⟨.polynomial 108, [88, 56, 13, 43, 15], ⟨678, true, (153917/1000000)⟩⟩, ⟨.polynomial 12, [22, 82, 51, 87, 64], ⟨48, true, (4137/25000)⟩⟩, ⟨.polynomial 72, [88, 81, 14, 83, 65], ⟨148, true, (17549/100000)⟩⟩, ⟨.polynomial 109, [89, 50, 14, 84, 66], ⟨489, true, (3651/25000)⟩⟩, ⟨.polynomial 110, [23, 49, 93, 87, 19], ⟨139, true, (18107/125000)⟩⟩, ⟨.polynomial 16, [21, 83, 94, 85, 73], ⟨149, true, (55291/500000)⟩⟩, ⟨.polynomial 100, [91, 22, 52, 54, 1, 98, 77], ⟨369, true, (57389/500000)⟩⟩]
def state59 : List Endpoint := [⟨369, true, (57389/500000)⟩, ⟨149, true, (55291/500000)⟩, ⟨139, true, (18107/125000)⟩, ⟨489, true, (3651/25000)⟩, ⟨148, true, (17549/100000)⟩, ⟨48, true, (4137/25000)⟩, ⟨678, true, (153917/1000000)⟩, ⟨467, true, (82207/500000)⟩] ++ state58
theorem checked59 : replayWithCorners facts clauses state58 steps59 = some state59 := by
  decide +kernel

def steps60 : List Step := [⟨.polynomial 18, [52, 55, 90, 24, 2, 56, 77], ⟨137, true, (152357/1000000)⟩⟩, ⟨.polynomial 111, [18, 10, 16, 26, 87, 100, 79], ⟨568, true, (14129/50000)⟩⟩, ⟨.polynomial 87, [61, 11, 85, 27, 88, 58, 80], ⟨578, true, (184093/1000000)⟩⟩, ⟨.polynomial 19, [86, 26, 11, 59, 55, 12, 81], ⟨789, true, (29097/200000)⟩⟩, ⟨.polynomial 98, [55, 112, 107, 28, 9, 14, 78], ⟨46, true, (33837/250000)⟩⟩, ⟨.polynomial 73, [111, 35, 42, 113, 10, 36, 83], ⟨78, true, (140547/1000000)⟩⟩, ⟨.polynomial 75, [15, 58, 9, 37, 29, 89, 79], ⟨147, true, (8641/62500)⟩⟩, ⟨.polynomial 30, [74, 90, 104, 26, 108, 93, 81], ⟨357, true, (192539/1000000)⟩⟩]
def state60 : List Endpoint := [⟨357, true, (192539/1000000)⟩, ⟨147, true, (8641/62500)⟩, ⟨78, true, (140547/1000000)⟩, ⟨46, true, (33837/250000)⟩, ⟨789, true, (29097/200000)⟩, ⟨578, true, (184093/1000000)⟩, ⟨568, true, (14129/50000)⟩, ⟨137, true, (152357/1000000)⟩] ++ state59
theorem checked60 : replayWithCorners facts clauses state59 steps60 = some state60 := by
  decide +kernel

def kept61 : List Endpoint := [⟨357, true, (192539/1000000)⟩, ⟨147, true, (8641/62500)⟩, ⟨78, true, (140547/1000000)⟩, ⟨46, true, (33837/250000)⟩, ⟨789, true, (29097/200000)⟩, ⟨578, true, (184093/1000000)⟩, ⟨568, true, (14129/50000)⟩, ⟨137, true, (152357/1000000)⟩, ⟨369, true, (57389/500000)⟩, ⟨149, true, (55291/500000)⟩, ⟨139, true, (18107/125000)⟩, ⟨489, true, (3651/25000)⟩, ⟨148, true, (17549/100000)⟩, ⟨48, true, (4137/25000)⟩, ⟨678, true, (153917/1000000)⟩, ⟨467, true, (82207/500000)⟩, ⟨189, true, (7947/62500)⟩, ⟨248, true, (133589/1000000)⟩, ⟨126, true, (12637/62500)⟩, ⟨269, true, (193979/1000000)⟩, ⟨268, true, (21917/200000)⟩, ⟨26, true, (93921/1000000)⟩, ⟨569, true, (91599/250000)⟩, ⟨278, false, (6011/12500)⟩, ⟨245, true, (4419/10000)⟩, ⟨14, true, (424647/1000000)⟩, ⟨13, true, (182913/500000)⟩, ⟨128, true, (738007/1000000)⟩, ⟨127, true, (260943/1000000)⟩, ⟨27, true, (18457/125000)⟩, ⟨789, false, (275473/1000000)⟩, ⟨167, true, (138157/1000000)⟩, ⟨17, true, (24467/125000)⟩, ⟨16, true, (89913/500000)⟩, ⟨479, true, (47699/250000)⟩, ⟨247, false, (92663/200000)⟩, ⟨689, false, (555941/1000000)⟩, ⟨168, false, (50977/100000)⟩, ⟨378, true, (124199/500000)⟩, ⟨679, true, (111879/1000000)⟩, ⟨169, true, (54697/500000)⟩, ⟨24, true, (1281/4000)⟩, ⟨235, true, (187143/500000)⟩, ⟨356, true, (94143/500000)⟩, ⟨389, false, (18668640983/27500000000)⟩, ⟨358, false, (412919/1000000)⟩, ⟨349, false, (20150292241/25000000000)⟩, ⟨345, false, (412919/1000000)⟩, ⟨289, false, (874957/1000000)⟩, ⟨128, false, (1147881606843/1375000000000)⟩, ⟨259, false, (725737/1000000)⟩, ⟨125, false, (6211004471/7812500000)⟩, ⟨249, false, (874957/1000000)⟩, ⟨124, false, (217308648261/250000000000)⟩, ⟨123, false, (9886715151/15625000000)⟩, ⟨14, false, (11621/15625)⟩, ⟨13, false, (494345719/781250000)⟩, ⟨35, false, (42539/50000)⟩, ⟨178, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (35930104669/125000000000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (35127678113/250000000000)⟩, ⟨379, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (7461/50000)⟩, ⟨267, true, (93/1000)⟩, ⟨129, true, (1129013247/10000000000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (279/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked61 : references state60 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 22, 24, 29, 33, 35, 37, 38, 39, 41, 42, 43, 44, 47, 48, 50, 52, 53, 55, 58, 61, 66, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116] = some kept61 := by decide +kernel

def steps61 : List Step := [⟨.polynomial 89, [70, 16, 39, 27, 19, 58, 37], ⟨279, true, (44111/200000)⟩⟩, ⟨.polynomial 101, [42, 32, 26, 71, 84, 16, 54], ⟨67, true, (28481/250000)⟩⟩, ⟨.polynomial 90, [60, 24, 7, 42, 63, 41, 38], ⟨157, true, (155361/1000000)⟩⟩, ⟨.polynomial 35, [24, 6, 77], ⟨24, true, (322269/1000000)⟩⟩, ⟨.polynomial 102, [25, 82, 24], ⟨28, true, (148253/500000)⟩⟩, ⟨.polynomial 79, [87, 3, 71], ⟨37, true, (74981/250000)⟩⟩, ⟨.polynomial 91, [86, 4, 65], ⟨56, true, (74981/250000)⟩⟩, ⟨.polynomial 92, [87, 9, 12], ⟨58, true, (10441/25000)⟩⟩]
def state61 : List Endpoint := [⟨58, true, (10441/25000)⟩, ⟨56, true, (74981/250000)⟩, ⟨37, true, (74981/250000)⟩, ⟨28, true, (148253/500000)⟩, ⟨24, true, (322269/1000000)⟩, ⟨157, true, (155361/1000000)⟩, ⟨67, true, (28481/250000)⟩, ⟨279, true, (44111/200000)⟩] ++ kept61
theorem checked61 : replayWithCorners facts clauses kept61 steps61 = some state61 := by
  decide +kernel

def steps62 : List Step := [⟨.polynomial 80, [40, 10, 66], ⟨18, true, (429283/1000000)⟩⟩, ⟨.polynomial 40, [83, 79, 24], ⟨247, true, (175207/500000)⟩⟩, ⟨.polynomial 41, [0, 9, 44], ⟨249, true, (152353/200000)⟩⟩, ⟨.polynomial 41, [1, 63, 10], ⟨479, false, (75997/250000)⟩⟩, ⟨.polynomial 43, [82, 32, 26], ⟨278, true, (178251/500000)⟩⟩, ⟨.polynomial 45, [20, 51, 71], ⟨138, true, (98751/200000)⟩⟩, ⟨.polynomial 46, [15, 29, 45], ⟨146, true, (440827/1000000)⟩⟩, ⟨.polynomial 49, [46, 73, 29], ⟨168, true, (192537/500000)⟩⟩]
def state62 : List Endpoint := [⟨168, true, (192537/500000)⟩, ⟨146, true, (440827/1000000)⟩, ⟨138, true, (98751/200000)⟩, ⟨278, true, (178251/500000)⟩, ⟨479, false, (75997/250000)⟩, ⟨249, true, (152353/200000)⟩, ⟨247, true, (175207/500000)⟩, ⟨18, true, (429283/1000000)⟩] ++ state61
theorem checked62 : replayWithCorners facts clauses state61 steps62 = some state62 := by
  decide +kernel

def steps63 : List Step := [⟨.polynomial 52, [92, 51], ⟨234, true, (152641/1000000)⟩⟩, ⟨.polynomial 82, [39, 53], ⟨589, true, (167281/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [75, 61, 11, 100, 97, 28, 78], ⟨169, true, (1391/12500)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [76, 19, 99, 13, 98, 29, 79], ⟨179, true, (24667/250000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,8, true⟩, [76, 87, 53, 102, 33, 88, 32], ⟨468, true, (1809/15625)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,9, false⟩, [75, 88, 39, 98, 20, 86, 1], ⟨679, true, (5629/50000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 2,8, false⟩, [75, 7, 40, 96, 39, 49], ⟨268, true, (110033/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [76, 8, 41, 97, 98, 91, 9], ⟨368, true, (135877/1000000)⟩⟩]
def state63 : List Endpoint := [⟨368, true, (135877/1000000)⟩, ⟨268, true, (110033/1000000)⟩, ⟨679, true, (5629/50000)⟩, ⟨468, true, (1809/15625)⟩, ⟨179, true, (24667/250000)⟩, ⟨169, true, (1391/12500)⟩, ⟨589, true, (167281/1000000)⟩, ⟨234, true, (152641/1000000)⟩] ++ state62
theorem checked63 : replayWithCorners facts clauses state62 steps63 = some state63 := by
  decide +kernel

def steps64 : List Step := [⟨.barycentric ⟨(2,4,1), 7, 2,1, false⟩, [77, 25, 52, 14, 77], ⟨127, false, (76113/200000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,8, false⟩, [78, 26, 53, 15, 100, 93, 11], ⟨378, true, (63639/250000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 1,8, false⟩, [79, 27, 54, 16, 75, 38], ⟨178, false, (194987/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 0,2, false⟩, [62, 42, 97, 101, 23, 56], ⟨26, true, (47163/500000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 2,9, true⟩, [63, 43, 98, 102, 17, 27], ⟨269, true, (98589/500000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 4,9, true⟩, [64, 44, 99, 103, 81, 17], ⟨469, false, (584721/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 1,8, false⟩, [65, 45, 100, 104, 79, 42, 3], ⟨168, false, (503593/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 8,9, true⟩, [66, 46, 101, 105, 79, 42, 61], ⟨689, false, (549683/1000000)⟩⟩]
def state64 : List Endpoint := [⟨689, false, (549683/1000000)⟩, ⟨168, false, (503593/1000000)⟩, ⟨469, false, (584721/1000000)⟩, ⟨269, true, (98589/500000)⟩, ⟨26, true, (47163/500000)⟩, ⟨178, false, (194987/1000000)⟩, ⟨378, true, (63639/250000)⟩, ⟨127, false, (76113/200000)⟩] ++ state63
theorem checked64 : replayWithCorners facts clauses state63 steps64 = some state64 := by
  decide +kernel

def steps65 : List Step := [⟨.barycentric ⟨(2,8,1), 6, 4,5, false⟩, [81, 16, 9, 50, 56, 96, 95], ⟨456, true, (260197/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 7, 2,4, true⟩, [82, 91, 20, 61, 86, 50], ⟨247, false, (229473/500000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 7, 4,9, false⟩, [83, 92, 21, 62, 23, 43, 45], ⟨479, true, (194207/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,7), 6, 0,1, true⟩, [58, 49, 12, 105, 118, 67, 26], ⟨16, true, (181543/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,7), 6, 2,1, true⟩, [59, 50, 13, 106, 64, 63], ⟨126, true, (40487/200000)⟩⟩, ⟨.barycentric ⟨(3,8,9), 7, 0,1, true⟩, [81, 41, 102, 11, 63, 28, 116], ⟨17, true, (197537/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,9), 7, 1,6, false⟩, [82, 42, 103, 12, 105, 22, 19], ⟨167, true, (139867/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 8,9, true⟩, [9, 17, 4, 54, 50, 7], ⟨789, false, (26117/100000)⟩⟩]
def state65 : List Endpoint := [⟨789, false, (26117/100000)⟩, ⟨167, true, (139867/1000000)⟩, ⟨17, true, (197537/1000000)⟩, ⟨126, true, (40487/200000)⟩, ⟨16, true, (181543/1000000)⟩, ⟨479, true, (194207/1000000)⟩, ⟨247, false, (229473/500000)⟩, ⟨456, true, (260197/1000000)⟩] ++ state64
theorem checked65 : replayWithCorners facts clauses state64 steps65 = some state65 := by
  decide +kernel

def kept66 : List Endpoint := [⟨789, false, (26117/100000)⟩, ⟨167, true, (139867/1000000)⟩, ⟨17, true, (197537/1000000)⟩, ⟨126, true, (40487/200000)⟩, ⟨16, true, (181543/1000000)⟩, ⟨479, true, (194207/1000000)⟩, ⟨247, false, (229473/500000)⟩, ⟨456, true, (260197/1000000)⟩, ⟨689, false, (549683/1000000)⟩, ⟨168, false, (503593/1000000)⟩, ⟨269, true, (98589/500000)⟩, ⟨26, true, (47163/500000)⟩, ⟨378, true, (63639/250000)⟩, ⟨127, false, (76113/200000)⟩, ⟨368, true, (135877/1000000)⟩, ⟨268, true, (110033/1000000)⟩, ⟨679, true, (5629/50000)⟩, ⟨468, true, (1809/15625)⟩, ⟨179, true, (24667/250000)⟩, ⟨169, true, (1391/12500)⟩, ⟨589, true, (167281/1000000)⟩, ⟨234, true, (152641/1000000)⟩, ⟨247, true, (175207/500000)⟩, ⟨58, true, (10441/25000)⟩, ⟨28, true, (148253/500000)⟩, ⟨157, true, (155361/1000000)⟩, ⟨279, true, (44111/200000)⟩, ⟨147, true, (8641/62500)⟩, ⟨46, true, (33837/250000)⟩, ⟨789, true, (29097/200000)⟩, ⟨568, true, (14129/50000)⟩, ⟨137, true, (152357/1000000)⟩, ⟨369, true, (57389/500000)⟩, ⟨678, true, (153917/1000000)⟩, ⟨248, true, (133589/1000000)⟩, ⟨569, true, (91599/250000)⟩, ⟨128, true, (738007/1000000)⟩, ⟨235, true, (187143/500000)⟩, ⟨356, true, (94143/500000)⟩, ⟨389, false, (18668640983/27500000000)⟩, ⟨358, false, (412919/1000000)⟩, ⟨349, false, (20150292241/25000000000)⟩, ⟨345, false, (412919/1000000)⟩, ⟨289, false, (874957/1000000)⟩, ⟨128, false, (1147881606843/1375000000000)⟩, ⟨259, false, (725737/1000000)⟩, ⟨125, false, (6211004471/7812500000)⟩, ⟨249, false, (874957/1000000)⟩, ⟨124, false, (217308648261/250000000000)⟩, ⟨123, false, (9886715151/15625000000)⟩, ⟨14, false, (11621/15625)⟩, ⟨13, false, (494345719/781250000)⟩, ⟨35, false, (42539/50000)⟩, ⟨178, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (35930104669/125000000000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (35127678113/250000000000)⟩, ⟨379, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (7461/50000)⟩, ⟨267, true, (93/1000)⟩, ⟨129, true, (1129013247/10000000000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (279/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked66 : references state65 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 30, 32, 35, 37, 39, 41, 43, 44, 46, 47, 48, 54, 57, 62, 67, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123] = some kept66 := by decide +kernel

def steps66 : List Step := [⟨.barycentric ⟨(1,6,8), 7, 0,2, false⟩, [9, 33, 53, 1, 78, 11, 24], ⟨27, true, (74883/500000)⟩⟩, ⟨.barycentric ⟨(1,6,8), 7, 5,9, false⟩, [10, 34, 54, 2, 56, 36, 21], ⟨579, true, (164119/1000000)⟩⟩, ⟨.barycentric ⟨(6,8,9), 7, 2,1, true⟩, [10, 31, 18, 35, 5, 38, 68], ⟨127, true, (2117/8000)⟩⟩, ⟨.polynomial 57, [68, 4], ⟨128, true, (739717/1000000)⟩⟩, ⟨.polynomial 112, [15, 32, 73], ⟨24, true, (161337/500000)⟩⟩, ⟨.polynomial 0, [82, 9, 67], ⟨13, true, (367543/1000000)⟩⟩, ⟨.polynomial 59, [83, 79, 20], ⟨38, true, (321877/1000000)⟩⟩, ⟨.polynomial 99, [83, 9, 34], ⟨14, true, (428793/1000000)⟩⟩]
def state66 : List Endpoint := [⟨14, true, (428793/1000000)⟩, ⟨38, true, (321877/1000000)⟩, ⟨13, true, (367543/1000000)⟩, ⟨24, true, (161337/500000)⟩, ⟨128, true, (739717/1000000)⟩, ⟨127, true, (2117/8000)⟩, ⟨579, true, (164119/1000000)⟩, ⟨27, true, (74883/500000)⟩] ++ kept66
theorem checked66 : replayWithCorners facts clauses kept66 steps66 = some state66 := by
  decide +kernel

def steps67 : List Step := [⟨.polynomial 61, [80, 18, 40], ⟨239, true, (101239/250000)⟩⟩, ⟨.polynomial 1, [78, 77, 16], ⟨245, true, (446197/1000000)⟩⟩, ⟨.polynomial 103, [32, 7, 37], ⟨124, true, (150659/200000)⟩⟩, ⟨.polynomial 103, [59, 33, 8], ⟨147, false, (63549/250000)⟩⟩, ⟨.polynomial 94, [34, 38, 17], ⟨249, true, (95647/125000)⟩⟩, ⟨.polynomial 94, [60, 35, 18], ⟨279, false, (10323/31250)⟩⟩, ⟨.polynomial 2, [82, 29, 44], ⟨258, true, (485613/1000000)⟩⟩, ⟨.polynomial 113, [82, 41, 13], ⟨259, true, (238837/500000)⟩⟩]
def state67 : List Endpoint := [⟨259, true, (238837/500000)⟩, ⟨258, true, (485613/1000000)⟩, ⟨279, false, (10323/31250)⟩, ⟨249, true, (95647/125000)⟩, ⟨147, false, (63549/250000)⟩, ⟨124, true, (150659/200000)⟩, ⟨245, true, (446197/1000000)⟩, ⟨239, true, (101239/250000)⟩] ++ state66
theorem checked67 : replayWithCorners facts clauses state66 steps67 = some state67 := by
  decide +kernel

def steps68 : List Step := [⟨.polynomial 63, [60, 13, 69], ⟨278, false, (238599/500000)⟩⟩, ⟨.polynomial 64, [82, 32, 50], ⟨278, true, (7139/20000)⟩⟩, ⟨.polynomial 66, [49, 30, 71], ⟨138, true, (499913/1000000)⟩⟩, ⟨.polynomial 104, [31, 79, 48], ⟨389, true, (493041/1000000)⟩⟩, ⟨.polynomial 67, [74, 18, 36], ⟨569, true, (369699/1000000)⟩⟩, ⟨.polynomial 107, [16, 86, 20, 90, 27], ⟨26, true, (47867/500000)⟩⟩, ⟨.polynomial 68, [11, 87, 91, 19, 28], ⟨126, true, (206269/1000000)⟩⟩, ⟨.polynomial 69, [92, 19, 57, 0, 71], ⟨268, true, (110843/1000000)⟩⟩]
def state68 : List Endpoint := [⟨268, true, (110843/1000000)⟩, ⟨126, true, (206269/1000000)⟩, ⟨26, true, (47867/500000)⟩, ⟨569, true, (369699/1000000)⟩, ⟨389, true, (493041/1000000)⟩, ⟨138, true, (499913/1000000)⟩, ⟨278, true, (7139/20000)⟩, ⟨278, false, (238599/500000)⟩] ++ state67
theorem checked68 : replayWithCorners facts clauses state67 steps68 = some state68 := by
  decide +kernel

def steps69 : List Step := [⟨.polynomial 96, [93, 50, 11, 89, 30], ⟨269, true, (99873/500000)⟩⟩, ⟨.polynomial 6, [46, 83, 15, 88, 67], ⟨248, true, (134873/1000000)⟩⟩, ⟨.polynomial 11, [22, 81, 92, 82, 72], ⟨189, true, (15919/125000)⟩⟩, ⟨.polynomial 97, [49, 43, 92, 32, 13], ⟨467, true, (87049/500000)⟩⟩, ⟨.polynomial 114, [10, 46, 54, 81, 41], ⟨789, true, (146443/1000000)⟩⟩, ⟨.polynomial 108, [94, 0, 11, 45, 15], ⟨678, true, (81439/500000)⟩⟩, ⟨.polynomial 12, [23, 88, 53, 93, 70], ⟨48, true, (83279/500000)⟩⟩, ⟨.polynomial 72, [94, 87, 12, 89, 71], ⟨148, true, (44333/250000)⟩⟩]
def state69 : List Endpoint := [⟨148, true, (44333/250000)⟩, ⟨48, true, (83279/500000)⟩, ⟨678, true, (81439/500000)⟩, ⟨789, true, (146443/1000000)⟩, ⟨467, true, (87049/500000)⟩, ⟨189, true, (15919/125000)⟩, ⟨248, true, (134873/1000000)⟩, ⟨269, true, (99873/500000)⟩] ++ state68
theorem checked69 : replayWithCorners facts clauses state68 steps69 = some state69 := by
  decide +kernel

def steps70 : List Step := [⟨.polynomial 109, [95, 52, 12, 90, 72], ⟨489, true, (148721/1000000)⟩⟩, ⟨.polynomial 110, [24, 51, 99, 93, 19], ⟨139, true, (152741/1000000)⟩⟩, ⟨.polynomial 16, [21, 89, 100, 91, 79], ⟨149, true, (112521/1000000)⟩⟩, ⟨.polynomial 100, [97, 22, 54, 56, 1, 104, 83], ⟨369, true, (117749/1000000)⟩⟩, ⟨.polynomial 18, [54, 57, 96, 25, 2, 58, 83], ⟨137, true, (158453/1000000)⟩⟩, ⟨.polynomial 87, [62, 11, 90, 27, 93, 59, 85], ⟨578, true, (187721/1000000)⟩⟩, ⟨.polynomial 19, [91, 25, 11, 60, 56, 12, 86], ⟨789, true, (29703/200000)⟩⟩, ⟨.polynomial 98, [56, 117, 112, 28, 8, 16, 83], ⟨46, true, (8623/62500)⟩⟩]
def state70 : List Endpoint := [⟨46, true, (8623/62500)⟩, ⟨789, true, (29703/200000)⟩, ⟨578, true, (187721/1000000)⟩, ⟨137, true, (158453/1000000)⟩, ⟨369, true, (117749/1000000)⟩, ⟨149, true, (112521/1000000)⟩, ⟨139, true, (152741/1000000)⟩, ⟨489, true, (148721/1000000)⟩] ++ state69
theorem checked70 : replayWithCorners facts clauses state69 steps70 = some state70 := by
  decide +kernel

def kept71 : List Endpoint := [⟨46, true, (8623/62500)⟩, ⟨789, true, (29703/200000)⟩, ⟨578, true, (187721/1000000)⟩, ⟨137, true, (158453/1000000)⟩, ⟨369, true, (117749/1000000)⟩, ⟨149, true, (112521/1000000)⟩, ⟨139, true, (152741/1000000)⟩, ⟨489, true, (148721/1000000)⟩, ⟨148, true, (44333/250000)⟩, ⟨48, true, (83279/500000)⟩, ⟨678, true, (81439/500000)⟩, ⟨467, true, (87049/500000)⟩, ⟨189, true, (15919/125000)⟩, ⟨248, true, (134873/1000000)⟩, ⟨269, true, (99873/500000)⟩, ⟨268, true, (110843/1000000)⟩, ⟨126, true, (206269/1000000)⟩, ⟨26, true, (47867/500000)⟩, ⟨569, true, (369699/1000000)⟩, ⟨138, true, (499913/1000000)⟩, ⟨278, false, (238599/500000)⟩, ⟨259, true, (238837/500000)⟩, ⟨258, true, (485613/1000000)⟩, ⟨249, true, (95647/125000)⟩, ⟨147, false, (63549/250000)⟩, ⟨245, true, (446197/1000000)⟩, ⟨14, true, (428793/1000000)⟩, ⟨13, true, (367543/1000000)⟩, ⟨24, true, (161337/500000)⟩, ⟨128, true, (739717/1000000)⟩, ⟨127, true, (2117/8000)⟩, ⟨27, true, (74883/500000)⟩, ⟨789, false, (26117/100000)⟩, ⟨167, true, (139867/1000000)⟩, ⟨17, true, (197537/1000000)⟩, ⟨16, true, (181543/1000000)⟩, ⟨479, true, (194207/1000000)⟩, ⟨689, false, (549683/1000000)⟩, ⟨168, false, (503593/1000000)⟩, ⟨378, true, (63639/250000)⟩, ⟨679, true, (5629/50000)⟩, ⟨179, true, (24667/250000)⟩, ⟨169, true, (1391/12500)⟩, ⟨589, true, (167281/1000000)⟩, ⟨234, true, (152641/1000000)⟩, ⟨247, true, (175207/500000)⟩, ⟨235, true, (187143/500000)⟩, ⟨356, true, (94143/500000)⟩, ⟨389, false, (18668640983/27500000000)⟩, ⟨358, false, (412919/1000000)⟩, ⟨349, false, (20150292241/25000000000)⟩, ⟨345, false, (412919/1000000)⟩, ⟨289, false, (874957/1000000)⟩, ⟨128, false, (1147881606843/1375000000000)⟩, ⟨259, false, (725737/1000000)⟩, ⟨125, false, (6211004471/7812500000)⟩, ⟨249, false, (874957/1000000)⟩, ⟨124, false, (217308648261/250000000000)⟩, ⟨123, false, (9886715151/15625000000)⟩, ⟨14, false, (11621/15625)⟩, ⟨13, false, (494345719/781250000)⟩, ⟨35, false, (42539/50000)⟩, ⟨178, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (35930104669/125000000000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (35127678113/250000000000)⟩, ⟨379, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (7461/50000)⟩, ⟨267, true, (93/1000)⟩, ⟨129, true, (1129013247/10000000000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (279/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked71 : references state70 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 14, 15, 16, 17, 18, 19, 21, 23, 24, 25, 27, 28, 30, 32, 34, 35, 36, 37, 39, 40, 41, 42, 44, 45, 48, 49, 52, 56, 58, 59, 60, 61, 62, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 114, 115, 116, 117, 118] = some kept71 := by decide +kernel

def steps71 : List Step := [⟨.polynomial 75, [13, 41, 7, 30, 23, 62, 52], ⟨147, true, (1769/12500)⟩⟩, ⟨.polynomial 115, [23, 42, 44, 31, 22, 63, 53], ⟨157, true, (156127/1000000)⟩⟩, ⟨.polynomial 116, [75, 64, 69, 5, 74, 0, 26], ⟨358, true, (33937/200000)⟩⟩, ⟨.polynomial 76, [47, 65, 48, 22, 83, 11, 56], ⟨347, true, (57221/200000)⟩⟩, ⟨.polynomial 30, [50, 66, 80, 23, 84, 69, 57], ⟨357, true, (193449/1000000)⟩⟩, ⟨.polynomial 89, [79, 17, 45, 34, 19, 67, 43], ⟨279, true, (56443/250000)⟩⟩, ⟨.polynomial 101, [34, 39, 32, 80, 92, 17, 63], ⟨67, true, (14553/125000)⟩⟩, ⟨.polynomial 90, [69, 25, 9, 49, 72, 47, 44], ⟨157, true, (79711/500000)⟩⟩]
def state71 : List Endpoint := [⟨157, true, (79711/500000)⟩, ⟨67, true, (14553/125000)⟩, ⟨279, true, (56443/250000)⟩, ⟨357, true, (193449/1000000)⟩, ⟨347, true, (57221/200000)⟩, ⟨358, true, (33937/200000)⟩, ⟨157, true, (156127/1000000)⟩, ⟨147, true, (1769/12500)⟩] ++ kept71
theorem checked71 : replayWithCorners facts clauses kept71 steps71 = some state71 := by
  decide +kernel

def steps72 : List Step := [⟨.polynomial 35, [25, 8, 86], ⟨24, true, (163351/500000)⟩⟩, ⟨.polynomial 79, [94, 2, 79], ⟨37, true, (37803/125000)⟩⟩, ⟨.polynomial 117, [94, 44, 9], ⟨14, true, (432057/1000000)⟩⟩, ⟨.polynomial 91, [94, 4, 74], ⟨56, true, (37803/125000)⟩⟩, ⟨.polynomial 118, [57, 42, 11], ⟨124, true, (756559/1000000)⟩⟩, ⟨.polynomial 40, [91, 87, 24], ⟨247, true, (180049/500000)⟩⟩, ⟨.polynomial 41, [70, 8, 50], ⟨247, false, (227489/500000)⟩⟩, ⟨.polynomial 41, [1, 9, 51], ⟨249, true, (780077/1000000)⟩⟩]
def state72 : List Endpoint := [⟨249, true, (780077/1000000)⟩, ⟨247, false, (227489/500000)⟩, ⟨247, true, (180049/500000)⟩, ⟨124, true, (756559/1000000)⟩, ⟨56, true, (37803/125000)⟩, ⟨14, true, (432057/1000000)⟩, ⟨37, true, (37803/125000)⟩, ⟨24, true, (163351/500000)⟩] ++ state71
theorem checked72 : replayWithCorners facts clauses state71 steps72 = some state72 := by
  decide +kernel

def steps73 : List Step := [⟨.polynomial 41, [2, 72, 10], ⟨479, false, (289087/1000000)⟩⟩, ⟨.polynomial 43, [91, 32, 27], ⟨278, true, (366721/1000000)⟩⟩, ⟨.polynomial 45, [21, 57, 80], ⟨138, true, (506009/1000000)⟩⟩, ⟨.polynomial 46, [18, 30, 52], ⟨146, true, (91097/200000)⟩⟩, ⟨.polynomial 47, [31, 56, 60], ⟨469, true, (96177/200000)⟩⟩, ⟨.polynomial 49, [54, 83, 31], ⟨168, true, (79149/200000)⟩⟩, ⟨.polynomial 52, [102, 7], ⟨234, true, (30983/200000)⟩⟩, ⟨.polynomial 82, [41, 60], ⟨589, true, (3421/20000)⟩⟩]
def state73 : List Endpoint := [⟨589, true, (3421/20000)⟩, ⟨234, true, (30983/200000)⟩, ⟨168, true, (79149/200000)⟩, ⟨469, true, (96177/200000)⟩, ⟨146, true, (91097/200000)⟩, ⟨138, true, (506009/1000000)⟩, ⟨278, true, (366721/1000000)⟩, ⟨479, false, (289087/1000000)⟩] ++ state72
theorem checked73 : replayWithCorners facts clauses state72 steps73 = some state73 := by
  decide +kernel

def steps74 : List Step := [⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [85, 71, 12, 109, 106, 30, 88], ⟨169, true, (22847/200000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [86, 20, 108, 15, 107, 31, 89], ⟨179, true, (9953/100000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,8, true⟩, [86, 97, 61, 111, 35, 98, 34], ⟨468, true, (23241/200000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,9, false⟩, [85, 98, 43, 108, 21, 96, 1], ⟨679, true, (56737/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 2,8, false⟩, [85, 8, 44, 106, 41, 57], ⟨268, true, (27787/250000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 2,1, false⟩, [86, 28, 59, 15, 86], ⟨127, false, (367617/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,8, false⟩, [87, 29, 60, 16, 109, 102, 11], ⟨378, true, (264097/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 1,8, false⟩, [88, 30, 61, 17, 84, 39], ⟨178, false, (90423/500000)⟩⟩]
def state74 : List Endpoint := [⟨178, false, (90423/500000)⟩, ⟨378, true, (264097/1000000)⟩, ⟨127, false, (367617/1000000)⟩, ⟨268, true, (27787/250000)⟩, ⟨679, true, (56737/500000)⟩, ⟨468, true, (23241/200000)⟩, ⟨179, true, (9953/100000)⟩, ⟨169, true, (22847/200000)⟩] ++ state73
theorem checked74 : replayWithCorners facts clauses state73 steps74 = some state74 := by
  decide +kernel

def kept75 : List Endpoint := [⟨178, false, (90423/500000)⟩, ⟨378, true, (264097/1000000)⟩, ⟨127, false, (367617/1000000)⟩, ⟨268, true, (27787/250000)⟩, ⟨679, true, (56737/500000)⟩, ⟨468, true, (23241/200000)⟩, ⟨179, true, (9953/100000)⟩, ⟨169, true, (22847/200000)⟩, ⟨589, true, (3421/20000)⟩, ⟨234, true, (30983/200000)⟩, ⟨168, true, (79149/200000)⟩, ⟨469, true, (96177/200000)⟩, ⟨278, true, (366721/1000000)⟩, ⟨479, false, (289087/1000000)⟩, ⟨249, true, (780077/1000000)⟩, ⟨247, false, (227489/500000)⟩, ⟨247, true, (180049/500000)⟩, ⟨124, true, (756559/1000000)⟩, ⟨14, true, (432057/1000000)⟩, ⟨24, true, (163351/500000)⟩, ⟨157, true, (79711/500000)⟩, ⟨279, true, (56443/250000)⟩, ⟨347, true, (57221/200000)⟩, ⟨358, true, (33937/200000)⟩, ⟨147, true, (1769/12500)⟩, ⟨46, true, (8623/62500)⟩, ⟨789, true, (29703/200000)⟩, ⟨137, true, (158453/1000000)⟩, ⟨369, true, (117749/1000000)⟩, ⟨149, true, (112521/1000000)⟩, ⟨489, true, (148721/1000000)⟩, ⟨148, true, (44333/250000)⟩, ⟨678, true, (81439/500000)⟩, ⟨467, true, (87049/500000)⟩, ⟨248, true, (134873/1000000)⟩, ⟨569, true, (369699/1000000)⟩, ⟨278, false, (238599/500000)⟩, ⟨245, true, (446197/1000000)⟩, ⟨13, true, (367543/1000000)⟩, ⟨127, true, (2117/8000)⟩, ⟨27, true, (74883/500000)⟩, ⟨789, false, (26117/100000)⟩, ⟨235, true, (187143/500000)⟩, ⟨356, true, (94143/500000)⟩, ⟨389, false, (18668640983/27500000000)⟩, ⟨358, false, (412919/1000000)⟩, ⟨349, false, (20150292241/25000000000)⟩, ⟨345, false, (412919/1000000)⟩, ⟨289, false, (874957/1000000)⟩, ⟨128, false, (1147881606843/1375000000000)⟩, ⟨259, false, (725737/1000000)⟩, ⟨125, false, (6211004471/7812500000)⟩, ⟨249, false, (874957/1000000)⟩, ⟨124, false, (217308648261/250000000000)⟩, ⟨123, false, (9886715151/15625000000)⟩, ⟨14, false, (11621/15625)⟩, ⟨35, false, (42539/50000)⟩, ⟨178, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (35930104669/125000000000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (35127678113/250000000000)⟩, ⟨379, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨129, true, (1129013247/10000000000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (279/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked75 : references state74 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 14, 15, 16, 17, 18, 19, 21, 23, 24, 26, 28, 29, 31, 32, 33, 35, 36, 37, 39, 40, 42, 43, 45, 50, 52, 57, 59, 62, 63, 64, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118] = some kept75 := by decide +kernel

def steps75 : List Step := [⟨.barycentric ⟨(2,4,7), 6, 0,2, false⟩, [15, 33, 68, 72, 19, 40], ⟨26, true, (6087/62500)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 2,1, true⟩, [16, 34, 69, 73, 18, 40], ⟨126, true, (41747/200000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 2,9, true⟩, [17, 35, 70, 74, 16, 23], ⟨269, true, (205601/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 4,9, true⟩, [18, 36, 71, 75, 55, 16], ⟨469, false, (144089/250000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 1,8, false⟩, [19, 37, 72, 76, 53, 35, 4], ⟨168, false, (494257/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 8,9, true⟩, [20, 38, 73, 77, 53, 35, 46], ⟨689, false, (540251/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 4,1, true⟩, [58, 17, 3, 78, 59, 35], ⟨146, false, (560627/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 6, 4,5, false⟩, [56, 17, 10, 5, 44, 70, 69], ⟨456, true, (266757/1000000)⟩⟩]
def state75 : List Endpoint := [⟨456, true, (266757/1000000)⟩, ⟨146, false, (560627/1000000)⟩, ⟨689, false, (540251/1000000)⟩, ⟨168, false, (494257/1000000)⟩, ⟨469, false, (144089/250000)⟩, ⟨269, true, (205601/1000000)⟩, ⟨126, true, (41747/200000)⟩, ⟨26, true, (6087/62500)⟩] ++ kept75
theorem checked75 : replayWithCorners facts clauses kept75 steps75 = some state75 := by
  decide +kernel

def steps76 : List Step := [⟨.barycentric ⟨(2,8,1), 7, 2,4, true⟩, [57, 65, 20, 47, 61, 42], ⟨247, false, (113529/250000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 7, 4,9, false⟩, [58, 66, 21, 48, 23, 38, 39], ⟨479, true, (99181/500000)⟩⟩, ⟨.barycentric ⟨(2,8,7), 6, 2,4, true⟩, [46, 42, 13, 78, 1, 44], ⟨246, false, (18433/100000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 0,1, true⟩, [57, 1, 75, 33, 49, 29, 87], ⟨17, true, (199687/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,9), 7, 1,6, false⟩, [56, 38, 76, 13, 78, 22, 19], ⟨167, true, (28547/200000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 2,1, true⟩, [9, 17, 3, 46, 30, 11, 82], ⟨127, true, (8519/31250)⟩⟩, ⟨.barycentric ⟨(1,6,8), 7, 2,4, true⟩, [9, 46, 71, 1, 67, 3, 48], ⟨247, false, (450389/1000000)⟩⟩, ⟨.barycentric ⟨(1,6,8), 7, 4,6, false⟩, [10, 47, 72, 2, 8, 20], ⟨467, false, (259679/1000000)⟩⟩]
def state76 : List Endpoint := [⟨467, false, (259679/1000000)⟩, ⟨247, false, (450389/1000000)⟩, ⟨127, true, (8519/31250)⟩, ⟨167, true, (28547/200000)⟩, ⟨17, true, (199687/1000000)⟩, ⟨246, false, (18433/100000)⟩, ⟨479, true, (99181/500000)⟩, ⟨247, false, (113529/250000)⟩] ++ state75
theorem checked76 : replayWithCorners facts clauses state75 steps76 = some state76 := by
  decide +kernel

def steps77 : List Step := [⟨.barycentric ⟨(1,6,8), 7, 5,9, false⟩, [11, 48, 73, 3, 75, 51, 24], ⟨579, true, (167603/1000000)⟩⟩, ⟨.polynomial 57, [85, 4], ⟨128, true, (148517/200000)⟩⟩, ⟨.polynomial 112, [17, 43, 90], ⟨24, true, (8209/25000)⟩⟩, ⟨.polynomial 99, [97, 7, 43], ⟨14, true, (434207/1000000)⟩⟩, ⟨.polynomial 61, [95, 17, 48], ⟨239, true, (8327/20000)⟩⟩, ⟨.polynomial 1, [93, 92, 13], ⟨245, true, (452757/1000000)⟩⟩, ⟨.polynomial 103, [38, 8, 46], ⟨124, true, (387113/500000)⟩⟩, ⟨.polynomial 94, [39, 44, 13], ⟨249, true, (98029/125000)⟩⟩]
def state77 : List Endpoint := [⟨249, true, (98029/125000)⟩, ⟨124, true, (387113/500000)⟩, ⟨245, true, (452757/1000000)⟩, ⟨239, true, (8327/20000)⟩, ⟨14, true, (434207/1000000)⟩, ⟨24, true, (8209/25000)⟩, ⟨128, true, (148517/200000)⟩, ⟨579, true, (167603/1000000)⟩] ++ state76
theorem checked77 : replayWithCorners facts clauses state76 steps77 = some state77 := by
  decide +kernel

def kept78 : List Endpoint := [⟨249, true, (98029/125000)⟩, ⟨124, true, (387113/500000)⟩, ⟨245, true, (452757/1000000)⟩, ⟨239, true, (8327/20000)⟩, ⟨14, true, (434207/1000000)⟩, ⟨24, true, (8209/25000)⟩, ⟨128, true, (148517/200000)⟩, ⟨579, true, (167603/1000000)⟩, ⟨467, false, (259679/1000000)⟩, ⟨247, false, (450389/1000000)⟩, ⟨127, true, (8519/31250)⟩, ⟨167, true, (28547/200000)⟩, ⟨479, true, (99181/500000)⟩, ⟨689, false, (540251/1000000)⟩, ⟨168, false, (494257/1000000)⟩, ⟨469, false, (144089/250000)⟩, ⟨378, true, (264097/1000000)⟩, ⟨127, false, (367617/1000000)⟩, ⟨268, true, (27787/250000)⟩, ⟨679, true, (56737/500000)⟩, ⟨179, true, (9953/100000)⟩, ⟨169, true, (22847/200000)⟩, ⟨589, true, (3421/20000)⟩, ⟨234, true, (30983/200000)⟩, ⟨247, true, (180049/500000)⟩, ⟨157, true, (79711/500000)⟩, ⟨358, true, (33937/200000)⟩, ⟨789, true, (29703/200000)⟩, ⟨137, true, (158453/1000000)⟩, ⟨149, true, (112521/1000000)⟩, ⟨678, true, (81439/500000)⟩, ⟨467, true, (87049/500000)⟩, ⟨248, true, (134873/1000000)⟩, ⟨235, true, (187143/500000)⟩, ⟨356, true, (94143/500000)⟩, ⟨389, false, (18668640983/27500000000)⟩, ⟨358, false, (412919/1000000)⟩, ⟨345, false, (412919/1000000)⟩, ⟨289, false, (874957/1000000)⟩, ⟨128, false, (1147881606843/1375000000000)⟩, ⟨259, false, (725737/1000000)⟩, ⟨125, false, (6211004471/7812500000)⟩, ⟨249, false, (874957/1000000)⟩, ⟨124, false, (217308648261/250000000000)⟩, ⟨123, false, (9886715151/15625000000)⟩, ⟨14, false, (11621/15625)⟩, ⟨35, false, (42539/50000)⟩, ⟨178, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (35930104669/125000000000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨129, true, (1129013247/10000000000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (279/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked78 : references state77 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 14, 18, 19, 20, 25, 26, 27, 28, 30, 31, 32, 33, 40, 44, 47, 50, 51, 53, 56, 57, 58, 66, 67, 68, 69, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 103, 104] = some kept78 := by decide +kernel

def steps78 : List Step := [⟨.polynomial 94, [42, 24, 12], ⟨279, false, (316497/1000000)⟩⟩, ⟨.polynomial 63, [40, 11, 48], ⟨278, false, (93843/200000)⟩⟩, ⟨.polynomial 64, [59, 20, 32], ⟨278, true, (183513/500000)⟩⟩, ⟨.polynomial 64, [1, 60, 33], ⟨268, false, (213337/1000000)⟩⟩, ⟨.polynomial 66, [32, 20, 51], ⟨138, true, (10311/20000)⟩⟩, ⟨.polynomial 104, [21, 58, 32], ⟨389, true, (126403/250000)⟩⟩, ⟨.polynomial 119, [37, 18, 25], ⟨469, true, (242967/500000)⟩⟩, ⟨.polynomial 67, [55, 14, 26], ⟨569, true, (374077/1000000)⟩⟩]
def state78 : List Endpoint := [⟨569, true, (374077/1000000)⟩, ⟨469, true, (242967/500000)⟩, ⟨389, true, (126403/250000)⟩, ⟨138, true, (10311/20000)⟩, ⟨268, false, (213337/1000000)⟩, ⟨278, true, (183513/500000)⟩, ⟨278, false, (93843/200000)⟩, ⟨279, false, (316497/1000000)⟩] ++ kept78
theorem checked78 : replayWithCorners facts clauses kept78 steps78 = some state78 := by
  decide +kernel

def steps79 : List Step := [⟨.polynomial 68, [9, 65, 69, 18, 17], ⟨126, true, (108079/500000)⟩⟩, ⟨.polynomial 69, [70, 15, 41, 0, 52], ⟨268, true, (112989/1000000)⟩⟩, ⟨.polynomial 6, [33, 62, 12, 66, 47], ⟨248, true, (136863/1000000)⟩⟩, ⟨.polynomial 120, [13, 40, 12, 62, 53], ⟨145, true, (70259/500000)⟩⟩, ⟨.polynomial 11, [18, 61, 70, 62, 53], ⟨189, true, (127687/1000000)⟩⟩, ⟨.polynomial 121, [74, 32, 70, 6, 21], ⟨269, true, (53667/250000)⟩⟩, ⟨.polynomial 122, [77, 34, 24, 67, 13], ⟨137, true, (167841/1000000)⟩⟩, ⟨.polynomial 97, [39, 34, 72, 27, 23], ⟨279, true, (45679/200000)⟩⟩]
def state79 : List Endpoint := [⟨279, true, (45679/200000)⟩, ⟨137, true, (167841/1000000)⟩, ⟨269, true, (53667/250000)⟩, ⟨189, true, (127687/1000000)⟩, ⟨145, true, (70259/500000)⟩, ⟨248, true, (136863/1000000)⟩, ⟨268, true, (112989/1000000)⟩, ⟨126, true, (108079/500000)⟩] ++ state78
theorem checked79 : replayWithCorners facts clauses state78 steps79 = some state79 := by
  decide +kernel

def steps80 : List Step := [⟨.polynomial 97, [40, 35, 73, 28, 15], ⟨467, true, (187393/1000000)⟩⟩, ⟨.polynomial 114, [14, 37, 1, 64, 34], ⟨789, true, (157149/1000000)⟩⟩, ⟨.polynomial 108, [75, 0, 15, 37, 17], ⟨678, true, (177767/1000000)⟩⟩, ⟨.polynomial 72, [75, 69, 14, 71, 55], ⟨148, true, (90427/500000)⟩⟩, ⟨.polynomial 109, [76, 42, 14, 72, 56], ⟨489, true, (152401/1000000)⟩⟩, ⟨.polynomial 110, [24, 41, 79, 74, 20], ⟨139, true, (82053/500000)⟩⟩, ⟨.polynomial 16, [22, 71, 80, 73, 62], ⟨149, true, (114963/1000000)⟩⟩, ⟨.polynomial 87, [48, 12, 70, 25, 73, 47, 66], ⟨578, true, (9631/50000)⟩⟩]
def state80 : List Endpoint := [⟨578, true, (9631/50000)⟩, ⟨149, true, (114963/1000000)⟩, ⟨139, true, (82053/500000)⟩, ⟨489, true, (152401/1000000)⟩, ⟨148, true, (90427/500000)⟩, ⟨678, true, (177767/1000000)⟩, ⟨789, true, (157149/1000000)⟩, ⟨467, true, (187393/1000000)⟩] ++ state79
theorem checked80 : replayWithCorners facts clauses state79 steps80 = some state80 := by
  decide +kernel

def steps81 : List Step := [⟨.polynomial 123, [76, 88, 50, 85, 80, 84, 20], ⟨345, true, (155053/1000000)⟩⟩, ⟨.polynomial 75, [14, 45, 4, 35, 25, 72, 63], ⟨147, true, (18301/125000)⟩⟩, ⟨.polynomial 30, [59, 73, 85, 21, 89, 76, 65], ⟨357, true, (195191/1000000)⟩⟩, ⟨.polynomial 89, [84, 14, 46, 33, 13, 74, 41], ⟨279, true, (29363/125000)⟩⟩, ⟨.polynomial 101, [33, 39, 32, 85, 96, 11, 71], ⟨67, true, (15053/125000)⟩⟩, ⟨.polynomial 124, [30, 48, 3, 15, 53, 50, 44], ⟨127, true, (278333/1000000)⟩⟩, ⟨.polynomial 90, [77, 22, 6, 51, 80, 49, 43], ⟨157, true, (165497/1000000)⟩⟩, ⟨.polynomial 125, [33, 50, 91, 43, 92, 38, 30], ⟨456, true, (269863/1000000)⟩⟩]
def state81 : List Endpoint := [⟨456, true, (269863/1000000)⟩, ⟨157, true, (165497/1000000)⟩, ⟨127, true, (278333/1000000)⟩, ⟨67, true, (15053/125000)⟩, ⟨279, true, (29363/125000)⟩, ⟨357, true, (195191/1000000)⟩, ⟨147, true, (18301/125000)⟩, ⟨345, true, (155053/1000000)⟩] ++ state80
theorem checked81 : replayWithCorners facts clauses state80 steps81 = some state81 := by
  decide +kernel

def kept82 : List Endpoint := [⟨456, true, (269863/1000000)⟩, ⟨157, true, (165497/1000000)⟩, ⟨127, true, (278333/1000000)⟩, ⟨67, true, (15053/125000)⟩, ⟨279, true, (29363/125000)⟩, ⟨357, true, (195191/1000000)⟩, ⟨147, true, (18301/125000)⟩, ⟨345, true, (155053/1000000)⟩, ⟨149, true, (114963/1000000)⟩, ⟨139, true, (82053/500000)⟩, ⟨489, true, (152401/1000000)⟩, ⟨148, true, (90427/500000)⟩, ⟨678, true, (177767/1000000)⟩, ⟨789, true, (157149/1000000)⟩, ⟨467, true, (187393/1000000)⟩, ⟨137, true, (167841/1000000)⟩, ⟨269, true, (53667/250000)⟩, ⟨145, true, (70259/500000)⟩, ⟨248, true, (136863/1000000)⟩, ⟨268, true, (112989/1000000)⟩, ⟨126, true, (108079/500000)⟩, ⟨569, true, (374077/1000000)⟩, ⟨167, true, (28547/200000)⟩, ⟨479, true, (99181/500000)⟩, ⟨689, false, (540251/1000000)⟩, ⟨378, true, (264097/1000000)⟩, ⟨679, true, (56737/500000)⟩, ⟨247, true, (180049/500000)⟩, ⟨356, true, (94143/500000)⟩, ⟨389, false, (18668640983/27500000000)⟩, ⟨358, false, (412919/1000000)⟩, ⟨345, false, (412919/1000000)⟩, ⟨289, false, (874957/1000000)⟩, ⟨128, false, (1147881606843/1375000000000)⟩, ⟨249, false, (874957/1000000)⟩, ⟨124, false, (217308648261/250000000000)⟩, ⟨123, false, (9886715151/15625000000)⟩, ⟨14, false, (11621/15625)⟩, ⟨35, false, (42539/50000)⟩, ⟨178, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (35930104669/125000000000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨129, true, (1129013247/10000000000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (279/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked82 : references state81 [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 12, 13, 14, 15, 17, 18, 20, 21, 22, 23, 24, 43, 44, 45, 48, 51, 56, 66, 67, 68, 69, 70, 71, 74, 75, 76, 77, 78, 79, 80, 81, 82, 84, 85, 86, 87, 88, 89, 90, 92, 93, 94, 95, 96, 97, 98, 99, 100] = some kept82 := by decide +kernel

def steps82 : List Step := [⟨.polynomial 79, [57, 3, 45], ⟨37, true, (38303/125000)⟩⟩, ⟨.polynomial 91, [57, 4, 41], ⟨56, true, (38303/125000)⟩⟩, ⟨.polynomial 39, [53, 52, 2], ⟨245, true, (455863/1000000)⟩⟩, ⟨.polynomial 118, [30, 5, 9], ⟨124, true, (784839/1000000)⟩⟩, ⟨.polynomial 40, [55, 52, 18], ⟨247, true, (373393/1000000)⟩⟩, ⟨.polynomial 93, [56, 39, 21], ⟨469, false, (567289/1000000)⟩⟩, ⟨.polynomial 41, [40, 10, 29], ⟨247, false, (441691/1000000)⟩⟩, ⟨.polynomial 41, [2, 11, 30], ⟨249, true, (806659/1000000)⟩⟩]
def state82 : List Endpoint := [⟨249, true, (806659/1000000)⟩, ⟨247, false, (441691/1000000)⟩, ⟨469, false, (567289/1000000)⟩, ⟨247, true, (373393/1000000)⟩, ⟨124, true, (784839/1000000)⟩, ⟨245, true, (455863/1000000)⟩, ⟨56, true, (38303/125000)⟩, ⟨37, true, (38303/125000)⟩] ++ kept82
theorem checked82 : replayWithCorners facts clauses kept82 steps82 = some state82 := by
  decide +kernel

def steps83 : List Step := [⟨.polynomial 126, [10, 41, 47], ⟨278, false, (46349/100000)⟩⟩, ⟨.polynomial 43, [57, 28, 21], ⟨278, true, (95939/250000)⟩⟩, ⟨.polynomial 127, [0, 14, 23], ⟨289, true, (775809/1000000)⟩⟩, ⟨.polynomial 45, [26, 36, 50], ⟨138, true, (262469/500000)⟩⟩, ⟨.polynomial 46, [18, 26, 34], ⟨146, true, (59567/125000)⟩⟩, ⟨.polynomial 47, [27, 7, 39], ⟨479, false, (133211/500000)⟩⟩, ⟨.polynomial 47, [28, 37, 40], ⟨469, true, (499229/1000000)⟩⟩, ⟨.polynomial 49, [37, 54, 27], ⟨168, true, (206751/500000)⟩⟩]
def state83 : List Endpoint := [⟨168, true, (206751/500000)⟩, ⟨469, true, (499229/1000000)⟩, ⟨479, false, (133211/500000)⟩, ⟨146, true, (59567/125000)⟩, ⟨138, true, (262469/500000)⟩, ⟨289, true, (775809/1000000)⟩, ⟨278, true, (95939/250000)⟩, ⟨278, false, (46349/100000)⟩] ++ state82
theorem checked83 : replayWithCorners facts clauses state82 steps83 = some state83 := by
  decide +kernel

def steps84 : List Step := [⟨.polynomial 82, [37, 40], ⟨589, true, (7061/40000)⟩⟩, ⟨.polynomial 128, [24], ⟨135, false, (844947/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [56, 46, 16, 75, 73, 27, 59], ⟨169, true, (11861/100000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [57, 24, 75, 18, 74, 28, 60], ⟨179, true, (25193/250000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,9, false⟩, [56, 66, 40, 74, 24, 64, 0], ⟨679, true, (114999/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 2,1, false⟩, [56, 27, 23, 16, 56], ⟨127, false, (174717/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,8, false⟩, [57, 28, 24, 17, 74, 69, 10], ⟨378, true, (55709/200000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 1,8, false⟩, [58, 29, 25, 18, 56, 34], ⟨178, false, (37747/250000)⟩⟩]
def state84 : List Endpoint := [⟨178, false, (37747/250000)⟩, ⟨378, true, (55709/200000)⟩, ⟨127, false, (174717/500000)⟩, ⟨679, true, (114999/1000000)⟩, ⟨179, true, (25193/250000)⟩, ⟨169, true, (11861/100000)⟩, ⟨135, false, (844947/1000000)⟩, ⟨589, true, (7061/40000)⟩] ++ state83
theorem checked84 : replayWithCorners facts clauses state83 steps84 = some state84 := by
  decide +kernel

def steps85 : List Step := [⟨.barycentric ⟨(2,4,7), 6, 2,1, true⟩, [17, 38, 72, 75, 20, 26], ⟨126, true, (44771/200000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 2,9, true⟩, [18, 39, 73, 76, 17, 29], ⟨269, true, (43861/200000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 4,9, true⟩, [19, 40, 74, 77, 60, 12], ⟨469, false, (281301/500000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 1,7, false⟩, [20, 41, 75, 78, 5, 33], ⟨167, false, (85729/500000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 1,8, false⟩, [21, 42, 76, 79, 61, 39, 4], ⟨168, false, (59623/125000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 2,8, false⟩, [63, 14, 3, 80, 47, 18], ⟨268, true, (23353/200000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 8,9, true⟩, [64, 15, 4, 81, 62, 40], ⟨689, false, (262227/500000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 6, 4,5, false⟩, [64, 15, 1, 6, 28, 48, 74], ⟨456, true, (139689/500000)⟩⟩]
def state85 : List Endpoint := [⟨456, true, (139689/500000)⟩, ⟨689, false, (262227/500000)⟩, ⟨268, true, (23353/200000)⟩, ⟨168, false, (59623/125000)⟩, ⟨167, false, (85729/500000)⟩, ⟨469, false, (281301/500000)⟩, ⟨269, true, (43861/200000)⟩, ⟨126, true, (44771/200000)⟩] ++ state84
theorem checked85 : replayWithCorners facts clauses state84 steps85 = some state85 := by
  decide +kernel

def kept86 : List Endpoint := [⟨456, true, (139689/500000)⟩, ⟨689, false, (262227/500000)⟩, ⟨268, true, (23353/200000)⟩, ⟨168, false, (59623/125000)⟩, ⟨167, false, (85729/500000)⟩, ⟨469, false, (281301/500000)⟩, ⟨269, true, (43861/200000)⟩, ⟨126, true, (44771/200000)⟩, ⟨378, true, (55709/200000)⟩, ⟨679, true, (114999/1000000)⟩, ⟨179, true, (25193/250000)⟩, ⟨169, true, (11861/100000)⟩, ⟨135, false, (844947/1000000)⟩, ⟨589, true, (7061/40000)⟩, ⟨168, true, (206751/500000)⟩, ⟨146, true, (59567/125000)⟩, ⟨278, true, (95939/250000)⟩, ⟨278, false, (46349/100000)⟩, ⟨249, true, (806659/1000000)⟩, ⟨247, true, (373393/1000000)⟩, ⟨124, true, (784839/1000000)⟩, ⟨157, true, (165497/1000000)⟩, ⟨127, true, (278333/1000000)⟩, ⟨357, true, (195191/1000000)⟩, ⟨149, true, (114963/1000000)⟩, ⟨489, true, (152401/1000000)⟩, ⟨148, true, (90427/500000)⟩, ⟨678, true, (177767/1000000)⟩, ⟨789, true, (157149/1000000)⟩, ⟨467, true, (187393/1000000)⟩, ⟨137, true, (167841/1000000)⟩, ⟨248, true, (136863/1000000)⟩, ⟨389, false, (18668640983/27500000000)⟩, ⟨358, false, (412919/1000000)⟩, ⟨345, false, (412919/1000000)⟩, ⟨289, false, (874957/1000000)⟩, ⟨128, false, (1147881606843/1375000000000)⟩, ⟨249, false, (874957/1000000)⟩, ⟨124, false, (217308648261/250000000000)⟩, ⟨14, false, (11621/15625)⟩, ⟨178, true, (93/1000)⟩, ⟨158, true, (35930104669/125000000000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨129, true, (1129013247/10000000000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (279/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked86 : references state85 [0, 1, 2, 3, 4, 5, 6, 7, 9, 11, 12, 13, 14, 15, 16, 19, 22, 23, 24, 27, 28, 33, 34, 37, 40, 42, 43, 44, 45, 46, 47, 50, 61, 62, 63, 64, 65, 66, 67, 69, 71, 74, 75, 76, 78, 79, 80, 81, 82, 83, 84, 85, 87, 90] = some kept86 := by decide +kernel

def steps86 : List Step := [⟨.barycentric ⟨(2,8,1), 7, 2,4, true⟩, [36, 40, 16, 22, 38, 31], ⟨247, false, (87393/200000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 7, 4,9, false⟩, [37, 41, 17, 23, 19, 25, 26], ⟨479, true, (409/2000)⟩⟩, ⟨.barycentric ⟨(2,8,7), 6, 2,4, true⟩, [19, 29, 4, 48, 1, 33], ⟨246, false, (19279/125000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 4,8, true⟩, [15, 24, 33, 26, 48, 45, 29], ⟨478, true, (22659/200000)⟩⟩, ⟨.barycentric ⟨(3,8,9), 7, 1,6, false⟩, [36, 32, 47, 12, 48, 18, 15], ⟨167, true, (29483/200000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 2,1, true⟩, [10, 14, 3, 34, 25, 12, 52], ⟨127, true, (290579/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 2,9, true⟩, [11, 15, 4, 35, 24, 12], ⟨279, true, (1223/5000)⟩⟩, ⟨.barycentric ⟨(1,6,8), 7, 2,4, true⟩, [10, 34, 47, 2, 45, 4, 38], ⟨247, false, (209443/500000)⟩⟩]
def state86 : List Endpoint := [⟨247, false, (209443/500000)⟩, ⟨279, true, (1223/5000)⟩, ⟨127, true, (290579/1000000)⟩, ⟨167, true, (29483/200000)⟩, ⟨478, true, (22659/200000)⟩, ⟨246, false, (19279/125000)⟩, ⟨479, true, (409/2000)⟩, ⟨247, false, (87393/200000)⟩] ++ kept86
theorem checked86 : replayWithCorners facts clauses kept86 steps86 = some state86 := by
  decide +kernel

def steps87 : List Step := [⟨.barycentric ⟨(1,6,8), 7, 4,1, false⟩, [11, 35, 48, 3, 23, 34], ⟨147, true, (74403/500000)⟩⟩, ⟨.barycentric ⟨(1,6,8), 7, 6,8, true⟩, [12, 36, 49, 4, 12], ⟨678, false, (236569/1000000)⟩⟩, ⟨.polynomial 1, [59, 58, 10], ⟨245, true, (232689/500000)⟩⟩, ⟨.polynomial 103, [30, 5, 2], ⟨124, true, (406389/500000)⟩⟩, ⟨.polynomial 103, [50, 31, 3], ⟨127, false, (86759/250000)⟩⟩, ⟨.polynomial 62, [5, 62, 59], ⟨467, false, (116443/500000)⟩⟩, ⟨.polynomial 94, [33, 7, 12], ⟨249, true, (822493/1000000)⟩⟩, ⟨.polynomial 94, [52, 34, 13], ⟨279, false, (37133/125000)⟩⟩]
def state87 : List Endpoint := [⟨279, false, (37133/125000)⟩, ⟨249, true, (822493/1000000)⟩, ⟨467, false, (116443/500000)⟩, ⟨127, false, (86759/250000)⟩, ⟨124, true, (406389/500000)⟩, ⟨245, true, (232689/500000)⟩, ⟨678, false, (236569/1000000)⟩, ⟨147, true, (74403/500000)⟩] ++ state86
theorem checked87 : replayWithCorners facts clauses state86 steps87 = some state87 := by
  decide +kernel

def steps88 : List Step := [⟨.polynomial 63, [52, 10, 56], ⟨278, false, (112811/250000)⟩⟩, ⟨.polynomial 66, [47, 25, 57], ⟨138, true, (269693/500000)⟩⟩, ⟨.polynomial 104, [26, 61, 46], ⟨389, true, (264347/500000)⟩⟩, ⟨.polynomial 129, [10, 48, 14], ⟨146, true, (241807/500000)⟩⟩, ⟨.polynomial 119, [49, 18, 29], ⟨469, true, (126723/250000)⟩⟩, ⟨.polynomial 130, [72, 52, 71, 40, 4], ⟨234, true, (20197/125000)⟩⟩, ⟨.polynomial 6, [0, 64, 11, 67, 56], ⟨248, true, (70603/500000)⟩⟩, ⟨.polynomial 131, [76, 47, 75, 11, 62], ⟨129, true, (116007/1000000)⟩⟩]
def state88 : List Endpoint := [⟨129, true, (116007/1000000)⟩, ⟨248, true, (70603/500000)⟩, ⟨234, true, (20197/125000)⟩, ⟨469, true, (126723/250000)⟩, ⟨146, true, (241807/500000)⟩, ⟨389, true, (264347/500000)⟩, ⟨138, true, (269693/500000)⟩, ⟨278, false, (112811/250000)⟩] ++ state87
theorem checked88 : replayWithCorners facts clauses state87 steps88 = some state88 := by
  decide +kernel

def kept89 : List Endpoint := [⟨129, true, (116007/1000000)⟩, ⟨248, true, (70603/500000)⟩, ⟨469, true, (126723/250000)⟩, ⟨146, true, (241807/500000)⟩, ⟨389, true, (264347/500000)⟩, ⟨138, true, (269693/500000)⟩, ⟨279, false, (37133/125000)⟩, ⟨249, true, (822493/1000000)⟩, ⟨467, false, (116443/500000)⟩, ⟨127, false, (86759/250000)⟩, ⟨124, true, (406389/500000)⟩, ⟨678, false, (236569/1000000)⟩, ⟨279, true, (1223/5000)⟩, ⟨127, true, (290579/1000000)⟩, ⟨167, true, (29483/200000)⟩, ⟨478, true, (22659/200000)⟩, ⟨689, false, (262227/500000)⟩, ⟨167, false, (85729/500000)⟩, ⟨469, false, (281301/500000)⟩, ⟨679, true, (114999/1000000)⟩, ⟨179, true, (25193/250000)⟩, ⟨589, true, (7061/40000)⟩, ⟨247, true, (373393/1000000)⟩, ⟨148, true, (90427/500000)⟩, ⟨358, false, (412919/1000000)⟩, ⟨289, false, (874957/1000000)⟩, ⟨128, false, (1147881606843/1375000000000)⟩, ⟨124, false, (217308648261/250000000000)⟩, ⟨178, true, (93/1000)⟩, ⟨158, true, (35930104669/125000000000)⟩, ⟨458, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩]
theorem retainChecked89 : references state88 [0, 1, 3, 4, 5, 6, 8, 9, 10, 11, 12, 14, 17, 18, 19, 20, 25, 28, 29, 33, 34, 37, 43, 50, 57, 59, 60, 62, 64, 65, 66, 69, 70, 73] = some kept89 := by decide +kernel

def steps89 : List Step := [⟨.polynomial 71, [10, 28, 13, 23, 26], ⟨147, true, (76747/500000)⟩⟩, ⟨.polynomial 132, [34, 15, 33, 4, 9], ⟨126, true, (251993/1000000)⟩⟩, ⟨.polynomial 121, [35, 21, 34, 4, 10], ⟨269, true, (31043/125000)⟩⟩, ⟨.polynomial 133, [25, 23, 15, 2, 12], ⟨479, true, (54153/250000)⟩⟩, ⟨.polynomial 97, [26, 23, 36, 0, 10], ⟨467, true, (5309/25000)⟩⟩, ⟨.polynomial 134, [0, 33, 20, 19, 16], ⟨147, true, (154081/1000000)⟩⟩, ⟨.polynomial 135, [0, 25, 1, 26, 23], ⟨479, true, (45631/200000)⟩⟩, ⟨.polynomial 72, [38, 36, 12, 37, 31], ⟨148, true, (93111/500000)⟩⟩]
def state89 : List Endpoint := [⟨148, true, (93111/500000)⟩, ⟨479, true, (45631/200000)⟩, ⟨147, true, (154081/1000000)⟩, ⟨467, true, (5309/25000)⟩, ⟨479, true, (54153/250000)⟩, ⟨269, true, (31043/125000)⟩, ⟨126, true, (251993/1000000)⟩, ⟨147, true, (76747/500000)⟩] ++ kept89
theorem checked89 : replayWithCorners facts clauses kept89 steps89 = some state89 := by
  decide +kernel

def steps90 : List Step := [⟨.polynomial 109, [39, 29, 12, 38, 32], ⟨489, true, (158833/1000000)⟩⟩, ⟨.polynomial 136, [9, 28, 6, 29, 15], ⟨169, true, (129153/1000000)⟩⟩, ⟨.polynomial 137, [5, 10, 29, 20, 3, 8, 28], ⟨127, true, (78029/250000)⟩⟩, ⟨.polynomial 75, [12, 31, 2, 0, 18, 39, 36], ⟨147, true, (32069/200000)⟩⟩, ⟨.polynomial 124, [22, 31, 0, 9, 34, 2, 30], ⟨127, true, (322633/1000000)⟩⟩, ⟨.polynomial 124, [23, 32, 1, 10, 35, 3, 22], ⟨469, true, (523041/1000000)⟩⟩, ⟨.polynomial 138, [42, 0, 29, 4, 6, 33, 30], ⟨147, true, (161483/1000000)⟩⟩, ⟨.polynomial 118, [42, 2, 0], ⟨247, false, (385119/1000000)⟩⟩]
def state90 : List Endpoint := [⟨247, false, (385119/1000000)⟩, ⟨147, true, (161483/1000000)⟩, ⟨469, true, (523041/1000000)⟩, ⟨127, true, (322633/1000000)⟩, ⟨147, true, (32069/200000)⟩, ⟨127, true, (78029/250000)⟩, ⟨169, true, (129153/1000000)⟩, ⟨489, true, (158833/1000000)⟩] ++ state89
theorem checked90 : replayWithCorners facts clauses state89 steps90 = some state90 := by
  decide +kernel

def kept91 : List Endpoint := [⟨247, false, (385119/1000000)⟩, ⟨467, true, (5309/25000)⟩, ⟨267, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩]
theorem retainChecked91 : references state90 [0, 11, 48, 49] = some kept91 := by decide +kernel

def steps91 : List Step := [⟨.polynomial 40, [0, 2, 1], ⟨246, false, (79759/1000000)⟩⟩]
def state91 : List Endpoint := [⟨246, false, (79759/1000000)⟩] ++ kept91
theorem checked91 : replayWithCorners facts clauses kept91 steps91 = some state91 := by
  decide +kernel

theorem excluded (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 1 5)
    (hbox : Stage1.terminalBox.Holds (coords a h b c e f X))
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
    (hHQR : OrientHolds true (Bracket.eval W (1,7,8))) : False := by
  have hs := signs_hold p hc hbox hEHQ hAFP hAFQ hACP hAEP hAEQ hAPR hBEP hBFP hCQS hHQR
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
  have hkept9 := retain_endpoints hstate8 retainChecked9
  have hstate9 := replayWithCorners_sound hs hx hr hkept9 checked9
  have hstate10 := replayWithCorners_sound hs hx hr hstate9 checked10
  have hstate11 := replayWithCorners_sound hs hx hr hstate10 checked11
  have hkept12 := retain_endpoints hstate11 retainChecked12
  have hstate12 := replayWithCorners_sound hs hx hr hkept12 checked12
  have hstate13 := replayWithCorners_sound hs hx hr hstate12 checked13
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
  have hstate34 := replayWithCorners_sound hs hx hr hstate33 checked34
  have hkept35 := retain_endpoints hstate34 retainChecked35
  have hstate35 := replayWithCorners_sound hs hx hr hkept35 checked35
  have hstate36 := replayWithCorners_sound hs hx hr hstate35 checked36
  have hstate37 := replayWithCorners_sound hs hx hr hstate36 checked37
  have hstate38 := replayWithCorners_sound hs hx hr hstate37 checked38
  have hkept39 := retain_endpoints hstate38 retainChecked39
  have hstate39 := replayWithCorners_sound hs hx hr hkept39 checked39
  have hstate40 := replayWithCorners_sound hs hx hr hstate39 checked40
  have hstate41 := replayWithCorners_sound hs hx hr hstate40 checked41
  have hstate42 := replayWithCorners_sound hs hx hr hstate41 checked42
  have hstate43 := replayWithCorners_sound hs hx hr hstate42 checked43
  have hkept44 := retain_endpoints hstate43 retainChecked44
  have hstate44 := replayWithCorners_sound hs hx hr hkept44 checked44
  have hstate45 := replayWithCorners_sound hs hx hr hstate44 checked45
  have hstate46 := replayWithCorners_sound hs hx hr hstate45 checked46
  have hstate47 := replayWithCorners_sound hs hx hr hstate46 checked47
  have hkept48 := retain_endpoints hstate47 retainChecked48
  have hstate48 := replayWithCorners_sound hs hx hr hkept48 checked48
  have hstate49 := replayWithCorners_sound hs hx hr hstate48 checked49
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
  have hstate59 := replayWithCorners_sound hs hx hr hstate58 checked59
  have hstate60 := replayWithCorners_sound hs hx hr hstate59 checked60
  have hkept61 := retain_endpoints hstate60 retainChecked61
  have hstate61 := replayWithCorners_sound hs hx hr hkept61 checked61
  have hstate62 := replayWithCorners_sound hs hx hr hstate61 checked62
  have hstate63 := replayWithCorners_sound hs hx hr hstate62 checked63
  have hstate64 := replayWithCorners_sound hs hx hr hstate63 checked64
  have hstate65 := replayWithCorners_sound hs hx hr hstate64 checked65
  have hkept66 := retain_endpoints hstate65 retainChecked66
  have hstate66 := replayWithCorners_sound hs hx hr hkept66 checked66
  have hstate67 := replayWithCorners_sound hs hx hr hstate66 checked67
  have hstate68 := replayWithCorners_sound hs hx hr hstate67 checked68
  have hstate69 := replayWithCorners_sound hs hx hr hstate68 checked69
  have hstate70 := replayWithCorners_sound hs hx hr hstate69 checked70
  have hkept71 := retain_endpoints hstate70 retainChecked71
  have hstate71 := replayWithCorners_sound hs hx hr hkept71 checked71
  have hstate72 := replayWithCorners_sound hs hx hr hstate71 checked72
  have hstate73 := replayWithCorners_sound hs hx hr hstate72 checked73
  have hstate74 := replayWithCorners_sound hs hx hr hstate73 checked74
  have hkept75 := retain_endpoints hstate74 retainChecked75
  have hstate75 := replayWithCorners_sound hs hx hr hkept75 checked75
  have hstate76 := replayWithCorners_sound hs hx hr hstate75 checked76
  have hstate77 := replayWithCorners_sound hs hx hr hstate76 checked77
  have hkept78 := retain_endpoints hstate77 retainChecked78
  have hstate78 := replayWithCorners_sound hs hx hr hkept78 checked78
  have hstate79 := replayWithCorners_sound hs hx hr hstate78 checked79
  have hstate80 := replayWithCorners_sound hs hx hr hstate79 checked80
  have hstate81 := replayWithCorners_sound hs hx hr hstate80 checked81
  have hkept82 := retain_endpoints hstate81 retainChecked82
  have hstate82 := replayWithCorners_sound hs hx hr hkept82 checked82
  have hstate83 := replayWithCorners_sound hs hx hr hstate82 checked83
  have hstate84 := replayWithCorners_sound hs hx hr hstate83 checked84
  have hstate85 := replayWithCorners_sound hs hx hr hstate84 checked85
  have hkept86 := retain_endpoints hstate85 retainChecked86
  have hstate86 := replayWithCorners_sound hs hx hr hkept86 checked86
  have hstate87 := replayWithCorners_sound hs hx hr hstate86 checked87
  have hstate88 := replayWithCorners_sound hs hx hr hstate87 checked88
  have hkept89 := retain_endpoints hstate88 retainChecked89
  have hstate89 := replayWithCorners_sound hs hx hr hkept89 checked89
  have hstate90 := replayWithCorners_sound hs hx hr hstate89 checked90
  have hkept91 := retain_endpoints hstate90 retainChecked91
  have hstate91 := replayWithCorners_sound hs hx hr hkept91 checked91
  exact false_of_endpoints (index := areaIndex (2,4,6))
    (l := 4) (u := 0) (low := (93/1000)) (high := (79759/1000000))
    hstate91 (by decide +kernel) (by decide +kernel) (by norm_num)


end Stage2

theorem excluded (p : MixedPlacement a h b c e f X)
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
    (hHQR : OrientHolds true (Bracket.eval W (1,7,8))) : False := by
  have hbox := BoundsRpmmpmpppmp.bounds_hold p hc  hEHQ hAFP hAFQ hACP hAEP hAEQ hAPR hBEP hBFP hCQS
  have hbox := Stage0.phaseOne_box p hc hbox hEHQ hAFP hAFQ hACP hAEP hAEQ hAPR hBEP hBFP hCQS hHQR
  have hbox := Stage1.phaseOne_box p hc hbox hEHQ hAFP hAFQ hACP hAEP hAEQ hAPR hBEP hBFP hCQS hHQR
  exact Stage2.excluded p hc hbox hEHQ hAFP hAFQ hACP hAEP hAEQ hAPR hBEP hBFP hCQS hHQR

end Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.BC_FS.Rpmmpmpppmpp
