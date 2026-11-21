module

public import Heilbronn.Ten.SixBoundary.UpperPairSidePair.Caps

/-! Orientation row `rpmmpmp` of the six-contact IIRR proof. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.UpperPairSidePair

open Cover SignTrace IntervalCertificate Normalization
open TwoLowerSide (vertices physical triangleTests_sound)
open UpperSidePairTop (coords unsigned_le_of_corners)
open OneCorner.LowerCentralSidePair (Domain)
open OneCorner.Pentagon (triangleCost quadCost)
open Nine.QuadrilateralHull (ConvexQuad InQuad quadArea)

set_option maxHeartbeats 0
set_option maxRecDepth 8192

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "V" => sixConfig a h b c e f X
local notation "W" => vertices a h b c e f X
local notation "z" => coords a h b c e f X


namespace rpmmpmp

def assumptions : List SFact := [Bracket.fact (7,8,9) true, Bracket.fact (6,8,9) false, Bracket.fact (5,6,7) false, Bracket.fact (0,6,7) true, Bracket.fact (5,8,9) false, Bracket.fact (1,8,9) true]

def starting : List SFact := assumptions ++ startingSigns

def steps0 : List (Plucker × SFact) :=
  [(⟨2,0,4,6,8⟩, Bracket.fact (2,6,8) false), (⟨2,0,4,6,9⟩, Bracket.fact (2,6,9) false),
    (⟨2,0,4,7,8⟩, Bracket.fact (2,7,8) false), (⟨2,0,4,7,9⟩, Bracket.fact (2,7,9) false),
    (⟨3,0,4,6,8⟩, Bracket.fact (3,6,8) false), (⟨3,0,4,6,9⟩, Bracket.fact (3,6,9) false),
    (⟨3,0,4,7,8⟩, Bracket.fact (3,7,8) false), (⟨3,0,4,7,9⟩, Bracket.fact (3,7,9) false),
    (⟨4,2,5,6,8⟩, Bracket.fact (4,6,8) true), (⟨4,2,5,6,9⟩, Bracket.fact (4,6,9) true),
    (⟨4,2,5,7,8⟩, Bracket.fact (4,7,8) true), (⟨4,2,5,7,9⟩, Bracket.fact (4,7,9) true),
    (⟨6,0,2,1,7⟩, Bracket.fact (6,2,7) false), (⟨6,0,3,1,7⟩, Bracket.fact (6,3,7) false),
    (⟨8,0,2,1,9⟩, Bracket.fact (8,0,9) false), (⟨8,0,2,6,9⟩, Bracket.fact (8,0,6) false),
    (⟨8,0,1,6,9⟩, Bracket.fact (8,1,6) false), (⟨8,2,5,7,9⟩, Bracket.fact (8,5,7) true),
    (⟨8,2,6,7,9⟩, Bracket.fact (8,6,7) true), (⟨9,0,2,6,8⟩, Bracket.fact (9,0,6) false),
    (⟨9,0,1,6,8⟩, Bracket.fact (9,1,6) false), (⟨9,2,5,7,8⟩, Bracket.fact (9,5,7) true),
    (⟨9,2,6,7,8⟩, Bracket.fact (9,6,7) true)]

def signs1 : List SFact :=
  [Bracket.fact (9,6,7) true, Bracket.fact (9,5,7) true, Bracket.fact (9,1,6) false, Bracket.fact (9,0,6) false,
    Bracket.fact (8,6,7) true, Bracket.fact (8,5,7) true, Bracket.fact (8,1,6) false, Bracket.fact (8,0,6) false,
    Bracket.fact (8,0,9) false, Bracket.fact (6,3,7) false, Bracket.fact (6,2,7) false, Bracket.fact (4,7,9) true,
    Bracket.fact (4,7,8) true, Bracket.fact (4,6,9) true, Bracket.fact (4,6,8) true, Bracket.fact (3,7,9) false,
    Bracket.fact (3,7,8) false, Bracket.fact (3,6,9) false, Bracket.fact (3,6,8) false, Bracket.fact (2,7,9) false,
    Bracket.fact (2,7,8) false, Bracket.fact (2,6,9) false, Bracket.fact (2,6,8) false] ++ starting

theorem steps0_checked : applyTrace starting steps0 = some signs1 := by
  decide +kernel


def signs2 : List SFact := Bracket.fact (1,8,7) false :: signs1

theorem step1_sound (p : Placement a h b c e f X)
    (hs : AllHold (SFact.Holds W) signs1) : AllHold (SFact.Holds W) signs2 := by
  intro f hf
  rcases List.mem_cons.mp hf with rfl | hf
  · apply Bracket.fact_intro
    change sarea (V 1) (V 8) (V 7) < 0
    have hne := p.area_ne 1 8 7 (by decide) (by decide) (by decide)
    by_contra hn'
    have hn := lt_of_le_of_ne (le_of_not_gt hn') hne.symm
    have hinside : InTriangle (W 7) (W 4) (W 1) (W 8) :=
      ⟨(show OrientHolds true (Bracket.eval W (4,1,7)) from Bracket.read_sound hs (by decide +kernel)), hn, (show OrientHolds true (Bracket.eval W (8,4,7)) from Bracket.read_sound hs (by decide +kernel))⟩
    have hOcc : ∀ j ∈ ([6, 9, 7] : List ℕ),
        InsideTriangle (W j) (W 4) (W 1) (W 8) := by
      simp only [List.forall_mem_cons]
      exact ⟨Or.inl (triangleTests_sound (a := 4) (b := 1) (c := 8) (x := 6) hs (by decide +kernel)), Or.inl (triangleTests_sound (a := 4) (b := 1) (c := 8) (x := 9) hs (by decide +kernel)), Or.inl hinside, List.forall_mem_nil _⟩
    have hl := p.domain.triangle_cost (a := 4) (b := 1)
      (c := 8) (by decide) (by simp) (by decide) hOcc
    rw [abs_of_pos (inTri_pos hinside)] at hl
    change ((triangleCost 3 : ℚ) : ℝ) ≤ sarea (V 4) (V 1) (V 8) at hl
    have hu := capC002 p
    norm_num [triangleCost,OneCorner.Pentagon.σ,sarea] at hl hu
    nlinarith only [hl,hu]
  · exact hs f hf


def signs3 : List SFact := Bracket.fact (1,9,7) false :: signs2

theorem step2_sound (p : Placement a h b c e f X)
    (hs : AllHold (SFact.Holds W) signs2) : AllHold (SFact.Holds W) signs3 := by
  intro f hf
  rcases List.mem_cons.mp hf with rfl | hf
  · apply Bracket.fact_intro
    change sarea (V 1) (V 9) (V 7) < 0
    have hne := p.area_ne 1 9 7 (by decide) (by decide) (by decide)
    by_contra hn'
    have hn := lt_of_le_of_ne (le_of_not_gt hn') hne.symm
    have hinside : InTriangle (W 7) (W 4) (W 1) (W 9) :=
      ⟨(show OrientHolds true (Bracket.eval W (4,1,7)) from Bracket.read_sound hs (by decide +kernel)), hn, (show OrientHolds true (Bracket.eval W (9,4,7)) from Bracket.read_sound hs (by decide +kernel))⟩
    have hOcc : ∀ j ∈ ([6, 7] : List ℕ),
        InsideTriangle (W j) (W 4) (W 1) (W 9) := by
      simp only [List.forall_mem_cons]
      exact ⟨Or.inl (triangleTests_sound (a := 4) (b := 1) (c := 9) (x := 6) hs (by decide +kernel)), Or.inl hinside, List.forall_mem_nil _⟩
    have hl := p.domain.triangle_cost (a := 4) (b := 1)
      (c := 9) (by decide) (by simp) (by decide) hOcc
    rw [abs_of_pos (inTri_pos hinside)] at hl
    change ((triangleCost 2 : ℚ) : ℝ) ≤ sarea (V 4) (V 1) (V 9) at hl
    have hu := capC003 p
    norm_num [triangleCost,OneCorner.Pentagon.σ,sarea] at hl hu
    nlinarith only [hl,hu]
  · exact hs f hf


def signs4 : List SFact := Bracket.fact (4,7,6) false :: signs3

theorem step3_sound (p : Placement a h b c e f X)
    (hs : AllHold (SFact.Holds W) signs3) : AllHold (SFact.Holds W) signs4 := by
  intro f hf
  rcases List.mem_cons.mp hf with rfl | hf
  · apply Bracket.fact_intro
    change sarea (V 4) (V 7) (V 6) < 0
    have hne := p.area_ne 4 7 6 (by decide) (by decide) (by decide)
    by_contra hn'
    have hn := lt_of_le_of_ne (le_of_not_gt hn') hne.symm
    have hinside : InTriangle (W 6) (W 4) (W 7) (W 8) :=
      ⟨hn, (show OrientHolds true (Bracket.eval W (7,8,6)) from Bracket.read_sound hs (by decide +kernel)), (show OrientHolds true (Bracket.eval W (8,4,6)) from Bracket.read_sound hs (by decide +kernel))⟩
    have hOcc : ∀ j ∈ ([9, 6] : List ℕ),
        InsideTriangle (W j) (W 4) (W 7) (W 8) := by
      simp only [List.forall_mem_cons]
      exact ⟨Or.inl (triangleTests_sound (a := 4) (b := 7) (c := 8) (x := 9) hs (by decide +kernel)), Or.inl hinside, List.forall_mem_nil _⟩
    have hl := p.domain.triangle_cost (a := 4) (b := 7)
      (c := 8) (by decide) (by simp) (by decide) hOcc
    rw [abs_of_pos (inTri_pos hinside)] at hl
    change ((triangleCost 2 : ℚ) : ℝ) ≤ sarea (V 4) (V 7) (V 8) at hl
    have hu := capC025 p
    norm_num [triangleCost,OneCorner.Pentagon.σ,sarea] at hl hu
    nlinarith only [hl,hu]
  · exact hs f hf


def signs5 : List SFact := Bracket.fact (8,5,6) false :: signs4

theorem step4_sound (p : Placement a h b c e f X)
    (hs : AllHold (SFact.Holds W) signs4) : AllHold (SFact.Holds W) signs5 := by
  intro f hf
  rcases List.mem_cons.mp hf with rfl | hf
  · apply Bracket.fact_intro
    change sarea (V 8) (V 5) (V 6) < 0
    have hne := p.area_ne 8 5 6 (by decide) (by decide) (by decide)
    by_contra hn'
    have hn := lt_of_le_of_ne (le_of_not_gt hn') hne.symm
    have hinside : InTriangle (W 6) (W 5) (W 1) (W 8) :=
      ⟨(show OrientHolds true (Bracket.eval W (5,1,6)) from Bracket.read_sound hs (by decide +kernel)), (show OrientHolds true (Bracket.eval W (1,8,6)) from Bracket.read_sound hs (by decide +kernel)), hn⟩
    have hOcc : ∀ j ∈ ([9, 6] : List ℕ),
        InsideTriangle (W j) (W 5) (W 1) (W 8) := by
      simp only [List.forall_mem_cons]
      exact ⟨Or.inl (triangleTests_sound (a := 5) (b := 1) (c := 8) (x := 9) hs (by decide +kernel)), Or.inl hinside, List.forall_mem_nil _⟩
    have hl := p.domain.triangle_cost (a := 5) (b := 1)
      (c := 8) (by decide) (by simp) (by decide) hOcc
    rw [abs_of_pos (inTri_pos hinside)] at hl
    change ((triangleCost 2 : ℚ) : ℝ) ≤ sarea (V 5) (V 1) (V 8) at hl
    have hu := capC038 p
    norm_num [triangleCost,OneCorner.Pentagon.σ,sarea] at hl hu
    nlinarith only [hl,hu]
  · exact hs f hf


def signs6 : List SFact := Bracket.fact (7,8,0) false :: signs5

theorem step5_sound (p : Placement a h b c e f X)
    (hs : AllHold (SFact.Holds W) signs5) : AllHold (SFact.Holds W) signs6 := by
  intro f hf
  rcases List.mem_cons.mp hf with rfl | hf
  · apply Bracket.fact_intro
    change sarea (V 7) (V 8) (V 0) < 0
    have hne := p.area_ne 7 8 0 (by decide) (by decide) (by decide)
    by_contra hn'
    have hn := lt_of_le_of_ne (le_of_not_gt hn') hne.symm
    have hinside : InTriangle (W 0) (W 6) (W 7) (W 8) :=
      ⟨(show OrientHolds true (Bracket.eval W (6,7,0)) from Bracket.read_sound hs (by decide +kernel)), hn, (show OrientHolds true (Bracket.eval W (8,6,0)) from Bracket.read_sound hs (by decide +kernel))⟩
    have hOcc : ∀ j ∈ ([9, 0] : List ℕ),
        InsideTriangle (W j) (W 6) (W 7) (W 8) := by
      simp only [List.forall_mem_cons]
      exact ⟨Or.inl (triangleTests_sound (a := 6) (b := 7) (c := 8) (x := 9) hs (by decide +kernel)), Or.inl hinside, List.forall_mem_nil _⟩
    have hl := p.domain.triangle_cost (a := 6) (b := 7)
      (c := 8) (by decide) (by simp) (by decide) hOcc
    rw [abs_of_pos (inTri_pos hinside)] at hl
    change ((triangleCost 2 : ℚ) : ℝ) ≤ sarea (V 6) (V 7) (V 8) at hl
    have hu := capC051 p
    norm_num [triangleCost,OneCorner.Pentagon.σ,sarea] at hl hu
    nlinarith only [hl,hu]
  · exact hs f hf


def steps6 : List (Plucker × SFact) :=
  [(⟨0,2,6,7,9⟩, Bracket.fact (0,7,9) false), (⟨5,0,4,6,8⟩, Bracket.fact (5,0,6) true),
    (⟨5,0,6,8,9⟩, Bracket.fact (5,6,9) false), (⟨5,2,4,6,8⟩, Bracket.fact (5,2,6) true),
    (⟨5,3,4,6,8⟩, Bracket.fact (5,3,6) true), (⟨6,0,2,4,7⟩, Bracket.fact (6,0,4) true),
    (⟨7,0,2,4,6⟩, Bracket.fact (7,0,4) true)]

def signs7 : List SFact :=
  [Bracket.fact (7,0,4) true, Bracket.fact (6,0,4) true, Bracket.fact (5,3,6) true, Bracket.fact (5,2,6) true,
    Bracket.fact (5,6,9) false, Bracket.fact (5,0,6) true, Bracket.fact (0,7,9) false] ++ signs6

theorem steps6_checked : applyTrace signs6 steps6 = some signs7 := by
  decide +kernel


def facts : List SFact :=
  [Bracket.fact (7,0,4) true, Bracket.fact (6,0,4) true, Bracket.fact (5,3,6) true, Bracket.fact (5,2,6) true,
    Bracket.fact (5,6,9) false, Bracket.fact (5,0,6) true, Bracket.fact (0,7,9) false, Bracket.fact (7,8,0) false,
    Bracket.fact (8,5,6) false, Bracket.fact (4,7,6) false, Bracket.fact (1,9,7) false, Bracket.fact (1,8,7) false,
    Bracket.fact (9,6,7) true, Bracket.fact (9,5,7) true, Bracket.fact (9,1,6) false, Bracket.fact (9,0,6) false,
    Bracket.fact (8,6,7) true, Bracket.fact (8,5,7) true, Bracket.fact (8,1,6) false, Bracket.fact (8,0,6) false,
    Bracket.fact (8,0,9) false, Bracket.fact (6,3,7) false, Bracket.fact (6,2,7) false, Bracket.fact (4,7,9) true,
    Bracket.fact (4,7,8) true, Bracket.fact (4,6,9) true, Bracket.fact (4,6,8) true, Bracket.fact (3,7,9) false,
    Bracket.fact (3,7,8) false, Bracket.fact (3,6,9) false, Bracket.fact (3,6,8) false, Bracket.fact (2,7,9) false,
    Bracket.fact (2,7,8) false, Bracket.fact (2,6,9) false, Bracket.fact (2,6,8) false, Bracket.fact (7,8,9) true,
    Bracket.fact (6,8,9) false, Bracket.fact (5,6,7) false, Bracket.fact (0,6,7) true, Bracket.fact (5,8,9) false,
    Bracket.fact (1,8,9) true, Bracket.fact (0,2,3) true, Bracket.fact (0,2,4) true, Bracket.fact (0,2,5) true,
    Bracket.fact (0,2,1) true, Bracket.fact (0,3,4) true, Bracket.fact (0,3,5) true, Bracket.fact (0,3,1) true,
    Bracket.fact (0,4,5) true, Bracket.fact (0,4,1) true, Bracket.fact (0,5,1) true, Bracket.fact (2,3,4) true,
    Bracket.fact (2,3,5) true, Bracket.fact (2,3,1) true, Bracket.fact (2,4,5) true, Bracket.fact (2,4,1) true,
    Bracket.fact (2,5,1) true, Bracket.fact (3,4,5) true, Bracket.fact (3,4,1) true, Bracket.fact (3,5,1) true,
    Bracket.fact (4,5,1) true, Bracket.fact (0,2,6) true, Bracket.fact (0,3,6) true, Bracket.fact (0,1,6) false,
    Bracket.fact (2,3,6) true, Bracket.fact (2,1,6) false, Bracket.fact (3,1,6) false, Bracket.fact (4,5,6) true,
    Bracket.fact (4,1,6) true, Bracket.fact (5,1,6) true, Bracket.fact (0,2,7) true, Bracket.fact (0,3,7) true,
    Bracket.fact (0,1,7) false, Bracket.fact (2,3,7) true, Bracket.fact (2,1,7) false, Bracket.fact (3,1,7) false,
    Bracket.fact (4,5,7) true, Bracket.fact (4,1,7) true, Bracket.fact (5,1,7) true, Bracket.fact (0,2,8) true,
    Bracket.fact (0,3,8) true, Bracket.fact (0,1,8) false, Bracket.fact (2,3,8) true, Bracket.fact (2,1,8) false,
    Bracket.fact (3,1,8) false, Bracket.fact (4,5,8) true, Bracket.fact (4,1,8) true, Bracket.fact (5,1,8) true,
    Bracket.fact (0,2,9) true, Bracket.fact (0,3,9) true, Bracket.fact (0,1,9) false, Bracket.fact (2,3,9) true,
    Bracket.fact (2,1,9) false, Bracket.fact (3,1,9) false, Bracket.fact (4,5,9) true, Bracket.fact (4,1,9) true,
    Bracket.fact (5,1,9) true, Bracket.fact (3,4,6) true, Bracket.fact (2,4,6) true, Bracket.fact (3,4,7) true,
    Bracket.fact (2,4,7) true, Bracket.fact (0,4,8) false, Bracket.fact (0,5,8) false, Bracket.fact (2,4,8) false,
    Bracket.fact (2,5,8) false, Bracket.fact (3,4,8) false, Bracket.fact (3,5,8) false, Bracket.fact (0,4,9) false,
    Bracket.fact (0,5,9) false, Bracket.fact (2,4,9) false, Bracket.fact (2,5,9) false, Bracket.fact (3,4,9) false,
    Bracket.fact (3,5,9) false, Bracket.fact (1,6,7) false, Bracket.fact (4,8,9) false, Bracket.fact (3,8,9) true,
    Bracket.fact (2,8,9) true]

theorem facts_checked : signs7 = facts := by decide +kernel

theorem signs_hold (p : Placement a h b c e f X)
    (ha : AllHold (SFact.Holds W) assumptions) : AllHold (SFact.Holds W) facts := by
  have hs0 : AllHold (SFact.Holds W) starting :=
    fun s hs => (List.mem_append.mp hs).elim (ha s) (startingSigns_hold p s)
  have hs1 := applyTrace_sound hs0 steps0_checked
  have hs2 := step1_sound p hs1
  have hs3 := step2_sound p hs2
  have hs4 := step3_sound p hs3
  have hs5 := step4_sound p hs4
  have hs6 := step5_sound p hs5
  have hs7 := applyTrace_sound hs6 steps6_checked
  exact facts_checked ▸ hs7

end rpmmpmp

end Heilbronn.Ten.SixBoundary.UpperPairSidePair
