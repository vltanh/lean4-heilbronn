module

public import Heilbronn.Ten.SixBoundary.UpperPairSidePair.Caps

/-! Orientation row `rppmppppppmm` of the six-contact IIRR proof. -/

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


namespace rppmppppppmm

def assumptions : List SFact := [Bracket.fact (7,8,9) true, Bracket.fact (6,8,9) true, Bracket.fact (3,6,7) false, Bracket.fact (5,6,7) true, Bracket.fact (0,8,9) true, Bracket.fact (5,8,9) true, Bracket.fact (3,5,6) true, Bracket.fact (0,5,6) true, Bracket.fact (0,4,7) true, Bracket.fact (1,6,8) false, Bracket.fact (1,6,9) false]

def starting : List SFact := assumptions ++ startingSigns

def signs1 : List SFact := Bracket.fact (0,5,7) false :: starting

theorem step0_sound (p : Placement a h b c e f X)
    (hs : AllHold (SFact.Holds W) starting) : AllHold (SFact.Holds W) signs1 := by
  intro f hf
  rcases List.mem_cons.mp hf with rfl | hf
  · apply Bracket.fact_intro
    change sarea (V 0) (V 5) (V 7) < 0
    have hne := p.area_ne 0 5 7 (by decide) (by decide) (by decide)
    by_contra hn'
    have hn := lt_of_le_of_ne (le_of_not_gt hn') hne.symm
    have hinside : InTriangle (W 7) (W 0) (W 5) (W 1) :=
      ⟨hn, (show OrientHolds true (Bracket.eval W (5,1,7)) from Bracket.read_sound hs (by decide +kernel)), (show OrientHolds true (Bracket.eval W (1,0,7)) from Bracket.read_sound hs (by decide +kernel))⟩
    have hOcc : ∀ j ∈ ([6, 7] : List ℕ),
        InsideTriangle (W j) (W 0) (W 5) (W 1) := by
      simp only [List.forall_mem_cons]
      exact ⟨Or.inl (triangleTests_sound (a := 0) (b := 5) (c := 1) (x := 6) hs (by decide +kernel)), Or.inl hinside, List.forall_mem_nil _⟩
    have hl := p.domain.triangle_cost (a := 0) (b := 5)
      (c := 1) (by decide) (by simp) (by decide) hOcc
    rw [abs_of_pos (inTri_pos hinside)] at hl
    change ((triangleCost 2 : ℚ) : ℝ) ≤ sarea (V 0) (V 5) (V 1) at hl
    have hu := capC035 p
    norm_num [triangleCost,OneCorner.Pentagon.σ,sarea] at hl hu
    nlinarith only [hl,hu]
  · exact hs f hf


def signs2 : List SFact := Bracket.fact (3,5,7) false :: signs1

theorem step1_sound (p : Placement a h b c e f X)
    (hs : AllHold (SFact.Holds W) signs1) : AllHold (SFact.Holds W) signs2 := by
  intro f hf
  rcases List.mem_cons.mp hf with rfl | hf
  · apply Bracket.fact_intro
    change sarea (V 3) (V 5) (V 7) < 0
    have hne := p.area_ne 3 5 7 (by decide) (by decide) (by decide)
    by_contra hn'
    have hn := lt_of_le_of_ne (le_of_not_gt hn') hne.symm
    have hinside : InTriangle (W 7) (W 3) (W 5) (W 1) :=
      ⟨hn, (show OrientHolds true (Bracket.eval W (5,1,7)) from Bracket.read_sound hs (by decide +kernel)), (show OrientHolds true (Bracket.eval W (1,3,7)) from Bracket.read_sound hs (by decide +kernel))⟩
    have hOcc : ∀ j ∈ ([6, 7] : List ℕ),
        InsideTriangle (W j) (W 3) (W 5) (W 1) := by
      simp only [List.forall_mem_cons]
      exact ⟨Or.inl (triangleTests_sound (a := 3) (b := 5) (c := 1) (x := 6) hs (by decide +kernel)), Or.inl hinside, List.forall_mem_nil _⟩
    have hl := p.domain.triangle_cost (a := 3) (b := 5)
      (c := 1) (by decide) (by simp) (by decide) hOcc
    rw [abs_of_pos (inTri_pos hinside)] at hl
    change ((triangleCost 2 : ℚ) : ℝ) ≤ sarea (V 3) (V 5) (V 1) at hl
    have hu := capC037 p
    norm_num [triangleCost,OneCorner.Pentagon.σ,sarea] at hl hu
    nlinarith only [hl,hu]
  · exact hs f hf


def steps2 : List (Plucker × SFact) :=
  [(⟨0,2,4,5,6⟩, Bracket.fact (0,4,6) true), (⟨0,2,4,6,8⟩, Bracket.fact (0,6,8) false),
    (⟨0,2,4,6,9⟩, Bracket.fact (0,6,9) false), (⟨0,2,4,7,8⟩, Bracket.fact (0,7,8) false),
    (⟨0,2,4,7,9⟩, Bracket.fact (0,7,9) false), (⟨0,2,5,6,7⟩, Bracket.fact (0,6,7) false),
    (⟨2,0,4,6,8⟩, Bracket.fact (2,6,8) false), (⟨2,0,4,6,9⟩, Bracket.fact (2,6,9) false),
    (⟨2,0,4,7,8⟩, Bracket.fact (2,7,8) false), (⟨2,0,4,7,9⟩, Bracket.fact (2,7,9) false),
    (⟨3,0,4,6,8⟩, Bracket.fact (3,6,8) false), (⟨3,0,4,6,9⟩, Bracket.fact (3,6,9) false),
    (⟨3,0,4,7,8⟩, Bracket.fact (3,7,8) false), (⟨3,0,4,7,9⟩, Bracket.fact (3,7,9) false),
    (⟨4,0,5,6,8⟩, Bracket.fact (4,6,8) true), (⟨4,0,5,6,9⟩, Bracket.fact (4,6,9) true),
    (⟨4,0,5,7,8⟩, Bracket.fact (4,7,8) true), (⟨4,0,5,7,9⟩, Bracket.fact (4,7,9) true),
    (⟨5,0,2,3,6⟩, Bracket.fact (5,2,6) false), (⟨5,0,2,3,7⟩, Bracket.fact (5,2,7) true),
    (⟨5,0,4,6,8⟩, Bracket.fact (5,6,8) true), (⟨5,0,4,6,9⟩, Bracket.fact (5,6,9) true),
    (⟨6,0,2,3,7⟩, Bracket.fact (6,2,7) true), (⟨6,0,4,1,7⟩, Bracket.fact (6,4,7) false),
    (⟨8,0,5,1,9⟩, Bracket.fact (8,1,9) false)]

def signs3 : List SFact :=
  [Bracket.fact (8,1,9) false, Bracket.fact (6,4,7) false, Bracket.fact (6,2,7) true, Bracket.fact (5,6,9) true,
    Bracket.fact (5,6,8) true, Bracket.fact (5,2,7) true, Bracket.fact (5,2,6) false, Bracket.fact (4,7,9) true,
    Bracket.fact (4,7,8) true, Bracket.fact (4,6,9) true, Bracket.fact (4,6,8) true, Bracket.fact (3,7,9) false,
    Bracket.fact (3,7,8) false, Bracket.fact (3,6,9) false, Bracket.fact (3,6,8) false, Bracket.fact (2,7,9) false,
    Bracket.fact (2,7,8) false, Bracket.fact (2,6,9) false, Bracket.fact (2,6,8) false, Bracket.fact (0,6,7) false,
    Bracket.fact (0,7,9) false, Bracket.fact (0,7,8) false, Bracket.fact (0,6,9) false, Bracket.fact (0,6,8) false,
    Bracket.fact (0,4,6) true] ++ signs2

theorem steps2_checked : applyTrace signs2 steps2 = some signs3 := by
  decide +kernel


def signs4 : List SFact := Bracket.fact (5,8,7) false :: signs3

theorem step3_sound (p : Placement a h b c e f X)
    (hs : AllHold (SFact.Holds W) signs3) : AllHold (SFact.Holds W) signs4 := by
  intro f hf
  rcases List.mem_cons.mp hf with rfl | hf
  · apply Bracket.fact_intro
    change sarea (V 5) (V 8) (V 7) < 0
    have hne := p.area_ne 5 8 7 (by decide) (by decide) (by decide)
    by_contra hn'
    have hn := lt_of_le_of_ne (le_of_not_gt hn') hne.symm
    have hinside : InTriangle (W 7) (W 4) (W 5) (W 8) :=
      ⟨(show OrientHolds true (Bracket.eval W (4,5,7)) from Bracket.read_sound hs (by decide +kernel)), hn, (show OrientHolds true (Bracket.eval W (8,4,7)) from Bracket.read_sound hs (by decide +kernel))⟩
    have hOcc : ∀ j ∈ ([9, 7] : List ℕ),
        InsideTriangle (W j) (W 4) (W 5) (W 8) := by
      simp only [List.forall_mem_cons]
      exact ⟨Or.inl (triangleTests_sound (a := 4) (b := 5) (c := 8) (x := 9) hs (by decide +kernel)), Or.inl hinside, List.forall_mem_nil _⟩
    have hl := p.domain.triangle_cost (a := 4) (b := 5)
      (c := 8) (by decide) (by simp) (by decide) hOcc
    rw [abs_of_pos (inTri_pos hinside)] at hl
    change ((triangleCost 2 : ℚ) : ℝ) ≤ sarea (V 4) (V 5) (V 8) at hl
    have hu := capC005 p
    norm_num [triangleCost,OneCorner.Pentagon.σ,sarea] at hl hu
    nlinarith only [hl,hu]
  · exact hs f hf


def signs5 : List SFact := Bracket.fact (1,8,7) false :: signs4

theorem step4_sound (p : Placement a h b c e f X)
    (hs : AllHold (SFact.Holds W) signs4) : AllHold (SFact.Holds W) signs5 := by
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


def signs6 : List SFact := Bracket.fact (1,9,7) false :: signs5

theorem step5_sound (p : Placement a h b c e f X)
    (hs : AllHold (SFact.Holds W) signs5) : AllHold (SFact.Holds W) signs6 := by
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


def signs7 : List SFact := Bracket.fact (6,8,7) false :: signs6

theorem step6_sound (p : Placement a h b c e f X)
    (hs : AllHold (SFact.Holds W) signs6) : AllHold (SFact.Holds W) signs7 := by
  intro f hf
  rcases List.mem_cons.mp hf with rfl | hf
  · apply Bracket.fact_intro
    change sarea (V 6) (V 8) (V 7) < 0
    have hne := p.area_ne 6 8 7 (by decide) (by decide) (by decide)
    by_contra hn'
    have hn := lt_of_le_of_ne (le_of_not_gt hn') hne.symm
    have hinside : InTriangle (W 7) (W 4) (W 6) (W 8) :=
      ⟨(show OrientHolds true (Bracket.eval W (4,6,7)) from Bracket.read_sound hs (by decide +kernel)), hn, (show OrientHolds true (Bracket.eval W (8,4,7)) from Bracket.read_sound hs (by decide +kernel))⟩
    have hOcc : ∀ j ∈ ([9, 7] : List ℕ),
        InsideTriangle (W j) (W 4) (W 6) (W 8) := by
      simp only [List.forall_mem_cons]
      exact ⟨Or.inl (triangleTests_sound (a := 4) (b := 6) (c := 8) (x := 9) hs (by decide +kernel)), Or.inl hinside, List.forall_mem_nil _⟩
    have hl := p.domain.triangle_cost (a := 4) (b := 6)
      (c := 8) (by decide) (by simp) (by decide) hOcc
    rw [abs_of_pos (inTri_pos hinside)] at hl
    change ((triangleCost 2 : ℚ) : ℝ) ≤ sarea (V 4) (V 6) (V 8) at hl
    have hu := capC048 p
    norm_num [triangleCost,OneCorner.Pentagon.σ,sarea] at hl hu
    nlinarith only [hl,hu]
  · exact hs f hf


def signs8 : List SFact := Bracket.fact (7,5,9) false :: signs7

theorem step7_sound (p : Placement a h b c e f X)
    (hs : AllHold (SFact.Holds W) signs7) : AllHold (SFact.Holds W) signs8 := by
  intro f hf
  rcases List.mem_cons.mp hf with rfl | hf
  · apply Bracket.fact_intro
    change sarea (V 7) (V 5) (V 9) < 0
    have hne := p.area_ne 7 5 9 (by decide) (by decide) (by decide)
    by_contra hn'
    have hn := lt_of_le_of_ne (le_of_not_gt hn') hne.symm
    have hinside : InTriangle (W 9) (W 5) (W 1) (W 7) :=
      ⟨(show OrientHolds true (Bracket.eval W (5,1,9)) from Bracket.read_sound hs (by decide +kernel)), (show OrientHolds true (Bracket.eval W (1,7,9)) from Bracket.read_sound hs (by decide +kernel)), hn⟩
    have hOcc : ∀ j ∈ ([6, 9] : List ℕ),
        InsideTriangle (W j) (W 5) (W 1) (W 7) := by
      simp only [List.forall_mem_cons]
      exact ⟨Or.inl (triangleTests_sound (a := 5) (b := 1) (c := 7) (x := 6) hs (by decide +kernel)), Or.inl hinside, List.forall_mem_nil _⟩
    have hl := p.domain.triangle_cost (a := 5) (b := 1)
      (c := 7) (by decide) (by simp) (by decide) hOcc
    rw [abs_of_pos (inTri_pos hinside)] at hl
    change ((triangleCost 2 : ℚ) : ℝ) ≤ sarea (V 5) (V 1) (V 7) at hl
    have hu := capC060 p
    norm_num [triangleCost,OneCorner.Pentagon.σ,sarea] at hl hu
    nlinarith only [hl,hu]
  · exact hs f hf


def steps8 : List (Plucker × SFact) :=
  [(⟨6,0,7,8,9⟩, Bracket.fact (6,7,9) true)]

def signs9 : List SFact :=
  [Bracket.fact (6,7,9) true] ++ signs8

theorem steps8_checked : applyTrace signs8 steps8 = some signs9 := by
  decide +kernel


def facts : List SFact :=
  [Bracket.fact (6,7,9) true, Bracket.fact (7,5,9) false, Bracket.fact (6,8,7) false, Bracket.fact (1,9,7) false,
    Bracket.fact (1,8,7) false, Bracket.fact (5,8,7) false, Bracket.fact (8,1,9) false, Bracket.fact (6,4,7) false,
    Bracket.fact (6,2,7) true, Bracket.fact (5,6,9) true, Bracket.fact (5,6,8) true, Bracket.fact (5,2,7) true,
    Bracket.fact (5,2,6) false, Bracket.fact (4,7,9) true, Bracket.fact (4,7,8) true, Bracket.fact (4,6,9) true,
    Bracket.fact (4,6,8) true, Bracket.fact (3,7,9) false, Bracket.fact (3,7,8) false, Bracket.fact (3,6,9) false,
    Bracket.fact (3,6,8) false, Bracket.fact (2,7,9) false, Bracket.fact (2,7,8) false, Bracket.fact (2,6,9) false,
    Bracket.fact (2,6,8) false, Bracket.fact (0,6,7) false, Bracket.fact (0,7,9) false, Bracket.fact (0,7,8) false,
    Bracket.fact (0,6,9) false, Bracket.fact (0,6,8) false, Bracket.fact (0,4,6) true, Bracket.fact (3,5,7) false,
    Bracket.fact (0,5,7) false, Bracket.fact (7,8,9) true, Bracket.fact (6,8,9) true, Bracket.fact (3,6,7) false,
    Bracket.fact (5,6,7) true, Bracket.fact (0,8,9) true, Bracket.fact (5,8,9) true, Bracket.fact (3,5,6) true,
    Bracket.fact (0,5,6) true, Bracket.fact (0,4,7) true, Bracket.fact (1,6,8) false, Bracket.fact (1,6,9) false,
    Bracket.fact (0,2,3) true, Bracket.fact (0,2,4) true, Bracket.fact (0,2,5) true, Bracket.fact (0,2,1) true,
    Bracket.fact (0,3,4) true, Bracket.fact (0,3,5) true, Bracket.fact (0,3,1) true, Bracket.fact (0,4,5) true,
    Bracket.fact (0,4,1) true, Bracket.fact (0,5,1) true, Bracket.fact (2,3,4) true, Bracket.fact (2,3,5) true,
    Bracket.fact (2,3,1) true, Bracket.fact (2,4,5) true, Bracket.fact (2,4,1) true, Bracket.fact (2,5,1) true,
    Bracket.fact (3,4,5) true, Bracket.fact (3,4,1) true, Bracket.fact (3,5,1) true, Bracket.fact (4,5,1) true,
    Bracket.fact (0,2,6) true, Bracket.fact (0,3,6) true, Bracket.fact (0,1,6) false, Bracket.fact (2,3,6) true,
    Bracket.fact (2,1,6) false, Bracket.fact (3,1,6) false, Bracket.fact (4,5,6) true, Bracket.fact (4,1,6) true,
    Bracket.fact (5,1,6) true, Bracket.fact (0,2,7) true, Bracket.fact (0,3,7) true, Bracket.fact (0,1,7) false,
    Bracket.fact (2,3,7) true, Bracket.fact (2,1,7) false, Bracket.fact (3,1,7) false, Bracket.fact (4,5,7) true,
    Bracket.fact (4,1,7) true, Bracket.fact (5,1,7) true, Bracket.fact (0,2,8) true, Bracket.fact (0,3,8) true,
    Bracket.fact (0,1,8) false, Bracket.fact (2,3,8) true, Bracket.fact (2,1,8) false, Bracket.fact (3,1,8) false,
    Bracket.fact (4,5,8) true, Bracket.fact (4,1,8) true, Bracket.fact (5,1,8) true, Bracket.fact (0,2,9) true,
    Bracket.fact (0,3,9) true, Bracket.fact (0,1,9) false, Bracket.fact (2,3,9) true, Bracket.fact (2,1,9) false,
    Bracket.fact (3,1,9) false, Bracket.fact (4,5,9) true, Bracket.fact (4,1,9) true, Bracket.fact (5,1,9) true,
    Bracket.fact (3,4,6) true, Bracket.fact (2,4,6) true, Bracket.fact (3,4,7) true, Bracket.fact (2,4,7) true,
    Bracket.fact (0,4,8) false, Bracket.fact (0,5,8) false, Bracket.fact (2,4,8) false, Bracket.fact (2,5,8) false,
    Bracket.fact (3,4,8) false, Bracket.fact (3,5,8) false, Bracket.fact (0,4,9) false, Bracket.fact (0,5,9) false,
    Bracket.fact (2,4,9) false, Bracket.fact (2,5,9) false, Bracket.fact (3,4,9) false, Bracket.fact (3,5,9) false,
    Bracket.fact (1,6,7) false, Bracket.fact (4,8,9) false, Bracket.fact (3,8,9) true, Bracket.fact (2,8,9) true]

theorem facts_checked : signs9 = facts := by decide +kernel

theorem signs_hold (p : Placement a h b c e f X)
    (ha : AllHold (SFact.Holds W) assumptions) : AllHold (SFact.Holds W) facts := by
  have hs0 : AllHold (SFact.Holds W) starting :=
    fun s hs => (List.mem_append.mp hs).elim (ha s) (startingSigns_hold p s)
  have hs1 := step0_sound p hs0
  have hs2 := step1_sound p hs1
  have hs3 := applyTrace_sound hs2 steps2_checked
  have hs4 := step3_sound p hs3
  have hs5 := step4_sound p hs4
  have hs6 := step5_sound p hs5
  have hs7 := step6_sound p hs6
  have hs8 := step7_sound p hs7
  have hs9 := applyTrace_sound hs8 steps8_checked
  exact facts_checked ▸ hs9

end rppmppppppmm

end Heilbronn.Ten.SixBoundary.UpperPairSidePair
