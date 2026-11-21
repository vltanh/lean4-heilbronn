module

public import Heilbronn.Ten.SixBoundary.LowerUpperSidePair.Caps

/-! Orientation row `rppmmppppmmpm` of the six-contact BIRR proof. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperSidePair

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

open UpperPairSidePair (same_plucker_sign_false)

namespace rppmmppppmmpm

def assumptions : List SFact := [Bracket.fact (7,8,9) true, Bracket.fact (6,8,9) true, Bracket.fact (4,6,7) false, Bracket.fact (5,6,7) false, Bracket.fact (0,6,7) true, Bracket.fact (2,6,7) true, Bracket.fact (0,8,9) true, Bracket.fact (5,8,9) true, Bracket.fact (0,5,6) false, Bracket.fact (0,4,6) false, Bracket.fact (0,6,8) true, Bracket.fact (1,7,8) false]

def starting : List SFact := assumptions ++ startingSigns

def signs1 : List SFact := Bracket.fact (4,0,7) false :: starting

theorem step0_sound (p : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) starting) : AllHold (SFact.Holds W) signs1 := by
  intro f hf
  rcases List.mem_cons.mp hf with rfl | hf
  · apply Bracket.fact_intro
    change sarea (V 4) (V 0) (V 7) < 0
    have hne := p.area_ne 4 0 7 (by decide) (by decide) (by decide)
    by_contra hn'
    have hn := lt_of_le_of_ne (le_of_not_gt hn') hne.symm
    have hinside : InTriangle (W 7) (W 0) (W 2) (W 4) :=
      ⟨(show OrientHolds true (Bracket.eval W (0,2,7)) from Bracket.read_sound hs (by decide +kernel)), (show OrientHolds true (Bracket.eval W (2,4,7)) from Bracket.read_sound hs (by decide +kernel)), hn⟩
    have hOcc : ∀ j ∈ ([6, 7] : List ℕ),
        InsideTriangle (W j) (W 0) (W 2) (W 4) := by
      simp only [List.forall_mem_cons]
      exact ⟨Or.inl (triangleTests_sound (a := 0) (b := 2) (c := 4) (x := 6) hs (by decide +kernel)), Or.inl hinside, List.forall_mem_nil _⟩
    have hl := p.originalDomain.triangle_cost (a := 0) (b := 2)
      (c := 4) (by decide) (by simp) (by decide) hOcc
    rw [abs_of_pos (inTri_pos hinside)] at hl
    change ((triangleCost 2 : ℚ) : ℝ) ≤ sarea (V 0) (V 2) (V 4) at hl
    have hu := capC028 p
    norm_num [triangleCost,OneCorner.Pentagon.σ,sarea] at hl hu
    nlinarith only [hl,hu]
  · exact hs f hf


def signs2 : List SFact := Bracket.fact (6,5,3) false :: signs1

theorem step1_sound (p : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) signs1) : AllHold (SFact.Holds W) signs2 := by
  intro f hf
  rcases List.mem_cons.mp hf with rfl | hf
  · apply Bracket.fact_intro
    change sarea (V 6) (V 5) (V 3) < 0
    have hne := p.area_ne 6 5 3 (by decide) (by decide) (by decide)
    by_contra hn'
    have hn := lt_of_le_of_ne (le_of_not_gt hn') hne.symm
    have hinside : InTriangle (W 3) (W 5) (W 1) (W 6) :=
      ⟨(show OrientHolds true (Bracket.eval W (5,1,3)) from Bracket.read_sound hs (by decide +kernel)), (show OrientHolds true (Bracket.eval W (1,6,3)) from Bracket.read_sound hs (by decide +kernel)), hn⟩
    have hOcc : ∀ j ∈ ([7, 3] : List ℕ),
        InsideTriangle (W j) (W 5) (W 1) (W 6) := by
      simp only [List.forall_mem_cons]
      exact ⟨Or.inl (triangleTests_sound (a := 5) (b := 1) (c := 6) (x := 7) hs (by decide +kernel)), Or.inl hinside, List.forall_mem_nil _⟩
    have hl := p.originalDomain.triangle_cost (a := 5) (b := 1)
      (c := 6) (by decide) (by simp) (by decide) hOcc
    rw [abs_of_pos (inTri_pos hinside)] at hl
    change ((triangleCost 2 : ℚ) : ℝ) ≤ sarea (V 5) (V 1) (V 6) at hl
    have hu := capC013 p
    norm_num [triangleCost,OneCorner.Pentagon.σ,sarea] at hl hu
    nlinarith only [hl,hu]
  · exact hs f hf


def signs3 : List SFact := Bracket.fact (9,6,0) false :: signs2

theorem step2_sound (p : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) signs2) : AllHold (SFact.Holds W) signs3 := by
  intro f hf
  rcases List.mem_cons.mp hf with rfl | hf
  · apply Bracket.fact_intro
    change sarea (V 9) (V 6) (V 0) < 0
    have hne := p.area_ne 9 6 0 (by decide) (by decide) (by decide)
    by_contra hn'
    have hn := lt_of_le_of_ne (le_of_not_gt hn') hne.symm
    have hinside : InTriangle (W 0) (W 6) (W 8) (W 9) :=
      ⟨(show OrientHolds true (Bracket.eval W (6,8,0)) from Bracket.read_sound hs (by decide +kernel)), (show OrientHolds true (Bracket.eval W (8,9,0)) from Bracket.read_sound hs (by decide +kernel)), hn⟩
    have hOcc : ∀ j ∈ ([0] : List ℕ),
        InsideTriangle (W j) (W 6) (W 8) (W 9) := by
      simp only [List.forall_mem_cons]
      exact ⟨Or.inl hinside, List.forall_mem_nil _⟩
    have hl := p.originalDomain.triangle_cost (a := 6) (b := 8)
      (c := 9) (by decide) (by simp) (by decide) hOcc
    rw [abs_of_pos (inTri_pos hinside)] at hl
    change ((triangleCost 1 : ℚ) : ℝ) ≤ sarea (V 6) (V 8) (V 9) at hl
    have hu := capC033 p
    norm_num [triangleCost,OneCorner.Pentagon.σ,sarea] at hl hu
    nlinarith only [hl,hu]
  · exact hs f hf


def steps3 : List (Plucker × SFact) :=
  [(⟨0,2,4,7,8⟩, Bracket.fact (0,7,8) false), (⟨0,2,4,7,9⟩, Bracket.fact (0,7,9) false),
    (⟨2,0,4,6,8⟩, Bracket.fact (2,6,8) false), (⟨2,0,4,6,9⟩, Bracket.fact (2,6,9) false),
    (⟨2,0,4,7,8⟩, Bracket.fact (2,7,8) false), (⟨2,0,4,7,9⟩, Bracket.fact (2,7,9) false),
    (⟨3,0,4,6,8⟩, Bracket.fact (3,6,8) false), (⟨3,0,4,6,9⟩, Bracket.fact (3,6,9) false),
    (⟨3,0,4,7,8⟩, Bracket.fact (3,7,8) false), (⟨3,0,4,7,9⟩, Bracket.fact (3,7,9) false),
    (⟨4,0,2,6,8⟩, Bracket.fact (4,6,8) true), (⟨4,0,2,6,9⟩, Bracket.fact (4,6,9) true),
    (⟨4,0,5,7,8⟩, Bracket.fact (4,7,8) true), (⟨4,0,5,7,9⟩, Bracket.fact (4,7,9) true),
    (⟨5,0,3,6,8⟩, Bracket.fact (5,6,8) true), (⟨5,0,3,6,9⟩, Bracket.fact (5,6,9) true),
    (⟨5,3,4,6,7⟩, Bracket.fact (5,3,7) false), (⟨5,3,4,7,8⟩, Bracket.fact (5,7,8) true),
    (⟨5,3,4,7,9⟩, Bracket.fact (5,7,9) true), (⟨1,0,3,6,8⟩, Bracket.fact (1,6,8) true),
    (⟨1,0,3,6,9⟩, Bracket.fact (1,6,9) true), (⟨6,0,2,7,8⟩, Bracket.fact (6,7,8) false),
    (⟨6,0,2,7,9⟩, Bracket.fact (6,7,9) false), (⟨8,0,5,1,9⟩, Bracket.fact (8,1,9) false)]

def signs4 : List SFact :=
  [Bracket.fact (8,1,9) false, Bracket.fact (6,7,9) false, Bracket.fact (6,7,8) false, Bracket.fact (1,6,9) true,
    Bracket.fact (1,6,8) true, Bracket.fact (5,7,9) true, Bracket.fact (5,7,8) true, Bracket.fact (5,3,7) false,
    Bracket.fact (5,6,9) true, Bracket.fact (5,6,8) true, Bracket.fact (4,7,9) true, Bracket.fact (4,7,8) true,
    Bracket.fact (4,6,9) true, Bracket.fact (4,6,8) true, Bracket.fact (3,7,9) false, Bracket.fact (3,7,8) false,
    Bracket.fact (3,6,9) false, Bracket.fact (3,6,8) false, Bracket.fact (2,7,9) false, Bracket.fact (2,7,8) false,
    Bracket.fact (2,6,9) false, Bracket.fact (2,6,8) false, Bracket.fact (0,7,9) false, Bracket.fact (0,7,8) false] ++ signs3

theorem steps3_checked : applyTrace signs3 steps3 = some signs4 := by
  decide +kernel


def signs5 : List SFact := Bracket.fact (5,0,7) false :: signs4

theorem step4_sound (p : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) signs4) : AllHold (SFact.Holds W) signs5 := by
  intro f hf
  rcases List.mem_cons.mp hf with rfl | hf
  · apply Bracket.fact_intro
    change sarea (V 5) (V 0) (V 7) < 0
    have hne := p.area_ne 5 0 7 (by decide) (by decide) (by decide)
    by_contra hn'
    have hn := lt_of_le_of_ne (le_of_not_gt hn') hne.symm
    have hinside : InTriangle (W 7) (W 0) (W 3) (W 5) :=
      ⟨(show OrientHolds true (Bracket.eval W (0,3,7)) from Bracket.read_sound hs (by decide +kernel)), (show OrientHolds true (Bracket.eval W (3,5,7)) from Bracket.read_sound hs (by decide +kernel)), hn⟩
    have hOcc : ∀ j ∈ ([6, 7] : List ℕ),
        InsideTriangle (W j) (W 0) (W 3) (W 5) := by
      simp only [List.forall_mem_cons]
      exact ⟨Or.inl (triangleTests_sound (a := 0) (b := 3) (c := 5) (x := 6) hs (by decide +kernel)), Or.inl hinside, List.forall_mem_nil _⟩
    have hl := p.originalDomain.triangle_cost (a := 0) (b := 3)
      (c := 5) (by decide) (by simp) (by decide) hOcc
    rw [abs_of_pos (inTri_pos hinside)] at hl
    change ((triangleCost 2 : ℚ) : ℝ) ≤ sarea (V 0) (V 3) (V 5) at hl
    have hu := capC029 p
    norm_num [triangleCost,OneCorner.Pentagon.σ,sarea] at hl hu
    nlinarith only [hl,hu]
  · exact hs f hf


def signs6 : List SFact := Bracket.fact (9,1,7) false :: signs5

theorem step5_sound (p : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) signs5) : AllHold (SFact.Holds W) signs6 := by
  intro f hf
  rcases List.mem_cons.mp hf with rfl | hf
  · apply Bracket.fact_intro
    change sarea (V 9) (V 1) (V 7) < 0
    have hne := p.area_ne 9 1 7 (by decide) (by decide) (by decide)
    by_contra hn'
    have hn := lt_of_le_of_ne (le_of_not_gt hn') hne.symm
    have hinside : InTriangle (W 7) (W 1) (W 8) (W 9) :=
      ⟨(show OrientHolds true (Bracket.eval W (1,8,7)) from Bracket.read_sound hs (by decide +kernel)), (show OrientHolds true (Bracket.eval W (8,9,7)) from Bracket.read_sound hs (by decide +kernel)), hn⟩
    have hOcc : ∀ j ∈ ([7] : List ℕ),
        InsideTriangle (W j) (W 1) (W 8) (W 9) := by
      simp only [List.forall_mem_cons]
      exact ⟨Or.inl hinside, List.forall_mem_nil _⟩
    have hl := p.originalDomain.triangle_cost (a := 1) (b := 8)
      (c := 9) (by decide) (by simp) (by decide) hOcc
    rw [abs_of_pos (inTri_pos hinside)] at hl
    change ((triangleCost 1 : ℚ) : ℝ) ≤ sarea (V 1) (V 8) (V 9) at hl
    have hu := capC049 p
    norm_num [triangleCost,OneCorner.Pentagon.σ,sarea] at hl hu
    nlinarith only [hl,hu]
  · exact hs f hf


def steps6 : List (Plucker × SFact) :=
  [(⟨5,0,2,3,7⟩, Bracket.fact (5,2,7) false)]

def signs7 : List SFact :=
  [Bracket.fact (5,2,7) false] ++ signs6

theorem steps6_checked : applyTrace signs6 steps6 = some signs7 := by
  decide +kernel


def signs8 : List SFact := Bracket.fact (2,5,6) false :: signs7

theorem step7_sound (p : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) signs7) : AllHold (SFact.Holds W) signs8 := by
  intro f hf
  rcases List.mem_cons.mp hf with rfl | hf
  · apply Bracket.fact_intro
    change sarea (V 2) (V 5) (V 6) < 0
    have hne := p.area_ne 2 5 6 (by decide) (by decide) (by decide)
    by_contra hn'
    have hn := lt_of_le_of_ne (le_of_not_gt hn') hne.symm
    have hinside : InTriangle (W 6) (W 2) (W 5) (W 1) :=
      ⟨hn, (show OrientHolds true (Bracket.eval W (5,1,6)) from Bracket.read_sound hs (by decide +kernel)), (show OrientHolds true (Bracket.eval W (1,2,6)) from Bracket.read_sound hs (by decide +kernel))⟩
    have hOcc : ∀ j ∈ ([7, 6] : List ℕ),
        InsideTriangle (W j) (W 2) (W 5) (W 1) := by
      simp only [List.forall_mem_cons]
      exact ⟨Or.inl (triangleTests_sound (a := 2) (b := 5) (c := 1) (x := 7) hs (by decide +kernel)), Or.inl hinside, List.forall_mem_nil _⟩
    have hl := p.originalDomain.triangle_cost (a := 2) (b := 5)
      (c := 1) (by decide) (by simp) (by decide) hOcc
    rw [abs_of_pos (inTri_pos hinside)] at hl
    change ((triangleCost 2 : ℚ) : ℝ) ≤ sarea (V 2) (V 5) (V 1) at hl
    have hu := capC015 p
    norm_num [triangleCost,OneCorner.Pentagon.σ,sarea] at hl hu
    nlinarith only [hl,hu]
  · exact hs f hf


def facts : List SFact :=
  [Bracket.fact (2,5,6) false, Bracket.fact (5,2,7) false, Bracket.fact (9,1,7) false, Bracket.fact (5,0,7) false,
    Bracket.fact (8,1,9) false, Bracket.fact (6,7,9) false, Bracket.fact (6,7,8) false, Bracket.fact (1,6,9) true,
    Bracket.fact (1,6,8) true, Bracket.fact (5,7,9) true, Bracket.fact (5,7,8) true, Bracket.fact (5,3,7) false,
    Bracket.fact (5,6,9) true, Bracket.fact (5,6,8) true, Bracket.fact (4,7,9) true, Bracket.fact (4,7,8) true,
    Bracket.fact (4,6,9) true, Bracket.fact (4,6,8) true, Bracket.fact (3,7,9) false, Bracket.fact (3,7,8) false,
    Bracket.fact (3,6,9) false, Bracket.fact (3,6,8) false, Bracket.fact (2,7,9) false, Bracket.fact (2,7,8) false,
    Bracket.fact (2,6,9) false, Bracket.fact (2,6,8) false, Bracket.fact (0,7,9) false, Bracket.fact (0,7,8) false,
    Bracket.fact (9,6,0) false, Bracket.fact (6,5,3) false, Bracket.fact (4,0,7) false, Bracket.fact (7,8,9) true,
    Bracket.fact (6,8,9) true, Bracket.fact (4,6,7) false, Bracket.fact (5,6,7) false, Bracket.fact (0,6,7) true,
    Bracket.fact (2,6,7) true, Bracket.fact (0,8,9) true, Bracket.fact (5,8,9) true, Bracket.fact (0,5,6) false,
    Bracket.fact (0,4,6) false, Bracket.fact (0,6,8) true, Bracket.fact (1,7,8) false, Bracket.fact (0,2,3) true,
    Bracket.fact (0,2,4) true, Bracket.fact (0,2,5) true, Bracket.fact (0,2,1) true, Bracket.fact (0,3,4) true,
    Bracket.fact (0,3,5) true, Bracket.fact (0,3,1) true, Bracket.fact (0,4,5) true, Bracket.fact (0,4,1) true,
    Bracket.fact (0,5,1) true, Bracket.fact (2,3,4) true, Bracket.fact (2,3,5) true, Bracket.fact (2,3,1) true,
    Bracket.fact (2,4,5) true, Bracket.fact (2,4,1) true, Bracket.fact (2,5,1) true, Bracket.fact (3,4,5) true,
    Bracket.fact (3,4,1) true, Bracket.fact (3,5,1) true, Bracket.fact (4,5,1) true, Bracket.fact (0,2,6) true,
    Bracket.fact (0,3,6) true, Bracket.fact (0,1,6) false, Bracket.fact (2,3,6) true, Bracket.fact (2,1,6) false,
    Bracket.fact (3,1,6) true, Bracket.fact (4,5,6) true, Bracket.fact (4,1,6) true, Bracket.fact (5,1,6) true,
    Bracket.fact (0,2,7) true, Bracket.fact (0,3,7) true, Bracket.fact (0,1,7) false, Bracket.fact (2,3,7) true,
    Bracket.fact (2,1,7) false, Bracket.fact (3,1,7) false, Bracket.fact (4,5,7) true, Bracket.fact (4,1,7) true,
    Bracket.fact (5,1,7) true, Bracket.fact (0,2,8) true, Bracket.fact (0,3,8) true, Bracket.fact (0,1,8) false,
    Bracket.fact (2,3,8) true, Bracket.fact (2,1,8) false, Bracket.fact (3,1,8) false, Bracket.fact (4,5,8) true,
    Bracket.fact (4,1,8) true, Bracket.fact (5,1,8) true, Bracket.fact (0,2,9) true, Bracket.fact (0,3,9) true,
    Bracket.fact (0,1,9) false, Bracket.fact (2,3,9) true, Bracket.fact (2,1,9) false, Bracket.fact (3,1,9) false,
    Bracket.fact (4,5,9) true, Bracket.fact (4,1,9) true, Bracket.fact (5,1,9) true, Bracket.fact (3,4,6) true,
    Bracket.fact (2,4,6) true, Bracket.fact (3,4,7) true, Bracket.fact (2,4,7) true, Bracket.fact (0,4,8) false,
    Bracket.fact (0,5,8) false, Bracket.fact (2,4,8) false, Bracket.fact (2,5,8) false, Bracket.fact (3,4,8) false,
    Bracket.fact (3,5,8) false, Bracket.fact (0,4,9) false, Bracket.fact (0,5,9) false, Bracket.fact (2,4,9) false,
    Bracket.fact (2,5,9) false, Bracket.fact (3,4,9) false, Bracket.fact (3,5,9) false, Bracket.fact (1,6,7) true,
    Bracket.fact (3,6,7) false, Bracket.fact (4,8,9) false, Bracket.fact (3,8,9) true, Bracket.fact (2,8,9) true]

theorem facts_checked : signs8 = facts := by decide +kernel

theorem signs_hold (p : Setting a h b c e f X)
    (ha : AllHold (SFact.Holds W) assumptions) : AllHold (SFact.Holds W) facts := by
  have hs0 : AllHold (SFact.Holds W) starting :=
    fun s hs => (List.mem_append.mp hs).elim (ha s) (startingSigns_hold p s)
  have hs1 := step0_sound p hs0
  have hs2 := step1_sound p hs1
  have hs3 := step2_sound p hs2
  have hs4 := applyTrace_sound hs3 steps3_checked
  have hs5 := step4_sound p hs4
  have hs6 := step5_sound p hs5
  have hs7 := applyTrace_sound hs6 steps6_checked
  have hs8 := step7_sound p hs7
  exact facts_checked ▸ hs8

end rppmmppppmmpm

end Heilbronn.Ten.SixBoundary.LowerUpperSidePair
