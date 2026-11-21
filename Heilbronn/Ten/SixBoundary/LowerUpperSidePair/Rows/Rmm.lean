module

public import Heilbronn.Ten.SixBoundary.LowerUpperSidePair.Caps

/-! Orientation row `rmm` of the six-contact BIRR proof. -/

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

namespace rmm

def assumptions : List SFact := [Bracket.fact (7,8,9) false, Bracket.fact (6,8,9) false]

def starting : List SFact := assumptions ++ startingSigns

def steps0 : List (Plucker × SFact) :=
  [(⟨2,0,4,6,8⟩, Bracket.fact (2,6,8) false), (⟨2,0,4,6,9⟩, Bracket.fact (2,6,9) false),
    (⟨2,0,4,7,8⟩, Bracket.fact (2,7,8) false), (⟨2,0,4,7,9⟩, Bracket.fact (2,7,9) false),
    (⟨3,0,4,6,8⟩, Bracket.fact (3,6,8) false), (⟨3,0,4,6,9⟩, Bracket.fact (3,6,9) false),
    (⟨3,0,4,7,8⟩, Bracket.fact (3,7,8) false), (⟨3,0,4,7,9⟩, Bracket.fact (3,7,9) false),
    (⟨3,0,5,1,6⟩, Bracket.fact (3,5,6) true), (⟨4,2,5,6,8⟩, Bracket.fact (4,6,8) true),
    (⟨4,2,5,6,9⟩, Bracket.fact (4,6,9) true), (⟨4,2,5,7,8⟩, Bracket.fact (4,7,8) true),
    (⟨4,2,5,7,9⟩, Bracket.fact (4,7,9) true), (⟨5,3,4,6,8⟩, Bracket.fact (5,6,8) true),
    (⟨5,3,4,6,9⟩, Bracket.fact (5,6,9) true), (⟨1,0,3,6,8⟩, Bracket.fact (1,6,8) true),
    (⟨1,0,3,6,9⟩, Bracket.fact (1,6,9) true), (⟨8,2,5,6,9⟩, Bracket.fact (8,5,9) true),
    (⟨8,2,1,6,9⟩, Bracket.fact (8,1,9) true)]

def signs1 : List SFact :=
  [Bracket.fact (8,1,9) true, Bracket.fact (8,5,9) true, Bracket.fact (1,6,9) true, Bracket.fact (1,6,8) true,
    Bracket.fact (5,6,9) true, Bracket.fact (5,6,8) true, Bracket.fact (4,7,9) true, Bracket.fact (4,7,8) true,
    Bracket.fact (4,6,9) true, Bracket.fact (4,6,8) true, Bracket.fact (3,5,6) true, Bracket.fact (3,7,9) false,
    Bracket.fact (3,7,8) false, Bracket.fact (3,6,9) false, Bracket.fact (3,6,8) false, Bracket.fact (2,7,9) false,
    Bracket.fact (2,7,8) false, Bracket.fact (2,6,9) false, Bracket.fact (2,6,8) false] ++ starting

theorem steps0_checked : applyTrace starting steps0 = some signs1 := by
  decide +kernel


def signs2 : List SFact := Bracket.fact (1,8,7) true :: signs1

theorem step1_sound (p : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) signs1) : AllHold (SFact.Holds W) signs2 := by
  intro f hf
  rcases List.mem_cons.mp hf with rfl | hf
  · apply Bracket.fact_intro
    change 0 < sarea (V 1) (V 8) (V 7)
    have hne := p.area_ne 1 8 7 (by decide) (by decide) (by decide)
    by_contra hn'
    have hn := lt_of_le_of_ne (le_of_not_gt hn') hne
    have hinside : InTriangle (W 7) (W 3) (W 8) (W 1) :=
      ⟨(show OrientHolds true (Bracket.eval W (3,8,7)) from Bracket.read_sound hs (by decide +kernel)), (show 0 < sarea (V 8) (V 1) (V 7) from by rw [sarea_swap₁₂]; exact neg_pos.mpr hn), (show OrientHolds true (Bracket.eval W (1,3,7)) from Bracket.read_sound hs (by decide +kernel))⟩
    have hOcc : ∀ j ∈ ([9, 7] : List ℕ),
        InsideTriangle (W j) (W 3) (W 8) (W 1) := by
      simp only [List.forall_mem_cons]
      exact ⟨Or.inl (triangleTests_sound (a := 3) (b := 8) (c := 1) (x := 9) hs (by decide +kernel)), Or.inl hinside, List.forall_mem_nil _⟩
    have hl := p.originalDomain.triangle_cost (a := 3) (b := 8)
      (c := 1) (by decide) (by simp) (by decide) hOcc
    rw [abs_of_pos (inTri_pos hinside)] at hl
    change ((triangleCost 2 : ℚ) : ℝ) ≤ sarea (V 3) (V 8) (V 1) at hl
    have hu := capC001 p
    norm_num [triangleCost,OneCorner.Pentagon.σ,sarea] at hl hu
    nlinarith only [hl,hu]
  · exact hs f hf


def signs3 : List SFact := Bracket.fact (6,8,7) true :: signs2

theorem step2_sound (p : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) signs2) : AllHold (SFact.Holds W) signs3 := by
  intro f hf
  rcases List.mem_cons.mp hf with rfl | hf
  · apply Bracket.fact_intro
    change 0 < sarea (V 6) (V 8) (V 7)
    have hne := p.area_ne 6 8 7 (by decide) (by decide) (by decide)
    by_contra hn'
    have hn := lt_of_le_of_ne (le_of_not_gt hn') hne
    have hinside : InTriangle (W 7) (W 3) (W 8) (W 6) :=
      ⟨(show OrientHolds true (Bracket.eval W (3,8,7)) from Bracket.read_sound hs (by decide +kernel)), (show 0 < sarea (V 8) (V 6) (V 7) from by rw [sarea_swap₁₂]; exact neg_pos.mpr hn), (show OrientHolds true (Bracket.eval W (6,3,7)) from Bracket.read_sound hs (by decide +kernel))⟩
    have hOcc : ∀ j ∈ ([9, 7] : List ℕ),
        InsideTriangle (W j) (W 3) (W 8) (W 6) := by
      simp only [List.forall_mem_cons]
      exact ⟨Or.inl (triangleTests_sound (a := 3) (b := 8) (c := 6) (x := 9) hs (by decide +kernel)), Or.inl hinside, List.forall_mem_nil _⟩
    have hl := p.originalDomain.triangle_cost (a := 3) (b := 8)
      (c := 6) (by decide) (by simp) (by decide) hOcc
    rw [abs_of_pos (inTri_pos hinside)] at hl
    change ((triangleCost 2 : ℚ) : ℝ) ≤ sarea (V 3) (V 8) (V 6) at hl
    have hu := capC002 p
    norm_num [triangleCost,OneCorner.Pentagon.σ,sarea] at hl hu
    nlinarith only [hl,hu]
  · exact hs f hf


def signs4 : List SFact := Bracket.fact (9,7,1) true :: signs3

theorem step3_sound (p : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) signs3) : AllHold (SFact.Holds W) signs4 := by
  intro f hf
  rcases List.mem_cons.mp hf with rfl | hf
  · apply Bracket.fact_intro
    change 0 < sarea (V 9) (V 7) (V 1)
    have hne := p.area_ne 9 7 1 (by decide) (by decide) (by decide)
    by_contra hn'
    have hn := lt_of_le_of_ne (le_of_not_gt hn') hne
    have hinside : InTriangle (W 1) (W 7) (W 9) (W 8) :=
      ⟨(show 0 < sarea (V 7) (V 9) (V 1) from by rw [sarea_swap₁₂]; exact neg_pos.mpr hn), (show OrientHolds true (Bracket.eval W (9,8,1)) from Bracket.read_sound hs (by decide +kernel)), (show OrientHolds true (Bracket.eval W (8,7,1)) from Bracket.read_sound hs (by decide +kernel))⟩
    have hOcc : ∀ j ∈ ([1] : List ℕ),
        InsideTriangle (W j) (W 7) (W 9) (W 8) := by
      simp only [List.forall_mem_cons]
      exact ⟨Or.inl hinside, List.forall_mem_nil _⟩
    have hl := p.originalDomain.triangle_cost (a := 7) (b := 9)
      (c := 8) (by decide) (by simp) (by decide) hOcc
    rw [abs_of_pos (inTri_pos hinside)] at hl
    change ((triangleCost 1 : ℚ) : ℝ) ≤ sarea (V 7) (V 9) (V 8) at hl
    have hu := capC003 p
    norm_num [triangleCost,OneCorner.Pentagon.σ,sarea] at hl hu
    nlinarith only [hl,hu]
  · exact hs f hf


def signs5 : List SFact := Bracket.fact (9,7,6) true :: signs4

theorem step4_sound (p : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) signs4) : AllHold (SFact.Holds W) signs5 := by
  intro f hf
  rcases List.mem_cons.mp hf with rfl | hf
  · apply Bracket.fact_intro
    change 0 < sarea (V 9) (V 7) (V 6)
    have hne := p.area_ne 9 7 6 (by decide) (by decide) (by decide)
    by_contra hn'
    have hn := lt_of_le_of_ne (le_of_not_gt hn') hne
    have hinside : InTriangle (W 6) (W 7) (W 9) (W 8) :=
      ⟨(show 0 < sarea (V 7) (V 9) (V 6) from by rw [sarea_swap₁₂]; exact neg_pos.mpr hn), (show OrientHolds true (Bracket.eval W (9,8,6)) from Bracket.read_sound hs (by decide +kernel)), (show OrientHolds true (Bracket.eval W (8,7,6)) from Bracket.read_sound hs (by decide +kernel))⟩
    have hOcc : ∀ j ∈ ([6] : List ℕ),
        InsideTriangle (W j) (W 7) (W 9) (W 8) := by
      simp only [List.forall_mem_cons]
      exact ⟨Or.inl hinside, List.forall_mem_nil _⟩
    have hl := p.originalDomain.triangle_cost (a := 7) (b := 9)
      (c := 8) (by decide) (by simp) (by decide) hOcc
    rw [abs_of_pos (inTri_pos hinside)] at hl
    change ((triangleCost 1 : ℚ) : ℝ) ≤ sarea (V 7) (V 9) (V 8) at hl
    have hu := capC003 p
    norm_num [triangleCost,OneCorner.Pentagon.σ,sarea] at hl hu
    nlinarith only [hl,hu]
  · exact hs f hf


def steps5 : List (Plucker × SFact) :=
  [(⟨7,0,2,1,8⟩, Bracket.fact (7,0,8) true), (⟨7,0,2,1,9⟩, Bracket.fact (7,0,9) true)]

def signs6 : List SFact :=
  [Bracket.fact (7,0,9) true, Bracket.fact (7,0,8) true] ++ signs5

theorem steps5_checked : applyTrace signs5 steps5 = some signs6 := by
  decide +kernel


def facts : List SFact :=
  [Bracket.fact (7,0,9) true, Bracket.fact (7,0,8) true, Bracket.fact (9,7,6) true, Bracket.fact (9,7,1) true,
    Bracket.fact (6,8,7) true, Bracket.fact (1,8,7) true, Bracket.fact (8,1,9) true, Bracket.fact (8,5,9) true,
    Bracket.fact (1,6,9) true, Bracket.fact (1,6,8) true, Bracket.fact (5,6,9) true, Bracket.fact (5,6,8) true,
    Bracket.fact (4,7,9) true, Bracket.fact (4,7,8) true, Bracket.fact (4,6,9) true, Bracket.fact (4,6,8) true,
    Bracket.fact (3,5,6) true, Bracket.fact (3,7,9) false, Bracket.fact (3,7,8) false, Bracket.fact (3,6,9) false,
    Bracket.fact (3,6,8) false, Bracket.fact (2,7,9) false, Bracket.fact (2,7,8) false, Bracket.fact (2,6,9) false,
    Bracket.fact (2,6,8) false, Bracket.fact (7,8,9) false, Bracket.fact (6,8,9) false, Bracket.fact (0,2,3) true,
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

theorem facts_checked : signs6 = facts := by decide +kernel

theorem signs_hold (p : Setting a h b c e f X)
    (ha : AllHold (SFact.Holds W) assumptions) : AllHold (SFact.Holds W) facts := by
  have hs0 : AllHold (SFact.Holds W) starting :=
    fun s hs => (List.mem_append.mp hs).elim (ha s) (startingSigns_hold p s)
  have hs1 := applyTrace_sound hs0 steps0_checked
  have hs2 := step1_sound p hs1
  have hs3 := step2_sound p hs2
  have hs4 := step3_sound p hs3
  have hs5 := step4_sound p hs4
  have hs6 := applyTrace_sound hs5 steps5_checked
  exact facts_checked ▸ hs6

end rmm

end Heilbronn.Ten.SixBoundary.LowerUpperSidePair
