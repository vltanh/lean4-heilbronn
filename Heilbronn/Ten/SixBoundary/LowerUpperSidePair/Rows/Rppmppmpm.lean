module

public import Heilbronn.Ten.SixBoundary.LowerUpperSidePair.Caps

/-! Orientation row `rppmppmpm` of the six-contact BIRR proof. -/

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

namespace rppmppmpm

def assumptions : List SFact := [Bracket.fact (7,8,9) true, Bracket.fact (6,8,9) true, Bracket.fact (4,6,7) false, Bracket.fact (5,6,7) true, Bracket.fact (0,6,7) true, Bracket.fact (2,6,7) false, Bracket.fact (0,8,9) true, Bracket.fact (5,8,9) false]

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
    (⟨1,0,3,6,9⟩, Bracket.fact (1,6,9) true), (⟨6,0,3,5,7⟩, Bracket.fact (6,0,5) false),
    (⟨6,2,4,7,8⟩, Bracket.fact (6,7,8) false), (⟨6,2,4,7,9⟩, Bracket.fact (6,7,9) false),
    (⟨7,0,5,1,6⟩, Bracket.fact (7,0,5) false), (⟨8,2,5,7,9⟩, Bracket.fact (8,5,7) true),
    (⟨9,2,5,7,8⟩, Bracket.fact (9,5,7) true)]

def signs1 : List SFact :=
  [Bracket.fact (9,5,7) true, Bracket.fact (8,5,7) true, Bracket.fact (7,0,5) false, Bracket.fact (6,7,9) false,
    Bracket.fact (6,7,8) false, Bracket.fact (6,0,5) false, Bracket.fact (1,6,9) true, Bracket.fact (1,6,8) true,
    Bracket.fact (5,6,9) true, Bracket.fact (5,6,8) true, Bracket.fact (4,7,9) true, Bracket.fact (4,7,8) true,
    Bracket.fact (4,6,9) true, Bracket.fact (4,6,8) true, Bracket.fact (3,5,6) true, Bracket.fact (3,7,9) false,
    Bracket.fact (3,7,8) false, Bracket.fact (3,6,9) false, Bracket.fact (3,6,8) false, Bracket.fact (2,7,9) false,
    Bracket.fact (2,7,8) false, Bracket.fact (2,6,9) false, Bracket.fact (2,6,8) false] ++ starting

theorem steps0_checked : applyTrace starting steps0 = some signs1 := by
  decide +kernel


def signs2 : List SFact := Bracket.fact (3,5,7) false :: signs1

theorem step1_sound (p : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) signs1) : AllHold (SFact.Holds W) signs2 := by
  intro f hf
  rcases List.mem_cons.mp hf with rfl | hf
  · apply Bracket.fact_intro
    change sarea (V 3) (V 5) (V 7) < 0
    have hne := p.area_ne 3 5 7 (by decide) (by decide) (by decide)
    by_contra hn'
    have hn := lt_of_le_of_ne (le_of_not_gt hn') hne.symm
    have hinside : InTriangle (W 7) (W 0) (W 3) (W 5) :=
      ⟨(show OrientHolds true (Bracket.eval W (0,3,7)) from Bracket.read_sound hs (by decide +kernel)), hn, (show OrientHolds true (Bracket.eval W (5,0,7)) from Bracket.read_sound hs (by decide +kernel))⟩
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


def steps2 : List (Plucker × SFact) :=
  [(⟨5,0,2,3,7⟩, Bracket.fact (5,2,7) true)]

def signs3 : List SFact :=
  [Bracket.fact (5,2,7) true] ++ signs2

theorem steps2_checked : applyTrace signs2 steps2 = some signs3 := by
  decide +kernel


def facts : List SFact :=
  [Bracket.fact (5,2,7) true, Bracket.fact (3,5,7) false, Bracket.fact (9,5,7) true, Bracket.fact (8,5,7) true,
    Bracket.fact (7,0,5) false, Bracket.fact (6,7,9) false, Bracket.fact (6,7,8) false, Bracket.fact (6,0,5) false,
    Bracket.fact (1,6,9) true, Bracket.fact (1,6,8) true, Bracket.fact (5,6,9) true, Bracket.fact (5,6,8) true,
    Bracket.fact (4,7,9) true, Bracket.fact (4,7,8) true, Bracket.fact (4,6,9) true, Bracket.fact (4,6,8) true,
    Bracket.fact (3,5,6) true, Bracket.fact (3,7,9) false, Bracket.fact (3,7,8) false, Bracket.fact (3,6,9) false,
    Bracket.fact (3,6,8) false, Bracket.fact (2,7,9) false, Bracket.fact (2,7,8) false, Bracket.fact (2,6,9) false,
    Bracket.fact (2,6,8) false, Bracket.fact (7,8,9) true, Bracket.fact (6,8,9) true, Bracket.fact (4,6,7) false,
    Bracket.fact (5,6,7) true, Bracket.fact (0,6,7) true, Bracket.fact (2,6,7) false, Bracket.fact (0,8,9) true,
    Bracket.fact (5,8,9) false, Bracket.fact (0,2,3) true, Bracket.fact (0,2,4) true, Bracket.fact (0,2,5) true,
    Bracket.fact (0,2,1) true, Bracket.fact (0,3,4) true, Bracket.fact (0,3,5) true, Bracket.fact (0,3,1) true,
    Bracket.fact (0,4,5) true, Bracket.fact (0,4,1) true, Bracket.fact (0,5,1) true, Bracket.fact (2,3,4) true,
    Bracket.fact (2,3,5) true, Bracket.fact (2,3,1) true, Bracket.fact (2,4,5) true, Bracket.fact (2,4,1) true,
    Bracket.fact (2,5,1) true, Bracket.fact (3,4,5) true, Bracket.fact (3,4,1) true, Bracket.fact (3,5,1) true,
    Bracket.fact (4,5,1) true, Bracket.fact (0,2,6) true, Bracket.fact (0,3,6) true, Bracket.fact (0,1,6) false,
    Bracket.fact (2,3,6) true, Bracket.fact (2,1,6) false, Bracket.fact (3,1,6) true, Bracket.fact (4,5,6) true,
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
    Bracket.fact (3,5,9) false, Bracket.fact (1,6,7) true, Bracket.fact (3,6,7) false, Bracket.fact (4,8,9) false,
    Bracket.fact (3,8,9) true, Bracket.fact (2,8,9) true]

theorem facts_checked : signs3 = facts := by decide +kernel

theorem signs_hold (p : Setting a h b c e f X)
    (ha : AllHold (SFact.Holds W) assumptions) : AllHold (SFact.Holds W) facts := by
  have hs0 : AllHold (SFact.Holds W) starting :=
    fun s hs => (List.mem_append.mp hs).elim (ha s) (startingSigns_hold p s)
  have hs1 := applyTrace_sound hs0 steps0_checked
  have hs2 := step1_sound p hs1
  have hs3 := applyTrace_sound hs2 steps2_checked
  exact facts_checked ▸ hs3

theorem excluded (p : Setting a h b c e f X)
    (ha : AllHold (SFact.Holds W) assumptions) : False := by
  have hs := signs_hold p ha
  have hOcc : ∀ j ∈ ([7, 9] : List ℕ),
      InsideTriangle (W j) (W 3) (W 8) (W 5) := by
    simp only [List.forall_mem_cons]
    exact ⟨Or.inl (triangleTests_sound (a := 3) (b := 8) (c := 5) (x := 7) hs (by decide +kernel)), Or.inl (triangleTests_sound (a := 3) (b := 8) (c := 5) (x := 9) hs (by decide +kernel)), List.forall_mem_nil _⟩
  have hl := p.originalDomain.triangle_cost (a := 3) (b := 8)
    (c := 5) (by decide) (by simp) (by decide) hOcc
  have ht : 0 < sarea (W 3) (W 8) (W 5) :=
    inTri_pos (triangleTests_sound (a := 3) (b := 8) (c := 5) (x := 7) hs (by decide +kernel))
  rw [abs_of_pos ht] at hl
  change ((triangleCost 2 : ℚ) : ℝ) ≤ sarea (V 3) (V 8) (V 5) at hl
  have hu := capC011 p
  norm_num [triangleCost,OneCorner.Pentagon.σ,sarea] at hl hu
  nlinarith only [hl,hu]

end rppmppmpm

end Heilbronn.Ten.SixBoundary.LowerUpperSidePair
