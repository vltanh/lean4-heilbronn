module

public import Heilbronn.Ten.SixBoundary.LowerUpperSidePair.Caps

/-! Orientation row `rmpmm` of the six-contact BIRR proof. -/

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

namespace rmpmm

def assumptions : List SFact := [Bracket.fact (7,8,9) false, Bracket.fact (6,8,9) true, Bracket.fact (5,6,7) false, Bracket.fact (0,6,7) false]

def starting : List SFact := assumptions ++ startingSigns

def signs1 : List SFact := Bracket.fact (6,5,3) false :: starting

theorem step0_sound (p : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) starting) : AllHold (SFact.Holds W) signs1 := by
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


def steps1 : List (Plucker × SFact) :=
  [(⟨2,0,4,6,8⟩, Bracket.fact (2,6,8) false), (⟨2,0,4,6,9⟩, Bracket.fact (2,6,9) false),
    (⟨2,0,4,7,8⟩, Bracket.fact (2,7,8) false), (⟨2,0,4,7,9⟩, Bracket.fact (2,7,9) false),
    (⟨3,0,4,6,8⟩, Bracket.fact (3,6,8) false), (⟨3,0,4,6,9⟩, Bracket.fact (3,6,9) false),
    (⟨3,0,4,7,8⟩, Bracket.fact (3,7,8) false), (⟨3,0,4,7,9⟩, Bracket.fact (3,7,9) false),
    (⟨4,2,5,6,8⟩, Bracket.fact (4,6,8) true), (⟨4,2,5,6,9⟩, Bracket.fact (4,6,9) true),
    (⟨4,2,5,7,8⟩, Bracket.fact (4,7,8) true), (⟨4,2,5,7,9⟩, Bracket.fact (4,7,9) true),
    (⟨5,3,4,6,7⟩, Bracket.fact (5,3,7) false), (⟨5,3,4,6,8⟩, Bracket.fact (5,6,8) true),
    (⟨5,3,4,6,9⟩, Bracket.fact (5,6,9) true), (⟨5,3,4,7,8⟩, Bracket.fact (5,7,8) true),
    (⟨5,3,4,7,9⟩, Bracket.fact (5,7,9) true), (⟨1,0,3,6,8⟩, Bracket.fact (1,6,8) true),
    (⟨1,0,3,6,9⟩, Bracket.fact (1,6,9) true), (⟨6,0,2,3,7⟩, Bracket.fact (6,2,7) true),
    (⟨6,0,3,5,7⟩, Bracket.fact (6,0,5) true), (⟨6,0,3,5,8⟩, Bracket.fact (6,0,8) true),
    (⟨6,0,3,5,9⟩, Bracket.fact (6,0,9) true), (⟨6,0,4,5,1⟩, Bracket.fact (6,0,4) true),
    (⟨6,0,4,5,7⟩, Bracket.fact (6,4,7) true), (⟨6,0,4,7,8⟩, Bracket.fact (6,7,8) false),
    (⟨6,0,4,7,9⟩, Bracket.fact (6,7,9) false), (⟨6,2,3,5,7⟩, Bracket.fact (6,2,5) true),
    (⟨7,0,2,4,6⟩, Bracket.fact (7,0,4) true), (⟨7,0,2,4,8⟩, Bracket.fact (7,0,8) true),
    (⟨7,0,2,4,9⟩, Bracket.fact (7,0,9) true), (⟨7,0,3,5,6⟩, Bracket.fact (7,0,5) true),
    (⟨7,2,3,5,6⟩, Bracket.fact (7,2,5) true), (⟨8,0,2,6,9⟩, Bracket.fact (8,0,9) false),
    (⟨8,0,5,7,9⟩, Bracket.fact (8,5,9) true)]

def signs2 : List SFact :=
  [Bracket.fact (8,5,9) true, Bracket.fact (8,0,9) false, Bracket.fact (7,2,5) true, Bracket.fact (7,0,5) true,
    Bracket.fact (7,0,9) true, Bracket.fact (7,0,8) true, Bracket.fact (7,0,4) true, Bracket.fact (6,2,5) true,
    Bracket.fact (6,7,9) false, Bracket.fact (6,7,8) false, Bracket.fact (6,4,7) true, Bracket.fact (6,0,4) true,
    Bracket.fact (6,0,9) true, Bracket.fact (6,0,8) true, Bracket.fact (6,0,5) true, Bracket.fact (6,2,7) true,
    Bracket.fact (1,6,9) true, Bracket.fact (1,6,8) true, Bracket.fact (5,7,9) true, Bracket.fact (5,7,8) true,
    Bracket.fact (5,6,9) true, Bracket.fact (5,6,8) true, Bracket.fact (5,3,7) false, Bracket.fact (4,7,9) true,
    Bracket.fact (4,7,8) true, Bracket.fact (4,6,9) true, Bracket.fact (4,6,8) true, Bracket.fact (3,7,9) false,
    Bracket.fact (3,7,8) false, Bracket.fact (3,6,9) false, Bracket.fact (3,6,8) false, Bracket.fact (2,7,9) false,
    Bracket.fact (2,7,8) false, Bracket.fact (2,6,9) false, Bracket.fact (2,6,8) false] ++ signs1

theorem steps1_checked : applyTrace signs1 steps1 = some signs2 := by
  decide +kernel


def facts : List SFact :=
  [Bracket.fact (8,5,9) true, Bracket.fact (8,0,9) false, Bracket.fact (7,2,5) true, Bracket.fact (7,0,5) true,
    Bracket.fact (7,0,9) true, Bracket.fact (7,0,8) true, Bracket.fact (7,0,4) true, Bracket.fact (6,2,5) true,
    Bracket.fact (6,7,9) false, Bracket.fact (6,7,8) false, Bracket.fact (6,4,7) true, Bracket.fact (6,0,4) true,
    Bracket.fact (6,0,9) true, Bracket.fact (6,0,8) true, Bracket.fact (6,0,5) true, Bracket.fact (6,2,7) true,
    Bracket.fact (1,6,9) true, Bracket.fact (1,6,8) true, Bracket.fact (5,7,9) true, Bracket.fact (5,7,8) true,
    Bracket.fact (5,6,9) true, Bracket.fact (5,6,8) true, Bracket.fact (5,3,7) false, Bracket.fact (4,7,9) true,
    Bracket.fact (4,7,8) true, Bracket.fact (4,6,9) true, Bracket.fact (4,6,8) true, Bracket.fact (3,7,9) false,
    Bracket.fact (3,7,8) false, Bracket.fact (3,6,9) false, Bracket.fact (3,6,8) false, Bracket.fact (2,7,9) false,
    Bracket.fact (2,7,8) false, Bracket.fact (2,6,9) false, Bracket.fact (2,6,8) false, Bracket.fact (6,5,3) false,
    Bracket.fact (7,8,9) false, Bracket.fact (6,8,9) true, Bracket.fact (5,6,7) false, Bracket.fact (0,6,7) false,
    Bracket.fact (0,2,3) true, Bracket.fact (0,2,4) true, Bracket.fact (0,2,5) true, Bracket.fact (0,2,1) true,
    Bracket.fact (0,3,4) true, Bracket.fact (0,3,5) true, Bracket.fact (0,3,1) true, Bracket.fact (0,4,5) true,
    Bracket.fact (0,4,1) true, Bracket.fact (0,5,1) true, Bracket.fact (2,3,4) true, Bracket.fact (2,3,5) true,
    Bracket.fact (2,3,1) true, Bracket.fact (2,4,5) true, Bracket.fact (2,4,1) true, Bracket.fact (2,5,1) true,
    Bracket.fact (3,4,5) true, Bracket.fact (3,4,1) true, Bracket.fact (3,5,1) true, Bracket.fact (4,5,1) true,
    Bracket.fact (0,2,6) true, Bracket.fact (0,3,6) true, Bracket.fact (0,1,6) false, Bracket.fact (2,3,6) true,
    Bracket.fact (2,1,6) false, Bracket.fact (3,1,6) true, Bracket.fact (4,5,6) true, Bracket.fact (4,1,6) true,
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
    Bracket.fact (1,6,7) true, Bracket.fact (3,6,7) false, Bracket.fact (4,8,9) false, Bracket.fact (3,8,9) true,
    Bracket.fact (2,8,9) true]

theorem facts_checked : signs2 = facts := by decide +kernel

theorem signs_hold (p : Setting a h b c e f X)
    (ha : AllHold (SFact.Holds W) assumptions) : AllHold (SFact.Holds W) facts := by
  have hs0 : AllHold (SFact.Holds W) starting :=
    fun s hs => (List.mem_append.mp hs).elim (ha s) (startingSigns_hold p s)
  have hs1 := step0_sound p hs0
  have hs2 := applyTrace_sound hs1 steps1_checked
  exact facts_checked ▸ hs2

theorem excluded (p : Setting a h b c e f X)
    (ha : AllHold (SFact.Holds W) assumptions) : False := by
  have hs := signs_hold p ha
  have hOcc : ∀ j ∈ ([6, 7] : List ℕ),
      InsideTriangle (W j) (W 0) (W 5) (W 1) := by
    simp only [List.forall_mem_cons]
    exact ⟨Or.inl (triangleTests_sound (a := 0) (b := 5) (c := 1) (x := 6) hs (by decide +kernel)), Or.inl (triangleTests_sound (a := 0) (b := 5) (c := 1) (x := 7) hs (by decide +kernel)), List.forall_mem_nil _⟩
  have hl := p.originalDomain.triangle_cost (a := 0) (b := 5)
    (c := 1) (by decide) (by simp) (by decide) hOcc
  have ht : 0 < sarea (W 0) (W 5) (W 1) :=
    inTri_pos (triangleTests_sound (a := 0) (b := 5) (c := 1) (x := 6) hs (by decide +kernel))
  rw [abs_of_pos ht] at hl
  change ((triangleCost 2 : ℚ) : ℝ) ≤ sarea (V 0) (V 5) (V 1) at hl
  have hu := capC014 p
  norm_num [triangleCost,OneCorner.Pentagon.σ,sarea] at hl hu
  nlinarith only [hl,hu]

end rmpmm

end Heilbronn.Ten.SixBoundary.LowerUpperSidePair
