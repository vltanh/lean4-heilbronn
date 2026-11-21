module

public import Heilbronn.Ten.Corners.AdjacentCorners.OneThreeThree.OccupiedCost

/-!
# Triangle and quadrilateral factors certified by their actual interior labels
-/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.AdjacentCorners.OneThreeThree

open Cover SignTrace
open Nine.QuadrilateralHull (ConvexQuad InQuad quadArea)

local notation "σ" => ((93 : ℝ) / 1000)
local notation "τ" => ((93 : ℝ) / 2000)

inductive InteriorLabels
  | none
  | one (i : ℕ)
  | two (i j : ℕ)
  | three (i j k : ℕ)

def InteriorLabels.list : InteriorLabels → List ℕ
  | .none => []
  | .one i => [i]
  | .two i j => [i,j]
  | .three i j k => [i,j,k]

def InteriorLabels.triangleCost : InteriorLabels → ℚ
  | .none => 93 / 1000
  | .one _ => 3 * (93 / 1000)
  | .two _ _ => (933 / 125) * (93 / 1000)
  | .three _ _ _ => (4427 / 500) * (93 / 1000)

def InteriorLabels.quadCost : InteriorLabels → ℚ
  | .none => 0
  | .one _ => 449 / 1000
  | .two _ _ => 8 * (93 / 1000)
  | .three _ _ _ => 93 / 91

def triangleMetricReady (tb : List SFact) (t : Bracket) (sg : Bool) (xs : InteriorLabels) : Bool :=
  hasSign tb t sg && validLabels ([t.1,t.2.1,t.2.2] ++ xs.list) &&
    xs.list.all (fun i => inTriangleCheck tb t i sg)

private theorem sub_floor {n : ℕ} (F : Frame) (g : Fin n → ℕ) (hn : 3 ≤ n)
    (h : validLabels (List.ofFn g) = true) :
    τ ≤ minTriangleArea (F.cloud ∘ g) := F.cloud_sub_floor hn g h

theorem triangleMetricReady_sound (F : Frame) {tb : List SFact} {t : Bracket} {sg : Bool}
    {xs : InteriorLabels} (h : AllHold (SFact.Holds F.cloud) tb) (hr : triangleMetricReady tb t sg xs = true) :
    (xs.triangleCost : ℝ) ≤ sgArea sg (t.eval F.cloud) := by
  simp only [triangleMetricReady, Bool.and_eq_true, List.all_eq_true] at hr
  have s := hasSign_sound h hr.1.1
  rw [sgArea_eq_abs s]
  have inside (i : ℕ) (hi : i ∈ xs.list) := insideTriangleCheck_sound h (hr.2 i hi)
  rcases t with ⟨a,b,c⟩
  cases xs with
  | none =>
    simpa [InteriorLabels.triangleCost, sgArea_eq_abs s] using F.cloud_pos_floor (a,b,c) sg s
  | one i =>
    have fl := sub_floor F (![a,b,c,i] : Fin 4 → ℕ) (by decide)
      (by simpa [List.ofFn_succ, InteriorLabels.list] using hr.1.2)
    have ff : τ ≤ minTriangleArea ![F.cloud a,F.cloud b,F.cloud c,F.cloud i] := by
      have e : F.cloud ∘ (![a,b,c,i] : Fin 4 → ℕ) =
          (![F.cloud a,F.cloud b,F.cloud c,F.cloud i] : Fin 4 → Point) := by
        funext j
        fin_cases j <;> rfl
      rwa [e] at fl
    have q := ThresholdCosts.triangle_one (inside i (by simp [InteriorLabels.list])) ff
    norm_num [InteriorLabels.triangleCost, Bracket.eval]
    linarith only [q]
  | two i j =>
    have fl := sub_floor F (![a,b,c,i,j] : Fin 5 → ℕ) (by decide)
      (by simpa [List.ofFn_succ, InteriorLabels.list] using hr.1.2)
    have ff : τ ≤ minTriangleArea ![F.cloud a,F.cloud b,F.cloud c,F.cloud i,F.cloud j] := by
      have e : F.cloud ∘ (![a,b,c,i,j] : Fin 5 → ℕ) =
          (![F.cloud a,F.cloud b,F.cloud c,F.cloud i,F.cloud j] : Fin 5 → Point) := by
        funext k
        fin_cases k <;> rfl
      rwa [e] at fl
    have q := occupied_two (inside i (by simp [InteriorLabels.list])) (inside j (by simp [InteriorLabels.list])) ff
    norm_num [InteriorLabels.triangleCost, Bracket.eval]
    linarith only [q]
  | three i j k =>
    have fl := sub_floor F (![a,b,c,i,j,k] : Fin 6 → ℕ) (by decide)
      (by simpa [List.ofFn_succ, InteriorLabels.list] using hr.1.2)
    have ff : τ ≤ minTriangleArea ![F.cloud a,F.cloud b,F.cloud c,F.cloud i,F.cloud j,F.cloud k] := by
      have e : F.cloud ∘ (![a,b,c,i,j,k] : Fin 6 → ℕ) =
          (![F.cloud a,F.cloud b,F.cloud c,F.cloud i,F.cloud j,F.cloud k] : Fin 6 → Point) := by
        funext l
        fin_cases l <;> rfl
      rwa [e] at fl
    have q := occupied_three (inside i (by simp [InteriorLabels.list])) (inside j (by simp [InteriorLabels.list]))
      (inside k (by simp [InteriorLabels.list])) ff
    norm_num [InteriorLabels.triangleCost, Bracket.eval]
    linarith only [q]

abbrev Quad := ℕ × ℕ × ℕ × ℕ

def quadConvexCheck (tb : List SFact) (A : Quad) : Bool :=
  let (a,b,c,d) := A
  hasSign tb (a,b,c) true && hasSign tb (b,c,d) true &&
    hasSign tb (c,d,a) true && hasSign tb (d,a,b) true

def quadContainsCheck (tb : List SFact) (A : Quad) (x : ℕ) : Bool :=
  let (a,b,c,d) := A
  hasSign tb (a,b,x) true && hasSign tb (b,c,x) true &&
    hasSign tb (c,d,x) true && hasSign tb (d,a,x) true

def quadMetricReady (tb : List SFact) (A : Quad) (xs : InteriorLabels) : Bool :=
  let (a,b,c,d) := A
  quadConvexCheck tb A && validLabels ([a,b,c,d] ++ xs.list) &&
    xs.list.all (quadContainsCheck tb A)

theorem quadConvexCheck_sound {P : ℕ → Point} {tb : List SFact} {a b c d : ℕ}
    (h : AllHold (SFact.Holds P) tb) (hr : quadConvexCheck tb (a,b,c,d) = true) :
    ConvexQuad (P a) (P b) (P c) (P d) := by
  simp only [quadConvexCheck, Bool.and_eq_true] at hr
  exact ⟨hasSign_sound h hr.1.1.1,hasSign_sound h hr.1.1.2,hasSign_sound h hr.1.2,hasSign_sound h hr.2⟩

theorem quadContainsCheck_sound {P : ℕ → Point} {tb : List SFact} {a b c d x : ℕ}
    (h : AllHold (SFact.Holds P) tb) (hr : quadContainsCheck tb (a,b,c,d) x = true) :
    InQuad (P x) (P a) (P b) (P c) (P d) := by
  simp only [quadContainsCheck, Bool.and_eq_true] at hr
  exact ⟨hasSign_sound h hr.1.1.1,hasSign_sound h hr.1.1.2,hasSign_sound h hr.1.2,hasSign_sound h hr.2⟩

theorem quadMetricReady_sound (F : Frame) {tb : List SFact} {a b c d : ℕ} {xs : InteriorLabels}
    (h : AllHold (SFact.Holds F.cloud) tb) (hr : quadMetricReady tb (a,b,c,d) xs = true) :
    (xs.quadCost : ℝ) ≤ sarea (F.cloud a) (F.cloud b) (F.cloud c) + sarea (F.cloud a) (F.cloud c) (F.cloud d) := by
  simp only [quadMetricReady, Bool.and_eq_true, List.all_eq_true] at hr
  have hc := quadConvexCheck_sound h hr.1.1
  have inside (i : ℕ) (hi : i ∈ xs.list) := quadContainsCheck_sound h (hr.2 i hi)
  cases xs with
  | none =>
    have hbd := hc.2.2.1
    change 0 < sarea (F.cloud c) (F.cloud d) (F.cloud a) at hbd
    rw [sarea_cycle (F.cloud a) (F.cloud c) (F.cloud d)] at hbd
    norm_num [InteriorLabels.quadCost]
    exact add_nonneg hc.1.le hbd.le
  | one i =>
    have fl := sub_floor F (![a,b,c,d,i] : Fin 5 → ℕ) (by decide)
      (by simpa [List.ofFn_succ, InteriorLabels.list] using hr.1.2)
    have ff : τ ≤ minTriangleArea ![F.cloud a,F.cloud b,F.cloud c,F.cloud d,F.cloud i] := by
      have e : F.cloud ∘ (![a,b,c,d,i] : Fin 5 → ℕ) =
          (![F.cloud a,F.cloud b,F.cloud c,F.cloud d,F.cloud i] : Fin 5 → Point) := by
        funext k
        fin_cases k <;> rfl
      rwa [e] at fl
    have q := ThresholdCosts.quad_one (inside i (by simp [InteriorLabels.list])) ff
    norm_num [InteriorLabels.quadCost, quadArea] at q ⊢
    linarith only [q]
  | two i j =>
    have fl := sub_floor F (![a,b,c,d,i,j] : Fin 6 → ℕ) (by decide)
      (by simpa [List.ofFn_succ, InteriorLabels.list] using hr.1.2)
    have ff : τ ≤ minTriangleArea ![F.cloud a,F.cloud b,F.cloud c,F.cloud d,F.cloud i,F.cloud j] := by
      have e : F.cloud ∘ (![a,b,c,d,i,j] : Fin 6 → ℕ) =
          (![F.cloud a,F.cloud b,F.cloud c,F.cloud d,F.cloud i,F.cloud j] : Fin 6 → Point) := by
        funext k
        fin_cases k <;> rfl
      rwa [e] at fl
    have q := ThresholdCosts.quad_two hc (inside i (by simp [InteriorLabels.list]))
      (inside j (by simp [InteriorLabels.list])) ff
    norm_num [InteriorLabels.quadCost, quadArea] at q ⊢
    linarith only [q]
  | three i j k =>
    have fl := sub_floor F (![a,b,c,d,i,j,k] : Fin 7 → ℕ) (by decide)
      (by simpa [List.ofFn_succ, InteriorLabels.list] using hr.1.2)
    have ff : τ ≤ minTriangleArea ![F.cloud a,F.cloud b,F.cloud c,F.cloud d,F.cloud i,F.cloud j,F.cloud k] := by
      have e : F.cloud ∘ (![a,b,c,d,i,j,k] : Fin 7 → ℕ) =
          (![F.cloud a,F.cloud b,F.cloud c,F.cloud d,F.cloud i,F.cloud j,F.cloud k] : Fin 7 → Point) := by
        funext l
        fin_cases l <;> rfl
      rwa [e] at fl
    have q := ThresholdCosts.quad_three hc (inside i (by simp [InteriorLabels.list]))
      (inside j (by simp [InteriorLabels.list])) (inside k (by simp [InteriorLabels.list]))
      (by intro l; fin_cases l <;> exact F.cloud_square _) ff
    norm_num [InteriorLabels.quadCost, quadArea] at q ⊢
    linarith only [q]

end Heilbronn.Ten.AdjacentCorners.OneThreeThree
