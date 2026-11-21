module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.ActualPoints

/-! Projected displacements along the line through the two upper points. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide

inductive Axis | x | y
  deriving DecidableEq

def Axis.coordinate : Axis → Point → ℝ
  | .x => Prod.fst
  | .y => Prod.snd

def Axis.other : Axis → Axis
  | .x => .y
  | .y => .x

def Axis.delta (i : Axis) (Q R : Point) : ℝ := i.coordinate R-i.coordinate Q

def projectedGap (V : Fin 7 → Point) (u v : Fin 7) (i : Axis) (forward : Bool) (g : ℝ) : Prop :=
  let h₁ := max (i.coordinate (V u)) (i.coordinate (V (u+1)))
  let l₁ := min (i.coordinate (V u)) (i.coordinate (V (u+1)))
  let h₂ := max (i.coordinate (V v)) (i.coordinate (V (v+1)))
  let l₂ := min (i.coordinate (V v)) (i.coordinate (V (v+1)))
  if forward then h₁+g ≤ l₂ else h₂+g ≤ l₁

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "V" => hull a h b c e f X
local notation "Q" => X 1
local notation "R" => X 2

theorem Setting.hull_square (S : Setting a h b c e f X) (i : Fin 7) : V i ∈ unitSquare := by
  have h := S.domain.square_physical (hullLabel i)
  simpa only [pointAt_fin,hull,Function.comp_apply] using h

theorem Setting.crossing_parameters (S : Setting a h b c e f X) {u v : Fin 7} (hc : Crosses V Q R u v) :
    ∃ t₁ t₂ : ℝ, t₁ < 0 ∧ 1 < t₂ ∧
      Q + t₁ • (R-Q) ∈ segment ℝ (V u) (V (u+1)) ∧
      Q + t₂ • (R-Q) ∈ segment ℝ (V v) (V (v+1)) := by
  have he := crossing_end_signs hc.1
  have hQ : 0 < sarea (V u) (V (u+1)) Q := by
    simpa only [finRotate_apply] using S.upper_in_hull (Or.inl rfl) u
  have hR : 0 < sarea (V v) (V (v+1)) R := by
    simpa only [finRotate_apply] using S.upper_in_hull (Or.inr rfl) v
  apply EightBoundary.crossing_edge_parameters hQ hR
  · rw [sarea_cycle]
    exact hc.positive he.1
  · rw [sarea_cycle]
    exact hc.negative he.2.1
  · rw [sarea_cycle]
    exact hc.negative he.2.2.1
  · rw [sarea_cycle]
    exact hc.positive he.2.2.2

private theorem segment_between {A B T : Point} (i : Axis) {l h : ℝ}
    (hA : l ≤ i.coordinate A ∧ i.coordinate A ≤ h) (hB : l ≤ i.coordinate B ∧ i.coordinate B ≤ h)
    (hT : T ∈ segment ℝ A B) : l ≤ i.coordinate T ∧ i.coordinate T ≤ h := by
  obtain ⟨u,v,hu,hv,hs,rfl⟩ := hT
  have he : i.coordinate (u • A+v • B) = u*i.coordinate A+v*i.coordinate B := by cases i <;> rfl
  rw [he]
  have hlo := add_le_add (mul_le_mul_of_nonneg_left hA.1 hu) (mul_le_mul_of_nonneg_left hB.1 hv)
  have hhi := add_le_add (mul_le_mul_of_nonneg_left hA.2 hu) (mul_le_mul_of_nonneg_left hB.2 hv)
  have hl := congrArg (fun w : ℝ => w*l) hs
  have hh := congrArg (fun w : ℝ => w*h) hs
  exact ⟨by nlinarith only [hlo,hl],by nlinarith only [hhi,hh]⟩

private theorem between_zero_one {A B T : Point} (i : Axis)
    (hA : A ∈ unitSquare) (hB : B ∈ unitSquare) (hT : T ∈ segment ℝ A B) :
    0 ≤ i.coordinate T ∧ i.coordinate T ≤ 1 := by
  cases i
  · exact segment_between .x ⟨hA.1,hA.2.1⟩ ⟨hB.1,hB.2.1⟩ hT
  · exact segment_between .y ⟨hA.2.2.1,hA.2.2.2⟩ ⟨hB.2.2.1,hB.2.2.2⟩ hT

private theorem coordinate_between_endpoints {A B T : Point} (i : Axis)
    (hT : T ∈ segment ℝ A B) :
    min (i.coordinate A) (i.coordinate B) ≤ i.coordinate T ∧
      i.coordinate T ≤ max (i.coordinate A) (i.coordinate B) :=
  segment_between i ⟨min_le_left _ _,le_max_left _ _⟩ ⟨min_le_right _ _,le_max_right _ _⟩ hT

theorem Setting.axis_gap (S : Setting a h b c e f X) {u v : Fin 7} (hc : Crosses V Q R u v)
    (i : Axis) {forward : Bool} {g : ℝ} (hg : 0 ≤ g) (hproj : projectedGap V u v i forward g) :
    g*|i.other.delta Q R| ≤ if forward then i.delta Q R else -i.delta Q R := by
  obtain ⟨t₁,t₂,ht₁,ht₂,hU,hW⟩ := S.crossing_parameters hc
  let U := Q+t₁ • (R-Q)
  let W := Q+t₂ • (R-Q)
  have ht : 0 < t₂-t₁ := by linarith only [ht₁,ht₂]
  have hLine (k : Axis) : k.coordinate W-k.coordinate U = (t₂-t₁)*k.delta Q R := by
    cases k <;> simp only [Axis.coordinate,Axis.delta,U,W,Prod.fst_add,Prod.fst_sub,Prod.snd_add,Prod.snd_sub,
      Prod.smul_fst,Prod.smul_snd,smul_eq_mul] <;> ring
  have hU₀ := between_zero_one i.other (S.hull_square u) (S.hull_square (u+1)) hU
  have hW₀ := between_zero_one i.other (S.hull_square v) (S.hull_square (v+1)) hW
  have hOther : (t₂-t₁)*|i.other.delta Q R| ≤ 1 := by
    rw [← abs_of_nonneg ht.le,← abs_mul,← hLine]
    exact abs_le.mpr ⟨by linarith only [hU₀.2,hW₀.1],by linarith only [hU₀.1,hW₀.2]⟩
  have hU₁ := coordinate_between_endpoints i hU
  have hW₁ := coordinate_between_endpoints i hW
  have hG := mul_le_mul_of_nonneg_left hOther hg
  apply (mul_le_mul_iff_left₀ ht).mp
  cases forward
  · simp only [projectedGap,Bool.false_eq_true,ite_false] at hproj ⊢
    nlinarith only [hU₁.1,hW₁.2,hLine i,hproj,hG]
  · simp only [projectedGap,ite_true] at hproj ⊢
    nlinarith only [hU₁.2,hW₁.1,hLine i,hproj,hG]

end Heilbronn.Ten.SixBoundary.LowerUpperPairSide
