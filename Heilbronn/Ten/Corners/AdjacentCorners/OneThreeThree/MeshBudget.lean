module

public import Heilbronn.Ten.Corners.AdjacentCorners.OneThreeThree.SignGeometry
public import Heilbronn.Nine.Corners.CornerFamilies.Stars

/-!
# The seven-face area budget, including the center-face bound
-/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.AdjacentCorners.OneThreeThree

open Cover SignTrace Nine.CornerFamilies

local notation "σ" => ((93 : ℝ) / 1000)

def meshWords (a b c x y z : ℕ) : List Bracket :=
  [(a, b, z), (b, c, x), (c, a, y), (a, z, y), (b, x, z), (c, y, x), (z, x, y),
   (a, z, x), (b, x, y), (c, y, z), (a, x, y), (b, y, z), (c, z, x)]

def meshFacts (a b c x y z : ℕ) : List SFact :=
  (meshWords a b c x y z).map (fun t => t.fact true)

theorem meshFacts_sound {P : ℕ → Point} {a b c x y z : ℕ}
    (ho : 0 < Bracket.eval P (a,b,c)) (hm : MeshLabelled (P a) (P b) (P c) (P x) (P y) (P z)) :
    AllHold (SFact.Holds P) (meshFacts a b c x y z) := by
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈,h₉,h₁₀,h₁₁,h₁₂,h₁₃⟩ := mesh_ccw ho hm
  intro f hf
  change f ∈ (meshWords a b c x y z).map (fun t => t.fact true) at hf
  obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hf
  have h : 0 < t.eval P := by
    simp only [meshWords, List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈,h₉,h₁₀,h₁₁,h₁₂,h₁₃]
  exact t.fact_intro true h

structure MeshBudget (A B C X Y Z : Point) : Prop where
  connectors : (2427 / 500 : ℝ) * σ ≤ sarea A Z Y + sarea B X Z + sarea C Y X
  earAB : (3927 / 500 : ℝ) * σ ≤ sarea A B C - sarea A B Z
  earBC : (3927 / 500 : ℝ) * σ ≤ sarea A B C - sarea B C X
  earCA : (3927 / 500 : ℝ) * σ ≤ sarea A B C - sarea C A Y
  center : sarea Z X Y < (8 / 5) * σ

private theorem center_scalar {x y z a b c k uA uB uC vA vB vC : ℝ}
    (hx : σ ≤ x) (hy : σ ≤ y) (hz : σ ≤ z)
    (ha : σ ≤ a) (hb : σ ≤ b) (hc : σ ≤ c) (hk : σ ≤ k)
    (huA : σ ≤ uA) (huB : σ ≤ uB) (huC : σ ≤ uC) (hvA : σ ≤ vA) (hvB : σ ≤ vB) (hvC : σ ≤ vC)
    (e₁ : a = uA + vA - k) (e₂ : b = uB + vB - k) (e₃ : c = uC + vC - k)
    (p₁ : x * k = a * b - uA * vB) (p₂ : y * k = b * c - uB * vC)
    (p₃ : z * k = c * a - uC * vA) (cap : x + y + z + a + b + c + k ≤ 1) :
    k < (8 / 5) * σ := by
  have d₁ := mul_nonneg (sub_nonneg.mpr huA) (sub_nonneg.mpr hvB)
  have d₂ := mul_nonneg (sub_nonneg.mpr huB) (sub_nonneg.mpr hvC)
  have d₃ := mul_nonneg (sub_nonneg.mpr huC) (sub_nonneg.mpr hvA)
  have f₁ := mul_le_mul_of_nonneg_right hx (by linarith only [hk])
  have f₂ := mul_le_mul_of_nonneg_right hy (by linarith only [hk])
  have f₃ := mul_le_mul_of_nonneg_right hz (by linarith only [hk])
  have prods : σ * (a + b + c) + 6 * σ * k - 3 * σ ^ 2 ≤ a * b + b * c + c * a := by
    linarith only [d₁, d₂, d₃, f₁, f₂, f₃, e₁, e₂, e₃, p₁, p₂, p₃]
  have sq : 3 * (a * b + b * c + c * a) ≤ (a + b + c) ^ 2 := by
    linarith only [sq_nonneg (a - b), sq_nonneg (b - c), sq_nonneg (c - a)]
  by_contra! h
  let q := 1 - (3 + 8 / 5) * σ
  have lim : a + b + c ≤ q := by unfold q; linarith only [h, hx, hy, hz, cap]
  have cmp := mul_nonneg (sub_nonneg.mpr lim)
    (show 0 ≤ q + (a + b + c) - 3 * σ by unfold q; linarith only [ha, hb, hc])
  unfold q at cmp
  linarith only [prods, sq, cmp, h]

theorem mesh_budget (F : Frame) (a b c x y z : ℕ)
    (h : AllHold (SFact.Holds F.cloud) (meshFacts a b c x y z)) :
    MeshBudget (F.cloud a) (F.cloud b) (F.cloud c) (F.cloud x) (F.cloud y) (F.cloud z) := by
  let A := F.cloud a
  let B := F.cloud b
  let C := F.cloud c
  let X := F.cloud x
  let Y := F.cloud y
  let Z := F.cloud z
  have f (t : Bracket) (ht : t ∈ meshWords a b c x y z) : σ ≤ t.eval F.cloud :=
    F.cloud_clearance _ _ _ (t.fact_sound true (h _ (List.mem_map.mpr ⟨t, ht, rfl⟩)))
  have h1 : σ ≤ sarea A B Z := f (a,b,z) (by simp [meshWords])
  have h2 : σ ≤ sarea B C X := f (b,c,x) (by simp [meshWords])
  have h3 : σ ≤ sarea C A Y := f (c,a,y) (by simp [meshWords])
  have h4 : σ ≤ sarea A Z Y := f (a,z,y) (by simp [meshWords])
  have h5 : σ ≤ sarea B X Z := f (b,x,z) (by simp [meshWords])
  have h6 : σ ≤ sarea C Y X := f (c,y,x) (by simp [meshWords])
  have h7 : σ ≤ sarea Z X Y := f (z,x,y) (by simp [meshWords])
  have h8 : σ ≤ sarea A Z X := f (a,z,x) (by simp [meshWords])
  have h9 : σ ≤ sarea B X Y := f (b,x,y) (by simp [meshWords])
  have h10 : σ ≤ sarea C Y Z := f (c,y,z) (by simp [meshWords])
  have h11 : σ ≤ sarea A X Y := f (a,x,y) (by simp [meshWords])
  have h12 : σ ≤ sarea B Y Z := f (b,y,z) (by simp [meshWords])
  have h13 : σ ≤ sarea C Z X := f (c,z,x) (by simp [meshWords])
  have full : sarea A B C = sarea A B Z + sarea B C X + sarea C A Y +
      sarea A Z Y + sarea B X Z + sarea C Y X + sarea Z X Y := by unfold sarea; ring
  have outer_pos : 0 < sarea A B C := by linarith only [full, h1, h2, h3, h4, h5, h6, h7]
  have cap : sarea A B C ≤ 1 := by
    have h := triangleArea_le_half_of_mem_unitSquare A B C (F.cloud_square a) (F.cloud_square b) (F.cloud_square c)
    rw [triangleArea_eq, abs_of_pos outer_pos] at h
    linarith only [h]
  obtain ⟨e₁,e₂,e₃⟩ := mesh_connector_identities A B C X Y Z
  obtain ⟨p₁,p₂,p₃⟩ := mesh_plucker_identities A B C X Y Z
  have cc := mesh_ineq (by norm_num : 0 < σ) h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13
    e₁ e₂ e₃ p₁ p₂ p₃
  have root : (559 / 250 : ℝ) < Real.sqrt 5 := (Real.lt_sqrt (by norm_num)).2 (by norm_num)
  have ccl : (2427 / 500 : ℝ) * σ ≤ sarea A Z Y + sarea B X Z + sarea C Y X := by linarith only [cc, root]
  exact ⟨ccl, by linarith only [full, ccl, h2, h3, h7], by linarith only [full, ccl, h1, h3, h7],
    by linarith only [full, ccl, h1, h2, h7],
    center_scalar h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 e₁ e₂ e₃ p₁ p₂ p₃
      (by linarith only [full, cap])⟩

end Heilbronn.Ten.AdjacentCorners.OneThreeThree
