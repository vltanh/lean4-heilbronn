module

public import Heilbronn.Ten.Hulls.QuadrilateralThree.Placement

/-! Affine diagonal normalization and the finite sector catalogue. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.QuadrilateralThree

open Heilbronn.Nine.QuadrilateralHull (ConvexQuad InQuad quadArea)

/-- Axis-aligned diagonal coordinates before any choice of sector representative. -/
def rawConfig (a b : ℝ) (X : Fin 3 → Point) : Fin 7 → Point :=
  Fin.append ![(-a, 0), (0, -b), (1 - a, 0), (0, 1 - b)] X

/-- A convex quadrilateral in diagonal coordinates with its three interior points. -/
structure RawPlacement (a b : ℝ) (X : Fin 3 → Point) (t : Threshold := .affine) : Prop where
  clearance : Clearance (rawConfig a b X) t
  a_pos : 0 < a
  a_lt_one : a < 1
  b_pos : 0 < b
  b_lt_one : b < 1
  inside : ∀ i, InQuad (X i) (-a, 0) (0, -b) (1 - a, 0) (0, 1 - b)
  distributed : t = .square → DistributedTriples (rawConfig a b X)

/-- Scale the diagonals of an arbitrary quadrilateral while keeping normalized clearance. -/
theorem exists_rawPlacement_at (t : Threshold) {A B C D P Q R : Point} (hq : ConvexQuad A B C D)
    (hP : InQuad P A B C D) (hQ : InQuad Q A B C D) (hR : InQuad R A B C D)
    (hmin : t.real * quadArea A B C D ≤ minTriangleArea ![A, B, C, D, P, Q, R])
    (hdist : t = .square → DistributedTriples ![A, B, C, D, P, Q, R]) :
    ∃ (a b : ℝ) (X : Fin 3 → Point), RawPlacement a b X t := by
  let W := 2 * quadArea A B C D
  let F := QuadrilateralSpread.diagonalMap A B C D
  have hW : 0 < W := mul_pos (by norm_num) hq.quadArea_pos
  have hF (U V Z : Point) : sarea (F U) (F V) (F Z) = sarea U V Z / W :=
    QuadrilateralSpread.diagonalMap_sarea hq U V Z
  let a := sarea B D A / W
  let b := -sarea A C B / W
  let c := -sarea B D C / W
  let d := sarea A C D / W
  have hA : F A = (-a, 0) := by
    simp [F, QuadrilateralSpread.diagonalMap, W, a, neg_div, sarea_self₁₃]
  have hB : F B = (0, -b) := by
    simp [F, QuadrilateralSpread.diagonalMap, W, b, neg_div, sarea_self₁₃]
  have hC : F C = (c, 0) := by simp [F, QuadrilateralSpread.diagonalMap, W, c, sarea_self₂₃]
  have hD : F D = (0, d) := by simp [F, QuadrilateralSpread.diagonalMap, W, d, sarea_self₂₃]
  have ha : 0 < a := div_pos (by simpa only [sarea_cycle B D A, sarea_cycle D A B] using hq.2.2.2) hW
  have hb : 0 < b := div_pos (by rw [sarea_swap₂₃]; simpa only [neg_neg] using hq.1) hW
  have hc : 0 < c := div_pos (by rw [sarea_swap₂₃]; simpa only [neg_neg] using hq.2.1) hW
  have hd : 0 < d := div_pos (by simpa only [sarea_cycle A C D] using hq.2.2.1) hW
  have hac : a + c = 1 := by
    dsimp [a, c]
    rw [← add_div, div_eq_iff hW.ne']
    dsimp [W, quadArea, sarea]
    ring
  have hbd : b + d = 1 := by
    dsimp [b, d]
    rw [← add_div, div_eq_iff hW.ne']
    dsimp [W, quadArea, sarea]
    ring
  have hC' : F C = (1 - a, 0) := by rw [hC, show c = 1 - a by linarith only [hac]]
  have hD' : F D = (0, 1 - b) := by rw [hD, show d = 1 - b by linarith only [hbd]]
  let X : Fin 3 → Point := ![F P, F Q, F R]
  let V : Fin 7 → Point := ![A, B, C, D, P, Q, R]
  have hv (i : Fin 7) : rawConfig a b X i = F (V i) := by
    fin_cases i
    exacts [hA.symm, hB.symm, hC'.symm, hD'.symm, rfl, rfl, rfl]
  refine ⟨a, b, X, ?_, ha, by linarith only [hac, hc], hb, by linarith only [hbd, hd], ?_, ?_⟩
  · apply (le_minTriangleArea_iff (by decide) _ _).2
    intro i j k hij hjk hik
    rw [hv, hv, hv, triangleArea_eq, hF, abs_div, abs_of_pos hW]
    have harea := two_le_abs (area_of_le_min hmin i j k hij hjk hik)
    change 2 * (t.real * quadArea A B C D) ≤ |sarea (V i) (V j) (V k)| at harea
    have hle := (le_div_iff₀ hW).2 (show t.real * W ≤ |sarea (V i) (V j) (V k)| from by
      simpa only [W] using (show t.real * (2 * quadArea A B C D) ≤ _ by linarith only [harea]))
    change t.half ≤ _
    rw [t.half_eq]
    linarith only [hle]
  · intro i
    have hi : InQuad (![P, Q, R] i) A B C D := by fin_cases i; exacts [hP, hQ, hR]
    have he : X i = F (![P, Q, R] i) := by fin_cases i <;> rfl
    rw [he, ← hA, ← hB, ← hC', ← hD']
    exact ⟨by rw [hF]; exact div_pos hi.1 hW,
      by rw [hF]; exact div_pos hi.2.1 hW,
      by rw [hF]; exact div_pos hi.2.2.1 hW,
      by rw [hF]; exact div_pos hi.2.2.2 hW⟩

  · intro ht
    have he : rawConfig a b X = F ∘ V := funext hv
    rw [he]
    exact (hdist ht).map F (div_ne_zero one_ne_zero hW.ne') (fun U V Z => by
      rw [hF]
      ring)

/-- Scale the diagonals at the affine clearance. -/
theorem exists_rawPlacement {A B C D P Q R : Point} (hq : ConvexQuad A B C D)
    (hP : InQuad P A B C D) (hQ : InQuad Q A B C D) (hR : InQuad R A B C D)
    (hmin : (93 / 1000 : ℝ) * quadArea A B C D ≤ minTriangleArea ![A,B,C,D,P,Q,R]) :
    ∃ (a b : ℝ) (X : Fin 3 → Point), RawPlacement a b X :=
  exists_rawPlacement_at .affine hq hP hQ hR hmin (by intro ht; cases ht)

/-- No interior point in the diagonal coordinates is on an axis. -/
theorem RawPlacement.coord_ne {a b : ℝ} {X : Fin 3 → Point} {t : Threshold} (h : RawPlacement a b X t) (i : Fin 3) :
    (X i).1 ≠ 0 ∧ (X i).2 ≠ 0 := by
  let j := Fin.natAdd 4 i
  have hj : rawConfig a b X j = X i := Fin.append_right _ _ _
  have neq (k : Fin 7) (hk : k.val < 4) : j ≠ k := by
    intro e
    have := congrArg Fin.val e
    simp [j, Fin.val_natAdd] at this
    omega
  have hbd := clearance_ne h.clearance 1 3 j (by decide) (neq 3 (by decide)).symm (neq 1 (by decide)).symm
  have hac := clearance_ne h.clearance 0 2 j (by decide) (neq 2 (by decide)).symm (neq 0 (by decide)).symm
  rw [hj] at hbd hac
  change sarea (0, -b) (0, 1 - b) (X i) ≠ 0 at hbd
  change sarea (-a, 0) (1 - a, 0) (X i) ≠ 0 at hac
  rw [show sarea (0, -b) (0, 1 - b) (X i) = -(X i).1 by unfold sarea; ring] at hbd
  rw [show sarea (-a, 0) (1 - a, 0) (X i) = (X i).2 by unfold sarea; ring] at hac
  exact ⟨by simpa only [neg_ne_zero] using hbd, hac⟩

def quarterTurn (P : Point) : Point := (-P.2, P.1)

def reflection (P : Point) : Point := (-P.1, P.2)

private theorem area_quarterTurn (a b c : Point) :
    sarea (quarterTurn a) (quarterTurn b) (quarterTurn c) = sarea a b c := by
  unfold quarterTurn sarea
  ring

private theorem area_reflection (a b c : Point) :
    sarea (reflection a) (reflection b) (reflection c) = -sarea a b c := by
  unfold reflection sarea
  ring

/-- A quarter turn permutes the hull cyclically and exchanges the offsets. -/
theorem RawPlacement.rotate {a b : ℝ} {X : Fin 3 → Point} {t : Threshold}
    (h : RawPlacement a b X t) : RawPlacement (1-b) a (quarterTurn ∘ X) t := by
  let sel : Fin 7 → Fin 7 := ![3,0,1,2,4,5,6]
  have he : rawConfig (1-b) a (quarterTurn ∘ X) = quarterTurn ∘ (rawConfig a b X ∘ sel) := by
    funext i
    fin_cases i
    · rfl
    · change (0, -a) = (-0, -a); simp
    · change (1 - (1 - b), 0) = (-(-b), 0); simp
    · change (0, 1 - a) = (-0, 1 - a); simp
    all_goals rfl
  have hsel : Function.Injective sel := by decide
  refine ⟨?_,sub_pos.mpr h.b_lt_one,by linarith only [h.b_pos],h.a_pos,h.a_lt_one,?_,?_⟩
  · have hm : Clearance (affineMap 0 (-1) 1 0 0 0 ∘ rawConfig a b X) t := by
      unfold Clearance
      rw [minTriangleArea_affineMap]
      norm_num
      exact h.clearance
    apply min_sub hm _ sel (by decide) hsel
    intro i
    have hlin (P : Point) : affineMap 0 (-1) 1 0 0 0 P = quarterTurn P := by simp [affineMap, quarterTurn]
    rw [he]
    exact (hlin _).symm
  · intro i
    have hA : quarterTurn (0, 1 - b) = (-(1 - b), 0) := rfl
    have hB : quarterTurn (-a, 0) = (0, -a) := by simp [quarterTurn]
    have hC : quarterTurn (0, -b) = (1 - (1 - b), 0) := by simp [quarterTurn]
    have hD : quarterTurn (1 - a, 0) = (0, 1 - a) := by simp [quarterTurn]
    change InQuad (quarterTurn (X i)) _ _ _ _
    rw [← hA, ← hB, ← hC, ← hD]
    unfold InQuad
    simp only [area_quarterTurn]
    exact ⟨(h.inside i).2.2.2, (h.inside i).1, (h.inside i).2.1, (h.inside i).2.2.1⟩

  · intro ht
    rw [he]
    exact ((h.distributed ht).comp sel hsel).map quarterTurn one_ne_zero (fun A B C => by
      simpa only [one_mul] using area_quarterTurn A B C)

/-- Reflection exchanges the left and right offsets and reverses the cyclic order. -/
theorem RawPlacement.reflect {a b : ℝ} {X : Fin 3 → Point} {t : Threshold}
    (h : RawPlacement a b X t) : RawPlacement (1-a) b (reflection ∘ X) t := by
  let sel : Fin 7 → Fin 7 := ![2,1,0,3,4,5,6]
  have he : rawConfig (1-a) b (reflection ∘ X) = reflection ∘ (rawConfig a b X ∘ sel) := by
    funext i
    fin_cases i
    · rfl
    · change (0, -b) = (-0, -b); simp
    · change (1 - (1 - a), 0) = (-(-a), 0); simp
    · change (0, 1 - b) = (-0, 1 - b); simp
    all_goals rfl
  have hsel : Function.Injective sel := by decide
  refine ⟨?_,sub_pos.mpr h.a_lt_one,by linarith only [h.a_pos],h.b_pos,h.b_lt_one,?_,?_⟩
  · have hm : Clearance (affineMap (-1) 0 0 1 0 0 ∘ rawConfig a b X) t := by
      unfold Clearance
      rw [minTriangleArea_affineMap]
      norm_num
      exact h.clearance
    apply min_sub hm _ sel (by decide) hsel
    intro i
    have hlin (P : Point) : affineMap (-1) 0 0 1 0 0 P = reflection P := by simp [affineMap, reflection]
    rw [he]
    exact (hlin _).symm
  · intro i
    have hA : reflection (1 - a, 0) = (-(1 - a), 0) := rfl
    have hB : reflection (0, -b) = (0, -b) := by simp [reflection]
    have hC : reflection (-a, 0) = (1 - (1 - a), 0) := by simp [reflection]
    have hD : reflection (0, 1 - b) = (0, 1 - b) := by simp [reflection]
    change InQuad (reflection (X i)) _ _ _ _
    rw [← hA, ← hB, ← hC, ← hD]
    unfold InQuad
    simp only [area_reflection, neg_pos]
    exact ⟨by rw [sarea_swap₁₂]; simpa using (h.inside i).2.1,
      by rw [sarea_swap₁₂]; simpa using (h.inside i).1,
      by rw [sarea_swap₁₂]; simpa using (h.inside i).2.2.2,
      by rw [sarea_swap₁₂]; simpa using (h.inside i).2.2.1⟩

  · intro ht
    rw [he]
    exact ((h.distributed ht).comp sel hsel).map reflection (by norm_num : (-1 : ℝ) ≠ 0)
      (fun A B C => by simpa only [neg_one_mul] using area_reflection A B C)

/-- A permutation of the three inner points keeps the raw placement. -/
theorem RawPlacement.perm {a b : ℝ} {X : Fin 3 → Point} {t : Threshold} (h : RawPlacement a b X t)
    (σ : Equiv.Perm (Fin 3)) : RawPlacement a b (X ∘ σ) t := by
  let f : Fin 4 → Fin 7 := Fin.castLE (by decide)
  let g : Fin 3 → Fin 7 := Fin.natAdd 4 ∘ σ
  have hf : Function.Injective f := Fin.castLE_injective _
  have hg : Function.Injective g := (Fin.natAdd_injective 3 4).comp σ.injective
  have hsep (i : Fin 4) (j : Fin 3) : f i ≠ g j := by
    intro e
    have := congrArg Fin.val e
    simp [f, g, Fin.val_natAdd] at this
    omega
  have he : rawConfig a b (X ∘ σ) = rawConfig a b X ∘ Fin.append f g := by
    funext i
    refine Fin.addCases (m := 4) (n := 3) (fun j => ?_) (fun j => ?_) i
    · fin_cases j <;> rfl
    · simp [f,g,rawConfig]
  have hg' := Fin.append_injective_iff.mpr ⟨hf,hg,hsep⟩
  refine ⟨?_, h.a_pos, h.a_lt_one, h.b_pos, h.b_lt_one, (fun i => h.inside (σ i)), ?_⟩
  · exact min_sub h.clearance _ (Fin.append f g) (by decide) hg' (fun i => congrFun he i)
  · intro ht
    rw [he]
    exact (h.distributed ht).comp _ hg'

end Heilbronn.Ten.QuadrilateralThree
