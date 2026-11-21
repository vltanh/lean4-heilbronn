module

public import Heilbronn.Ten.SevenBoundary.SameUpperCap.Heights
public import Heilbronn.Ten.Hulls.QuadrilateralThree.Geometry
public import Heilbronn.Nine.EightBoundary.Basic
public import Heilbronn.Nine.SixBoundary.SixBCommon

/-! Convexity after inserting the outer cap point, and the five radial cases. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SevenBoundary.SameUpperCap

open Heilbronn.Nine.RadialCatalogue (InPolygon radial_down)

set_option maxHeartbeats 600000

private theorem virtual_convex {a h b c d e f : ℝ} (ha : SevenAnchors a h b c d e f) :
    ∀ i j k : Fin 8, i ≤ j → j ≤ k → 0 ≤ sarea (capHull a h b c d e f (0,1) i)
      (capHull a h b c d e f (0,1) j) (capHull a h b c d e f (0,1) k) := by
  obtain ⟨⟨ha, hah, hh, hb, hbc, hc, hd, hde, he, hbf, hfc⟩, -, -⟩ := ha
  have hf : 0 < f := hb.trans_le hbf
  have hf₁ : f < 1 := hfc.trans_lt hc
  intro i j k hij hjk
  rcases hij.eq_or_lt with rfl | hij
  · rw [sarea_self₁₂]
  rcases hjk.eq_or_lt with rfl | hjk
  · rw [sarea_self₂₃]
  let V := fun g => Heilbronn.Nine.EightBoundary.octagon a b c d e f g h
  have eq : V 0 = capHull a h b c d e f (0,1) := by
    funext i
    by_cases hi : i = 6
    · subst i; rfl
    · simp only [capHull, ite_eq_right hi]; rfl
  rw [← eq]
  let kx (i : Fin 8) : ℝ := if i = 6 then 1 else 0
  have hex (g : ℝ) (i : Fin 8) : V g i = ((V 0 i).1 + g * kx i, (V 0 i).2) := by
    fin_cases i <;> simp [V, Heilbronn.Nine.EightBoundary.octagon, kx]
  let d₀ := sarea (V 0 i) (V 0 j) (V 0 k)
  let slope := (kx j - kx i) * ((V 0 k).2 - (V 0 i).2) - ((V 0 j).2 - (V 0 i).2) * (kx k - kx i)
  have hlinear (g : ℝ) : sarea (V g i) (V g j) (V g k) = d₀ + g*slope := by
    rw [hex g i, hex g j, hex g k]
    unfold d₀ slope sarea
    ring
  change 0 ≤ d₀
  by_contra! hd₀
  have hden : 0 < |slope| + 1 := by positivity
  let g := min (f/2) (-d₀ / (2*(|slope|+1)))
  have hg : 0 < g := lt_min (by positivity) (div_pos (neg_pos.mpr hd₀) (by positivity))
  have hgf : g < f := (min_le_left _ _).trans_lt (by linarith only [hf])
  have ht := (Heilbronn.Nine.EightBoundary.octagon_convex
    ⟨ha, hah, hh, hb, hbc, hc, hd, hde, he, hg, hgf, hf₁⟩ i j k hij hjk)
  change 0 < sarea (V g i) (V g j) (V g k) at ht
  rw [hlinear] at ht
  have hg' : g * (2*(|slope|+1)) ≤ -d₀ :=
    (le_div_iff₀ (by positivity : 0 < 2*(|slope|+1))).1 (min_le_right _ _)
  have hh' := mul_le_mul_of_nonneg_left (le_abs_self slope) hg.le
  nlinarith only [ht, hg', hh', hg, hd₀]

/-- Inserting the outer point in the corner cap gives a strictly convex octagon. -/
theorem hull_convex {a h b c d e f : ℝ} {G X : Point} (hA : SevenAnchors a h b c d e f)
    (hG : InTriangle G (0,h) (f,1) (0,1))
    (hmin : 93 / 2000 ≤ minTriangleArea (capNine a h b c d e f G X)) :
    IsConvexPolygon (capHull a h b c d e f G) := by
  let V := capHull a h b c d e f G
  let U := capHull a h b c d e f (0,1)
  have hsame (i : Fin 8) (hi : i ≠ 6) : V i = U i := by
    simp only [V, U, capHull, ite_eq_right hi]
  have hin : InTriangle (V 6) (U 5) (U 6) (U 7) := ⟨hG.2.1, hG.2.2, hG.1⟩
  have hweak := virtual_convex hA
  have hpos := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 93 / 2000) hmin
  intro i j k hij hjk
  have hne := sarea_ne_zero_of_min_pos hpos i.castSucc j.castSucc k.castSucc
    (Fin.castSucc_injective _ |>.ne hij.ne) (Fin.castSucc_injective _ |>.ne hjk.ne)
    (Fin.castSucc_injective _ |>.ne (hij.trans hjk).ne)
  simp only [capNine_castSucc] at hne
  change 0 < sarea (V i) (V j) (V k)
  apply lt_of_le_of_ne _ hne.symm
  change 0 ≤ sarea (V i) (V j) (V k)
  by_cases hk : k = 6
  · subst k
    have hj₀ : j ≤ 5 := by omega
    rw [hsame i (hij.trans hjk).ne, hsame j hjk.ne]
    exact QuadrilateralThree.chord_nonneg hin (hweak i j 5 hij.le hj₀)
      (hweak i j 6 hij.le hjk.le) (hweak i j 7 hij.le (by omega))
  by_cases hj : j = 6
  · subst j
    have ek : k = 7 := by omega
    subst k
    have hi : i ≤ 5 := by omega
    rw [hsame i hij.ne, hsame 7 (by decide), sarea_cycle (U 7) (U i) (V 6)]
    have hside (j : Fin 8) (hij' : i ≤ j) : 0 ≤ sarea (U 7) (U i) (U j) := by
      rw [sarea_cycle (U j) (U 7) (U i), sarea_cycle (U i) (U j) (U 7)]
      exact hweak i j 7 hij' (by omega)
    exact QuadrilateralThree.chord_nonneg hin (hside 5 hi) (hside 6 hij.le) (hside 7 (by omega))
  have hi : i ≠ 6 := by intro hh; subst i; omega
  rw [hsame i hi, hsame j hj, hsame k hk]
  exact hweak i j k hij.le hjk.le

/-- The signs on `BGX, CGX, DGX, EGX` in the five possible radial cases. -/
def RadialSigns (V : Fin 8 → Point) (X : Point) (cut : Fin 5) : Prop :=
  ∀ i : Fin 4, if i.val < cut.val then
    sarea (V (Fin.succ (Fin.castLE (by decide : 4 ≤ 7) i))) (V 6) X < 0
  else 0 < sarea (V (Fin.succ (Fin.castLE (by decide : 4 ≤ 7) i))) (V 6) X

/-- The four radial signs have one transition. -/
theorem exists_radial_cut {a h b c d e f : ℝ} {G X : Point}
    (hV : IsConvexPolygon (capHull a h b c d e f G)) (hX : InTriangle X (f,1) G (0,h))
    (hmin : 93 / 2000 ≤ minTriangleArea (capNine a h b c d e f G X)) :
    ∃ cut, RadialSigns (capHull a h b c d e f G) X cut := by
  let V := capHull a h b c d e f G
  let idx : Fin 4 → Fin 8 := fun i => Fin.succ (Fin.castLE (by decide : 4 ≤ 7) i)
  let off : Fin 4 → Fin 8 := fun i => Fin.ofNat 8 (i.val + 3)
  let det : Fin 4 → ℝ := fun i => sarea (V (idx i)) (V 6) X
  have hx : InPolygon V X := by
    have hi : Heilbronn.Nine.SixBoundary.InPolygon V X :=
      Heilbronn.Nine.SixRadial.inPolygon_of_inTriangle (V := V) hV
        (by decide : (5 : Fin 8) < 6) (by decide : (6 : Fin 8) < 7) hX
    intro i
    rw [finRotate_apply]
    exact hi i
  have hidx (i : Fin 4) : (6 : Fin 8) + off i = idx i := by fin_cases i <;> decide
  have hp (i : Fin 4) : 0 < (off i).val := by fin_cases i <;> decide
  have hord (i j : Fin 4) (hij : i < j) : (off i).val < (off j).val := by
    fin_cases i <;> fin_cases j <;> first | decide | contradiction
  have hneg (i j : Fin 4) (hij : i < j) (hj : det j < 0) : det i < 0 := by
    have hsg : 0 < sarea X (V 6) (V (6 + off j)) := by rw [hidx, sarea_swap₁₃]; exact neg_pos.mpr hj
    have he := radial_down (by decide : 3 ≤ 8) hV hx 6 (off i) (off j) (hp i) (hord i j hij) hsg
    rw [hidx, sarea_swap₁₃, neg_pos] at he
    exact he
  have hn (i : Fin 4) : det i ≠ 0 := by
    have hp := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 93 / 2000) hmin
    have h := sarea_ne_zero_of_min_pos hp (idx i).castSucc 6 8
      (by fin_cases i <;> decide) (by decide) (by fin_cases i <;> decide)
    fin_cases i <;> exact h
  classical
  let side : Fin 4 → Prop := fun i => det i < 0
  have feasible : ∀ (b0 b1 b2 b3 : Bool),
      let B : Fin 4 → Bool := ![b0,b1,b2,b3]
      (∀ i j, i < j → B j = true → B i = true) →
      ∃ k : Fin 5, ∀ i : Fin 4, B i = decide (i.val < k.val) := by decide +kernel
  let B : Fin 4 → Bool := fun i => decide (side i)
  have hB : ![B 0,B 1,B 2,B 3] = B := by funext i; fin_cases i <;> rfl
  obtain ⟨cut, hcut⟩ := feasible (B 0) (B 1) (B 2) (B 3) (by
    rw [hB]
    intro i j hij hj
    have hn' : side j := of_decide_eq_true hj
    exact decide_eq_true (hneg i j hij hn'))
  rw [hB] at hcut
  refine ⟨cut, ?_⟩
  intro i
  change if i.val < cut.val then side i else 0 < det i
  have eq := hcut i
  by_cases hi : i.val < cut.val
  · rw [ite_eq_left hi]
    exact of_decide_eq_true (eq.trans (decide_eq_true hi))
  · rw [ite_eq_right hi]
    have eh : ¬ side i := by
      intro hp
      rw [show B i = true from decide_eq_true hp, decide_eq_false_iff_not.mpr hi] at eq
      contradiction
    exact lt_of_le_of_ne (le_of_not_gt eh) (hn i).symm

end Heilbronn.Ten.SevenBoundary.SameUpperCap
