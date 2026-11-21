module

public import Heilbronn.Ten.SevenBoundary.SameUpperCap.Rows
public import Heilbronn.Ten.SevenBoundary.OppositeUpperCaps

/-! The exclusion of two free points in the same upper cap. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SevenBoundary.SameUpperCap

/-- The geometric reduction and the five checked sums exclude the two-point cap setting. -/
theorem Setting.excluded {a h b c d e f : ℝ} {G X : Point} (B : Setting a h b c d e f G X) : False := by
  have hV := hull_convex B.bounds.anchors B.G_cap B.clearance
  obtain ⟨cut, hcut⟩ := exists_radial_cut hV B.X_fgh B.clearance
  fin_cases cut
  · exact rowR1_geometry B hV hcut
  · exact rowR2_geometry B hV hcut
  · exact rowR3_geometry B hV hcut
  · exact rowR4_geometry B hV hcut
  · exact rowR5_geometry B hV hcut

/-- Two distinct free points cannot both lie in the upper left cap. -/
theorem left_pair_false {a h b c d e f : ℝ} {X Y Z : Point}
    (hA : SevenAnchors a h b c d e f)
    (hmin : 93 / 2000 ≤ minTriangleArea (sevenConfig a h b c d e f X Y Z))
    {i j : Fin 10} (hi : 7 ≤ i.val) (hj : 7 ≤ j.val) (hij : i ≠ j)
    (hiSq : InOpenSquare (sevenConfig a h b c d e f X Y Z i))
    (hjSq : InOpenSquare (sevenConfig a h b c d e f X Y Z j))
    (hiCap : InTriangle (sevenConfig a h b c d e f X Y Z i) (0,h) (f,1) (0,1))
    (hjCap : InTriangle (sevenConfig a h b c d e f X Y Z j) (0,h) (f,1) (0,1)) : False := by
  let P := sevenConfig a h b c d e f X Y Z
  have hB := boundaryBounds_of_min hA hmin
  obtain ⟨k,l,hkl,hfgh,hafg,heh,hcost,hK,hSUP⟩ := exists_left_cap_order hA hmin hi hj hij hiCap hjCap
  have hdata : 7 ≤ k.val ∧ 7 ≤ l.val ∧ k ≠ l ∧ InOpenSquare (P k) ∧ InOpenSquare (P l) ∧
      InTriangle (P k) (0,h) (f,1) (0,1) := by
    rcases hkl with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact ⟨hi,hj,hij,hiSq,hjSq,hiCap⟩
    · exact ⟨hj,hi,hij.symm,hjSq,hiSq,hjCap⟩
  obtain ⟨hk, hl, hne, hkSq, hlSq, hkCap⟩ := hdata
  have km (u : Fin 10) (hu : u.val < 7) : u ≠ k := fun e => by rw [e] at hu; omega
  have lm (u : Fin 10) (hu : u.val < 7) : u ≠ l := fun e => by rw [e] at hu; omega
  have hm : 93 / 2000 ≤ minTriangleArea (capNine a h b c d e f (P k) (P l)) := by
    apply min_sub hmin _ ![0,2,3,4,5,6,k,1,l] (by decide)
    · rw [← List.nodup_ofFn]
      simp [List.ofFn_succ, hne, km 0 (by decide), (km 1 (by decide)).symm, km 2 (by decide),
        km 3 (by decide), km 4 (by decide), km 5 (by decide), km 6 (by decide),
        lm 0 (by decide), lm 1 (by decide), lm 2 (by decide), lm 3 (by decide), lm 4 (by decide),
        lm 5 (by decide), lm 6 (by decide)]
    · intro u; fin_cases u <;> rfl
  have hsk := interiorBounds hB hmin k hk hkSq
  have hsl := interiorBounds hB hmin l hl hlSq
  exact (show Setting a h b c d e f (P k) (P l) from
    ⟨hB, hm, hkCap, hfgh, hafg, hkSq, hlSq, hsk.2.1.le, hsl.2.1.le, heh, hcost, hK, hSUP⟩).excluded

/-- The right upper cap is the reflection of the left upper cap. -/
theorem right_pair_false {a h b c d e f : ℝ} {X Y Z : Point}
    (hA : SevenAnchors a h b c d e f)
    (hmin : 93 / 2000 ≤ minTriangleArea (sevenConfig a h b c d e f X Y Z))
    {i j : Fin 10} (hi : 7 ≤ i.val) (hj : 7 ≤ j.val) (hij : i ≠ j)
    (hiSq : InOpenSquare (sevenConfig a h b c d e f X Y Z i))
    (hjSq : InOpenSquare (sevenConfig a h b c d e f X Y Z j))
    (hiCap : InTriangle (sevenConfig a h b c d e f X Y Z i) (f,1) (1,e) (1,1))
    (hjCap : InTriangle (sevenConfig a h b c d e f X Y Z j) (f,1) (1,e) (1,1)) : False := by
  let g : SquareSymmetry := ⟨false, true, false⟩
  let σ : Fin 10 → Fin 10 := ![4,5,3,2,0,1,6,7,8,9]
  have hinj : Function.Injective σ := by decide
  let τ : Equiv.Perm (Fin 10) := Equiv.ofBijective σ hinj.bijective_of_finite
  let Q := sevenConfig d e (1-c) (1-b) a h (1-f) (g.apply X) (g.apply Y) (g.apply Z)
  let P := sevenConfig a h b c d e f X Y Z
  have hQ : Q = g.apply ∘ (P ∘ τ) := by
    funext r
    fin_cases r <;> simp [Q, P, sevenConfig, g, τ, σ, SquareSymmetry.apply]
  have hA' : SevenAnchors d e (1-c) (1-b) a h (1-f) := by
    obtain ⟨⟨ha, hah, hh, hb, hbc, hc, hd, hde, he, hbf, hfc⟩, hae, hdh⟩ := hA
    unfold SevenAnchors Nine.SevenBoundary.SevenAnchors
    refine ⟨⟨hd, hde, he, ?_, ?_, ?_, ha, hah, hh, ?_, ?_⟩, hdh, hae⟩ <;> linarith
  have hmin' : 93 / 2000 ≤ minTriangleArea Q := by
    rwa [hQ, SquareSymmetry.minTriangleArea_comp, minTriangleArea_comp_perm]
  have reflect_free (i : Fin 10) (hi : 7 ≤ i.val) : Q i = g.apply (P i) := by
    rw [hQ]
    have hf : ∀ i : Fin 10, 7 ≤ i.val → σ i = i := by unfold σ; decide
    change g.apply (P (σ i)) = g.apply (P i)
    rw [hf i hi]
  have reflect_in {T : Point} (hP : InTriangle T (f,1) (1,e) (1,1)) :
      InTriangle (g.apply T) (0,e) (1-f,1) (0,1) := by
    obtain ⟨h₁,h₂,h₃⟩ := hP
    change InTriangle (1-T.1,T.2) (0,e) (1-f,1) (0,1)
    unfold InTriangle sarea at *
    exact ⟨by linarith only [h₁], by linarith only [h₃], by linarith only [h₂]⟩
  have reflect_sq {T : Point} (hT : InOpenSquare T) : InOpenSquare (g.apply T) := by
    obtain ⟨hx, hx', hy, hy'⟩ := hT
    change InOpenSquare (1-T.1,T.2)
    exact ⟨sub_pos.mpr hx', by linarith only [hx], hy, hy'⟩
  apply left_pair_false hA' hmin' hi hj hij
  · change InOpenSquare (Q i)
    rw [reflect_free i hi]; exact reflect_sq hiSq
  · change InOpenSquare (Q j)
    rw [reflect_free j hj]; exact reflect_sq hjSq
  · change InTriangle (Q i) (0,e) (1-f,1) (0,1)
    rw [reflect_free i hi]; exact reflect_in hiCap
  · change InTriangle (Q j) (0,e) (1-f,1) (0,1)
    rw [reflect_free j hj]; exact reflect_in hjCap

/-- At most one free point lies outside the anchor heptagon in an upper cap. -/
theorem upper_caps_at_most_one {a h b c d e f : ℝ} {X Y Z : Point}
    (hA : SevenAnchors a h b c d e f) (hX : InOpenSquare X) (hY : InOpenSquare Y) (hZ : InOpenSquare Z)
    (hmin : 93 / 2000 ≤ minTriangleArea (sevenConfig a h b c d e f X Y Z)) :
    let P := sevenConfig a h b c d e f X Y Z
    let L := {j : Fin 3 | InTriangle (P (freeIndex j)) (0,h) (f,1) (0,1)}
    let R := {j : Fin 3 | InTriangle (P (freeIndex j)) (f,1) (1,e) (1,1)}
    L.ncard + R.ncard ≤ 1 := by
  let P := sevenConfig a h b c d e f X Y Z
  let L := {j : Fin 3 | InTriangle (P (freeIndex j)) (0,h) (f,1) (0,1)}
  let R := {j : Fin 3 | InTriangle (P (freeIndex j)) (f,1) (1,e) (1,1)}
  change L.ncard + R.ncard ≤ 1
  have hSq (j : Fin 3) : InOpenSquare (P (freeIndex j)) := by
    fin_cases j
    exacts [hX, hY, hZ]
  have hfree (j : Fin 3) : 7 ≤ (freeIndex j).val := by fin_cases j <;> decide
  have hinj : Function.Injective freeIndex := Fin.natAdd_injective 3 7
  have hL : L.ncard ≤ 1 := by
    by_contra! h
    obtain ⟨i, hi, j, hj, hij⟩ := (Set.one_lt_ncard (Set.toFinite L)).mp h
    exact left_pair_false hA hmin (hfree i) (hfree j) (hinj.ne hij) (hSq i) (hSq j) hi hj
  have hR : R.ncard ≤ 1 := by
    by_contra! h
    obtain ⟨i, hi, j, hj, hij⟩ := (Set.one_lt_ncard (Set.toFinite R)).mp h
    exact right_pair_false hA hmin (hfree i) (hfree j) (hinj.ne hij) (hSq i) (hSq j) hi hj
  rcases (upper_cap_counts hA hX hY hZ hmin).2.2 with he | he
  · rw [show L = ∅ from he, Set.ncard_empty, zero_add]
    exact hR
  · rw [show R = ∅ from he, Set.ncard_empty, add_zero]
    exact hL

end Heilbronn.Ten.SevenBoundary.SameUpperCap
