module

public import Heilbronn.Ten.SevenBoundary.SameUpperCap.Support
public import Heilbronn.Ten.SevenBoundary.BoundaryBounds

/-! The ordered heights of the cap hull and the verified two-point placement. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SevenBoundary.SameUpperCap

/-- The eight hull labels of the two-point upper-cap case. -/
def capHull (a h b c d e f : ℝ) (G : Point) : Fin 8 → Point :=
  fun i => if i = 6 then G else ![(0,a), (b,0), (c,0), (1,d), (1,e), (f,1), (0,1), (0,h)] i

/-- The eight ordered hull labels followed by the inner cap point. -/
def capNine (a h b c d e f : ℝ) (G X : Point) : Fin 9 → Point :=
  Fin.snoc (capHull a h b c d e f G) X

@[simp] theorem capNine_castSucc (a h b c d e f : ℝ) (G X : Point) (i : Fin 8) :
    capNine a h b c d e f G X i.castSucc = capHull a h b c d e f G i := Fin.snoc_castSucc ..

/-- The cap triangle of doubled area at least `3s` forces the left contact
below the upper right contact. This is §3 of `N7_SAME_UPPER_CAP.md`. -/
theorem height_lt_of_upper_ears {a h b c d e f g z : ℝ}
    (hA : SevenAnchors a h b c d e f) (hgap : g < f) (hz : z ≤ 1)
    (habc : (93 / 1000 : ℝ) ≤ a*(c-b)) (hbcd : (93 / 1000 : ℝ) ≤ d*(c-b))
    (habh : (93 / 1000 : ℝ) ≤ b*(h-a)) (hagh : (93 / 1000 : ℝ) ≤ g*(h-a))
    (hcde : (93 / 1000 : ℝ) ≤ (1-c)*(e-d)) (hdef : (93 / 1000 : ℝ) ≤ (1-f)*(e-d))
    (hcap : 3*(93 / 1000 : ℝ) ≤ sarea (f,1) (g,z) (0,h)) : h < e := by
  obtain ⟨⟨-, ha, hh, hb, hbc, _, _, hde, _, hbf, _⟩, _, _⟩ := hA
  have hf : 0 < f := hb.trans_le hbf
  by_contra! hhe
  let s : ℝ := 93/1000
  let L := h-a
  let J := c-b
  let R := e-d
  let T := f-g
  have hL : 0 < L := sub_pos.mpr ha
  have hJ : 0 < J := sub_pos.mpr hbc
  have hR : 0 < R := sub_pos.mpr hde
  have hT : 0 < T := sub_pos.mpr hgap
  have hproj : 3*s ≤ T*(1-h) := by
    have eq : sarea (f,1) (g,z) (0,h) + f*(1-z) = T*(1-h) := by unfold T sarea; simp; ring
    have hc : 3*s ≤ sarea (f,1) (g,z) (0,h) := hcap
    linarith only [hc, eq, mul_nonneg hf.le (sub_nonneg.mpr hz)]
  have hproj' : 3*s ≤ T*(1-e) := by
    have hineq := mul_le_mul_of_nonneg_left (show 1-h ≤ 1-e by linarith only [hhe]) hT.le
    exact hproj.trans hineq
  have two_le_base {M p q : ℝ} (hM : 0 < M) (hp : s ≤ p*M) (hq : s ≤ q*M) :
      43/50 ≤ M+p+q := by
    have hsq : 0 ≤ (M-43/100)^2 := sq_nonneg _
    have hpq : 2*s ≤ M*(p+q) := by linarith only [hp, hq]
    have hpoly : (43/50)*M ≤ (M+p+q)*M := by unfold s at hpq; nlinarith only [hpq, hsq]
    exact le_of_mul_le_mul_right hpoly hM
  have top_le_base : (149/100 : ℝ) ≤ T+(1-h)+(1-e) := by
    have hsq : 0 ≤ (T-149/200)^2 := sq_nonneg _
    have ht : 6*s ≤ T*((1-h)+(1-e)) := by linarith only [hproj,hproj']
    have hpoly : (149/100)*T ≤ (T+(1-h)+(1-e))*T := by unfold s at ht; nlinarith only [ht,hsq]
    exact le_of_mul_le_mul_right hpoly hT
  have h₁ := two_le_base hL habh hagh
  have h₂ := two_le_base hJ habc hbcd
  have h₃ := two_le_base hR hcde hdef
  dsimp [L,J,R,T] at h₁ h₂ h₃ top_le_base
  linarith only [h₁, h₂, h₃, top_le_base]

/-- Select the outer cap point and prove the two containments and the strict height order
used in the five radial rows. -/
theorem exists_left_cap_order {a h b c d e f : ℝ} {X Y Z : Point}
    (hA : SevenAnchors a h b c d e f)
    (hmin : (93 / 2000 : ℝ) ≤ minTriangleArea (sevenConfig a h b c d e f X Y Z))
    {i j : Fin 10} (hi : 7 ≤ i.val) (hj : 7 ≤ j.val) (hij : i ≠ j)
    (hiCap : InTriangle (sevenConfig a h b c d e f X Y Z i) (0,h) (f,1) (0,1))
    (hjCap : InTriangle (sevenConfig a h b c d e f X Y Z j) (0,h) (f,1) (0,1)) :
    let P := sevenConfig a h b c d e f X Y Z
    ∃ (k l : Fin 10), ((k = i ∧ l = j) ∨ (k = j ∧ l = i)) ∧
      InTriangle (P l) (f,1) (P k) (0,h) ∧ InTriangle (P l) (0,a) (f,1) (P k) ∧ h < e ∧
      3 * (93 / 1000 : ℝ) ≤ sarea (f,1) (P k) (0,h) ∧
      (149 / 20 : ℝ) * (93 / 1000) ≤ f*(1-a) ∧
      0 ≤ f^2*((P k).2-a) - f*(P k).1*(1-a) - (149 / 20)*(93 / 1000)*(f-(P k).1) := by
  dsimp only
  let P := sevenConfig a h b c d e f X Y Z
  have hdata := hA
  obtain ⟨⟨ha, hah, hh, hb, hbc, hc, hd, hde, _, hbf, hfc⟩, _, _⟩ := hdata
  have hf : 0 < f := hb.trans_le hbf
  have hf₁ : f < 1 := hfc.trans_lt hc
  have clear (u v w : Fin 10) (huv : u ≠ v) (hvw : v ≠ w) (huw : u ≠ w) :
      (93 / 1000 : ℝ) ≤ |sarea (P u) (P v) (P w)| := by
    have ht := two_le_abs (area_of_le_min hmin u v w huv hvw huw)
    linarith only [ht]
  have hpos := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 93 / 2000) hmin
  have hne := sarea_ne_zero_of_min_pos hpos 6 i j (by intro e; rw [← e] at hi; exact (by decide : ¬ 7 ≤ (6 : Fin 10).val) hi)
    hij (by intro e; rw [← e] at hj; exact (by decide : ¬ 7 ≤ (6 : Fin 10).val) hj)
  change sarea (f,1) (P i) (P j) ≠ 0 at hne
  have order : ∃ (k l : Fin 10), ((k = i ∧ l = j) ∨ (k = j ∧ l = i)) ∧
      7 ≤ k.val ∧ 7 ≤ l.val ∧ k ≠ l ∧ InTriangle (P k) (0,h) (f,1) (0,1) ∧
      InTriangle (P l) (0,h) (f,1) (0,1) ∧ 0 < sarea (f,1) (P k) (P l) := by
    rcases lt_or_gt_of_ne hne with hn | hp
    · refine ⟨j, i, Or.inr ⟨rfl,rfl⟩, hj, hi, hij.symm, hjCap, hiCap, ?_⟩
      rwa [sarea_swap₂₃, neg_pos]
    · exact ⟨i, j, Or.inl ⟨rfl,rfl⟩, hi, hj, hij, hiCap, hjCap, hp⟩
  obtain ⟨k,l,hkl,hk,hl,hne,hkCap,hlCap,hdet⟩ := order
  have kne (q : Fin 10) (hq : q.val < 7) : q ≠ k := fun he => by rw [he] at hq; omega
  have lne (q : Fin 10) (hq : q.val < 7) : q ≠ l := fun he => by rw [he] at hq; omega
  have hsub : (93 / 2000 : ℝ) ≤ minTriangleArea ![(0,a), (f,1), (0,h), P k, P l] := by
    apply min_sub hmin _ ![0,6,1,k,l] (by decide)
    · rw [← List.nodup_ofFn]
      simp [List.ofFn_succ, hne, kne 0 (by decide), kne 1 (by decide), kne 6 (by decide),
        lne 0 (by decide), lne 1 (by decide), lne 6 (by decide)]
    · intro q; fin_cases q <;> rfl
  obtain ⟨hfgh,hafg,hcost,hK,hSUP⟩ := left_cap_support ha hah hh hf hf₁ hkCap hlCap hdet hsub
  refine ⟨k,l,hkl,hfgh,hafg,?_,hcost,hK,hSUP⟩
  let g := (P k).1
  let z := (P k).2
  have hg : 0 < g := by
    have he : sarea (0,1) (0,h) (P k) = (1-h)*g := by unfold sarea g; simp; ring
    have hhg := hkCap.2.2
    rw [he] at hhg
    exact pos_of_mul_pos_right hhg (sub_nonneg.mpr hh.le)
  have hz : z < 1 := by
    have hz := hkCap.2.1
    have he : sarea (f,1) (0,1) (P k) = f*(1-z) := by unfold sarea z; simp; ring
    rw [he] at hz
    have hp := pos_of_mul_pos_right hz hf.le
    linarith only [hp]
  have hg' : g < f := by
    have ht := hkCap.1
    have he : sarea (0,h) (f,1) (P k) = f*(z-h)-(1-h)*g := by unfold sarea g z; simp
    rw [he] at ht
    have hp : 0 < (1-h)*(f-g) := by nlinarith only [ht, mul_pos hf (sub_pos.mpr hz)]
    exact sub_pos.mp (pos_of_mul_pos_right hp (sub_nonneg.mpr hh.le))
  have habc := clear 0 2 3 (by decide) (by decide) (by decide)
  have hbcd := clear 2 3 4 (by decide) (by decide) (by decide)
  have habh := clear 0 2 1 (by decide) (by decide) (by decide)
  have hagh := clear 0 k 1 (kne 0 (by decide)) (kne 1 (by decide)).symm (by decide)
  have hcde := clear 3 4 5 (by decide) (by decide) (by decide)
  have hdef := clear 4 5 6 (by decide) (by decide) (by decide)
  change (93 / 1000 : ℝ) ≤ |sarea (0,a) (b,0) (c,0)| at habc
  change (93 / 1000 : ℝ) ≤ |sarea (b,0) (c,0) (1,d)| at hbcd
  change (93 / 1000 : ℝ) ≤ |sarea (0,a) (b,0) (0,h)| at habh
  change (93 / 1000 : ℝ) ≤ |sarea (0,a) (P k) (0,h)| at hagh
  change (93 / 1000 : ℝ) ≤ |sarea (c,0) (1,d) (1,e)| at hcde
  change (93 / 1000 : ℝ) ≤ |sarea (1,d) (1,e) (f,1)| at hdef
  rw [show sarea (0,a) (b,0) (c,0) = a*(c-b) by unfold sarea; simp; ring,
    abs_of_pos (mul_pos ha (sub_pos.mpr hbc))] at habc
  rw [show sarea (b,0) (c,0) (1,d) = d*(c-b) by unfold sarea; simp; ring,
    abs_of_pos (mul_pos hd (sub_pos.mpr hbc))] at hbcd
  rw [show sarea (0,a) (b,0) (0,h) = b*(h-a) by simp [sarea],
    abs_of_pos (mul_pos hb (sub_pos.mpr hah))] at habh
  rw [show sarea (0,a) (P k) (0,h) = g*(h-a) by simp [sarea,g],
    abs_of_pos (mul_pos hg (sub_pos.mpr hah))] at hagh
  rw [show sarea (c,0) (1,d) (1,e) = (1-c)*(e-d) by unfold sarea; simp; ring,
    abs_of_pos (mul_pos (sub_pos.mpr hc) (sub_pos.mpr hde))] at hcde
  rw [show sarea (1,d) (1,e) (f,1) = (1-f)*(e-d) by unfold sarea; simp; ring,
    abs_of_pos (mul_pos (sub_pos.mpr hf₁) (sub_pos.mpr hde))] at hdef
  exact height_lt_of_upper_ears hA hg' hz.le habc hbcd habh hagh hcde hdef hcost

end Heilbronn.Ten.SevenBoundary.SameUpperCap
