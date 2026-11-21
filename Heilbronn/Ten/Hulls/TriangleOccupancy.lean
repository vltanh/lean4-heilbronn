module

public import Heilbronn.Nine.Corners.CornerFamilies.Stars

/-!
# Four interior points in a triangle

Sections 1 and 2 of TRIANGLE_OCCUPANCY.md use the same two-interior-point and
seven-face mesh arguments as the nine-point proof. In Sections 3 and 4, the fan
of a point with least barycentric coordinate at one vertex has an empty sector.
This gives the sharper seven-point bound and hence capacity three at the ten-point
threshold.
-/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.TriangleOccupancy

open Nine.CornerFamilies

/-- A fan of an interior point with two other points in one sector. The last point
either lies in that sector, or contributes three triangles to a second sector. -/
private theorem fan_pair {A B C P X Y Z : Point} {t : ℝ} (ht : 0 < t)
    (hP : InTriangle P A B C) (hX : InTriangle X A B P) (hY : InTriangle Y A B P)
    (hZ : InTriangle Z A B C) (hmin : t ≤ minTriangleArea ![A, B, C, P, X, Y, Z]) :
    ((15 + 3 * Real.sqrt 5) / 2) * (2 * t) ≤ sarea A B C := by
  have hsum := sarea_add_sarea_add_sarea A B C P
  have gammaComparison : (15 + 3 * Real.sqrt 5) / 2 ≤ 8 + 2 * Real.sqrt 3 := by
    linarith [sqrt3_gt, sqrt5_lt]
  have ht2 : 0 ≤ 2 * t := by positivity
  have hGamma := mul_le_mul_of_nonneg_right gammaComparison ht2
  have hBC : 2 * t ≤ sarea B C P := ge_of_pos ht (area_of_le_min hmin 1 2 3) hP.2.1
  have hCA : 2 * t ≤ sarea C A P := ge_of_pos ht (area_of_le_min hmin 2 0 3) hP.2.2
  rcases fan_cases hP hZ (sarea_ne_of ht (area_of_le_min hmin 3 0 6))
      (sarea_ne_of ht (area_of_le_min hmin 3 1 6)) (sarea_ne_of ht (area_of_le_min hmin 3 2 6))
    with hZ' | hZ' | hZ'
  · have hlarge := six_core ht hX hY hZ'
      (min_sub' hmin ![A, B, P, X, Y, Z] ![0, 1, 3, 4, 5, 6] ![0, 1, 0, 2, 3, 4, 5] (by decide) (fun i => by fin_cases i <;> rfl)
        (fun i => by fin_cases i <;> rfl))
    linarith only [hlarge, hsum, hBC, hCA]
  · have hlarge := two_ccw ht hX hY
      (min_sub' hmin ![A, B, P, X, Y] ![0, 1, 3, 4, 5] ![0, 1, 0, 2, 3, 4, 0] (by decide) (fun i => by fin_cases i <;> rfl)
        (fun i => by fin_cases i <;> rfl))
    have h1 : 2 * t ≤ sarea B C Z := ge_of_pos ht (area_of_le_min hmin 1 2 6) hZ'.1
    have h2 : 2 * t ≤ sarea C P Z := ge_of_pos ht (area_of_le_min hmin 2 3 6) hZ'.2.1
    have h3 : 2 * t ≤ sarea P B Z := ge_of_pos ht (area_of_le_min hmin 3 1 6) hZ'.2.2
    linarith only [hlarge, hsum, hCA, hGamma, h1, h2, h3, sarea_add_sarea_add_sarea B C P Z]
  · have hlarge := two_ccw ht hX hY
      (min_sub' hmin ![A, B, P, X, Y] ![0, 1, 3, 4, 5] ![0, 1, 0, 2, 3, 4, 0] (by decide) (fun i => by fin_cases i <;> rfl)
        (fun i => by fin_cases i <;> rfl))
    have h1 : 2 * t ≤ sarea C A Z := ge_of_pos ht (area_of_le_min hmin 2 0 6) hZ'.1
    have h2 : 2 * t ≤ sarea A P Z := ge_of_pos ht (area_of_le_min hmin 0 3 6) hZ'.2.1
    have h3 : 2 * t ≤ sarea P C Z := ge_of_pos ht (area_of_le_min hmin 3 2 6) hZ'.2.2
    linarith only [hlarge, hsum, hBC, hGamma, h1, h2, h3, sarea_add_sarea_add_sarea C A P Z]

/-- A fan with an empty BCP contains two of the other three points in ABP
or two in CAP. Apply the two possible fan counts after relabelling. -/
private theorem empty_fan_bound {A B C P X Y Z : Point} {t : ℝ} (ht : 0 < t)
    (hP : InTriangle P A B C) (hmin : t ≤ minTriangleArea ![A, B, C, P, X, Y, Z])
    (hinside : ∀ i : Fin 3, InTriangle (![X, Y, Z] i) A B C)
    (hfan : ∀ i : Fin 3, InTriangle (![X, Y, Z] i) A B P ∨ InTriangle (![X, Y, Z] i) C A P) :
    ((15 + 3 * Real.sqrt 5) / 2) * (2 * t) ≤ sarea A B C := by
  have fan_cap {U V W : Point} (hU : InTriangle U C A P) (hV : InTriangle V C A P)
      (hW : InTriangle W A B C) (h : t ≤ minTriangleArea ![A, B, C, P, U, V, W]) :
      ((15 + 3 * Real.sqrt 5) / 2) * (2 * t) ≤ sarea A B C := by
    have h' := fan_pair ht (inTri_rot (inTri_rot hP)) hU hV (inTri_rot (inTri_rot hW))
      (min_sub' h ![C, A, B, P, U, V, W] ![2, 0, 1, 3, 4, 5, 6] ![1, 2, 0, 3, 4, 5, 6] (by decide) (fun i => by fin_cases i <;> rfl)
        (fun i => by fin_cases i <;> rfl))
    rwa [sarea_cycle B C A, sarea_cycle A B C] at h'
  have hXZY : t ≤ minTriangleArea ![A, B, C, P, X, Z, Y] := by
    have he : ![A, B, C, P, X, Z, Y] = ![A, B, C, P, X, Y, Z] ∘ Equiv.swap (5 : Fin 7) 6 := by
      funext i
      fin_cases i <;> rfl
    rwa [he, minTriangleArea_comp_perm]
  have hYZX : t ≤ minTriangleArea ![A, B, C, P, Y, Z, X] := by
    have he : ![A, B, C, P, Y, Z, X] = ![A, B, C, P, X, Y, Z] ∘
        ((Equiv.swap (5 : Fin 7) 6).trans (Equiv.swap 4 5)) := by
      funext i
      fin_cases i <;> rfl
    rw [he]
    exact (minTriangleArea_comp_perm _ _).symm ▸ hmin
  have hX' : InTriangle X A B C := hinside 0
  have hY' : InTriangle Y A B C := hinside 1
  have hZ' : InTriangle Z A B C := hinside 2
  have hx : InTriangle X A B P ∨ InTriangle X C A P := hfan 0
  have hy : InTriangle Y A B P ∨ InTriangle Y C A P := hfan 1
  have hz : InTriangle Z A B P ∨ InTriangle Z C A P := hfan 2
  rcases hx with hX | hX <;> rcases hy with hY | hY <;> rcases hz with hZ | hZ
  · exact fan_pair ht hP hX hY hZ' hmin
  · exact fan_pair ht hP hX hY hZ' hmin
  · exact fan_pair ht hP hX hZ hY' hXZY
  · exact fan_cap hY hZ hX' hYZX
  · exact fan_pair ht hP hY hZ hX' hYZX
  · exact fan_cap hX hZ hY' hXZY
  · exact fan_cap hX hY hZ' hmin
  · exact fan_cap hX hY hZ' hmin

private def insideIndex (i : Fin 4) : Fin 7 := ⟨i.val + 3, by omega⟩

private def rotateInterior (k : Fin 4) : Fin 7 → Fin 7 :=
  ![0, 1, 2, insideIndex k, insideIndex (k + 1), insideIndex (k + 2), insideIndex (k + 3)]

private theorem rotateInterior_injective (k : Fin 4) : Function.Injective (rotateInterior k) := by
  apply Function.LeftInverse.injective (g := rotateInterior (-k))
  intro i
  fin_cases k <;> fin_cases i <;> rfl

private theorem rotated_min {A B C : Point} {X : Fin 4 → Point} {t : ℝ}
    (hmin : t ≤ minTriangleArea (sevenConfig A B C X)) (k : Fin 4) :
    t ≤ minTriangleArea ![A, B, C, X k, X (k + 1), X (k + 2), X (k + 3)] := by
  have hfix (i : Fin 4) : X i = sevenConfig A B C X (insideIndex i) := by
    fin_cases i <;> rfl
  have he : ![A, B, C, X k, X (k + 1), X (k + 2), X (k + 3)] =
      (sevenConfig A B C X) ∘ rotateInterior k := by
    funext r
    fin_cases r
    · rfl
    · rfl
    · rfl
    · exact hfix k
    · exact hfix (k + 1)
    · exact hfix (k + 2)
    · exact hfix (k + 3)
  rw [he]
  have eq : rotateInterior k = (Equiv.ofBijective (rotateInterior k)
      ((Finite.injective_iff_bijective).mp (rotateInterior_injective k))) := rfl
  rw [eq, minTriangleArea_comp_perm]
  exact hmin

/-- Four points strictly inside the counterclockwise triangle ABC force its
ordinary area to be at least ((15 + 3√5) / 2) * t. -/
theorem fourInteriorPointBound (A B C : Point) (X : Fin 4 → Point) {t : ℝ}
    (ht : 0 < t) (hX : ∀ i, InTriangle (X i) A B C)
    (hmin : t ≤ minTriangleArea (sevenConfig A B C X)) :
    ((15 + 3 * Real.sqrt 5) / 2) * t ≤ triangleArea A B C := by
  obtain ⟨k, -, hleast⟩ := Finset.exists_min_image Finset.univ (fun i => sarea B C (X i))
    Finset.univ_nonempty
  let Y := X k
  let U := X (k + 1)
  let V := X (k + 2)
  let W := X (k + 3)
  have hm : t ≤ minTriangleArea ![A, B, C, Y, U, V, W] := rotated_min hmin k
  have outsideBC (i : Fin 4) : ¬ InTriangle (X i) B C Y := by
    intro h
    have hle := hleast i (Finset.mem_univ i)
    change sarea B C Y ≤ sarea B C (X i) at hle
    linarith only [hle, h.2.1, h.2.2, sarea_add_sarea_add_sarea B C Y (X i)]
  have hU := fan_cases (hX k) (hX (k + 1))
    (sarea_ne_of ht (area_of_le_min hm 3 0 4)) (sarea_ne_of ht (area_of_le_min hm 3 1 4))
    (sarea_ne_of ht (area_of_le_min hm 3 2 4))
  have hV := fan_cases (hX k) (hX (k + 2))
    (sarea_ne_of ht (area_of_le_min hm 3 0 5)) (sarea_ne_of ht (area_of_le_min hm 3 1 5))
    (sarea_ne_of ht (area_of_le_min hm 3 2 5))
  have hW := fan_cases (hX k) (hX (k + 3))
    (sarea_ne_of ht (area_of_le_min hm 3 0 6)) (sarea_ne_of ht (area_of_le_min hm 3 1 6))
    (sarea_ne_of ht (area_of_le_min hm 3 2 6))
  have hsector (i : Fin 3) : InTriangle (![U, V, W] i) A B Y ∨ InTriangle (![U, V, W] i) C A Y := by
    fin_cases i
    · exact hU.imp_right (fun h => h.resolve_left (outsideBC (k + 1)))
    · exact hV.imp_right (fun h => h.resolve_left (outsideBC (k + 2)))
    · exact hW.imp_right (fun h => h.resolve_left (outsideBC (k + 3)))
  exact half_le (empty_fan_bound ht (hX k) hm (fun i => by
    fin_cases i
    exacts [hX (k + 1), hX (k + 2), hX (k + 3)]) hsector)

/-- An actual triangle in the square with four interior configuration points bounds the
least triangle area by 1 / (15 + 3√5). -/
theorem minTriangleArea_le_of_four_inside {n : ℕ} {P : Fin n → Point} (hP : ∀ i, P i ∈ unitSquare)
    {i j k : Fin n} (hccw : 0 < sarea (P i) (P j) (P k))
    (h : 3 < Set.ncard {m | InTriangle (P m) (P i) (P j) (P k)}) :
    minTriangleArea P ≤ 1 / (15 + 3 * Real.sqrt 5) := by
  have hden : 0 < 15 + 3 * Real.sqrt 5 := by positivity
  rcases le_or_gt (minTriangleArea P) 0 with h₀ | hpos
  · exact h₀.trans (by positivity)
  obtain ⟨m₁, m₂, m₃, m₄, h1, h2, h3, h4, h12, h13, h14, h23, h24, h34⟩ :=
    (Set.three_lt_ncard_iff (s := {m | InTriangle (P m) (P i) (P j) (P k)})).1 h
  have ne (a b c : Fin n) (hpos : 0 < sarea (P a) (P b) (P c)) : a ≠ b ∧ b ≠ c ∧ a ≠ c := by
    refine ⟨?_, ?_, ?_⟩
    · rintro rfl
      simp [sarea] at hpos
    · rintro rfl
      simp [sarea] at hpos
      linarith
    · rintro rfl
      simp [sarea] at hpos
  have ne' (m : Fin n) (hm : InTriangle (P m) (P i) (P j) (P k)) :
      m ≠ i ∧ m ≠ j ∧ m ≠ k :=
    ⟨(ne i j m hm.1).2.2.symm, (ne i j m hm.1).2.1.symm, (ne j k m hm.2.1).2.1.symm⟩
  obtain ⟨d1, d2, d3⟩ := ne i j k hccw
  obtain ⟨x1, x2, x3⟩ := ne' m₁ h1
  obtain ⟨y1, y2, y3⟩ := ne' m₂ h2
  obtain ⟨z1, z2, z3⟩ := ne' m₃ h3
  obtain ⟨w1, w2, w3⟩ := ne' m₄ h4
  have hinj : Function.Injective ![i, j, k, m₁, m₂, m₃, m₄] := by
    rw [← List.nodup_ofFn]
    simp [List.ofFn_succ]
    tauto
  have h7 := fourInteriorPointBound (P i) (P j) (P k) ![P m₁, P m₂, P m₃, P m₄]
    hpos (fun q => by fin_cases q; exacts [h1, h2, h3, h4])
    (min_sub (le_refl _) _ ![i, j, k, m₁, m₂, m₃, m₄] (by decide) hinj
      (fun a => by fin_cases a <;> rfl))
  have hs := triangleArea_le_half_of_mem_unitSquare _ _ _ (hP i) (hP j) (hP k)
  rw [le_div_iff₀ hden]
  linarith only [h7, hs]

/-- Any triangle of configuration points contains at most three other points when the
least triangle area is at least the exclusion threshold 93/2000. -/
theorem ncard_inside_le_three {n : ℕ} {P : Fin n → Point} (hP : ∀ a, P a ∈ unitSquare)
    (hmin : 93 / 2000 ≤ minTriangleArea P) {i j k : Fin n} (hccw : 0 < sarea (P i) (P j) (P k)) :
    Set.ncard {m | InTriangle (P m) (P i) (P j) (P k)} ≤ 3 := by
  by_contra! h
  have hb := minTriangleArea_le_of_four_inside hP hccw h
  have hc : 1 / (15 + 3 * Real.sqrt 5) < (5 : ℝ) / 108 := by
    rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
    linarith only [sqrt5_gt]
  linarith only [hmin, hb, hc]

end Heilbronn.Ten.TriangleOccupancy
