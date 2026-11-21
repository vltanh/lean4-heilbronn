module

public import Heilbronn.Ten.Corners.U3Geometry
public import Heilbronn.Ten.Corners.EndpointSeven

/-!
# The three/one upper fan setup

The three lower points on the A side of BY force the horizontal offset
of Y from B to exceed the vertical offset. Otherwise they lie together
with A, B, Y, and Z in a seven-point endpoint triangle.
-/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.Corners.U3ThreeSide

open U3 ThreeCorners Nine.CornerFamilies

/-- The horizontal offset of Y from B exceeds the vertical offset when
three lower points are on the A side. -/
theorem y_offset {P : Fin 10 → Point} {x y z : Fin 7} (F : FanGeometry P x y z)
    (hthree : (lowerA P y).ncard = 3) :
    1 - (P (freeIndex y)).2 < (P (freeIndex y)).1 := by
  obtain ⟨a, b, c, hab, hac, hbc, he⟩ := Set.ncard_eq_three.mp hthree
  have ha : a ∈ lowerA P y := by simp [he]
  have hb : b ∈ lowerA P y := by simp [he]
  have hc : c ∈ lowerA P y := by simp [he]
  have hy : y ∈ upperPoints P := by simp [F.upper]
  have hz : z ∈ upperPoints P := by simp [F.upper]
  have hne {i j : Fin 7} (hi : i ∈ lowerA P y) (hj : j ∈ upperPoints P) : i ≠ j := by
    rintro rfl
    exact lt_asymm (show (P (freeIndex i)).2 < (P (freeIndex i)).1 from hi.1)
      (show (P (freeIndex i)).1 < (P (freeIndex i)).2 from hj)
  let u := (P (freeIndex y)).1
  let h := 1 - (P (freeIndex y)).2
  have hu : 0 < u := by
    have hp := F.outerY.2.2
    rwa [F.anchorB, F.anchorA, show sarea (0, 1) (0, 0) (P (freeIndex y)) = u by simp [sarea, u]] at hp
  have hh : 0 < h := by
    have hp := F.outerY.2.1
    rwa [F.anchorC, F.anchorB, show sarea (1, 1) (0, 1) (P (freeIndex y)) = h by unfold sarea h; ring] at hp
  by_contra! hr
  change u ≤ h at hr
  let w := affineMap 0 (-1) (-(h / u)) (-1) 1 1
  have map (L : Point) : w L = (1 - L.2, 1 - L.2 - (h / u) * L.1) := by
    ext <;> simp [w, affineMap] <;> ring
  have byline (L : Point) : sarea (P 1) (P (freeIndex y)) L = h * L.1 - u * (1 - L.2) := by
    rw [F.anchorB]
    unfold sarea h u
    ring
  have inside (L : Point) (hL : L ∈ unitSquare) (hside : sarea (P 1) (P (freeIndex y)) L ≤ 0) :
      w L ∈ lowerTriangle := by
    rw [byline] at hside
    have hie : (h / u) * L.1 ≤ 1 - L.2 := by
      rw [div_mul_eq_mul_div, div_le_iff₀ hu]
      linarith only [hside]
    have hs := mul_nonneg (div_nonneg hh.le hu.le) hL.1
    rw [map]
    change 0 ≤ 1 - L.2 - h / u * L.1 ∧
      1 - L.2 - h / u * L.1 ≤ 1 - L.2 ∧ 1 - L.2 ≤ 1
    exact ⟨sub_nonneg.mpr hie, by linarith only [hs], by linarith only [hL.2.2.1]⟩
  have hsideZ : sarea (P 1) (P (freeIndex y)) (P (freeIndex z)) ≤ 0 := by
    rw [sarea_swap₁₂ (P (freeIndex y)) (P 1) (P (freeIndex z))]
    exact neg_nonpos.mpr F.innerZ.2.2.le
  have hfreej : Function.Injective freeIndex := Fin.natAdd_injective 7 3
  have hfree (i : Fin 7) : (0 : Fin 10) ≠ freeIndex i ∧ (1 : Fin 10) ≠ freeIndex i := by
    fin_cases i <;> decide
  let f : Fin 7 → Fin 10 := ![1, 0, freeIndex y, freeIndex z, freeIndex a, freeIndex b, freeIndex c]
  let Q := P ∘ f
  have hf : Function.Injective f := by
    rw [← List.nodup_ofFn]
    simp [f, List.ofFn_succ, hfreej.eq_iff, (hfree _).1, (hfree _).2]
    exact ⟨⟨F.yz, (hne ha hy).symm, (hne hb hy).symm, (hne hc hy).symm⟩,
      ⟨(hne ha hz).symm, (hne hb hz).symm, (hne hc hz).symm⟩, ⟨hab, hac⟩, hbc⟩
  have h0 : Q 0 = (0, 1) := F.anchorB
  have h1 : Q 1 = (0, 0) := F.anchorA
  have hw0 : w (Q 0) = (0, 0) := by rw [h0, map]; simp
  have hw1 : w (Q 1) = (1, 1) := by rw [h1, map]; simp
  have hQ (i : Fin 7) : w (Q i) ∈ lowerTriangle := by
    fin_cases i
    · change w (Q 0) ∈ lowerTriangle
      rw [hw0]
      norm_num [lowerTriangle]
    · change w (Q 1) ∈ lowerTriangle
      rw [hw1]
      norm_num [lowerTriangle]
    · exact inside _ (F.square _) (by
        change sarea (P 1) (P (freeIndex y)) (P (freeIndex y)) ≤ 0
        rw [sarea_self₂₃])
    · exact inside _ (F.square _) hsideZ
    · exact inside _ (F.square _) ha.2.le
    · exact inside _ (F.square _) hb.2.le
    · exact inside _ (F.square _) hc.2.le
  have hm : 93 / 2000 ≤ minTriangleArea Q := min_sub F.floor Q f (by decide) hf (fun _ => rfl)
  have hn := EndpointSeven.endpoint_seven (w ∘ Q) hQ 0 1 hw0 hw1
  unfold w at hn
  rw [minTriangleArea_affineMap] at hn
  have hg : 1 ≤ h / u := (one_le_div hu).mpr hr
  have hl : 1 ≤ |0 * (-1) - (-1) * -(h / u)| := by
    have e : 0 * (-1) - (-1) * -(h / u) = -(h / u) := by ring
    rw [e, abs_neg, abs_of_nonneg (div_nonneg hh.le hu.le)]
    exact hg
  have hn' := mul_le_mul hl hm (by norm_num) (abs_nonneg _)
  linarith only [hn, hn']

end Heilbronn.Ten.Corners.U3ThreeSide
