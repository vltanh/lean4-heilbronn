module

public import Heilbronn.Ten.Corners.U3ThreeSide.Reduction
public import Heilbronn.Ten.Corners.U3Reflection

/-!
# Mixed lower pairs

The sides of the diagonal and the radial order about B show that Y lies
inside the B triangle on an opposite-side pair. The other upper vertices
are handled by the distributed fan.
-/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.Corners.U3ThreeSide

open U3 ThreeCorners Nine.CornerFamilies

theorem line_affine_identity (A B C X V W : Point) :
    sarea A B C * sarea V W X =
      sarea A B X * sarea V W C + sarea B C X * sarea V W A + sarea C A X * sarea V W B := by
  unfold sarea
  ring

theorem diagonal (X : Point) : sarea (0, 0) (1, 1) X = X.2 - X.1 := by
  unfold sarea
  ring

theorem inside_wedge {L R X : Point}
    (hL : L.2 < L.1) (hR : R.2 < R.1) (hX : X.1 < X.2)
    (outer : 0 < sarea (0, 1) L R) (left : 0 < sarea (0, 1) L X)
    (right : 0 < sarea R (0, 1) X) :
    InTriangle X (0, 1) L R := by
  refine ⟨left, ?_, right⟩
  obtain e := line_affine_identity (0, 1) L R X (0, 0) (1, 1)
  rw [diagonal, diagonal, diagonal, diagonal] at e
  norm_num at e
  linarith only [e, mul_pos outer (sub_pos.mpr hX), mul_neg_of_pos_of_neg left (sub_neg.mpr hR),
    mul_neg_of_pos_of_neg right (sub_neg.mpr hL)]

/-- The middle upper point is on the positive side of the chord between
the two opposite-side lower points. -/
theorem mixed_Y_positive {P : Fin 10 → Point} {x y z a c : Fin 7}
    (F : FanGeometry P x y z) (ha : a ∈ lowerA P y) (hc : c ∈ lowerC P y) :
    0 < sarea (P (freeIndex y)) (P (freeIndex a)) (P (freeIndex c)) := by
  let L := P (freeIndex a)
  let R := P (freeIndex c)
  let Y := P (freeIndex y)
  have hy : y ∈ upperPoints P := by simp [F.upper]
  have hBR := mixed_bray F ha hc
  rw [F.anchorB] at hBR
  have hL : 0 < sarea (0, 1) L Y := by
    rw [sarea_swap₂₃ (0, 1) Y L, ← F.anchorB]
    exact neg_pos.mpr ha.2
  have hR : 0 < sarea R (0, 1) Y := by
    rw [sarea_cycle Y R (0, 1), sarea_cycle (0, 1) Y R, ← F.anchorB]
    exact hc.2
  change 0 < sarea Y L R
  rw [← sarea_cycle Y L R]
  exact (inside_wedge (show L.2 < L.1 from ha.1) (show R.2 < R.1 from hc.1) (show Y.1 < Y.2 from hy)
    hBR hL hR).2.1

/-- A line has positive area against a point in a triangle when its closed
positive half-plane contains all three vertices, one strictly. -/
theorem line_positive_of_inside {A B C P U V : Point} (h : InTriangle P A B C)
    (a : 0 ≤ sarea U V A) (b : 0 ≤ sarea U V B) (c : 0 < sarea U V C) :
    0 < sarea U V P := by
  have g := line_affine_identity A B C P U V
  by_contra! hn
  linarith only [g, mul_nonpos_of_nonneg_of_nonpos (inTri_pos h).le hn,
    mul_pos h.1 c, mul_nonneg h.2.1.le a, mul_nonneg h.2.2.le b]

/-- Positivity of the two antichain pair signs extends to X and Y. -/
theorem upper_inside_same_side_positive {P : Fin 10 → Point} {x y z p q : Fin 7}
    (F : FanGeometry P x y z) (H : RetainedPair P y p q) :
    0 < sarea (P (freeIndex y)) (P (freeIndex p)) (P (freeIndex q)) ∧
      0 < sarea (P (freeIndex x)) (P (freeIndex p)) (P (freeIndex q)) := by
  obtain ⟨hY, hX⟩ := inside_of_A_side F H.q_side
  let L := P (freeIndex p)
  let R := P (freeIndex q)
  have hA : 0 ≤ sarea L R R := (sarea_self₂₃ L R).ge
  have hB : 0 < sarea L R (P 1) := by
    rw [sarea_cycle (P 1) L R, F.anchorB]
    linarith only [H.pair_order.atB]
  have hC : 0 < sarea L R (P 2) := by
    rw [sarea_cycle (P 2) L R, F.anchorC]
    linarith only [H.pair_order.atC]
  refine ⟨?_, ?_⟩
  · rw [← sarea_cycle (P (freeIndex y)) L R]
    exact line_positive_of_inside (inTri_rot (inTri_rot hY)) hA hC.le hB
  · rw [← sarea_cycle (P (freeIndex x)) L R]
    exact line_positive_of_inside (inTri_rot (inTri_rot hX)) hA hC.le hB


theorem free_anchors (i : Fin 7) : (0 : Fin 10) ≠ freeIndex i ∧
    1 ≠ freeIndex i ∧ 2 ≠ freeIndex i := by
  fin_cases i <;> decide

theorem free_injective : Function.Injective freeIndex := Fin.natAdd_injective 7 3

theorem upper_lower_ne {P : Fin 10 → Point} {l x : Fin 7}
    (hl : l ∈ lowerPoints P) (hx : x ∈ upperPoints P) : l ≠ x := by
  rintro rfl
  exact lt_asymm (show (P (freeIndex l)).2 < (P (freeIndex l)).1 from hl)
    (show (P (freeIndex l)).1 < (P (freeIndex l)).2 from hx)

/-- Any three actual points inside one actual triangle are distributed
at the working minimum-area threshold. -/
theorem distributed_of_actual_inside {n : ℕ} {P : Fin n → Point} (hP : ∀ i, P i ∈ unitSquare)
    (hm : 93 / 2000 ≤ minTriangleArea P) (f : Fin 6 → Fin n) (hf : Function.Injective f)
    (h : ∀ i : Fin 3, InTriangle (P (f (Fin.natAdd 3 i))) (P (f 0)) (P (f 1)) (P (f 2))) :
    Distributed (P (f 0)) (P (f 1)) (P (f 2)) (P (f 3)) (P (f 4)) (P (f 5)) := by
  by_contra hn
  have hmin : 93 / 2000 ≤ minTriangleArea ![P (f 0), P (f 1), P (f 2), P (f 3), P (f 4), P (f 5)] :=
    min_sub hm _ f (by decide) hf (fun i => by fin_cases i <;> rfl)
  have hh := ClusteredTriangle.minTriangleArea_lt_of_clustered
    (Or.inl (h 0)) (Or.inl (h 1)) (Or.inl (h 2)) hn
  have hu := triangleArea_le_half_of_mem_unitSquare _ _ _ (hP (f 0)) (hP (f 1)) (hP (f 2))
  change minTriangleArea ![P (f 0), P (f 1), P (f 2), P (f 3), P (f 4), P (f 5)] <
    93 / 1000 * triangleArea (P (f 0)) (P (f 1)) (P (f 2)) at hh
  linarith only [hh, hu, hmin]

/-- The B rays of the two selected upper vertices lie in increasing order,
and the order cuts at Y prevent X from being left of an A-side lower point. -/
theorem left_of_X {P : Fin 10 → Point} {x y z a : Fin 7}
    (F : FanGeometry P x y z) (ha : a ∈ lowerA P y) :
    0 < sarea (P 1) (P (freeIndex a)) (P (freeIndex x)) := by
  let L := P (freeIndex a)
  let Y := P (freeIndex y)
  let X := P (freeIndex x)
  let B := P 1
  have hL : 0 < 1 - L.2 := by
    have h := (show L.2 < L.1 from ha.1).trans_le (F.square _).2.1
    linarith only [h]
  have hX : 0 ≤ 1 - X.2 := sub_nonneg.mpr (F.square _).2.2.2
  have hY : 0 ≤ 1 - Y.2 := sub_nonneg.mpr (F.square _).2.2.2
  have hid : (1 - Y.2) * sarea B L X =
      (1 - L.2) * sarea B Y X - (1 - X.2) * sarea B Y L := by
    unfold B
    rw [F.anchorB]
    unfold sarea
    ring
  change 0 < sarea B L X
  by_contra! hn
  linarith only [hid, mul_pos hL F.innerX.2.1, mul_nonpos_of_nonneg_of_nonpos hX ha.2.le,
    mul_nonpos_of_nonneg_of_nonpos hY hn]

theorem upper_right_vertex {X R : Point} (hX : X.1 < X.2) (hR : R.2 < R.1)
    (hXu : X.1 < 1) (hRu : R.1 ≤ 1) : 0 < sarea R (1, 1) X := by
  have eq : sarea R (1, 1) X =
      (R.1 - R.2) * (1 - X.1) + (1 - R.1) * (X.2 - X.1) := by
    unfold sarea
    ring
  rw [eq]
  exact add_pos_of_pos_of_nonneg (mul_pos (sub_pos.mpr hR) (sub_pos.mpr hXu))
    (mul_nonneg (sub_nonneg.mpr hRu) (sub_nonneg.mpr hX.le))

/-- When R is inside the triangle CBL, Y is in the BLX fan at X. -/
theorem negative_C_fan {P : Fin 10 → Point} {x y z a c : Fin 7}
    (F : FanGeometry P x y z) (ha : a ∈ lowerA P y) (hc : c ∈ lowerC P y)
    (hCLR : sarea (P 2) (P (freeIndex a)) (P (freeIndex c)) < 0) :
    InTriangle (P (freeIndex c)) (P 2) (P 1) (P (freeIndex a)) ∧
      Distributed (P 2) (P 1) (P (freeIndex a)) (P (freeIndex y)) (P (freeIndex x)) (P (freeIndex c)) ∧
      InTriangle (P (freeIndex y)) (P 1) (P (freeIndex a)) (P (freeIndex x)) := by
  let X := P (freeIndex x)
  let Y := P (freeIndex y)
  let L := P (freeIndex a)
  let R := P (freeIndex c)
  let B := P 1
  let C := P 2
  have eB : B = (0, 1) := F.anchorB
  have eC : C = (1, 1) := F.anchorC
  have hx : x ∈ upperPoints P := by simp [F.upper]
  have hy : y ∈ upperPoints P := by simp [F.upper]
  have hY : Y.1 < Y.2 := hy
  have hR : R.2 < R.1 := hc.1
  have hXR : x ≠ c := (upper_lower_ne hc.1 hx).symm
  have hYR : y ≠ c := (upper_lower_ne hc.1 hy).symm
  have hXL : x ≠ a := (upper_lower_ne ha.1 hx).symm
  have hYL : y ≠ a := (upper_lower_ne ha.1 hy).symm
  have hLR : a ≠ c := by
    rintro rfl
    exact lt_asymm ha.2 hc.2
  have hposit := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 93 / 2000) F.floor
  have hBLR : 0 < sarea B L R := mixed_bray F ha hc
  have hBLY : 0 < sarea Y L R := mixed_Y_positive F ha hc
  have hR₀ : 0 < sarea C B R := by
    rw [eC, eB]
    have e : sarea (1, 1) (0, 1) R = 1 - R.2 := by unfold sarea; ring
    rw [e]
    linarith only [hR, (F.square (freeIndex c)).2.1]
  obtain ⟨hYi, hXi⟩ := inside_of_A_side F ha
  have hRi : InTriangle R C B L := by
    refine ⟨hR₀, hBLR, ?_⟩
    rw [sarea_swap₁₂ C L R]
    exact neg_pos.mpr hCLR
  let f : Fin 6 → Fin 10 :=
    ![2, 1, freeIndex a, freeIndex y, freeIndex x, freeIndex c]
  have hf : Function.Injective f := by
    rw [← List.nodup_ofFn]
    simp [f, List.ofFn_succ, free_injective.eq_iff, (free_anchors _).2.1, (free_anchors _).2.2]
    exact ⟨⟨hYL.symm, hXL.symm, hLR⟩, ⟨F.xy.symm, hYR⟩, hXR⟩
  have hd : Distributed C B L Y X R := distributed_of_actual_inside F.square F.floor f hf
    (fun i => by fin_cases i; exacts [hYi, hXi, hRi])
  have hRY : InTriangle R L C Y := by
    refine ⟨hRi.2.2, ?_, hBLY⟩
    rw [sarea_cycle R C Y, eC]
    exact upper_right_vertex hY hR (hY.trans_le (F.square (freeIndex y)).2.2.2)
      (F.square (freeIndex c)).2.1
  have hYX : InTriangle Y B L X := by
    have n1 : sarea X C Y ≠ 0 := sarea_ne_zero_of_min_pos hposit (freeIndex x) 2 (freeIndex y)
      (free_anchors x).2.2.symm (free_anchors y).2.2 (free_injective.ne F.xy)
    have n2 : sarea X B Y ≠ 0 := sarea_ne_zero_of_min_pos hposit (freeIndex x) 1 (freeIndex y)
      (free_anchors x).2.1.symm (free_anchors y).2.1 (free_injective.ne F.xy)
    have n3 : sarea X L Y ≠ 0 := sarea_ne_zero_of_min_pos hposit (freeIndex x) (freeIndex a) (freeIndex y)
      (free_injective.ne hXL) (free_injective.ne hYL.symm) (free_injective.ne F.xy)
    rcases fan_cases hXi hYi n1 n2 n3 with h | h | h
    · have g₁ := sarea_add_sarea_add_sarea C B X Y
      have g₂ := sarea_add_sarea_add_sarea C B Y X
      linarith only [h.2.1, h.2.2, F.innerX.2.1, F.innerX.2.2, g₁, g₂]
    · exact h
    · exact (hd.2.2.2.2.1.2.2 ⟨Or.inl (inTri_trans hRY h), Or.inl h⟩).elim
  exact ⟨hRi, hd, hYX⟩

/-- The BCY upper point also lies on the positive side of the chord of an
A-side/C-side lower pair. -/
theorem mixed_X_positive {P : Fin 10 → Point} {x y z a c : Fin 7}
    (F : FanGeometry P x y z) (ha : a ∈ lowerA P y) (hc : c ∈ lowerC P y) :
    0 < sarea (P (freeIndex x)) (P (freeIndex a)) (P (freeIndex c)) := by
  let X := P (freeIndex x)
  let Y := P (freeIndex y)
  let L := P (freeIndex a)
  let R := P (freeIndex c)
  let B := P 1
  let C := P 2
  have eB : B = (0, 1) := F.anchorB
  have eC : C = (1, 1) := F.anchorC
  have hx : x ∈ upperPoints P := by simp [F.upper]
  have hy : y ∈ upperPoints P := by simp [F.upper]
  have hX : X.1 < X.2 := hx
  have hY : Y.1 < Y.2 := hy
  have hL : L.2 < L.1 := ha.1
  have hR : R.2 < R.1 := hc.1
  have hXR : x ≠ c := (upper_lower_ne hc.1 hx).symm
  have hYR : y ≠ c := (upper_lower_ne hc.1 hy).symm
  have hXL : x ≠ a := (upper_lower_ne ha.1 hx).symm
  have hYL : y ≠ a := (upper_lower_ne ha.1 hy).symm
  have hLR : a ≠ c := by
    rintro rfl
    exact lt_asymm ha.2 hc.2
  have hposit := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 93 / 2000) F.floor
  have nB : sarea B X R ≠ 0 := sarea_ne_zero_of_min_pos hposit 1 (freeIndex x) (freeIndex c)
    (free_anchors x).2.1 (free_injective.ne hXR) (free_anchors c).2.1
  have hBLR : 0 < sarea B L R := mixed_bray F ha hc
  have hBLY : 0 < sarea Y L R := mixed_Y_positive F ha hc
  have hBLX : 0 < sarea B L X := left_of_X F ha
  have cycle₂ (a b c : Point) : sarea c a b = sarea a b c :=
    (sarea_cycle b c a).trans (sarea_cycle a b c)
  change 0 < sarea X L R
  rcases nB.lt_or_gt with hBXR | hBXR
  swap
  · rw [eB] at hBLR hBLX
    rw [← sarea_cycle X L R]
    have hlast : 0 < sarea R (0, 1) X := by rw [cycle₂ (0, 1) X R, ← eB]; exact hBXR
    exact (inside_wedge hL hR hX hBLR hBLX hlast).2.1
  have nC : sarea C L R ≠ 0 := sarea_ne_zero_of_min_pos hposit 2 (freeIndex a) (freeIndex c)
    (free_anchors a).2.2 (free_injective.ne hLR) (free_anchors c).2.2
  have at_height (V : Point) : sarea C B V = 1 - V.2 := by rw [eC, eB]; unfold sarea; ring
  have hCBX : 0 < sarea C B X := (inside_of_A_side F ha).2.1
  have hR₀ : 0 < sarea C B R := by
    rw [at_height]
    linarith only [hR, (F.square (freeIndex c)).2.1]
  rcases nC.lt_or_gt with hCLR | hCLR
  swap
  · have hXright : X.1 < 1 := hX.trans_le (F.square (freeIndex x)).2.2.2
    have hXinside : InTriangle X C B R := by
      refine ⟨hCBX, ?_, ?_⟩
      · rw [sarea_swap₂₃ B X R]; exact neg_pos.mpr hBXR
      · rw [eC]
        exact upper_right_vertex hX hR hXright (F.square (freeIndex c)).2.1
    rw [← sarea_cycle X L R]
    apply line_positive_of_inside (inTri_rot hXinside)
    · rw [sarea_cycle B L R]; exact hBLR.le
    · rw [sarea_self₂₃]
    · rw [sarea_cycle C L R]; exact hCLR
  obtain ⟨hRi, hd, hYX⟩ := negative_C_fan F ha hc hCLR
  have hXi := (inside_of_A_side F ha).2
  have hRX : InTriangle R L C X := by
    have n1 : sarea X C R ≠ 0 := sarea_ne_zero_of_min_pos hposit (freeIndex x) 2 (freeIndex c)
      (free_anchors x).2.2.symm (free_anchors c).2.2 (free_injective.ne hXR)
    have n2 : sarea X B R ≠ 0 := by rw [sarea_swap₁₂ B X R]; exact neg_ne_zero.mpr nB
    have n3 : sarea X L R ≠ 0 := sarea_ne_zero_of_min_pos hposit (freeIndex x) (freeIndex a) (freeIndex c)
      (free_injective.ne hXL) (free_injective.ne hLR) (free_injective.ne hXR)
    rcases fan_cases hXi hRi n1 n2 n3 with h | h | h
    · have c0 : 0 ≤ sarea (0, 0) (1, 1) C := by rw [eC, sarea_self₂₃]
      have b0 : 0 < sarea (0, 0) (1, 1) B := by rw [eB, diagonal]; norm_num
      have x0 : 0 ≤ sarea (0, 0) (1, 1) X := by rw [diagonal]; linarith only [hX]
      have bad := line_positive_of_inside (inTri_rot (inTri_rot h)) x0 c0 b0
      rw [diagonal] at bad
      linarith only [bad, hR]
    · exact (hd.2.2.2.2.1.2.1 ⟨Or.inl h, Or.inl hYX⟩).elim
    · exact h
  exact hRX.2.2


/-- The ABY upper point is on the same positive side of the mixed lower
chord, by reflecting the BCY result. -/
theorem mixed_Z_positive {P : Fin 10 → Point} {x y z a c : Fin 7}
    (F : FanGeometry P x y z) (ha : a ∈ lowerA P y) (hc : c ∈ lowerC P y) :
    0 < sarea (P (freeIndex z)) (P (freeIndex a)) (P (freeIndex c)) := by
  obtain ⟨Q, F', eA, eC, ef⟩ := mirror_fan F
  have hp := mixed_X_positive F' (eA ▸ hc) (eC ▸ ha)
  rw [ef z, ef c, ef a] at hp
  convert hp using 1
  unfold sarea
  ring

/-- The remaining inside relations for the upper mesh, in the CCW
order C, B, A. -/
theorem full_upper_mesh {P : Fin 10 → Point} {x y z : Fin 7} (F : FanGeometry P x y z) :
    MeshLabelled (P 2) (P 1) (P 0) (P (freeIndex z)) (P (freeIndex y)) (P (freeIndex x)) := by
  let f : Fin 6 → Fin 10 := ![2, 1, 0, freeIndex z, freeIndex y, freeIndex x]
  have hf : Function.Injective f := by
    rw [← List.nodup_ofFn]
    simp [f, List.ofFn_succ, free_injective.eq_iff, (free_anchors _).1,
      (free_anchors _).2.1, (free_anchors _).2.2, F.yz.symm, F.xz.symm, F.xy.symm]
  have hY := inTri_rot F.outerY
  have hX := inTri_trans F.innerX hY
  have hZ := inTri_rot (inTri_rot (inTri_trans F.innerZ (inTri_rot hY)))
  have hd := distributed_of_actual_inside F.square F.floor f hf
    (fun i => by fin_cases i; exacts [hZ, hY, hX])
  have hm : 93 / 2000 ≤
      minTriangleArea ![P 2, P 1, P 0, P (freeIndex z), P (freeIndex y), P (freeIndex x)] :=
    min_sub F.floor _ f (by decide) hf (fun i => by fin_cases i <;> rfl)
  exact meshLabelled_of_distributed _ _ _ _ _ _ (inTri_pos hY) hd
    (lt_of_lt_of_le (by norm_num) hm) (Or.inl F.innerX) (Or.inl F.innerZ)

/-- The upper chord ZX has every lower point in its negative half-plane. -/
theorem upper_chord_negative {P : Fin 10 → Point} {x y z i : Fin 7}
    (F : FanGeometry P x y z) (hi : i ∈ lowerPoints P) :
    sarea (P (freeIndex z)) (P (freeIndex x)) (P (freeIndex i)) < 0 := by
  let Z := P (freeIndex z)
  let X := P (freeIndex x)
  let L := P (freeIndex i)
  have m := mesh_ccw (inTri_pos (inTri_rot F.outerY)) (full_upper_mesh F)
  have hA : sarea Z X (0, 0) < 0 := by
    rw [← F.anchorA, sarea_cycle (P 0) Z X, sarea_swap₂₃ (P 0) X Z]
    exact neg_neg_of_pos m.2.2.2.2.2.2.2.2.2.2.2.2
  have hC : sarea Z X (1, 1) < 0 := by
    rw [← F.anchorC, sarea_cycle (P 2) Z X, sarea_swap₂₃ (P 2) X Z]
    exact neg_neg_of_pos m.2.2.2.2.2.2.2.1
  have hB : 0 < sarea Z X (0, 1) := by
    rw [← F.anchorB, sarea_cycle (P 1) Z X]
    exact m.2.2.2.2.1
  have hD : sarea Z X (1, 0) < 0 := by
    have e : sarea Z X (1, 0) = sarea Z X (0, 0) + sarea Z X (1, 1) - sarea Z X (0, 1) := by
      unfold sarea
      ring
    linarith only [e, hA, hB, hC]
  have e : sarea Z X L =
      (1 - L.1) * sarea Z X (0, 0) + (L.1 - L.2) * sarea Z X (1, 0) + L.2 * sarea Z X (1, 1) := by
    unfold sarea
    ring
  have hgap : 0 < L.1 - L.2 := sub_pos.mpr hi
  rw [e]
  linarith only [mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr (F.square (freeIndex i)).2.1) hA.le,
    mul_neg_of_pos_of_neg hgap hD,
    mul_nonpos_of_nonneg_of_nonpos (F.square (freeIndex i)).2.2.1 hC.le]

end Heilbronn.Ten.Corners.U3ThreeSide
