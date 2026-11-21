module

public import Heilbronn.Ten.Corners.U3ThreeSide.Bounds

/-!
# Conditional containments for the three/one sign catalogue
-/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.Corners.U3ThreeSide

open U3 ThreeCorners Nine.CornerFamilies

local notation "σ" => ((93 : ℝ) / 1000)
local notation "t" => ((93 : ℝ) / 2000)

/-- A fourth actual interior point violates the global occupancy bound. -/
theorem no_four_actual_inside {P : Fin 10 → Point} {x y z : Fin 7} (F : FanGeometry P x y z)
    {a b c : Fin 10} (f : Fin 4 → Fin 10) (hf : Function.Injective f)
    (h : ∀ i, InTriangle (P (f i)) (P a) (P b) (P c)) : False := by
  have hccw := inTri_pos (h 0)
  have hcap := TriangleOccupancy.ncard_inside_le_three F.square F.floor hccw
  have hfsub : Set.range f ⊆ {i | InTriangle (P i) (P a) (P b) (P c)} := by
    rintro _ ⟨i, rfl⟩
    exact h i
  have hcard : (Set.range f).ncard = 4 := by
    rw [Set.ncard_range_of_injective hf]
    norm_num
  have := Set.ncard_le_ncard hfsub
  omega

/-- Three actual interior points force the doubled area used in the rows. -/
theorem three_actual_inside_floor {P : Fin 10 → Point} {x y z : Fin 7} (F : FanGeometry P x y z)
    (f : Fin 6 → Fin 10) (hf : Function.Injective f)
    (h : ∀ i : Fin 3, InTriangle (P (f (Fin.natAdd 3 i))) (P (f 0)) (P (f 1)) (P (f 2))) :
    (823 / 1000 : ℝ) ≤ sarea (P (f 0)) (P (f 1)) (P (f 2)) := by
  have hmin : t ≤ minTriangleArea ![P (f 0), P (f 1), P (f 2), P (f 3), P (f 4), P (f 5)] :=
    min_sub F.floor _ f (by decide) hf (fun i => by fin_cases i <;> rfl)
  have hlow := sixPointTriangularHullTheorem _ _ _ _ _ _
    (Or.inl (h 0)) (Or.inl (h 1)) (Or.inl (h 2)) t hmin
  rw [triangleArea_eq, abs_of_pos (inTri_pos (h 0))] at hlow
  have hs : (559 / 250 : ℝ) < Real.sqrt 5 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  linarith only [hlow, hs]

/-- A nonnegative upper point is strictly to the left of the ray from A
to a lower point when judged in the counterclockwise orientation. -/
theorem upper_on_A_ray {U L : Point} (hU : U ∈ unitSquare) (hL : L ∈ unitSquare)
    (hu : U.1 < U.2) (hl : L.2 < L.1) : 0 < sarea (0, 0) L U := by
  have e : sarea (0, 0) L U = L.1 * (U.2 - U.1) + U.1 * (L.1 - L.2) := by
    unfold sarea
    ring
  rw [e]
  exact add_pos_of_pos_of_nonneg (mul_pos (hL.2.2.1.trans_lt hl) (sub_pos.mpr hu))
    (mul_nonneg hU.1 (sub_pos.mpr hl).le)

/-- The B-ray sign puts an upper point inside B-A-L. -/
theorem upper_inside_ABL_of_positive {P : Fin 10 → Point} {x y z u l : Fin 7} (F : FanGeometry P x y z)
    (hu : u ∈ upperPoints P) (hl : l ∈ lowerPoints P)
    (h : 0 < sarea (P 1) (P (freeIndex u)) (P (freeIndex l))) :
    InTriangle (P (freeIndex u)) (P 1) (P 0) (P (freeIndex l)) := by
  have hu' := upper_inside F.square F.anchorA F.anchorB F.anchorC
    (lt_of_lt_of_le (by norm_num) F.floor) hu
  refine ⟨hu'.2.2, ?_, ?_⟩
  · rw [F.anchorA]
    exact upper_on_A_ray (F.square _) (F.square _) hu hl
  · rw [sarea_cycle (P (freeIndex u)) (P (freeIndex l)) (P 1),
      sarea_cycle (P 1) (P (freeIndex u)) (P (freeIndex l))]
    exact h

/-- The reverse B-ray sign puts an upper point inside C-B-L. -/
theorem upper_inside_CBL_of_negative {P : Fin 10 → Point} {x y z u l : Fin 7} (F : FanGeometry P x y z)
    (hu : u ∈ upperPoints P) (hl : l ∈ lowerPoints P)
    (h : sarea (P 1) (P (freeIndex u)) (P (freeIndex l)) < 0) :
    InTriangle (P (freeIndex u)) (P 2) (P 1) (P (freeIndex l)) := by
  have hu' := upper_inside F.square F.anchorA F.anchorB F.anchorC
    (lt_of_lt_of_le (by norm_num) F.floor) hu
  refine ⟨hu'.2.1, ?_, ?_⟩
  · rw [sarea_swap₂₃ (P 1) (P (freeIndex u)) (P (freeIndex l))]
    exact neg_pos.mpr h
  · rw [F.anchorC]
    have hright := (show (P (freeIndex u)).1 < (P (freeIndex u)).2 from hu).trans_le
      (F.square (freeIndex u)).2.2.2
    exact upper_right_vertex hu hl hright (F.square (freeIndex l)).2.1

/-- When mixed lower points have negative A-orientation, the A-side point
lies in B-A-R. -/
theorem lower_inside_ABR_of_negative {P : Fin 10 → Point} {x y z l r : Fin 7} (F : FanGeometry P x y z)
    (hl : l ∈ lowerA P y) (hr : r ∈ lowerC P y)
    (h : sarea (P 0) (P (freeIndex l)) (P (freeIndex r)) < 0) :
    InTriangle (P (freeIndex l)) (P 1) (P 0) (P (freeIndex r)) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [F.anchorB, F.anchorA]
    have hh := (lower_clearances F hl.1).1
    have e : sarea (0, 1) (0, 0) (P (freeIndex l)) = (P (freeIndex l)).1 := by unfold sarea; ring
    rw [e]
    linarith only [hh]
  · rw [sarea_swap₂₃ (P 0) (P (freeIndex l)) (P (freeIndex r))]
    exact neg_pos.mpr h
  · rw [sarea_cycle (P (freeIndex l)) (P (freeIndex r)) (P 1),
      sarea_cycle (P 1) (P (freeIndex l)) (P (freeIndex r))]
    exact mixed_bray F hl hr

private theorem triangle_width_of_one {P : Fin 10 → Point} {x y z l u : Fin 7}
    (F : FanGeometry P x y z)
    (h : InTriangle (P (freeIndex u)) (P 1) (P 0) (P (freeIndex l))) :
    3 * σ ≤ (P (freeIndex l)).1 := by
  have h1 := positive_clearance F 1 0 (freeIndex u) h.1
  have h2 := positive_clearance F 0 (freeIndex l) (freeIndex u) h.2.1
  have h3 := positive_clearance F (freeIndex l) 1 (freeIndex u) h.2.2
  have eq := sarea_add_sarea_add_sarea (P 1) (P 0) (P (freeIndex l)) (P (freeIndex u))
  rw [F.anchorA, F.anchorB, show sarea (0, 1) (0, 0) (P (freeIndex l)) = (P (freeIndex l)).1 by
    unfold sarea; ring] at eq
  simp only [F.anchorA, F.anchorB] at h1 h2 h3
  linarith only [h1, h2, h3, eq]

/-- The positive BZP sign forces the corresponding wide P factor. -/
theorem p_wide {P : Fin 10 → Point} {x y z p : Fin 7} (F : FanGeometry P x y z)
    (hp : p ∈ lowerA P y) (hb : 0 < sarea (P 1) (P (freeIndex z)) (P (freeIndex p))) :
    3 * σ ≤ (P (freeIndex p)).1 :=
  triangle_width_of_one F (upper_inside_ABL_of_positive F (by simp [F.upper]) hp.1 hb)

/-- The negative BXR sign gives the low R factor. -/
theorem r_low {P : Fin 10 → Point} {x y z r : Fin 7} (F : FanGeometry P x y z)
    (hr : r ∈ lowerC P y) (hb : sarea (P 1) (P (freeIndex x)) (P (freeIndex r)) < 0) :
    (P (freeIndex r)).2 ≤ 1 - 3 * σ := by
  have H := upper_inside_CBL_of_negative F (by simp [F.upper]) hr.1 hb
  have h1 := positive_clearance F 2 1 (freeIndex x) H.1
  have h2 := positive_clearance F 1 (freeIndex r) (freeIndex x) H.2.1
  have h3 := positive_clearance F (freeIndex r) 2 (freeIndex x) H.2.2
  have eq := sarea_add_sarea_add_sarea (P 2) (P 1) (P (freeIndex r)) (P (freeIndex x))
  rw [F.anchorC, F.anchorB, show sarea (1, 1) (0, 1) (P (freeIndex r)) = 1 - (P (freeIndex r)).2 by
    unfold sarea; ring] at eq
  simp only [F.anchorB, F.anchorC] at h1 h2 h3
  linarith only [h1, h2, h3, eq]


/-- The sign of a B ray through two distinct actual free points is strict. -/
theorem b_ray_ne {P : Fin 10 → Point} {x y z i j : Fin 7} (F : FanGeometry P x y z) (hij : i ≠ j) :
    sarea (P 1) (P (freeIndex i)) (P (freeIndex j)) ≠ 0 :=
  sarea_ne_zero_of_min_pos (lt_of_lt_of_le (by norm_num) F.floor)
    1 (freeIndex i) (freeIndex j) (free_anchors i).2.1 (free_injective.ne hij) (free_anchors j).2.1

/-- The positive BZQ sign places Z and the retained P inside ABQ. -/
theorem q_wide {P : Fin 10 → Point} {x y z p q : Fin 7} (F : FanGeometry P x y z)
    (H : RetainedPair P y p q) (hb : 0 < sarea (P 1) (P (freeIndex z)) (P (freeIndex q))) :
    (69 / 100 : ℝ) ≤ (P (freeIndex q)).1 := by
  have hz : z ∈ upperPoints P := by simp [F.upper]
  have hi := upper_inside_ABL_of_positive F hz H.q_side.1 hb
  have hp : InTriangle (P (freeIndex p)) (P 1) (P 0) (P (freeIndex q)) := by
    refine ⟨?_, ?_, ?_⟩
    · rw [F.anchorA, F.anchorB]
      have h := (lower_clearances F H.p_side.1).1
      have e : sarea (0, 1) (0, 0) (P (freeIndex p)) = (P (freeIndex p)).1 := by unfold sarea; ring
      rw [e]
      linarith only [h]
    · rw [sarea_swap₂₃ (P 0) (P (freeIndex p)) (P (freeIndex q)), F.anchorA]
      linarith only [H.a_sign]
    · rw [sarea_cycle (P (freeIndex p)) (P (freeIndex q)) (P 1),
        sarea_cycle (P 1) (P (freeIndex p)) (P (freeIndex q)), F.anchorB]
      linarith only [H.pair_order.atB]
  have hqp : q ≠ p := by
    rintro rfl
    have g := H.pair_order.gap
    linarith only [g]
  have hqz := upper_lower_ne H.q_side.1 hz
  have hpz := upper_lower_ne H.p_side.1 hz
  let f : Fin 5 → Fin 10 := ![1, 0, freeIndex q, freeIndex z, freeIndex p]
  have hf : Function.Injective f := by
    rw [← List.nodup_ofFn]
    simp [f, List.ofFn_succ, free_injective.eq_iff, (free_anchors _).1, (free_anchors _).2.1,
      hqp, hqz, hpz.symm]
  have hm : t ≤ minTriangleArea ![P 1, P 0, P (freeIndex q), P (freeIndex z), P (freeIndex p)] :=
    min_sub F.floor _ f (by decide) hf (fun i => by fin_cases i <;> rfl)
  have h := two_ccw (by norm_num) hi hp hm
  rw [F.anchorA, F.anchorB, show sarea (0, 1) (0, 0) (P (freeIndex q)) = (P (freeIndex q)).1 by
    unfold sarea; ring] at h
  have hs : (173 / 100 : ℝ) < Real.sqrt 3 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  linarith only [h, hs]

theorem middle_in_mixed {P : Fin 10 → Point} {x y z a r : Fin 7}
    (F : FanGeometry P x y z) (ha : a ∈ lowerA P y) (hr : r ∈ lowerC P y) :
    InTriangle (P (freeIndex y)) (P 1) (P (freeIndex a)) (P (freeIndex r)) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [sarea_swap₂₃ (P 1) (P (freeIndex y)) (P (freeIndex a))]
    exact neg_pos.mpr ha.2
  · rw [sarea_cycle (P (freeIndex y)) (P (freeIndex a)) (P (freeIndex r))]
    exact mixed_Y_positive F ha hr
  · rw [sarea_cycle (P (freeIndex y)) (P (freeIndex r)) (P 1),
      sarea_cycle (P 1) (P (freeIndex y)) (P (freeIndex r))]
    exact hr.2

private theorem x_in_mixed_of_positive {P : Fin 10 → Point} {x y z a r : Fin 7}
    (F : FanGeometry P x y z) (ha : a ∈ lowerA P y) (hr : r ∈ lowerC P y)
    (h : 0 < sarea (P 1) (P (freeIndex x)) (P (freeIndex r))) :
    InTriangle (P (freeIndex x)) (P 1) (P (freeIndex a)) (P (freeIndex r)) := by
  refine ⟨left_of_X F ha, ?_, ?_⟩
  · rw [sarea_cycle (P (freeIndex x)) (P (freeIndex a)) (P (freeIndex r))]
    exact mixed_X_positive F ha hr
  · rw [sarea_cycle (P (freeIndex x)) (P (freeIndex r)) (P 1),
      sarea_cycle (P 1) (P (freeIndex x)) (P (freeIndex r))]
    exact h

/-- A negative CLR sign places R in CBL with Y and X and forces the
sign implications and height bound listed in Section 7. -/
theorem c_negative {P : Fin 10 → Point} {x y z a r : Fin 7}
    (F : FanGeometry P x y z) (ha : a ∈ lowerA P y) (hr : r ∈ lowerC P y)
    (hCLR : sarea (P 2) (P (freeIndex a)) (P (freeIndex r)) < 0) :
    0 < sarea (P 1) (P (freeIndex z)) (P (freeIndex a)) ∧
      sarea (P 1) (P (freeIndex x)) (P (freeIndex r)) < 0 ∧
      sarea (P (freeIndex y)) (P (freeIndex x)) (P (freeIndex a)) < 0 ∧
      (P (freeIndex a)).2 ≤ 177 / 1000 := by
  have hx : x ∈ upperPoints P := by simp [F.upper]
  have hy : y ∈ upperPoints P := by simp [F.upper]
  have hz : z ∈ upperPoints P := by simp [F.upper]
  obtain ⟨hR, hd, hYX⟩ := negative_C_fan F ha hr hCLR
  obtain ⟨hY, hX⟩ := inside_of_A_side F ha
  have nay := upper_lower_ne ha.1 hy
  have nax := upper_lower_ne ha.1 hx
  have naz := upper_lower_ne ha.1 hz
  have nry := upper_lower_ne hr.1 hy
  have nrx := upper_lower_ne hr.1 hx
  have nrz := upper_lower_ne hr.1 hz
  have nar : a ≠ r := by
    rintro rfl
    exact lt_asymm ha.2 hr.2
  have hp : 0 < sarea (P 1) (P (freeIndex z)) (P (freeIndex a)) := by
    rcases (b_ray_ne F naz.symm).lt_or_gt with hs | hs
    · have hZ := upper_inside_CBL_of_negative F hz ha.1 hs
      let v : Fin 4 → Fin 10 := ![freeIndex y, freeIndex x, freeIndex z, freeIndex r]
      have hv : Function.Injective v := by
        rw [← List.nodup_ofFn]
        simp [v, List.ofFn_succ, free_injective.eq_iff, F.xy.symm, F.xz, F.yz,
          nry.symm, nrx.symm, nrz.symm]
      exact (no_four_actual_inside F v hv (fun i => by fin_cases i; exacts [hY, hX, hZ, hR])).elim
    · exact hs
  have hxr : sarea (P 1) (P (freeIndex x)) (P (freeIndex r)) < 0 := by
    rcases (b_ray_ne F nrx.symm).lt_or_gt with hs | hs
    · exact hs
    · have hYr := middle_in_mixed F ha hr
      have hXr := x_in_mixed_of_positive F ha hr hs
      exact (hd.2.2.2.2.2.2.1 ⟨Or.inl hYr, Or.inl hXr⟩).elim
  have hyl : sarea (P (freeIndex y)) (P (freeIndex x)) (P (freeIndex a)) < 0 := by
    have h := hYX.2.1
    rw [sarea_swap₁₃ (P (freeIndex y)) (P (freeIndex x)) (P (freeIndex a))] at h
    exact neg_pos.mp h
  let f : Fin 6 → Fin 10 := ![2, 1, freeIndex a, freeIndex y, freeIndex x, freeIndex r]
  have hf : Function.Injective f := by
    rw [← List.nodup_ofFn]
    simp [f, List.ofFn_succ, free_injective.eq_iff, (free_anchors _).2.1, (free_anchors _).2.2,
      nay, nax, nar, F.xy.symm, nry.symm, nrx.symm]
  have hflo := three_actual_inside_floor F f hf (fun i => by fin_cases i; exacts [hY, hX, hR])
  change (823 / 1000 : ℝ) ≤ sarea (P 2) (P 1) (P (freeIndex a)) at hflo
  rw [F.anchorC, F.anchorB, show sarea (1, 1) (0, 1) (P (freeIndex a)) = 1 - (P (freeIndex a)).2 by
    unfold sarea; ring] at hflo
  exact ⟨hp, hxr, hyl, by linarith only [hflo]⟩


/-- A point in the fan opposite B has strictly smaller diagonal height
than the interior vertex. -/
private theorem height_lt_of_diagonal_fan {L C Y U : Point}
    (h : InTriangle U L C Y) (hl : L.2 ≤ L.1) (hc : C.2 = C.1) (hy : Y.1 < Y.2) :
    U.2 - U.1 < Y.2 - Y.1 := by
  have e := line_affine_identity L C Y U (0, 0) (1, 1)
  simp only [diagonal, hc, sub_self, mul_zero, add_zero] at e
  have hsum := sarea_add_sarea_add_sarea L C Y U
  have hd : 0 < sarea L C Y - sarea L C U := by linarith only [hsum, h.2.1, h.2.2]
  have htt := mul_pos hd (sub_pos.mpr hy)
  by_contra! hnot
  linarith only [htt, e,
    mul_nonpos_of_nonneg_of_nonpos h.2.1.le (sub_nonpos.mpr hl),
    mul_le_mul_of_nonneg_left hnot (inTri_pos h).le]

/-- A negative BZL sign puts the three upper vertices in CBL. They form
a distributed mesh with Y in the middle and with X and Z on opposite
sides of BY. -/
theorem bz_negative {P : Fin 10 → Point} {x y z a : Fin 7}
    (F : FanGeometry P x y z) (ha : a ∈ lowerA P y)
    (hs : sarea (P 1) (P (freeIndex z)) (P (freeIndex a)) < 0) :
    0 < sarea (P (freeIndex y)) (P (freeIndex x)) (P (freeIndex a)) ∧
      0 < sarea (P (freeIndex y)) (P (freeIndex z)) (P (freeIndex a)) ∧
      (P (freeIndex a)).2 ≤ 177 / 1000 := by
  let X := P (freeIndex x)
  let Y := P (freeIndex y)
  let Z := P (freeIndex z)
  let L := P (freeIndex a)
  let B := P 1
  let C := P 2
  have hx : x ∈ upperPoints P := by simp [F.upper]
  have hy : y ∈ upperPoints P := by simp [F.upper]
  have hz : z ∈ upperPoints P := by simp [F.upper]
  have naz := upper_lower_ne ha.1 hz
  have nay := upper_lower_ne ha.1 hy
  have nax := upper_lower_ne ha.1 hx
  have hpos := lt_of_lt_of_le (by norm_num : (0 : ℝ) < t) F.floor
  have hZ := upper_inside_CBL_of_negative F hz ha.1 hs
  obtain ⟨hY, hX⟩ := inside_of_A_side F ha
  let f : Fin 6 → Fin 10 := ![2, 1, freeIndex a, freeIndex z, freeIndex y, freeIndex x]
  have hf : Function.Injective f := by
    rw [← List.nodup_ofFn]
    simp [f, List.ofFn_succ, free_injective.eq_iff, (free_anchors _).2.1, (free_anchors _).2.2,
      nax, nay, naz, F.yz.symm, F.xz.symm, F.xy.symm]
  have hd : Distributed C B L Z Y X := distributed_of_actual_inside F.square F.floor f hf
    (fun i => by fin_cases i; exacts [hZ, hY, hX])
  have zFan : InTriangle Z B L Y := by
    have nC : sarea Y C Z ≠ 0 := sarea_ne_zero_of_min_pos hpos _ 2 _
      (free_anchors y).2.2.symm (free_anchors z).2.2 (free_injective.ne F.yz)
    have nB : sarea Y B Z ≠ 0 := sarea_ne_zero_of_min_pos hpos _ 1 _
      (free_anchors y).2.1.symm (free_anchors z).2.1 (free_injective.ne F.yz)
    have nL : sarea Y L Z ≠ 0 := sarea_ne_zero_of_min_pos hpos _ _ _
      (free_injective.ne nay.symm) (free_injective.ne naz) (free_injective.ne F.yz)
    rcases fan_cases hY hZ nC nB nL with h | h | h
    · exact (hd.2.2.2.2.1.1 ⟨Or.inl F.innerX, Or.inl h⟩).elim
    · exact h
    · have hC : C.2 = C.1 := by unfold C; rw [F.anchorC]
      have hh := height_lt_of_diagonal_fan h (show L.2 ≤ L.1 from (show L.2 < L.1 from ha.1).le)
        hC (show Y.1 < Y.2 from hy)
      exact (not_lt_of_ge (F.least z hz) hh).elim
  have hm : t ≤ minTriangleArea ![C, B, L, Z, Y, X] :=
    min_sub F.floor _ f (by decide) hf (fun i => by fin_cases i <;> rfl)
  have m := meshLabelled_of_distributed C B L Z Y X (inTri_pos hY) hd
    (lt_of_lt_of_le (by norm_num) hm) (Or.inl F.innerX) (Or.inl zFan)
  have hsign := mesh_ccw (inTri_pos hY) m
  have h1 : 0 < sarea Y X L := by
    rw [sarea_cycle L Y X]
    exact hsign.2.2.2.2.2.2.2.2.2.1
  have h2 : 0 < sarea Y Z L := by
    rw [sarea_cycle L Y Z]
    exact hsign.2.2.2.2.2.1
  have hlow := three_actual_inside_floor F f hf (fun i => by fin_cases i; exacts [hZ, hY, hX])
  change (823 / 1000 : ℝ) ≤ sarea (P 2) (P 1) L at hlow
  rw [F.anchorC, F.anchorB, show sarea (1, 1) (0, 1) L = 1 - L.2 by unfold sarea; ring] at hlow
  exact ⟨h1, h2, by linarith only [hlow]⟩

/-- The Z sign on the retained pair follows when BZP is negative. -/
theorem zpq_of_bz_negative {P : Fin 10 → Point} {x y z p q : Fin 7}
    (F : FanGeometry P x y z) (H : RetainedPair P y p q)
    (hp : sarea (P 1) (P (freeIndex z)) (P (freeIndex p)) < 0) :
    0 < sarea (P (freeIndex z)) (P (freeIndex p)) (P (freeIndex q)) := by
  let Z := P (freeIndex z)
  let L := P (freeIndex p)
  let R := P (freeIndex q)
  have hz : z ∈ upperPoints P := by simp [F.upper]
  have Bsign : 0 < sarea (P 1) L R := by rw [F.anchorB]; linarith only [H.pair_order.atB]
  have Csign : 0 < sarea (P 2) L R := by rw [F.anchorC]; linarith only [H.pair_order.atC]
  have hqz := upper_lower_ne H.q_side.1 hz
  rcases (b_ray_ne F hqz.symm).lt_or_gt with hq | hq
  · have hZ := upper_inside_CBL_of_negative F hz H.q_side.1 hq
    change 0 < sarea Z L R
    rw [← sarea_cycle Z L R]
    apply line_positive_of_inside (inTri_rot (inTri_rot hZ))
    · rw [sarea_self₂₃]
    · rw [sarea_cycle (P 2) L R]; exact Csign.le
    · rw [sarea_cycle (P 1) L R]; exact Bsign
  · have hleft : 0 < sarea (0, 1) L Z := by
      rw [← F.anchorB, sarea_swap₂₃ (P 1) Z L]
      exact neg_pos.mpr hp
    have hright : 0 < sarea R (0, 1) Z := by
      rw [← F.anchorB, sarea_cycle Z R (P 1), sarea_cycle (P 1) Z R]
      exact hq
    rw [F.anchorB] at Bsign
    change 0 < sarea Z L R
    rw [← sarea_cycle Z L R]
    exact (inside_wedge H.p_side.1 H.q_side.1 hz Bsign hleft hright).2.1

end Heilbronn.Ten.Corners.U3ThreeSide
