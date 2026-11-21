module

public import Heilbronn.Ten.Corners.U3ThreeSide.ConditionalGeometry

/-!
# The remaining BXR and APR implications
-/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.Corners.U3ThreeSide

open U3 ThreeCorners Nine.CornerFamilies

local notation "t" => ((93 : ℝ) / 2000)

/-- Strict composition of rays about a point on the top side. -/
theorem top_ray_chain {B X Y Z : Point} (hB : B.2 = 1)
    (hx : X.2 < 1) (hy : Y.2 ≤ 1) (hz : Z.2 ≤ 1)
    (hxy : 0 < sarea B X Y) (hyz : 0 < sarea B Y Z) : 0 < sarea B X Z := by
  have e : (1 - Y.2) * sarea B X Z =
      (1 - X.2) * sarea B Y Z + (1 - Z.2) * sarea B X Y := by
    unfold sarea
    rw [hB]
    ring
  by_contra! hn
  linarith only [e, mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hy) hn,
    mul_pos (sub_pos.mpr hx) hyz, mul_nonneg (sub_nonneg.mpr hz) hxy.le]

/-- The ABY upper point precedes all C-side lower points in B-ray order. -/
theorem bzr_positive {P : Fin 10 → Point} {x y z r : Fin 7}
    (F : FanGeometry P x y z) (hr : r ∈ lowerC P y) :
    0 < sarea (P 1) (P (freeIndex z)) (P (freeIndex r)) := by
  have hZY : 0 < sarea (P 1) (P (freeIndex z)) (P (freeIndex y)) := by
    rw [sarea_cycle (P (freeIndex y)) (P 1) (P (freeIndex z))]
    exact F.innerZ.2.2
  have hz : z ∈ upperPoints P := by simp [F.upper]
  have hz' := upper_inside F.square F.anchorA F.anchorB F.anchorC
    (lt_of_lt_of_le (by norm_num) F.floor) hz
  have hh := hz'.2.1
  rw [F.anchorB, F.anchorC] at hh
  have e : sarea (1, 1) (0, 1) (P (freeIndex z)) = 1 - (P (freeIndex z)).2 := by unfold sarea; ring
  rw [e] at hh
  apply top_ray_chain (show (P 1).2 = 1 by rw [F.anchorB])
    (by linarith only [hh]) (F.square (freeIndex y)).2.2.2 (F.square (freeIndex r)).2.2.2 hZY hr.2

private theorem a_ray_ne {P : Fin 10 → Point} {x y z a r : Fin 7}
    (F : FanGeometry P x y z) (h : a ≠ r) :
    sarea (P 0) (P (freeIndex a)) (P (freeIndex r)) ≠ 0 :=
  sarea_ne_zero_of_min_pos (lt_of_lt_of_le (by norm_num) F.floor) 0 (freeIndex a) (freeIndex r)
    (free_anchors a).1 (free_injective.ne h) (free_anchors r).1

/-- The C-ray sign for two distinct actual free points is strict. -/
theorem c_ray_ne {P : Fin 10 → Point} {x y z a r : Fin 7}
    (F : FanGeometry P x y z) (h : a ≠ r) :
    sarea (P 2) (P (freeIndex a)) (P (freeIndex r)) ≠ 0 :=
  sarea_ne_zero_of_min_pos (lt_of_lt_of_le (by norm_num) F.floor) 2 (freeIndex a) (freeIndex r)
    (free_anchors a).2.2 (free_injective.ne h) (free_anchors r).2.2

/-- Distinct sides of BY give distinct labels. -/
theorem mixed_ne {P : Fin 10 → Point} {y a r : Fin 7}
    (ha : a ∈ lowerA P y) (hr : r ∈ lowerC P y) : a ≠ r := by
  rintro rfl
  exact lt_asymm ha.2 hr.2

/-- A positive BXR sign forces all the upper points into ABR. -/
theorem bx_positive {P : Fin 10 → Point} {x y z p q r : Fin 7}
    (F : FanGeometry P x y z) (H : RetainedPair P y p q) (hr : r ∈ lowerC P y)
    (hb : 0 < sarea (P 1) (P (freeIndex x)) (P (freeIndex r))) :
    0 < sarea (P 0) (P (freeIndex p)) (P (freeIndex r)) ∧
      0 < sarea (P 2) (P (freeIndex p)) (P (freeIndex r)) ∧
      0 < sarea (P 2) (P (freeIndex q)) (P (freeIndex r)) ∧
      sarea (P (freeIndex y)) (P (freeIndex z)) (P (freeIndex r)) < 0 ∧
      sarea (P (freeIndex y)) (P (freeIndex x)) (P (freeIndex r)) < 0 ∧
      (823 / 1000 : ℝ) ≤ (P (freeIndex r)).1 := by
  obtain ⟨hY, hZ⟩ := inside_of_C_side F hr
  have hx : x ∈ upperPoints P := by simp [F.upper]
  have hy : y ∈ upperPoints P := by simp [F.upper]
  have hz : z ∈ upperPoints P := by simp [F.upper]
  have hX := upper_inside_ABL_of_positive F hx hr.1 hb
  have npx := upper_lower_ne H.p_side.1 hx
  have npy := upper_lower_ne H.p_side.1 hy
  have npz := upper_lower_ne H.p_side.1 hz
  have nrx := upper_lower_ne hr.1 hx
  have nry := upper_lower_ne hr.1 hy
  have nrz := upper_lower_ne hr.1 hz
  have hA : 0 < sarea (P 0) (P (freeIndex p)) (P (freeIndex r)) := by
    rcases (a_ray_ne F (mixed_ne H.p_side hr)).lt_or_gt with h | h
    · have hp := lower_inside_ABR_of_negative F H.p_side hr h
      let g : Fin 4 → Fin 10 := ![freeIndex y, freeIndex z, freeIndex x, freeIndex p]
      have hg : Function.Injective g := by
        rw [← List.nodup_ofFn]
        simp [g, List.ofFn_succ, free_injective.eq_iff, F.yz, F.xy.symm, F.xz.symm,
          npx.symm, npy.symm, npz.symm]
      exact (no_four_actual_inside F g hg (fun j => by fin_cases j; exacts [hY, hZ, hX, hp])).elim
    · exact h
  have hC {a : Fin 7} (ha : a ∈ lowerA P y) : 0 < sarea (P 2) (P (freeIndex a)) (P (freeIndex r)) := by
    rcases (c_ray_ne F (mixed_ne ha hr)).lt_or_gt with h | h
    · exact (not_lt_of_gt hb (c_negative F ha hr h).2.1).elim
    · exact h
  obtain ⟨Q, F', haQ, -, ef⟩ := mirror_fan F
  have mirroredB : sarea (Q 1) (Q (freeIndex x)) (Q (freeIndex r)) =
      -sarea (P 1) (P (freeIndex x)) (P (freeIndex r)) := by
    rw [F'.anchorB, F.anchorB, ef, ef]
    unfold sarea
    ring
  have hsign := bz_negative F' (haQ ▸ hr) (by rw [mirroredB]; exact neg_neg_of_pos hb)
  have reflect (i j k : Fin 7) : sarea (Q (freeIndex i)) (Q (freeIndex j)) (Q (freeIndex k)) =
      -sarea (P (freeIndex i)) (P (freeIndex j)) (P (freeIndex k)) := by
    rw [ef i, ef j, ef k]
    unfold sarea
    ring
  have hYZ : sarea (P (freeIndex y)) (P (freeIndex z)) (P (freeIndex r)) < 0 := by
    have h := hsign.1
    rwa [reflect, neg_pos] at h
  have hYX : sarea (P (freeIndex y)) (P (freeIndex x)) (P (freeIndex r)) < 0 := by
    have h := hsign.2.1
    rwa [reflect, neg_pos] at h
  let f : Fin 6 → Fin 10 := ![1, 0, freeIndex r, freeIndex y, freeIndex z, freeIndex x]
  have hf : Function.Injective f := by
    rw [← List.nodup_ofFn]
    simp [f, List.ofFn_succ, free_injective.eq_iff, (free_anchors _).1, (free_anchors _).2.1,
      nrx, nry, nrz, F.yz, F.xy.symm, F.xz.symm]
  have h := three_actual_inside_floor F f hf (fun j => by fin_cases j; exacts [hY, hZ, hX])
  change (823 / 1000 : ℝ) ≤ sarea (P 1) (P 0) (P (freeIndex r)) at h
  rw [F.anchorA, F.anchorB, show sarea (0, 1) (0, 0) (P (freeIndex r)) = (P (freeIndex r)).1 by
    unfold sarea; ring] at h
  exact ⟨hA, hC H.p_side, hC H.q_side, hYZ, hYX, h⟩

/-- A negative APR sign places P inside ABR with Y and Z and forces
the remaining signs and the width of R. -/
theorem ap_negative {P : Fin 10 → Point} {x y z p q r : Fin 7}
    (F : FanGeometry P x y z) (H : RetainedPair P y p q) (hr : r ∈ lowerC P y)
    (ha : sarea (P 0) (P (freeIndex p)) (P (freeIndex r)) < 0) :
    sarea (P 1) (P (freeIndex x)) (P (freeIndex r)) < 0 ∧
      0 < sarea (P 1) (P (freeIndex z)) (P (freeIndex p)) ∧
      0 < sarea (P (freeIndex y)) (P (freeIndex z)) (P (freeIndex r)) ∧
      (823 / 1000 : ℝ) ≤ (P (freeIndex r)).1 := by
  let L := P (freeIndex p)
  let R := P (freeIndex r)
  let Y := P (freeIndex y)
  let Z := P (freeIndex z)
  let B := P 1
  let A := P 0
  have hp := lower_inside_ABR_of_negative F H.p_side hr ha
  obtain ⟨hY, hZ⟩ := inside_of_C_side F hr
  have hx : x ∈ upperPoints P := by simp [F.upper]
  have hy : y ∈ upperPoints P := by simp [F.upper]
  have hz : z ∈ upperPoints P := by simp [F.upper]
  have npy := upper_lower_ne H.p_side.1 hy
  have npz := upper_lower_ne H.p_side.1 hz
  have nrx := upper_lower_ne hr.1 hx
  have nry := upper_lower_ne hr.1 hy
  have nrz := upper_lower_ne hr.1 hz
  have nrp := (mixed_ne H.p_side hr).symm
  have hp0 := lt_of_lt_of_le (by norm_num : (0 : ℝ) < t) F.floor
  let f : Fin 6 → Fin 10 := ![1, 0, freeIndex r, freeIndex p, freeIndex y, freeIndex z]
  have hf : Function.Injective f := by
    rw [← List.nodup_ofFn]
    simp [f, List.ofFn_succ, free_injective.eq_iff, (free_anchors _).1, (free_anchors _).2.1,
      nrp, nry, nrz, npy, npz, F.yz]
  have hi (i : Fin 3) : InTriangle (P (f (Fin.natAdd 3 i))) B A R := by
    fin_cases i
    exacts [hp, hY, hZ]
  have hd : Distributed B A R L Y Z := distributed_of_actual_inside F.square F.floor f hf hi
  have hBXR : sarea B (P (freeIndex x)) R < 0 := by
    rcases (b_ray_ne F nrx.symm).lt_or_gt with h | h
    · exact h
    · exact (not_lt_of_gt (bx_positive F H hr h).1 ha).elim
  have hzp : 0 < sarea B Z L := by
    rcases (b_ray_ne F npz.symm).lt_or_gt with h | h
    · have e : 0 < sarea B L Z := by rw [sarea_swap₂₃ B Z L]; exact neg_pos.mpr h
      have hzz : InTriangle Z B L R := by
        refine ⟨e, ?_, ?_⟩
        · rw [sarea_cycle Z L R]; exact mixed_Z_positive F H.p_side hr
        · rw [sarea_cycle Z R B, sarea_cycle B Z R]; exact bzr_positive F hr
      have hyy := middle_in_mixed F H.p_side hr
      exact (hd.2.2.2.1.2.2 ⟨Or.inl (inTri_rot (inTri_rot hyy)), Or.inl (inTri_rot (inTri_rot hzz))⟩).elim
    · exact h
  have hPZ : InTriangle L A R Z := by
    refine ⟨hp.2.1, ?_, ?_⟩
    · rw [sarea_cycle L R Z, sarea_cycle Z L R]
      exact mixed_Z_positive F H.p_side hr
    · rw [sarea_cycle L Z A, sarea_cycle A L Z, show A = (0, 0) from F.anchorA]
      exact upper_on_A_ray (F.square (freeIndex z)) (F.square (freeIndex p)) hz H.p_side.1
  have hYZ : 0 < sarea Y Z R := by
    have nB : sarea Z B Y ≠ 0 := sarea_ne_zero_of_min_pos hp0 _ 1 _
      (free_anchors z).2.1.symm (free_anchors y).2.1 (free_injective.ne F.yz.symm)
    have nA : sarea Z A Y ≠ 0 := sarea_ne_zero_of_min_pos hp0 _ 0 _
      (free_anchors z).1.symm (free_anchors y).1 (free_injective.ne F.yz.symm)
    have nR : sarea Z R Y ≠ 0 := sarea_ne_zero_of_min_pos hp0 _ _ _
      (free_injective.ne nrz.symm) (free_injective.ne nry) (free_injective.ne F.yz.symm)
    rcases fan_cases hZ hY nB nA nR with h | h | h
    · have h' := h.2.2
      rw [sarea_swap₁₃ Y B Z] at h'
      exact (not_lt_of_ge (neg_nonpos.mpr F.innerZ.2.2.le) h').elim
    · exact (hd.2.2.2.2.2.2.1 ⟨Or.inl hPZ, Or.inl h⟩).elim
    · rw [← sarea_cycle Y Z R]
      exact h.2.2
  have h := three_actual_inside_floor F f hf hi
  change (823 / 1000 : ℝ) ≤ sarea (P 1) (P 0) (P (freeIndex r)) at h
  rw [F.anchorA, F.anchorB, show sarea (0, 1) (0, 0) (P (freeIndex r)) = (P (freeIndex r)).1 by
    unfold sarea; ring] at h
  exact ⟨hBXR, hzp, hYZ, h⟩

end Heilbronn.Ten.Corners.U3ThreeSide
