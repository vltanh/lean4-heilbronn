module

public import Heilbronn.Ten.Corners.U3TwoSide.Support
public import Heilbronn.Ten.Corners.U3ThreeSide.LastSigns

/-!
# Reduction to the nine-point two/two model

The two C-side labels extend the antichain across BY. The higher A-side
point keeps two determinant bounds after the other is discarded.
-/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.Corners.U3TwoSide

open U3 ThreeCorners U3ThreeSide Nine.CornerFamilies

local notation "σ" => ((93 : ℝ) / 1000)
local notation "t" => ((93 : ℝ) / 2000)

/-- Every A-side label precedes the C-side contact in both top ray orders. -/
theorem preceding_contact {P : Fin 10 → Point} {x y z a r s : Fin 7}
    (F : FanGeometry P x y z) (H : CSupport P x y r s) (ha : a ∈ lowerA P y) :
    σ ≤ sarea (P 2) (P (freeIndex a)) (P (freeIndex r)) ∧
      σ ≤ (P (freeIndex r)).1 - (P (freeIndex a)).1 := by
  have hc : 0 < sarea (P 2) (P (freeIndex a)) (P (freeIndex r)) := by
    rcases (c_ray_ne F (mixed_ne ha H.r_side)).lt_or_gt with h | h
    · have hR := (negative_C_fan F ha H.r_side h).1
      have hS := inTri_trans H.s_inside hR
      obtain ⟨hY, hX⟩ := inside_of_A_side F ha
      have hx : x ∈ upperPoints P := by simp [F.upper]
      have hy : y ∈ upperPoints P := by simp [F.upper]
      let f : Fin 4 → Fin 10 := ![freeIndex y, freeIndex x, freeIndex r, freeIndex s]
      have hf : Function.Injective f := by
        rw [← List.nodup_ofFn]
        simp [f, List.ofFn_succ, free_injective.eq_iff, F.xy.symm, H.distinct,
          (upper_lower_ne H.r_side.1 hx).symm, (upper_lower_ne H.r_side.1 hy).symm,
          (upper_lower_ne H.s_side.1 hx).symm, (upper_lower_ne H.s_side.1 hy).symm]
      exact (no_four_actual_inside F f hf (fun i => by fin_cases i; exacts [hY, hX, hR, hS])).elim
    · exact h
  have hfloor := positive_clearance F 2 (freeIndex a) (freeIndex r) hc
  have hb := positive_clearance F 1 (freeIndex a) (freeIndex r) (mixed_bray F ha H.r_side)
  exact ⟨hfloor, positive_pair_gap (F.square (freeIndex a)) (F.anchorB ▸ hb) (F.anchorC ▸ hfloor)⟩

/-- The order of the C-side pair supplies a positive A clearance and a
vertical gap. -/
theorem c_pair_bounds {P : Fin 10 → Point} {x y z r s : Fin 7}
    (F : FanGeometry P x y z) (H : CSupport P x y r s) :
    σ ≤ sarea (P 0) (P (freeIndex r)) (P (freeIndex s)) ∧
      σ ≤ (P (freeIndex s)).2 - (P (freeIndex r)).2 := by
  let R := P (freeIndex r)
  let S := P (freeIndex s)
  have hgt : R.2 < S.2 := by
    have e := sarea_add_sarea_add_sarea (P 2) (P 1) R S
    have h := H.s_inside
    have ee (W : Point) : sarea (P 2) (P 1) W = 1 - W.2 := by
      rw [F.anchorB, F.anchorC]; unfold sarea; ring
    rw [ee, ee] at e
    linarith only [e, h.2.1, h.2.2]
  obtain ⟨Q, F', hQ, -, hpoint⟩ := mirror_fan F
  have he : (Q (freeIndex s)).1 ≤ (Q (freeIndex r)).1 := by
    rw [hpoint s, hpoint r]
    change 1 - S.2 ≤ 1 - R.2
    linarith only [hgt]
  obtain ⟨-, hc, hg⟩ := ordered_pair_A_side F' (hQ ▸ H.s_side) (hQ ▸ H.r_side) H.distinct.symm he
  rw [F'.anchorC, hpoint s, hpoint r] at hc
  have ee : sarea (1, 1) (1 - S.2, 1 - S.1) (1 - R.2, 1 - R.1) = sarea (P 0) R S := by
    rw [F.anchorA]
    unfold sarea
    ring
  change σ ≤ sarea (1, 1) (1 - S.2, 1 - S.1) (1 - R.2, 1 - R.1) at hc
  rw [ee] at hc
  rw [hpoint s, hpoint r] at hg
  exact ⟨hc, by linarith only [hg]⟩

/-- With the chosen orientation of Y, every C-side point is strictly
above the anti-diagonal. -/
theorem c_side_above {P : Fin 10 → Point} {x y z r : Fin 7} (F : FanGeometry P x y z)
    (hr : r ∈ lowerC P y) (hoff : 1 - (P (freeIndex y)).2 ≤ (P (freeIndex y)).1) :
    1 < (P (freeIndex r)).1 + (P (freeIndex r)).2 := by
  let Y := P (freeIndex y)
  let R := P (freeIndex r)
  have h := hr.2
  rw [F.anchorB, show sarea (0, 1) Y R = (1 - Y.2) * R.1 - Y.1 * (1 - R.2) by unfold sarea; ring] at h
  have hY : 0 ≤ 1 - Y.2 := sub_nonneg.mpr (F.square _).2.2.2
  by_contra! hn
  have hm := mul_nonpos_of_nonneg_of_nonpos hY (show R.1 + R.2 - 1 ≤ 0 by linarith only [hn])
  have hh := mul_le_mul_of_nonneg_right hoff (sub_nonneg.mpr (F.square (freeIndex r)).2.2.2)
  linarith only [h, hm, hh]

/-- Seven points would occupy the endpoint triangle BCD if the retained
A-side point were on or above its anti-diagonal edge. -/
theorem a_side_below {P : Fin 10 → Point} {x y z a r s : Fin 7} (F : FanGeometry P x y z)
    (H : CSupport P x y r s) (ha : a ∈ lowerA P y)
    (hoff : 1 - (P (freeIndex y)).2 ≤ (P (freeIndex y)).1) :
    (P (freeIndex a)).1 + (P (freeIndex a)).2 < 1 := by
  by_contra! hsum
  let w := affineMap 1 0 1 1 0 (-1)
  have inside {T : Point} (h : T ∈ unitSquare) (hi : 1 ≤ T.1 + T.2) : w T ∈ lowerTriangle := by
    unfold w affineMap
    change 0 ≤ 1 * T.1 + 1 * T.2 + -1 ∧
      1 * T.1 + 1 * T.2 + -1 ≤ 1 * T.1 + 0 * T.2 + 0 ∧ 1 * T.1 + 0 * T.2 + 0 ≤ 1
    constructor
    · linarith only [hi]
    exact ⟨by linarith only [h.2.2.2], by linarith only [h.2.1]⟩
  have hX : 1 ≤ (P (freeIndex x)).1 + (P (freeIndex x)).2 := by
    let B := P 1
    let C := P 2
    let Y := P (freeIndex y)
    let D : Point := (1, 0)
    have HB : 0 ≤ sarea B D B := (sarea_self₁₃ B D).ge
    have HC : 0 < sarea B D C := by unfold B C D; rw [F.anchorB, F.anchorC]; norm_num [sarea]
    have eq (W : Point) : sarea B D W = W.1 + W.2 - 1 := by
      unfold B D; rw [F.anchorB]; unfold sarea; ring
    have HY : 0 ≤ sarea B D Y := by rw [eq]; linarith only [hoff]
    have g := line_positive_of_inside (inTri_rot F.innerX) HB HY HC
    rw [eq] at g
    linarith only [g]
  have hx : x ∈ upperPoints P := by simp [F.upper]
  have hy : y ∈ upperPoints P := by simp [F.upper]
  let f : Fin 7 → Fin 10 := ![1, 2, freeIndex y, freeIndex x, freeIndex a, freeIndex r, freeIndex s]
  let Q : Fin 7 → Point := P ∘ f
  have hf : Function.Injective f := by
    rw [← List.nodup_ofFn]
    simp [f, List.ofFn_succ, free_injective.eq_iff, (free_anchors _).2.1, (free_anchors _).2.2,
      F.xy.symm, (upper_lower_ne ha.1 hx).symm, (upper_lower_ne ha.1 hy).symm,
      (upper_lower_ne H.r_side.1 hx).symm, (upper_lower_ne H.r_side.1 hy).symm,
      (upper_lower_ne H.s_side.1 hx).symm, (upper_lower_ne H.s_side.1 hy).symm,
      mixed_ne ha H.r_side, mixed_ne ha H.s_side, H.distinct]
  have hb : w (Q 0) = (0, 0) := by change w (P 1) = _; rw [F.anchorB]; norm_num [w, affineMap]
  have hc : w (Q 1) = (1, 1) := by change w (P 2) = _; rw [F.anchorC]; norm_num [w, affineMap]
  have hQ (i : Fin 7) : w (Q i) ∈ lowerTriangle := by
    fin_cases i
    · change w (Q 0) ∈ lowerTriangle; rw [hb]; norm_num [lowerTriangle]
    · change w (Q 1) ∈ lowerTriangle; rw [hc]; norm_num [lowerTriangle]
    · exact inside (F.square _) (by
        change 1 ≤ (P (freeIndex y)).1 + (P (freeIndex y)).2
        linarith only [hoff])
    · exact inside (F.square _) hX
    · exact inside (F.square _) hsum
    · exact inside (F.square _) (c_side_above F H.r_side hoff).le
    · exact inside (F.square _) (c_side_above F H.s_side hoff).le
  have hm : t ≤ minTriangleArea Q := min_sub F.floor Q f (by decide) hf (fun _ => rfl)
  have hu := EndpointSeven.endpoint_seven (w ∘ Q) hQ 0 1 hb hc
  unfold w at hu
  rw [minTriangleArea_affineMap] at hu
  norm_num at hu
  linarith only [hu, hm]

/-- The higher A-side label after the other label has been discarded. -/
structure ASelection (P : Fin 10 → Point) (y p r : Fin 7) : Prop where
  side : p ∈ lowerA P y
  tall : 1 / 10 ≤ (P (freeIndex p)).2
  along_x : σ ≤ (P (freeIndex p)).2 * ((P (freeIndex r)).1 - σ)
  along_ray : σ * (1 - (P (freeIndex y)).2) ≤
    (P (freeIndex p)).2 * ((P (freeIndex y)).1 - σ)

private theorem selected_of_height {P : Fin 10 → Point} {x y z p q r s : Fin 7}
    (F : FanGeometry P x y z) (H : CSupport P x y r s) (hp : p ∈ lowerA P y) (hq : q ∈ lowerA P y)
    (hpq : p ≠ q) (hh : (P (freeIndex q)).2 ≤ (P (freeIndex p)).2) :
    ASelection P y p r := by
  let L := P (freeIndex p)
  let M := P (freeIndex q)
  let R := P (freeIndex r)
  let Y := P (freeIndex y)
  have h0 : 0 < 1 - Y.2 := by
    have h := F.outerY.2.1
    rw [F.anchorB, F.anchorC] at h
    have e : sarea (1, 1) (0, 1) Y = 1 - Y.2 := by unfold sarea; ring
    exact e ▸ h
  have hy : y ∈ upperPoints P := by simp [F.upper]
  have hL := F.square (freeIndex p)
  have hM := F.square (freeIndex q)
  have floor := F.abs_area_floor 0 (freeIndex p) (freeIndex q) (free_anchors p).1
    (free_injective.ne hpq) (free_anchors q).1
  rw [F.anchorA] at floor
  have determinant : sarea (0, 0) L M = L.1 * M.2 - M.1 * L.2 := by unfold sarea; ring
  change σ ≤ |sarea (0, 0) L M| at floor
  rw [determinant] at floor
  have cap {k : ℝ} (a : L.1 ≤ k) (b : M.1 ≤ k) : σ ≤ k * L.2 := by
    have p := mul_le_mul a hh hM.2.2.1 (hL.1.trans a)
    have q := mul_le_mul_of_nonneg_right b hL.2.2.1
    have n₁ := mul_nonneg hL.1 hM.2.2.1
    have n₂ := mul_nonneg hM.1 hL.2.2.1
    apply floor.trans
    apply abs_le.mpr
    exact ⟨by linarith only [q, n₁], by linarith only [p, n₂]⟩
  have hxl := (preceding_contact F H hp).2
  have hxm := (preceding_contact F H hq).2
  have hcap := cap (show L.1 ≤ R.1 - σ by linarith only [hxl]) (show M.1 ≤ R.1 - σ by linarith only [hxm])
  have hheight : 1 / 10 ≤ L.2 := by
    have u := mul_le_mul_of_nonneg_right
      (show R.1 - σ ≤ 1 - σ by linarith only [(F.square (freeIndex r)).2.1]) hL.2.2.1
    linarith only [hcap, u]
  have ray (a : Fin 7) (ha : a ∈ lowerA P y) :
      (P (freeIndex a)).1 ≤ (Y.1 - σ) / (1 - Y.2) := by
    have hb := F.abs_area_floor 1 (freeIndex y) (freeIndex a) (free_anchors y).2.1
      (free_injective.ne (upper_lower_ne ha.1 hy).symm) (free_anchors a).2.1
    rw [abs_of_neg ha.2, F.anchorB] at hb
    have e : sarea (0, 1) Y (P (freeIndex a)) =
        (1 - Y.2) * (P (freeIndex a)).1 - Y.1 * (1 - (P (freeIndex a)).2) := by unfold sarea; ring
    rw [e] at hb
    rw [le_div_iff₀ h0]
    linarith only [hb, mul_nonneg (F.square (freeIndex y)).1 (F.square (freeIndex a)).2.2.1]
  have hray := cap (ray p hp) (ray q hq)
  have hfinal : σ * (1 - Y.2) ≤ L.2 * (Y.1 - σ) := by
    rw [mul_comm ((Y.1 - σ) / (1 - Y.2)), ← mul_div_assoc, le_div_iff₀ h0] at hray
    exact hray
  exact ⟨hp, hheight, by simpa only [mul_comm] using hcap, hfinal⟩

/-- At least one A-side label has the height and two quadratic clearances
used in the nine-point certificates. -/
theorem exists_selected {P : Fin 10 → Point} {x y z r s : Fin 7}
    (F : FanGeometry P x y z) (H : CSupport P x y r s) (hA : (lowerA P y).ncard = 2) :
    ∃ p : Fin 7, ASelection P y p r := by
  obtain ⟨a, b, hab, h⟩ := Set.ncard_eq_two.mp hA
  have ha : a ∈ lowerA P y := by simp [h]
  have hb : b ∈ lowerA P y := by simp [h]
  rcases le_total (P (freeIndex a)).2 (P (freeIndex b)).2 with h | h
  · exact ⟨b, selected_of_height F H hb ha hab.symm h⟩
  · exact ⟨a, selected_of_height F H ha hb hab h⟩

end Heilbronn.Ten.Corners.U3TwoSide
