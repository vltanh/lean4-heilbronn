module

public import Heilbronn.Ten.Corners.U3ThreeSide.Setup
public import Heilbronn.Ten.Corners.U3ThreeSide.Hull

/-!
# The retained lower pair of the three/one case

The opposite-chain hull orders leave the same pair of A-side points in
the nine-point model. Removing the other point contributes four
quadratic inequalities.
-/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.Corners.U3ThreeSide

open ThreeCorners U3

local notation "σ" => ((93 : ℝ) / 1000)

private theorem free_ne (i : Fin 7) : (0 : Fin 10) ≠ freeIndex i ∧ 1 ≠ freeIndex i := by
  fin_cases i <;> decide

private theorem free_inj : Function.Injective freeIndex := Fin.natAdd_injective 7 3

private theorem exists_sorted {P : Fin 10 → Point} {x y z : Fin 7} (F : FanGeometry P x y z)
    (hc : (lowerA P y).ncard = 3) :
    ∃ g : Fin 3 → Fin 7, (∀ i, g i ∈ lowerA P y) ∧
      StrictMono (fun i => (P (freeIndex (g i))).1) := by
  classical
  let S := (lowerA P y).toFinset
  let coord (i : Fin 7) := (P (freeIndex i)).1
  let T := S.image coord
  have hj : Set.InjOn coord (↑S : Set (Fin 7)) := by
    intro i hi j hj he
    by_contra hn
    have hi' : i ∈ lowerA P y := Set.mem_toFinset.mp hi
    have hj' : j ∈ lowerA P y := Set.mem_toFinset.mp hj
    have hg := (ordered_pair_A_side F hi' hj' hn he.le).2.2
    change (P (freeIndex i)).1 = (P (freeIndex j)).1 at he
    linarith only [hg, he]
  have hT : T.card = 3 := by
    rw [Finset.card_image_of_injOn hj, ← Set.ncard_eq_toFinset_card']
    exact hc
  have hpre (i : Fin 3) : ∃ j, j ∈ S ∧ coord j = T.orderEmbOfFin hT i :=
    Finset.mem_image.mp (T.orderEmbOfFin_mem hT i)
  choose g hg hx using hpre
  refine ⟨g, fun i => Set.mem_toFinset.mp (hg i), ?_⟩
  intro i j hij
  change coord (g i) < coord (g j)
  rw [hx i, hx j]
  exact (T.orderEmbOfFin hT).strictMono hij

private theorem is_strip_point {P : Fin 10 → Point} {x y z i : Fin 7}
    (F : FanGeometry P x y z) (hi : i ∈ lowerA P y) :
    StripPoint (P (freeIndex i)) := by
  have hm := lower_height_of_A_side F hi
  have hs : (173 / 100 : ℝ) < Real.sqrt 3 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  unfold lowerAreaFloor at hm
  exact ⟨(F.square _).2.2.1, by linarith only [hm, hs], (F.square _).2.1,
    by linarith only [(lower_clearances F hi.1).2]⟩

/-- The labelled A-side pair after the intermediate point below its chord is
removed. All four retained inequalities use that intermediate point. -/
structure RetainedPair (P : Fin 10 → Point) (y p q : Fin 7) : Prop where
  p_side : p ∈ lowerA P y
  q_side : q ∈ lowerA P y
  pair_order : OrderedPair (P (freeIndex p)) (P (freeIndex q))
  a_sign : σ ≤ -sarea (0, 0) (P (freeIndex p)) (P (freeIndex q))
  p_gap : σ ≤ (P (freeIndex p)).2 * ((P (freeIndex q)).1 - σ)
  q_gap : σ ≤ (P (freeIndex q)).2 * ((P (freeIndex q)).1 - σ)
  p_ray : σ * (1 - (P (freeIndex y)).2) ≤
    (P (freeIndex p)).2 * ((P (freeIndex y)).1 - σ)
  q_ray : σ * (1 - (P (freeIndex y)).2) ≤
    (P (freeIndex q)).2 * ((P (freeIndex y)).1 - σ)

private theorem retained_of_chains {P : Fin 10 → Point} {x y z p q v : Fin 7}
    (F : FanGeometry P x y z) (hp : p ∈ lowerA P y) (hq : q ∈ lowerA P y)
    (hv : v ∈ lowerA P y)
    (hpair : OrderedPair (P (freeIndex p)) (P (freeIndex q)))
    (hvq : OrderedPair (P (freeIndex v)) (P (freeIndex q)))
    (hAPQ : σ ≤ -sarea (0, 0) (P (freeIndex p)) (P (freeIndex q)))
    (hAVQ : σ ≤ sarea (0, 0) (P (freeIndex v)) (P (freeIndex q)))
    (hAPV : σ ≤ -sarea (0, 0) (P (freeIndex p)) (P (freeIndex v))) :
    RetainedPair P y p q := by
  let L := P (freeIndex p)
  let M := P (freeIndex q)
  let V := P (freeIndex v)
  let Y := P (freeIndex y)
  have hY : 0 < 1 - Y.2 := by
    have h := F.outerY.2.1
    rw [F.anchorC, F.anchorB] at h
    convert h using 1
    unfold Y sarea
    ring
  have vney : v ≠ y := by
    have hy : y ∈ upperPoints P := by simp [F.upper]
    rintro rfl
    exact lt_asymm (show V.2 < V.1 from hv.1) (show V.1 < V.2 from hy)
  have hvB : σ ≤ -sarea (P 1) Y V := by
    have h := F.abs_area_floor 1 (freeIndex y) (freeIndex v) (free_ne y).2
      (free_inj.ne vney.symm) (free_ne v).2
    rwa [abs_of_neg hv.2] at h
  have hline : (1 - Y.2) * V.1 ≤ Y.1 - σ := by
    rw [F.anchorB] at hvB
    have eq : sarea (0, 1) Y V = (1 - Y.2) * V.1 - Y.1 * (1 - V.2) := by
      unfold sarea; ring
    rw [eq] at hvB
    linarith only [hvB, mul_nonneg (F.square (freeIndex y)).1 (F.square (freeIndex v)).2.2.1]
  have hprodL : σ ≤ L.2 * V.1 := by
    have eq : sarea (0, 0) L V = L.1 * V.2 - V.1 * L.2 := by unfold sarea; ring
    change σ ≤ -sarea (0, 0) L V at hAPV
    rw [eq] at hAPV
    linarith only [hAPV, mul_nonneg (F.square (freeIndex p)).1 (F.square (freeIndex v)).2.2.1]
  have hprodM : σ ≤ M.2 * V.1 := by
    have eq : sarea (0, 0) V M = V.1 * M.2 - M.1 * V.2 := by unfold sarea; ring
    change σ ≤ sarea (0, 0) V M at hAVQ
    rw [eq] at hAVQ
    linarith only [hAVQ, mul_nonneg (F.square (freeIndex q)).1 (F.square (freeIndex v)).2.2.1]
  have cle {d : ℝ} (h : σ ≤ d * V.1) (h0 : 0 ≤ d) :
      σ ≤ d * (M.1 - σ) ∧ σ * (1 - Y.2) ≤ d * (Y.1 - σ) := by
    have hg : V.1 ≤ M.1 - σ := by linarith only [hvq.gap]
    refine ⟨h.trans (mul_le_mul_of_nonneg_left hg h0), ?_⟩
    linarith only [mul_le_mul_of_nonneg_left h hY.le, mul_le_mul_of_nonneg_left hline h0]
  have hL := cle hprodL (F.square (freeIndex p)).2.2.1
  have hM := cle hprodM (F.square (freeIndex q)).2.2.1
  exact ⟨hp, hq, hpair, hAPQ, hL.1, hM.1, hL.2, hM.2⟩

/-- Both possible quadrilateral orders give the same necessary retained-pair
configuration. -/
theorem exists_retained_pair {P : Fin 10 → Point} {x y z : Fin 7} (F : FanGeometry P x y z)
    (hthree : (lowerA P y).ncard = 3) : ∃ p q : Fin 7, RetainedPair P y p q := by
  obtain ⟨g, hg, hs⟩ := exists_sorted F hthree
  let L (i : Fin 3) := P (freeIndex (g i))
  have hg' : Function.Injective g := by
    intro i j e
    exact hs.injective (congrArg (fun k => (P (freeIndex k)).1) e)
  have hp (i j : Fin 3) (hl : i < j) : OrderedPair (L i) (L j) := by
    have h := ordered_pair_A_side F (hg i) (hg j) (hg'.ne hl.ne) (hs hl).le
    rw [F.anchorB, F.anchorC] at h
    exact ⟨h.2.2, h.1, h.2.1⟩
  have hj : Function.Injective ![(0 : Fin 10), freeIndex (g 0), freeIndex (g 1), freeIndex (g 2)] := by
    rw [← List.nodup_ofFn]
    simp [List.ofFn_succ, free_inj.eq_iff, hg'.eq_iff, (free_ne _).1]
  have hm : 93 / 2000 ≤ minTriangleArea ![(0, 0), L 0, L 1, L 2] :=
    min_sub F.floor _ ![0, freeIndex (g 0), freeIndex (g 1), freeIndex (g 2)] (by decide) hj
      (fun i => by
        fin_cases i
        · exact F.anchorA.symm
        all_goals rfl)
  have hV (i : Fin 3) : StripPoint (L i) := is_strip_point F (hg i)
  rcases opposite_chains (hV 0) (hV 1) (hV 2) (hp 0 1 (by decide))
      (hp 0 2 (by decide)) (hp 1 2 (by decide)) hm with h | h
  · exact ⟨g 0, g 2, retained_of_chains F (hg 0) (hg 2) (hg 1) (hp 0 2 (by decide))
      (hp 1 2 (by decide)) h.1 h.2.1 h.2.2⟩
  · exact ⟨g 1, g 2, retained_of_chains F (hg 1) (hg 2) (hg 0) (hp 1 2 (by decide))
      (hp 0 2 (by decide)) h.1 h.2.1 h.2.2⟩


/-- The B-ray of an A-side lower point precedes that of a C-side lower point. -/
theorem mixed_bray {P : Fin 10 → Point} {x y z a c : Fin 7}
    (F : FanGeometry P x y z) (ha : a ∈ lowerA P y) (hc : c ∈ lowerC P y) :
    0 < sarea (P 1) (P (freeIndex a)) (P (freeIndex c)) := by
  let L := P (freeIndex a)
  let R := P (freeIndex c)
  let Y := P (freeIndex y)
  let B := P 1
  have ident : (1 - Y.2) * sarea B L R =
      (1 - L.2) * sarea B Y R - (1 - R.2) * sarea B Y L := by
    unfold B
    rw [F.anchorB]
    unfold sarea
    ring
  have hL : 0 < 1 - L.2 := by
    have h := (show L.2 < L.1 from ha.1).trans_le (F.square _).2.1
    linarith only [h]
  have hR : 0 ≤ 1 - R.2 := sub_nonneg.mpr (F.square _).2.2.2
  have hY : 0 ≤ 1 - Y.2 := sub_nonneg.mpr (F.square _).2.2.2
  have hp := mul_pos hL hc.2
  have hn := mul_nonpos_of_nonneg_of_nonpos hR ha.2.le
  change 0 < sarea B L R
  by_contra! hh
  linarith only [ident, hp, hn, mul_nonpos_of_nonneg_of_nonpos hY hh]

/-- The retained rightmost A-side point has positive A-orientation with the
C-side point. A negative sign would put four actual points inside ABR. -/
theorem rightmost_orientation {P : Fin 10 → Point} {x y z p q c : Fin 7}
    (F : FanGeometry P x y z) (H : RetainedPair P y p q) (hc : c ∈ lowerC P y) :
    σ ≤ sarea (P 0) (P (freeIndex q)) (P (freeIndex c)) := by
  let L := P (freeIndex p)
  let M := P (freeIndex q)
  let R := P (freeIndex c)
  let A := P 0
  let B := P 1
  have hqc : q ≠ c := by
    rintro rfl
    exact lt_asymm H.q_side.2 hc.2
  have hpq : p ≠ q := by
    rintro rfl
    have h := H.pair_order.gap
    linarith only [h]
  have hfloor := F.abs_area_floor 0 (freeIndex q) (freeIndex c) (free_ne q).1
    (free_inj.ne hqc) (free_ne c).1
  rcases le_abs'.mp hfloor with hn | hp
  · have L0 := (lower_clearances F H.p_side.1).1
    have M0 := (lower_clearances F H.q_side.1).1
    have R0 := (lower_clearances F hc.1).1
    have ident : M.1 * sarea A L R = L.1 * sarea A M R + R.1 * sarea A L M := by
      unfold A
      rw [F.anchorA]
      unfold sarea
      ring
    have hs₁ : sarea A M R < 0 := by
      change sarea A M R ≤ -σ at hn
      linarith only [hn]
    have hs₂ : sarea A L M < 0 := by
      unfold A
      rw [F.anchorA]
      linarith only [H.a_sign]
    have hs : sarea A L R < 0 := by
      by_contra! h
      linarith only [ident, mul_nonneg (show 0 ≤ M.1 by linarith only [M0]) h,
        mul_neg_of_pos_of_neg (show 0 < L.1 by linarith only [L0]) hs₁,
        mul_neg_of_pos_of_neg (show 0 < R.1 by linarith only [R0]) hs₂]
    have inside (i : Fin 7) (hi : i ∈ lowerA P y) (h : sarea A (P (freeIndex i)) R < 0) :
        InTriangle (P (freeIndex i)) B A R := by
      refine ⟨?_, ?_, ?_⟩
      · unfold B A
        rw [F.anchorA, F.anchorB]
        have hx := (lower_clearances F hi.1).1
        unfold sarea
        simp only [sub_zero, zero_sub, zero_mul]
        linarith only [hx]
      · rw [sarea_swap₂₃ A (P (freeIndex i)) R]
        exact neg_pos.mpr h
      · rw [sarea_cycle (P (freeIndex i)) R B, sarea_cycle B (P (freeIndex i)) R]
        exact mixed_bray F hi hc
    obtain ⟨hY, hZ⟩ := inside_of_C_side F hc
    have cap := TriangleOccupancy.ncard_inside_le_three F.square F.floor (inTri_pos hY)
    have ne {a b : Fin 7} (ha : a ∈ lowerA P y) (hb : b ∈ upperPoints P) : a ≠ b := by
      rintro rfl
      exact lt_asymm (show (P (freeIndex a)).2 < (P (freeIndex a)).1 from ha.1)
        (show (P (freeIndex a)).1 < (P (freeIndex a)).2 from hb)
    have hy : y ∈ upperPoints P := by simp [F.upper]
    have hz : z ∈ upperPoints P := by simp [F.upper]
    apply (not_lt_of_ge cap).elim
    apply (Set.three_lt_ncard_iff (s := {i | InTriangle (P i) B A R})).2
    exact ⟨freeIndex p, freeIndex q, freeIndex y, freeIndex z,
      inside p H.p_side hs, inside q H.q_side hs₁, hY, hZ, free_inj.ne hpq,
      free_inj.ne (ne H.p_side hy), free_inj.ne (ne H.p_side hz),
      free_inj.ne (ne H.q_side hy), free_inj.ne (ne H.q_side hz), free_inj.ne F.yz⟩
  · exact hp

end Heilbronn.Ten.Corners.U3ThreeSide
