module

public import Heilbronn.Ten.Corners.ThreeCorners

/-!
# The distributed upper triple in Type III

The least point above the diagonal, in its barycentric coordinate at B,
has an empty fan on the diagonal AC. The other two upper points occupy
its two remaining fans. The line through B and this point partitions the
four lower points. A point on either side gives an outer triangle with two
actual points in its interior.

This is the common setup of the three distributed U3 manuscripts.
-/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.U3

open ThreeCorners
open Nine.CornerFamilies

/-- Labelled upper fan for the three occupied corners A=(0,0), B=(0,1), C=(1,1).
The interior tests list the vertices counterclockwise. -/
structure FanGeometry (P : Fin 10 → Point) (x y z : Fin 7) : Prop where
  square : ∀ i, P i ∈ unitSquare
  anchorA : P 0 = (0, 0)
  anchorB : P 1 = (0, 1)
  anchorC : P 2 = (1, 1)
  floor : 93 / 2000 ≤ minTriangleArea P
  upper : upperPoints P = {x, y, z}
  xy : x ≠ y
  xz : x ≠ z
  yz : y ≠ z
  least : ∀ r ∈ upperPoints P,
    (P (freeIndex y)).2 - (P (freeIndex y)).1 ≤ (P (freeIndex r)).2 - (P (freeIndex r)).1
  outerY : InTriangle (P (freeIndex y)) (P 0) (P 2) (P 1)
  innerX : InTriangle (P (freeIndex x)) (P 2) (P 1) (P (freeIndex y))
  innerZ : InTriangle (P (freeIndex z)) (P 1) (P 0) (P (freeIndex y))

private theorem free_ne (i : Fin 7) : freeIndex i ≠ 0 ∧ freeIndex i ≠ 1 ∧ freeIndex i ≠ 2 := by
  fin_cases i <;> decide

private theorem free_inj : Function.Injective freeIndex := Fin.natAdd_injective 7 3

private theorem fan_without_diagonal {A B C X Y : Point} (hy : InTriangle Y A C B)
    (hx : InTriangle X A C B) (hmin : sarea A C Y ≤ sarea A C X)
    (na : sarea Y A X ≠ 0) (nc : sarea Y C X ≠ 0) (nb : sarea Y B X ≠ 0) :
    InTriangle X C B Y ∨ InTriangle X B A Y := by
  rcases fan_cases hy hx na nc nb with h | h | h
  · linarith only [h.2.1, h.2.2, hmin, sarea_add_sarea_add_sarea A C Y X]
  · exact Or.inl h
  · exact Or.inr h

/-- In the distributed case, choose the labelled fans at the upper point of
least y−x. All possibilities, including a tie in the least value, are covered. -/
theorem exists_fan {P : Fin 10 → Point} (hP : ∀ i, P i ∈ unitSquare)
    (hA : P 0 = (0, 0)) (hB : P 1 = (0, 1)) (hC : P 2 = (1, 1))
    (hfloor : Astar ≤ minTriangleArea P) (hcount : upperCount P = 3)
    (hd : DistributedUpper P) : ∃ x y z, FanGeometry P x y z := by
  obtain ⟨i, j, k, hi, hj, hk, hij, hik, hjk, hd⟩ := hd
  let I : Fin 3 → Fin 7 := ![i, j, k]
  have hI : Function.Injective I := by
    change Function.Injective ![i, j, k]
    rw [← List.nodup_ofFn]
    simp [List.ofFn_succ]
    tauto
  have hu (r : Fin 3) : I r ∈ upperPoints P := by
    fin_cases r
    exacts [hi, hj, hk]
  have huset : upperPoints P = {i, j, k} := by
    symm
    apply Set.eq_of_subset_of_ncard_le (s := {i, j, k}) ?_ ?_
    · intro v hv
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hv
      rcases hv with rfl | rfl | rfl <;> assumption
    · rw [show (upperPoints P).ncard = 3 from hcount, Set.ncard_eq_three.mpr ⟨i,j,k,hij,hik,hjk,rfl⟩]
  let V (r : Fin 3) := P (freeIndex (I r))
  obtain ⟨m, -, hleast⟩ := Finset.exists_min_image Finset.univ
    (fun r : Fin 3 => (V r).2 - (V r).1) Finset.univ_nonempty
  let x := I (m + 1)
  let y := I m
  let z := I (m + 2)
  have hxy : x ≠ y := hI.ne ((by decide : ∀ a : Fin 3, a + 1 ≠ a) m)
  have hxz : x ≠ z := hI.ne ((by decide : ∀ a : Fin 3, a + 1 ≠ a + 2) m)
  have hyz : y ≠ z := hI.ne ((by decide : ∀ a : Fin 3, a ≠ a + 2) m)
  have hu' : upperPoints P = {x, y, z} := by
    rw [huset]
    fin_cases m <;> simp [x, y, z, I, Set.ext_iff, or_comm, or_left_comm]
  have hl (r : Fin 7) (hr : r ∈ upperPoints P) :
      (P (freeIndex y)).2 - (P (freeIndex y)).1 ≤
        (P (freeIndex r)).2 - (P (freeIndex r)).1 := by
    rw [huset] at hr
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hr
    rcases hr with rfl | rfl | rfl
    · exact hleast 0 (Finset.mem_univ _)
    · exact hleast 1 (Finset.mem_univ _)
    · exact hleast 2 (Finset.mem_univ _)
  have hpos := Astar_pos.trans_le hfloor
  have hY := upper_inside hP hA hB hC hpos (hu m)
  have hX := upper_inside hP hA hB hC hpos (hu (m + 1))
  have hZ := upper_inside hP hA hB hC hpos (hu (m + 2))
  have hs (r : Fin 7) :
      sarea (P 0) (P 2) (P (freeIndex r)) = (P (freeIndex r)).2 - (P (freeIndex r)).1 := by
    rw [hA, hC]
    simp [sarea]
  have other_fans {r : Fin 7} (hr : r ≠ y) (hru : r ∈ upperPoints P) :
      InTriangle (P (freeIndex r)) (P 2) (P 1) (P (freeIndex y)) ∨
      InTriangle (P (freeIndex r)) (P 1) (P 0) (P (freeIndex y)) := by
    obtain ⟨y0, y1, y2⟩ := free_ne y
    obtain ⟨r0, r1, r2⟩ := free_ne r
    have hmin : sarea (P 0) (P 2) (P (freeIndex y)) ≤ sarea (P 0) (P 2) (P (freeIndex r)) := by
      rw [hs, hs]
      exact hl r hru
    exact fan_without_diagonal hY (upper_inside hP hA hB hC hpos hru) hmin
      (sarea_ne_zero_of_min_pos hpos _ 0 _ y0 r0.symm (free_inj.ne hr.symm))
      (sarea_ne_zero_of_min_pos hpos _ 2 _ y2 r2.symm (free_inj.ne hr.symm))
      (sarea_ne_zero_of_min_pos hpos _ 1 _ y1 r1.symm (free_inj.ne hr.symm))
  have split : FanSplit (P 0) (P 2) (P 1) (P (freeIndex y)) (P (freeIndex x)) (P (freeIndex z)) := by
    fin_cases m
    · exact hd.2.2.2.1
    · exact hd.2.2.2.2.1
    · exact hd.2.2.2.2.2
  have hf := threshold_lt_Astar.le.trans hfloor
  rcases other_fans hxy (hu (m + 1)) with hxf | hxf <;>
    rcases other_fans hyz.symm (hu (m + 2)) with hzf | hzf
  · exact (split.2.1 ⟨Or.inl hxf, Or.inl hzf⟩).elim
  · exact ⟨x, y, z, hP, hA, hB, hC, hf, hu', hxy, hxz, hyz, hl, hY, hxf, hzf⟩
  · have hswap : upperPoints P = {z, y, x} := by rw [hu']; simp [Set.ext_iff, or_comm, or_left_comm, or_assoc]
    exact ⟨z, y, x, hP, hA, hB, hC, hf, hswap, hyz.symm, hxz.symm, hxy.symm, hl, hY, hzf, hxf⟩
  · exact (split.2.2 ⟨Or.inl hxf, Or.inl hzf⟩).elim

/-- Lower labels on the A side of BY. -/
def lowerA (P : Fin 10 → Point) (y : Fin 7) : Set (Fin 7) :=
  {i | i ∈ lowerPoints P ∧ sarea (P 1) (P (freeIndex y)) (P (freeIndex i)) < 0}

/-- Lower labels on the C side of BY. -/
def lowerC (P : Fin 10 → Point) (y : Fin 7) : Set (Fin 7) :=
  {i | i ∈ lowerPoints P ∧ 0 < sarea (P 1) (P (freeIndex y)) (P (freeIndex i))}

private theorem FanGeometry.pos {P : Fin 10 → Point} {x y z : Fin 7} (F : FanGeometry P x y z) :
    0 < minTriangleArea P := lt_of_lt_of_le (by norm_num) F.floor

/-- Every lower point has a strict side of BY. -/
theorem fan_counts {P : Fin 10 → Point} {x y z : Fin 7} (F : FanGeometry P x y z) :
    (lowerA P y).ncard + (lowerC P y).ncard = 4 := by
  have hy : y ∈ upperPoints P := by simp [F.upper]
  have hu : upperCount P = 3 := by
    exact Set.ncard_eq_three.mpr ⟨x,y,z,F.xy,F.xz,F.yz,F.upper⟩
  have hcard := lower_count_add_upper_count F.anchorA F.anchorC F.pos
  have hD : Disjoint (lowerA P y) (lowerC P y) := by
    rw [Set.disjoint_left]
    exact fun _ h h' => not_lt_of_gt (h'.2) h.2
  have hU : lowerA P y ∪ lowerC P y = lowerPoints P := by
    ext i
    constructor
    · rintro (h | h) <;> exact h.1
    · intro hi
      have hne : i ≠ y := by
        intro he
        rw [he] at hi
        exact lt_asymm
          (show (P (freeIndex y)).2 < (P (freeIndex y)).1 from hi)
          (show (P (freeIndex y)).1 < (P (freeIndex y)).2 from hy)
      obtain ⟨-, y1, -⟩ := free_ne y
      obtain ⟨-, i1, -⟩ := free_ne i
      have ha := sarea_ne_zero_of_min_pos F.pos 1 (freeIndex y) (freeIndex i)
        y1.symm (free_inj.ne hne.symm) i1.symm
      rcases ha.lt_or_gt with h | h
      · exact Or.inl ⟨hi, h⟩
      · exact Or.inr ⟨hi, h⟩
  rw [← Set.ncard_union_eq hD, hU]
  omega

/-- An A-side lower point has Y and X strictly inside its triangle on BC. -/
theorem inside_of_A_side {P : Fin 10 → Point} {x y z i : Fin 7}
    (F : FanGeometry P x y z) (hi : i ∈ lowerA P y) :
    InTriangle (P (freeIndex y)) (P 2) (P 1) (P (freeIndex i)) ∧
      InTriangle (P (freeIndex x)) (P 2) (P 1) (P (freeIndex i)) := by
  let Y := P (freeIndex y)
  let L := P (freeIndex i)
  have hY : Y ∈ unitSquare := F.square _
  have hL : L ∈ unitSquare := F.square _
  have hY1 : Y.1 < Y.2 := by
    have := F.outerY.1
    rwa [F.anchorA, F.anchorC, show sarea (0, 0) (1, 1) Y = Y.2 - Y.1 by simp [sarea], sub_pos] at this
  have hY2 : Y.2 < 1 := by
    have := F.outerY.2.1
    rw [F.anchorC, F.anchorB] at this
    simpa [sarea, sub_pos] using this
  have hbelow : L.2 < L.1 := hi.1
  have hfirst : InTriangle Y (P 2) (P 1) L := by
    refine ⟨F.outerY.2.1, ?_, ?_⟩
    · rw [sarea_swap₂₃ (P 1) Y L]
      exact neg_pos.mpr hi.2
    · rw [F.anchorC]
      have e : sarea L (1, 1) Y =
          (L.1 - L.2) * (1 - Y.1) + (1 - L.1) * (Y.2 - Y.1) := by unfold sarea; ring
      rw [e]
      exact add_pos_of_pos_of_nonneg (mul_pos (sub_pos.mpr hbelow) (sub_pos.mpr (hY1.trans hY2)))
        (mul_nonneg (sub_nonneg.mpr hL.2.1) (sub_nonneg.mpr hY1.le))
  exact ⟨hfirst, inTri_trans F.innerX hfirst⟩

/-- A C-side lower point has Y and Z strictly inside its triangle on AB. -/
theorem inside_of_C_side {P : Fin 10 → Point} {x y z i : Fin 7}
    (F : FanGeometry P x y z) (hi : i ∈ lowerC P y) :
    InTriangle (P (freeIndex y)) (P 1) (P 0) (P (freeIndex i)) ∧
      InTriangle (P (freeIndex z)) (P 1) (P 0) (P (freeIndex i)) := by
  let Y := P (freeIndex y)
  let L := P (freeIndex i)
  have hY : Y ∈ unitSquare := F.square _
  have hL : L ∈ unitSquare := F.square _
  have hY1 : Y.1 < Y.2 := by
    have := F.outerY.1
    rwa [F.anchorA, F.anchorC, show sarea (0, 0) (1, 1) Y = Y.2 - Y.1 by simp [sarea], sub_pos] at this
  have hbelow : L.2 < L.1 := hi.1
  have hfirst : InTriangle Y (P 1) (P 0) L := by
    refine ⟨F.outerY.2.2, ?_, ?_⟩
    · rw [F.anchorA]
      have e : sarea (0, 0) L Y =
          (L.1 - L.2) * Y.2 + L.2 * (Y.2 - Y.1) := by unfold sarea; ring
      rw [e]
      exact add_pos_of_pos_of_nonneg (mul_pos (sub_pos.mpr hbelow) (hY.1.trans_lt hY1))
        (mul_nonneg hL.2.2.1 (sub_nonneg.mpr hY1.le))
    · rw [← sarea_cycle L (P 1) Y]
      exact hi.2
  exact ⟨hfirst, inTri_trans F.innerZ hfirst⟩

private theorem not_both_sides {P : Fin 10 → Point} {i j : Fin 7}
    (hi : i ∈ lowerPoints P) (hj : j ∈ upperPoints P) : i ≠ j := by
  rintro rfl
  exact lt_asymm (show (P (freeIndex i)).2 < (P (freeIndex i)).1 from hi)
    (show (P (freeIndex i)).1 < (P (freeIndex i)).2 from hj)

/-- The doubled area threshold forced on a triangle with two interior points. -/
noncomputable def lowerAreaFloor : ℝ := (4 + 2 * Real.sqrt 3) * (93 / 1000)

/-- A point on the A side lies in the short lower strip. -/
theorem lower_height_of_A_side {P : Fin 10 → Point} {x y z i : Fin 7}
    (F : FanGeometry P x y z) (hi : i ∈ lowerA P y) :
    (P (freeIndex i)).2 ≤ 1 - lowerAreaFloor := by
  have hxi : x ∈ upperPoints P := by simp [F.upper]
  have hyi : y ∈ upperPoints P := by simp [F.upper]
  have hij := free_inj.ne (not_both_sides hi.1 hxi)
  have hik := free_inj.ne (not_both_sides hi.1 hyi)
  have hjk := free_inj.ne F.xy
  obtain ⟨-, i1, i2⟩ := free_ne i
  obtain ⟨-, x1, x2⟩ := free_ne x
  obtain ⟨-, y1, y2⟩ := free_ne y
  have hm : 93 / 2000 ≤ minTriangleArea ![P 2, P 1, P (freeIndex i), P (freeIndex y), P (freeIndex x)] :=
    min_sub F.floor _ ![2, 1, freeIndex i, freeIndex y, freeIndex x] (by decide) (by
      rw [← List.nodup_ofFn]
      simp [List.ofFn_succ]
      tauto) (fun a => by fin_cases a <;> rfl)
  obtain ⟨hY, hX⟩ := inside_of_A_side F hi
  have ha := two_ccw (by norm_num) hY hX hm
  rw [F.anchorB, F.anchorC] at ha
  have he : sarea (1, 1) (0, 1) (P (freeIndex i)) = 1 - (P (freeIndex i)).2 := by
    unfold sarea; ring
  rw [he] at ha
  unfold lowerAreaFloor
  linarith only [ha]

/-- A point on the C side lies in the short right strip. -/
theorem right_width_of_C_side {P : Fin 10 → Point} {x y z i : Fin 7}
    (F : FanGeometry P x y z) (hi : i ∈ lowerC P y) :
    lowerAreaFloor ≤ (P (freeIndex i)).1 := by
  have hzi : z ∈ upperPoints P := by simp [F.upper]
  have hyi : y ∈ upperPoints P := by simp [F.upper]
  have hij := free_inj.ne (not_both_sides hi.1 hzi)
  have hik := free_inj.ne (not_both_sides hi.1 hyi)
  have hjk := free_inj.ne F.yz
  obtain ⟨i0, i1, -⟩ := free_ne i
  obtain ⟨z0, z1, -⟩ := free_ne z
  obtain ⟨y0, y1, -⟩ := free_ne y
  have hm : 93 / 2000 ≤ minTriangleArea ![P 1, P 0, P (freeIndex i), P (freeIndex y), P (freeIndex z)] :=
    min_sub F.floor _ ![1, 0, freeIndex i, freeIndex y, freeIndex z] (by decide) (by
      rw [← List.nodup_ofFn]
      simp [List.ofFn_succ]
      tauto) (fun a => by fin_cases a <;> rfl)
  obtain ⟨hY, hZ⟩ := inside_of_C_side F hi
  have ha := two_ccw (by norm_num) hY hZ hm
  rw [F.anchorA, F.anchorB] at ha
  have he : sarea (0, 1) (0, 0) (P (freeIndex i)) = (P (freeIndex i)).1 := by
    unfold sarea; ring
  rw [he] at ha
  unfold lowerAreaFloor
  linarith only [ha]

/-- On the A side, a lower point is never inside the triangle on BC of a
second lower point. Otherwise the two upper points and that lower point
form a clustered triple. -/
theorem not_nested_A_side {P : Fin 10 → Point} {x y z i j : Fin 7}
    (F : FanGeometry P x y z) (hi : i ∈ lowerA P y) (hj : j ∈ lowerA P y) (hij : i ≠ j) :
    ¬ InTriangle (P (freeIndex j)) (P 2) (P 1) (P (freeIndex i)) := by
  intro hnest
  obtain ⟨hY, hX⟩ := inside_of_A_side F hi
  obtain ⟨hY', hX'⟩ := inside_of_A_side F hj
  have hxc : x ∈ upperPoints P := by simp [F.upper]
  have hyc : y ∈ upperPoints P := by simp [F.upper]
  have nxy := free_inj.ne F.xy
  have nij := free_inj.ne hij
  have nix := free_inj.ne (not_both_sides hi.1 hxc)
  have niy := free_inj.ne (not_both_sides hi.1 hyc)
  have njx := free_inj.ne (not_both_sides hj.1 hxc)
  have njy := free_inj.ne (not_both_sides hj.1 hyc)
  obtain ⟨-, i1, i2⟩ := free_ne i
  obtain ⟨-, j1, j2⟩ := free_ne j
  obtain ⟨-, x1, x2⟩ := free_ne x
  obtain ⟨-, y1, y2⟩ := free_ne y
  have hm : 93 / 2000 ≤
      minTriangleArea ![P 2, P 1, P (freeIndex i), P (freeIndex j), P (freeIndex y), P (freeIndex x)] :=
    min_sub F.floor _ ![2, 1, freeIndex i, freeIndex j, freeIndex y, freeIndex x] (by decide) (by
      rw [← List.nodup_ofFn]
      simp [List.ofFn_succ]
      tauto) (fun a => by fin_cases a <;> rfl)
  have hn : ¬ Distributed (P 2) (P 1) (P (freeIndex i))
      (P (freeIndex j)) (P (freeIndex y)) (P (freeIndex x)) :=
    fun h => h.2.2.2.1.1 ⟨Or.inl hY', Or.inl hX'⟩
  have key := ClusteredTriangle.minTriangleArea_lt_of_clustered (Or.inl hnest) (Or.inl hY) (Or.inl hX) hn
  have harea := triangleArea_le_half_of_mem_unitSquare _ _ _ (F.square 2) (F.square 1) (F.square (freeIndex i))
  linarith only [hm, key, harea]

/-- Any three distinct actual points meet the doubled area threshold. -/
theorem FanGeometry.abs_area_floor {P : Fin 10 → Point} {x y z : Fin 7}
    (F : FanGeometry P x y z) (a b c : Fin 10) (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c) :
    93 / 1000 ≤ |sarea (P a) (P b) (P c)| := by
  linarith only [two_le_abs (area_of_le_min F.floor a b c hab hbc hac)]

/-- A lower point has both horizontal and diagonal clearance. -/
theorem lower_clearances {P : Fin 10 → Point} {x y z i : Fin 7}
    (F : FanGeometry P x y z) (hi : i ∈ lowerPoints P) :
    93 / 1000 ≤ (P (freeIndex i)).1 ∧ 93 / 1000 ≤ (P (freeIndex i)).1 - (P (freeIndex i)).2 := by
  obtain ⟨i0, i1, i2⟩ := free_ne i
  have h1 := F.abs_area_floor 0 1 (freeIndex i) (by decide) i1.symm i0.symm
  have h2 := F.abs_area_floor 0 2 (freeIndex i) (by decide) i2.symm i0.symm
  rw [F.anchorA, F.anchorB] at h1
  rw [F.anchorA, F.anchorC] at h2
  let L := P (freeIndex i)
  have e1 : sarea (0, 0) (0, 1) L = -L.1 := by unfold sarea; ring
  have e2 : sarea (0, 0) (1, 1) L = -(L.1 - L.2) := by unfold sarea; ring
  rw [e1, abs_neg, abs_of_nonneg (F.square _).1] at h1
  rw [e2, abs_neg, abs_of_nonneg (sub_nonneg.mpr (le_of_lt (show L.2 < L.1 from hi)))] at h2
  exact ⟨h1, h2⟩

/-- Positive B and C pair clearances force horizontal separation. -/
theorem positive_pair_gap {L M : Point} (hL : L ∈ unitSquare)
    (hB : 93 / 1000 ≤ sarea (0, 1) L M) (hC : 93 / 1000 ≤ sarea (1, 1) L M) :
    93 / 1000 ≤ M.1 - L.1 := by
  have eB : sarea (0, 1) L M = (M.1 - L.1) * (1 - L.2) + L.1 * (M.2 - L.2) := by
    unfold sarea; ring
  have eC : sarea (1, 1) L M = (M.1 - L.1) * (1 - L.2) - (1 - L.1) * (M.2 - L.2) := by
    unfold sarea; ring
  have hg : 93 / 1000 ≤ (M.1 - L.1) * (1 - L.2) := by
    rcases le_total L.2 M.2 with h | h
    · rw [eC] at hC
      linarith only [hC, mul_nonneg (sub_nonneg.mpr hL.2.1) (sub_nonneg.mpr h)]
    · rw [eB] at hB
      linarith only [hB, mul_nonpos_of_nonneg_of_nonpos hL.1 (sub_nonpos.mpr h)]
  have hx : 0 ≤ M.1 - L.1 := by
    by_contra! h
    linarith only [hg, mul_nonpos_of_nonpos_of_nonneg h.le (sub_nonneg.mpr hL.2.2.2)]
  linarith only [hg, mul_le_mul_of_nonneg_left (show 1 - L.2 ≤ 1 by linarith only [hL.2.2.1]) hx]

/-- Ordered lower points on the A side have both positive pair clearances
and are separated horizontally by the doubled area threshold. -/
theorem ordered_pair_A_side {P : Fin 10 → Point} {x y z i j : Fin 7}
    (F : FanGeometry P x y z) (hi : i ∈ lowerA P y) (hj : j ∈ lowerA P y) (hij : i ≠ j)
    (hord : (P (freeIndex i)).1 ≤ (P (freeIndex j)).1) :
    93 / 1000 ≤ sarea (P 1) (P (freeIndex i)) (P (freeIndex j)) ∧
    93 / 1000 ≤ sarea (P 2) (P (freeIndex i)) (P (freeIndex j)) ∧
    93 / 1000 ≤ (P (freeIndex j)).1 - (P (freeIndex i)).1 := by
  obtain ⟨-, i1, i2⟩ := free_ne i
  obtain ⟨-, j1, j2⟩ := free_ne j
  have hB := F.abs_area_floor 1 (freeIndex i) (freeIndex j) i1.symm (free_inj.ne hij) j1.symm
  have hC := F.abs_area_floor 2 (freeIndex i) (freeIndex j) i2.symm (free_inj.ne hij) j2.symm
  have hbelow (i : Fin 7) (hi : i ∈ lowerPoints P) : 0 < sarea (P 2) (P 1) (P (freeIndex i)) := by
    rw [F.anchorC, F.anchorB]
    have hi' : (P (freeIndex i)).2 < (P (freeIndex i)).1 := hi
    simp [sarea]
    linarith only [hi', (F.square (freeIndex i)).2.1]
  rcases le_abs'.mp hB with hB | hB <;> rcases le_abs'.mp hC with hC | hC
  · exfalso
    have hb : 93 / 1000 ≤ sarea (0, 1) (P (freeIndex j)) (P (freeIndex i)) := by
      rw [← F.anchorB, sarea_swap₂₃]; linarith only [hB]
    have hc : 93 / 1000 ≤ sarea (1, 1) (P (freeIndex j)) (P (freeIndex i)) := by
      rw [← F.anchorC, sarea_swap₂₃]; linarith only [hC]
    have hgap := positive_pair_gap (F.square _) hb hc
    linarith only [hgap, hord]
  · exact (not_nested_A_side F hj hi hij.symm
      ⟨hbelow i hi.1, by rw [sarea_swap₂₃]; linarith only [hB],
        by rw [sarea_swap₁₂ (P 2) (P (freeIndex j)) (P (freeIndex i)),
          sarea_swap₂₃]; linarith only [hC]⟩).elim
  · exact (not_nested_A_side F hi hj hij
      ⟨hbelow j hj.1, by linarith only [hB], by rw [sarea_swap₁₂]; linarith only [hC]⟩).elim
  · exact ⟨hB, hC, positive_pair_gap (F.square _)
      (F.anchorB ▸ hB) (F.anchorC ▸ hC)⟩

end Heilbronn.Ten.U3
