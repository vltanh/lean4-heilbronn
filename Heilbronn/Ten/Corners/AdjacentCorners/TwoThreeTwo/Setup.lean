module

public import Heilbronn.Ten.Corners.AdjacentCorners.Counts
public import Heilbronn.Ten.Hulls.DistributedMesh
public import Heilbronn.Ten.Hulls.QuadrilateralThree.Geometry
public import Heilbronn.Ten.Hulls.ClusteredTriangle
public import Heilbronn.Nine.TypeII.Unbalanced.RightHull
public import Heilbronn.Nine.TypeII.TypeII.CentralTriple

/-!
# The eight actual points of the (2, 3, 2) count
-/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.AdjacentCorners.TwoThreeTwo

open Nine.TypeII Nine.CornerFamilies
open Nine.UnbalancedRightHull (Kc Kc_le_of_two_inside inTriangle_ne_idx three_le_of_inside)

local notation "σ" => ((93 : ℝ) / 1000)
local notation "τ" => ((93 : ℝ) / 2000)

/-- D, C, E, B, P, X, Y, Z in manuscript order with the four anchors first. -/
def configuration (b l : ℝ) (P X Y Z : Point) : Fin 8 → Point :=
  ![ptD, ptC, ptE l, ptB b, P, X, Y, Z]

structure Frame where
  b : ℝ
  l : ℝ
  P : Point
  X : Point
  Y : Point
  Z : Point
  bottom_pos : 0 < b
  bottom_half : b ≤ 1 / 2
  left_pos : 0 < l
  left_lt : l < 1
  square : ∀ i, configuration b l P X Y Z i ∈ unitSquare
  floor : τ ≤ minTriangleArea (configuration b l P X Y Z)
  left : sarea ptD (ptB b) P < 0
  centralX : IsCentral b X
  centralY : IsCentral b Y
  centralZ : IsCentral b Z
  mesh : MeshLabelled ptD (ptB b) ptC X Y Z

/-- Choose the additional left label and the central mesh from the normalized count. -/
theorem frame_exists {P : Fin 10 → Point} (hII : IsTypeIIHalf P)
    (hmin : τ ≤ minTriangleArea P) (hcount : typeIICounts P = (2, 3, 2)) : Nonempty Frame := by
  classical
  obtain ⟨⟨l, b, U, V, W, X, Y, Z, hb, hb₁, hl, hl₁, hU, hV, hW, hX, hY, hZ, -, -, rfl⟩, hb₂⟩ := hII
  let Q := typeIIConfig l b U V W X Y Z
  have hLeft : (leftLabels b Q).card = 2 := congrArg Prod.fst hcount
  have hCentral : (centralLabels b Q).card = 3 := congrArg (fun u => u.2.1) hcount
  have hs (i : Fin 10) : Q i ∈ unitSquare := by
    fin_cases i
    · exact ⟨le_rfl, zero_le_one, zero_le_one, le_rfl⟩
    · exact ⟨zero_le_one, le_rfl, zero_le_one, le_rfl⟩
    · exact ⟨le_rfl, zero_le_one, hl.le, hl₁.le⟩
    · exact ⟨hb.le, hb₁.le, le_rfl, zero_le_one⟩
    all_goals assumption
  have he : (2 : Fin 10) ∈ leftLabels b Q := by
    refine Finset.mem_filter.mpr ⟨by decide, ?_⟩
    change sarea ptD (ptB b) (ptE l) < 0
    rw [show sarea ptD (ptB b) (ptE l) = -(b * (1 - l)) by unfold ptD ptB ptE sarea; ring]
    exact neg_neg_of_pos (mul_pos hb (sub_pos.mpr hl₁))
  obtain ⟨a, d, had, hpair⟩ := Finset.card_eq_two.mp hLeft
  have hEither : (2 : Fin 10) = a ∨ 2 = d := by rw [hpair] at he; simpa using he
  obtain ⟨p, hp, hp2⟩ : ∃ p ∈ leftLabels b Q, p ≠ 2 := by
    rcases hEither with h | h
    · exact ⟨d, by simp [hpair], by rw [h]; exact had.symm⟩
    · exact ⟨a, by simp [hpair], by rw [h]; exact had⟩
  have p_ne : p ≠ 3 ∧ p ≠ 1 ∧ p ≠ 0 := by
    simpa [otherLabels] using (Finset.mem_filter.mp hp).1
  have hpL := (Finset.mem_filter.mp hp).2
  let m := (centralLabels b Q).orderEmbOfFin hCentral
  have hm (i : Fin 3) : m i ∈ centralLabels b Q := Finset.orderEmbOfFin_mem _ _ i
  have mc (i : Fin 3) : IsCentral b (Q (m i)) := (Finset.mem_filter.mp (hm i)).2
  have m_ne (i : Fin 3) : m i ≠ 3 ∧ m i ≠ 1 ∧ m i ≠ 0 := by
    simpa [otherLabels] using (Finset.mem_filter.mp (hm i)).1
  have m_ne_e (i : Fin 3) : m i ≠ 2 := fun h => by
    have hnc := (mc i).1
    rw [h] at hnc
    exact lt_asymm hnc (Finset.mem_filter.mp he).2
  have m_ne_p (i : Fin 3) : m i ≠ p := fun h => by
    have hnc := (mc i).1
    rw [h] at hnc
    exact lt_asymm hnc hpL
  let c := Q ∘ m
  have dBC : sarea ptD (ptB b) ptC = 1 := by unfold ptD ptB ptC sarea; ring
  have hsub : τ ≤ minTriangleArea ![ptD, ptB b, ptC, c 0, c 1, c 2] := by
    refine min_sub hmin _ ![0, 3, 1, m 0, m 1, m 2] (by decide) ?_ (by intro i; fin_cases i <;> rfl)
    rw [← List.nodup_ofFn]
    simp [List.ofFn_succ, (m_ne _).1.symm, (m_ne _).2.1.symm, (m_ne _).2.2.symm, m.injective.eq_iff]
  have hdist : Distributed ptD (ptB b) ptC (c 0) (c 1) (c 2) := by
    by_contra hn
    have h := ClusteredTriangle.minTriangleArea_lt_of_clustered (Or.inl (mc 0)) (Or.inl (mc 1)) (Or.inl (mc 2)) hn
    rw [triangleArea_eq, dBC, abs_one] at h
    change minTriangleArea ![ptD, ptB b, ptC, c 0, c 1, c 2] < _ at h
    linarith only [hsub, h]
  obtain ⟨e, he⟩ := DistributedMesh.exists_labelled (X := c) (by rw [dBC]; norm_num) hdist
    (lt_of_lt_of_le (by norm_num) hsub)
  let u := m ∘ e
  have hu := m.injective.comp e.injective
  let labels : Fin 8 → Fin 10 := ![0, 1, 2, 3, p, u 0, u 1, u 2]
  have hlabels : Function.Injective labels := by
    rw [← List.nodup_ofFn]
    simp [labels, u, List.ofFn_succ, p_ne.1.symm, p_ne.2.1.symm, p_ne.2.2.symm,
      hp2.symm, (m_ne _).1.symm, (m_ne _).2.1.symm, (m_ne _).2.2.symm, (m_ne_e _).symm,
      (m_ne_p _).symm, m.injective.eq_iff, e.injective.eq_iff]
  have hq : ∀ i : Fin 8, configuration b l (Q p) (Q (u 0)) (Q (u 1)) (Q (u 2)) i = Q (labels i) :=
    fun i => by fin_cases i <;> rfl
  refine ⟨⟨b, l, Q p, Q (u 0), Q (u 1), Q (u 2), hb, hb₂, hl, hl₁,
    fun i => hq i ▸ hs (labels i), min_sub hmin _ labels (by decide) hlabels hq, hpL,
    mc (e 0), mc (e 1), mc (e 2), he⟩⟩

namespace Frame

variable (F : Frame)

def E : Point := ptE F.l
def B : Point := ptB F.b
def Q : Fin 8 → Point := configuration F.b F.l F.P F.X F.Y F.Z

theorem dbc : sarea ptD F.B ptC = 1 := by unfold ptD B ptB ptC sarea; ring

theorem dbc_pos : 0 < sarea ptD F.B ptC := by rw [F.dbc]; norm_num

theorem dEC : sarea ptD F.E ptC = 1 - F.l := by unfold E ptD ptC ptE sarea; ring

theorem eBC : sarea F.E F.B ptC = 1 - (1 - F.b) * (1 - F.l) := by unfold E B ptE ptB ptC sarea; ring

theorem dEC_pos : 0 < sarea ptD F.E ptC := F.dEC ▸ sub_pos.mpr F.left_lt

theorem eBC_pos : 0 < sarea F.E F.B ptC := by
  rw [show sarea F.E F.B ptC = F.b + F.l * (1 - F.b) by unfold E B ptE ptB ptC sarea; ring]
  exact add_pos_of_pos_of_nonneg F.bottom_pos (mul_nonneg F.left_pos.le (by linarith only [F.bottom_half]))

theorem signed (i j k : Fin 8) (h : 0 < sarea (F.Q i) (F.Q j) (F.Q k)) :
    σ ≤ sarea (F.Q i) (F.Q j) (F.Q k) := by
  have hij : i ≠ j := by rintro rfl; rw [sarea_self₁₂] at h; exact h.false
  have hjk : j ≠ k := by rintro rfl; rw [sarea_self₂₃] at h; exact h.false
  have hik : i ≠ k := by rintro rfl; rw [sarea_self₁₃] at h; exact h.false
  have hp := two_le_abs (area_of_le_min F.floor i j k hij hjk hik)
  change 2 * τ ≤ |sarea (F.Q i) (F.Q j) (F.Q k)| at hp
  rw [abs_of_pos h] at hp
  linarith only [hp]

theorem nonzero (i j k : Fin 8) (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) :
    sarea (F.Q i) (F.Q j) (F.Q k) ≠ 0 :=
  sarea_ne_zero_of_min_pos (lt_of_lt_of_le (by norm_num) F.floor) i j k hij hjk hik

theorem one_inside (i j k m : Fin 8) (h : InTriangle (F.Q m) (F.Q i) (F.Q j) (F.Q k)) :
    3 * σ ≤ sarea (F.Q i) (F.Q j) (F.Q k) :=
  three_le_of_inside (by rw [show σ / 2 = τ by norm_num]; exact F.floor) h

theorem two_inside (i j k m n : Fin 8) (hm : InTriangle (F.Q m) (F.Q i) (F.Q j) (F.Q k))
    (hn : InTriangle (F.Q n) (F.Q i) (F.Q j) (F.Q k)) (h : m ≠ n) :
    (933 / 125 : ℝ) * σ ≤ sarea (F.Q i) (F.Q j) (F.Q k) := by
  have hk := Kc_le_of_two_inside (s := σ) (by norm_num) (by rw [show σ / 2 = τ by norm_num]; exact F.floor) h hm hn
  have sq : (433 / 250 : ℝ) < Real.sqrt 3 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  unfold Kc at hk
  linarith only [hk, sq]

theorem three_inside (i j k m n p : Fin 8) (hm : InTriangle (F.Q m) (F.Q i) (F.Q j) (F.Q k))
    (hn : InTriangle (F.Q n) (F.Q i) (F.Q j) (F.Q k)) (hp : InTriangle (F.Q p) (F.Q i) (F.Q j) (F.Q k))
    (h₁ : m ≠ n) (h₂ : m ≠ p) (h₃ : n ≠ p) : (4427 / 500 : ℝ) * σ ≤ sarea (F.Q i) (F.Q j) (F.Q k) := by
  obtain ⟨hab, hbc, hac, hma, hmb, hmc⟩ := inTriangle_ne_idx hm
  obtain ⟨-, -, -, hna, hnb, hnc⟩ := inTriangle_ne_idx hn
  obtain ⟨-, -, -, hpa, hpb, hpc⟩ := inTriangle_ne_idx hp
  have hi : Function.Injective ![i, j, k, m, n, p] := by
    rw [← List.nodup_ofFn]
    simp [List.ofFn_succ, hab, hbc, hac, hma.symm, hmb.symm, hmc.symm, hna.symm, hnb.symm, hnc.symm,
      hpa.symm, hpb.symm, hpc.symm, h₁, h₂, h₃]
  exact QuadrilateralThree.three_triangle_cost (t := .affine) F.floor _ _ _ _ _ _ hi hm hn hp

/-- An affine line takes the barycentric convex combination of its three vertex values. -/
theorem line_pos {U V A B C X : Point} (h : InTriangle X A B C)
    (ha : 0 ≤ sarea U V A) (hb : 0 ≤ sarea U V B) (hc : 0 < sarea U V C) :
    0 < sarea U V X := by
  have e := Nine.UnbalancedRightHull.sarea_bary A B C X U V
  by_contra! hn
  linarith only [e, mul_nonpos_of_nonneg_of_nonpos (inTri_pos h).le hn,
    mul_nonneg h.2.1.le ha, mul_nonneg h.2.2.le hb, mul_pos h.1 hc]

end Frame

end Heilbronn.Ten.AdjacentCorners.TwoThreeTwo
