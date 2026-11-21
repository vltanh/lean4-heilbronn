module

public import Heilbronn.Ten.Corners.AdjacentCorners.TwoThreeTwo.LeftHull

/-!
# The EC cut for a triangular left hull
-/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.AdjacentCorners.TwoThreeTwo.Frame

open Nine.TypeII Nine.CornerFamilies

local notation "σ" => ((93 : ℝ) / 1000)

variable (F : Frame)

theorem left_triangle_cost (h : InTriangle F.P ptD F.E F.B) :
    3 * σ ≤ F.b * (1 - F.l) := by
  have e : sarea ptD F.E F.B = F.b * (1 - F.l) := by unfold ptD E B ptE ptB sarea; ring
  have k := F.one_inside 0 2 3 4 h
  change 3 * σ ≤ sarea ptD F.E F.B at k
  rwa [e] at k

theorem left_y_floor (h : InTriangle F.P ptD F.E F.B) :
    σ ≤ F.b * F.P.2 := by
  have q := F.signed 2 3 4 h.2.1
  change σ ≤ sarea F.E F.B F.P at q
  have e : sarea F.E F.B F.P = F.b * F.P.2 + F.l * (F.P.1 - F.b) := by
    unfold E B ptE ptB sarea
    ring
  linarith only [e, q, mul_nonpos_of_nonneg_of_nonpos F.left_pos.le (sub_nonpos.mpr F.P_horizontal_lt.le)]

def free : Finset (Fin 8) := {4, 5, 6, 7}

theorem cut_in (h : InTriangle F.P ptD F.E F.B) (i : Fin 8) (hi : i ∈ free) :
    (0 < sarea F.E ptC (F.Q i) → InTriangle (F.Q i) ptD F.E ptC) ∧
      (sarea F.E ptC (F.Q i) < 0 → InTriangle (F.Q i) F.E F.B ptC) := by
  fin_cases i <;> simp [free] at hi
  · change (0 < sarea F.E ptC F.P → InTriangle F.P ptD F.E ptC) ∧
      (sarea F.E ptC F.P < 0 → InTriangle F.P F.E F.B ptC)
    refine ⟨fun a => ⟨h.1, a, ?_⟩, fun a => ⟨h.2.1, F.bCP, ?_⟩⟩
    · rw [sarea_cycle F.P ptC ptD, sarea_cycle ptD F.P ptC]; exact F.dPC
    · rw [sarea_swap₁₂ F.E ptC]; exact neg_pos.mpr a
  · exact F.central_cut F.centralX
  · exact F.central_cut F.centralY
  · exact F.central_cut F.centralZ

private theorem cut_ne (i : Fin 8) (hi : i ∈ free) : sarea F.E ptC (F.Q i) ≠ 0 := by
  apply F.nonzero 2 1 i (by decide)
  · intro eq; subst i; exact (by decide : 1 ∉ free) hi
  · intro eq; subst i; exact (by decide : 2 ∉ free) hi

private theorem DPC_of_DEC (hP : sarea F.E ptC F.P < 0) {X : Point} (hc : IsCentral F.b X)
    (h : InTriangle X ptD F.E ptC) : InTriangle X ptD F.P ptC := by
  refine ⟨F.dP_central hc, ?_, hc.2.2⟩
  have e : 0 < sarea F.P ptC F.E := by
    rw [sarea_swap₁₂ ptC F.P, sarea_cycle F.E ptC F.P]
    exact neg_pos.mpr hP
  have d : 0 < sarea F.P ptC ptD := by rw [sarea_cycle ptD F.P ptC]; exact F.dPC
  exact line_pos (inTri_rot h) e.le (sarea_self₂₃ _ _).ge d

/-- Exactly one point is below EC, and it is the mesh vertex X. -/
theorem triangle_cut (hP : InTriangle F.P ptD F.E F.B) :
    0 < sarea F.E ptC F.P ∧ sarea F.E ptC F.X < 0 ∧
      0 < sarea F.E ptC F.Y ∧ 0 < sarea F.E ptC F.Z := by
  classical
  let up := free.filter fun i => 0 < sarea F.E ptC (F.Q i)
  let down := free.filter fun i => ¬ 0 < sarea F.E ptC (F.Q i)
  have eqsum : up.card + down.card = 4 := by
    unfold up down
    rw [Finset.card_filter_add_card_filter_not]
    decide
  have hUp (i : Fin 8) (hi : i ∈ up) : InTriangle (F.Q i) ptD F.E ptC := by
    obtain ⟨ha, hb⟩ := Finset.mem_filter.mp hi
    exact (F.cut_in hP i ha).1 hb
  have hNeg (i : Fin 8) (hi : i ∈ down) : sarea F.E ptC (F.Q i) < 0 := by
    obtain ⟨ha, hb⟩ := Finset.mem_filter.mp hi
    exact (F.cut_ne i ha).lt_or_gt.resolve_right hb
  have hDown (i : Fin 8) (hi : i ∈ down) : InTriangle (F.Q i) F.E F.B ptC :=
    (F.cut_in hP i (Finset.mem_filter.mp hi).1).2 (hNeg i hi)
  have upCap : up.card ≤ 3 := by
    have hs : (up : Set (Fin 8)) ⊆ {i | InTriangle (F.Q i) (F.Q 0) (F.Q 2) (F.Q 1)} :=
      fun i hi => hUp i hi
    have h := Set.ncard_le_ncard hs
    rw [Set.ncard_coe_finset] at h
    exact h.trans (TriangleOccupancy.ncard_inside_le_three F.square F.floor F.dEC_pos)
  have downCap : down.card ≤ 2 := by
    by_contra! hd
    obtain ⟨i, hi, j, hj, k, hk, hij, hik, hjk⟩ := Finset.two_lt_card.mp hd
    have hCost := F.three_inside 2 3 1 i j k (hDown i hi) (hDown j hj) (hDown k hk) hij hik hjk
    change (4427 / 500 : ℝ) * σ ≤ sarea F.E F.B ptC at hCost
    have hproduct := mul_le_mul_of_nonneg_right (show F.b ≤ 1 - F.b by linarith only [F.bottom_half])
      (sub_nonneg.mpr F.left_lt.le)
    linarith only [hCost, F.eBC, hproduct, F.left_triangle_cost hP]
  have downOne : down.card = 1 := by
    by_contra hn
    have dh : 1 < down.card := by omega
    have uh : 1 < up.card := by omega
    obtain ⟨i, hi, j, hj, hne⟩ := Finset.one_lt_card.mp dh
    obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp uh
    have c₁ := F.two_inside 2 3 1 i j (hDown i hi) (hDown j hj) hne
    have c₂ := F.two_inside 0 2 1 a b (hUp a ha) (hUp b hb) hab
    change (933 / 125 : ℝ) * σ ≤ sarea F.E F.B ptC at c₁
    change (933 / 125 : ℝ) * σ ≤ sarea ptD F.E ptC at c₂
    have e : sarea ptD F.E ptC + 2 * sarea F.E F.B ptC = 2 - (1 - 2 * F.b) * (1 - F.l) := by
      rw [F.dEC, F.eBC]
      ring
    linarith only [c₁, c₂, e,
      mul_nonneg (show 0 ≤ 1 - 2 * F.b by linarith only [F.bottom_half]) (sub_nonneg.mpr F.left_lt.le)]
  have no_pair (i j : Fin 8) (hi : i ∈ down) (hj : j ∈ down) : i = j :=
    Finset.card_le_one.mp downOne.le i hi j hj
  have ecp : 0 < sarea F.E ptC F.P := by
    by_contra h
    have pd : (4 : Fin 8) ∈ down := Finset.mem_filter.mpr ⟨by decide, h⟩
    have pu (i : Fin 8) (hi : i ∈ free) (hn : i ≠ 4) : i ∈ up := by
      refine Finset.mem_filter.mpr ⟨hi, ?_⟩
      by_contra hN
      exact hn (no_pair i 4 (Finset.mem_filter.mpr ⟨hi, hN⟩) pd)
    have xc := F.DPC_of_DEC (hNeg 4 pd) F.centralX (hUp 5 (pu 5 (by decide) (by decide)))
    have yc := F.DPC_of_DEC (hNeg 4 pd) F.centralY (hUp 6 (pu 6 (by decide) (by decide)))
    have zc := F.DPC_of_DEC (hNeg 4 pd) F.centralZ (hUp 7 (pu 7 (by decide) (by decide)))
    have hCost := F.three_inside 0 4 1 5 6 7 xc yc zc (by decide) (by decide) (by decide)
    change (4427 / 500 : ℝ) * σ ≤ sarea ptD F.P ptC at hCost
    have e : sarea ptD F.P ptC = 1 - F.P.2 := by unfold ptD ptC sarea; ring
    have hprod := mul_le_mul_of_nonneg_right F.bottom_half F.P_square.2.2.1
    linarith only [hCost, e, F.left_y_floor hP, hprod]
  obtain ⟨-, -, -, -, -, -, -, -, -, cyz, -, -, czx⟩ :=
    mesh_ccw F.dbc_pos F.mesh
  have ecx : sarea F.E ptC F.X < 0 := by
    rcases (F.cut_ne 5 (by decide)).lt_or_gt with hn | hx
    · exact hn
    · exfalso
      have hz := F.central_positive_EC_from_ray F.Z_square F.X_square czx hx
      have hy := F.central_positive_EC_from_ray F.Y_square F.Z_square cyz hz
      obtain ⟨i, hi⟩ := Finset.card_pos.mp (by omega : 0 < down.card)
      obtain ⟨hi, hn⟩ := Finset.mem_filter.mp hi
      fin_cases i <;> simp [free] at hi
      exacts [hn ecp, hn hx, hn hy, hn hz]
  have neg5 : (5 : Fin 8) ∈ down := Finset.mem_filter.mpr ⟨by decide, not_lt_of_ge ecx.le⟩
  have other (i : Fin 8) (hi : i ∈ free) (hn : i ≠ 5) : 0 < sarea F.E ptC (F.Q i) := by
    by_contra hn'
    exact hn (no_pair i 5 (Finset.mem_filter.mpr ⟨hi, hn'⟩) neg5)
  exact ⟨ecp, ecx, other 6 (by decide) (by decide), other 7 (by decide) (by decide)⟩

end Heilbronn.Ten.AdjacentCorners.TwoThreeTwo.Frame
