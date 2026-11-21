module

public import Heilbronn.Ten.Corners.AdjacentCorners.TwoThreeTwo.Quadrilateral.Evaluation

/-!
# Exclusion of the quadrilateral-left hull
-/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.AdjacentCorners.TwoThreeTwo.Quadrilateral

open Nine.TypeII

private theorem realizes_decide {a : ℝ} (h : a ≠ 0) : realizes (decide (0 < a)) a := by
  by_cases ha : 0 < a
  · simp [realizes, ha]
  · simpa [realizes, ha] using h.lt_or_gt.resolve_right ha

/-- Positive area removes zero signs, so each configuration realizes a sign row. -/
theorem realized_signs (F : Frame) : ∃ s : Signs, s.Realized F := by
  let e := decide (0 < sarea F.E ptC F.Z)
  let a := decide (0 < sarea ptC F.P F.X)
  let x := decide (0 < if e then sarea F.E F.Y F.Z else sarea F.E F.X F.Z)
  let d := decide (0 < sarea F.P F.Y F.Z)
  refine ⟨⟨e, a, x, d⟩, ?_, ?_, ?_, ?_⟩
  · exact realizes_decide (F.nonzero 2 1 7 (by decide) (by decide) (by decide))
  · exact realizes_decide (F.nonzero 1 4 5 (by decide) (by decide) (by decide))
  · apply realizes_decide
    by_cases he : e = true
    · simp only [he, ite_true]
      exact F.nonzero 2 6 7 (by decide) (by decide) (by decide)
    · simp only [he]
      exact F.nonzero 2 5 7 (by decide) (by decide) (by decide)
  · exact realizes_decide (F.nonzero 4 6 7 (by decide) (by decide) (by decide))

theorem signs_exhaustive (s : Signs)
    (hc : ¬ (s.eta = false ∧ s.delta = false))
    (he : ¬ (s.epsilon = true ∧ s.eta = true ∧ s.xi = true ∧ s.delta = false)) :
    ∃ i, rowSigns i = s := by
  rcases s with ⟨e, a, x, d⟩
  cases e <;> cases a <;> cases x <;> cases d <;>
    first
    | exact (hc ⟨rfl, rfl⟩).elim
    | exact (he ⟨rfl, rfl, rfl, rfl⟩).elim
    | decide +kernel

/-- Five direct contradictions and eleven fixed cubic rows exhaust this branch. -/
theorem contradiction (F : Frame) (shape : Nine.QuadrilateralHull.ConvexQuad ptD F.E F.P F.B) :
    False := by
  have H := F.quadrilateral_left_bounds shape
  have G := F.quad_cuts shape H
  obtain ⟨s, hs⟩ := realized_signs F
  have hc : ¬ (s.eta = false ∧ s.delta = false) := by
    intro h
    exact F.impossible_cluster G (by simpa [realizes, h.1] using hs.eta)
      (by simpa [realizes, h.2] using hs.delta)
  have he : ¬ (s.epsilon = true ∧ s.eta = true ∧ s.xi = true ∧ s.delta = false) := by
    intro h
    exact F.impossible_exterior shape H (by simpa [realizes, h.1, h.2.2.1] using hs.xi)
      (by simpa [realizes, h.2.2.2] using hs.delta)
  obtain ⟨i, rfl⟩ := signs_exhaustive s hc he
  have hb := raw_bounds F H G (rowSigns i).epsilon hs.epsilon
  have signs := sign_catalogue F shape H G (rowSigns i) hs
  apply row_false i (scaled F _) (scaled_mem F _ hb)
  intro f hf
  exact factor_nonnegative F (rowSigns i) f hb signs (List.all_eq_true.mp (coverage i) f hf)

end Heilbronn.Ten.AdjacentCorners.TwoThreeTwo.Quadrilateral
