module

public import Heilbronn.Ten.Corners.AdjacentCorners.OneThreeThree.Setup
public import Heilbronn.Nine.Corners.CornerFamilies.SupportTriangle

/-!
# The triangular right hull and the two extreme support rays
-/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.AdjacentCorners.OneThreeThree

open Nine.CornerFamilies Nine.TypeII

local notation "τ" => ((93 : ℝ) / 2000)

variable {F : Frame}

theorem right_floor (F : Frame) : τ ≤ minTriangleArea ![F.B, F.C, F.H, F.G, F.R] :=
  min_sub F.floor _ ![2, 3, 7, 8, 9] (by decide) (by decide) (fun i => by fin_cases i <;> rfl)

theorem right_nonzero_C (F : Frame) (i j : Fin 3) (h : i ≠ j) :
    sarea F.C (F.right i) (F.right j) ≠ 0 := by
  have hi : (3 : Fin 10) ≠ Fin.natAdd 7 i := by intro e; have h := congrArg Fin.val e; simp at h; omega
  have hj : (3 : Fin 10) ≠ Fin.natAdd 7 j := by intro e; have h := congrArg Fin.val e; simp at h; omega
  have h := F.nonzero 3 (Fin.natAdd 7 i) (Fin.natAdd 7 j) hi ((Fin.natAdd_injective 3 7).ne h) hj
  rwa [F.vertices_right, F.vertices_right] at h

theorem right_nonzero_B (F : Frame) (i j : Fin 3) (h : i ≠ j) :
    sarea F.B (F.right i) (F.right j) ≠ 0 := by
  have hi : (2 : Fin 10) ≠ Fin.natAdd 7 i := by intro e; have h := congrArg Fin.val e; simp at h; omega
  have hj : (2 : Fin 10) ≠ Fin.natAdd 7 j := by intro e; have h := congrArg Fin.val e; simp at h; omega
  have h := F.nonzero 2 (Fin.natAdd 7 i) (Fin.natAdd 7 j) hi ((Fin.natAdd_injective 3 7).ne h) hj
  rwa [F.vertices_right, F.vertices_right] at h

/-- The actual apex H and the two interior right labels of a triangular hull. -/
structure RightTriangle (F : Frame) : Prop where
  g_inside : InTriangle F.G F.C F.B F.H
  r_inside : InTriangle F.R F.C F.B F.H

/-- The virtual apex and its two distinct actual leg contacts. -/
structure RightSupport (F : Frame) where
  apex : Point
  inContainer : apex ∈ convexHull ℝ ({F.C, F.B, (1, 0)} : Set Point)
  ccw : 0 < sarea F.C F.B apex
  cap : sarea F.C F.B apex ≤ 1 - F.b
  lower : F.H ∈ openSegment ℝ F.B apex
  upper : F.G ∈ openSegment ℝ F.C apex
  inside : F.R ∈ convexHull ℝ ({F.C, F.B, apex} : Set Point)

theorem right_hull (F : Frame) :
    (∃ G : Frame, RightTriangle G) ∨ (∃ G : Frame, Nonempty (RightSupport G)) := by
  obtain ⟨u, hu⟩ := exists_extreme_left F.C F.B F.right F.right_ccw (right_nonzero_C F)
  obtain ⟨v, hv⟩ := exists_extreme_right F.C F.B F.right F.right_ccw (right_nonzero_B F)
  by_cases h : u = v
  · subst v
    have choose : ∀ a : Fin 3, ∃ b c : Fin 3, Function.Injective (![a, b, c] : Fin 3 → Fin 3) := by
      decide +kernel
    obtain ⟨i, j, d⟩ := choose u
    let G := F.reorder ![u, i, j] d
    have ni : i ≠ u := fun e => (by decide : (1 : Fin 3) ≠ 0) (d e)
    have nj : j ≠ u := fun e => (by decide : (2 : Fin 3) ≠ 0) (d e)
    exact Or.inl ⟨G, ⟨inTriangle_of_extreme (F.right_ccw i) (hu i ni) (hv i ni),
      inTriangle_of_extreme (F.right_ccw j) (hu j nj) (hv j nj)⟩⟩
  · have choose : ∀ a b : Fin 3, a ≠ b → ∃ c : Fin 3, Function.Injective (![a, b, c] : Fin 3 → Fin 3) := by
      decide +kernel
    obtain ⟨i, d⟩ := choose v u (Ne.symm h)
    let G := F.reorder ![v, u, i] d
    have ni : i ≠ v := fun e => (by decide : (2 : Fin 3) ≠ 0) (d e)
    have nj : i ≠ u := fun e => (by decide : (2 : Fin 3) ≠ 1) (d e)
    have eq : sarea F.C F.B (1, 0) = 1 - F.b := by rw [F.right_area]; ring
    have Δ : 0 < sarea F.C F.B (1, 0) := by rw [eq]; exact sub_pos.mpr F.bottom_lt
    obtain ⟨_, utop, -, -⟩ := sarea_nonneg_of_mem_convexHull Δ.le (F.right_subset u)
    obtain ⟨vbottom, -, -, -⟩ := sarea_nonneg_of_mem_convexHull Δ.le (F.right_subset v)
    obtain ⟨O, ho, cap, top, bottom, inner, cont⟩ := support_apex Δ (F.right_ccw u) utop
      (F.right_ccw v) vbottom (hu v (Ne.symm h)) (hv u h)
    exact Or.inr ⟨G, ⟨⟨O, cont, ho, eq ▸ cap, bottom, top,
      inner _ (F.right_ccw i).le (hu i nj).le (hv i ni).le⟩⟩⟩

end Heilbronn.Ten.AdjacentCorners.OneThreeThree
