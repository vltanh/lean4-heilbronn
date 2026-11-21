module

public import Heilbronn.Ten.Corners.AdjacentCorners.OneTwoFour.RightHull
public import Heilbronn.Ten.Hulls.ClusteredTriangle
public import Heilbronn.Ten.Hulls.DistributedMesh

/-!
# The distributed mesh of the triangular right hull
-/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.AdjacentCorners.OneTwoFour.Triangular

open Nine.CornerFamilies Nine.TypeII

local notation "σ" => ((93 : ℝ) / 1000)
local notation "τ" => ((93073 : ℝ) / 2000000)
local notation "Γ" => ((11 + 3 * Real.sqrt 5) / 2)

variable (F : Frame)

def R : Point := F.right 0
def X : Point := F.right 1
def Y : Point := F.right 2
def Z : Point := F.right 3

/-- The interior labels X, Y, Z are on the sides CR, RB, BC. -/
def Mesh : Prop := MeshLabelled F.B (R F) F.C (X F) (Z F) (Y F)

theorem outer_pos : 0 < sarea F.B (R F) F.C := by
  rw [sarea_cycle F.C F.B (R F)]
  exact F.right_ccw 0

theorem outer_cap : sarea F.B (R F) F.C ≤ 1 - F.b := by
  rw [sarea_cycle F.C F.B (R F), F.right_area]
  have h := mul_nonneg (sub_nonneg.mpr F.bottom_lt.le) (F.right_mem 0).2.2.1
  change 0 ≤ (1 - F.b) * (R F).2 at h
  have hx : (R F).1 ≤ 1 := (F.right_mem 0).2.1
  linarith only [h, hx]

private theorem right_floor_config (r : Fin 4 → Fin 4) (hr : Function.Injective r) :
    τ ≤ minTriangleArea ![F.B, F.right (r 0), F.C, F.right (r 1), F.right (r 2), F.right (r 3)] := by
  have h := F.right_min r hr
  exact min_sub h _ ![0, 2, 1, 3, 4, 5] (by decide) (by decide) (fun i => by fin_cases i <;> rfl)

private def permute (r : Fin 4 → Fin 4) (hr : Function.Injective r) : Frame :=
  { F with
    right := F.right ∘ r
    right_mem := fun i => F.right_mem (r i)
    right_sign := fun i => F.right_sign (r i)
    floor := by
      let g : Fin 10 → Fin 10 := Fin.append (Fin.castAdd 4) (Fin.natAdd 6 ∘ r)
      have hg : Function.Injective g := by
        apply Fin.append_injective_iff.mpr
        refine ⟨Fin.castAdd_injective 6 4, (Fin.natAdd_injective 4 6).comp hr, ?_⟩
        intro i j hn
        have e := congrArg Fin.val hn
        simp at e
        omega
      apply min_sub F.floor _ g (by decide) hg
      intro i
      refine Fin.addCases (m := 6) (n := 4) (fun j => ?_) (fun j => ?_) i
      · simp [configuration, g]
      · simp [configuration, g] }

/-- At the fine threshold the right triple is distributed and can be assigned the mesh labels. -/
theorem mesh_exists (T : RightTriangle F) : ∃ G : Frame, Mesh G := by
  have choose : ∀ a : Fin 4, ∃ u v w : Fin 4, Function.Injective (![a, u, v, w] : Fin 4 → Fin 4) := by
    decide +kernel
  obtain ⟨u, v, w, hu⟩ := choose T.apex
  let r : Fin 4 → Fin 4 := ![T.apex, u, v, w]
  let I : Fin 3 → Point := F.right ∘ Fin.tail r
  let A := F.B
  let B := F.right T.apex
  let C := F.C
  have hp : 0 < sarea A B C := by
    rw [sarea_cycle F.C F.B (F.right T.apex)]
    exact F.right_ccw T.apex
  have cap : sarea A B C ≤ 1 - F.b := by
    have h := F.right_area (F.right T.apex)
    have k := mul_nonneg (sub_nonneg.mpr F.bottom_lt.le) (F.right_mem T.apex).2.2.1
    have a : sarea A B C = sarea F.C F.B (F.right T.apex) := sarea_cycle _ _ _
    linarith only [a, h, k, (F.right_mem T.apex).2.1]
  have into (i : Fin 3) : InsideTriangle (I i) A B C := by
    have hi : r i.succ ≠ T.apex := by
      intro h
      exact Fin.succ_ne_zero i (hu h)
    exact Or.inl (inTri_rot (T.inside _ hi))
  have hfloor : τ ≤ minTriangleArea ![A, B, C, I 0, I 1, I 2] :=
    right_floor_config F r hu
  have dist : Distributed A B C (I 0) (I 1) (I 2) := by
    by_contra h
    have u := ClusteredTriangle.minTriangleArea_lt_of_clustered (into 0) (into 1) (into 2) h
    rw [triangleArea_eq, abs_of_pos hp] at u
    linarith only [u, hfloor, cap, F.bottom_pos]
  obtain ⟨e, he⟩ := DistributedMesh.exists_labelled hp dist ((by norm_num : 0 < τ).trans_le hfloor)
  let sep : Fin 3 → Fin 3 := ![0, 2, 1]
  let order : Fin 4 → Fin 4 := Fin.cons T.apex (Fin.tail r ∘ e ∘ sep)
  have hd : Function.Injective order := by
    apply Fin.cons_injective_iff.mpr
    refine ⟨?_, ((hu.comp (Fin.succ_injective 3)).comp e.injective).comp (by decide),⟩
    rintro ⟨j, hj⟩
    exact Fin.succ_ne_zero _ (hu hj)
  let G := permute F order hd
  exact ⟨G, he⟩

end Heilbronn.Ten.AdjacentCorners.OneTwoFour.Triangular
