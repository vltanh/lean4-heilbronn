module

public import Heilbronn.Ten.Corners.AdjacentCorners.OneTwoFour.Setup

/-!
# The right hull by its two extreme rays
-/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.AdjacentCorners.OneTwoFour

open Nine.TypeII Nine.CornerFamilies

local notation "τ" => ((93073 : ℝ) / 2000000)

namespace Frame

variable (F : Frame)

/-- The actual right configuration can be put in any prescribed order. -/
theorem right_min (r : Fin 4 → Fin 4) (h : Function.Injective r) :
    τ ≤ minTriangleArea (Fin.append ![F.B, F.C] (F.right ∘ r)) := by
  let f := Fin.append (![3, 1] : Fin 2 → Fin 10) (Fin.natAdd 6 ∘ r)
  have hf : Function.Injective f := by
    refine Fin.append_injective_iff.mpr ⟨by decide, (Fin.natAdd_injective 4 6).comp h, ?_⟩
    intro i j hn
    have e := congrArg Fin.val hn
    fin_cases i <;> simp at e <;> omega
  apply min_sub F.floor _ f (by decide) hf
  intro i
  refine Fin.addCases (m := 2) (n := 4) (fun i => ?_) (fun i => ?_) i
  · fin_cases i <;> rfl
  · simp [f, Function.comp_apply, configuration]

theorem right_nonzero_C (i j : Fin 4) (h : i ≠ j) :
    sarea F.C (F.right i) (F.right j) ≠ 0 := by
  have h₁ : (1 : Fin 10) ≠ Fin.natAdd 6 i := fun e => by have he := congrArg Fin.val e; simp at he; omega
  have h₂ : (1 : Fin 10) ≠ Fin.natAdd 6 j := fun e => by have he := congrArg Fin.val e; simp at he; omega
  have h := F.nonzero 1 (Fin.natAdd 6 i) (Fin.natAdd 6 j) h₁ (Fin.natAdd_injective 4 6 |>.ne h) h₂
  rwa [F.vertices_right, F.vertices_right] at h

theorem right_nonzero_B (i j : Fin 4) (h : i ≠ j) :
    sarea F.B (F.right i) (F.right j) ≠ 0 := by
  have h₁ : (3 : Fin 10) ≠ Fin.natAdd 6 i := fun e => by have he := congrArg Fin.val e; simp at he; omega
  have h₂ : (3 : Fin 10) ≠ Fin.natAdd 6 j := fun e => by have he := congrArg Fin.val e; simp at he; omega
  have h := F.nonzero 3 (Fin.natAdd 6 i) (Fin.natAdd 6 j) h₁ (Fin.natAdd_injective 4 6 |>.ne h) h₂
  rwa [F.vertices_right, F.vertices_right] at h

end Frame

/-- Coincident extreme indices give one actual apex and three interior points. -/
structure RightTriangle (F : Frame) where
  apex : Fin 4
  inside : ∀ i, i ≠ apex → InTriangle (F.right i) F.C F.B (F.right apex)

/-- Distinct extreme indices give a virtual apex and two actual contacts. -/
structure Support (F : Frame) where
  r : Fin 4 → Fin 4
  distinct : Function.Injective r
  apex : Point
  inContainer : apex ∈ convexHull ℝ ({F.C, F.B, (1, 0)} : Set Point)
  ccw : 0 < sarea F.C F.B apex
  cap : sarea F.C F.B apex ≤ 1 - F.b
  lower : F.right (r 0) ∈ openSegment ℝ F.B apex
  upper : F.right (r 1) ∈ openSegment ℝ F.C apex
  first : F.right (r 2) ∈ convexHull ℝ ({F.C, F.B, apex} : Set Point)
  second : F.right (r 3) ∈ convexHull ℝ ({F.C, F.B, apex} : Set Point)

namespace Support

variable {F : Frame} (S : Support F)

def H : Point := F.right (S.r 0)
def G : Point := F.right (S.r 1)
def U : Point := F.right (S.r 2)
def V : Point := F.right (S.r 3)

def area : ℝ := sarea F.C F.B S.apex

theorem floor : τ ≤ minTriangleArea ![F.B, F.C, S.H, S.G, S.U, S.V] := by
  have h := F.right_min S.r S.distinct
  have e : Fin.append (![F.B, F.C] : Fin 2 → Point) (F.right ∘ S.r) =
      (![F.B, F.C, S.H, S.G, S.U, S.V] : Fin 6 → Point) := by
    funext i
    fin_cases i <;> rfl
  rwa [e] at h

theorem apex_square : S.apex ∈ unitSquare := by
  obtain ⟨a, d, c, ha, hd, hc, hs, he⟩ := exists_bary_of_mem_convexHull S.inContainer
  rw [he]
  have hbd := mul_le_mul_of_nonneg_left F.bottom_half hd
  have hh := mul_nonneg hd F.bottom_pos.le
  unfold Frame.C Frame.B ptC ptB
  change 0 ≤ a * 1 + d * F.b + c * 1 ∧ a * 1 + d * F.b + c * 1 ≤ 1 ∧
    0 ≤ a * 1 + d * 0 + c * 0 ∧ a * 1 + d * 0 + c * 0 ≤ 1
  refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith only [ha, hd, hc, hs, hh, hbd]

end Support

/-- The same support-apex lemma used in the nine-point endpoint proof fixes both alternatives. -/
theorem right_hull (F : Frame) : Nonempty (RightTriangle F) ∨ Nonempty (Support F) := by
  obtain ⟨f, hf⟩ := exists_extreme_left F.C F.B F.right F.right_ccw F.right_nonzero_C
  obtain ⟨h, hh⟩ := exists_extreme_right F.C F.B F.right F.right_ccw F.right_nonzero_B
  by_cases he : h = f
  · subst h
    exact Or.inl ⟨⟨f, fun i hi => inTriangle_of_extreme (F.right_ccw i) (hf i hi) (hh i hi)⟩⟩
  · right
    have choose : ∀ h f : Fin 4, h ≠ f →
        ∃ i j : Fin 4, Function.Injective (![h, f, i, j] : Fin 4 → Fin 4) := by decide +kernel
    obtain ⟨i, j, hij⟩ := choose h f he
    let r : Fin 4 → Fin 4 := ![h, f, i, j]
    have hiH : i ≠ h := fun e => (by decide : (2 : Fin 4) ≠ 0) (hij e)
    have hiF : i ≠ f := fun e => (by decide : (2 : Fin 4) ≠ 1) (hij e)
    have hjH : j ≠ h := fun e => (by decide : (3 : Fin 4) ≠ 0) (hij e)
    have hjF : j ≠ f := fun e => (by decide : (3 : Fin 4) ≠ 1) (hij e)
    have eq : sarea F.C F.B (1, 0) = 1 - F.b := by rw [F.right_area]; ring
    have hΔ : 0 < sarea F.C F.B (1, 0) := by rw [eq]; exact sub_pos.mpr F.bottom_lt
    obtain ⟨_, fpos, -, -⟩ := sarea_nonneg_of_mem_convexHull hΔ.le (F.right_subset f)
    obtain ⟨hpos, -, -, -⟩ := sarea_nonneg_of_mem_convexHull hΔ.le (F.right_subset h)
    obtain ⟨R, hR, cap, top, bottom, inside, container⟩ := support_apex hΔ (F.right_ccw f) fpos
      (F.right_ccw h) hpos (hf h he) (hh f (Ne.symm he))
    exact ⟨⟨r, hij, R, container, hR, eq ▸ cap, bottom, top,
      inside _ (F.right_ccw i).le (hf i hiF).le (hh i hiH).le,
      inside _ (F.right_ccw j).le (hf j hjF).le (hh j hjH).le⟩⟩

end Heilbronn.Ten.AdjacentCorners.OneTwoFour
