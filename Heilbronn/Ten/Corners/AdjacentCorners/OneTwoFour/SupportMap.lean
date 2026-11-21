module

public import Heilbronn.Ten.Corners.AdjacentCorners.OneTwoFour.RightHull

/-!
# Affine normalization of the physical support triangle
-/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.AdjacentCorners.OneTwoFour

open Nine.TypeII
open Nine.OppositeCorners (halfSquareConfig)

local notation "σ" => ((93 : ℝ) / 1000)

namespace Support

variable {F : Frame} (S : Support F)

def normalized_threshold : ℝ := σ / S.area

def map : Point → Point := hsMap F.B F.C S.apex

theorem area_pos : 0 < S.area := S.ccw

theorem negative_orientation : sarea F.B F.C S.apex = -S.area := by
  unfold area
  rw [sarea_swap₁₂ F.C F.B]

theorem clockwise : sarea F.B F.C S.apex < 0 := by rw [S.negative_orientation]; exact neg_neg_of_pos S.area_pos

theorem map_B : S.map F.B = hsA := hsMap_U S.clockwise.ne

theorem map_C : S.map F.C = hsE := hsMap_V S.clockwise.ne

theorem map_apex : S.map S.apex = (0, 1) := hsMap_W S.clockwise.ne

theorem map_area (P Q R : Point) :
    sarea (S.map P) (S.map Q) (S.map R) = -(1 / S.area) * sarea P Q R := by
  obtain ⟨a, b, c, d, e, g, det, val⟩ := hsMap_affine F.B F.C S.apex S.clockwise.ne
  simp only [map, ← val, sarea_affineMap, det, S.negative_orientation, div_neg]

theorem map_min {n : ℕ} (P : Fin n → Point) :
    minTriangleArea (S.map ∘ P) = (1 / S.area) * minTriangleArea P := by
  obtain ⟨a, b, c, d, e, g, det, val⟩ := hsMap_affine F.B F.C S.apex S.clockwise.ne
  have eq : S.map = affineMap a b c d e g := funext (fun X => (val X).symm)
  rw [eq, minTriangleArea_affineMap, det, S.negative_orientation, div_neg, abs_neg,
    abs_of_pos (one_div_pos.mpr S.area_pos)]

theorem map_mem {P : Point} (hp : P ∈ convexHull ℝ ({F.B, F.C, S.apex} : Set Point)) :
    S.map P ∈ halfSquare := by
  obtain ⟨a, b, c, ha, hb, hc, h, rfl⟩ := exists_bary_of_mem_convexHull hp
  unfold map
  rw [hsMap_bary S.clockwise.ne h]
  exact ⟨hb, by linarith only [hc], by linarith only [h, ha]⟩

end Support

/-- Coordinates and exact affine relations of the four other actual labels. -/
structure Normal {F : Frame} (S : Support F) where
  h : ℝ
  f : ℝ
  h0 : 0 < h
  h1 : h < 1
  f0 : 0 < f
  f1 : f < 1
  Hcoord : S.H = (1 - h) • F.B + h • S.apex
  Gcoord : S.G = f • F.C + (1 - f) • S.apex
  Hmap : S.map S.H = hsH h
  Gmap : S.map S.G = hsF f
  Umem : S.map S.U ∈ halfSquare
  Vmem : S.map S.V ∈ halfSquare

theorem support_normal {F : Frame} (S : Support F) : Nonempty (Normal S) := by
  have h := S.lower
  have g := S.upper
  change S.H ∈ openSegment ℝ F.B S.apex at h
  change S.G ∈ openSegment ℝ F.C S.apex at g
  obtain ⟨a, h, a0, h0, ah, hEq⟩ := h
  obtain ⟨f, c, f0, c0, fc, gEq⟩ := g
  have hc : c = 1 - f := by linarith only [fc]
  have ha : a = 1 - h := by linarith only [ah]
  rw [ha] at hEq
  rw [hc] at gEq
  have Hmap : S.map S.H = hsH h := by
    rw [← hEq]
    unfold Support.map
    have e : (1 - h) • F.B + h • S.apex =
        (((1 - h) * F.B.1 + (0 : ℝ) * F.C.1 + h * S.apex.1,
          (1 - h) * F.B.2 + (0 : ℝ) * F.C.2 + h * S.apex.2) : Point) := by ext <;> simp
    rw [e, hsMap_bary S.clockwise.ne (by linarith : 1 - h + 0 + h = 1)]
    simp [hsH]
  have Gmap : S.map S.G = hsF f := by
    rw [← gEq]
    unfold Support.map
    have e : f • F.C + (1 - f) • S.apex =
        (((0 : ℝ) * F.B.1 + f * F.C.1 + (1 - f) * S.apex.1,
          (0 : ℝ) * F.B.2 + f * F.C.2 + (1 - f) * S.apex.2) : Point) := by ext <;> simp
    rw [e, hsMap_bary S.clockwise.ne (by linarith : 0 + f + (1 - f) = 1)]
    simp [hsF]
  have eq : ({F.B, F.C, S.apex} : Set Point) = {F.C, F.B, S.apex} := by
    ext p
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    tauto
  exact ⟨⟨h, f, h0, by linarith only [a0, ha], f0, by linarith only [c0, hc], hEq.symm, gEq.symm, Hmap, Gmap,
    S.map_mem (by rw [eq]; exact S.first), S.map_mem (by rw [eq]; exact S.second)⟩⟩

namespace Normal

variable {F : Frame} {S : Support F} (N : Normal S)

def P (_N : Normal S) : Point := S.map S.U
def Q (_N : Normal S) : Point := S.map S.V

theorem floor : S.normalized_threshold / 2 ≤ minTriangleArea (halfSquareConfig N.h N.f N.P N.Q) := by
  have h := S.floor
  have e : halfSquareConfig N.h N.f N.P N.Q = S.map ∘ ![F.B, F.C, S.H, S.G, S.U, S.V] := by
    funext i
    fin_cases i
    exacts [S.map_B.symm, S.map_C.symm, N.Hmap.symm, N.Gmap.symm, rfl, rfl]
  rw [e, S.map_min, Support.normalized_threshold, one_div, mul_comm, ← div_eq_mul_inv]
  have hnum : σ / 2 ≤ minTriangleArea ![F.B, F.C, S.H, S.G, S.U, S.V] := (by norm_num : σ / 2 ≤ 93073 / 2000000).trans h
  rw [div_right_comm]
  exact div_le_div_of_nonneg_right hnum S.area_pos.le

/-- The normalized endpoint-six bound supplies the required support area. -/
theorem area_large (N : Normal S) : 9 * σ < S.area := by
  have h := Nine.OppositeCorners.minTriangleArea_halfSquareConfig_le N.h N.f N.h0 N.h1 N.f0 N.f1
    N.P N.Q N.Umem N.Vmem
  have a := N.floor.trans h
  unfold Support.normalized_threshold at a
  rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 2), div_le_iff₀ S.area_pos] at a
  linarith only [a]

end Normal

end Heilbronn.Ten.AdjacentCorners.OneTwoFour
