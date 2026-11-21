module

public import Heilbronn.Ten.Corners.AdjacentCorners.OneThreeThree.RightHull

/-!
# Affine normalization of the physical support triangle
-/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.AdjacentCorners.OneThreeThree

open Nine.TypeII

local notation "σ" => ((93 : ℝ) / 1000)

namespace RightSupport

variable {F : Frame} (S : RightSupport F)

def area : ℝ := sarea F.C F.B S.apex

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

end RightSupport

/-- Coordinates and exact affine relations of the contacts and the remaining actual label. -/
structure Normal {F : Frame} (S : RightSupport F) where
  h : ℝ
  f : ℝ
  h0 : 0 < h
  h1 : h < 1
  f0 : 0 < f
  f1 : f < 1
  Hcoord : F.H = (1 - h) • F.B + h • S.apex
  Gcoord : F.G = f • F.C + (1 - f) • S.apex
  Hmap : S.map F.H = hsH h
  Gmap : S.map F.G = hsF f
  Rmem : S.map F.R ∈ halfSquare

theorem support_normal {F : Frame} (S : RightSupport F) : Nonempty (Normal S) := by
  have h := S.lower
  have g := S.upper
  change F.H ∈ openSegment ℝ F.B S.apex at h
  change F.G ∈ openSegment ℝ F.C S.apex at g
  obtain ⟨a, h, a0, h0, ah, hEq⟩ := h
  obtain ⟨f, c, f0, c0, fc, gEq⟩ := g
  have hc : c = 1 - f := by linarith only [fc]
  have ha : a = 1 - h := by linarith only [ah]
  rw [ha] at hEq
  rw [hc] at gEq
  have Hmap : S.map F.H = hsH h := by
    rw [← hEq]
    unfold RightSupport.map
    have e : (1 - h) • F.B + h • S.apex =
        (((1 - h) * F.B.1 + (0 : ℝ) * F.C.1 + h * S.apex.1,
          (1 - h) * F.B.2 + (0 : ℝ) * F.C.2 + h * S.apex.2) : Point) := by ext <;> simp
    rw [e, hsMap_bary S.clockwise.ne (by linarith : 1 - h + 0 + h = 1)]
    simp [hsH]
  have Gmap : S.map F.G = hsF f := by
    rw [← gEq]
    unfold RightSupport.map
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
    S.map_mem (by rw [eq]; exact S.inside)⟩⟩

namespace Normal

variable {F : Frame} {S : RightSupport F} (N : Normal S)

theorem normal : HSNormal N.h N.f (S.map F.R) := ⟨N.h0, N.h1, N.f0, N.f1, N.Rmem⟩

theorem floor : S.normalized_threshold / 2 ≤ minTriangleArea (hsConfig N.h N.f (S.map F.R)) := by
  have e : hsConfig N.h N.f (S.map F.R) = S.map ∘ ![F.B, F.C, F.H, F.G, F.R] := by
    funext i
    fin_cases i
    exacts [S.map_B.symm, S.map_C.symm, N.Hmap.symm, N.Gmap.symm, rfl]
  rw [e, S.map_min, RightSupport.normalized_threshold, one_div, mul_comm, ← div_eq_mul_inv, div_right_comm]
  have h : σ / 2 ≤ minTriangleArea ![F.B, F.C, F.H, F.G, F.R] := by norm_num; exact right_floor F
  exact div_le_div_of_nonneg_right h S.area_pos.le

theorem h_coords :
    F.H.1 = F.b + N.h * (S.apex.1 - F.b) ∧ F.H.2 = N.h * S.apex.2 := by
  constructor
  · have e := congrArg Prod.fst N.Hcoord
    simp [Frame.B, ptB] at e
    linarith only [e]
  · have e := congrArg Prod.snd N.Hcoord
    simpa [Frame.B, ptB] using e

theorem g_coords :
    F.G.1 = S.apex.1 + N.f * (1 - S.apex.1) ∧ F.G.2 = S.apex.2 + N.f * (1 - S.apex.2) := by
  constructor
  · have e := congrArg Prod.fst N.Gcoord
    simp [Frame.C, ptC] at e
    linarith only [e]
  · have e := congrArg Prod.snd N.Gcoord
    simp [Frame.C, ptC] at e
    linarith only [e]

end Normal

namespace RightSupport

variable {F : Frame} (S : RightSupport F)

theorem apex_square : S.apex ∈ unitSquare := by
  obtain ⟨a, d, c, ha, hd, hc, hs, he⟩ := exists_bary_of_mem_convexHull S.inContainer
  rw [he]
  have hbd := mul_le_mul_of_nonneg_left F.bottom_half hd
  have hh := mul_nonneg hd F.bottom_pos.le
  unfold Frame.C Frame.B ptC ptB
  change 0 ≤ a * 1 + d * F.b + c * 1 ∧ a * 1 + d * F.b + c * 1 ≤ 1 ∧
    0 ≤ a * 1 + d * 0 + c * 0 ∧ a * 1 + d * 0 + c * 0 ≤ 1
  refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith only [ha, hd, hc, hs, hh, hbd]

theorem threshold_pos : 0 < S.normalized_threshold := div_pos (by norm_num) S.area_pos

theorem threshold_large : 93 / 1000 ≤ S.normalized_threshold := by
  unfold normalized_threshold
  rw [le_div_iff₀ S.area_pos]
  have h : S.area ≤ 1 - F.b := S.cap
  linarith only [h, F.bottom_pos]

theorem unmap_pos {A B C : Point} (h : 0 < sarea (S.map A) (S.map B) (S.map C)) :
    0 < sarea B A C := by
  have h' : 0 < (1 / S.area) * sarea B A C := by
    rw [sarea_swap₁₂, mul_neg, ← neg_mul, ← S.map_area]
    exact h
  exact pos_of_mul_pos_right h' (one_div_nonneg.mpr S.area_pos.le)

theorem unmap_neg {A B C : Point} (h : sarea (S.map A) (S.map B) (S.map C) < 0) :
    0 < sarea A B C := by
  rw [S.map_area, neg_mul, neg_lt_zero] at h
  exact pos_of_mul_pos_right h (one_div_nonneg.mpr S.area_pos.le)

end RightSupport

end Heilbronn.Ten.AdjacentCorners.OneThreeThree
