module

public import Heilbronn.Ten.Corners.AdjacentCorners.OneThreeThree.SupportMap
public import Heilbronn.Ten.Corners.Endpoint

/-!
# The three surviving physical support cells
-/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.AdjacentCorners.OneThreeThree

open Nine.TypeII
open Nine.OppositeCorners (anchorConfig CellI CellII CellIII)

local notation "σ" => ((93 : ℝ) / 1000)
local notation "κ" => ((933 : ℝ) / 125)

inductive Cell
  | lower
  | middle
  | upper
  deriving DecidableEq

def Cell.omegaFloor : Cell → ℝ
  | .lower => κ * σ
  | .middle => 542 / 1000
  | .upper => κ * σ

def Cell.normalMembership {F : Frame} {S : RightSupport F} (N : Normal S) : Cell → Prop
  | .lower => InCellI hsA hsE (hsH N.h) (hsF N.f) (S.map F.R)
  | .middle => InCellII hsA hsE (hsH N.h) (hsF N.f) (S.map F.R)
  | .upper => InCellIII hsA hsE (hsH N.h) (hsF N.f) (S.map F.R)

def Cell.physicalMembership (F : Frame) : Cell → Prop
  | .lower => InTriangle F.R F.B F.H F.G ∧ InTriangle F.R F.B F.H F.C
  | .middle => InTriangle F.R F.B F.H F.C ∧ InTriangle F.R F.B F.G F.C
  | .upper => InTriangle F.R F.H F.G F.C ∧ InTriangle F.R F.B F.G F.C

structure CellPlacement {F : Frame} {S : RightSupport F} (N : Normal S) (cell : Cell) : Prop where
  normalized : cell.normalMembership N
  physical : cell.physicalMembership F
  area_large : cell.omegaFloor < S.area

variable {F : Frame} {S : RightSupport F} (N : Normal S)

theorem k_lower : κ < Ktwo := by
  have h : (433 / 250 : ℝ) < Real.sqrt 3 := (Real.lt_sqrt (by norm_num)).2 (by norm_num)
  unfold Ktwo
  linarith only [h]

theorem threshold_inverse (_N : Normal S) : 1 / 11 < S.normalized_threshold := by
  have h : S.area ≤ 1 - F.b := S.cap
  unfold RightSupport.normalized_threshold
  rw [lt_div_iff₀ S.area_pos]
  linarith only [h, F.bottom_floor]

theorem normalized_area_factor (P Q R : Point) {u : ℝ}
    (h : sarea (S.map P) (S.map Q) (S.map R) = -u) :
    sarea P Q R = u * S.area := by
  rw [S.map_area] at h
  field_simp [S.area_pos.ne'] at h
  linarith only [h]

theorem contact_area_identities (N : Normal S) :
    sarea F.B F.H F.G = N.h * N.f * S.area ∧
    sarea F.H F.G F.C = (1 - N.h) * (1 - N.f) * S.area ∧
    sarea F.B F.H F.C = N.h * S.area ∧
    sarea F.B F.G F.C = (1 - N.f) * S.area := by
  refine ⟨normalized_area_factor _ _ _ ?_, normalized_area_factor _ _ _ ?_,
    normalized_area_factor _ _ _ ?_, normalized_area_factor _ _ _ ?_⟩
  · rw [S.map_B, N.Hmap, N.Gmap, sarea_AHF]
  · rw [N.Hmap, N.Gmap, S.map_C, sarea_cycle hsE (hsH N.h) (hsF N.f), sarea_EHF]
  · rw [S.map_B, N.Hmap, S.map_C]
    unfold hsA hsE hsH sarea; ring
  · rw [S.map_B, N.Gmap, S.map_C]
    unfold hsA hsE hsF sarea; ring

theorem cell_cases (N : Normal S) : ∃ cell, CellPlacement N cell := by
  let U := S.map F.R
  have flo : σ / 2 ≤ minTriangleArea (hsConfig N.h N.f U) := by
    have e := div_le_div_of_nonneg_right S.threshold_large (by norm_num : (0 : ℝ) ≤ 2)
    exact e.trans N.floor
  have ff : (93 / 2000 : ℝ) ≤ minTriangleArea (anchorConfig N.h N.f U) := by
    change (93 / 2000 : ℝ) ≤ minTriangleArea (hsConfig N.h N.f U)
    norm_num at flo
    exact flo
  have cells := Endpoint.three_cells_cover N.h0 N.h1 N.f0 N.f1 N.Rmem ff
  obtain ⟨-, hx, hy, -, -, -, -, -, -, -, -⟩ := hsNormal_area_bounds N.normal S.threshold_pos N.floor
  have bhr : 0 < sarea F.B F.H F.R := by
    apply S.unmap_neg
    rw [S.map_B, N.Hmap, sarea_AHX]
    exact neg_neg_of_pos (S.threshold_pos.trans_le hx)
  have gcr : 0 < sarea F.G F.C F.R := by
    apply S.unmap_pos
    rw [S.map_C, N.Gmap, sarea_EFX]
    exact S.threshold_pos.trans_le hy
  have cbr : 0 < sarea F.C F.B F.R := F.right_ccw 2
  have kg (h : S.normalized_threshold ≤ 1 / Ktwo) : κ * σ < S.area := by
    unfold RightSupport.normalized_threshold at h
    rw [div_le_div_iff₀ S.area_pos Ktwo_pos, one_mul] at h
    exact (mul_lt_mul_of_pos_right k_lower (by norm_num : 0 < σ)).trans_le (by simpa [mul_comm] using h)
  rcases cells with h | h | h
  · have hn : InCellI hsA hsE (hsH N.h) (hsF N.f) U := h
    have gb : 0 < sarea F.G F.B F.R := S.unmap_pos (by rw [S.map_B, N.Gmap]; exact hn.1)
    have hc : 0 < sarea F.H F.C F.R := S.unmap_pos (by rw [S.map_C, N.Hmap]; exact hn.2.1)
    have hg : 0 < sarea F.H F.G F.R := S.unmap_neg (by rw [N.Hmap, N.Gmap]; exact hn.2.2)
    exact ⟨.lower, hn, ⟨⟨bhr,hg,gb⟩, ⟨bhr,hc,cbr⟩⟩, kg (inCellI_bound N.normal S.threshold_pos N.floor hn).2⟩
  · have hn : InCellII hsA hsE (hsH N.h) (hsF N.f) U := h
    have bg : 0 < sarea F.B F.G F.R := S.unmap_neg (by rw [S.map_B, N.Gmap]; exact hn.1)
    have hc : 0 < sarea F.H F.C F.R := S.unmap_pos (by rw [S.map_C, N.Hmap]; exact hn.2.1)
    have i := (inCellII_bound N.normal S.threshold_pos N.floor hn).2
    unfold RightSupport.normalized_threshold at i
    rw [div_le_iff₀ S.area_pos] at i
    have hroot : (141421 / 100000 : ℝ) < Real.sqrt 2 := (Real.lt_sqrt (by norm_num)).2 (by norm_num)
    have up : kEnd ≤ 8579 / 50000 := by unfold kEnd; linarith only [hroot]
    have bb := mul_le_mul_of_nonneg_right up S.area_pos.le
    have p : (542 / 1000 : ℝ) < S.area := by linarith only [i, bb]
    exact ⟨.middle, hn, ⟨⟨bhr,hc,cbr⟩, ⟨bg,gcr,cbr⟩⟩, p⟩
  · have hn : InCellIII hsA hsE (hsH N.h) (hsF N.f) U := h
    have bg : 0 < sarea F.B F.G F.R := S.unmap_neg (by rw [S.map_B, N.Gmap]; exact hn.1)
    have ch : 0 < sarea F.C F.H F.R := S.unmap_neg (by rw [S.map_C, N.Hmap]; exact hn.2.1)
    have hg : 0 < sarea F.H F.G F.R := S.unmap_neg (by rw [N.Hmap, N.Gmap]; exact hn.2.2)
    exact ⟨.upper, hn, ⟨⟨hg,gcr,ch⟩, ⟨bg,gcr,cbr⟩⟩, kg (inCellIII_bound N.normal S.threshold_pos N.floor hn).2⟩

end Heilbronn.Ten.AdjacentCorners.OneThreeThree
