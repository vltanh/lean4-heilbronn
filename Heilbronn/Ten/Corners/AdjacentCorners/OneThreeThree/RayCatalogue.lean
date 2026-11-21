module

public import Heilbronn.Ten.Corners.AdjacentCorners.OneThreeThree.TriangleBounds

/-!
# Prefix signs of the three central rays at D and C
-/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.AdjacentCorners.OneThreeThree

open Cover SignTrace
open Nine.CornerFamilies (mesh_ccw)
open Nine.TypeII (ptD)

variable {F : Frame}

def ECCut.rank : ECCut → ℕ
  | .zero => 0 | .one => 1 | .two => 2 | .three => 3

def ecFacts (ec : ECCut) : List SFact :=
  [Bracket.fact (1, 5, 7) (0 < ec.rank), Bracket.fact (1, 5, 8) (1 < ec.rank),
    Bracket.fact (1, 5, 6) (2 < ec.rank)]

theorem ecFacts_sound (F : Frame) {ec : ECCut} (h : ec.holds F) :
    AllHold (SFact.Holds F.cloud) (ecFacts ec) := by
  intro f hf
  cases ec <;> obtain ⟨hy,hz,hx⟩ := h
  all_goals
    simp only [ecFacts, List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl <;> apply Bracket.fact_intro <;> assumption

/-- For any target ray from D, positivity among Y, X, Z is a prefix. -/
def drFacts (target : ℕ) (cut : Fin 4) : List SFact :=
  [Bracket.fact (0, target, 7) (0 < cut.val), Bracket.fact (0, target, 6) (1 < cut.val),
    Bracket.fact (0, target, 8) (2 < cut.val)]

private theorem d_ray_mono (F : Frame) {H U V : Point}
    (horient : sarea F.D U V < 0) (hH : H.2 ≤ 1) (hU : U.2 < 1) (hV : V.2 < 1)
    (h : 0 < sarea F.D H V) : 0 < sarea F.D H U := by
  by_contra! hn
  have e : (1 - U.2) * sarea F.D H V - (1 - V.2) * sarea F.D H U =
      (1 - H.2) * sarea F.D U V := by
    unfold Frame.D ptD sarea
    ring
  linarith only [e, mul_pos (sub_pos.mpr hU) h, mul_nonpos_of_nonneg_of_nonpos (sub_pos.mpr hV).le hn,
    mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hH) horient.le]

theorem drFacts_exhaustive (F : Frame) {target : ℕ} (ht : target = 3 ∨ target = 4) :
    ∃ cut, AllHold (SFact.Holds F.cloud) (drFacts target cut) := by
  have square := F.cloud_square target
  have g (i : ℕ) (hi : i = 6 ∨ i = 7 ∨ i = 8) :
      sarea F.D (F.cloud target) (F.cloud i) ≠ 0 := by
    change sarea (F.cloud 0) (F.cloud target) (F.cloud i) ≠ 0
    rcases ht with rfl | rfl <;> rcases hi with rfl | rfl | rfl <;>
      exact F.cloud_nonzero _ _ _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  obtain ⟨-, -, -, -, -, -, -, dzx, -, -, dxy, -, -⟩ := mesh_ccw F.d_b_c_pos F.central_mesh
  have dyx : sarea F.D F.Y F.X < 0 := by rw [sarea_swap₂₃]; exact neg_neg_of_pos dxy
  have dxz : sarea F.D F.X F.Z < 0 := by rw [sarea_swap₂₃]; exact neg_neg_of_pos dzx
  have Y : F.Y.2 < 1 := F.dc_actual 5
  have X : F.X.2 < 1 := F.dc_actual 4
  have Z : F.Z.2 < 1 := F.dc_actual 6
  have hxy := d_ray_mono F (H := F.cloud target) dyx square.2.2.2 Y X
  have hzx := d_ray_mono F (H := F.cloud target) dxz square.2.2.2 X Z
  have case0 (hy : sarea F.D (F.cloud target) F.Y < 0) (hx : sarea F.D (F.cloud target) F.X < 0)
      (hz : sarea F.D (F.cloud target) F.Z < 0) : AllHold (SFact.Holds F.cloud) (drFacts target 0) := by
    intro f hf
    simp only [drFacts, List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl <;> apply Bracket.fact_intro <;> assumption
  have case1 (hy : 0 < sarea F.D (F.cloud target) F.Y) (hx : sarea F.D (F.cloud target) F.X < 0)
      (hz : sarea F.D (F.cloud target) F.Z < 0) : AllHold (SFact.Holds F.cloud) (drFacts target 1) := by
    intro f hf
    simp only [drFacts, List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl <;> apply Bracket.fact_intro <;> assumption
  have case2 (hy : 0 < sarea F.D (F.cloud target) F.Y) (hx : 0 < sarea F.D (F.cloud target) F.X)
      (hz : sarea F.D (F.cloud target) F.Z < 0) : AllHold (SFact.Holds F.cloud) (drFacts target 2) := by
    intro f hf
    simp only [drFacts, List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl <;> apply Bracket.fact_intro <;> assumption
  have case3 (hy : 0 < sarea F.D (F.cloud target) F.Y) (hx : 0 < sarea F.D (F.cloud target) F.X)
      (hz : 0 < sarea F.D (F.cloud target) F.Z) : AllHold (SFact.Holds F.cloud) (drFacts target 3) := by
    intro f hf
    simp only [drFacts, List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl <;> apply Bracket.fact_intro <;> assumption
  rcases (g 8 (by decide)).lt_or_gt with hz | hz
  · rcases (g 6 (by decide)).lt_or_gt with hx | hx
    · rcases (g 7 (by decide)).lt_or_gt with hy | hy
      · exact ⟨0, case0 hy hx hz⟩
      · exact ⟨1, case1 hy hx hz⟩
    · exact ⟨2, case2 (hxy hx) hx hz⟩
  · exact ⟨3, case3 (hxy (hzx hz)) (hzx hz) hz⟩

end Heilbronn.Ten.AdjacentCorners.OneThreeThree
