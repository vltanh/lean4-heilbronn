module

public import Heilbronn.Ten.Corners.AdjacentCorners.TwoTwoThree.Complete.Evaluation

/-!
# The common and row-dependent geometric factors
-/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.AdjacentCorners.TwoTwoThree.Complete

open Cert Cert.Expr Nine.TypeII Nine.CornerFamilies

local notation "σ" => ((93 : ℝ) / 1000)

/-- The geometric assertion behind a signed triangle factor. -/
def Factor.holds {Q : Fin 10 → Point} (W : Witness Q) : Factor → Prop
  | .triangle s a b c q => W.validTriangle s a b c q
  | _ => True

/-- The triangle factors justified by the core and the common central-point signs. -/
def commonTriangles : List Factor :=
  [.triangle true 2 4 7 1, .triangle true 2 3 4 1, .triangle true 2 3 7 1,
   .triangle true 2 5 8 1, .triangle true 2 7 8 1, .triangle false 2 5 7 1,
   .triangle false 2 6 8 1, .triangle false 5 7 8 1, .triangle false 0 2 6 1,
   .triangle true 0 1 2 3, .triangle true 0 1 6 1, .triangle true 0 4 7 1,
   .triangle true 0 3 4 1, .triangle true 0 3 7 1, .triangle true 0 6 8 1,
   .triangle true 1 2 3 1, .triangle true 1 2 6 1, .triangle true 1 2 8 1,
   .triangle true 1 5 6 1, .triangle false 1 5 7 1, .triangle false 1 6 7 1,
   .triangle true 1 4 8 1, .triangle true 1 3 4 1, .triangle true 1 3 8 1,
   .triangle true 4 5 7 1, .triangle true 4 5 8 1, .triangle false 4 6 8 1,
   .triangle true 3 5 7 1, .triangle true 3 5 8 1, .triangle true 3 4 5 1,
   .triangle true 3 4 7 1, .triangle true 3 4 8 1, .triangle false 3 6 7 1]

namespace Witness

variable {Q : Fin 10 → Point} (W : Witness Q)

theorem common_triangles : ∀ f ∈ commonTriangles, f.holds W := by
  have G := W.signs
  have hull := anchors_convex W.config W.support
  have cx := right_cell_II W.config W.support
  have pl := W.placement
  have ltri := left_is_triangle W.config
  have BFX : 0 < sarea W.B W.F W.X := cx.2.2.1
  have BHF : 0 < sarea W.B W.H W.F := hull 2 3 4 (by decide) (by decide)
  have BHX : 0 < sarea W.B W.H W.X := cx.1.2.1
  have BCY := G.inside.2.1
  have BXY := G.bx
  have BCX : sarea W.B ptC W.X < 0 := by rw [sarea_swap₁₂]; exact neg_neg_of_pos cx.1.1
  have BPY := G.bp
  have CXY := G.cx
  have DBP : sarea ptD W.B W.P < 0 := by rw [sarea_swap₁₂]; exact neg_neg_of_pos ltri.2.2
  have DEP : 0 < sarea ptD W.E W.P := ltri.1
  have DFX := lt_of_lt_of_le (by norm_num : (0 : ℝ) < σ) pl.dfx
  have DHF : 0 < sarea ptD W.H W.F := hull 0 3 4 (by decide) (by decide)
  have DHX := lt_of_lt_of_le (by norm_num : (0 : ℝ) < σ) pl.dhx
  have DPY := G.dp
  have EBH : 0 < sarea W.E W.B W.H := hull 1 2 3 (by decide) (by decide)
  have EBP : 0 < sarea W.E W.B W.P := ltri.2.1
  have EBY := G.eb
  have ECP := W.E_C_P
  have ECX := W.E_C_X
  have EPX := lt_of_le_of_lt pl.epx (by norm_num : -σ < 0)
  have EFY := G.ef
  have EHF : 0 < sarea W.E W.H W.F := hull 1 3 4 (by decide) (by decide)
  have EHY := G.eh
  have FCX : 0 < sarea W.F ptC W.X := cx.2.2.2
  have FCY := G.fc
  have FPY := G.fp
  have HCX : 0 < sarea W.H ptC W.X := cx.1.2.2
  have HCY := G.hc
  have HFC : 0 < sarea W.H W.F ptC := hull 3 4 5 (by decide) (by decide)
  have HFX : 0 < sarea W.H W.F W.X := by
    have HFB : 0 < sarea W.H W.F W.B := by rw [sarea_cycle W.B W.H W.F]; exact BHF
    exact line_positive (inTri_rot (inTri_rot cx.1)) (sarea_self₁₃ _ _).ge HFC.le HFB
  have HFY := G.hf
  have HPX := lt_of_le_of_lt pl.hpx (by norm_num : -σ < 0)
  intro f hf
  simp only [commonTriangles, List.mem_cons, List.not_mem_nil, or_false] at hf
  repeat' rcases hf with rfl | hf
  all_goals
    first
    | simpa only [Factor.holds, Witness.validTriangle, ite_true, Rat.cast_ofNat]
        using W.floor_three 0 1 2 6 (by rw [W.v0, W.v1, W.v2]; exact ltri)
    | apply W.valid_pos
      simp only [W.v0, W.v1, W.v2, W.v3, W.v4, W.v5, W.v6, W.v7, W.v8]
      assumption
    | apply W.valid_neg
      simp only [W.v0, W.v1, W.v2, W.v3, W.v4, W.v5, W.v6, W.v7, W.v8]
      assumption

theorem bridge_factor (i : Fin 9) :
    0 ≤ ((Factor.bridgeCap).expression i).eval (W.unitCoordinates i) := by
  simp only [Factor.expression, eval_minus, eval_k, eval_tri, W.v1, W.v2, W.v3]
  norm_num
  exact (bridge_area_lt W.config W.support).le

end Witness

end Heilbronn.Ten.AdjacentCorners.TwoTwoThree.Complete
