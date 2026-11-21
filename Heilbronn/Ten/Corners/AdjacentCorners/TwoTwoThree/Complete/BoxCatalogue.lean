module

public import Heilbronn.Ten.Corners.AdjacentCorners.TwoTwoThree.Complete.Evaluation

/-!
# The geometric premises of boxes B through I
-/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.AdjacentCorners.TwoTwoThree.Complete.Witness

open Nine.TypeII

variable {Q : Fin 10 → Point} (W : Witness Q)

theorem box_B (hg : InRegion W.B W.P W.X W.Y .bottom)
    (ep : sarea W.E W.P W.Y < 0) (fx : 0 < sarea W.F W.X W.Y)
    (ec : 0 < sarea W.E ptC W.Y) : BoxBounds W 1 := by
  have h := W.EX_box (dxy_negative_in_bottom W.config W.support hg) (W.E_C_Y_positive_to_E_X_Y ec)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> norm_num [Complete.box]
  exacts [h.1, by linarith only [W.box.f_y.2], h.2,
    ⟨W.central_x_lower ep, W.central_x_upper fx⟩, ⟨W.EC_height_lower ec ep, W.bottom_height_upper hg⟩]

theorem box_C (hg : InRegion W.B W.P W.X W.Y .bottom)
    (ep : sarea W.E W.P W.Y < 0) (fx : 0 < sarea W.F W.X W.Y)
    (ec : sarea W.E ptC W.Y < 0) : BoxBounds W 2 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> norm_num [Complete.box]
  exacts [by linarith only [W.box.left.2], W.F_height_upper_of_EC ec, W.placement.horizontal.le,
    ⟨W.central_x_lower ep, W.central_x_upper fx⟩, ⟨W.central_box.2.2.1, W.bottom_height_upper hg⟩]

theorem box_D (hg : InRegion W.B W.P W.X W.Y .left)
    (ep : sarea W.E W.P W.Y < 0) (fx : 0 < sarea W.F W.X W.Y)
    (ec : sarea W.E ptC W.Y < 0) : BoxBounds W 3 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> norm_num [Complete.box]
  exacts [by linarith only [W.box.left.2], W.F_height_upper_of_EC ec, W.placement.horizontal.le,
    ⟨W.central_x_lower ep, W.central_x_upper fx⟩,
    ⟨W.left_height_lower hg ep, by linarith only [W.EC_height_upper ec (W.central_x_upper fx)]⟩]

theorem box_E (hg : InRegion W.B W.P W.X W.Y .left)
    (ep : sarea W.E W.P W.Y < 0) (fx : 0 < sarea W.F W.X W.Y)
    (df : sarea ptD W.F W.Y < 0) (ec : 0 < sarea W.E ptC W.Y) : BoxBounds W 4 := by
  have dx : sarea ptD W.X W.Y < 0 := by
    rw [← neg_pos, ← sarea_swap₁₂]
    exact hg.2.2
  have h := W.EX_box dx (W.E_C_Y_positive_to_E_X_Y ec)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> norm_num [Complete.box]
  exacts [h.1, by linarith only [W.box.f_y.2], h.2,
    ⟨W.central_x_lower ep, W.central_x_upper fx⟩, ⟨W.EC_height_lower ec ep, W.DF_height_upper df ep⟩]

theorem box_F (hg : InRegion W.B W.P W.X W.Y .top)
    (ep : sarea W.E W.P W.Y < 0) (fx : 0 < sarea W.F W.X W.Y)
    (ec : sarea W.E ptC W.Y < 0) : BoxBounds W 5 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> norm_num [Complete.box]
  exacts [by linarith only [W.box.left.2], W.F_height_upper_of_EC ec, W.placement.horizontal.le,
    ⟨W.central_x_lower ep, W.central_x_upper fx⟩,
    ⟨W.top_height_lower hg, by linarith only [W.EC_height_upper ec (W.central_x_upper fx)]⟩]

theorem box_G (hg : InRegion W.B W.P W.X W.Y .top)
    (ep : sarea W.E W.P W.Y < 0) (fx : 0 < sarea W.F W.X W.Y)
    (df : 0 < sarea ptD W.F W.Y) : BoxBounds W 6 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> norm_num [Complete.box]
  exacts [by linarith only [W.box.left.2], W.F_height_upper_of_DF df, W.placement.horizontal.le,
    ⟨W.central_x_lower ep, W.central_x_upper fx⟩,
    ⟨W.top_height_lower hg, W.central_box.2.2.2⟩]

theorem box_H (hg : InRegion W.B W.P W.X W.Y .top)
    (ep : sarea W.E W.P W.Y < 0) (ec : sarea W.E ptC W.Y < 0) : BoxBounds W 7 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> norm_num [Complete.box]
  exacts [by linarith only [W.box.left.2], W.F_height_upper_of_EC ec, W.placement.horizontal.le,
    ⟨W.central_x_lower ep, W.central_box.2.1⟩,
    ⟨W.top_height_lower hg, by linarith only [W.EC_height_upper ec W.central_box.2.1]⟩]

theorem box_I (hg : InRegion W.B W.P W.X W.Y .top)
    (ep : sarea W.E W.P W.Y < 0) (df : 0 < sarea ptD W.F W.Y) : BoxBounds W 8 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> norm_num [Complete.box]
  exacts [by linarith only [W.box.left.2], W.F_height_upper_of_DF df, W.placement.horizontal.le,
    ⟨W.central_x_lower ep, W.central_box.2.1⟩,
    ⟨W.top_height_lower hg, W.central_box.2.2.2⟩]

end Heilbronn.Ten.AdjacentCorners.TwoTwoThree.Complete.Witness
