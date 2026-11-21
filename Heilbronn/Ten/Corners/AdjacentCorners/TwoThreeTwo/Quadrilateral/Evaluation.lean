module

public import Heilbronn.Ten.Corners.AdjacentCorners.TwoThreeTwo.Quadrilateral.Coverage
public import Heilbronn.Ten.Hulls.QuadrilateralOccupancy

/-!
# Sound evaluation of every geometrically admitted factor
-/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.AdjacentCorners.TwoThreeTwo.Quadrilateral

open Nine.TypeII Nine.CornerFamilies Cert Cert.Expr

local notation "σ" => ((93 : ℝ) / 1000)
local notation "τ" => ((93 : ℝ) / 2000)

def labels : Fin 8 → Fin 8 := ![0, 2, 4, 3, 1, 5, 6, 7]

theorem labels_injective : Function.Injective labels := by decide +kernel

theorem vertex_eq (F : Frame) (i : Fin 8) : vertices F i = F.Q (labels i) := by
  fin_cases i <;> rfl

theorem width_pos (above : Bool) (i : Fin 10) : (box above i).1 < (box above i).2 := by
  cases above <;> fin_cases i <;> decide +kernel

def scaled (F : Frame) (above : Bool) (i : ℕ) : ℝ :=
  if h : i < 10 then
    let j : Fin 10 := ⟨i, h⟩
    (raw F j - (box above j).1) / ((box above j).2 - (box above j).1 : ℝ)
  else 0

theorem scaled_mem (F : Frame) (above : Bool)
    (hb : ∀ j, (box above j).1 ≤ raw F j ∧ raw F j ≤ (box above j).2) :
    ∀ i, 0 ≤ scaled F above i ∧ scaled F above i ≤ 1 := by
  intro i
  unfold scaled
  split
  · rename_i hi
    let j : Fin 10 := ⟨i, hi⟩
    have hd : 0 < ((box above j).2 : ℝ) - (box above j).1 :=
      sub_pos.mpr (by exact_mod_cast width_pos above j)
    have hp := hb j
    exact ⟨div_nonneg (sub_nonneg.mpr hp.1) hd.le, (div_le_iff₀ hd).mpr (by linarith only [hp.2])⟩
  · norm_num

@[simp] theorem eval_coord (F : Frame) (above : Bool) (i : Fin 10) :
    (coord above i).eval (scaled F above) = raw F i := by
  have hd : (((box above i).2 : ℝ) - (box above i).1) ≠ 0 :=
    (sub_pos.mpr (by exact_mod_cast width_pos above i)).ne'
  simp only [coord, scaled, eval_plus, eval_times, eval_k, eval_v, Rat.cast_sub, dite_eq_left i.isLt, Fin.eta]
  field_simp
  ring

private theorem eval_point (F : Frame) (above : Bool) (i : Fin 8) :
    ((point above i).1.eval (scaled F above), (point above i).2.eval (scaled F above)) = vertices F i := by
  fin_cases i <;> ext <;> simp [point, raw, vertices, Frame.E, Frame.B, ptD, ptC, ptE, ptB]

theorem eval_tri (F : Frame) (above : Bool) (t : Triple) :
    (tri above t).eval (scaled F above) = signedArea F t := by
  simp only [tri, signedArea, eval_esarea, eval_point]

theorem affine_pos (F : Frame) (above : Bool)
    (hb : ∀ j, (box above j).1 ≤ raw F j ∧ raw F j ≤ (box above j).2) (i : ℕ) :
    0 ≤ (affine above i).eval (scaled F above) := by
  by_cases hi : i < 20
  · by_cases hp : i % 2 = 0
    · simp only [affine, dite_eq_left hi, ite_eq_left hp, eval_minus, eval_k, eval_coord]
      exact sub_nonneg.mpr (hb _).1
    · simp only [affine, dite_eq_left hi, ite_eq_right hp, eval_minus, eval_k, eval_coord]
      exact sub_nonneg.mpr (hb _).2
  · by_cases h20 : i = 20
    · subst i
      norm_num [affine, threshold, raw]
      linarith only [F.mesh_bounds.gapX]
    · by_cases h21 : i = 21
      · subst i
        norm_num [affine, threshold, raw]
        linarith only [F.mesh_bounds.gapZ]
      · simp [affine, hi, h20, h21]

private theorem signed_floor (F : Frame) (t : Triple) (h : 0 < signedArea F t) : σ ≤ signedArea F t := by
  simp only [signedArea, vertex_eq] at h ⊢
  exact F.signed _ _ _ h

private theorem inside_floor (F : Frame) (t : Triple) (x : Fin 8)
    (h : ∀ e ∈ triangleEdges t x, 0 < signedArea F e) : 3 * σ ≤ signedArea F t := by
  have ht := triangle_inside F t x h
  simp only [vertex_eq] at ht
  simp only [signedArea, vertex_eq]
  exact F.one_inside _ _ _ _ ht

private theorem two_inside_floor (F : Frame) (t : Triple) (x y : Fin 8) (hxy : x ≠ y)
    (hx : ∀ e ∈ triangleEdges t x, 0 < signedArea F e)
    (hy : ∀ e ∈ triangleEdges t y, 0 < signedArea F e) :
    (933 / 125 : ℝ) * σ ≤ signedArea F t := by
  have tx := triangle_inside F t x hx
  have ty := triangle_inside F t y hy
  simp only [vertex_eq] at tx ty
  simp only [signedArea, vertex_eq]
  exact F.two_inside _ _ _ _ _ tx ty (labels_injective.ne hxy)

private theorem quad_one_floor (F : Frame) (a b c d x : Fin 8)
    (h : Function.Injective (![a, b, c, d, x] : Fin 5 → Fin 8))
    (hs : ∀ e ∈ quadEdges a b c d x, 0 < signedArea F e) :
    (449 / 1000 : ℝ) ≤ signedArea F (a, b, c) + signedArea F (a, c, d) := by
  have hmin : τ ≤ minTriangleArea ![vertices F a, vertices F b, vertices F c, vertices F d, vertices F x] := by
    refine min_sub F.floor _ (labels ∘ ![a, b, c, d, x]) (by decide) (labels_injective.comp h) ?_
    intro i
    fin_cases i <;> exact vertex_eq F _
  have harea := QuadrilateralOccupancy.oneInteriorPoint (s := σ) (by norm_num) (quad_inside F a b c d x hs)
    (by rw [show σ / 2 = τ by norm_num]; exact hmin)
  unfold Nine.QuadrilateralHull.quadArea at harea
  have sq : (707 / 500 : ℝ) < Real.sqrt 2 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  unfold signedArea
  linarith only [harea, sq]

private theorem quad_two_floor (F : Frame) (a b c d x y : Fin 8)
    (h : Function.Injective (![a, b, c, d, x, y] : Fin 6 → Fin 8))
    (hq : ∀ e ∈ quadTurns a b c d, 0 < signedArea F e)
    (hx : ∀ e ∈ quadEdges a b c d x, 0 < signedArea F e)
    (hy : ∀ e ∈ quadEdges a b c d y, 0 < signedArea F e) :
    8 * σ ≤ signedArea F (a, b, c) + signedArea F (a, c, d) := by
  have hmin : τ ≤ minTriangleArea ![vertices F a, vertices F b, vertices F c, vertices F d, vertices F x, vertices F y] := by
    refine min_sub F.floor _ (labels ∘ ![a, b, c, d, x, y]) (by decide) (labels_injective.comp h) ?_
    intro i
    fin_cases i <;> exact vertex_eq F _
  obtain ⟨e₁, e₂, e₃, e₄⟩ := quad_inside F a b c d x hx
  obtain ⟨f₁, f₂, f₃, f₄⟩ := quad_inside F a b c d y hy
  have harea := QuadrilateralOccupancy.twoInteriorPoints (s := σ) (quad_convex F a b c d hq)
    ⟨e₁.le, e₂.le, e₃.le, e₄.le⟩ ⟨f₁.le, f₂.le, f₃.le, f₄.le⟩ (by rw [show σ / 2 = τ by norm_num]; exact hmin)
  unfold Nine.QuadrilateralHull.quadArea at harea
  unfold signedArea
  linarith only [harea]

theorem factor_nonnegative (F : Frame) (s : Signs) (f : Factor)
    (hab : ∀ i, (box s.epsilon i).1 ≤ raw F i ∧ raw F i ≤ (box s.epsilon i).2)
    (hs : ∀ e ∈ commonSigns ++ leafSigns s, 0 < signedArea F e)
    (hf : f.admitted s = true) : 0 ≤ (f.expression s.epsilon).eval (scaled F s.epsilon) := by
  simp only [Factor.admitted, Bool.and_eq_true] at hf
  obtain ⟨h₁, h₂⟩ := hf
  have dis : f.distinct := of_decide_eq_true h₁
  have signs (e : Triple) (he : e ∈ f.requirements) : 0 < signedArea F e :=
    known_positive F _ hs e (List.all_eq_true.mp h₂ e he)
  cases f with
  | affine i => exact affine_pos F s.epsilon hab i
  | triangle p a b c =>
    have h := signed_floor F _ (signs (oriented p a b c) (by simp [Factor.requirements]))
    simpa [Factor.expression, eval_tri, threshold] using h
  | oneInside p a b c x =>
    have h := inside_floor F (oriented p a b c) x signs
    norm_num [Factor.expression, eval_tri, threshold]
    linarith only [h]
  | twoInside p a b c x y =>
    have h := two_inside_floor F (oriented p a b c) x y dis
      (fun e he => signs e (List.mem_append_left _ he))
      (fun e he => signs e (List.mem_append_right _ he))
    norm_num [Factor.expression, eval_tri, threshold]
    linarith only [h]
  | quadOne a b c d x =>
    have h := quad_one_floor F a b c d x dis (fun e he => signs e (List.mem_append_right _ he))
    simpa [Factor.expression, eval_tri] using h
  | quadTwo a b c d x y =>
    have h := quad_two_floor F a b c d x y dis
      (fun e he => signs e (by simp [Factor.requirements, he]))
      (fun e he => signs e (by simp [Factor.requirements, he]))
      (fun e he => signs e (by simp [Factor.requirements, he]))
    norm_num [Factor.expression, eval_tri, threshold]
    linarith only [h]
  | ear =>
    norm_num [Factor.expression, eval_tri, signedArea, vertices, threshold]
    linarith only [F.mesh_bounds.ears.1]
  | connectors =>
    norm_num [Factor.expression, eval_tri, signedArea, vertices, threshold]
    linarith only [F.mesh_bounds.connectors]
  | center =>
    norm_num [Factor.expression, eval_tri, signedArea, vertices, threshold]
    linarith only [F.mesh_bounds.center]

end Heilbronn.Ten.AdjacentCorners.TwoThreeTwo.Quadrilateral
