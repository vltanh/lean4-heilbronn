module

public import Heilbronn.Ten.SixBoundary.SidePair
public import Heilbronn.Ten.SixBoundary.SidePairCases.Factors
public import Heilbronn.Ten.SixBoundary.TwoLowerSide.Costs
public import Heilbronn.Ten.Hulls.PentagonSupport

/-! The ordered side pair, the remaining cap point, and their bounded coordinates. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.SidePairCases

open Normalization
open Cert.Expr
open TwoLowerSide (physical vertices)
open Nine.QuadrilateralHull (ConvexQuad InQuad quadArea)

/-- The separated side-cap pair is ordered with R inside ECQ. In the
opposite-cap case, P can be an arbitrary remaining point. -/
structure Setting (a h b c e f : ℝ) (X : Fin 4 → Point) (m : Mode) : Prop where
  anchors : NAnchors a h b c e f
  square : ∀ i, X i ∈ unitSquare
  clearance : 93/2000 ≤ minTriangleArea (sixConfig a h b c e f X)
  nested : InTriangle (X 2) (1,e) (c,0) (X 1)
  side_area : 3*(93/1000) ≤ sarea (1,e) (c,0) (X 1)
  support : (149/20)*(93/1000) ≤ e*(1-b)
  outer : match m with
    | .opposite => sarea (f,1) (0,h) (X 3) < 0
    | .top => sarea (1,e) (f,1) (X 3) < 0
  lower : m = .top → InCell a h b c e f (X 0) .lower

def WithinBox (m : Mode) (z : Fin 14 → ℝ) : Prop :=
  ∀ i : Fin 14, (m.lo i : ℝ) ≤ z i ∧ z i ≤ (m.hi i : ℝ)

private theorem box_width (m : Mode) (i : Fin 14) : m.lo i < m.hi i := by
  cases m <;> fin_cases i <;> decide +kernel

def unitCoordinates (m : Mode) (z : Fin 14 → ℝ) (i : ℕ) : ℝ :=
  if hi : i < 14 then (z ⟨i, hi⟩ - (m.lo i : ℝ)) / ((m.hi i : ℝ) - (m.lo i : ℝ)) else 0

theorem unitCoordinates_mem {m : Mode} {z : Fin 14 → ℝ} (h : WithinBox m z) (i : ℕ) :
    0 ≤ unitCoordinates m z i ∧ unitCoordinates m z i ≤ 1 := by
  unfold unitCoordinates
  split
  · rename_i hi
    have hd : (m.lo i : ℝ) < (m.hi i : ℝ) := by exact_mod_cast box_width m ⟨i, hi⟩
    exact ⟨div_nonneg (sub_nonneg.mpr (h ⟨i, hi⟩).1) (sub_nonneg.mpr hd.le),
      (div_le_iff₀ (sub_pos.mpr hd)).mpr (by linarith only [(h ⟨i, hi⟩).2])⟩
  · norm_num

@[simp] theorem eval_coordinate {m : Mode} {z : Fin 14 → ℝ} {i : ℕ} (hi : i < 14) :
    (coordinate m i).eval (unitCoordinates m z) = z ⟨i, hi⟩ := by
  have hd : (m.lo i : ℝ) < (m.hi i : ℝ) := by exact_mod_cast box_width m ⟨i, hi⟩
  simp only [coordinate, eval_plus, eval_times, eval_k, eval_v, Rat.cast_sub,
    unitCoordinates, dite_eq_left hi]
  field_simp [ne_of_gt (sub_pos.mpr hd)]
  ring

theorem boxFactor_nonneg {m : Mode} {z : Fin 14 → ℝ}
    (h : WithinBox m z) (i : ℕ) (hi : i < 28) :
    0 ≤ (boxFactor m i).eval (unitCoordinates m z) := by
  have h14 : i/2 < 14 := by omega
  unfold boxFactor
  split
  · simpa only [eval_minus, eval_coordinate h14, eval_k] using sub_nonneg.mpr (h ⟨i/2, h14⟩).1
  · simpa only [eval_minus, eval_coordinate h14, eval_k] using sub_nonneg.mpr (h ⟨i/2, h14⟩).2

section
variable {a h b c e f : ℝ} {X : Fin 4 → Point} {m : Mode}
local notation "V" => sixConfig a h b c e f X
local notation "z" => physical a h b c e f X

@[simp] theorem eval_point (m : Mode) (i : Fin 10) :
    ((point m i).1.eval (unitCoordinates m z), (point m i).2.eval (unitCoordinates m z)) = V i := by
  fin_cases i <;> simp [point, physical, sixConfig, eval_coordinate] <;> rfl

theorem eval_det_at (m : Mode) (i j k : ℕ) (hi : i < 10) (hj : j < 10) (hk : k < 10) :
    (determinant m i j k).eval (unitCoordinates m z) =
      sarea (V ⟨i,hi⟩) (V ⟨j,hj⟩) (V ⟨k,hk⟩) := by
  have e (i j k : Fin 10) : (determinant m i j k).eval (unitCoordinates m z) =
      sarea (V i) (V j) (V k) := by simp only [determinant,eval_esarea,eval_point]
  exact e ⟨i,hi⟩ ⟨j,hj⟩ ⟨k,hk⟩

@[simp] theorem eval_signed (sg : Bool) (E : Cert.Expr) (coords : ℕ → ℝ) :
    (signed sg E).eval coords = if sg then E.eval coords else -E.eval coords := by
  cases sg <;> simp [signed]

theorem Setting.actual_square (p : Setting a h b c e f X m) (i : Fin 10) : V i ∈ unitSquare := by
  obtain ⟨ha,hah,hh,hb,hbc,hc,hae,heh,hbf,hfc⟩ := p.anchors
  fin_cases i
  · exact ⟨le_rfl,zero_le_one,ha.le,(hah.trans hh).le⟩
  · exact ⟨le_rfl,zero_le_one,(ha.trans hah).le,hh.le⟩
  · exact ⟨hb.le,(hbc.trans hc).le,le_rfl,zero_le_one⟩
  · exact ⟨(hb.trans hbc).le,hc.le,le_rfl,zero_le_one⟩
  · exact ⟨zero_le_one,le_rfl,ha.le.trans hae,heh.trans hh.le⟩
  · exact ⟨hb.le.trans hbf,hfc.trans hc.le,zero_le_one,le_rfl⟩
  · exact p.square 0
  · exact p.square 1
  · exact p.square 2
  · exact p.square 3

theorem Setting.area_ge (p : Setting a h b c e f X m) (i j k : Fin 10)
    (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k)
    (hp : 0 < sarea (V i) (V j) (V k)) : 93/1000 ≤ sarea (V i) (V j) (V k) := by
  have ht := two_le_abs (area_of_le_min p.clearance i j k hij hjk hik)
  rw [abs_of_pos hp] at ht
  linarith only [ht]

theorem Setting.area_le (p : Setting a h b c e f X m) (i j k : Fin 10)
    (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k)
    (hn : sarea (V i) (V j) (V k) < 0) : sarea (V i) (V j) (V k) ≤ -(93/1000) := by
  have ht := two_le_abs (area_of_le_min p.clearance i j k hij hjk hik)
  rw [abs_of_neg hn] at ht
  linarith only [ht]

theorem Setting.free_pos (p : Setting a h b c e f X m) (i : Fin 4) :
    0 < (X i).1 ∧ 0 < (X i).2 := by
  obtain ⟨hx,hy⟩ := free_coordinates_ge_closed p.anchors p.clearance i (p.square i)
  exact ⟨(by norm_num : (0:ℝ) < 930/8963).trans_le hx,
    (by norm_num : (0:ℝ) < 930/8963).trans_le hy⟩

theorem Setting.rightQ (p : Setting a h b c e f X m) : sarea (c,0) (1,e) (X 1) < 0 := by
  rw [sarea_swap₁₂]
  linarith only [p.side_area]

theorem Setting.rightR (p : Setting a h b c e f X m) : sarea (c,0) (1,e) (X 2) < 0 := by
  rw [sarea_swap₁₂]
  exact neg_lt_zero.mpr p.nested.1

/-- The support factor of any selected convex pentagon of actual points. -/
theorem Setting.pentagon (p : Setting a h b c e f X m) (i j k l n : Fin 10)
    (hinj : Function.Injective ![i,j,k,l,n]) (hc : IsConvexPolygon ![V i,V j,V k,V l,V n]) :
    0 ≤ sarea (V i) (V l) (V n) - 11*(93/1000)*
      (sarea (V i) (V j) (V n) - sarea (V i) (V j) (V l)) := by
  have hsub : 93/2000 ≤ minTriangleArea ![V i,V j,V k,V l,V n] :=
    min_sub p.clearance _ ![i,j,k,l,n] (by decide) hinj (fun a => by fin_cases a <;> rfl)
  exact PentagonSupport.factor_nonneg (by norm_num) hc (p.actual_square i)
    (p.actual_square j) (p.actual_square n) (by linarith only [hsub])

end

end Heilbronn.Ten.SixBoundary.SidePairCases
