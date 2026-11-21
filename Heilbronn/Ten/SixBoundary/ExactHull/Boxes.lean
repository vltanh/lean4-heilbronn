module

public import Heilbronn.Ten.SixBoundary.ExactHull.Signs
public import Heilbronn.Ten.SixBoundary.ExactHull.Factors
public import Heilbronn.Ten.SixBoundary.TwoLowerSide.Boxes

/-! Physical coordinate bounds with both upper points inside the hexagon. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.ExactHull

open Normalization Cert.Expr
open TwoLowerSide (physical)

def WithinBox (B : Box) (z : Fin 14 → ℝ) : Prop :=
  ∀ i : Fin 14, (B.lo i : ℝ) ≤ z i ∧ z i ≤ (B.hi i : ℝ)

private theorem box_width (B : Box) (i : Fin 14) : B.lo i < B.hi i := by
  cases B <;> fin_cases i <;> decide +kernel

def unitCoordinates (B : Box) (z : Fin 14 → ℝ) (i : ℕ) : ℝ :=
  if hi : i < 14 then (z ⟨i, hi⟩ - (B.lo i : ℝ)) / ((B.hi i : ℝ) - (B.lo i : ℝ)) else 0

theorem unitCoordinates_mem {B : Box} {z : Fin 14 → ℝ} (h : WithinBox B z) (i : ℕ) :
    0 ≤ unitCoordinates B z i ∧ unitCoordinates B z i ≤ 1 := by
  unfold unitCoordinates
  split
  · rename_i hi
    have hd : (B.lo i : ℝ) < (B.hi i : ℝ) := by exact_mod_cast box_width B ⟨i, hi⟩
    exact ⟨div_nonneg (sub_nonneg.mpr (h ⟨i, hi⟩).1) (sub_nonneg.mpr hd.le),
      (div_le_iff₀ (sub_pos.mpr hd)).mpr (by linarith only [(h ⟨i, hi⟩).2])⟩
  · norm_num

@[simp] theorem eval_coordinate {B : Box} {z : Fin 14 → ℝ} {i : ℕ} (hi : i < 14) :
    (coordinate B i).eval (unitCoordinates B z) = z ⟨i, hi⟩ := by
  have hd : (B.lo i : ℝ) < (B.hi i : ℝ) := by exact_mod_cast box_width B ⟨i, hi⟩
  simp only [coordinate, eval_plus, eval_times, eval_k, eval_v, Rat.cast_sub,
    unitCoordinates, dite_eq_left hi]
  field_simp [ne_of_gt (sub_pos.mpr hd)]
  ring

theorem boxFactor_nonneg {B : Box} {z : Fin 14 → ℝ}
    (h : WithinBox B z) (i : ℕ) (hi : i < 28) :
    0 ≤ (boxFactor B i).eval (unitCoordinates B z) := by
  have h14 : i/2 < 14 := by omega
  unfold boxFactor
  split
  · simpa only [eval_minus, eval_coordinate h14, eval_k] using sub_nonneg.mpr (h ⟨i/2, h14⟩).1
  · simpa only [eval_minus, eval_coordinate h14, eval_k] using sub_nonneg.mpr (h ⟨i/2, h14⟩).2

section
variable {a h b c e f : ℝ} {X : Fin 4 → Point}

private theorem floor_parts (hA : NAnchors a h b c e f) {rho : ℝ} (hr : rho ≤ h*c) :
    rho ≤ c ∧ rho ≤ h := by
  obtain ⟨ha, hah, hh, hb, hbc, hc, _, _, _, _⟩ := hA
  exact ⟨by simpa using hr.trans (mul_le_mul_of_nonneg_right hh.le (hb.trans hbc).le),
    by simpa using hr.trans (mul_le_mul_of_nonneg_left hc.le (ha.trans hah).le)⟩

/-- The two sides of the diagonal give the sum bounds used in every box. -/
theorem Placement.diagonal_sums (q : Placement a h b c e f X) (B : Box)
    (hr : (B.rho : ℝ) ≤ h*c) :
    (B.rho : ℝ) + 93/1000 ≤ (X 2).1 + (X 2).2 ∧
    (B.rho : ℝ) + 93/1000 ≤ (X 3).1 + (X 3).2 ∧
    (X 0).1 + (X 0).2 ≤ (1 - 93/1000)/(B.rho : ℝ) ∧
    (X 1).1 + (X 1).2 ≤ (1 - 93/1000)/(B.rho : ℝ) := by
  have p := q.lower
  obtain ⟨hc', hh'⟩ := floor_parts p.anchors hr
  obtain ⟨ha, hah, hh, hb, hbc, hc, _, _, _, _⟩ := p.anchors
  have hprod : h*c ≤ 1 := by
    simpa using mul_le_mul hh.le hc.le (hb.trans hbc).le zero_le_one
  have upper (i : Fin 4) (hi : 0 < sarea (0, h) (c, 0) (X i)) :
      (B.rho : ℝ) + 93/1000 ≤ (X i).1 + (X i).2 := by
    have hs := anchor_free_area_ge p.clearance 1 3 (by decide) (by decide) (by decide) i
    change 93/1000 ≤ |sarea (0,h) (c,0) (X i)| at hs
    rw [abs_of_pos hi] at hs
    unfold sarea at hs
    nlinarith only [hs, hr, mul_le_mul_of_nonneg_right hh.le (p.square i).1,
      mul_le_mul_of_nonneg_right hc.le (p.square i).2.2.1]
  have lower (i : Fin 4) (hi : InCell a h b c e f (X i) .lower) :
      (X i).1 + (X i).2 ≤ (1 - 93/1000)/(B.rho : ℝ) := by
    have ht : (0 : ℝ) < (B.rho : ℝ) := by cases B <;> norm_num [Box.rho,Box.baseline,TwoLowerSide.Box.rho]
    apply (le_div_iff₀ ht).mpr
    have hs := anchor_free_area_ge p.clearance 3 1 (by decide) (by decide) (by decide) i
    change 93/1000 ≤ |sarea (c,0) (0,h) (X i)| at hs
    rw [abs_of_pos (show 0 < sarea (c,0) (0,h) (X i) from hi.2.2.2)] at hs
    unfold sarea at hs
    nlinarith only [hs, hprod, mul_le_mul_of_nonneg_right hh' (p.square i).1,
      mul_le_mul_of_nonneg_right hc' (p.square i).2.2.1]
  exact ⟨upper 2 p.aboveR, upper 3 p.aboveS, lower 0 p.lowerP, lower 1 p.lowerQ⟩

/-- An upper interior point is separated from both upper square sides
by the edge clearances of the hexagon. -/
theorem upper_coordinates_of_min (hA : NAnchors a h b c e f)
    (hm : 93/2000 ≤ minTriangleArea (sixConfig a h b c e f X))
    (i : Fin 4) (hs : X i ∈ unitSquare) (hi : InCell a h b c e f (X i) .upper) :
    (X i).1 ≤ 907/1000 ∧ (X i).2 ≤ 907/1000 := by
  obtain ⟨ha,hah,hh,hb,hbc,hc,hae,heh,hbf,hfc⟩ := hA
  have he := ha.trans_le hae
  have hf := hb.trans_le hbf
  have he1 := heh.trans_lt hh
  have hf1 := hfc.trans_lt hc
  have hCE := anchor_free_area_ge hm 3 4 (by decide) (by decide) (by decide) i
  have hEF := anchor_free_area_ge hm 4 5 (by decide) (by decide) (by decide) i
  have hFH := anchor_free_area_ge hm 5 1 (by decide) (by decide) (by decide) i
  change 93/1000 ≤ |sarea (c,0) (1,e) (X i)| at hCE
  change 93/1000 ≤ |sarea (1,e) (f,1) (X i)| at hEF
  change 93/1000 ≤ |sarea (f,1) (0,h) (X i)| at hFH
  have gce : 0 < sarea (c,0) (1,e) (X i) := hi.2.1
  have gef : 0 < sarea (1,e) (f,1) (X i) := hi.2.2.1
  have gfh : 0 < sarea (f,1) (0,h) (X i) := hi.2.2.2
  rw [abs_of_pos gce] at hCE
  rw [abs_of_pos gef] at hEF
  rw [abs_of_pos gfh] at hFH
  unfold sarea at hCE hEF hFH
  constructor
  · rcases le_total (X i).2 e with hy | hy
    · nlinarith only [hCE,mul_nonneg (sub_nonneg.mpr hc.le) (sub_nonneg.mpr hy),
        mul_nonneg (sub_nonneg.mpr he1.le) (sub_nonneg.mpr hs.2.1)]
    · nlinarith only [hEF,mul_nonneg (sub_nonneg.mpr hf1.le) (sub_nonneg.mpr hy),
        mul_nonneg he.le (sub_nonneg.mpr hs.2.1)]
  · rcases le_total (X i).1 f with hx | hx
    · nlinarith only [hFH,mul_nonneg (sub_nonneg.mpr hh.le) (sub_nonneg.mpr hx),
        mul_nonneg (sub_nonneg.mpr hf1.le) (sub_nonneg.mpr hs.2.2.2)]
    · nlinarith only [hEF,mul_nonneg (sub_nonneg.mpr he1.le) (sub_nonneg.mpr hx),
        mul_nonneg hf.le (sub_nonneg.mpr hs.2.2.2)]

theorem Placement.upper_coordinates (p : Placement a h b c e f X)
    (i : Fin 4) (hi : InCell a h b c e f (X i) .upper) :
    (X i).1 ≤ 907/1000 ∧ (X i).2 ≤ 907/1000 :=
  upper_coordinates_of_min p.lower.anchors p.lower.clearance i (p.lower.square i) hi

private theorem lower_le (B : Box) (i : Fin 14) :
    (B.lo i : ℝ) ≤ (B.baseline.lo i : ℝ) := by
  cases B <;> fin_cases i <;> norm_num [Box.lo, Box.lower, Box.baseline,
    TwoLowerSide.Box.lo, TwoLowerSide.Box.lower, List.set]

private theorem with_interior_upper (p : Placement a h b c e f X) (B : Box)
    (hbox : TwoLowerSide.WithinBox B.baseline (physical a h b c e f X)) :
    WithinBox B (physical a h b c e f X) := by
  obtain ⟨hR₁,hR₂⟩ := p.upper_coordinates 2 p.upperR
  obtain ⟨hS₁,hS₂⟩ := p.upper_coordinates 3 p.upperS
  intro i
  refine ⟨(lower_le B i).trans (hbox i).1, ?_⟩
  have hu := (hbox i).2
  cases B <;> fin_cases i <;>
    norm_num [Box.hi,Box.upper,Box.baseline,TwoLowerSide.Box.upper,
      TwoLowerSide.Box.hi,physical] at hu ⊢ <;>
    first | exact hR₁ | exact hR₂ | exact hS₁ | exact hS₂ | exact hu

theorem Placement.central_box (p : Placement a h b c e f X)
    (hP : InLowerSupportCell a h b c (X 0) .II) (hQ : InLowerSupportCell a h b c (X 1) .II) :
    WithinBox .central (physical a h b c e f X) :=
  with_interior_upper p .central (p.lower.central_box hP hQ)

theorem Placement.weak_mixed_box (p : Placement a h b c e f X)
    (hP : InLowerSupportCell a h b c (X 0) .I) (hQ : InLowerSupportCell a h b c (X 1) .II) :
    WithinBox .weakMixed (physical a h b c e f X) :=
  with_interior_upper p .weakMixed (p.lower.mixed_box hP hQ)

theorem Placement.mixed_box (p : Placement a h b c e f X)
    (hP : InLowerSupportCell a h b c (X 0) .I) (hQ : InLowerSupportCell a h b c (X 1) .II) :
    WithinBox .mixed (physical a h b c e f X) :=
  with_interior_upper p .mixed (p.lower.mixed_box hP hQ)

theorem Placement.narrow_box (p : Placement a h b c e f X)
    (hP : InLowerSupportCell a h b c (X 0) .I) (hQ : InLowerSupportCell a h b c (X 1) .II)
    (hB : InTriangle (X 1) (b,0) (c,0) (X 0)) :
    WithinBox .narrow (physical a h b c e f X) :=
  with_interior_upper p .narrow (p.lower.narrow_box hP hQ hB)

end

end Heilbronn.Ten.SixBoundary.ExactHull
