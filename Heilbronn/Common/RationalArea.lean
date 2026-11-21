module

public import Heilbronn.Common.Cover

/-! Exact signed-area comparisons for three rational points. -/

@[expose] public section

noncomputable section
namespace Heilbronn.RationalArea

open Cover

def homogeneous (p : ℚ × ℚ) : ℤ × ℤ × ℤ :=
  (p.1.num*p.2.den,p.2.num*p.1.den,(p.1.den : ℤ)*p.2.den)

def homogeneousArea (p q r : ℤ × ℤ × ℤ) : ℤ :=
  p.1*(q.2.1*r.2.2-r.2.1*q.2.2)+q.1*(r.2.1*p.2.2-p.2.1*r.2.2)+r.1*(p.2.1*q.2.2-q.2.1*p.2.2)

def rationalAreaLE (A B C : ℚ × ℚ) (positive : Bool) (cap : ℚ) : Bool :=
  let p := homogeneous A
  let q := homogeneous B
  let r := homogeneous C
  let d := homogeneousArea p q r
  decide ((if positive then d else -d)*(cap.den : ℤ) ≤ cap.num*(p.2.2*q.2.2*r.2.2))

private theorem cast_num (q : ℚ) : (q.num : ℝ) = (q : ℝ)*q.den := by
  have e := congrArg (fun t : ℚ => (t : ℝ)) q.num_div_den
  simp only [Rat.cast_div,Rat.cast_intCast,Rat.cast_natCast] at e
  exact (div_eq_iff (by exact_mod_cast q.den_ne_zero)).mp e

private theorem homogeneous_pos (p : ℚ × ℚ) : 0 < ((homogeneous p).2.2 : ℝ) := by
  simp only [homogeneous,Int.cast_mul,Int.cast_natCast]
  exact mul_pos (by exact_mod_cast p.1.den_pos) (by exact_mod_cast p.2.den_pos)

private theorem homogeneousArea_cast (p q r : ℚ × ℚ) :
    (homogeneousArea (homogeneous p) (homogeneous q) (homogeneous r) : ℝ) =
      sarea ((p.1 : ℝ),p.2) (q.1,q.2) (r.1,r.2) *
        ((homogeneous p).2.2 : ℝ)*((homogeneous q).2.2 : ℝ)*((homogeneous r).2.2 : ℝ) := by
  simp only [homogeneousArea,homogeneous,Int.cast_mul,Int.cast_add,Int.cast_sub,Int.cast_natCast,cast_num,sarea]
  ring

theorem rationalAreaLE_sound {p q r : ℚ × ℚ} {positive : Bool} {cap : ℚ}
    (h : rationalAreaLE p q r positive cap = true) :
    sgArea positive (sarea ((p.1 : ℝ),p.2) (q.1,q.2) (r.1,r.2)) ≤ (cap : ℝ) := by
  let F := (homogeneous p).2.2*(homogeneous q).2.2*(homogeneous r).2.2
  let z := homogeneousArea (homogeneous p) (homogeneous q) (homogeneous r)
  have hp : (0:ℝ) < (F : ℝ) := by
    simpa only [F,Int.cast_mul] using mul_pos (mul_pos (homogeneous_pos p) (homogeneous_pos q)) (homogeneous_pos r)
  have hc : (0:ℝ) < (cap.den : ℝ) := by exact_mod_cast cap.den_pos
  have he : (z : ℝ) = sarea ((p.1 : ℝ),p.2) (q.1,q.2) (r.1,r.2)*(F : ℝ) := by
    simp only [z,F,Int.cast_mul]
    rw [homogeneousArea_cast]
    ring
  change decide ((if positive then z else -z)*(cap.den : ℤ) ≤ cap.num*F) = true at h
  have hm : (↑(if positive then z else -z) : ℝ)*(cap.den : ℝ) ≤ (cap.num : ℝ)*(F : ℝ) := by
    exact_mod_cast of_decide_eq_true h
  apply le_of_mul_le_mul_right _ (mul_pos hp hc)
  rw [cast_num] at hm
  cases positive <;> simp only [sgArea,ite_true,ite_false,Bool.false_eq_true,Int.cast_neg] at hm ⊢ <;>
    rw [he] at hm <;> linarith only [hm]

end Heilbronn.RationalArea
