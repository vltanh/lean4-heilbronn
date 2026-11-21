module

public import Heilbronn.Ten.SignTrace.Interpolation

/-! Bounds on an affine line test with a guaranteed mass at each vertex. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.OneCorner.LowerCentralSidePair

open Cover

theorem bary_upper {A B C X I J : Point} (hX : InTriangle X A B C)
    (s : Bool) {n a b c x y z : ℝ}
    (hn : sarea A B C ≤ n) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (ha' : a ≤ sarea B C X) (hb' : b ≤ sarea C A X) (hc' : c ≤ sarea A B X)
    (hx : sgArea s (sarea I J A) ≤ x) (hy : sgArea s (sarea I J B) ≤ y)
    (hz : sgArea s (sarea I J C) ≤ z) :
    sgArea s (sarea I J X) ≤
      (a*x+b*y+c*z+(n-(a+b+c))*max x (max y z))/n := by
  let T := sarea A B C
  let M := max x (max y z)
  let p := sarea B C X
  let q := sarea C A X
  let r := sarea A B X
  have hT : 0 < T := inTri_pos hX
  have hn' : 0 < n := hT.trans_le hn
  have e : T*sgArea s (sarea I J X) =
      p*sgArea s (sarea I J A)+q*sgArea s (sarea I J B)+r*sgArea s (sarea I J C) := by
    cases s <;> simp [T,p,q,r,sgArea,sarea] <;> ring
  have ee : p+q+r = T := by
    dsimp [p,q,r,T]
    linarith only [sarea_add_sarea_add_sarea A B C X]
  have weight (w v : ℝ) (hw : 0 ≤ w) (hp : w ≤ v) : 0 ≤ n*v-T*w := by
    linarith only [mul_le_mul_of_nonneg_right hn hw,mul_le_mul_of_nonneg_left hp hn'.le]
  have bound : T*sgArea s (sarea I J X) ≤ p*x+q*y+r*z := by
    rw [e]
    exact add_le_add (add_le_add (mul_le_mul_of_nonneg_left hx hX.2.1.le)
      (mul_le_mul_of_nonneg_left hy hX.2.2.le)) (mul_le_mul_of_nonneg_left hz hX.1.le)
  rw [le_div_iff₀ hn']
  apply le_of_mul_le_mul_left _ hT
  change T * (sgArea s (sarea I J X)*n) ≤ T * (a*x+b*y+c*z+(n-(a+b+c))*M)
  have hx' : x ≤ M := le_max_left _ _
  have hy' : y ≤ M := (le_max_left _ _).trans (le_max_right _ _)
  have hz' : z ≤ M := (le_max_right _ _).trans (le_max_right _ _)
  have eh : (n*p-T*a)+(n*q-T*b)+(n*r-T*c) = T*(n-(a+b+c)) := by
    linear_combination n*ee
  nlinarith only [mul_le_mul_of_nonneg_right bound hn'.le,
    mul_nonneg (weight a p ha ha') (sub_nonneg.mpr hx'),
    mul_nonneg (weight b q hb hb') (sub_nonneg.mpr hy'),
    mul_nonneg (weight c r hc hc') (sub_nonneg.mpr hz'),congrArg (fun v => v*M) eh]

theorem fan_budget {A B C X : Point} {n a b c : ℝ}
    (hn : |sarea A B C| ≤ n) (hX : InsideTriangle X A B C)
    (ha : a ≤ |sarea B C X|) (hb : b ≤ |sarea C A X|) (hc : c ≤ |sarea A B X|) :
    a+b+c ≤ n := by
  rcases hX with h | h
  · rw [abs_of_pos (inTri_pos h)] at hn
    rw [abs_of_pos h.2.1] at ha
    rw [abs_of_pos h.2.2] at hb
    rw [abs_of_pos h.1] at hc
    linarith only [hn,ha,hb,hc,sarea_add_sarea_add_sarea A B C X]
  · rw [sarea_swap₂₃ A,abs_neg,abs_of_pos (inTri_pos h)] at hn
    rw [sarea_swap₁₂ C B,abs_neg,abs_of_pos h.2.1] at ha
    rw [sarea_swap₁₂ A C,abs_neg,abs_of_pos h.1] at hb
    rw [sarea_swap₁₂ B A,abs_neg,abs_of_pos h.2.2] at hc
    linarith only [hn,ha,hb,hc,sarea_add_sarea_add_sarea A C B X]

end Heilbronn.Ten.OneCorner.LowerCentralSidePair
