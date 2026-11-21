module

public import Heilbronn.Common.Basic
public import Mathlib.Analysis.Real.Sqrt

/-! The consecutive-area bound for seven points with nondecreasing ordinates. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.MonotoneChain

/-- A middle edge between two positive turns in a rising chain is strictly rising. -/
theorem vertical_pos {a b c u v w : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (hw : 0 ≤ w)
    (h₁ : 0 < a*v-u*b) (h₂ : 0 < b*w-v*c) : 0 < v := by
  rcases hv.eq_or_lt with hv | hv
  · rw [← hv] at h₁ h₂
    have hb := pos_of_mul_pos_left (show 0 < b*w by linarith only [h₂]) hw
    nlinarith only [h₁,mul_nonneg hu hb.le]
  · exact hv

private theorem three_edge_bound {c a b z u v m : ℝ} (hz : 0 ≤ z) (hu : 0 < u) (hv : 0 < v)
    (h₁ : m ≤ c*u-z*a) (h₂ : m ≤ a*v-u*b) (ht : c+a+b ≤ 1) :
    b + m/u ≤ v/(z+u+v) := by
  have hL : 0 < z+u+v := by positivity
  have hm := add_le_add (mul_le_mul_of_nonneg_left h₁ hv.le)
    (mul_le_mul_of_nonneg_left h₂ (add_nonneg hz hu.le))
  have h := mul_le_mul_of_nonneg_right ht (mul_nonneg hu.le hv.le)
  apply (le_div_iff₀ hL).2
  apply (mul_le_mul_iff_right₀ hu).1
  calc
    u*((b+m/u)*(z+u+v)) = ((b+m/u)*u)*(z+u+v) := by ring
    _ = (b*u+m)*(z+u+v) := by rw [add_mul,div_mul_cancel₀ _ hu.ne']
    _ ≤ u*v := by nlinarith only [hm,h]

private theorem bound_from_turns {c a b g i k z u v w x y m : ℝ}
    (hm : 0 < m) (hz : 0 ≤ z) (hu : 0 ≤ u) (hv : 0 ≤ v) (hw : 0 ≤ w) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (h₁ : m ≤ c*u-z*a) (h₂ : m ≤ a*v-u*b) (h₃ : m ≤ b*w+v*g)
    (h₄ : m ≤ i*w-g*x) (h₅ : m ≤ k*x-i*y)
    (hLeft : c+a+b ≤ 1) (hRight : g+i+k ≤ 1) (hTravel : z+u+v+w+x+y ≤ 1) :
    m ≤ (5*Real.sqrt 5-11)/2 := by
  have U := vertical_pos hz hu hv (hm.trans_le h₁) (hm.trans_le h₂)
  have V := vertical_pos hu hv hw (hm.trans_le h₂)
    (show 0 < b*w-v*(-g) by linarith only [hm,h₃])
  have W := vertical_pos hv hw hx (show 0 < b*w-v*(-g) by linarith only [hm,h₃])
    (show 0 < (-g)*x-w*(-i) by linarith only [hm,h₄])
  have X := vertical_pos hw hx hy (show 0 < (-g)*x-w*(-i) by linarith only [hm,h₄])
    (show 0 < (-i)*y-x*(-k) by linarith only [hm,h₅])
  let L := z+u+v
  let T := y+x+w
  have hL : 0 < L := by dsimp [L]; positivity
  have hT : 0 < T := by dsimp [T]; positivity
  let A := v/L
  let B := w/T
  have av : A*L = v := div_mul_cancel₀ _ hL.ne'
  have bw : B*T = w := div_mul_cancel₀ _ hT.ne'
  have ha : 0 < A := div_pos V hL
  have hb : 0 < B := div_pos W hT
  have ha' : A < 1 := (div_lt_one hL).2 (by dsimp [L]; linarith only [hz,U])
  have hb' : B < 1 := (div_lt_one hT).2 (by dsimp [T]; linarith only [hy,X])
  have hleft : b + m/u ≤ A := three_edge_bound hz U V h₁ h₂ hLeft
  have hright : g + m/x ≤ B := three_edge_bound (c := k) (a := i) hy X W
    (by linarith only [h₅]) (by linarith only [h₄]) (by linarith only [hRight])
  have middle : m*(1+w/u+v/x) ≤ A*B := by
    calc
      m*(1+w/u+v/x) ≤ A*w+B*v := by
        have hleft' := mul_le_mul_of_nonneg_right hleft hw
        have hright' := mul_le_mul_of_nonneg_right hright hv
        calc
          m*(1+w/u+v/x) = m + (m/u)*w + (m/x)*v := by ring
          _ ≤ A*w + B*v := by linarith only [h₃,hleft',hright']
      _ = (A*B)*(L+T) := by rw [← av,← bw]; ring
      _ ≤ A*B := by
        simpa only [mul_one] using mul_le_mul_of_nonneg_left
          (show L+T ≤ 1 by dsimp [L,T]; linarith only [hTravel]) (mul_nonneg ha.le hb.le)
  let p := Real.sqrt (A*B)
  have hp : 0 < p := Real.sqrt_pos.2 (mul_pos ha hb)
  have hp₂ : p^2 = A*B := Real.sq_sqrt (mul_nonneg ha.le hb.le)
  have hp₁ : p < 1 := (Real.sqrt_lt' zero_lt_one).2 (by
    norm_num
    exact (mul_lt_mul_of_pos_right ha' hb).trans_le (by simpa using hb'.le))
  have ham := two_mul_le_add_of_sq_le_mul ha.le hb.le hp₂.le
  have hcomp : (1-A)*(1-B) ≤ (1-p)^2 := by nlinarith only [ham,hp₂]
  have su : u ≤ (1-A)*L := by rw [sub_mul,one_mul,av]; dsimp [L]; linarith only [hz]
  have sx : x ≤ (1-B)*T := by rw [sub_mul,one_mul,bw]; dsimp [T]; linarith only [hy]
  have hux : u*x ≤ (1-p)^2*(L*T) := by
    calc
      u*x ≤ ((1-A)*L)*((1-B)*T) := mul_le_mul su sx hx (by positivity)
      _ = ((1-A)*(1-B))*(L*T) := by ring
      _ ≤ (1-p)^2*(L*T) := mul_le_mul_of_nonneg_right hcomp (by positivity)
  have hprod : (p/(1-p))^2 ≤ (w/u)*(v/x) := by
    rw [div_pow, div_mul_div_comm]
    apply (div_le_div_iff₀ (pow_pos (sub_pos.mpr hp₁) 2) (mul_pos U X)).2
    calc
      p^2*(u*x) ≤ p^2*((1-p)^2*(L*T)) := mul_le_mul_of_nonneg_left hux (sq_nonneg p)
      _ = (w*v)*(1-p)^2 := by
        rw [hp₂,← av,← bw]
        ring
  have hr := two_mul_le_add_of_sq_le_mul (div_nonneg hw U.le) (div_nonneg hv X.le) hprod
  have hpoly : m*(1+p) ≤ p^2*(1-p) := by
    have hsum : 1+2*(p/(1-p)) ≤ 1+w/u+v/x := by linarith only [hr]
    have hm' := mul_le_mul_of_nonneg_left hsum hm.le
    have hmiddle : m*(1+w/u+v/x) ≤ p^2 := middle.trans hp₂.ge
    have h := mul_le_mul_of_nonneg_right (hm'.trans hmiddle) (sub_pos.mpr hp₁).le
    have hnorm : (1+2*(p/(1-p)))*(1-p) = 1+p := by
      field_simp [(sub_pos.mpr hp₁).ne']
      ring
    rwa [mul_assoc, hnorm] at h
  let α := (Real.sqrt 5-1)/2
  have hroot : (Real.sqrt 5)^2 = 5 := Real.sq_sqrt (by norm_num)
  have hα : α^2+α = 1 := by dsimp [α]; nlinarith only [hroot]
  have hα' : 0 ≤ 2*α-1 := by
    have h₂ : (2:ℝ) ≤ Real.sqrt 5 := (Real.le_sqrt (by norm_num) (by norm_num)).2 (by norm_num)
    dsimp [α]
    linarith only [h₂]
  have hmax : p^2*(1-p) ≤ (5*Real.sqrt 5-11)/2*(1+p) := by
    have hid : (5*Real.sqrt 5-11)/2*(1+p) - p^2*(1-p) = (p-α)^2*(p+2*α-1) := by
      have hK : (5*Real.sqrt 5-11)/2 = 5*α-3 := by dsimp [α]; ring
      rw [hK]
      linear_combination (3*p-2*α+3)*hα
    have hsq := mul_nonneg (sq_nonneg (p-α)) (show 0 ≤ p+2*α-1 by linarith only [hp,hα'])
    linarith only [hid,hsq]
  exact (mul_le_mul_iff_left₀ (show 0 < 1+p by positivity)).1 (hpoly.trans hmax)

/-- The starting index of one of the five consecutive triples. -/
def turnIndex (j : Fin 5) : Fin 7 := j.castLE (by decide)

/-- The sharp clearance upper bound for five consecutive positive turns along a rising chain. -/
theorem seven_turn_bound {P : Fin 7 → Point} {m : ℝ} (hm : 0 < m)
    (hs : ∀ j, P j ∈ unitSquare) (hy : Monotone fun j => (P j).2)
    (harea : ∀ j : Fin 5, m ≤ sarea (P (turnIndex j)) (P (turnIndex j+1)) (P (turnIndex j+2))) :
    m ≤ (5*Real.sqrt 5-11)/2 := by
  let dx (j k : Fin 7) := (P k).1-(P j).1
  let dy (j k : Fin 7) := (P k).2-(P j).2
  refine bound_from_turns (c := dx 0 1) (a := dx 1 2) (b := dx 2 3)
    (g := -dx 3 4) (i := -dx 4 5) (k := -dx 5 6)
    (z := dy 0 1) (u := dy 1 2) (v := dy 2 3) (w := dy 3 4) (x := dy 4 5) (y := dy 5 6)
    hm ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · exact sub_nonneg.mpr (hy (by decide : (0 : Fin 7) ≤ 1))
  · exact sub_nonneg.mpr (hy (by decide : (1 : Fin 7) ≤ 2))
  · exact sub_nonneg.mpr (hy (by decide : (2 : Fin 7) ≤ 3))
  · exact sub_nonneg.mpr (hy (by decide : (3 : Fin 7) ≤ 4))
  · exact sub_nonneg.mpr (hy (by decide : (4 : Fin 7) ≤ 5))
  · exact sub_nonneg.mpr (hy (by decide : (5 : Fin 7) ≤ 6))
  · have ht : m ≤ sarea (P 0) (P 1) (P 2) := harea 0
    unfold sarea at ht
    dsimp [dx,dy]
    nlinarith only [ht]
  · have ht : m ≤ sarea (P 1) (P 2) (P 3) := harea 1
    unfold sarea at ht
    dsimp [dx,dy]
    nlinarith only [ht]
  · have ht : m ≤ sarea (P 2) (P 3) (P 4) := harea 2
    unfold sarea at ht
    dsimp [dx,dy]
    nlinarith only [ht]
  · have ht : m ≤ sarea (P 3) (P 4) (P 5) := harea 3
    unfold sarea at ht
    dsimp [dx,dy]
    nlinarith only [ht]
  · have ht : m ≤ sarea (P 4) (P 5) (P 6) := harea 4
    unfold sarea at ht
    dsimp [dx,dy]
    nlinarith only [ht]
  · dsimp [dx]; linarith only [(hs 0).1,(hs 3).2.1]
  · dsimp [dx]; linarith only [(hs 6).1,(hs 3).2.1]
  · dsimp [dy]; linarith only [(hs 0).2.2.1,(hs 6).2.2.2]

theorem seven_turn_ceiling : (5*Real.sqrt 5-11)/2 < (93/1000 : ℝ) := by
  have h : Real.sqrt 5 < (123/55 : ℝ) := (Real.sqrt_lt' (by norm_num)).2 (by norm_num)
  linarith only [h]

end Heilbronn.Ten.MonotoneChain
