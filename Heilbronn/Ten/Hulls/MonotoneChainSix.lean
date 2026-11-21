module

public import Heilbronn.Ten.Hulls.MonotoneChain

/-! Bounds for the four consecutive turns of a six-point monotone chain. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.MonotoneChain

private def turnCubic (a b c d q : ℝ) : ℝ :=
  4*a*q*(c+(d-c)*q) - (q-b)^2*(1-q)

private def turnSlope (a b c d q : ℝ) : ℝ :=
  4*a*(c+2*(d-c)*q) - 2*(q-b)*(1-q)+(q-b)^2

private theorem cubic_pos {a b c d l r q : ℝ} (hl : l ≤ q) (hr : q ≤ r) (hlr : l < r)
    (h₀ : 0 < turnCubic a b c d l)
    (h₁ : 0 < 3*turnCubic a b c d l+(r-l)*turnSlope a b c d l)
    (h₂ : 0 < 3*turnCubic a b c d r-(r-l)*turnSlope a b c d r)
    (h₃ : 0 < turnCubic a b c d r) : 0 < turnCubic a b c d q := by
  have h : (r-l)^3 * turnCubic a b c d q =
        turnCubic a b c d l*(r-q)^3 +
        (3*turnCubic a b c d l+(r-l)*turnSlope a b c d l)*(q-l)*(r-q)^2 +
        (3*turnCubic a b c d r-(r-l)*turnSlope a b c d r)*(q-l)^2*(r-q) +
        turnCubic a b c d r*(q-l)^3 := by
    unfold turnCubic turnSlope
    ring
  have hu := sub_nonneg.mpr hr
  have hv := sub_nonneg.mpr hl
  have hsum := sub_pos.mpr hlr
  have htwo : 0 ≤ (3*turnCubic a b c d l+(r-l)*turnSlope a b c d l)*(q-l)*(r-q)^2 := by positivity
  have hthree : 0 ≤ (3*turnCubic a b c d r-(r-l)*turnSlope a b c d r)*(q-l)^2*(r-q) := by positivity
  refine pos_of_mul_pos_right ?_ (pow_nonneg hsum.le 3)
  rcases hr.eq_or_lt with rfl | hqr
  · linarith only [h,htwo,hthree,mul_nonneg h₀.le (pow_nonneg hu 3),mul_pos h₃ (pow_pos hsum 3)]
  · linarith only [h,htwo,hthree,mul_pos h₀ (pow_pos (sub_pos.mpr hqr) 3),mul_nonneg h₃.le (pow_nonneg hv 3)]

private theorem left_budget {a j k u v : ℝ} (hL : 0 < u+v) (hv : 0 < v)
    (ha : a ≤ j*v-u*k) (ht : j+k ≤ 1) : k+a/(u+v) ≤ v/(u+v) := by
  apply (le_div_iff₀ hL).2
  rw [add_mul,div_mul_cancel₀ _ hL.ne']
  nlinarith only [ha,mul_le_mul_of_nonneg_right ht hv.le]

private theorem right_budget {c d g i l w x y : ℝ} (hw : 0 < w) (hx : 0 < x) (hy : 0 ≤ y)
    (hc : c ≤ i*w-g*x) (hd : d ≤ l*x-i*y) (ht : g+i+l ≤ 1) :
    g+(d*w+c*(x+y))/(x*(w+x+y)) ≤ w/(w+x+y) := by
  have hT : 0 < w+x+y := by positivity
  have hpos := mul_pos hx hT
  have hc' := mul_le_mul_of_nonneg_right hc (add_nonneg hx.le hy)
  have hd' := mul_le_mul_of_nonneg_right hd hw.le
  have ht' := mul_le_mul_of_nonneg_right ht (mul_nonneg hx.le hw.le)
  apply (le_div_iff₀ hT).2
  apply (mul_le_mul_iff_right₀ hx).1
  calc
    x*((g+(d*w+c*(x+y))/(x*(w+x+y)))*(w+x+y)) =
        (g+(d*w+c*(x+y))/(x*(w+x+y)))*(x*(w+x+y)) := by ring
    _ = g*(x*(w+x+y))+(d*w+c*(x+y)) := by rw [add_mul,div_mul_cancel₀ _ hpos.ne']
    _ ≤ x*w := by nlinarith only [hc',hd',ht']

private theorem cubic_necessary {a b c d j k g i l u v w x y : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d)
    (hu : 0 ≤ u) (hv : 0 < v) (hw : 0 < w) (hx : 0 < x) (hy : 0 ≤ y)
    (h₁ : a ≤ j*v-u*k) (h₂ : b ≤ k*w+v*g) (h₃ : c ≤ i*w-g*x) (h₄ : d ≤ l*x-i*y)
    (hLeft : j+k ≤ 1) (hRight : g+i+l ≤ 1) (hTravel : u+v+w+x+y ≤ 1) :
    ∃ q, b ≤ q ∧ q ≤ 1 ∧ turnCubic a b c d q ≤ 0 := by
  let L := u+v
  let T := w+x+y
  have hL : 0 < L := by dsimp [L]; positivity
  have hT : 0 < T := by dsimp [T]; positivity
  let A := v/L
  let B := w/T
  have hA : 0 < A := div_pos hv hL
  have hB : 0 < B := div_pos hw hT
  have hA₁ : A ≤ 1 := (div_le_one hL).2 (by dsimp [L]; linarith only [hu])
  have hB₁ : B < 1 := (div_lt_one hT).2 (by dsimp [T]; linarith only [hx,hy])
  have hBc := sub_pos.mpr hB₁
  have av : A*L = v := div_mul_cancel₀ _ hL.ne'
  have bw : B*T = w := div_mul_cancel₀ _ hT.ne'
  let K := d*B+c*(1-B)
  have hK : 0 < K := by dsimp [K]; positivity
  have hK' : d*w+c*(x+y) = K*T := by
    dsimp [K]
    rw [add_mul,mul_assoc,mul_assoc,sub_mul,one_mul,bw]
    dsimp [T]
    ring
  have hleft := left_budget hL hv h₁ hLeft
  have hright := right_budget hw hx hy h₃ h₄ hRight
  change g+(d*w+c*(x+y))/(x*T) ≤ B at hright
  rw [hK',mul_div_mul_right _ _ hT.ne'] at hright
  have hmiddle : b+w*(a/L)+v*(K/x) ≤ A*B := by
    calc
      b+w*(a/L)+v*(K/x) ≤ A*w+B*v := by
        have h := mul_le_mul_of_nonneg_right hleft hw.le
        have g' := mul_le_mul_of_nonneg_right hright hv.le
        change (k+a/L)*w ≤ A*w at h
        linarith only [h,g',h₂]
      _ = (A*B)*(L+T) := by rw [← av,← bw]; ring
      _ ≤ A*B := by
        simpa only [mul_one] using mul_le_mul_of_nonneg_left
          (show L+T ≤ 1 by dsimp [L,T]; linarith only [hTravel]) (mul_pos hA hB).le
  have hxT : x ≤ (1-B)*T := by rw [sub_mul,one_mul,bw]; dsimp [T]; linarith only [hy]
  let Y := a*T/L
  let Z := L*K/(B*((1-B)*T))
  have hY : 0 < Y := div_pos (mul_pos ha hT) hL
  have hZ : 0 < Z := div_pos (mul_pos hL hK) (mul_pos hB (mul_pos hBc hT))
  have hY' : Y ≤ a*T/(A*L) := by
    apply div_le_div_of_nonneg_left (mul_pos ha hT).le (mul_pos hA hL)
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hA₁ hL.le
  have hZ' : Z ≤ L*K/(B*x) := by
    exact div_le_div_of_nonneg_left (mul_pos hL hK).le (mul_pos hB hx) (mul_le_mul_of_nonneg_left hxT hB.le)
  have hb' : b/B ≤ b/(A*B) := by
    apply div_le_div_of_nonneg_left hb.le (mul_pos hA hB)
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hA₁ hB.le
  have hnormal : b/B+Y+Z ≤ 1 := by
    calc
      b/B+Y+Z ≤ b/(A*B)+a*T/(A*L)+L*K/(B*x) := add_le_add (add_le_add hb' hY') hZ'
      _ = (b+w*(a/L)+v*(K/x))/(A*B) := by
        rw [← av,← bw]
        field_simp [hA.ne',hB.ne',hL.ne',hx.ne']
      _ ≤ 1 := (div_le_one (mul_pos hA hB)).2 hmiddle
  have hbB : b ≤ B := (div_le_one hB).1 (by linarith only [hnormal,hY,hZ])
  have hsum : Y+Z ≤ 1-b/B := by linarith only [hnormal]
  have hsq := (four_mul_le_sq_add Y Z).trans
    (sq_le_sq' (by linarith only [hY,hZ,hsum]) hsum)
  have hsq' : 4*(Y*Z)*(B^2*(1-B)) ≤ (1-b/B)^2*(B^2*(1-B)) :=
    mul_le_mul_of_nonneg_right (by nlinarith only [hsq]) (by positivity)
  have heq₁ : 4*(Y*Z)*(B^2*(1-B)) = 4*a*B*K := by
    dsimp [Y,Z]
    field_simp [hB.ne',hBc.ne',hL.ne',hT.ne']
  have heq₂ : (1-b/B)^2*(B^2*(1-B)) = (B-b)^2*(1-B) := by
    field_simp [hB.ne']
  rw [heq₁,heq₂] at hsq'
  refine ⟨B,hbB,hB₁.le,sub_nonpos.mpr ?_⟩
  rw [show c+(d-c)*B = K by dsimp [K]; ring]
  exact hsq'

private theorem cubic_pos_two_parts {a b c d mid q : ℝ} (hb : b ≤ q) (hq : q ≤ 1)
    (hm : b < mid) (hm' : mid < 1)
    (h₀ : 0 < turnCubic a b c d b)
    (h₁ : 0 < 3*turnCubic a b c d b+(mid-b)*turnSlope a b c d b)
    (h₂ : 0 < 3*turnCubic a b c d mid-(mid-b)*turnSlope a b c d mid)
    (h₃ : 0 < turnCubic a b c d mid)
    (h₄ : 0 < 3*turnCubic a b c d mid+(1-mid)*turnSlope a b c d mid)
    (h₅ : 0 < 3*turnCubic a b c d 1-(1-mid)*turnSlope a b c d 1)
    (h₆ : 0 < turnCubic a b c d 1) : 0 < turnCubic a b c d q := by
  rcases le_total q mid with h | h
  · exact cubic_pos hb h hm h₀ h₁ h₂ h₃
  · exact cubic_pos h hq hm' h₃ h₄ h₅ h₆

local notation "s" => (93/1000 : ℝ)

private theorem six_bounds {a b c d j k g i l u v w x y : ℝ}
    (hu : 0 ≤ u) (hv : 0 ≤ v) (hw : 0 ≤ w) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (h₁ : s ≤ a) (h₂ : s ≤ b) (h₃ : s ≤ c) (h₄ : s ≤ d)
    (ha : a ≤ j*v-u*k) (hb : b ≤ k*w+v*g) (hc : c ≤ i*w-g*x) (hd : d ≤ l*x-i*y)
    (hLeft : j+k ≤ 1) (hRight : g+i+l ≤ 1) (hTravel : u+v+w+x+y ≤ 1) :
    a < 462/1000 ∧ (279/1000 ≤ a → b < 212/1000 ∧ c < 257/1000 ∧ d < 205/1000) := by
  have hs : (0:ℝ) < s := by norm_num
  have H₁ := hs.trans_le (h₁.trans ha)
  have H₂ : 0 < k*w-v*(-g) := by linarith only [hs,h₂,hb]
  have H₃ : 0 < (-g)*x-w*(-i) := by linarith only [hs,h₃,hc]
  have H₄ : 0 < (-i)*y-x*(-l) := by linarith only [hs,h₄,hd]
  have V := vertical_pos hu hv hw H₁ H₂
  have W := vertical_pos hv hw hx H₂ H₃
  have X := vertical_pos hw hx hy H₃ H₄
  have forbidden {a₀ b₀ c₀ d₀ : ℝ} (ha₀ : 0 < a₀) (hb₀ : 0 < b₀) (hc₀ : 0 < c₀) (hd₀ : 0 < d₀)
      (hpos : ∀ q, b₀ ≤ q → q ≤ 1 → 0 < turnCubic a₀ b₀ c₀ d₀ q)
      (hA : a₀ ≤ a) (hB : b₀ ≤ b) (hC : c₀ ≤ c) (hD : d₀ ≤ d) : False := by
    obtain ⟨q,hq,hq',hn⟩ := cubic_necessary ha₀ hb₀ hc₀ hd₀ hu V W X hy
      (hA.trans ha) (hB.trans hb) (hC.trans hc) (hD.trans hd) hLeft hRight hTravel
    exact (not_lt_of_ge hn) (hpos q hq hq')
  constructor
  · by_contra! hn
    apply forbidden (a₀ := 462/1000) (b₀ := s) (c₀ := s) (d₀ := s)
      (by norm_num) hs hs hs _ hn h₂ h₃ h₄
    intro q hq hq'
    apply cubic_pos_two_parts (mid := 580/1000) hq hq' <;> norm_num [turnCubic,turnSlope]
  · intro hfirst
    refine ⟨?_,?_,?_⟩
    · by_contra! hn
      apply forbidden (a₀ := 279/1000) (b₀ := 212/1000) (c₀ := s) (d₀ := s)
        (by norm_num) (by norm_num) hs hs _ hfirst hn h₃ h₄
      intro q hq hq'
      apply cubic_pos_two_parts (mid := 660/1000) hq hq' <;> norm_num [turnCubic,turnSlope]
    · by_contra! hn
      apply forbidden (a₀ := 279/1000) (b₀ := s) (c₀ := 257/1000) (d₀ := s)
        (by norm_num) hs (by norm_num) hs _ hfirst h₂ hn h₄
      intro q hq hq'
      apply cubic_pos_two_parts (mid := 675/1000) hq hq' <;> norm_num [turnCubic,turnSlope]
    · by_contra! hn
      apply forbidden (a₀ := 279/1000) (b₀ := s) (c₀ := s) (d₀ := 205/1000)
        (by norm_num) hs hs (by norm_num) _ hfirst h₂ h₃ hn
      intro q hq hq'
      apply cubic_pos_two_parts (mid := 514/1000) hq hq' <;> norm_num [turnCubic,turnSlope]

/-- The starting index of one of the four triples in a chain of six points. -/
def sixTurnIndex (j : Fin 4) : Fin 6 := j.castLE (by decide)

theorem six_turn_bounds {P : Fin 6 → Point} (hs : ∀ j, P j ∈ unitSquare)
    (hy : Monotone fun j => (P j).2)
    (harea : ∀ j : Fin 4, s ≤ sarea (P (sixTurnIndex j)) (P (sixTurnIndex j+1)) (P (sixTurnIndex j+2))) :
    sarea (P 0) (P 1) (P 2) < 462/1000 ∧
      (279/1000 ≤ sarea (P 0) (P 1) (P 2) → sarea (P 1) (P 2) (P 3) < 212/1000 ∧
        sarea (P 2) (P 3) (P 4) < 257/1000 ∧ sarea (P 3) (P 4) (P 5) < 205/1000) := by
  let dx (j k : Fin 6) := (P k).1-(P j).1
  let dy (j k : Fin 6) := (P k).2-(P j).2
  refine six_bounds (j := dx 0 1) (k := dx 1 2) (g := -dx 2 3) (i := -dx 3 4) (l := -dx 4 5)
    (u := dy 0 1) (v := dy 1 2) (w := dy 2 3) (x := dy 3 4) (y := dy 4 5)
    ?_ ?_ ?_ ?_ ?_ (harea 0) (harea 1) (harea 2) (harea 3) ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · exact sub_nonneg.mpr (hy (by decide : (0 : Fin 6) ≤ 1))
  · exact sub_nonneg.mpr (hy (by decide : (1 : Fin 6) ≤ 2))
  · exact sub_nonneg.mpr (hy (by decide : (2 : Fin 6) ≤ 3))
  · exact sub_nonneg.mpr (hy (by decide : (3 : Fin 6) ≤ 4))
  · exact sub_nonneg.mpr (hy (by decide : (4 : Fin 6) ≤ 5))
  · dsimp [dx,dy,sarea]; ring_nf; exact le_rfl
  · dsimp [dx,dy,sarea]; ring_nf; exact le_rfl
  · dsimp [dx,dy,sarea]; ring_nf; exact le_rfl
  · dsimp [dx,dy,sarea]; ring_nf; exact le_rfl
  · dsimp [dx]; linarith only [(hs 0).1,(hs 2).2.1]
  · dsimp [dx]; linarith only [(hs 5).1,(hs 2).2.1]
  · dsimp [dy]; linarith only [(hs 0).2.2.1,(hs 5).2.2.2]

/-- The same bounds in reverse order, when the occupied turn is at the end. -/
theorem six_turn_bounds_end {P : Fin 6 → Point} (hs : ∀ j, P j ∈ unitSquare)
    (hy : Monotone fun j => (P j).2)
    (harea : ∀ j : Fin 4, s ≤ sarea (P (sixTurnIndex j)) (P (sixTurnIndex j+1)) (P (sixTurnIndex j+2)))
    (hOcc : 279/1000 ≤ sarea (P 3) (P 4) (P 5)) :
    sarea (P 3) (P 4) (P 5) < 462/1000 ∧ sarea (P 2) (P 3) (P 4) < 212/1000 ∧
      sarea (P 1) (P 2) (P 3) < 257/1000 ∧ sarea (P 0) (P 1) (P 2) < 205/1000 := by
  let reflect (A : Point) : Point := (A.1,1-A.2)
  let Q (j : Fin 6) := reflect (P j.rev)
  have area_reflect (A B C : Point) : sarea (reflect C) (reflect B) (reflect A) = sarea A B C := by
    dsimp [reflect,sarea]
    ring
  have hs' (j : Fin 6) : Q j ∈ unitSquare := by
    obtain ⟨hx,hx',hy,hy'⟩ := hs j.rev
    exact ⟨hx,hx',sub_nonneg.mpr hy',by dsimp [Q,reflect]; linarith only [hy]⟩
  have hy' : Monotone fun j => (Q j).2 := by
    intro i j hij
    exact sub_le_sub_left (hy (Fin.rev_le_rev.mpr hij)) 1
  have hq (j : Fin 4) : sarea (Q (sixTurnIndex j)) (Q (sixTurnIndex j+1)) (Q (sixTurnIndex j+2)) =
      sarea (P (sixTurnIndex j.rev)) (P (sixTurnIndex j.rev+1)) (P (sixTurnIndex j.rev+2)) := by
    fin_cases j <;> apply area_reflect
  have h₀ : sarea (Q 0) (Q 1) (Q 2) = sarea (P 3) (P 4) (P 5) := hq 0
  have h₁ : sarea (Q 1) (Q 2) (Q 3) = sarea (P 2) (P 3) (P 4) := hq 1
  have h₂ : sarea (Q 2) (Q 3) (Q 4) = sarea (P 1) (P 2) (P 3) := hq 2
  have h₃ : sarea (Q 3) (Q 4) (Q 5) = sarea (P 0) (P 1) (P 2) := hq 3
  obtain ⟨hfirst,hothers⟩ := six_turn_bounds hs' hy' (fun i => (harea i.rev).trans_eq (hq i).symm)
  rw [h₀] at hfirst hothers
  rw [h₁,h₂,h₃] at hothers
  exact ⟨hfirst,hothers hOcc⟩

end Heilbronn.Ten.MonotoneChain
