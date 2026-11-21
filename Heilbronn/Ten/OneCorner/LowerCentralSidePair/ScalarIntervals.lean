module

public import Heilbronn.Ten.IntervalCertificate

/-! One-sided affine refinements of nonnegative scalar variables. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.OneCorner.LowerCentralSidePair

open IntervalCertificate Function

/-- A formal lower or upper interval fact, with the coordinate index it bounds. -/
structure Endpoint where
  index : ℕ
  lower : Bool
  value : ℚ
  deriving DecidableEq

def Endpoint.Holds (x : ℕ → ℝ) (e : Endpoint) : Prop :=
  if e.lower then (e.value : ℝ) ≤ x e.index else x e.index ≤ (e.value : ℝ)

def Endpoint.restrict (e : Endpoint) (lo hi : ℕ → ℚ) : (ℕ → ℚ) × (ℕ → ℚ) :=
  if e.lower then (update lo e.index (max (lo e.index) e.value),hi)
  else (lo,update hi e.index (min (hi e.index) e.value))

def ScalarBox := (ℕ → ℚ) × (ℕ → ℚ)

def ScalarBox.Holds (b : ScalarBox) (x : ℕ → ℝ) : Prop :=
  ∀ i, (b.1 i : ℝ) ≤ x i ∧ x i ≤ (b.2 i : ℝ)

def scalarBox : List Endpoint → ScalarBox
  | [] => (fun _ => 0,fun _ => 1)
  | e :: es => e.restrict (scalarBox es).1 (scalarBox es).2

theorem Endpoint.restrict_sound {e : Endpoint} {lo hi : ℕ → ℚ} {x : ℕ → ℝ}
    (h : e.Holds x) (b : ScalarBox.Holds (lo,hi) x) : ScalarBox.Holds (e.restrict lo hi) x := by
  intro i
  by_cases hi' : i = e.index
  · subst i
    cases hl : e.lower <;>
      simp [restrict,Endpoint.Holds,hl,Rat.cast_min,Rat.cast_max] at h ⊢
    · exact ⟨(b e.index).1,(b e.index).2,h⟩
    · exact ⟨⟨(b e.index).1,h⟩,(b e.index).2⟩
  · cases hl : e.lower <;> simpa [restrict,hl,update_of_ne hi'] using b i

theorem scalarBox_sound {x : ℕ → ℝ} {facts : List Endpoint}
    (hn : ∀ i, 0 ≤ x i ∧ x i ≤ 1) (he : ∀ e ∈ facts, e.Holds x) :
    (scalarBox facts).Holds x := by
  induction facts with
  | nil => simpa [scalarBox,ScalarBox.Holds] using hn
  | cons e es ih =>
    exact Endpoint.restrict_sound (he e (by simp)) (ih (fun e he' => he e (by simp [he'])))

def ScalarBox.pin (b : ScalarBox) (i : ℕ) (val : ℚ) : ScalarBox :=
  (update b.1 i val,update b.2 i val)

theorem ScalarBox.pin_sound {b : ScalarBox} {x : ℕ → ℝ} (h : b.Holds x) (i : ℕ) (q : ℚ) :
    (b.pin i q).Holds (update x i (q : ℝ)) := by
  intro j
  by_cases he : j = i
  · subst j
    simp [pin]
  · simpa [pin,update_of_ne he] using h j

/-- Sum the term maxima using nonnegative variables with the given endpoints. -/
def polynomialMaximum (p : Polynomial) (b : ScalarBox) : ℚ :=
  (p.map fun (q,is) => q * (is.map (if 0 ≤ q then b.2 else b.1)).prod).sum

private theorem product_bound (is : List ℕ) (x y : ℕ → ℝ)
    (hx : ∀ i ∈ is, 0 ≤ x i ∧ x i ≤ y i) :
    (is.map x).prod ≤ (is.map y).prod := by
  induction is with
  | nil => simp
  | cons i is ih =>
    simp only [List.map_cons,List.prod_cons]
    exact mul_le_mul (hx i (by simp)).2 (ih (fun j hj => hx j (by simp [hj])))
      (List.prod_nonneg (fun r hr => by
        obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hr
        exact (hx j (by simp [hj])).1)) ((hx i (by simp)).1.trans (hx i (by simp)).2)

private theorem product_cast (is : List ℕ) (x : ℕ → ℚ) :
    ((is.map x).prod : ℝ) = (is.map (fun i => (x i : ℝ))).prod := by
  induction is with
  | nil => simp
  | cons i is ih => simp [Rat.cast_mul,ih]

theorem polynomialMaximum_sound {p : Polynomial} {b : ScalarBox} {x : ℕ → ℝ} (hb : b.Holds x)
    (hn : ∀ i ∈ p.support, 0 ≤ b.1 i) : p.eval x ≤ (polynomialMaximum p b : ℝ) := by
  induction p with
  | nil => simp [IntervalCertificate.Polynomial.eval,polynomialMaximum]
  | cons t ts ih =>
    obtain ⟨q,is⟩ := t
    have hl (i : ℕ) (hi : i ∈ is) : 0 ≤ (b.1 i : ℝ) := by
      exact_mod_cast hn i (by simp [IntervalCertificate.Polynomial.support,hi])
    have hp : (q : ℝ)*(is.map x).prod ≤
        (q : ℝ)*((is.map (if 0 ≤ q then b.2 else b.1)).prod : ℝ) := by
      rw [product_cast]
      split_ifs with hq
      · exact mul_le_mul_of_nonneg_left (product_bound is _ _ (fun i hi => ⟨(hl i hi).trans (hb i).1,(hb i).2⟩))
          (by exact_mod_cast hq)
      · exact mul_le_mul_of_nonpos_left (product_bound is _ _ (fun i hi => ⟨hl i hi,(hb i).1⟩))
          (by exact_mod_cast (le_of_not_ge hq))
    have htail : ∀ i ∈ IntervalCertificate.Polynomial.support ts, 0 ≤ b.1 i := by
      intro i hi
      apply hn
      simpa [IntervalCertificate.Polynomial.support] using Or.inr (a := i ∈ is)
        (by simpa [IntervalCertificate.Polynomial.support] using hi)
    simpa [IntervalCertificate.Polynomial.eval,polynomialMaximum,Rat.cast_mul,Rat.cast_add] using add_le_add hp (ih htail)

def acceptable (p : Polynomial) (b : ScalarBox) (e : Endpoint) (strict : Bool) (q : ℚ) : Bool :=
  let pinned := b.pin e.index q
  p.support.all (fun i => decide (0 ≤ pinned.1 i)) &&
    if strict then decide (polynomialMaximum p pinned < 0) else decide (polynomialMaximum p pinned ≤ 0)

private theorem acceptable_sound {p : Polynomial} {b : ScalarBox} {e : Endpoint}
    {x : ℕ → ℝ} {q : ℚ} {strict : Bool} (hb : b.Holds x)
    (hc : acceptable p b e strict q = true) :
    if strict then p.eval (update x e.index (q : ℝ)) < 0 else p.eval (update x e.index (q : ℝ)) ≤ 0 := by
  simp only [acceptable,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq] at hc
  have h := polynomialMaximum_sound (p := p) (b.pin_sound hb e.index q) hc.1
  cases strict
  · have hs : polynomialMaximum p (b.pin e.index q) ≤ 0 := by simpa using hc.2
    exact h.trans (by exact_mod_cast hs)
  · have hs : polynomialMaximum p (b.pin e.index q) < 0 := by simpa using hc.2
    exact h.trans_lt (by exact_mod_cast hs)

/-- A nonnegative multiaffine relation excludes the interval strictly beyond the proposed cut. -/
def canCut (p : Polynomial) (facts : List Endpoint) (e : Endpoint) : Bool :=
  let b := scalarBox facts
  let old := if e.lower then b.1 e.index else b.2 e.index
  (if e.lower then decide (e.value ≤ old) else decide (old ≤ e.value)) ||
    (p.multiaffine && acceptable p b e true old && acceptable p b e false e.value)

theorem canCut_sound {p : Polynomial} {facts : List Endpoint} {e : Endpoint} {x : ℕ → ℝ}
    (hn : ∀ i, 0 ≤ x i ∧ x i ≤ 1) (hf : ∀ f ∈ facts, f.Holds x) (h : 0 ≤ p.eval x)
    (hc : canCut p facts e = true) : e.Holds x := by
  let b := scalarBox facts
  have hb := scalarBox_sound hn hf
  have he : update x e.index (x e.index) = x := Function.update_eq_self e.index x
  have orient (k t : ℝ) (F : ℝ → ℝ) (H : F = fun u => k*u+t)
      {x a c : ℝ} (h₁ : a ≤ x) (h₂ : x < c) (h₃ : F a < 0) (h₄ : F c ≤ 0) : F x < 0 := by
    subst F
    rcases le_or_gt k 0 with hk | hk
    · linarith only [h₃,mul_le_mul_of_nonpos_left h₁ hk]
    · linarith only [h₄,mul_lt_mul_of_pos_left h₂ hk]
  simp only [canCut,Bool.or_eq_true,Bool.and_eq_true] at hc
  rcases hc with hc | ⟨⟨ha,h₁⟩,h₂⟩
  · cases hh : e.lower
    · have hq : (b.2 e.index : ℝ) ≤ (e.value : ℝ) := by
        exact_mod_cast (show b.2 e.index ≤ e.value from by simpa [hh] using hc)
      simpa [Endpoint.Holds,hh] using (hb e.index).2.trans hq
    · have hq : (e.value : ℝ) ≤ (b.1 e.index : ℝ) := by
        exact_mod_cast (show e.value ≤ b.1 e.index from by simpa [hh] using hc)
      simpa [Endpoint.Holds,hh] using hq.trans (hb e.index).1
  · have hc₁ := acceptable_sound hb h₁
    have hc₂ := acceptable_sound hb h₂
    have eF : (fun v => p.eval (update x e.index v)) = fun v =>
        (p.eval (update x e.index 1)-p.eval (update x e.index 0))*v+p.eval (update x e.index 0) :=
      funext (p.affine ha x e.index)
    cases hs : e.lower
    · simp only [Endpoint.Holds,hs,Bool.false_eq_true,ite_false]
      by_contra! hh
      have h' : p.eval x < 0 := by
        have hraw := orient (-(p.eval (update x e.index 1)-p.eval (update x e.index 0)))
          (p.eval (update x e.index 0)) (fun v => p.eval (update x e.index (-v)))
          (by funext u; rw [show p.eval (update x e.index (-u)) = _ from congrFun eF (-u)]; ring)
          (neg_le_neg (hb e.index).2) (neg_lt_neg hh)
          (by simpa only [neg_neg,hs,Bool.false_eq_true,ite_false,ite_true] using hc₁)
          (by simpa only [neg_neg,Bool.false_eq_true,ite_false] using hc₂)
        simpa only [neg_neg,he] using hraw
      exact (not_lt_of_ge h) h'
    · simp only [Endpoint.Holds,hs,ite_true]
      by_contra! hh
      have h' : p.eval x < 0 := by
        rw [← he]
        apply orient _ _ (fun v => p.eval (update x e.index v)) eF (hb e.index).1 hh
          (by simpa only [hs,ite_true] using hc₁) hc₂
      exact (not_lt_of_ge h) h'

end Heilbronn.Ten.OneCorner.LowerCentralSidePair
