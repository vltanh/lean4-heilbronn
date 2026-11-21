module

public import Heilbronn.Ten.OneCorner.CentralPairSidePairTop.Box
public import Heilbronn.Ten.OneCorner.TwoLowerSideTop.SharedFactors

/-! Exact monotonicity certificates for the fourteen upper area bounds. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.OneCorner.CentralPairSidePairTop

open IntervalCertificate Cert Cert.Expr Function
open LowerCentralSidePair (ScalarBox polynomialMaximum polynomialMaximum_sound)
open CentralPairThreeCaps (physicalExpr physicalExpr_eval samePoly samePoly_sound)
open TwoLowerSideTop (coordinates physicalPoint bracket withSign eval_bracket unitCoordinates Endpoints)
open SignTrace Cover

def slope (p : Polynomial) (i : ℕ) (high : Bool) : Polynomial :=
  p.filterMap fun (q,is) =>
    if i ∈ is then some (if high then -q else q,is.filter (· != i)) else none

private theorem slope_cons (q : ℚ) (is : List ℕ) (ts : Polynomial) (i : ℕ) (high : Bool) :
    slope ((q,is)::ts) i high =
      if i ∈ is then (if high then -q else q,is.filter (· != i))::slope ts i high else slope ts i high := by
  by_cases hi : i ∈ is <;> simp [slope,hi]

private theorem slice_prod (x : ℕ → ℝ) (xs : List ℕ) (hn : xs.Nodup) (i : ℕ) (v : ℝ) :
    (xs.map (update x i v)).prod = (if i ∈ xs then v else 1) * ((xs.filter (· != i)).map x).prod := by
  induction xs with
  | nil => simp
  | cons a as ih =>
    rw [List.nodup_cons] at hn
    by_cases he : a = i
    · subst a
      simp [ih hn.2,hn.1]
    · simp [ih hn.2,he,Ne.symm he,mul_left_comm]

theorem slope_eval (p : Polynomial) (hm : p.multiaffine = true) (i : ℕ) (high : Bool) (x : ℕ → ℝ) :
    (slope p i high).eval x =
      (if high then -1 else 1)*(p.eval (update x i 1)-p.eval (update x i 0)) := by
  induction p with
  | nil => simp [slope,IntervalCertificate.Polynomial.eval]
  | cons t ts ih =>
    obtain ⟨q,is⟩ := t
    have h := hm
    simp only [Polynomial.multiaffine,List.all_cons,Bool.and_eq_true,decide_eq_true_eq] at h
    have e := ih (by simpa [Polynomial.multiaffine] using h.2)
    by_cases hi : i ∈ is <;> cases high <;>
      simp [slope_cons,IntervalCertificate.Polynomial.eval,slice_prod x is h.1 i,hi] at e ⊢ <;>
      linarith only [e]

def boundPin (b : ScalarBox) (i : ℕ) (high : Bool) : ℚ := if high then b.2 i else b.1 i

def staticStep (p : Polynomial) (b : ScalarBox) (u : ℕ × Bool) : Bool :=
  decide (polynomialMaximum (slope p u.1 u.2) b ≤ 0)

theorem staticStep_sound {p : Polynomial} {b : ScalarBox} {u : ℕ × Bool} {x : ℕ → ℝ}
    (hm : p.multiaffine = true) (hb : b.Holds x) (nonneg : ∀ i, 0 ≤ b.1 i)
    (hs : staticStep p b u = true) :
    p.eval x ≤ p.eval (update x u.1 (boundPin b u.1 u.2 : ℝ)) := by
  have h := polynomialMaximum_sound (p := slope p u.1 u.2) hb (fun i _ => nonneg i)
  have hh : (polynomialMaximum (slope p u.1 u.2) b : ℝ) ≤ 0 := by exact_mod_cast (decide_eq_true_eq.mp hs)
  have sig := h.trans hh
  rw [slope_eval p hm] at sig
  let Δ := p.eval (update x u.1 1)-p.eval (update x u.1 0)
  have line := p.affine hm x u.1 (x u.1)
  rw [Function.update_eq_self] at line
  have next := p.affine hm x u.1 (boundPin b u.1 u.2 : ℝ)
  refine line.le.trans ((add_le_add ?_ le_rfl).trans next.symm.le)
  cases hsg : u.2
  · have d : Δ ≤ 0 := by simpa [Δ,hsg] using sig
    have c : (boundPin b u.1 false : ℝ) ≤ x u.1 := by simpa [boundPin] using (hb u.1).1
    exact mul_le_mul_of_nonpos_left c d
  · have d : 0 ≤ Δ := by simpa [Δ,hsg,neg_nonpos] using sig
    have c : x u.1 ≤ (boundPin b u.1 true : ℝ) := by simpa [boundPin] using (hb u.1).2
    exact mul_le_mul_of_nonneg_left c d

def traceUpper (p : Polynomial) (b : ScalarBox) (cap : ℚ) : List (ℕ × Bool) → Bool
  | [] => decide (polynomialMaximum p b ≤ cap)
  | (i,high)::us => staticStep p b (i,high) &&
    traceUpper p (b.pin i (boundPin b i high)) cap us

theorem traceUpper_sound {p : Polynomial} {b : ScalarBox} {x : ℕ → ℝ} {cap : ℚ} {us : List (ℕ × Bool)}
    (hm : p.multiaffine = true) (hb : b.Holds x) (nonneg : ∀ i, 0 ≤ b.1 i)
    (hs : traceUpper p b cap us = true) : p.eval x ≤ (cap : ℝ) := by
  induction us generalizing b x with
  | nil =>
    have hr : (polynomialMaximum p b : ℝ) ≤ (cap : ℝ) := by exact_mod_cast (decide_eq_true_eq.mp hs)
    exact (polynomialMaximum_sound hb (fun i _ => nonneg i)).trans hr
  | cons u us ih =>
    rcases u with ⟨i,high⟩
    simp only [traceUpper,Bool.and_eq_true] at hs
    have pin0 : 0 ≤ boundPin b i high := by
      cases high
      · exact nonneg i
      · have h : b.1 i ≤ b.2 i := by exact_mod_cast ((hb i).1.trans (hb i).2)
        exact (nonneg i).trans h
    have n (j : ℕ) : 0 ≤ (b.pin i (boundPin b i high)).1 j := by
      by_cases ej : j = i
      · simpa [ScalarBox.pin,ej] using pin0
      · simpa [ScalarBox.pin,ej,update_of_ne] using nonneg j
    exact (staticStep_sound hm hb nonneg hs.1).trans
      (ih (ScalarBox.pin_sound hb i (boundPin b i high)) n hs.2)

def rawBounds : Endpoints := fun _ => (0,1)

structure AreaCap where
  triple : Bracket
  positive : Bool
  upper : ℚ
  poly : Polynomial
  substitutions : List (ℕ × Bool)

def AreaCap.check (cap : AreaCap) : Bool :=
  samePoly (physicalExpr v cap.poly) (withSign cap.positive (bracket rawBounds cap.triple)) &&
    cap.poly.multiaffine && traceUpper cap.poly (baseBox.lower,baseBox.upper) cap.upper cap.substitutions

theorem base_lower_nonneg (i : ℕ) : 0 ≤ baseBox.lower i := by
  rcases i with _|_|_|_|_|_|_|_|_|_|_|_|_|_|i <;> norm_num [baseBox,Box.lower]

theorem areaCap_sound {h c d f : ℝ} {Y Z P Q R : Point} (S : Core h c d f Y Z P Q R)
    {cap : AreaCap} (hc : cap.check = true) :
    sgArea cap.positive (cap.triple.eval (physicalPoint (coordinates h c d f Y Z P Q R))) ≤ (cap.upper : ℝ) := by
  let x := coordinates h c d f Y Z P Q R
  simp only [AreaCap.check,Bool.and_eq_true] at hc
  have q := traceUpper_sound (b := (baseBox.lower,baseBox.upper)) hc.1.2 S.base_box base_lower_nonneg hc.2
  have hu : unitCoordinates rawBounds x = x := by funext i; simp [unitCoordinates,rawBounds]
  have e := samePoly_sound hc.1.1 x
  rw [physicalExpr_eval] at e
  simp only [eval_v] at e
  rw [e] at q
  have hw (i : ℕ) : (rawBounds i).1 < (rawBounds i).2 := by norm_num [rawBounds]
  have eq := eval_bracket rawBounds x hw cap.triple
  rw [hu] at eq
  cases hsg : cap.positive <;> simp [withSign,hsg,eq,sgArea] at q ⊢ <;> exact q

end Heilbronn.Ten.OneCorner.CentralPairSidePairTop
