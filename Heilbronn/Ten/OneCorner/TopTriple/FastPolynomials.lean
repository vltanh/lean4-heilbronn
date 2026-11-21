module

public import Heilbronn.Ten.OneCorner.LowerCentralSidePair.ScalarIntervals

/-! Compare polynomial values with zero without normalizing intermediate fractions. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.OneCorner.TopTriple

open IntervalCertificate Function
open LowerCentralSidePair (Endpoint ScalarBox acceptable canCut polynomialMaximum scalarBox)

/-- An intermediate sum or product does not need a reduced denominator. -/
structure FractionValue where
  numerator : ℤ
  denominator : ℕ

def FractionValue.ofRat (q : ℚ) : FractionValue := ⟨q.num,q.den⟩

def FractionValue.add (a b : FractionValue) : FractionValue :=
  ⟨a.numerator*b.denominator+b.numerator*a.denominator,a.denominator*b.denominator⟩

def FractionValue.mul (a b : FractionValue) : FractionValue :=
  ⟨a.numerator*b.numerator,a.denominator*b.denominator⟩

def FractionValue.value (a : FractionValue) : ℝ := (a.numerator : ℝ)/a.denominator

private theorem FractionValue.ofRat_value (q : ℚ) : (ofRat q).value = (q : ℝ) := by
  simpa only [ofRat,value,Rat.cast_div,Rat.cast_intCast,Rat.cast_natCast] using
    congrArg (fun r : ℚ => (r : ℝ)) q.num_div_den

private theorem FractionValue.add_value {a b : FractionValue}
    (ha : 0 < a.denominator) (hb : 0 < b.denominator) :
    (a.add b).value = a.value+b.value := by
  have ha' : (a.denominator : ℝ) ≠ 0 := by exact_mod_cast ha.ne'
  have hb' : (b.denominator : ℝ) ≠ 0 := by exact_mod_cast hb.ne'
  simp only [add,value,Int.cast_add,Int.cast_mul,Int.cast_natCast,Nat.cast_mul]
  field_simp

private theorem FractionValue.mul_value (a b : FractionValue) :
    (a.mul b).value = a.value*b.value := by
  simp only [mul,value,Int.cast_mul,Nat.cast_mul]
  exact (div_mul_div_comm ..).symm

def FractionValue.terms (p : Polynomial) (atMonomial : ℚ → ℕ → ℚ) : FractionValue :=
  (p.map fun (q,is) => (ofRat q).mul
    ((is.map fun i => ofRat (atMonomial q i)).foldr mul ⟨1,1⟩)).foldr add ⟨0,1⟩

private theorem term_product_value (is : List ℕ) (z : ℕ → ℚ) :
    let f := (is.map fun i => FractionValue.ofRat (z i)).foldr FractionValue.mul ⟨1,1⟩
    0 < f.denominator ∧ f.value = ((is.map z).prod : ℚ) := by
  induction is with
  | nil => norm_num [FractionValue.value]
  | cons i is ih =>
    simp only [List.map_cons,List.foldr_cons,FractionValue.mul_value,List.prod_cons,Rat.cast_mul]
    exact ⟨Nat.mul_pos (z i).den_pos ih.1,by rw [FractionValue.ofRat_value,ih.2]⟩

private theorem FractionValue.terms_spec (p : Polynomial) (atMonomial : ℚ → ℕ → ℚ) :
    0 < (terms p atMonomial).denominator ∧
      (terms p atMonomial).value = ((p.map fun (q,is) => q*(is.map (atMonomial q)).prod).sum : ℚ) := by
  induction p with
  | nil => norm_num [terms,value]
  | cons t ps ih =>
    obtain ⟨q,is⟩ := t
    have h := term_product_value is (atMonomial q)
    let product := (ofRat q).mul ((is.map fun i => ofRat (atMonomial q i)).foldr mul ⟨1,1⟩)
    have hp : 0 < product.denominator := Nat.mul_pos q.den_pos h.1
    change 0 < (product.add (terms ps atMonomial)).denominator ∧ _
    refine ⟨Nat.mul_pos hp ih.1,?_⟩
    change (product.add (terms ps atMonomial)).value =
      ((q*(is.map (atMonomial q)).prod+(ps.map fun (q,is) => q*(is.map (atMonomial q)).prod).sum : ℚ) : ℝ)
    rw [add_value hp ih.1,ih.2,Rat.cast_add,Rat.cast_mul]
    dsimp [product]
    rw [mul_value,ofRat_value,h.2]

def FractionValue.nonpositive (p : Polynomial) (factors : ℚ → ℕ → ℚ) : Bool :=
  decide ((terms p factors).numerator ≤ 0)

def FractionValue.negative (p : Polynomial) (factors : ℚ → ℕ → ℚ) : Bool :=
  decide ((terms p factors).numerator < 0)

private theorem FractionValue.nonpositive_eq (p : Polynomial) (factors : ℚ → ℕ → ℚ) :
    nonpositive p factors = decide ((p.map fun (q,is) => q*(is.map (factors q)).prod).sum ≤ 0) := by
  obtain ⟨hd,hv⟩ := terms_spec p factors
  have hd' : 0 < ((terms p factors).denominator : ℝ) := by exact_mod_cast hd
  simp only [nonpositive,decide_eq_decide]
  rw [← Rat.cast_nonpos (K := ℝ),← hv,value,div_le_iff₀ hd',zero_mul,Int.cast_nonpos]

private theorem FractionValue.negative_eq (p : Polynomial) (factors : ℚ → ℕ → ℚ) :
    negative p factors = decide ((p.map fun (q,is) => q*(is.map (factors q)).prod).sum < 0) := by
  obtain ⟨hd,hv⟩ := terms_spec p factors
  have hd' : 0 < ((terms p factors).denominator : ℝ) := by exact_mod_cast hd
  simp only [negative,decide_eq_decide]
  rw [← Rat.cast_lt_zero (K := ℝ),← hv,value,div_lt_iff₀ hd',zero_mul,Int.cast_lt_zero]

def fastCutCheck (c : Cut) (factors : List Polynomial) (b : Box) : Bool :=
  match factors[c.factor]? with
  | none => false
  | some p =>
    decide (c.axis < b.length) && p.multiaffine &&
      (endpoints b.lower b.upper (p.otherAxes c.axis)).all fun w =>
        let old := if c.lower then b.lower c.axis else b.upper c.axis
        FractionValue.negative p (fun _ => update (axisValue w) c.axis old) &&
          FractionValue.nonpositive p (fun _ => update (axisValue w) c.axis c.value)

theorem fastCutCheck_eq (c : Cut) (factors : List Polynomial) (b : Box) :
    fastCutCheck c factors b = c.check factors b := by
  cases hc : c.lower <;>
    simp [fastCutCheck,Cut.check,hc,Polynomial.lowerCut,Polynomial.upperCut,Polynomial.evalRat,
      FractionValue.nonpositive_eq,FractionValue.negative_eq] <;> rfl

def fastRefineBox (factors : List Polynomial) (b : Box) : List Cut → Option Box
  | [] => some b
  | c::cs => if fastCutCheck c factors b then fastRefineBox factors (c.result b) cs else none

theorem fastRefineBox_eq (factors : List Polynomial) (b : Box) (cs : List Cut) :
    fastRefineBox factors b cs = refineBox factors b cs := by
  induction cs generalizing b with
  | nil => rfl
  | cons c cs ih => simp [fastRefineBox,refineBox,fastCutCheck_eq,ih]

def fastAcceptable (p : Polynomial) (b : ScalarBox) (e : Endpoint) (strict : Bool) (q : ℚ) : Bool :=
  let pinned := b.pin e.index q
  let select := fun k : ℚ => if 0 ≤ k then pinned.2 else pinned.1
  p.support.all (fun i => decide (0 ≤ pinned.1 i)) &&
    if strict then FractionValue.negative p select else FractionValue.nonpositive p select

theorem fastAcceptable_eq (p : Polynomial) (b : ScalarBox) (e : Endpoint) (strict : Bool) (q : ℚ) :
    fastAcceptable p b e strict q = acceptable p b e strict q := by
  simp [fastAcceptable,acceptable,polynomialMaximum,FractionValue.nonpositive_eq,FractionValue.negative_eq] <;> rfl

def fastScalarCut (p : Polynomial) (facts : List Endpoint) (e : Endpoint) : Bool :=
  let b := scalarBox facts
  let old := if e.lower then b.1 e.index else b.2 e.index
  (if e.lower then decide (e.value ≤ old) else decide (old ≤ e.value)) ||
    (p.multiaffine && fastAcceptable p b e true old && fastAcceptable p b e false e.value)

theorem fastScalarCut_eq (p : Polynomial) (facts : List Endpoint) (e : Endpoint) :
    fastScalarCut p facts e = canCut p facts e := by
  simp [fastScalarCut,canCut,fastAcceptable_eq]

end Heilbronn.Ten.OneCorner.TopTriple
