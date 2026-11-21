module

public import Heilbronn.Ten.Certificate
public import Mathlib.Logic.Function.Basic

/-!
# Endpoint certificates for multiaffine coordinate bounds

A polynomial is recorded as rational monomials with explicit coordinate
indices. Each monomial uses every coordinate at most once. The bounds
are obtained by evaluating only the endpoints of coordinates appearing
in the polynomial.
-/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.IntervalCertificate

open Function

abbrev Polynomial := List (ℚ × List ℕ)

def Polynomial.support (p : Polynomial) : List ℕ := (p.flatMap Prod.snd).eraseDups

def Polynomial.eval (p : Polynomial) (x : ℕ → ℝ) : ℝ :=
  (p.map fun t => (t.1 : ℝ) * (t.2.map x).prod).sum

def Polynomial.evalRat (p : Polynomial) (x : ℕ → ℚ) : ℚ :=
  (p.map fun t => t.1 * (t.2.map x).prod).sum

def Polynomial.multiaffine (p : Polynomial) : Bool :=
  p.all fun t => decide t.2.Nodup

private theorem monomial_cast (xs : List ℕ) (x : ℕ → ℚ) :
    (↑((xs.map x).prod) : ℝ) = (xs.map fun i => (x i : ℝ)).prod := by
  induction xs with
  | nil => simp
  | cons i xs ih => simp only [List.map_cons,List.prod_cons,Rat.cast_mul,ih]

theorem Polynomial.evalRat_cast (p : Polynomial) (x : ℕ → ℚ) :
    (p.evalRat x : ℝ) = p.eval (fun i => (x i : ℝ)) := by
  induction p with
  | nil => simp [Polynomial.evalRat,Polynomial.eval]
  | cons t p ih =>
    simpa only [Polynomial.evalRat,Polynomial.eval,List.map_cons,List.sum_cons,
      Rat.cast_add,Rat.cast_mul,monomial_cast] using congrArg
        (fun v : ℝ => (t.1 : ℝ) * ((t.2.map fun i => (x i : ℝ)).prod) + v) ih

theorem Polynomial.eval_congr (p : Polynomial) {x y : ℕ → ℝ}
    (h : ∀ i ∈ p.support, x i = y i) : p.eval x = p.eval y := by
  unfold Polynomial.eval
  congr 1
  apply List.map_congr_left
  intro term hterm
  congr 2
  apply List.map_congr_left
  intro i hi
  apply h
  simp only [Polynomial.support,List.mem_eraseDups]
  exact List.mem_flatMap.mpr ⟨term,hterm,hi⟩

private theorem monomial_irrelevant (xs : List ℕ) (x : ℕ → ℝ) (i : ℕ)
    (hi : i ∉ xs) (t : ℝ) : (xs.map (update x i t)).prod = (xs.map x).prod := by
  congr 1
  apply List.map_congr_left
  intro j hj
  have hji : j ≠ i := by
    intro he
    subst j
    exact hi hj
  exact update_of_ne hji _ _

private theorem monomial_affine (xs : List ℕ) (hn : xs.Nodup) (x : ℕ → ℝ) (i : ℕ) (t : ℝ) :
    (xs.map (update x i t)).prod =
      ((xs.map (update x i 1)).prod - (xs.map (update x i 0)).prod)*t +
        (xs.map (update x i 0)).prod := by
  induction xs with
  | nil => simp
  | cons j xs ih =>
    rw [List.nodup_cons] at hn
    by_cases h : j = i
    · subst j
      simp only [List.map_cons,List.prod_cons,update_self,monomial_irrelevant xs x i hn.1]
      ring
    · simp only [List.map_cons,List.prod_cons,update_of_ne h,ih hn.2]
      ring

/-- The values at zero and one give the affine line in the selected coordinate. -/
theorem Polynomial.affine (p : Polynomial) (hp : p.multiaffine = true)
    (x : ℕ → ℝ) (i : ℕ) (t : ℝ) :
    p.eval (update x i t) = (p.eval (update x i 1) - p.eval (update x i 0))*t +
      p.eval (update x i 0) := by
  simp only [Polynomial.multiaffine,List.all_eq_true,decide_eq_true_eq] at hp
  induction p with
  | nil => simp [Polynomial.eval]
  | cons term p ih =>
    rw [List.forall_mem_cons] at hp
    have hh := monomial_affine term.2 hp.1 x i t
    have he := ih hp.2
    simp only [Polynomial.eval,List.map_cons,List.sum_cons]
    rw [hh]
    simp only [Polynomial.eval] at he
    linear_combination he

/-- The two endpoint assignments for each listed coordinate. -/
def endpoints (lo hi : ℕ → ℚ) : List ℕ → List (List (ℕ × ℚ))
  | [] => [[]]
  | i :: rest =>
    ((endpoints lo hi rest).map ((i,lo i) :: ·)) ++
      ((endpoints lo hi rest).map ((i,hi i) :: ·))

def fill {α : Type} (cast : ℚ → α) (x : ℕ → α) : List (ℕ × ℚ) → ℕ → α
  | [] => x
  | (i,t) :: rest => fill cast (update x i (cast t)) rest

theorem endpoint_indices {lo hi : ℕ → ℚ} {xs : List ℕ} {choice : List (ℕ × ℚ)}
    (h : choice ∈ endpoints lo hi xs) : choice.map Prod.fst = xs := by
  induction xs generalizing choice with
  | nil => simpa [endpoints] using h
  | cons i xs ih =>
    rcases List.mem_append.mp h with h | h <;>
      obtain ⟨tail,ht,rfl⟩ := List.mem_map.mp h <;>
      simp only [List.map_cons] <;> rw [ih ht]

theorem fill_agree {α : Type} (cast : ℚ → α) (choice : List (ℕ × ℚ))
    (x y : ℕ → α) (i : ℕ) (h : x i = y i ∨ i ∈ choice.map Prod.fst) :
    fill cast x choice i = fill cast y choice i := by
  induction choice generalizing x y with
  | nil => simpa [fill] using h
  | cons t rest ih =>
    obtain ⟨j,r⟩ := t
    apply ih
    by_cases hj : i = j
    · subst j
      exact Or.inl (by simp)
    · simp only [List.map_cons,List.mem_cons,hj,false_or] at h
      simpa only [update_of_ne hj] using h

theorem fill_unchanged {α : Type} (cast : ℚ → α) (choice : List (ℕ × ℚ))
    (x : ℕ → α) (i : ℕ) (h : i ∉ choice.map Prod.fst) :
    fill cast x choice i = x i := by
  induction choice generalizing x with
  | nil => rfl
  | cons t rest ih =>
    obtain ⟨j,r⟩ := t
    simp only [List.map_cons,List.mem_cons,not_or] at h
    simp only [fill,ih _ h.2,update_of_ne h.1]

theorem fill_cast (choice : List (ℕ × ℚ)) (x : ℕ → ℚ) :
    fill (fun t : ℚ => (t : ℝ)) (fun i => (x i : ℝ)) choice =
      fun i => (↑(fill (α := ℚ) id x choice i) : ℝ) := by
  induction choice generalizing x with
  | nil => rfl
  | cons t rest ih =>
    obtain ⟨j,r⟩ := t
    have he : update (fun i => (x i : ℝ)) j (r : ℝ) =
        fun i => (update x j r i : ℝ) := by
      funext i
      by_cases h : i = j
      · subst i
        simp
      · simp only [update_of_ne h]
    simp only [fill,id_eq,he,ih]

/-- One endpoint assignment dominates the value at any point of the box. -/
theorem Polynomial.exists_endpoint_ge (p : Polynomial) (hp : p.multiaffine = true)
    (lo hi : ℕ → ℚ) (xs : List ℕ) (x : ℕ → ℝ)
    (hx : ∀ i ∈ xs, (lo i : ℝ) ≤ x i ∧ x i ≤ (hi i : ℝ)) :
    ∃ choice ∈ endpoints lo hi xs,
      p.eval x ≤ p.eval (fill (fun t : ℚ => (t : ℝ)) x choice) := by
  induction xs generalizing x with
  | nil => exact ⟨[],by simp [endpoints],le_rfl⟩
  | cons i xs ih =>
    have hi₀ := hx i (List.mem_cons_self)
    let k := p.eval (update x i 1) - p.eval (update x i 0)
    let b := p.eval (update x i 0)
    have he : p.eval x = k*x i+b := by
      have h₀ := p.affine hp x i (x i)
      rwa [update_eq_self] at h₀
    have move (r : ℚ) (hr : (lo i : ℝ) ≤ r ∧ (r : ℝ) ≤ hi i) (hm : k*x i ≤ k*r)
        (hm' : r = lo i ∨ r = hi i) :
        ∃ choice ∈ endpoints lo hi (i::xs), p.eval x ≤ p.eval (fill (fun t : ℚ => (t : ℝ)) x choice) := by
      let x' := update x i (r : ℝ)
      have hbox (j : ℕ) (hj : j ∈ xs) : (lo j : ℝ) ≤ x' j ∧ x' j ≤ (hi j : ℝ) := by
        by_cases h : j = i
        · subst j
          simpa only [x',update_self] using hr
        · simpa only [x',update_of_ne h] using hx j (List.mem_cons_of_mem _ hj)
      obtain ⟨choice,hc,hle⟩ := ih x' hbox
      have hstep : p.eval x ≤ p.eval x' := by
        rw [he,p.affine hp x i (r : ℝ)]
        exact add_le_add hm (le_refl b)
      refine ⟨(i,r)::choice,?_,hstep.trans hle⟩
      rcases hm' with rfl | rfl
      · exact List.mem_append_left _ (List.mem_map.mpr ⟨choice,hc,rfl⟩)
      · exact List.mem_append_right _ (List.mem_map.mpr ⟨choice,hc,rfl⟩)
    rcases le_total k 0 with hk | hk
    · exact move (lo i) ⟨le_rfl,hi₀.1.trans hi₀.2⟩
        (mul_le_mul_of_nonpos_left hi₀.1 hk) (Or.inl rfl)
    · exact move (hi i) ⟨hi₀.1.trans hi₀.2,le_rfl⟩
        (mul_le_mul_of_nonneg_left hi₀.2 hk) (Or.inr rfl)

def Polynomial.cornerValue (p : Polynomial) (choice : List (ℕ × ℚ)) : ℚ :=
  p.evalRat (fill id (fun _ => 0) choice)

theorem Polynomial.exists_cornerValue_ge (p : Polynomial) (hp : p.multiaffine = true)
    (lo hi : ℕ → ℚ) (x : ℕ → ℝ)
    (hx : ∀ i ∈ p.support, (lo i : ℝ) ≤ x i ∧ x i ≤ hi i) :
    ∃ choice ∈ endpoints lo hi p.support, p.eval x ≤ (p.cornerValue choice : ℝ) := by
  obtain ⟨choice,hc,hl⟩ := p.exists_endpoint_ge hp lo hi p.support x hx
  refine ⟨choice,hc,hl.trans_eq ?_⟩
  have hfill := p.eval_congr (x := fill (fun u : ℚ => (u : ℝ)) x choice)
    (y := fill (fun u : ℚ => (u : ℝ)) (fun _ => 0) choice) (fun i hi =>
      fill_agree _ choice x (fun _ => 0) i (Or.inr ((endpoint_indices hc).symm ▸ hi)))
  rw [hfill,Polynomial.cornerValue,p.evalRat_cast]
  simpa only [Rat.cast_zero] using congrArg p.eval (fill_cast choice (fun _ => 0))

/-- Strict negativity at all corners excludes a nonnegative value anywhere in the box. -/
theorem Polynomial.false_of_corners (p : Polynomial) (hp : p.multiaffine = true)
    (lo hi : ℕ → ℚ) (x : ℕ → ℝ)
    (hx : ∀ i ∈ p.support, (lo i : ℝ) ≤ x i ∧ x i ≤ hi i)
    (h : 0 ≤ p.eval x)
    (hc : (endpoints lo hi p.support).all (fun w => decide (p.cornerValue w < 0)) = true) : False := by
  obtain ⟨w,hw,hu⟩ := p.exists_cornerValue_ge hp lo hi x hx
  simp only [List.all_eq_true,decide_eq_true_eq] at hc
  exact (not_lt_of_ge (h.trans hu)) (by exact_mod_cast hc w hw)

/-- A rational upper bound at all corners holds throughout the box. -/
theorem Polynomial.le_of_corners (p : Polynomial) (hp : p.multiaffine = true)
    (lo hi : ℕ → ℚ) (x : ℕ → ℝ) (cap : ℚ)
    (hx : ∀ i ∈ p.support, (lo i : ℝ) ≤ x i ∧ x i ≤ hi i)
    (hc : (endpoints lo hi p.support).all (fun w => decide (p.cornerValue w ≤ cap)) = true) :
    p.eval x ≤ (cap : ℝ) := by
  obtain ⟨w,hw,hu⟩ := p.exists_cornerValue_ge hp lo hi x hx
  simp only [List.all_eq_true,decide_eq_true_eq] at hc
  exact hu.trans (by exact_mod_cast hc w hw)

def Polynomial.otherAxes (p : Polynomial) (i : ℕ) : List ℕ :=
  p.support.filter (· != i)

def axisValue (choice : List (ℕ × ℚ)) : ℕ → ℚ := fill id (fun _ => 0) choice

theorem Polynomial.exists_endpoint_line (p : Polynomial) (hp : p.multiaffine = true)
    (lo hi : ℕ → ℚ) (j : ℕ) (x : ℕ → ℝ)
    (hx : ∀ i ∈ p.support, (lo i : ℝ) ≤ x i ∧ x i ≤ hi i) :
    ∃ choice ∈ endpoints lo hi (p.otherAxes j),
      p.eval x ≤ p.eval (update (fun i => (axisValue choice i : ℝ)) j (x j)) := by
  have h' (i : ℕ) (hi' : i ∈ p.otherAxes j) : (lo i : ℝ) ≤ x i ∧ x i ≤ hi i :=
    hx i (List.mem_filter.mp hi').1
  obtain ⟨choice,hc,hl⟩ := p.exists_endpoint_ge hp lo hi (p.otherAxes j) x h'
  refine ⟨choice,hc,hl.trans_eq ?_⟩
  apply p.eval_congr
  intro i hi
  by_cases hh : i = j
  · subst i
    rw [update_self]
    apply fill_unchanged
    rw [endpoint_indices hc]
    simp [Polynomial.otherAxes]
  · rw [update_of_ne hh]
    unfold axisValue
    rw [← show fill (fun t : ℚ => (t : ℝ)) (fun _ => 0) choice i =
      ((fill id (fun _ => (0 : ℚ)) choice i : ℚ) : ℝ) from
      by simpa only [Rat.cast_zero] using congrFun (fill_cast choice (fun _ => 0)) i]
    apply fill_agree
    right
    rw [endpoint_indices hc]
    simp [Polynomial.otherAxes,hi,hh]

private theorem eval_axisValue_cast (p : Polynomial) (w : List (ℕ × ℚ)) (j : ℕ) (t : ℚ) :
    (p.evalRat (update (axisValue w) j t) : ℝ) =
      p.eval (update (fun i => (axisValue w i : ℝ)) j (t : ℝ)) := by
  rw [p.evalRat_cast]
  congr 1
  funext i
  by_cases h : i = j
  · subst i
    simp
  · simp [update_of_ne h]

/-- Check one lower-endpoint update using the old endpoint and the new cut. -/
def Polynomial.lowerCut (p : Polynomial) (lo hi : ℕ → ℚ) (j : ℕ) (cut : ℚ) : Bool :=
  (endpoints lo hi (p.otherAxes j)).all fun w =>
    decide (p.evalRat (update (axisValue w) j (lo j)) < 0) &&
      decide (p.evalRat (update (axisValue w) j cut) ≤ 0)

/-- Check one upper-endpoint update using the old endpoint and the new cut. -/
def Polynomial.upperCut (p : Polynomial) (lo hi : ℕ → ℚ) (j : ℕ) (cut : ℚ) : Bool :=
  (endpoints lo hi (p.otherAxes j)).all fun w =>
    decide (p.evalRat (update (axisValue w) j (hi j)) < 0) &&
      decide (p.evalRat (update (axisValue w) j cut) ≤ 0)

theorem Polynomial.lowerCut_sound (p : Polynomial) (hp : p.multiaffine = true)
    (lo hi : ℕ → ℚ) (j : ℕ) (cut : ℚ) (x : ℕ → ℝ)
    (hx : ∀ i ∈ p.support, (lo i : ℝ) ≤ x i ∧ x i ≤ hi i) (hj : (lo j : ℝ) ≤ x j)
    (hc : p.lowerCut lo hi j cut = true) (h : 0 ≤ p.eval x) : (cut : ℝ) ≤ x j := by
  simp only [Polynomial.lowerCut,List.all_eq_true,Bool.and_eq_true,decide_eq_true_eq] at hc
  obtain ⟨w,hw,hl⟩ := p.exists_endpoint_line hp lo hi j x hx
  obtain ⟨he,hc⟩ := hc w hw
  let y (i : ℕ) := (axisValue w i : ℝ)
  have he' : p.eval (update y j (lo j : ℝ)) < 0 := by
    rw [← eval_axisValue_cast]
    exact_mod_cast he
  have hc' : p.eval (update y j (cut : ℝ)) ≤ 0 := by
    rw [← eval_axisValue_cast]
    exact_mod_cast hc
  have h₀ : 0 ≤ p.eval (update y j (x j)) := h.trans hl
  rw [p.affine hp] at he' hc' h₀
  by_contra! hn
  let d := p.eval (update y j 1)-p.eval (update y j 0)
  rcases le_or_gt d 0 with hd | hd
  · linarith only [he',h₀,mul_le_mul_of_nonpos_left hj hd]
  · linarith only [hc',h₀,mul_lt_mul_of_pos_left hn hd]

theorem Polynomial.upperCut_sound (p : Polynomial) (hp : p.multiaffine = true)
    (lo hi : ℕ → ℚ) (j : ℕ) (cut : ℚ) (x : ℕ → ℝ)
    (hx : ∀ i ∈ p.support, (lo i : ℝ) ≤ x i ∧ x i ≤ hi i) (hj : x j ≤ (hi j : ℝ))
    (hc : p.upperCut lo hi j cut = true) (h : 0 ≤ p.eval x) : x j ≤ (cut : ℝ) := by
  simp only [Polynomial.upperCut,List.all_eq_true,Bool.and_eq_true,decide_eq_true_eq] at hc
  obtain ⟨w,hw,hl⟩ := p.exists_endpoint_line hp lo hi j x hx
  obtain ⟨he,hc⟩ := hc w hw
  let y (i : ℕ) := (axisValue w i : ℝ)
  have he' : p.eval (update y j (hi j : ℝ)) < 0 := by
    rw [← eval_axisValue_cast]
    exact_mod_cast he
  have hc' : p.eval (update y j (cut : ℝ)) ≤ 0 := by
    rw [← eval_axisValue_cast]
    exact_mod_cast hc
  have h₀ : 0 ≤ p.eval (update y j (x j)) := h.trans hl
  rw [p.affine hp] at he' hc' h₀
  by_contra! hn
  let d := p.eval (update y j 1)-p.eval (update y j 0)
  rcases le_or_gt 0 d with hd | hd
  · linarith only [he',h₀,mul_le_mul_of_nonneg_left hj hd]
  · linarith only [hc',h₀,mul_lt_mul_of_neg_left hn hd]

/-- All coordinates outside the list have the fixed interval `[0,0]`. -/
abbrev Box := List (ℚ × ℚ)

def Box.lower (b : Box) (i : ℕ) : ℚ := (b.getD i (0,0)).1

def Box.upper (b : Box) (i : ℕ) : ℚ := (b.getD i (0,0)).2

def Box.Holds (b : Box) (x : ℕ → ℝ) : Prop :=
  ∀ i, (b.lower i : ℝ) ≤ x i ∧ x i ≤ b.upper i

/-- Index of the known nonnegative factor, coordinate, side, and new endpoint. -/
structure Cut where
  factor : ℕ
  axis : ℕ
  lower : Bool
  value : ℚ

def Cut.result (c : Cut) (b : Box) : Box :=
  b.set c.axis (if c.lower then (c.value,b.upper c.axis) else (b.lower c.axis,c.value))

def Cut.check (c : Cut) (factors : List Polynomial) (b : Box) : Bool :=
  match factors[c.factor]? with
  | none => false
  | some p => decide (c.axis < b.length) && p.multiaffine &&
      if c.lower then p.lowerCut b.lower b.upper c.axis c.value
      else p.upperCut b.lower b.upper c.axis c.value

theorem Cut.sound {c : Cut} {factors : List Polynomial} {b : Box} {x : ℕ → ℝ}
    (h : b.Holds x) (hf : ∀ p ∈ factors, 0 ≤ p.eval x) (hc : c.check factors b = true) :
    (c.result b).Holds x := by
  cases he : factors[c.factor]? with
  | none => simp [Cut.check,he] at hc
  | some p =>
    simp only [Cut.check,he,Bool.and_eq_true,decide_eq_true_eq] at hc
    have hp := hf p (List.mem_of_getElem? he)
    intro i
    by_cases hi : i = c.axis
    · subst i
      have hb := h c.axis
      cases hl : c.lower
      · have hh := p.upperCut_sound hc.1.2 b.lower b.upper c.axis c.value x
          (fun i _ => h i) hb.2 (by simpa only [hl,Bool.false_eq_true,ite_false] using hc.2) hp
        simpa only [Cut.result,Box.lower,Box.upper,List.getD_eq_getElem?_getD,
          List.getElem?_set_self hc.1.1,hl,Bool.false_eq_true,ite_false,Option.getD_some]
          using And.intro hb.1 hh
      · have hh := p.lowerCut_sound hc.1.2 b.lower b.upper c.axis c.value x
          (fun i _ => h i) hb.1 (by simpa only [hl,ite_true] using hc.2) hp
        simpa only [Cut.result,Box.lower,Box.upper,List.getD_eq_getElem?_getD,
          List.getElem?_set_self hc.1.1,hl,ite_true,Option.getD_some]
          using And.intro hh hb.2
    · simpa only [Cut.result,Box.lower,Box.upper,List.getD_eq_getElem?_getD,
        List.getElem?_set_ne (Ne.symm hi)] using h i

/-- Replay a group of endpoint refinements, checking the current box at each step. -/
def refineBox (factors : List Polynomial) (b : Box) : List Cut → Option Box
  | [] => some b
  | c :: cs => if c.check factors b then refineBox factors (c.result b) cs else none

theorem refineBox_sound {factors : List Polynomial} {b final : Box} {x : ℕ → ℝ} {cs : List Cut}
    (h : b.Holds x) (hf : ∀ p ∈ factors, 0 ≤ p.eval x)
    (hc : refineBox factors b cs = some final) : final.Holds x := by
  induction cs generalizing b with
  | nil =>
    have he : b = final := by simpa [refineBox] using hc
    rwa [← he]
  | cons c cs ih =>
    simp only [refineBox] at hc
    split_ifs at hc with hcheck
    exact ih (Cut.sound h hf hcheck) hc

end Heilbronn.Ten.IntervalCertificate
