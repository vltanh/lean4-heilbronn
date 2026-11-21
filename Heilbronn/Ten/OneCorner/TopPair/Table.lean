module

public import Heilbronn.Ten.Certificate
meta import Heilbronn.Common.DataReader

/-!
# The triangular top-pair ledger

The coordinate order and 158 products are those of
`n10/hand/C1_TOP_PAIR_BOTH_SIDES.md`, Sections 2–4.
-/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.OneCorner.TopPair

open Cert Expr

private def low : ℕ → ℚ
  | 0 | 1 | 2 | 3 => 372 / 1000
  | 4 | 9 => 817 / 1000
  | 5 | 8 => 117 / 1000
  | 6 | 7 => 816 / 1000
  | _ => 0

private def high : ℕ → ℚ
  | 0 | 1 => 790 / 1000
  | 2 | 3 => 556 / 1000
  | 5 | 8 => 408 / 1000
  | _ => 1

private theorem low_lt_high (i : ℕ) : low i < high i := by
  rcases i with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | i <;> norm_num [low,high]

private def coord (i : ℕ) : Expr := k (low i) + k (high i - low i) * v i

private def unitCoordinates (x : ℕ → ℝ) (i : ℕ) : ℝ :=
  (x i - (low i : ℝ)) / ((high i : ℝ) - (low i : ℝ))

private theorem unitCoordinates_mem {x : ℕ → ℝ}
    (h : ∀ i, (low i : ℝ) ≤ x i ∧ x i ≤ (high i : ℝ)) (i : ℕ) :
    0 ≤ unitCoordinates x i ∧ unitCoordinates x i ≤ 1 := by
  have hd : (0 : ℝ) < (high i : ℝ) - (low i : ℝ) :=
    sub_pos.mpr (by exact_mod_cast low_lt_high i)
  refine ⟨div_nonneg (sub_nonneg.mpr (h i).1) hd.le, (div_le_iff₀ hd).2 ?_⟩
  linarith only [(h i).2]

@[simp] private theorem eval_coord (x : ℕ → ℝ) (i : ℕ) :
    (coord i).eval (unitCoordinates x) = x i := by
  have hd : (high i : ℝ) - (low i : ℝ) ≠ 0 :=
    sub_ne_zero.mpr (by exact_mod_cast (ne_of_gt (low_lt_high i)))
  simp only [coord, eval_plus, eval_times, eval_k, eval_v, Rat.cast_sub, unitCoordinates]
  field_simp
  ring

private def minimum : ℚ := 93 / 1000
private def O : Expr × Expr := (0, 0)
private def C : Expr × Expr := (coord 1, 0)
private def D : Expr × Expr := (1, coord 2)
private def F : Expr × Expr := (coord 3, 1)
private def H : Expr × Expr := (0, coord 0)
private def P : Expr × Expr := (coord 4, coord 5)
private def T : Expr × Expr := (coord 6, coord 7)
private def R : Expr × Expr := (coord 8, coord 9)

private def affineFactor (i : ℕ) : Expr :=
  if i % 2 = 0 then coord (i / 2) - k (low (i / 2))
  else k (high (i / 2)) - coord (i / 2)

private def triangleFactor (A B C : Expr × Expr) : Expr :=
  esarea A B C - k minimum

private def factors : List Expr :=
  (List.range 20).map affineFactor ++
    [coord 0 - coord 2, coord 1 - coord 3,
      coord 6 - coord 3 - k (3 * minimum), coord 7 - coord 2 - k (3 * minimum),
      (1 - coord 2) * (coord 6 - coord 3) - k (3 * minimum),
      (1 - coord 3) * (coord 7 - coord 2) - k (3 * minimum),
      esarea D T F - k (3 * minimum),
      triangleFactor O C P, triangleFactor O R H, triangleFactor C P D, triangleFactor P D T,
      triangleFactor T F R, triangleFactor F R H, triangleFactor O C F, triangleFactor O D H]

private def weights : List (ℤ × List ℕ) :=
  term_rows% "../../Data/OneCorner/TopPairBothSides.txt"

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem ledger_false (x : ℕ → ℝ)
    (hx : ∀ i, (low i : ℝ) ≤ x i ∧ x i ≤ (high i : ℝ))
    (h : ∀ e ∈ factors, 0 ≤ e.eval (unitCoordinates x)) : False :=
  TableCertificate.row_false factors weights (by decide +kernel)
    (unitCoordinates x) (unitCoordinates_mem hx) h

private def coordinates (h c d f : ℝ) (P T R : Point) : ℕ → ℝ
  | 0 => h
  | 1 => c
  | 2 => d
  | 3 => f
  | 4 => P.1
  | 5 => P.2
  | 6 => T.1
  | 7 => T.2
  | 8 => R.1
  | 9 => R.2
  | _ => 0

private theorem eval_affine_nonneg {x : ℕ → ℝ}
    (hx : ∀ i, (low i : ℝ) ≤ x i ∧ x i ≤ (high i : ℝ)) (i : ℕ) :
    0 ≤ (affineFactor i).eval (unitCoordinates x) := by
  unfold affineFactor
  split
  · simpa only [eval_minus, eval_coord, eval_k, sub_nonneg] using (hx (i / 2)).1
  · simpa only [eval_minus, eval_coord, eval_k, sub_nonneg] using (hx (i / 2)).2

local notation "s" => (93 / 1000 : ℝ)

/-- The fixed triangular-case box and area factors contradict the printed ledger. -/
theorem box_false {h c d f : ℝ} {P T R : Point}
    (hh : 372 / 1000 ≤ h ∧ h ≤ 790 / 1000) (hc : 372 / 1000 ≤ c ∧ c ≤ 790 / 1000)
    (hd : 372 / 1000 ≤ d ∧ d ≤ 556 / 1000) (hf : 372 / 1000 ≤ f ∧ f ≤ 556 / 1000)
    (hp : 817 / 1000 ≤ P.1 ∧ P.1 ≤ 1) (hq : 117 / 1000 ≤ P.2 ∧ P.2 ≤ 408 / 1000)
    (hu : 816 / 1000 ≤ T.1 ∧ T.1 ≤ 1) (hv : 816 / 1000 ≤ T.2 ∧ T.2 ≤ 1)
    (hr : 117 / 1000 ≤ R.1 ∧ R.1 ≤ 408 / 1000) (ht : 817 / 1000 ≤ R.2 ∧ R.2 ≤ 1)
    (hdh : d ≤ h) (hfc : f ≤ c)
    (htx : 3*s ≤ T.1-f) (hty : 3*s ≤ T.2-d)
    (htpx : 3*s ≤ (1-d)*(T.1-f)) (htpy : 3*s ≤ (1-f)*(T.2-d))
    (htop : 3*s ≤ sarea (1,d) T (f,1))
    (hOCP : s ≤ sarea (0,0) (c,0) P) (hORH : s ≤ sarea (0,0) R (0,h))
    (hCPD : s ≤ sarea (c,0) P (1,d)) (hPDT : s ≤ sarea P (1,d) T)
    (hTFR : s ≤ sarea T (f,1) R) (hFRH : s ≤ sarea (f,1) R (0,h))
    (hOCF : s ≤ sarea (0,0) (c,0) (f,1)) (hODH : s ≤ sarea (0,0) (1,d) (0,h)) :
    False := by
  let x := coordinates h c d f P T R
  have hx (i : ℕ) : (low i : ℝ) ≤ x i ∧ x i ≤ (high i : ℝ) := by
    rcases i with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | i
    · simpa [x,coordinates,low,high] using hh
    · simpa [x,coordinates,low,high] using hc
    · simpa [x,coordinates,low,high] using hd
    · simpa [x,coordinates,low,high] using hf
    · simpa [x,coordinates,low,high] using hp
    · simpa [x,coordinates,low,high] using hq
    · simpa [x,coordinates,low,high] using hu
    · simpa [x,coordinates,low,high] using hv
    · simpa [x,coordinates,low,high] using hr
    · simpa [x,coordinates,low,high] using ht
    · norm_num [x,coordinates,low,high]
  apply ledger_false x hx
  intro e he
  simp only [factors, List.mem_append] at he
  rcases he with he | he
  · obtain ⟨i, _, rfl⟩ := List.mem_map.mp he
    exact eval_affine_nonneg hx i
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl
    all_goals
      simp only [triangleFactor, O, C, D, F, H, TopPair.P, TopPair.T, TopPair.R, eval_minus, eval_times, eval_k,
        eval_zero, eval_one, eval_esarea, eval_coord, x, coordinates, minimum, Rat.cast_div, Rat.cast_mul,
        Rat.cast_ofNat, sub_nonneg]
      assumption

end Heilbronn.Ten.OneCorner.TopPair
