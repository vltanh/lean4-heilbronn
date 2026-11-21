module

public import Heilbronn.Ten.Hulls.QuadrilateralThree.Normalization

/-! Exhaustive reduction to the four sector patterns of the manuscript. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.QuadrilateralThree

/-- A sector records whether the horizontal and vertical coordinates are positive. -/
abbrev Sector := Bool × Bool

def sectorOf (P : Point) : Sector := (decide (0 < P.1), decide (0 < P.2))

def sector (p : Pattern) (i : Fin 3) : Sector :=
  (!negative p (2 + 2 * i.val), !negative p (3 + 2 * i.val))

private def rotateSector (s : Sector) : Sector := (!s.2, s.1)

private def reflectSector (s : Sector) : Sector := (!s.1, s.2)

private def sectorsMove (mirror : Bool) (turns : Fin 4) (s : Sector) : Sector :=
  (rotateSector^[turns.val]) (if mirror then reflectSector s else s)

private def pointMove (mirror : Bool) (turns : Fin 4) (P : Point) : Point :=
  (quarterTurn^[turns.val]) (if mirror then reflection P else P)

private def allPermutations (k : Fin 6) : Equiv.Perm (Fin 3) :=
  ![1, Equiv.swap 0 1, Equiv.swap 0 2, Equiv.swap 1 2,
    Equiv.swap 0 1 * Equiv.swap 1 2, Equiv.swap 1 2 * Equiv.swap 0 1] k

private def allPatterns (k : Fin 4) : Pattern := ![.same, .adjacent, .opposite, .three] k

private theorem catalogue : ∀ (s t u : Sector),
    ∃ (mirror : Bool) (turns : Fin 4) (k : Fin 6) (q : Fin 4),
      ∀ i : Fin 3, sectorsMove mirror turns (![s, t, u] (allPermutations k i)) = sector (allPatterns q) i := by
  decide +kernel

private theorem not_decide_pos_neg {r : ℝ} (h : r ≠ 0) : decide (0 < -r) = !(decide (0 < r)) := by
  rcases lt_or_gt_of_ne h with h | h
  · simp [h, not_lt_of_gt h]
  · simp [h, not_lt_of_gt h]

private theorem reflect_sign (P : Point) (hne : P.1 ≠ 0) :
    sectorOf (reflection P) = reflectSector (sectorOf P) := by
  exact Prod.ext (not_decide_pos_neg hne) rfl

private theorem rotate_sign (P : Point) (hne : P.2 ≠ 0) :
    sectorOf (quarterTurn P) = rotateSector (sectorOf P) := by
  exact Prod.ext (not_decide_pos_neg hne) rfl

private theorem iterate_sign (k : ℕ) (P : Point) (hx : P.1 ≠ 0) (hy : P.2 ≠ 0) :
    sectorOf ((quarterTurn^[k]) P) = (rotateSector^[k]) (sectorOf P) := by
  induction k generalizing P with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply,
      ih (quarterTurn P) (neg_ne_zero.mpr hy) hx, rotate_sign P hy]

private theorem move_sign (mirror : Bool) (turns : Fin 4) (P : Point)
    (hx : P.1 ≠ 0) (hy : P.2 ≠ 0) :
    sectorOf (pointMove mirror turns P) = sectorsMove mirror turns (sectorOf P) := by
  cases mirror
  · exact iterate_sign turns.val P hx hy
  · unfold pointMove sectorsMove
    simp only [ite_true]
    rw [iterate_sign turns.val (reflection P) (neg_ne_zero.mpr hx) hy, reflect_sign P hx]

private theorem exists_raw_rotation {a b : ℝ} {X : Fin 3 → Point} {t : Threshold} (h : RawPlacement a b X t) (turns : Fin 4) :
    ∃ a' b', RawPlacement a' b' ((quarterTurn^[turns.val]) ∘ X) t := by
  fin_cases turns
  · exact ⟨a, b, h⟩
  · exact ⟨_, _, h.rotate⟩
  · exact ⟨_, _, h.rotate.rotate⟩
  · exact ⟨_, _, h.rotate.rotate.rotate⟩

private theorem exists_raw_move {a b : ℝ} {X : Fin 3 → Point} {t : Threshold} (h : RawPlacement a b X t)
    (mirror : Bool) (turns : Fin 4) : ∃ a' b', RawPlacement a' b' (pointMove mirror turns ∘ X) t := by
  cases mirror
  · exact exists_raw_rotation h turns
  · exact exists_raw_rotation h.reflect turns

private theorem coord_eq (x : ℝ) (hx : x ≠ 0) :
    (if decide (0 < x) then |x| else -|x|) = x := by
  rcases lt_or_gt_of_ne hx with h | h
  · simp [not_lt_of_gt h, abs_of_neg h]
  · simp [h, abs_of_pos h]

/-- Bundle the actual magnitudes, retaining all seven physical points. -/
theorem RawPlacement.to_placement {a b : ℝ} {X : Fin 3 → Point} {t : Threshold} (h : RawPlacement a b X t)
    (p : Pattern) (hX : ∀ i, sectorOf (X i) = sector p i) :
    ∃ z, Placement p z t ∧ config p z = rawConfig a b X := by
  let magnitudes : Fin 8 → ℝ := ![a, b, |(X 0).1|, |(X 0).2|, |(X 1).1|, |(X 1).2|, |(X 2).1|, |(X 2).2|]
  let z : ℕ → ℝ := fun i => if hi : i < 8 then magnitudes ⟨i, hi⟩ else t.real
  have hcoord (i : Fin 3) :
      (if negative p (2 + 2 * i.val) then -|(X i).1| else |(X i).1|) = (X i).1 ∧
      (if negative p (3 + 2 * i.val) then -|(X i).2| else |(X i).2|) = (X i).2 := by
    have h1 := congrArg Prod.fst (hX i)
    have h2 := congrArg Prod.snd (hX i)
    change decide (0 < (X i).1) = !negative p (2 + 2 * i.val) at h1
    change decide (0 < (X i).2) = !negative p (3 + 2 * i.val) at h2
    have h₁ := coord_eq _ (h.coord_ne i).1
    have h₂ := coord_eq _ (h.coord_ne i).2
    rw [h1] at h₁
    rw [h2] at h₂
    constructor
    · cases e : negative p (2 + 2 * i.val) <;> simpa [e] using h₁
    · cases e : negative p (3 + 2 * i.val) <;> simpa [e] using h₂
  have h0 : |(X 0).1| = (X 0).1 ∧ |(X 0).2| = (X 0).2 := by
    cases p <;> exact hcoord 0
  have h1 : (if negative p 4 then -|(X 1).1| else |(X 1).1|) = (X 1).1 ∧ |(X 1).2| = (X 1).2 := by
    cases p <;> exact hcoord 1
  have h2 := hcoord 2
  have he : config p z = rawConfig a b X := by
    funext i
    fin_cases i
    · rfl
    · rfl
    · rfl
    · rfl
    · exact Prod.ext h0.1 h0.2
    · exact Prod.ext h1.1 h1.2
    · exact Prod.ext h2.1 h2.2
  refine ⟨z, ⟨he ▸ h.clearance, h.a_pos, h.a_lt_one, h.b_pos, h.b_lt_one, ?_, ?_, ?_, ?_, ?_, ?_⟩, he⟩
  · have hpos (j : Fin 8) (_hj : 2 ≤ j.val) : 0 < magnitudes j := by
      fin_cases j <;> try contradiction
      exacts [abs_pos.mpr (h.coord_ne 0).1, abs_pos.mpr (h.coord_ne 0).2,
        abs_pos.mpr (h.coord_ne 1).1, abs_pos.mpr (h.coord_ne 1).2,
        abs_pos.mpr (h.coord_ne 2).1, abs_pos.mpr (h.coord_ne 2).2]
    intro i hlow hhigh
    change 0 < (if hi : i < 8 then magnitudes ⟨i, hi⟩ else t.real)
    rw [dite_eq_left hhigh]
    exact hpos ⟨i, hhigh⟩ hlow
  · intro i hi
    exact dite_eq_right (not_lt_of_ge hi)
  · rw [he]; exact h.inside 0
  · rw [he]; exact h.inside 1
  · rw [he]; exact h.inside 2
  · rw [he]; exact h.distributed

/-- A raw placement can be moved to one of the four sector patterns. -/
theorem RawPlacement.exists_placement {a b : ℝ} {X : Fin 3 → Point} {t : Threshold} (h : RawPlacement a b X t) :
    ∃ p z, Placement p z t := by
  let S : Fin 3 → Sector := fun i => sectorOf (X i)
  have hS : S = ![S 0, S 1, S 2] := by funext i; fin_cases i <;> rfl
  obtain ⟨mirror, turns, k, q, hg⟩ := catalogue (S 0) (S 1) (S 2)
  rw [← hS] at hg
  obtain ⟨a', b', hraw⟩ := exists_raw_move h mirror turns
  let σ := allPermutations k
  have hpos (i : Fin 3) : sectorOf ((pointMove mirror turns ∘ X ∘ σ) i) = sector (allPatterns q) i := by
    change sectorOf (pointMove mirror turns (X (σ i))) = sector (allPatterns q) i
    rw [move_sign _ _ _ (h.coord_ne (σ i)).1 (h.coord_ne (σ i)).2]
    exact hg i
  obtain ⟨z, hz, -⟩ := (hraw.perm σ).to_placement (allPatterns q) hpos
  exact ⟨_, z, hz⟩

end Heilbronn.Ten.QuadrilateralThree
