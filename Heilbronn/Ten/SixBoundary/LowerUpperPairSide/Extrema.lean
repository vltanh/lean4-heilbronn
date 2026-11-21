module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.Placements

/-! A vertex of the heptagon cannot be an occupant of an actual triangle. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide

open Nine.SixRadial (sarea_bary)

private theorem actual_label (t : Fin 10) :
    (∃ i, hullLabel i = t) ∨ ∃ p : Fin 3, t.val = 6+p.val := by
  revert t
  decide +kernel

private theorem edge_cyclic (i j : Fin 7) (hi : j ≠ i) (hj : j ≠ i+1) : cyclic i (i+1) j := by
  revert i j
  decide +kernel

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "V" => hull a h b c e f X
local notation "W" => cloud a h b c e f X

theorem Setting.edge_at_actual (S : Setting a h b c e f X) (i : Fin 7) (t : Fin 10) :
    0 ≤ sarea (V i) (V (i+1)) (W t) ∧
    (t ≠ hullLabel i → t ≠ hullLabel (i+1) → 0 < sarea (V i) (V (i+1)) (W t)) := by
  rcases actual_label t with ⟨j,rfl⟩ | ⟨p,hp⟩
  · change 0 ≤ sarea (V i) (V (i+1)) (V j) ∧
      (hullLabel j ≠ hullLabel i → hullLabel j ≠ hullLabel (i+1) → 0 < sarea (V i) (V (i+1)) (V j))
    by_cases hi : j = i
    · subst j
      exact ⟨by rw [sarea_self₁₃],fun hn _ => (hn rfl).elim⟩
    by_cases he : j = i+1
    · subst j
      exact ⟨by rw [sarea_self₂₃],fun _ hn => (hn rfl).elim⟩
    have hh := S.cyclic_pos (edge_cyclic i j hi he)
    exact ⟨hh.le,fun _ _ => hh⟩
  · have he : W t = interiorPt X p := by
      have ht : t = ⟨6+p.val,by omega⟩ := Fin.ext hp
      rw [ht]
      fin_cases p <;> rfl
    rw [he]
    have hi : 0 < sarea (V i) (V (i+1)) (interiorPt X p) := by
      simpa only [interiorPt,finRotate_apply] using S.interior_in_hull p i
    exact ⟨hi.le,fun _ _ => hi⟩

theorem Setting.vertex_not_in_triangle (S : Setting a h b c e f X) (i : Fin 7) (p q r : Fin 10)
    (hp : p ≠ hullLabel i) (hq : q ≠ hullLabel i) (hpq : p ≠ q) :
    ¬ InTriangle (V i) (W p) (W q) (W r) := by
  intro hI
  let a₀ := sarea (V i) (V (i+1)) (W p)
  let b₀ := sarea (V i) (V (i+1)) (W q)
  let c₀ := sarea (V i) (V (i+1)) (W r)
  have la := S.edge_at_actual i p
  have lb := S.edge_at_actual i q
  have lc := S.edge_at_actual i r
  have ha : 0 ≤ a₀ := la.1
  have hb : 0 ≤ b₀ := lb.1
  have hc : 0 ≤ c₀ := lc.1
  have he := sarea_bary (V i) (V (i+1)) (W p) (W q) (W r) (V i)
  rw [sarea_self₁₃,zero_mul] at he
  change 0 = a₀*sarea (W q) (W r) (V i)+b₀*sarea (W r) (W p) (V i)+c₀*sarea (W p) (W q) (V i) at he
  by_cases hn : p = hullLabel (i+1)
  · have hq' : q ≠ hullLabel (i+1) := fun hr => hpq (hn.trans hr.symm)
    exact (lt_irrefl _ ((add_pos_of_pos_of_nonneg
      (add_pos_of_nonneg_of_pos (mul_nonneg ha hI.2.1.le) (mul_pos (lb.2 hq hq') hI.2.2))
      (mul_nonneg hc hI.1.le)).trans_eq he.symm)).elim
  · have h := add_pos_of_pos_of_nonneg
      (add_pos_of_pos_of_nonneg (mul_pos (la.2 hp hn) hI.2.1) (mul_nonneg hb hI.2.2.le))
      (mul_nonneg hc hI.1.le)
    exact (lt_irrefl _ (h.trans_eq he.symm)).elim

theorem negative_of_outside_triangle {P A B C : Point}
    (hout : ¬ InTriangle P A B C) (ha : 0 < sarea A B P) (hb : 0 < sarea B C P)
    (hne : sarea C A P ≠ 0) : sarea C A P < 0 := by
  apply lt_of_le_of_ne _ hne
  exact le_of_not_gt (fun hc => hout ⟨ha,hb,hc⟩)

end Heilbronn.Ten.SixBoundary.LowerUpperPairSide
