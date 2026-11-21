module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.Placements

/-! The possible placements of two upper points for a fixed crossing pair. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide

open Cover SignTrace

def linePositive (u v i : Fin 7) : Bool := decide (¬ (u < i ∧ i ≤ v))

def Region.bePositive : Region → Bool
  | .right => false
  | _ => true

def Region.afPositive : Region → Bool
  | .left => true
  | _ => false

def Region.meetsLine (r : Region) (u v : Fin 7) : Bool :=
  r.labels.any (linePositive u v) && r.labels.any (fun i => !(linePositive u v i))

def compatibleOrder (x y p q : Bool) : Bool := (x == y) || (p == q) || (x == q)

def regionPairOK (u v : Fin 7) (q r : Region) : Bool :=
  !(decide (q = .right ∧ r = .right)) && q.meetsLine u v && r.meetsLine u v &&
    compatibleOrder (linePositive u v 1) (linePositive u v 4) q.bePositive r.bePositive &&
    compatibleOrder (linePositive u v 0) (linePositive u v 5) q.afPositive r.afPositive

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "V" => hull a h b c e f X
local notation "Q" => X 1
local notation "R" => X 2

theorem Crosses.line_sign {G : Fin 7 → Point} {P T : Point} {u v : Fin 7}
    (hc : Crosses G P T u v) (i : Fin 7) : OrientHolds (linePositive u v i) (sarea (G i) P T) := by
  by_cases h : u < i ∧ i ≤ v
  · rw [linePositive,decide_eq_false (not_not.mpr h)]
    exact hc.negative h
  · simpa only [linePositive,decide_eq_true h,OrientHolds,ite_true] using hc.positive h

theorem Setting.region_BE (S : Setting a h b c e f X) (p : Fin 3) {r : Region}
    (hr : r.Contains V (interiorPt X p)) :
    OrientHolds r.bePositive (sarea (V 1) (V 4) (interiorPt X p)) := by
  cases r
  · exact hr.2.1
  · have hs := hr.2.2
    rw [sarea_swap₁₂] at hs
    exact neg_pos.mp hs
  · exact S.region_chord p hr (by decide) (by decide)

theorem Setting.region_AF (S : Setting a h b c e f X) (p : Fin 3) {r : Region}
    (hr : r.Contains V (interiorPt X p)) :
    OrientHolds r.afPositive (sarea (V 0) (V 5) (interiorPt X p)) := by
  cases r
  · have hs := hr.2.2.2
    rw [sarea_swap₁₂] at hs
    exact neg_pos.mp hs
  · have hs := S.region_chord p hr (i := 5) (j := 0) (by decide) (by decide)
    rw [sarea_swap₁₂] at hs
    exact neg_pos.mp hs
  · exact hr.1

private theorem positive_on_hull {U L P : Point} {T : Set Point} (hP : P ∈ convexHull ℝ T)
    (hT : ∀ Y ∈ T, 0 < sarea U L Y) : 0 < sarea U L P := by
  have hcvx : Convex ℝ {Y : Point | 0 < sarea U L Y} := by
    intro A hA B hB x y hx hy hsum
    change 0 < sarea U L A at hA
    change 0 < sarea U L B at hB
    change 0 < sarea U L (x • A+y • B)
    have he : sarea U L (x • A+y • B) = x*sarea U L A+y*sarea U L B := by
      simp only [sarea,Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
      linear_combination ((L.1-U.1)*U.2-(L.2-U.2)*U.1)*hsum
    rw [he]
    rcases hx.eq_or_lt with h | h
    · have hy' : 0 < y := by linarith only [h,hsum]
      linarith only [mul_nonneg hx hA.le,mul_pos hy' hB]
    · exact add_pos_of_pos_of_nonneg (mul_pos h hA) (mul_nonneg hy hB.le)
  exact convexHull_min (fun _ h => hT _ h) hcvx hP

theorem Setting.region_crossed (S : Setting a h b c e f X) {u v : Fin 7} (hc : Crosses V Q R u v)
    {p : Fin 3} (hp : p = 1 ∨ p = 2) {r : Region} (hr : r.Contains V (interiorPt X p)) :
    r.meetsLine u v = true := by
  have hp' := Region.to_hull hr (S.interior_chord_ne p (by decide : (0 : Fin 7) ≠ 4))
  have hz : sarea Q R (interiorPt X p) = 0 := by
    rcases hp with rfl | rfl
    · exact sarea_self₁₃ _ _
    · exact sarea_self₂₃ _ _
  simp only [Region.meetsLine,Bool.and_eq_true,List.any_eq_true,Bool.not_eq_true']
  constructor
  · by_contra h
    have hneg := positive_on_hull (U := R) (L := Q) hp' (by
      rintro _ ⟨i,hi,rfl⟩
      have hfalse := Bool.eq_false_iff.mpr (fun ht => h ⟨i,hi,ht⟩)
      have hs := hc.line_sign i
      rw [hfalse] at hs
      change sarea (V i) Q R < 0 at hs
      rw [sarea_cycle (V i) R Q,sarea_swap₂₃]
      exact neg_pos.mpr hs)
    rw [sarea_swap₁₂,hz,neg_zero] at hneg
    exact (lt_irrefl _ hneg).elim
  · by_contra h
    have hpos := positive_on_hull (U := Q) (L := R) hp' (by
      rintro _ ⟨i,hi,rfl⟩
      have htrue : linePositive u v i = true := by
        cases htest : linePositive u v i
        · exact (h ⟨i,hi,htest⟩).elim
        · rfl
      have hs := hc.line_sign i
      rw [htrue] at hs
      rw [sarea_cycle]
      exact hs)
    exact (lt_irrefl _ (hpos.trans_eq hz)).elim

theorem compatibleOrder_sound {x y p q : Bool} {A B P T : Point}
    (hx : OrientHolds x (sarea A P T)) (hy : OrientHolds y (sarea B P T))
    (hp : OrientHolds p (sarea A B P)) (hq : OrientHolds q (sarea A B T)) :
    compatibleOrder x y p q = true := by
  have hd : sarea A B T-sarea A B P = sarea A P T-sarea B P T := by unfold sarea; ring
  cases x <;> cases y <;> cases p <;> cases q <;> simp [compatibleOrder,OrientHolds] at hx hy hp hq ⊢
  all_goals linarith only [hd,hx,hy,hp,hq]

theorem Setting.region_pair_ok (S : Setting a h b c e f X) {u v : Fin 7} (hc : Crosses V Q R u v)
    {q r : Region} (hq : q.Contains V Q) (hr : r.Contains V R) : regionPairOK u v q r = true := by
  have hN : ¬ (q = .right ∧ r = .right) := by
    rintro ⟨rfl,rfl⟩
    exact S.two_in_small_triangle (i := 1) (j := 2) (k := 4) (by decide) (by decide) (by decide)
      hq hr S.right_cap_ceilings.1
  have hQ := S.region_crossed hc (Or.inl rfl) hq
  have hR := S.region_crossed hc (Or.inr rfl) hr
  have hBE := compatibleOrder_sound (hc.line_sign 1) (hc.line_sign 4) (S.region_BE 1 hq) (S.region_BE 2 hr)
  have hAF := compatibleOrder_sound (hc.line_sign 0) (hc.line_sign 5) (S.region_AF 1 hq) (S.region_AF 2 hr)
  simp [regionPairOK,hN,hQ,hR,hBE,hAF]

end Heilbronn.Ten.SixBoundary.LowerUpperPairSide
