module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.RegionCapacity

/-! The three-point region catalogue including the retained lower point. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide

open Cover SignTrace
open EightBoundary (positive_of_hull)

def lowerLabels : List (Fin 7) := [6,0,1,2]

def lowerLineFacts (u v : Fin 7) (xs : List (Fin 7)) : List SFact :=
  if xs.all (linePositive u v) then [Bracket.fact (6,7,8) true]
  else if xs.all (fun i => !(linePositive u v i)) then [Bracket.fact (6,7,8) false]
  else []

def jointCapacity (p q r : Region) : Bool :=
  decide (¬ (p = .right ∧ (q = .right ∨ r = .right)) ∧
          ¬ (p = .central ∧ q = .central ∧ r = .central) ∧
          ¬ (p = .left ∧ q = .left ∧ r = .left))

def jointFacts (u v : Fin 7) (p q r : Region) : List SFact :=
  p.chordFacts 0 ++ q.chordFacts 1 ++ r.chordFacts 2 ++
  lowerLineFacts u v p.labels ++ lowerLineFacts u v lowerLabels

def jointRows (u v : Fin 7) : List (List SFact) :=
  let regions : List Region := [.central,.right,.left]
  regions.flatMap fun p => regions.flatMap fun q => regions.filterMap fun r =>
    if jointCapacity p q r && regionPairOK u v q r &&
      (lowerLineFacts u v lowerLabels).all (compatibleFact (lowerLineFacts u v p.labels)) then
      some (jointFacts u v p q r)
    else none

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "V" => hull a h b c e f X
local notation "W" => pointAt a h b c e f X
local notation "P" => X 0
local notation "Q" => X 1
local notation "R" => X 2

theorem Setting.lower_polygon (S : Setting a h b c e f X) :
    P ∈ convexHull ℝ {Y | ∃ j ∈ lowerLabels, Y = V j} := by
  rcases S.lower_split with hs | hs
  · apply convexHull_mono _ (mem_convexHull_of_inTriangle hs)
    intro Y hY
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hY
    rcases hY with rfl | rfl | rfl
    · exact ⟨0,by decide,rfl⟩
    · exact ⟨1,by decide,rfl⟩
    · exact ⟨2,by decide,rfl⟩
  · apply convexHull_mono _ (mem_convexHull_of_inTriangle hs)
    intro Y hY
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hY
    rcases hY with rfl | rfl | rfl
    · exact ⟨0,by decide,rfl⟩
    · exact ⟨2,by decide,rfl⟩
    · exact ⟨6,by decide,rfl⟩

theorem Setting.lower_line_facts (S : Setting a h b c e f X) {u v : Fin 7} (hc : Crosses V Q R u v)
    {xs : List (Fin 7)} (hP : P ∈ convexHull ℝ {Y | ∃ j ∈ xs, Y = V j}) :
    AllHold (SFact.Holds W) (lowerLineFacts u v xs) := by
  have hne : sarea Q R P ≠ 0 := S.area_ne 7 8 6 (by decide) (by decide) (by decide)
  have hcycle (Y : Point) : sarea Q R Y = sarea Y Q R := by unfold sarea; ring
  intro f hf
  unfold lowerLineFacts at hf
  split at hf
  · rename_i ht
    obtain rfl := List.mem_singleton.mp hf
    apply Bracket.fact_intro
    change 0 < sarea P Q R
    rw [← hcycle]
    apply positive_of_hull hP _ hne
    rintro Y ⟨j,hj,rfl⟩
    have hl := hc.line_sign j
    rw [List.all_eq_true.mp ht j hj] at hl
    rw [hcycle]
    exact (show 0 < sarea (V j) Q R from hl).le
  · split at hf
    · rename_i ht
      obtain rfl := List.mem_singleton.mp hf
      apply Bracket.fact_intro
      change sarea P Q R < 0
      rw [← hcycle,← neg_pos,← sarea_swap₁₂ Q R P]
      refine positive_of_hull hP ?_ ?_
      · rintro Y ⟨j,hj,rfl⟩
        have hb : linePositive u v j = false := by
          have hb := List.all_eq_true.mp ht j hj
          cases he : linePositive u v j <;> simp_all
        have hl := hc.line_sign j
        rw [hb] at hl
        rw [sarea_swap₁₂,hcycle,neg_nonneg]
        exact (show sarea (V j) Q R < 0 from hl).le
      · rw [sarea_swap₁₂,neg_ne_zero]
        exact hne
    · exact (List.not_mem_nil hf).elim

theorem compatible_sound {U : ℕ → Point} {tb : List SFact} {f : SFact}
    (hs : AllHold (SFact.Holds U) tb) (hf : SFact.Holds U f) : compatibleFact tb f = true := by
  obtain ⟨b,d⟩ := f
  cases h : lookup tb b with
  | none => simp [compatibleFact,h]
  | some t =>
    have ht := lookup_sound hs h
    cases d <;> cases t <;> simp [compatibleFact,h] <;>
      simp only [SFact.Holds,OrientHolds,ite_true,ite_false,Bool.false_eq_true] at hf ht
    all_goals linarith only [hf,ht]

theorem Setting.exists_joint_row (S : Setting a h b c e f X) {u v : Fin 7} (hc : Crosses V Q R u v)
    {tb : List SFact} (hs : AllHold (SFact.Holds W) tb) :
    ∃ row ∈ compatibleRows tb (jointRows u v), AllHold (SFact.Holds W) row := by
  obtain ⟨p,hp⟩ := S.region_placement 0
  obtain ⟨q,hq⟩ := S.region_placement 1
  obtain ⟨r,hr⟩ := S.region_placement 2
  have hpair := S.region_pair_ok hc hq hr
  have hcap : jointCapacity p q r = true := by
    unfold jointCapacity
    apply decide_eq_true
    refine ⟨?_,?_,?_⟩
    · rintro ⟨he,he'⟩
      subst p
      rcases he' with rfl | rfl
      · exact S.not_two_right_region (by decide : (0:Fin 3) ≠ 1) hp hq
      · exact S.not_two_right_region (by decide : (0:Fin 3) ≠ 2) hp hr
    · rintro ⟨rfl,rfl,rfl⟩
      exact S.not_three_central_region hp hq hr
    · rintro ⟨rfl,rfl,rfl⟩
      exact S.not_three_left_region hp hq hr
  have hP := Region.to_hull hp (S.interior_chord_ne 0 (by decide : (0:Fin 7) ≠ 4))
  have hlineP := S.lower_line_facts hc hP
  have hlineL := S.lower_line_facts hc S.lower_polygon
  have hj : (lowerLineFacts u v lowerLabels).all (compatibleFact (lowerLineFacts u v p.labels)) = true :=
    List.all_eq_true.mpr (fun t ht => compatible_sound hlineP (hlineL t ht))
  let row := jointFacts u v p q r
  have hp' : p ∈ ([.central,.right,.left] : List Region) := by cases p <;> decide
  have hq' : q ∈ ([.central,.right,.left] : List Region) := by cases q <;> decide
  have hr' : r ∈ ([.central,.right,.left] : List Region) := by cases r <;> decide
  have hrow : row ∈ jointRows u v := List.mem_flatMap.mpr ⟨p,hp',
    List.mem_flatMap.mpr ⟨q,hq',List.mem_filterMap.mpr ⟨r,hr',by simp [row,hcap,hpair,hj]⟩⟩⟩
  have hall : AllHold (SFact.Holds W) row := by
    have h := (((S.region_facts 0 hp).append (S.region_facts 1 hq)).append (S.region_facts 2 hr))
      |>.append hlineP |>.append hlineL
    simpa only [row,jointFacts,List.append_assoc] using h
  refine ⟨row,List.mem_filter.mpr ⟨hrow,?_⟩,hall⟩
  exact List.all_eq_true.mpr (fun t ht => compatible_sound hs (hall t ht))

theorem Setting.joint_deduction (S : Setting a h b c e f X) {u v : Fin 7} (hc : Crosses V Q R u v)
    {tb : List SFact} (hs : AllHold (SFact.Holds W) tb) (f : SFact)
    (hf : (compatibleRows tb (jointRows u v)).all (·.contains f) = true) : SFact.Holds W f := by
  obtain ⟨row,hr,h⟩ := S.exists_joint_row hc hs
  exact h f (List.contains_iff_mem.mp (List.all_eq_true.mp hf row hr))

end Heilbronn.Ten.SixBoundary.LowerUpperPairSide
