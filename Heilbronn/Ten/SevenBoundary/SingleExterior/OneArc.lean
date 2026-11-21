module

public import Heilbronn.Ten.SevenBoundary.SingleExterior.EarBounds
public import Heilbronn.Common.TwoInteriorPoints

/-! Exclusion of each of the eight one-vertex arcs. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SevenBoundary.SingleExterior

open SameUpperCap (capHull)
open Nine.RadialCatalogue (InPolygon)
open EightBoundary (lineWord lineWord_true lineWord_false)

section
variable {a h b c d e f : ℝ} {G O P : Point}
local notation "V" => capHull a h b c d e f G
local notation "Q" => sevenConfig a h b c d e f G O P
local notation "s" => (93 / 1000 : ℝ)

private theorem ear_pos (S : Setting a h b c d e f G O P) (i : Fin 8) :
    0 < sarea (V (i-1)) (V i) (V (i+1)) := by
  have h := S.hull_convex
  fin_cases i
  · change 0 < sarea (V 7) (V 0) (V 1)
    rw [sarea_cycle (V 1) (V 7) (V 0),sarea_cycle (V 0) (V 1) (V 7)]
    exact h 0 1 7 (by decide) (by decide)
  · exact h 0 1 2 (by decide) (by decide)
  · exact h 1 2 3 (by decide) (by decide)
  · exact h 2 3 4 (by decide) (by decide)
  · exact h 3 4 5 (by decide) (by decide)
  · exact h 4 5 6 (by decide) (by decide)
  · exact h 5 6 7 (by decide) (by decide)
  · change 0 < sarea (V 6) (V 7) (V 0)
    rw [sarea_cycle (V 0) (V 6) (V 7)]
    exact h 0 6 7 (by decide) (by decide)

private theorem ear_clearance (S : Setting a h b c d e f G O P) (i : Fin 8) :
    93 / 2000 ≤ minTriangleArea ![V (i-1),V i,V (i+1),O,P] := by
  let m : Fin 8 → Fin 5 → Fin 10 := fun i => ![hullIndex (i-1),hullIndex i,hullIndex (i+1),8,9]
  have h : ∀ i, Function.Injective (m i) := by decide +kernel
  refine min_sub (threshold_lt_Astar.le.trans S.clearance) _ (m i) (by decide) (h i) ?_
  intro j
  fin_cases j <;> simp [m,hullIndex_spec (O := O) (P := P),sevenConfig]

private theorem strict_in_ear (S : Setting a h b c d e f G O P) (i : Fin 8)
    (hO : O ∈ convexHull ℝ ({V (i-1),V i,V (i+1)} : Set Point))
    (hP : P ∈ convexHull ℝ ({V (i-1),V i,V (i+1)} : Set Point)) :
    InTriangle O (V (i-1)) (V i) (V (i+1)) ∧ InTriangle P (V (i-1)) (V i) (V (i+1)) := by
  have hmin := ear_clearance S i
  have hpos := (by norm_num : (0 : ℝ) < 93/2000).trans_le hmin
  have ha := sarea_nonneg_of_mem_convexHull (ear_pos S i).le hO
  have hb := sarea_nonneg_of_mem_convexHull (ear_pos S i).le hP
  have hn (x y z : Fin 5) (hxy : x ≠ y) (hyz : y ≠ z) (hxz : x ≠ z) :=
    sarea_ne_zero_of_min_pos hpos x y z hxy hyz hxz
  exact ⟨⟨lt_of_le_of_ne ha.2.2.1 (hn 0 1 3 (by decide) (by decide) (by decide)).symm,
    lt_of_le_of_ne ha.1 (hn 1 2 3 (by decide) (by decide) (by decide)).symm,
    lt_of_le_of_ne ha.2.1 (hn 2 0 3 (by decide) (by decide) (by decide)).symm⟩,
    ⟨lt_of_le_of_ne hb.2.2.1 (hn 0 1 4 (by decide) (by decide) (by decide)).symm,
    lt_of_le_of_ne hb.1 (hn 1 2 4 (by decide) (by decide) (by decide)).symm,
    lt_of_le_of_ne hb.2.1 (hn 2 0 4 (by decide) (by decide) (by decide)).symm⟩⟩

private theorem arc_one_neighbours : ∀ i,
    arcWord i 0 i = true ∧ arcWord i 0 (i-1) = false ∧ arcWord i 0 (i+1) = false := by decide +kernel

private theorem contain_of_one {W : Fin 8 → Point} {X Y : Point}
    (hX : InPolygon W X) (hY : InPolygon W Y) (i : Fin 8)
    (h : ∀ j, lineWord W X Y j = arcWord i 0 j)
    (hn : ∀ j, sarea X Y (W j) ≠ 0) :
    X ∈ convexHull ℝ ({W (i-1),W i,W (i+1)} : Set Point) ∧
    Y ∈ convexHull ℝ ({W (i-1),W i,W (i+1)} : Set Point) := by
  obtain ⟨hi,hprev,hnext⟩ := arc_one_neighbours i
  have h₁ := lineWord_true.mp ((h i).trans hi)
  have h₂ := (lineWord_false (hn (i-1))).mp ((h (i-1)).trans hprev)
  have h₃ := (lineWord_false (hn (i+1))).mp ((h (i+1)).trans hnext)
  have hnext := hX i
  have hprev := hY (i-1)
  rw [finRotate_apply] at hnext hprev
  rw [sub_add_cancel] at hprev
  exact EightBoundary.cap_contains_of_crossing_edges (A := W i) (B := W (i+1)) (C := W (i-1)) (D := W i)
    (by simp) (by simp) (by simp) (by simp) hnext hprev h₁ h₃ h₂ h₁

theorem swap_word {W : Fin 8 → Point} {X Y : Point} (hn : ∀ j, sarea X Y (W j) ≠ 0)
    (j : Fin 8) : lineWord W Y X j = !lineWord W X Y j := by
  rcases lt_or_gt_of_ne (hn j) with h | h
  · rw [(lineWord_false (hn j)).mpr h]
    exact lineWord_true.mpr (by rw [sarea_swap₁₂]; exact neg_pos.mpr h)
  · rw [lineWord_true.mpr h]
    have hn' : sarea Y X (W j) ≠ 0 := by rw [sarea_swap₁₂,neg_ne_zero]; exact hn j
    exact (lineWord_false hn').mpr (by rw [sarea_swap₁₂]; exact neg_neg_of_pos h)

theorem Setting.nonzero_line (S : Setting a h b c d e f G O P) (i : Fin 8) :
    sarea O P (V i) ≠ 0 := by
  rw [hullIndex_spec (O := O) (P := P)]
  have hidx := hullIndex_lt i
  exact sarea_ne_zero_of_min_pos (Astar_pos.trans_le S.clearance) 8 9 _ (by decide)
    (fun h => by rw [← h] at hidx; exact (by decide : ¬ (9 : Fin 10).val < 8) hidx)
    (fun h => by rw [← h] at hidx; exact (by decide : ¬ (8 : Fin 10).val < 8) hidx)

/-- Both orientations of every one-vertex arc are impossible. -/
theorem Setting.no_one_arc (S : Setting a h b c d e f G O P) (i : Fin 8) (reverse : Bool)
    (hs : ∀ j, xor reverse (lineWord V O P j) = arcWord i 0 j) : False := by
  have hO : InPolygon V O := S.in_octagon 8 (by decide) S.O_in
  have hP : InPolygon V P := S.in_octagon 9 (by decide) S.P_in
  have hn := S.nonzero_line
  have hinside : O ∈ convexHull ℝ ({V (i-1),V i,V (i+1)} : Set Point) ∧
      P ∈ convexHull ℝ ({V (i-1),V i,V (i+1)} : Set Point) := by
    cases reverse
    · exact contain_of_one hO hP i (fun j => by simpa using hs j) hn
    · have hw (j : Fin 8) : lineWord V P O j = arcWord i 0 j := by
        rw [swap_word hn]
        simpa using hs j
      exact (contain_of_one hP hO i hw (fun j => by rw [sarea_swap₁₂,neg_ne_zero]; exact hn j)).symm
  obtain ⟨hO,hP⟩ := strict_in_ear S i hinside.1 hinside.2
  have hl := two_ccw (by norm_num : (0 : ℝ) < 93/2000) hO hP (ear_clearance S i)
  have hu := S.ear_bounds (i-1)
  rw [sub_add_cancel,show i-1+2 = i+1 by abel] at hu
  have hr : (3/2 : ℝ) < Real.sqrt 3 := (Real.lt_sqrt (by norm_num)).mpr (by norm_num)
  linarith only [hl,hu,hr]

end
end Heilbronn.Ten.SevenBoundary.SingleExterior
