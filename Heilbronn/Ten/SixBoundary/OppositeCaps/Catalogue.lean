module

public import Heilbronn.Ten.SixBoundary.OppositeCaps.Lines

/-! The ten two-upper and nine lower-upper crossings with both side caps occupied. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps

open EightBoundary (sarea_nonneg_of_hull)
open Nine.SixBoundaryTwoSideUpper (octagonXY)
open Nine.RadialCatalogue (InPolygon)

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "V" => octagonXY a h b c e f (X 2) (X 3)

def edgePair (i j : Fin 8) : Fin 8 × Fin 8 :=
  if i < j then (i,j) else (j,i)

/-- The ten pairs for two points in the upper quadrilateral. -/
def upperPairs : Finset (Fin 8 × Fin 8) :=
  {(0,3),(0,4),(0,5),(1,4),(1,5),(2,5),(2,6),(3,6),(3,7),(4,7)}

/-- The nine pairs with one point in each quadrilateral. -/
def mixedPairs : Finset (Fin 8 × Fin 8) :=
  {(0,3),(0,4),(0,5),(1,4),(1,5),(1,6),(2,7),(3,7),(4,7)}

private theorem upper_pairs_finite :
    ∀ i j : Fin 8, 3 ≤ (j-i).val → (j-i).val ≤ 5 →
      edgePair i j ∈ upperPairs ∨ ((i=1 ∧ j=6) ∨ (i=6 ∧ j=1)) ∨
        ((i=2 ∧ j=7) ∨ (i=7 ∧ j=2)) := by
  decide +kernel

private theorem mixed_pairs_finite :
    ∀ i j : Fin 8, 3 ≤ (j-i).val → (j-i).val ≤ 5 →
      edgePair i j ∈ mixedPairs ∨ 2 ≤ i ∧ 2 ≤ i+1 ∧ 2 ≤ j ∧ 2 ≤ j+1 := by
  decide +kernel

private theorem Placement.chord_pos_of_hull (p : Placement a h b c e f X)
    {i j : Fin 8} (hij : i ≠ j) (l : Fin 2) {T : Set Point}
    (hl : X ⟨l,by omega⟩ ∈ convexHull ℝ T)
    (hside : ∀ q ∈ T, 0 ≤ sarea (V i) (V j) q) :
    0 < sarea (V i) (V j) (X ⟨l,by omega⟩) :=
  lt_of_le_of_ne (sarea_nonneg_of_hull hl hside) (p.chord_ne hij l).symm

private theorem Placement.not_upper_BC_SH (p : Placement a h b c e f X)
    (hI : InCell a h b c e f (X 0) .upper) (hJ : InCell a h b c e f (X 1) .upper)
    (hP : X 0 ∈ convexHull ℝ ({V 1,V 2,V 6,V 7} : Set Point))
    (hQ : X 1 ∈ convexHull ℝ ({V 1,V 2,V 6,V 7} : Set Point)) : False := by
  have csl := p.convex 1 2 6 (by decide) (by decide)
  have csh := p.convex 2 6 7 (by decide) (by decide)
  have shb := p.convex 1 6 7 (by decide) (by decide)
  have inside (l : Fin 2) (hu : InCell a h b c e f (X ⟨l,by omega⟩) .upper)
      (hU : X ⟨l,by omega⟩ ∈ convexHull ℝ ({V 1,V 2,V 6,V 7} : Set Point)) :
      InTriangle (X ⟨l,by omega⟩) (V 7) (V 2) (V 6) := by
    refine ⟨hu.1, p.chord_pos_of_hull (i := 2) (j := 6) (by decide) l hU ?_,
          p.chord_pos_of_hull (i := 6) (j := 7) (by decide) l hU ?_⟩
    all_goals
      intro Z hZ
      simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hZ
      rcases hZ with rfl | rfl | rfl | rfl
    · rw [sarea_cycle]; exact csl.le
    · rw [sarea_self₁₃]
    · rw [sarea_self₂₃]
    · exact csh.le
    · rw [sarea_cycle]; exact shb.le
    · rw [sarea_cycle]; exact csh.le
    · rw [sarea_self₁₃]
    · rw [sarea_self₂₃]
  have cost := p.two_triangle_cost (i := 7) (j := 2) (k := 6) (by decide) (by decide) (by decide)
    (inside 0 hI hP) (inside 1 hJ hQ)
  rw [← sarea_cycle (V 7) (V 2) (V 6)] at cost
  have hcap : sarea (V 2) (V 6) (V 7) < 69/100 := p.long_triangle_caps.2.2.2.2.2.1
  linarith only [cost,hcap]

private theorem Placement.not_upper_CR_HA (p : Placement a h b c e f X)
    (hI : InCell a h b c e f (X 0) .upper) (hJ : InCell a h b c e f (X 1) .upper)
    (hP : X 0 ∈ convexHull ℝ ({V 0,V 2,V 3,V 7} : Set Point))
    (hQ : X 1 ∈ convexHull ℝ ({V 0,V 2,V 3,V 7} : Set Point)) : False := by
  have cra := p.convex 0 2 3 (by decide) (by decide)
  have crh := p.convex 2 3 7 (by decide) (by decide)
  have rha := p.convex 0 3 7 (by decide) (by decide)
  have inside (l : Fin 2) (hu : InCell a h b c e f (X ⟨l,by omega⟩) .upper)
      (hU : X ⟨l,by omega⟩ ∈ convexHull ℝ ({V 0,V 2,V 3,V 7} : Set Point)) :
      InTriangle (X ⟨l,by omega⟩) (V 7) (V 2) (V 3) := by
    refine ⟨hu.1, p.chord_pos_of_hull (i := 2) (j := 3) (by decide) l hU ?_,
          p.chord_pos_of_hull (i := 3) (j := 7) (by decide) l hU ?_⟩
    all_goals
      intro Z hZ
      simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hZ
      rcases hZ with rfl | rfl | rfl | rfl
    · rw [sarea_cycle]; exact cra.le
    · rw [sarea_self₁₃]
    · rw [sarea_self₂₃]
    · exact crh.le
    · rw [sarea_cycle]; exact rha.le
    · rw [sarea_cycle]; exact crh.le
    · rw [sarea_self₁₃]
    · rw [sarea_self₂₃]
  have cost := p.two_triangle_cost (i := 7) (j := 2) (k := 3) (by decide) (by decide) (by decide)
    (inside 0 hI hP) (inside 1 hJ hQ)
  rw [← sarea_cycle (V 7) (V 2) (V 3)] at cost
  have hcap : sarea (V 2) (V 3) (V 7) < 69/100 := p.long_triangle_caps.2.2.2.2.2.2.1
  linarith only [cost,hcap]

theorem Placement.upper_line_cases (p : Placement a h b c e f X)
    (hI : InCell a h b c e f (X 0) .upper) (hJ : InCell a h b c e f (X 1) .upper)
    (hr : (X 2).1 < 1) (hk : (X 3).2 < 1) :
    ∃ i j : Fin 8, Crossings V (X 0) (X 1) i j ∧ edgePair i j ∈ upperPairs := by
  have hO := p.upper_in_radial_octagon 0 hI
  have hP := p.upper_in_radial_octagon 1 hJ
  obtain ⟨i,j,hi,hlo,hhi⟩ := p.long_crossings hO hP hr hk
  rcases upper_pairs_finite i j hlo hhi with h | (⟨rfl,rfl⟩ | ⟨rfl,rfl⟩) | (⟨rfl,rfl⟩ | ⟨rfl,rfl⟩)
  · exact ⟨i,j,hi,h⟩
  · obtain ⟨ha,hb⟩ := hi.in_hull hO hP (T := {V 1,V 2,V 6,V 7})
      (by simp) (by change V 2 ∈ _; simp) (by simp) (by change V 7 ∈ _; simp)
    exact (p.not_upper_BC_SH hI hJ ha hb).elim
  · obtain ⟨ha,hb⟩ := hi.in_hull hO hP (T := {V 1,V 2,V 6,V 7})
      (by simp) (by change V 7 ∈ _; simp) (by simp) (by change V 2 ∈ _; simp)
    exact (p.not_upper_BC_SH hI hJ ha hb).elim
  · obtain ⟨ha,hb⟩ := hi.in_hull hO hP (T := {V 0,V 2,V 3,V 7})
      (by simp) (by change V 3 ∈ _; simp) (by simp) (by change V 0 ∈ _; simp)
    exact (p.not_upper_CR_HA hI hJ ha hb).elim
  · obtain ⟨ha,hb⟩ := hi.in_hull hO hP (T := {V 0,V 2,V 3,V 7})
      (by simp) (by change V 0 ∈ _; simp) (by simp) (by change V 3 ∈ _; simp)
    exact (p.not_upper_CR_HA hI hJ ha hb).elim

theorem Placement.mixed_line_cases (p : Placement a h b c e f X)
    (hI : InCell a h b c e f (X 0) .lower) (hJ : InCell a h b c e f (X 1) .upper)
    (hr : (X 2).1 < 1) (hk : (X 3).2 < 1) :
    ∃ i j : Fin 8, Crossings V (X 0) (X 1) i j ∧ edgePair i j ∈ mixedPairs := by
  have hO : InPolygon V (X 0) := p.lower_in_octagon 0 hI
  have hP := p.upper_in_radial_octagon 1 hJ
  obtain ⟨i,j,hi,hlo,hhi⟩ := p.long_crossings hO hP hr hk
  rcases mixed_pairs_finite i j hlo hhi with h | ⟨hi₁,hi₂,hj₁,hj₂⟩
  · exact ⟨i,j,hi,h⟩
  have upper (k : Fin 8) (hk : 2 ≤ k) : 0 ≤ sarea (V 7) (V 2) (V k) := by
    fin_cases k
    · exact (by decide : ¬ (2:Fin 8) ≤ 0) hk |>.elim
    · exact (by decide : ¬ (2:Fin 8) ≤ 1) hk |>.elim
    · change 0 ≤ sarea (V 7) (V 2) (V 2)
      rw [sarea_self₂₃]
    · change 0 ≤ sarea (V 7) (V 2) (V 3)
      rw [← sarea_cycle (V 7) (V 2) (V 3)]
      exact (p.convex 2 3 7 (by decide) (by decide)).le
    · change 0 ≤ sarea (V 7) (V 2) (V 4)
      rw [← sarea_cycle (V 7) (V 2) (V 4)]
      exact (p.convex 2 4 7 (by decide) (by decide)).le
    · change 0 ≤ sarea (V 7) (V 2) (V 5)
      rw [← sarea_cycle (V 7) (V 2) (V 5)]
      exact (p.convex 2 5 7 (by decide) (by decide)).le
    · change 0 ≤ sarea (V 7) (V 2) (V 6)
      rw [← sarea_cycle (V 7) (V 2) (V 6)]
      exact (p.convex 2 6 7 (by decide) (by decide)).le
    · change 0 ≤ sarea (V 7) (V 2) (V 7)
      rw [sarea_self₁₃]
  let T := {Z : Point | 0 ≤ sarea (V 7) (V 2) Z}
  have hp := (hi.in_hull hO hP (T := T) (upper _ hi₁) (upper _ hi₂) (upper _ hj₁) (upper _ hj₂)).1
  have ht := sarea_nonneg_of_hull hp (fun q hq => hq)
  have hbelow : 0 < sarea (V 2) (V 7) (X 0) := hI.2.2.2
  rw [sarea_swap₁₂] at hbelow
  linarith only [ht,hbelow]

end Heilbronn.Ten.SixBoundary.OppositeCaps
