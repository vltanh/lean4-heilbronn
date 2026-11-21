module

public import Heilbronn.Ten.Corners.AdjacentCorners.OneThreeThree.SupportRoots
public import Heilbronn.Ten.Corners.AdjacentCorners.OneThreeThree.Determinants
public import Heilbronn.Ten.EightBoundary.LineCatalogue

/-! Affine transfer of a determinant sign through an actual triangle or hexagon. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.AdjacentCorners.OneThreeThree

open Cover SignTrace

/-- The actual hulls whose cyclic order can be checked by the sign table. -/
inductive Polygon
  | triangle (vertices : Bracket) (positive : Bool)
  | hexagon

def Polygon.vertices : Polygon → List ℕ
  | .triangle (a,b,c) _ => [a,b,c]
  | .hexagon => OneThreeThree.hexagon

def Polygon.contains (h : Polygon) (tb : List SFact) (u : ℕ) : Bool :=
  match h with
  | .triangle t sg => hasSign tb t sg && inTriangleCheck tb t u sg
  | .hexagon => hexTriples.all (fun t => hasSign tb t true) &&
    hexEdges.all (fun (a,b) => hasSign tb (a,b,u) true)

theorem hex_contains {P : ℕ → Point} {x : ℕ}
    (hD : ∀ i : Fin 4, 0 < sarea (P 0) (P (i.val+1)) (P (i.val+2)))
    (hE : ∀ e ∈ hexEdges, 0 < sarea (P e.1) (P e.2) (P x)) :
    P x ∈ convexHull ℝ {p | ∃ i ∈ hexagon, P i = p} := by
  have first : 0 < sarea (P 0) (P 1) (P x) := hE (0,1) (by decide)
  have last : sarea (P 0) (P 5) (P x) < 0 := by
    have h := hE (5,0) (by decide)
    rw [sarea_swap₁₂] at h
    exact neg_pos.mp h
  have pick : ∃ i : Fin 4, 0 ≤ sarea (P 0) (P (i.val+1)) (P x) ∧
      sarea (P 0) (P (i.val+2)) (P x) ≤ 0 := by
    by_contra! hn
    have s0 := hn 0 first.le
    have s1 := hn 1 s0.le
    have s2 := hn 2 s1.le
    exact (hn 3 s2.le).not_gt last
  obtain ⟨i,ha,hb⟩ := pick
  apply convexHull_mono _ (mem_convexHull_of_sarea (hD i) _ _ ha)
  · intro p hp
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hp
    rcases hp with rfl | rfl | rfl
    · exact ⟨0,by decide,rfl⟩
    · exact ⟨i.val+1,by fin_cases i <;> decide,rfl⟩
    · exact ⟨i.val+2,by fin_cases i <;> decide,rfl⟩
  · exact (hE (_,_) (by fin_cases i <;> decide)).le
  · rw [sarea_swap₁₂]
    exact neg_nonneg.mpr hb

theorem Polygon.contains_sound {F : Frame} {tb : List SFact} {p : Polygon} {x : ℕ}
    (ht : AllHold (SFact.Holds F.cloud) tb) (h : p.contains tb x = true) :
    F.cloud x ∈ convexHull ℝ {q | ∃ i ∈ p.vertices, F.cloud i = q} := by
  cases p with
  | triangle t sg =>
    simp only [contains,Bool.and_eq_true] at h
    rcases t with ⟨a,b,c⟩
    cases sg
    · have h' := h.2
      simp only [inTriangleCheck,Bool.and_eq_true] at h'
      have z₀ := hasSign_sound ht h'.1.1
      have z₁ := hasSign_sound ht h'.1.2
      have z₂ := hasSign_sound ht h'.2
      have ins : InTriangle (F.cloud x) (F.cloud a) (F.cloud c) (F.cloud b) :=
        ⟨by rw [sarea_swap₁₂]; exact neg_pos.mpr z₂,
          by rw [sarea_swap₁₂]; exact neg_pos.mpr z₁,
          by rw [sarea_swap₁₂]; exact neg_pos.mpr z₀⟩
      apply convexHull_mono _ (mem_convexHull_of_inTriangle ins)
      intro q hq
      simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hq
      rcases hq with rfl | rfl | rfl
      · exact ⟨a,by simp [vertices],rfl⟩
      · exact ⟨c,by simp [vertices],rfl⟩
      · exact ⟨b,by simp [vertices],rfl⟩
    · obtain z := inTriangleCheck_sound ht h.2
      apply convexHull_mono _ (mem_convexHull_of_inTriangle z)
      intro q hq
      simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hq
      rcases hq with rfl | rfl | rfl
      · exact ⟨a,by simp [vertices],rfl⟩
      · exact ⟨b,by simp [vertices],rfl⟩
      · exact ⟨c,by simp [vertices],rfl⟩
  | hexagon =>
    simp only [contains,Bool.and_eq_true,List.all_eq_true] at h
    apply hex_contains (P := F.cloud) (x := x)
    · intro i
      exact hasSign_sound ht (h.1 (0,i.val+1,i.val+2) (by fin_cases i <;> decide))
    · intro e he
      rcases e with ⟨a,b⟩
      exact hasSign_sound ht (h.2 (a,b) he)

def viaCheck (tb : List SFact) (p : Polygon) (edge : ℕ × ℕ) (x : ℕ) (sg : Bool) : Bool :=
  let (a,b) := edge
  validLabels [a,b,x] && p.contains tb x &&
    p.vertices.all (fun v => v == a || v == b || hasSign tb (a,b,v) sg)

theorem viaCheck_sound (F : Frame) {tb : List SFact} {p : Polygon} {edge : ℕ × ℕ} {x : ℕ} {sg : Bool}
    (h : AllHold (SFact.Holds F.cloud) tb) (hc : viaCheck tb p edge x sg = true) :
    SFact.Holds F.cloud (Bracket.fact (edge.1,edge.2,x) sg) := by
  rcases edge with ⟨a,b⟩
  simp only [viaCheck,Bool.and_eq_true,List.all_eq_true] at hc
  have hp := Polygon.contains_sound h hc.1.2
  have nz := bracket_nonzero F (t := (a,b,x)) hc.1.1
  have signs (v : ℕ) (hv : v ∈ p.vertices) : v = a ∨ v = b ∨ OrientHolds sg (Bracket.eval F.cloud (a,b,v)) := by
    have z := hc.2 v hv
    simp only [Bool.or_eq_true, beq_iff_eq] at z
    rcases z with (e | e) | e
    · exact Or.inl e
    · exact Or.inr (Or.inl e)
    · exact Or.inr (Or.inr (hasSign_sound h e))
  apply Bracket.fact_intro
  cases sg
  · have hnn : 0 ≤ sarea (F.cloud b) (F.cloud a) (F.cloud x) := by
      apply EightBoundary.sarea_nonneg_of_hull hp
      intro v hv
      obtain ⟨u,hu,rfl⟩ := hv
      rcases signs u hu with rfl | rfl | hs
      · rw [sarea_self₂₃]
      · rw [sarea_self₁₃]
      · rw [sarea_swap₁₂]
        exact neg_nonneg.mpr hs.le
    rw [sarea_swap₁₂] at hnn
    exact lt_of_le_of_ne (neg_nonneg.mp hnn) nz
  · have hnn : 0 ≤ sarea (F.cloud a) (F.cloud b) (F.cloud x) := by
      apply EightBoundary.sarea_nonneg_of_hull hp
      intro v hv
      obtain ⟨u,hu,rfl⟩ := hv
      rcases signs u hu with rfl | rfl | hs
      · rw [sarea_self₁₃]
      · rw [sarea_self₂₃]
      · exact hs.le
    exact lt_of_le_of_ne hnn (Ne.symm nz)

end Heilbronn.Ten.AdjacentCorners.OneThreeThree
