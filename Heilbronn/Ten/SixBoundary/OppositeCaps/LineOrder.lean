module

public import Heilbronn.Ten.SixBoundary.OppositeCaps.Lines

/-! The crossed edges determine which point can occupy a short cap. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps

open Nine.SixBoundaryTwoSideUpper (octagonXY)
open Nine.RadialCatalogue (InPolygon)

private theorem entry_identity (A B O P F G : Point) :
    (sarea O P A - sarea O P B + sarea A B O) * sarea F G O =
      (-sarea O P B) * sarea F G A + sarea O P A * sarea F G B +
        sarea A B O * sarea F G P := by
  unfold sarea
  ring

/-- The near point lies in any open half-plane containing the far point and
whose closure contains the endpoints of the first crossed edge. -/
theorem earlier_on_side {A B O P F G : Point}
    (hA : 0 < sarea O P A) (hB : sarea O P B < 0) (hO : 0 < sarea A B O)
    (hF₁ : 0 ≤ sarea F G A) (hF₂ : 0 ≤ sarea F G B)
    (hP : 0 < sarea F G P) : 0 < sarea F G O := by
  have hm : 0 < sarea O P A - sarea O P B + sarea A B O :=
    add_pos (sub_pos.mpr (hB.trans hA)) hO
  have hp := add_pos_of_nonneg_of_pos
    (add_nonneg (mul_nonneg (neg_nonneg.mpr hB.le) hF₁) (mul_nonneg hA.le hF₂))
    (mul_pos hO hP)
  rw [← entry_identity] at hp
  exact pos_of_mul_pos_right hp hm.le

theorem Crossings.entry_side {v : Fin 8 → Point} {O P : Point} {i j : Fin 8}
    (hc : Crossings v O P i j) (hO : InPolygon v O) {F G : Point}
    (hF₁ : 0 ≤ sarea F G (v i)) (hF₂ : 0 ≤ sarea F G (v (i+1)))
    (hP : 0 < sarea F G P) : 0 < sarea F G O :=
  earlier_on_side hc.start_pos hc.start_next_neg
    (by simpa only [finRotate_apply] using hO i) hF₁ hF₂ hP

theorem Crossings.exit_side {v : Fin 8 → Point} {O P : Point} {i j : Fin 8}
    (hc : Crossings v O P i j) (hP : InPolygon v P) {F G : Point}
    (hF₁ : 0 ≤ sarea F G (v j)) (hF₂ : 0 ≤ sarea F G (v (j+1)))
    (hO : 0 < sarea F G O) : 0 < sarea F G P :=
  earlier_on_side (by rw [sarea_swap₁₂]; exact neg_pos.mpr hc.finish_neg)
    (by rw [sarea_swap₁₂]; exact neg_lt_zero.mpr hc.finish_next_pos)
    (by simpa only [finRotate_apply] using hP j) hF₁ hF₂ hO

private theorem near_positive_of_endpoint {A B O P F G : Point}
    (hA : 0 < sarea O P A) (hB : sarea O P B < 0) (hO : 0 < sarea A B O)
    (hF₁ : 0 ≤ sarea F G A) (hF₂ : 0 ≤ sarea F G B) (hP : 0 ≤ sarea F G P)
    (hstrict : 0 < sarea F G A ∨ 0 < sarea F G B) : 0 < sarea F G O := by
  have hm : 0 < sarea O P A - sarea O P B + sarea A B O :=
    add_pos (sub_pos.mpr (hB.trans hA)) hO
  have hp : 0 < (-sarea O P B) * sarea F G A + sarea O P A * sarea F G B +
      sarea A B O * sarea F G P := by
    apply add_pos_of_pos_of_nonneg _ (mul_nonneg hO.le hP)
    rcases hstrict with h₁ | h₂
    · exact add_pos_of_pos_of_nonneg (mul_pos (neg_pos.mpr hB) h₁) (mul_nonneg hA.le hF₂)
    · exact add_pos_of_nonneg_of_pos (mul_nonneg (neg_nonneg.mpr hB.le) hF₁) (mul_pos hA h₂)
  rw [← entry_identity] at hp
  exact pos_of_mul_pos_right hp hm.le

/-- Both interior points are strictly on a side containing the crossed edges
when at least one of the four endpoints is strictly on that side. -/
theorem Crossings.both_side_pos {v : Fin 8 → Point} {O P : Point} {i j : Fin 8}
    (hc : Crossings v O P i j) (hO : InPolygon v O) (hP : InPolygon v P)
    {F G : Point} (h₁ : 0 ≤ sarea F G (v i)) (h₂ : 0 ≤ sarea F G (v (i+1)))
    (h₃ : 0 ≤ sarea F G (v j)) (h₄ : 0 ≤ sarea F G (v (j+1)))
    (hstrict : (0 < sarea F G (v i) ∨ 0 < sarea F G (v (i+1))) ∨
      (0 < sarea F G (v j) ∨ 0 < sarea F G (v (j+1)))) :
    0 < sarea F G O ∧ 0 < sarea F G P := by
  let T := {Q : Point | 0 ≤ sarea F G Q}
  obtain ⟨hholdO,hholdP⟩ := hc.in_hull hO hP (T := T) h₁ h₂ h₃ h₄
  rcases hstrict with hout | hin
  · have ho := near_positive_of_endpoint hc.start_pos hc.start_next_neg
      (by simpa only [finRotate_apply] using hO i) h₁ h₂
      (EightBoundary.sarea_nonneg_of_hull hholdP (fun x hx => hx)) hout
    exact ⟨ho,hc.exit_side hP h₃ h₄ ho⟩
  · have hp := near_positive_of_endpoint (by rw [sarea_swap₁₂]; exact neg_pos.mpr hc.finish_neg)
      (by rw [sarea_swap₁₂]; exact neg_lt_zero.mpr hc.finish_next_pos)
      (by simpa only [finRotate_apply] using hP j) h₃ h₄
      (EightBoundary.sarea_nonneg_of_hull hholdO (fun x hx => hx)) hin
    exact ⟨hc.entry_side hO h₁ h₂ hp,hp⟩

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "V" => octagonXY a h b c e f (X 2) (X 3)

theorem Placement.cap_chord_nonneg (p : Placement a h b c e f X) {k l : Fin 8}
    (hl : l ∈ ([k,k+1,k+2,k+3] : List (Fin 8))) :
    0 ≤ sarea (V (k+3)) (V k) (V l) := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hl
  have e₀ : k+3+(5:Fin 8) = k := by
    simp only [add_assoc,show (3:Fin 8)+5=0 by decide,add_zero]
  have e₁ : k+3+(6:Fin 8) = k+1 := by rw [add_assoc]; rfl
  have e₂ : k+3+(7:Fin 8) = k+2 := by rw [add_assoc]; rfl
  rcases hl with rfl | rfl | rfl | rfl
  · rw [sarea_self₂₃]
  · simpa only [e₀,e₁] using (p.cyclic_area_pos (k+3)
      (by decide : (0:Fin 8)<5) (by decide : (5:Fin 8)<6)).le
  · simpa only [e₀,e₂] using (p.cyclic_area_pos (k+3)
      (by decide : (0:Fin 8)<5) (by decide : (5:Fin 8)<7)).le
  · rw [sarea_self₁₃]

private theorem inQuad_of_closing_side {v : Fin 8 → Point} {Y : Point} {k : Fin 8}
    (hY : InPolygon v Y) (hk : 0 < sarea (v (k+3)) (v k) Y) :
    Nine.QuadrilateralHull.InQuad Y (v k) (v (k+1)) (v (k+2)) (v (k+3)) :=
  ⟨by simpa only [finRotate_apply] using hY k,
    by simpa only [finRotate_apply,add_assoc,show (1 : Fin 8)+1 = 2 from rfl] using hY (k+1),
    by simpa only [finRotate_apply,add_assoc,show (2 : Fin 8)+1 = 3 from rfl] using hY (k+2), hk⟩

/-- The later point is outside any four-vertex cap containing the first crossed edge. -/
theorem Placement.entry_cap_outside (p : Placement a h b c e f X)
    {i j k : Fin 8} (hc : Crossings V (X 0) (X 1) i j)
    (hO : InPolygon V (X 0)) (hP : InPolygon V (X 1))
    (hr : (X 2).1 < 1) (hk : (X 3).2 < 1)
    (h₁ : i ∈ ([k,k+1,k+2,k+3] : List (Fin 8)))
    (h₂ : i+1 ∈ ([k,k+1,k+2,k+3] : List (Fin 8))) :
    0 < sarea (V k) (V (k+3)) (X 1) := by
  have hn : sarea (V k) (V (k+3)) (X 1) ≠ 0 :=
    p.chord_ne (i := k) (j := k+3) (by fin_cases k <;> decide) 1
  rcases lt_or_gt_of_ne hn with hp | hp
  · have hneg : 0 < sarea (V (k+3)) (V k) (X 1) := by
      rw [sarea_swap₁₂]
      exact neg_pos.mpr hp
    have ho := hc.entry_side hO (p.cap_chord_nonneg h₁) (p.cap_chord_nonneg h₂) hneg
    exact (p.not_two_in_cap hr hk k (inQuad_of_closing_side hO ho) (inQuad_of_closing_side hP hneg)).elim
  · exact hp

/-- The earlier point is outside any four-vertex cap containing the last crossed edge. -/
theorem Placement.exit_cap_outside (p : Placement a h b c e f X)
    {i j k : Fin 8} (hc : Crossings V (X 0) (X 1) i j)
    (hO : InPolygon V (X 0)) (hP : InPolygon V (X 1))
    (hr : (X 2).1 < 1) (hk : (X 3).2 < 1)
    (h₁ : j ∈ ([k,k+1,k+2,k+3] : List (Fin 8)))
    (h₂ : j+1 ∈ ([k,k+1,k+2,k+3] : List (Fin 8))) :
    0 < sarea (V k) (V (k+3)) (X 0) := by
  have hn : sarea (V k) (V (k+3)) (X 0) ≠ 0 :=
    p.chord_ne (i := k) (j := k+3) (by fin_cases k <;> decide) 0
  rcases lt_or_gt_of_ne hn with ho | ho
  · have hneg : 0 < sarea (V (k+3)) (V k) (X 0) := by
      rw [sarea_swap₁₂]
      exact neg_pos.mpr ho
    have hp := hc.exit_side hP (p.cap_chord_nonneg h₁) (p.cap_chord_nonneg h₂) hneg
    exact (p.not_two_in_cap hr hk k (inQuad_of_closing_side hO hneg) (inQuad_of_closing_side hP hp)).elim
  · exact ho

private theorem triangle_closed_sides {I J K Y : Point} (ht : 0 ≤ sarea I J K)
    (hy : Y ∈ ({I,J,K} : Set Point)) :
    0 ≤ sarea I J Y ∧ 0 ≤ sarea J K Y ∧ 0 ≤ sarea K I Y := by
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hy
  rcases hy with rfl | rfl | rfl
  · refine ⟨by rw [sarea_self₁₃],?_,by rw [sarea_self₂₃]⟩
    rwa [sarea_cycle Y J K]
  · refine ⟨by rw [sarea_self₂₃],by rw [sarea_self₁₃],?_⟩
    rwa [← sarea_cycle K I Y]
  · exact ⟨ht,by rw [sarea_self₂₃],by rw [sarea_self₁₃]⟩

theorem Crossings.triangle_at_entry {v : Fin 8 → Point} {O P : Point} {i j : Fin 8}
    (hc : Crossings v O P i j) (hO : InPolygon v O) {I J K : Point}
    (h₁ : v i ∈ ({I,J,K} : Set Point)) (h₂ : v (i+1) ∈ ({I,J,K} : Set Point))
    (hP : InTriangle P I J K) : InTriangle O I J K := by
  rcases triangle_closed_sides (inTri_pos hP).le h₁ with ⟨ha,hb,hc₁⟩
  rcases triangle_closed_sides (inTri_pos hP).le h₂ with ⟨hd,he,hf⟩
  exact ⟨hc.entry_side hO ha hd hP.1,hc.entry_side hO hb he hP.2.1,hc.entry_side hO hc₁ hf hP.2.2⟩

theorem Crossings.triangle_at_exit {v : Fin 8 → Point} {O P : Point} {i j : Fin 8}
    (hc : Crossings v O P i j) (hP : InPolygon v P) {I J K : Point}
    (h₁ : v j ∈ ({I,J,K} : Set Point)) (h₂ : v (j+1) ∈ ({I,J,K} : Set Point))
    (hO : InTriangle O I J K) : InTriangle P I J K := by
  rcases triangle_closed_sides (inTri_pos hO).le h₁ with ⟨ha,hb,hc₁⟩
  rcases triangle_closed_sides (inTri_pos hO).le h₂ with ⟨hd,he,hf⟩
  exact ⟨hc.exit_side hP ha hd hO.1,hc.exit_side hP hb he hO.2.1,hc.exit_side hP hc₁ hf hO.2.2⟩

/-- A triangle of insufficient area sharing the first crossed edge excludes the later point. -/
theorem Placement.entry_triangle_outside (p : Placement a h b c e f X)
    {i j I J K : Fin 8} (hc : Crossings V (X 0) (X 1) i j) (hO : InPolygon V (X 0))
    (hIJ : I ≠ J) (hJK : J ≠ K) (hIK : I ≠ K)
    (h₁ : V i ∈ ({V I,V J,V K} : Set Point)) (h₂ : V (i+1) ∈ ({V I,V J,V K} : Set Point))
    (hsmall : sarea (V I) (V J) (V K) < 347/500) :
    ¬ InTriangle (X 1) (V I) (V J) (V K) := by
  intro hP
  exact hsmall.not_ge (p.two_triangle_cost hIJ hJK hIK (hc.triangle_at_entry hO h₁ h₂ hP) hP)

/-- A triangle of insufficient area sharing the last crossed edge excludes the earlier point. -/
theorem Placement.exit_triangle_outside (p : Placement a h b c e f X)
    {i j I J K : Fin 8} (hc : Crossings V (X 0) (X 1) i j) (hP : InPolygon V (X 1))
    (hIJ : I ≠ J) (hJK : J ≠ K) (hIK : I ≠ K)
    (h₁ : V j ∈ ({V I,V J,V K} : Set Point)) (h₂ : V (j+1) ∈ ({V I,V J,V K} : Set Point))
    (hsmall : sarea (V I) (V J) (V K) < 347/500) :
    ¬ InTriangle (X 0) (V I) (V J) (V K) := by
  intro hO
  exact hsmall.not_ge (p.two_triangle_cost hIJ hJK hIK hO (hc.triangle_at_exit hP h₁ h₂ hO))

/-- Three vertices of a four-vertex cap also have capacity one. -/
theorem Placement.cap_triangle_not_two (p : Placement a h b c e f X)
    {i j k : Fin 8} (l : Fin 8)
    (hO : InPolygon V (X 0)) (hP : InPolygon V (X 1))
    (hr : (X 2).1 < 1) (hk : (X 3).2 < 1)
    (hi : i ∈ ([l,l+1,l+2,l+3] : List (Fin 8)))
    (hj : j ∈ ([l,l+1,l+2,l+3] : List (Fin 8)))
    (ht : k ∈ ([l,l+1,l+2,l+3] : List (Fin 8)))
    (ho : InTriangle (X 0) (V i) (V j) (V k))
    (hp : InTriangle (X 1) (V i) (V j) (V k)) : False := by
  have hn : l+3 ≠ l := by fin_cases l <;> decide
  have inside (m : Fin 2) (hm : InTriangle (X ⟨m,by omega⟩) (V i) (V j) (V k)) :
      0 < sarea (V (l+3)) (V l) (X ⟨m,by omega⟩) := by
    apply lt_of_le_of_ne _ (p.chord_ne hn m).symm
    apply EightBoundary.sarea_nonneg_of_hull (mem_convexHull_of_inTriangle hm)
    intro z hz
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hz
    rcases hz with rfl | rfl | rfl
    · exact p.cap_chord_nonneg hi
    · exact p.cap_chord_nonneg hj
    · exact p.cap_chord_nonneg ht
  exact p.not_two_in_cap hr hk l (inQuad_of_closing_side hO (inside 0 ho))
    (inQuad_of_closing_side hP (inside 1 hp))

end Heilbronn.Ten.SixBoundary.OppositeCaps
