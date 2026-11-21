module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.ActualPoints

/-! Strict side tests for a line supporting one of the contact quadrilaterals. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide

open Cover SignTrace
open Nine.SixBoundary (InUpperQuad)

def containerLabels (p : Fin 3) : List ℕ := if p = 0 then [0,1,2,5] else [5,2,3,4]

def containerTriangles (p : Fin 3) : List Bracket :=
  if p = 0 then [(0,1,2),(0,2,5)] else [(5,2,3),(5,3,4)]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X

private theorem container_upper_split {Y : Point} (hY : InUpperQuad h c e f Y)
    (hne : sarea (0,h) (1,e) Y ≠ 0) :
    InTriangle Y (0,h) (c,0) (1,e) ∨ InTriangle Y (0,h) (1,e) (f,1) := by
  obtain ⟨hHC,hCE,hEF,hFH⟩ := hY
  rcases hne.lt_or_gt with ht | ht
  · exact Or.inl ⟨hHC,hCE,by rw [sarea_swap₁₂]; exact neg_pos.mpr ht⟩
  · exact Or.inr ⟨ht,hEF,hFH⟩

theorem Setting.container_triangle (S : Setting a h b c e f X) (p : Fin 3) :
    ∃ t ∈ containerTriangles p, InTriangle (W (6+p.val)) (W t.1) (W t.2.1) (W t.2.2) := by
  fin_cases p
  · rcases S.lower_split with hp | hp
    · exact ⟨(0,1,2),by decide,hp⟩
    · exact ⟨(0,2,5),by decide,hp⟩
  · rcases container_upper_split S.upperQ (S.area_ne 5 3 7 (by decide) (by decide) (by decide)) with hp | hp
    · exact ⟨(5,2,3),by decide,hp⟩
    · exact ⟨(5,3,4),by decide,hp⟩
  · rcases container_upper_split S.upperR (S.area_ne 5 3 8 (by decide) (by decide) (by decide)) with hp | hp
    · exact ⟨(5,2,3),by decide,hp⟩
    · exact ⟨(5,3,4),by decide,hp⟩

private theorem triangle_side {L M A B C T : Point} {sg : Bool} (ht : InTriangle T A B C)
    (hA : 0 ≤ sgArea sg (sarea L M A)) (hB : 0 ≤ sgArea sg (sarea L M B))
    (hC : 0 ≤ sgArea sg (sarea L M C))
    (hpos : 0 < sgArea sg (sarea L M A) ∨ 0 < sgArea sg (sarea L M B) ∨ 0 < sgArea sg (sarea L M C)) :
    0 < sgArea sg (sarea L M T) := by
  have h := show sarea A B C * sgArea sg (sarea L M T) =
      sarea B C T*sgArea sg (sarea L M A)+sarea C A T*sgArea sg (sarea L M B)+
      sarea A B T*sgArea sg (sarea L M C) by
    cases sg <;> simp [sgArea,sarea] <;> ring
  have h1 := mul_nonneg ht.2.1.le hA
  have h2 := mul_nonneg ht.2.2.le hB
  have h3 := mul_nonneg ht.1.le hC
  apply pos_of_mul_pos_right _ (inTri_pos ht).le
  rw [h]
  rcases hpos with hp | hp | hp
  · linarith only [mul_pos ht.2.1 hp,h2,h3]
  · linarith only [h1,mul_pos ht.2.2 hp,h3]
  · linarith only [h1,h2,mul_pos ht.1 hp]

theorem Setting.container_side (S : Setting a h b c e f X) (p : Fin 3) (i j : ℕ) (sg : Bool)
    (hi : i < 10) (hj : j < 10) (hij : i ≠ j)
    (hc : ∀ k ∈ containerLabels p, 0 ≤ sgArea sg (sarea (W i) (W j) (W k))) :
    0 < sgArea sg (sarea (W i) (W j) (W (6+p.val))) := by
  obtain ⟨⟨u,v,w⟩,hm,hT⟩ := S.container_triangle p
  have h : (u ∈ containerLabels p ∧ v ∈ containerLabels p ∧ w ∈ containerLabels p) ∧
      (u < 10 ∧ v < 10 ∧ w < 10) ∧ (u ≠ v ∧ v ≠ w ∧ u ≠ w) := by
    fin_cases p <;> simp [containerTriangles,containerLabels,Prod.mk.injEq] at hm ⊢
    all_goals rcases hm with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ <;> decide
  obtain ⟨⟨hu,hv,hw⟩,_,huv,hvw,huw⟩ := h
  have ht (k : ℕ) (hk : k ∈ containerLabels p) (hik : i ≠ k) (hjk : j ≠ k) :
      0 < sgArea sg (sarea (W i) (W j) (W k)) := by
    have hlt : k < 10 := by fin_cases p <;> simp [containerLabels] at hk <;> omega
    have hn := S.domain.nonzero hi hj hlt hij hjk hik
    have hge := hc k hk
    cases sg <;> simp [sgArea] at hge ⊢
    · exact lt_of_le_of_ne hge hn
    · exact lt_of_le_of_ne hge hn.symm
  apply triangle_side hT (hc u hu) (hc v hv) (hc w hw)
  have hvalid : (i ≠ u ∧ j ≠ u) ∨ (i ≠ v ∧ j ≠ v) ∨ (i ≠ w ∧ j ≠ w) := by omega
  rcases hvalid with he | he | he
  · exact Or.inl (ht u hu he.1 he.2)
  · exact Or.inr (Or.inl (ht v hv he.1 he.2))
  · exact Or.inr (Or.inr (ht w hw he.1 he.2))

end Heilbronn.Ten.SixBoundary.LowerUpperPairSide
