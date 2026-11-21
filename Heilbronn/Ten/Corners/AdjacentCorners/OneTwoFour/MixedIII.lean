module

public import Heilbronn.Ten.Corners.AdjacentCorners.OneTwoFour.MixedIIIBounds
public import Heilbronn.Ten.Corners.AdjacentCorners.OneTwoFour.MixedIIITable

/-!
# Exclusion of the mixed II+III right support pair
-/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.AdjacentCorners.OneTwoFour.MixedIII

open Cert Cert.Expr
open Nine.TypeII (hsE hsH hsF ptB ptC ptD ptE)

local notation "σ" => ((93 : ℝ) / 1000)

variable {F : Frame} {S : Support F} {N : Normal S} (M : PhysicalPair N true)

def raw : Fin 10 → ℝ := ![F.b, F.l, S.H.1, S.H.2, S.G.1, S.G.2, M.P.1, M.P.2, M.Q.1, M.Q.2]

theorem raw_bounds (i : Fin 10) : (box i).1 ≤ raw M i ∧ raw M i ≤ (box i).2 := by
  fin_cases i <;> norm_num [box, raw]
  · constructor <;> linarith only [N.bottom_large, M.bottom_small]
  · constructor <;> linarith only [(l_bounds M).1, (l_bounds M).2]
  · constructor <;> linarith only [(h_bounds M).1.1, (h_bounds M).1.2]
  · exact ⟨(h_bounds M).2.1, by linarith only [(h_bounds M).2.2]⟩
  · exact ⟨(g_bounds M).1.1.le, (g_bounds M).1.2⟩
  · constructor <;> linarith only [(g_bounds M).2.1, (g_bounds M).2.2]
  · constructor <;> linarith only [(p_bounds M).1.1, (p_bounds M).1.2]
  · constructor <;> linarith only [(p_bounds M).2.1, (p_bounds M).2.2]
  · constructor <;> linarith only [(q_bounds M).1.1, (q_bounds M).1.2]
  · constructor <;> linarith only [(q_bounds M).2.1, (q_bounds M).2.2]

private def z : ℕ → ℝ := CertificateBox.scale box (raw M)

private theorem eval_coord (i : Fin 10) : (coord i).eval (z M) = raw M i :=
  CertificateBox.eval_coord box (raw M) box_width i

private theorem eval_point (i : Fin 8) :
    ((point i).1.eval (z M), (point i).2.eval (z M)) = M.vertices i := by
  fin_cases i <;> ext <;> norm_num [point, eval_coord, raw, PhysicalPair.vertices,
    Frame.B, Frame.C, Frame.D, Frame.E, ptB, ptC, ptD, ptE]

private theorem eval_tri (i j m : Fin 8) :
    (tri i j m).eval (z M) = sarea (M.vertices i) (M.vertices j) (M.vertices m) := by
  simp only [tri, eval_esarea, eval_point]

private theorem signed_nonneg (dir : Bool) (i j k : Fin 8)
    (h : if dir then 0 < sarea (M.vertices i) (M.vertices j) (M.vertices k)
      else sarea (M.vertices i) (M.vertices j) (M.vertices k) < 0) :
    0 ≤ (signed dir i j k).eval (z M) := by
  cases dir
  · norm_num [signed, eval_tri, threshold] at *
    linarith only [M.negative i j k h]
  · norm_num [signed, eval_tri, threshold] at *
    linarith only [M.signed i j k h]

private theorem affine_nonneg (i : Fin 27) : 0 ≤ (affine i).eval (z M) := by
  by_cases hi : i.val < 20
  · by_cases h : i.val % 2 = 0
    · simp only [affine, dite_eq_left hi, ite_eq_left h, eval_minus, eval_k, eval_coord]
      exact sub_nonneg.mpr (raw_bounds M _).1
    · simp only [affine, dite_eq_left hi, ite_eq_right h, eval_minus, eval_k, eval_coord]
      exact sub_nonneg.mpr (raw_bounds M _).2
  · have e : i = 20 ∨ i = 21 ∨ i = 22 ∨ i = 23 ∨ i = 24 ∨ i = 25 ∨ i = 26 := by
      have hi' : i.val < 27 := i.isLt
      apply Or.imp Fin.ext (Or.imp Fin.ext (Or.imp Fin.ext (Or.imp Fin.ext (Or.imp Fin.ext (Or.imp Fin.ext Fin.ext)))))
      simp
      omega
    rcases e with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      norm_num [affine, eval_coord, raw, threshold]
    · linarith only [right_gap M]
    · linarith only [(h_bounds M).2.2]
    · linarith only [(g_bounds M).2.2]
    · linarith only [(p_bounds M).2.2]
    · linarith only [(q_bounds M).2.2]
    · linarith only [(l_bounds M).2]

theorem b_h_g (M : PhysicalPair N true) : 0 < sarea F.B S.H S.G := by
  apply S.reflection_pos
  rw [map_B S, map_H M, map_G M]
  have e : sarea hsE (hsF M.model.f) (hsH M.model.h) = (1 - M.model.f) * (1 - M.model.h) := by
    unfold hsE hsF hsH sarea
    ring
  rw [e]
  exact mul_pos (sub_pos.mpr M.model.f1) (sub_pos.mpr M.model.h1)

private theorem factors_nonneg (dir : Bool)
    (hEPQ : if dir then 0 < sarea F.E M.P M.Q else sarea F.E M.P M.Q < 0) :
    ∀ e ∈ factors dir, 0 ≤ e.eval (z M) := by
  intro e he
  rw [factors, List.mem_append] at he
  rcases he with he | he
  · obtain ⟨j, rfl⟩ := List.mem_ofFn.mp he
    exact affine_nonneg M j
  have bcq := F.right_sign M.q
  have cfp : sarea F.C S.G M.P < 0 := by
    rw [sarea_swap₁₂]
    exact neg_neg_of_pos (p_chg M).2.2
  have bpq : 0 < sarea F.B M.P M.Q := by rw [← sarea_cycle F.B M.P M.Q]; exact pq_b M
  have fpq : 0 < sarea S.G M.P M.Q := by rw [← sarea_cycle S.G M.P M.Q]; exact pq_g M
  have ebh : 0 < sarea F.E F.B S.H :=
    (by norm_num : 0 < σ).trans_le (Normal.E_B_H_floor (S := S))
  simp only [List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact signed_nonneg M false 3 1 7 bcq
  · exact signed_nonneg M false 1 5 6 cfp
  · exact signed_nonneg M false 0 5 7 (d_g_q M)
  · exact signed_nonneg M false 0 6 7 (d_p_q M)
  · exact signed_nonneg M true 3 4 5 (b_h_g M)
  · exact signed_nonneg M true 4 5 6 (p_chg M).2.1
  · exact signed_nonneg M true 3 6 7 bpq
  · exact signed_nonneg M true 5 6 7 fpq
  · exact signed_nonneg M true 0 5 6 (d_g_p M)
  · exact signed_nonneg M true 0 2 3 F.dEB
  · exact signed_nonneg M true 2 3 4 ebh
  · norm_num [eval_tri, threshold]
    have h := M.fan_floor 1 4 5 6 (p_chg M)
    linarith only [h]
  · exact signed_nonneg M dir 2 6 7 hEPQ

/-- Either sign of the E–P–Q triangle contradicts its printed cubic row. -/
theorem exclusion (M : PhysicalPair N true) : False := by
  have nz := M.nonzero 2 6 7
  change sarea F.E M.P M.Q ≠ 0 at nz
  have hz := CertificateBox.scale_mem box (raw M) box_width (raw_bounds M)
  rcases lt_or_gt_of_ne nz with h | h
  · exact table_false false (z M) hz (factors_nonneg M false h)
  · exact table_false true (z M) hz (factors_nonneg M true h)

end Heilbronn.Ten.AdjacentCorners.OneTwoFour.MixedIII
