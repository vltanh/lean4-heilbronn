module

public import Heilbronn.Ten.OneCorner.TopTriple.Words

/-! The six geometric words and their reduction by transposition. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.OneCorner.TopTriple

open Cover SignTrace
open Nine.SixBoundary (transpose sarea_transpose)

inductive Chamber
  | mmmm | mmmp | mmpm | mppm | ppmp | pmmp
  deriving DecidableEq, Repr

def Chamber.bits : Chamber → Bits
  | .mmmm => (false,false,false,false)
  | .mmmp => (false,false,false,true)
  | .mmpm => (false,false,true,false)
  | .mppm => (false,true,true,false)
  | .ppmp => (true,true,false,true)
  | .pmmp => (true,false,false,true)

theorem Frame.chambers {h c d f : ℝ} {Y Z P Q R : Point} (S : Frame h c d f Y Z P Q R) :
    ∃ ch : Chamber, WordHolds ch.bits f P Q R := by
  obtain ⟨⟨p,q,r,t⟩,hw,hc⟩ := S.exists_word
  cases p <;> cases q <;> cases r <;> cases t <;> simp only [consistent,Bool.false_eq_true] at hc
  all_goals
    first | exact ⟨.mmmm,hw⟩ | exact ⟨.mmmp,hw⟩ | exact ⟨.mmpm,hw⟩
          | exact ⟨.mppm,hw⟩ | exact ⟨.ppmp,hw⟩ | exact ⟨.pmmp,hw⟩
          | exact (S.double_ear_impossible hw.1 hw.2.1 hw.2.2.1 hw.2.2.2).elim
          | exact (S.pentagon_impossible hw.1 hw.2.1 hw.2.2.1 hw.2.2.2).elim

def Chamber.rate : Chamber → ℚ
  | .pmmp => 1457/250
  | _ => 149/20

theorem Frame.chamber_cost {h c d f : ℝ} {Y Z P Q R : Point} (S : Frame h c d f Y Z P Q R)
    {ch : Chamber} (hw : WordHolds ch.bits f P Q R) :
    (ch.rate : ℝ)*(93/1000) ≤ (1-d)*(1-f) := by
  cases ch
  · simpa [Chamber.rate] using S.triangular_cost hw.1 hw.2.1
  · simpa [Chamber.rate] using S.triangular_cost hw.1 hw.2.1
  · simpa [Chamber.rate] using S.triangular_cost hw.1 hw.2.1
  · simpa [Chamber.rate] using S.single_ear_cost_mppm hw.2.1 hw.2.2.2
  · simpa [Chamber.rate] using S.single_ear_cost_ppmp hw.1 hw.2.1 hw.2.2.1 hw.2.2.2
  · simpa [Chamber.rate] using S.top_cost

theorem Frame.inner_pmmp {h c d f : ℝ} {Y Z P Q R : Point} (S : Frame h c d f Y Z P Q R)
    (hw : WordHolds Chamber.pmmp.bits f P Q R) :
    InTriangle R (1,d) P (f,1) ∧ InTriangle R (1,d) Q (f,1) := by
  have last : 0 < sarea (f,1) (1,d) R := by
    rw [sarea_swap₁₂ (1,d) (f,1) R]
    exact neg_pos.mpr S.topR
  exact ⟨⟨S.rayPR,by rw [sarea_swap₁₂]; exact neg_pos.mpr hw.2.1,last⟩,
    ⟨S.rayQR,by rw [sarea_swap₁₂]; exact neg_pos.mpr hw.2.2.1,last⟩⟩

section

variable {h c d f : ℝ} {Y Z P Q R : Point}

private theorem transpose_frame (S : Frame h c d f Y Z P Q R) (π : Fin 5 → Fin 5)
    (hinj : Function.Injective π)
    {P' Q' R' : Point}
    (hOut : ((transpose ∘ (![Y,Z,P,Q,R] : Fin 5 → Point)) ∘ π) = ![transpose Y,transpose Z,P',Q',R'])
    (hp : InCell c h f d P' .top) (hq : InCell c h f d Q' .top) (hr : InCell c h f d R' .top)
    (r₁ : 0 < sarea (1,f) P' Q') (r₂ : 0 < sarea (1,f) P' R') (r₃ : 0 < sarea (1,f) Q' R') :
    Frame c h f d (transpose Y) (transpose Z) P' Q' R' := by
  have hmin : (93/2000 : ℝ) ≤ minTriangleArea (config c h f d (transpose ∘ (![Y,Z,P,Q,R] : Fin 5 → Point))) := by
    rw [minTriangleArea_transpose]
    exact S.clearance
  have h := hmin.trans (Pentagon.reindex_free π hinj)
  rw [hOut] at h
  refine ⟨anchors_transpose S.anchors, ?_,h,inCell_transpose S.centralZ,hp,hq,hr,r₁,r₂,r₃⟩
  intro i
  rw [← hOut]
  exact unitSquare_transpose (S.square (π i))

private theorem flip_transpose_lt {U V W : Point} (h : sarea U V W < 0) :
    0 < sarea (transpose U) (transpose V) (transpose W) := by
  rw [sarea_transpose]
  exact neg_pos.mpr h

private theorem flip_transpose_gt {U V W : Point} (h : 0 < sarea U V W) :
    sarea (transpose U) (transpose V) (transpose W) < 0 := by
  rw [sarea_transpose]
  exact neg_neg_of_pos h

private theorem transpose_swap {U V W : Point} :
    sarea (transpose U) (transpose W) (transpose V) = sarea U V W := by
  rw [sarea_transpose,sarea_swap₂₃,neg_neg]

theorem Frame.transpose_mmmp (S : Frame h c d f Y Z P Q R)
    (hw : WordHolds Chamber.mmmp.bits f P Q R) :
    Frame c h f d (transpose Y) (transpose Z) (transpose P) (transpose Q) (transpose R) ∧
      WordHolds Chamber.mmmm.bits d (transpose P) (transpose Q) (transpose R) := by
  refine ⟨transpose_frame S id (fun _ _ e => e) (by funext i; fin_cases i <;> rfl)
    (inCell_transpose S.topP) (inCell_transpose S.topQ) (inCell_transpose S.topR)
    (flip_transpose_lt hw.1) (flip_transpose_lt hw.2.1) (flip_transpose_lt hw.2.2.1),?_⟩
  exact ⟨flip_transpose_gt S.rayPQ,flip_transpose_gt S.rayPR,flip_transpose_gt S.rayQR,
    flip_transpose_gt hw.2.2.2⟩

theorem Frame.transpose_mmpm (S : Frame h c d f Y Z P Q R)
    (hw : WordHolds Chamber.mmpm.bits f P Q R) :
    Frame c h f d (transpose Y) (transpose Z) (transpose P) (transpose R) (transpose Q) ∧
      WordHolds Chamber.mmpm.bits d (transpose P) (transpose R) (transpose Q) := by
  have sg : 0 < sarea (transpose (f,1)) (transpose R) (transpose Q) := by
    rw [transpose_swap]
    exact hw.2.2.1
  refine ⟨transpose_frame S (![0,1,2,4,3]) (by decide) (by funext i; fin_cases i <;> rfl)
    (inCell_transpose S.topP) (inCell_transpose S.topR) (inCell_transpose S.topQ)
    (flip_transpose_lt hw.2.1) (flip_transpose_lt hw.1) sg,?_⟩
  refine ⟨flip_transpose_gt S.rayPR,flip_transpose_gt S.rayPQ,?_,?_⟩
  · change 0 < sarea (transpose (1,d)) (transpose R) (transpose Q)
    rw [transpose_swap]
    exact S.rayQR
  · change sarea (transpose P) (transpose R) (transpose Q) < 0
    rw [transpose_swap]
    exact hw.2.2.2

theorem Frame.transpose_mppm (S : Frame h c d f Y Z P Q R)
    (hw : WordHolds Chamber.mppm.bits f P Q R) :
    Frame c h f d (transpose Y) (transpose Z) (transpose R) (transpose P) (transpose Q) ∧
      WordHolds Chamber.ppmp.bits d (transpose R) (transpose P) (transpose Q) := by
  have sg₁ : 0 < sarea (transpose (f,1)) (transpose R) (transpose P) := by
    rw [transpose_swap]
    exact hw.2.1
  have sg₂ : 0 < sarea (transpose (f,1)) (transpose R) (transpose Q) := by
    rw [transpose_swap]
    exact hw.2.2.1
  refine ⟨transpose_frame S (![0,1,4,2,3]) (by decide) (by funext i; fin_cases i <;> rfl)
    (inCell_transpose S.topR) (inCell_transpose S.topP) (inCell_transpose S.topQ)
    sg₁ sg₂ (flip_transpose_lt hw.1),?_⟩
  refine ⟨?_,?_,flip_transpose_gt S.rayPQ,?_⟩
  · change 0 < sarea (transpose (1,d)) (transpose R) (transpose P)
    rw [transpose_swap]
    exact S.rayPR
  · change 0 < sarea (transpose (1,d)) (transpose R) (transpose Q)
    rw [transpose_swap]
    exact S.rayQR
  · change 0 < sarea (transpose R) (transpose P) (transpose Q)
    rw [← sarea_cycle, sarea_transpose]
    exact neg_pos.mpr hw.2.2.2

theorem Frame.transpose_pmmp (S : Frame h c d f Y Z P Q R)
    (hw : WordHolds Chamber.pmmp.bits f P Q R) :
    Frame c h f d (transpose Y) (transpose Z) (transpose Q) (transpose P) (transpose R) ∧
      WordHolds Chamber.pmmp.bits d (transpose Q) (transpose P) (transpose R) := by
  have sg₁ : 0 < sarea (transpose (f,1)) (transpose Q) (transpose P) := by
    rw [transpose_swap]
    exact hw.1
  refine ⟨transpose_frame S (![0,1,3,2,4]) (by decide) (by funext i; fin_cases i <;> rfl)
    (inCell_transpose S.topQ) (inCell_transpose S.topP) (inCell_transpose S.topR)
    sg₁ (flip_transpose_lt hw.2.2.1) (flip_transpose_lt hw.2.1),?_⟩
  refine ⟨?_,flip_transpose_gt S.rayQR,flip_transpose_gt S.rayPR,?_⟩
  · change 0 < sarea (transpose (1,d)) (transpose Q) (transpose P)
    rw [transpose_swap]
    exact S.rayPQ
  · change 0 < sarea (transpose Q) (transpose P) (transpose R)
    rw [sarea_transpose,sarea_swap₁₂,neg_neg]
    exact hw.2.2.2

end

end Heilbronn.Ten.OneCorner.TopTriple
