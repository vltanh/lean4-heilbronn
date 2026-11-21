module

public import Heilbronn.Ten.SevenBoundary.SingleExterior.ThreeFive.Projection
public import Heilbronn.Ten.SevenBoundary.SingleExterior.LongCaps.Setting
public import Heilbronn.Ten.SevenBoundary.SingleExterior.TopThreeFive.Box

/-! Soundness of the two boxes before the row's directed refinements. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SevenBoundary.SingleExterior.ThreeFive

open TopThreeFive (coordinates highH)

local notation "s" => (93/1000 : ℝ)

section
variable {a h b c d e f : ℝ} {G O P : Point}
local notation "z" => (coordinates a h b c d e f G O P)

def Occupant (C : Chart) (a h : ℝ) (G O P : Point) : Prop :=
  ∀ who, C.occupant = some who → InTriangle (if who then O else P) (0,a) G (0,h)

theorem base_box (S : Setting a h b c d e f G O P) (C : Chart)
    (hp : Occupant C a h G O P) : TopThreeFive.Box C.tight z := by
  rcases he : C.occupant with _ | who
  · simpa [Chart.tight,he] using TopThreeFive.common_box S
  cases who
  · have hin : InTriangle P (0,a) G (0,h) := hp false he
    have hb := TopThreeFive.strong_box (TopThreeFive.swap_interior S) hin
    rw [show C.tight = true by simp [Chart.tight,he]]
    intro i
    rcases i with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | i
    exacts [hb 0,hb 1,hb 2,hb 3,hb 4,hb 5,hb 6,hb 7,hb 8,hb 11,hb 12,hb 9,hb 10,hb _]
  · have hin : InTriangle O (0,a) G (0,h) := hp true he
    simpa [Chart.tight,he] using TopThreeFive.strong_box S hin

theorem exterior_ordinate_gap (S : Setting a h b c d e f G O P) : h+s ≤ G.2 := by
  have hG := Metric.affine_nonneg S 29 (fun hn => (by decide : (29 : Fin 31) ≠ 30) hn |>.elim)
  norm_num [Metric.affineExpr,Metric.physical,Metric.σ] at hG
  linarith only [hG]

theorem initial_box (S : Setting a h b c d e f G O P) (C : Chart) (ho : Occupant C a h G O P)
    (horder : if C.projected then e ≤ h else h ≤ e) (i : ℕ) (hi : i < 13) :
    (C.initialLow i : ℝ) ≤ z i ∧ z i ≤ (C.initialHigh i : ℝ) := by
  have B := base_box S C ho
  cases hp : C.projected
  · have hg := (LongCaps.exterior_abscissa_lt S).le
    have hD : d ≤ (Metric.hMax : ℝ) := (Metric.box S 3).2
    unfold Chart.initialLow Chart.initialHigh
    simp only [hp,Bool.false_eq_true,ite_false]
    refine ⟨(B i).1,?_⟩
    by_cases he : i=6
    · subst i
      rw [ite_eq_left rfl,Rat.cast_min]
      exact le_min (B 6).2 (by simpa [coordinates,Metric.physical] using hg)
    · rw [ite_eq_right he]
      by_cases hd : i=3
      · subst i
        rw [ite_eq_left rfl]
        exact hD
      · rw [ite_eq_right hd]
        exact (B i).2
  · have hh : e ≤ h := by simpa [hp] using horder
    by_cases hsmall : i < 8
    · have hP := projected_offsets S hh i hsmall
      simpa [Chart.initialLow,Chart.initialHigh,hp,hsmall,Rat.cast_min,Rat.cast_max,max_le_iff,le_min_iff]
        using And.intro (And.intro (B i).1 hP.1) (And.intro (B i).2 hP.2)
    obtain ⟨ox,ox',oy,oy',px,px',py,py'⟩ := projected_interior S hh
    have hz := exterior_ordinate_gap S
    have hw : ((max (TopThreeFive.low C.tight 7) (projectedLow 7)+σ : ℚ) : ℝ) ≤ G.2 := by
      have hl := projected_offsets S hh 7 (by decide)
      push_cast [Rat.cast_max]
      have hf : (max (TopThreeFive.low C.tight 7 : ℝ) (projectedLow 7 : ℝ)) ≤ h := max_le (B 7).1 hl.1
      norm_num [Metric.σ]
      linarith only [hf,hz]
    interval_cases i
    · have hL : (↑(max (TopThreeFive.low C.tight 8) (max (TopThreeFive.low C.tight 7) (projectedLow 7)+σ)) : ℝ) ≤ G.2 := by
        rw [Rat.cast_max]
        exact max_le (B 8).1 hw
      exact by
        simpa [Chart.initialLow,Chart.initialHigh,hp,coordinates,Metric.physical] using And.intro hL (B 8).2
    · simpa [Chart.initialLow,Chart.initialHigh,hp,Rat.cast_max,Rat.cast_min,max_le_iff,le_min_iff,coordinates]
        using And.intro ⟨(B 9).1,ox⟩ ⟨(B 9).2,ox'⟩
    · cases hy : C.useUpperO
      · simpa [Chart.initialLow,Chart.initialHigh,hp,hy,Rat.cast_max,max_le_iff,coordinates]
          using And.intro ⟨(B 10).1,oy⟩ (B 10).2
      · simpa [Chart.initialLow,Chart.initialHigh,hp,hy,Rat.cast_max,Rat.cast_min,max_le_iff,le_min_iff,coordinates]
          using And.intro ⟨(B 10).1,oy⟩ ⟨(B 10).2,oy'⟩
    · simpa [Chart.initialLow,Chart.initialHigh,hp,Rat.cast_max,Rat.cast_min,max_le_iff,le_min_iff,coordinates]
        using And.intro ⟨(B 11).1,px⟩ ⟨(B 11).2,px'⟩
    · cases hy : C.useUpperP
      · simpa [Chart.initialLow,Chart.initialHigh,hp,hy,Rat.cast_max,max_le_iff,coordinates]
          using And.intro ⟨(B 12).1,py⟩ (B 12).2
      · simpa [Chart.initialLow,Chart.initialHigh,hp,hy,Rat.cast_max,Rat.cast_min,max_le_iff,le_min_iff,coordinates]
          using And.intro ⟨(B 12).1,py⟩ ⟨(B 12).2,py'⟩

end
end Heilbronn.Ten.SevenBoundary.SingleExterior.ThreeFive
