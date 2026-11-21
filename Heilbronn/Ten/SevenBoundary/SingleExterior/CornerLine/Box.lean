module

public import Heilbronn.Ten.SevenBoundary.SingleExterior.CornerLine.Factors
public import Heilbronn.Ten.SevenBoundary.SingleExterior.CornerLine.Spread
public import Heilbronn.Ten.SevenBoundary.SingleExterior.TopThreeFive.Box

/-! The rational box for the AB/EF line class. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SevenBoundary.SingleExterior.CornerLine

local notation "s" => (93/1000 : ℝ)

section
variable {a h b c d e f : ℝ} {G O P : Point}
local notation "z" => (TopThreeFive.coordinates a h b c d e f G O P)

theorem coordinate_gaps (S : Setting a h b c d e f G O P) (F : Placement a h b e f G O P) :
    2*s ≤ P.1-O.1 ∧ 2*s ≤ P.2-O.2 := by
  have hfb : b ≤ f := S.anchors.1.2.2.2.2.2.2.2.2.2.1
  exact ⟨by linarith only [F.bf_gap,mul_nonneg (sub_nonneg.mpr hfb) (sub_nonneg.mpr F.O_below.le)],
    by linarith only [F.ae_gap,mul_nonneg (sub_nonneg.mpr S.anchors.2.1) (sub_nonneg.mpr F.O_left.le)]⟩

theorem box (S : Setting a h b c d e f G O P) (F : Placement a h b e f G O P) : Box z := by
  have hB := TopThreeFive.common_box S
  have hg := (LongCaps.exterior_abscissa_lt S).le
  obtain ⟨hx,hy⟩ := coordinate_gaps S F
  intro i
  rcases i with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | i
  · exact hB 0
  · exact hB 1
  · exact hB 2
  · exact hB 3
  · exact hB 4
  · exact hB 5
  · exact ⟨(hB 6).1,by simpa [high,TopThreeFive.coordinates,Metric.physical] using hg⟩
  · exact hB 7
  · exact hB 8
  · refine ⟨(hB 9).1,?_⟩
    norm_num [high,TopThreeFive.coordinates,σ,Metric.σ]
    have hp : P.1 ≤ 1-(ell : ℝ) := by
      simpa [TopThreeFive.high,TopThreeFive.coordinates] using (hB 11).2
    linarith only [hp,hx]
  · refine ⟨(hB 10).1,?_⟩
    change O.2 ≤ ((1-3*σ : ℚ) : ℝ)
    norm_num [Metric.σ]
    linarith only [(TopThreeFive.interior_ordinates S).2,hy]
  · refine ⟨?_,(hB 11).2⟩
    have ho : (Metric.xMin : ℝ) ≤ O.1 := by
      exact (hB 9).1
    change ((Metric.xMin+2*σ : ℚ) : ℝ) ≤ P.1
    push_cast
    norm_num [Metric.σ]
    linarith only [ho,hx]
  · refine ⟨?_,(hB 12).2⟩
    have ho : (eta : ℝ) ≤ O.2 := (hB 10).1
    change ((eta+2*σ : ℚ) : ℝ) ≤ P.2
    push_cast
    norm_num [Metric.σ]
    linarith only [ho,hy]
  · simp [low, high, TopThreeFive.coordinates, Metric.low, Metric.high, Metric.physical]

end
end Heilbronn.Ten.SevenBoundary.SingleExterior.CornerLine
