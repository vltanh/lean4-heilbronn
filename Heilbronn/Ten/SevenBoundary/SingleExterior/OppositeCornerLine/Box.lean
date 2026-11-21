module

public import Heilbronn.Ten.SevenBoundary.SingleExterior.OppositeCornerLine.Factors
public import Heilbronn.Ten.SevenBoundary.SingleExterior.OppositeCornerLine.Placement
public import Heilbronn.Ten.SevenBoundary.SingleExterior.TopThreeFive.Box

/-! The rational box for the CD/GH line class. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SevenBoundary.SingleExterior.OppositeCornerLine

local notation "s" => (93/1000 : ℝ)

section
variable {a h b c d e f : ℝ} {G O P : Point}
local notation "z" => (TopThreeFive.coordinates a h b c d e f G O P)

theorem box (S : Setting a h b c d e f G O P) (F : Placement h c d G O P) : Box z := by
  have hB := TopThreeFive.common_box S
  have hg := (LongCaps.exterior_abscissa_lt S).le
  have hx := F.xGap
  have hy := F.yGap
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
  · refine ⟨?_,(hB 10).2⟩
    have hp : (eta : ℝ) ≤ P.2 := (hB 12).1
    change ((eta+2*σ : ℚ) : ℝ) ≤ O.2
    push_cast
    norm_num [Metric.σ]
    linarith only [hp,hy]
  · refine ⟨?_,(hB 11).2⟩
    have ho : (Metric.xMin : ℝ) ≤ O.1 := by
      exact (hB 9).1
    change ((Metric.xMin+2*σ : ℚ) : ℝ) ≤ P.1
    push_cast
    norm_num [Metric.σ]
    linarith only [ho,hx]
  · refine ⟨(hB 12).1,?_⟩
    change P.2 ≤ ((1-3*σ : ℚ) : ℝ)
    norm_num [Metric.σ]
    linarith only [(TopThreeFive.interior_ordinates S).1,hy]
  · simp [low, high, TopThreeFive.coordinates, Metric.low, Metric.high, Metric.physical]

end
end Heilbronn.Ten.SevenBoundary.SingleExterior.OppositeCornerLine
