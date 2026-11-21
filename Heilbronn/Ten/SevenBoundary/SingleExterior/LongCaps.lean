module

public import Heilbronn.Ten.SevenBoundary.SingleExterior.LongCaps.Geometry
public import Heilbronn.Ten.SevenBoundary.SingleExterior.LongCaps.Tables

/-! All eight actual long triangles have doubled area below `69/100`. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SevenBoundary.SingleExterior.LongCaps

open SameUpperCap (capHull)

def Row.factors : Row → List Factor
  | .CDG => factorsCDG
  | .CDH => factorsCDH
  | .ABE => factorsABE
  | .ABF => factorsABF
  | .DGHlo => factorsDGHlo
  | .DGHhi => factorsDGHhi
  | .CGHlo => factorsCGHlo
  | .CGHhi => factorsCGHhi

theorem rows_valid (r : Row) : r.factors.all (Factor.valid r) = true := by
  cases r <;> decide +kernel

section
variable {a h b c d e f : ℝ} {G O P : Point}
local notation "z" => (Metric.physical a h b c d e f G)
local notation "V" => (capHull a h b c d e f G)

theorem row_false (S : Setting a h b c d e f G O P) (r : Row) (hh : h ≤ e)
    (hHalf : r.heightCondition G.1)
    (hm : 69/100 ≤ area r a h b c d e f G)
    (hd : r = .CGHhi → sarea (V 3) (V 6) (V 7) < 69/100) : False := by
  have hb := box_holds S hh r hHalf hm
  have hu := unit_mem (full_box hb)
  have hf : ∀ v ∈ r.factors, 0 ≤ (v.expr r).eval (unitCoordinates r z) := by
    intro v hv
    exact factor_nonneg S r hh hb hm hd (List.all_eq_true.mp (rows_valid r) v hv)
  cases r
  · exact rowCDG_false hu hf
  · exact rowCDH_false hu hf
  · exact rowABE_false hu hf
  · exact rowABF_false hu hf
  · exact rowDGHlo_false hu hf
  · exact rowDGHhi_false hu hf
  · exact rowCGHlo_false hu hf
  · exact rowCGHhi_false hu hf

theorem row_lt_of_height (S : Setting a h b c d e f G O P) (r : Row) (hh : h ≤ e)
    (hHalf : r.heightCondition G.1)
    (hd : r = .CGHhi → sarea (V 3) (V 6) (V 7) < 69/100) :
    area r a h b c d e f G < 69/100 := by
  by_contra! hm
  exact row_false S r hh hHalf hm hd

private theorem areas_of_lower_height (S : Setting a h b c d e f G O P) (hh : h ≤ e) :
    sarea (V 2) (V 3) (V 7) < 69/100 ∧
    sarea (V 3) (V 6) (V 7) < 69/100 ∧
    sarea (V 0) (V 1) (V 4) < 69/100 ∧
    sarea (V 1) (V 4) (V 5) < 69/100 ∧
    sarea (V 2) (V 6) (V 7) < 69/100 ∧
    sarea (V 2) (V 3) (V 6) < 69/100 ∧
    sarea (V 0) (V 1) (V 5) < 69/100 := by
  have hDGH : sarea (V 3) (V 6) (V 7) < 69/100 := by
    rcases le_total G.1 (1/2) with h | h
    · exact row_lt_of_height S .DGHlo hh h (by simp)
    · exact row_lt_of_height S .DGHhi hh h (by simp)
  have hCGH : sarea (V 2) (V 6) (V 7) < 69/100 := by
    rcases le_total G.1 (1/2) with h | h
    · exact row_lt_of_height S .CGHlo hh h (by simp)
    · exact row_lt_of_height S .CGHhi hh h (fun _ => hDGH)
  exact ⟨row_lt_of_height S .CDH hh trivial (by simp),hDGH,
    row_lt_of_height S .ABE hh trivial (by simp),(TopThreeFive.aef_bef_area S).2,hCGH,
    row_lt_of_height S .CDG hh trivial (by simp),row_lt_of_height S .ABF hh trivial (by simp)⟩

/-- The actual long triangles are below the capacity-two threshold in every height order. -/
theorem areas (S : Setting a h b c d e f G O P) :
    sarea (V 0) (V 4) (V 5) < 69/100 ∧
    sarea (V 2) (V 3) (V 7) < 69/100 ∧
    sarea (V 3) (V 6) (V 7) < 69/100 ∧
    sarea (V 0) (V 1) (V 4) < 69/100 ∧
    sarea (V 1) (V 4) (V 5) < 69/100 ∧
    sarea (V 2) (V 6) (V 7) < 69/100 ∧
    sarea (V 2) (V 3) (V 6) < 69/100 ∧
    sarea (V 0) (V 1) (V 5) < 69/100 := by
  refine ⟨(TopThreeFive.aef_bef_area S).1,?_⟩
  rcases le_total e h with h | h
  · exact areas_of_height S h
  · exact areas_of_lower_height S h

end
end Heilbronn.Ten.SevenBoundary.SingleExterior.LongCaps
