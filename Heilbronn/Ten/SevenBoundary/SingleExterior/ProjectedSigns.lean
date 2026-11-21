module

public import Heilbronn.Ten.SevenBoundary.SingleExterior.ProjectedSigns.Geometry

/-! The complete inward-secondary sign chamber for the missing top contact. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SevenBoundary.SingleExterior.ProjectedSigns

open Cover SignTrace
open SameUpperCap (capHull)
open EightBoundary (lineWord)

section
variable {a h b c d e f : ℝ} {G O P : Point}
local notation "u" => (TopThreeFive.coordinates a h b c d e f G O P)
local notation "W" => (TopThreeFive.realPoint u)
local notation "V" => (capHull a h b c d e f G)

private theorem table_false (ge : Bool) (S : Setting a h b c d e f G O P)
    (F : CornerLine.Placement a h b e f G O P) (hx : O.1 ≤ b) (hb : Box ge u)
    (hh₀ : ge=false → h≤e) (hh₁ : ge=true → e≤h)
    (ht : AllHold (SFact.Holds W) initialSigns) : False := by
  have check := sign_checked ge
  unfold signCheck at check
  rcases he : applyTrace initialSigns trace with _ | signs
  · simp [he] at check
  simp only [he,List.all_eq_true] at check
  have hs := applyTrace_sound ht he
  have hv : ∀ f ∈ factors ge, 0 ≤ (f.expr ge).eval (unitCoordinates ge u) :=
    fun f hf => factor_nonneg S F hx hb hh₀ hh₁ hs (check f hf)
  cases ge
  · exact rowHLE_false (unit_mem hb) hv
  · exact rowHGE_false (unit_mem hb) hv

theorem excluded (S : Setting a h b c d e f G O P) (F : CornerLine.Placement a h b e f G O P)
    (hw : ∀ i, lineWord V O P i = arcWord 5 3 i)
    (H : ProjectedChamber.Signs a h b c d e f G O P) : False := by
  rcases le_total b O.1 with hb | hb
  · exact ProjectedChamber.excluded_of_abscissa S H F.O_left F.O_below hb
  have ht := initial_hold S F hw H
  rcases le_total h e with hh | hh
  · exact table_false false S F hb (hle_box S) (fun _ => hh) (by simp) ht
  · exact table_false true S F hb (hge_box S F H hh) (by simp) (fun _ => hh) ht

end
end Heilbronn.Ten.SevenBoundary.SingleExterior.ProjectedSigns
