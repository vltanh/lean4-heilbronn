module

public import Heilbronn.Ten.OneCorner.LowerCentralBothSides.Hull
public import Heilbronn.Ten.OneCorner.TwoLowerCentralTwoTop.GeometricEnds
public import Heilbronn.Ten.OneCorner.LowerCentralSidePair.ScalarAreas

/-! Triangle ceilings from the proved coordinate box and the occupied-side base bound. -/

@[expose] public section

noncomputable section

namespace Heilbronn.Ten.OneCorner.LowerCentralBothSides

open Cover SignTrace IntervalCertificate
open LowerCentralSidePair (valid areaIndex areaVars_index signedPoly signedPoly_eval)
open TwoLowerSideTop (coordinates physicalPoint)
open TwoLowerCentralTwoTop (cornerCapOK)

inductive CapSource
  | box
  | unit
  | sideBase

def CapSource.check (src : CapSource) (b : Box) (t : Bracket) (sg : Bool) (cap : ℚ) : Bool :=
  valid t && match src with
  | .box => cornerCapOK b t sg cap
  | .unit => decide (1 ≤ cap)
  | .sideBase => (t == (0,2,8) || t == (0,1,9)) && decide (21/50 ≤ cap)

section
variable {h c d f : ℝ} {Y Z P Q R : Point}
local notation "x" => coordinates h c d f Y Z P Q R
local notation "V" => physicalPoint x

theorem Core.corner_cap (_S : Core h c d f Y Z P Q R) {b : Box} (hb : b.Holds x)
    {t : Bracket} {sg : Bool} {cap : ℚ}
    (hc : cornerCapOK b t sg cap = true) : sgArea sg (t.eval V) ≤ (cap : ℝ) := by
  simp only [cornerCapOK,Bool.and_eq_true] at hc
  rw [← signedPoly_eval]
  exact (signedPoly t sg).le_of_corners hc.1 _ _ _ _ (fun i _ => hb i) hc.2

theorem Core.area_cap (S : Core h c d f Y Z P Q R) {b : Box} (hb : b.Holds x)
    {t : Bracket} {sg : Bool} {cap : ℚ} {src : CapSource}
    (hc : src.check b t sg cap = true) : sgArea sg (t.eval V) ≤ (cap : ℝ) := by
  simp only [CapSource.check,Bool.and_eq_true] at hc
  obtain ⟨hv,hc⟩ := hc
  have hs : sgArea sg (t.eval V) ≤ |t.eval V| := by
    cases sg
    · exact neg_le_abs _
    · exact le_abs_self _
  cases src
  · exact S.corner_cap hb hc
  · have h := (S.domain.area_vars (areaIndex t)).2
    rw [areaVars_index t hv] at h
    exact hs.trans (h.trans (by exact_mod_cast (decide_eq_true_eq.mp hc : (1 : ℚ) ≤ cap)))
  · simp only [Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq,decide_eq_true_eq] at hc
    have hu : (21/50 : ℝ) ≤ (cap : ℝ) := by
      have h : ((21/50 : ℚ) : ℝ) ≤ (cap : ℝ) := Rat.cast_le.mpr hc.2
      norm_num at h
      exact h
    apply hs.trans
    apply le_trans ?_ hu
    rcases hc.1 with rfl | rfl
    · change |sarea (0,0) (c,0) Q| ≤ 21/50
      have h : 0 < sarea (0,0) (c,0) Q := (S.corner_legs 3).2
      rw [abs_of_pos h]
      simpa [sarea] using S.right_base.le
    · change |sarea (0,0) (0,h) R| ≤ 21/50
      have h : sarea (0,0) (0,h) R < 0 := (S.corner_legs 4).1
      rw [abs_of_neg h]
      simpa [sarea] using S.left_base.le

end
end Heilbronn.Ten.OneCorner.LowerCentralBothSides
