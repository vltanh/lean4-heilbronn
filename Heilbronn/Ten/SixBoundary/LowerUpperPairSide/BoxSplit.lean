module

public import Heilbronn.Ten.IntervalCertificate

/-! Restrict a BIIR coordinate box on either side of a rational split. -/

@[expose] public section

namespace Heilbronn.Ten.IntervalCertificate

theorem Box.restrict_upper {b : Box} {x : ℕ → ℝ} (hb : b.Holds x) (i : ℕ) (v : ℚ)
    (hi : i < b.length) (hv : x i ≤ v) : Box.Holds (b.set i (b.lower i,v)) x := by
  intro j
  by_cases hj : j = i
  · subst j
    simpa only [Box.lower,Box.upper,List.getD_eq_getElem?_getD,List.getElem?_set_self hi,Option.getD_some]
      using And.intro (hb i).1 hv
  · simpa only [Box.lower,Box.upper,List.getD_eq_getElem?_getD,List.getElem?_set_ne (Ne.symm hj)] using hb j

theorem Box.restrict_lower {b : Box} {x : ℕ → ℝ} (hb : b.Holds x) (i : ℕ) (v : ℚ)
    (hi : i < b.length) (hv : (v : ℝ) ≤ x i) : Box.Holds (b.set i (v,b.upper i)) x := by
  intro j
  by_cases hj : j = i
  · subst j
    simpa only [Box.lower,Box.upper,List.getD_eq_getElem?_getD,List.getElem?_set_self hi,Option.getD_some]
      using And.intro hv (hb i).2
  · simpa only [Box.lower,Box.upper,List.getD_eq_getElem?_getD,List.getElem?_set_ne (Ne.symm hj)] using hb j

end Heilbronn.Ten.IntervalCertificate
