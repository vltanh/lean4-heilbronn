module

public import Heilbronn.Ten.OneCorner.Pentagon.InnerQuadrilateral
public import Heilbronn.Ten.OneCorner.Pentagon.FactorGeometry
public import Heilbronn.Ten.OneCorner.Pentagon.CaseTypes

/-! Checking the endpoint, beyond, and inner-quadrilateral orientation deductions. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.OneCorner.Pentagon

open Cover SignTrace

def upperHeavyOK (tb : List SFact) (t : Bracket) (sg : Bool) (r : ℕ) : Implication → Bool
  | .beyond =>
    (t == (5,6,r) && sg == false && hasSign tb (0,5,r) true) ||
    (t == (5,7,r) && sg == true && hasSign tb (0,5,r) false)
  | .cluster =>
    (t == (0,3,r) && sg == true && hasSign tb (0,5,r) true && hasSign tb (2,3,r) true) ||
    (t == (0,4,r) && sg == true && hasSign tb (0,5,r) true && hasSign tb (2,4,r) true) ||
    (t == (0,4,r) && sg == false && hasSign tb (0,5,r) false && hasSign tb (1,4,r) false) ||
    (t == (0,3,r) && sg == false && hasSign tb (0,5,r) false && hasSign tb (1,3,r) false)
  | .cutD =>
    hasSign tb (0,3,7) true && hasSign tb (0,3,5) true && hasSign tb (0,3,6) true &&
    ((t == (0,3,r) && hasSign tb (1,3,r) sg) || (t == (1,3,r) && hasSign tb (0,3,r) sg))
  | .cutF =>
    hasSign tb (0,4,7) false && hasSign tb (0,4,5) false && hasSign tb (0,4,6) false &&
    t == (2,4,r) && hasSign tb (0,4,r) sg
  | _ => false

def innerOK (tb : List SFact) (t : Bracket) (sg : Bool) : Bool :=
  (t == (7,8,9) || t == (5,8,9) || t == (6,8,9)) &&
  hasSign tb (0,8,9) sg &&
    ((sg == false && hasSign tb (2,8,9) false &&
        hasSign tb (0,5,8) true && hasSign tb (0,5,9) false) ||
     (hasSign tb (0,7,8) true && hasSign tb (0,7,9) true &&
       hasSign tb (0,6,8) false && hasSign tb (0,6,9) false &&
       ((hasSign tb (0,5,8) true && hasSign tb (0,5,9) false) ||
        (hasSign tb (0,5,8) false && hasSign tb (0,5,9) true))))

def heavyImpOK (tb : List SFact) (t : Bracket) (sg : Bool) (rule : Implication) : Bool :=
  match rule with
  | .inner => innerOK tb t sg
  | rule => upperHeavyOK tb t sg 8 rule || upperHeavyOK tb t sg 9 rule

private theorem orient_equiv {a b : ℝ} (e : 0 < a ↔ 0 < b) (ha : a ≠ 0) (hb : b ≠ 0) (sg : Bool) :
    OrientHolds sg a ↔ OrientHolds sg b := by
  cases sg
  · have neg_eq {x : ℝ} (h : x ≠ 0) : x < 0 ↔ ¬ 0 < x := by
      rcases lt_or_gt_of_ne h with h | h
      · simp [h, h.not_gt]
      · simp [h, h.not_gt]
    change a < 0 ↔ b < 0
    rw [neg_eq ha, neg_eq hb, e]
  · exact e

section
variable {h c d f : ℝ} {X Y Z P Q : Point}
local notation "g" => coordinates h c d f X Y Z P Q
local notation "V" => physicalPoint g
local notation "W" => config h c d f ![X,Y,Z,P,Q]
local notation "O" => ((0,0) : Point)
local notation "H" => ((0,h) : Point)
local notation "C" => ((c,0) : Point)
local notation "D" => ((1,d) : Point)
local notation "F" => ((f,1) : Point)

theorem LowerCore.upperHeavy_sound (S : LowerCore h c d f X Y Z P Q)
    {tb : List SFact} (ht : AllHold (SFact.Holds V) tb)
    {t : Bracket} {sg : Bool} {rule : Implication} (r : Fin 2)
    (hc : upperHeavyOK tb t sg (8+r.val) rule = true) :
    SFact.Holds V (t.fact sg) := by
  let n := 8+r.val
  let R := W (upperIndex r)
  have e : V n = R := by fin_cases r <;> rfl
  have read {a b : ℕ} {v : Bool} (ok : hasSign tb (a,b,n) v = true) :
      OrientHolds v (sarea (V a) (V b) R) := by
    rw [← e]
    exact hasSign_sound ht ok
  have done {a b : ℕ} {v : Bool} (hv : OrientHolds v (sarea (V a) (V b) R)) :
      SFact.Holds V (Bracket.fact (a,b,n) v) := by
    apply Bracket.fact_intro
    change OrientHolds v (sarea (V a) (V b) (V n))
    rwa [e]
  cases rule <;> simp only [upperHeavyOK,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq] at hc
  all_goals try contradiction
  case beyond =>
    rcases hc with ⟨⟨rfl,rfl⟩,hy⟩ | ⟨⟨rfl,rfl⟩,hy⟩
    · exact done ((S.upper_rays r).1 (read hy)).2
    · exact done ((S.upper_rays r).2 (read hy)).2
  case cluster =>
    rcases hc with ((⟨⟨⟨rfl,rfl⟩,hy⟩,hcd⟩ | ⟨⟨⟨rfl,rfl⟩,hy⟩,hf⟩) | ⟨⟨⟨rfl,rfl⟩,hy⟩,hhf⟩) |
      ⟨⟨⟨rfl,rfl⟩,hy⟩,hd⟩
    · exact done ((S.cluster_right r (read hy)).1 (read hcd))
    · exact done ((S.cluster_right r (read hy)).2 (read hf))
    · have hfh : 0 < sarea F H R := by
        rw [sarea_swap₁₂ H F R, neg_pos]
        exact read hhf
      exact done ((S.cluster_left r (read hy)).1 hfh)
    · exact done ((S.cluster_left r (read hy)).2 (read hd))
  case cutD =>
    obtain ⟨⟨⟨hx,hy⟩,hz⟩,hs⟩ := hc
    have e := S.cut_d r (hasSign_sound ht hx) (hasSign_sound ht hy) (hasSign_sound ht hz)
    have nd := S.upper_nonzero (i := 0) (j := 2) (by decide) (by decide) (by decide) r
    have nh := S.upper_nonzero (i := 4) (j := 2) (by decide) (by decide) (by decide) r
    have e' := orient_equiv e nd nh sg
    rcases hs with ⟨rfl,hh⟩ | ⟨rfl,ho⟩
    · exact done (e'.2 (read hh))
    · exact done (e'.1 (read ho))
  case cutF =>
    obtain ⟨⟨⟨⟨hx,hy⟩,hz⟩,rfl⟩,ho⟩ := hc
    have e := S.cut_f r (hasSign_sound ht hx) (hasSign_sound ht hy) (hasSign_sound ht hz)
    have no := S.upper_nonzero (i := 0) (j := 3) (by decide) (by decide) (by decide) r
    have nc := S.upper_nonzero (i := 1) (j := 3) (by decide) (by decide) (by decide) r
    exact done ((orient_equiv e no nc sg).1 (read ho))

theorem Core.upperHeavy_sound (S : Core h c d f X Y Z P Q)
    {tb : List SFact} (ht : AllHold (SFact.Holds V) tb)
    {t : Bracket} {sg : Bool} {rule : Implication} (r : Fin 2)
    (hc : upperHeavyOK tb t sg (8+r.val) rule = true) :
    SFact.Holds V (t.fact sg) :=
  S.lowerCore.upperHeavy_sound ht r hc

private theorem LowerCore.inner_checked (S : LowerCore h c d f X Y Z P Q) (huv : Y.2 ≤ Y.1)
    {tb : List SFact} (ht : AllHold (SFact.Holds V) tb)
    {t : Bracket} {sg : Bool} (hc : innerOK tb t sg = true) :
    SFact.Holds V (t.fact sg) := by
  simp only [innerOK,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq] at hc
  obtain ⟨⟨hT,ho⟩,hC⟩ := hc
  have hsign : OrientHolds sg (sarea X P Q) ∧ OrientHolds sg (sarea Y P Q) ∧
      OrientHolds sg (sarea Z P Q) := by
    rcases hC with ⟨⟨⟨rfl,hcp⟩,hp⟩,hq⟩ | ⟨⟨⟨⟨hxp,hxq⟩,hzp⟩,hzq⟩,hy⟩
    · exact S.inner_corner (hasSign_sound ht hcp) (hasSign_sound ht hp) (hasSign_sound ht hq)
    · have hh : (0 < sarea O Y P ∧ sarea O Y Q < 0) ∨ (sarea O Y P < 0 ∧ 0 < sarea O Y Q) := by
        rcases hy with ⟨hp,hq⟩ | ⟨hp,hq⟩
        · exact Or.inl ⟨hasSign_sound ht hp,hasSign_sound ht hq⟩
        · exact Or.inr ⟨hasSign_sound ht hp,hasSign_sound ht hq⟩
      exact S.inner_between huv (hasSign_sound ht hxp) (hasSign_sound ht hxq)
        (hasSign_sound ht hzp) (hasSign_sound ht hzq) hh sg (hasSign_sound ht ho)
  rcases hT with (rfl | rfl) | rfl
  · exact Bracket.fact_intro _ _ hsign.1
  · exact Bracket.fact_intro _ _ hsign.2.1
  · exact Bracket.fact_intro _ _ hsign.2.2

theorem LowerCore.heavyImp_sound (S : LowerCore h c d f X Y Z P Q) (huv : Y.2 ≤ Y.1)
    {tb : List SFact} (ht : AllHold (SFact.Holds V) tb)
    {t : Bracket} {sg : Bool} {rule : Implication} (hc : heavyImpOK tb t sg rule = true) :
    SFact.Holds V (t.fact sg) := by
  cases rule <;> simp only [heavyImpOK,Bool.or_eq_true] at hc
  all_goals first
    | exact S.inner_checked huv ht hc
    | rcases hc with hc | hc
      · exact S.upperHeavy_sound ht 0 hc
      · exact S.upperHeavy_sound ht 1 hc

theorem Core.heavyImp_sound (S : Core h c d f X Y Z P Q) (huv : Y.2 ≤ Y.1)
    {tb : List SFact} (ht : AllHold (SFact.Holds V) tb)
    {t : Bracket} {sg : Bool} {rule : Implication} (hc : heavyImpOK tb t sg rule = true) :
    SFact.Holds V (t.fact sg) :=
  S.lowerCore.heavyImp_sound huv ht hc

end

end Heilbronn.Ten.OneCorner.Pentagon
