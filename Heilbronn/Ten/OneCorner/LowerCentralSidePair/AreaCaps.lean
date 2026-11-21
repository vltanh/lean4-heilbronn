module

public import Heilbronn.Ten.OneCorner.LowerCentralSidePair.CoordinateCaps
public import Heilbronn.Ten.OneCorner.LowerCentralSidePair.Domain

/-! Signed rational upper bounds from the coordinate box and the named actual side triangles. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.OneCorner.LowerCentralSidePair

open TwoLowerSideTop (coordinates physicalPoint)
open SignTrace Cover

inductive CapSource
  | box | unit | sidePair

def sideCap (t : Bracket) : Option ℚ :=
  if t = (0,2,8) then some (93/500)
  else if t = (2,3,8) then some (21/50)
  else if t = (1,3,4) then some (153/500)
  else if t = (2,3,9) then some (117/500)
  else if t = (2,8,9) then some (117/500)
  else if t = (3,8,9) then some (117/500)
  else none

def CapSource.check (src : CapSource) (t : Bracket) (sg : Bool) (cap : ℚ) : Bool :=
  match src with
  | .box => cornerCapOK t sg cap
  | .unit => Pentagon.labelsOK [t.1,t.2.1,t.2.2] && decide (1 ≤ cap)
  | .sidePair => (sideCap t).any (fun q => decide (q ≤ cap))

section
variable {h c d f : ℝ} {Y Z P Q R : Point}
local notation "V" => physicalPoint (coordinates h c d f Y Z P Q R)
local notation "H" => ((0,h) : Point)
local notation "C" => ((c,0) : Point)
local notation "D" => ((1,d) : Point)
local notation "F" => ((f,1) : Point)
local notation "s" => (93/1000 : ℝ)

private theorem caps (S : Core h c d f Y Z P Q R) :
    |sarea (0,0) C Q| ≤ 93/500 ∧ |sarea C D Q| ≤ 21/50 ∧ |sarea H D F| ≤ 153/500 ∧
    |sarea C D R| ≤ 117/500 ∧ |sarea C Q R| ≤ 117/500 ∧ |sarea D Q R| ≤ 117/500 := by
  have h1 : 0 ≤ c*Q.2 := mul_nonneg (S.anchors.2.2.2.1.trans_le S.anchors.2.2.2.2.1).le
    (show 0 ≤ Q.2 from (S.square 3).2.2.1)
  have hc : |sarea (0,0) C Q| ≤ 93/500 := by
    simp only [sarea,sub_zero,zero_mul,sub_zero,abs_of_nonneg h1]
    linarith only [S.side_bounds.2.2.2.1]
  have hu : sarea D C Q < 21/50 := S.side_bounds.2.2.2.2
  have hcap : |sarea C D Q| ≤ 21/50 := by
    rw [abs_of_neg S.rightQ,sarea_swap₁₂]
    linarith only [hu]
  have hdf : 0 < sarea H D F := by
    rw [← sarea_cycle]
    exact (central_quad S.anchors).1.2.2.1
  have hdf' : |sarea H D F| ≤ 153/500 := by
    rw [abs_of_pos hdf]
    unfold sarea
    nlinarith only [S.anchor_bounds.1,
      mul_nonneg (sub_nonneg.mpr S.anchors.2.1)
        (sub_nonneg.mpr (S.anchors.2.2.2.2.1.trans S.anchors.2.2.2.2.2.le))]
  have hA := S.signed 3 2 9 (by decide) (by decide) (by decide) S.innerC.1
  have hB := S.signed 2 8 9 (by decide) (by decide) (by decide) S.innerC.2.1
  have hC := S.signed 8 3 9 (by decide) (by decide) (by decide) S.innerC.2.2
  change s ≤ sarea D C R at hA
  change s ≤ sarea C Q R at hB
  change s ≤ sarea Q D R at hC
  have e := sarea_add_sarea_add_sarea D C Q R
  refine ⟨hc,hcap,hdf',?_,?_,?_⟩
  · rw [sarea_swap₁₂ D C,abs_neg,abs_of_pos S.innerC.1]
    linarith only [hB,hC,e,hu]
  · rw [abs_of_pos S.innerC.2.1]
    linarith only [hA,hC,e,hu]
  · rw [sarea_swap₁₂ Q D,abs_neg,abs_of_pos S.innerC.2.2]
    linarith only [hA,hB,e,hu]

private theorem cap_entry (S : Core h c d f Y Z P Q R) {t : Bracket} {q : ℚ}
    (h : sideCap t = some q) : |t.eval V| ≤ (q : ℝ) := by
  have all := caps S
  unfold sideCap at h
  split_ifs at h
  all_goals try contradiction
  all_goals
    subst t
    cases h
    norm_num [Bracket.eval,physicalPoint,coordinates]
    first
    | exact all.1
    | exact all.2.1
    | exact all.2.2.1
    | exact all.2.2.2.1
    | exact all.2.2.2.2.1
    | exact all.2.2.2.2.2

theorem Core.area_cap (S : Core h c d f Y Z P Q R) {t : Bracket} {sg : Bool}
    {cap : ℚ} {src : CapSource} (hc : src.check t sg cap = true) :
    sgArea sg (t.eval V) ≤ (cap : ℝ) := by
  cases src
  · exact S.corner_cap hc
  · simp only [CapSource.check,Bool.and_eq_true,decide_eq_true_eq] at hc
    obtain ⟨hl,_⟩ := Pentagon.labelsOK_sound hc.1
    have h := Nine.CornerFamilies.triangleArea_le_half_of_mem_unitSquare (V t.1) (V t.2.1) (V t.2.2)
      (S.square_physical ⟨t.1,hl _ (by simp)⟩) (S.square_physical ⟨t.2.1,hl _ (by simp)⟩)
      (S.square_physical ⟨t.2.2,hl _ (by simp)⟩)
    change |t.eval V|/2 ≤ 1/2 at h
    have h' : (1 : ℝ) ≤ (cap : ℝ) := by exact_mod_cast hc.2
    cases sg <;> simp only [sgArea,Bool.false_eq_true,ite_false,ite_true]
    · linarith only [h,h',neg_le_abs (t.eval V)]
    · linarith only [h,h',le_abs_self (t.eval V)]
  · rcases hs : sideCap t with _ | q
    · simp [CapSource.check,hs] at hc
    have h : q ≤ cap := by simpa [CapSource.check,hs] using hc
    have h' : (q : ℝ) ≤ (cap : ℝ) := by exact_mod_cast h
    have ha := (cap_entry S hs).trans h'
    exact (by cases sg; exact neg_le_abs _; exact le_abs_self _ : sgArea sg (t.eval V) ≤ |t.eval V|).trans ha

end

end Heilbronn.Ten.OneCorner.LowerCentralSidePair
