module

public import Heilbronn.Ten.OneCorner.CentralPairThreeCaps.InitialSigns
public import Heilbronn.Ten.OneCorner.LowerCentralSidePair.ScalarAreas

/-! Endpoint tables and the two actual side-base triangles in the three-cap domain. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.OneCorner.CentralPairThreeCaps

open TwoLowerSideTop (coordinates physicalPoint)
open LowerCentralSidePair (Domain CapSource Seed valid areaIndex areaVars areaVars_index signed_areaVars_index
  Endpoint.Holds signedPoly signedPoly_eval)
open Pentagon (labelsOK_sound labelsOK areaTriangleOK triangleCost)
open SignTrace Cover IntervalCertificate

def cornerCapOK (t : Bracket) (sg : Bool) (cap : ℚ) : Bool :=
  let p := signedPoly t sg
  p.multiaffine && (endpoints (fun i => (bounds i).1) (fun i => (bounds i).2) p.support).all
    (fun w => decide (p.cornerValue w ≤ cap))

def capCheck (src : CapSource) (t : Bracket) (sg : Bool) (cap : ℚ) : Bool :=
  match src with
  | .box => cornerCapOK t sg cap
  | .unit => labelsOK [t.1,t.2.1,t.2.2] && decide (1 ≤ cap)
  | .sidePair => (t == (0,2,7) || t == (0,1,9)) && decide (21/50 ≤ cap)

def seedCheck (src : Seed) (tb : List SFact) (value : ℚ) : Bool :=
  valid src.triangle && (match src with
    | .cost t sg inside => areaTriangleOK tb t sg inside && decide (value ≤ triangleCost inside.length)
    | .cap t sg cap => t.read tb == some sg && capCheck cap t sg value
    | .floor t sg => t.read tb == some sg && cornerCapOK t (!sg) (-value))

section
variable {h c d f : ℝ} {Y Z P Q R : Point}
local notation "z" => coordinates h c d f Y Z P Q R
local notation "V" => physicalPoint z

theorem Core.corner_cap (S : Core h c d f Y Z P Q R) {t : Bracket} {sg : Bool} {cap : ℚ}
    (hc : cornerCapOK t sg cap = true) :
    sgArea sg (t.eval V) ≤ (cap : ℝ) := by
  simp only [cornerCapOK,Bool.and_eq_true] at hc
  rw [← signedPoly_eval]
  exact (signedPoly t sg).le_of_corners hc.1 _ _ _ _ (fun i _ => S.base_box i) hc.2

theorem Core.area_cap (S : Core h c d f Y Z P Q R) {t : Bracket} {sg : Bool} {cap : ℚ} {src : CapSource}
    (hc : capCheck src t sg cap = true) : sgArea sg (t.eval V) ≤ (cap : ℝ) := by
  cases src
  · exact S.corner_cap hc
  · simp only [capCheck,Bool.and_eq_true,decide_eq_true_eq] at hc
    obtain ⟨hl,_⟩ := labelsOK_sound hc.1
    have h := Nine.CornerFamilies.triangleArea_le_half_of_mem_unitSquare (V t.1) (V t.2.1) (V t.2.2)
      (S.domain.square_physical ⟨_,hl _ (by simp)⟩) (S.domain.square_physical ⟨_,hl _ (by simp)⟩)
      (S.domain.square_physical ⟨_,hl _ (by simp)⟩)
    change |t.eval V|/2 ≤ 1/2 at h
    have h' : (1:ℝ) ≤ (cap : ℝ) := by exact_mod_cast hc.2
    cases sg <;> simp only [sgArea,Bool.false_eq_true,ite_false,ite_true]
    · linarith only [h,h',neg_le_abs (t.eval V)]
    · linarith only [h,h',le_abs_self (t.eval V)]
  · simp only [capCheck,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq,decide_eq_true_eq] at hc
    have h' : (21/50:ℝ) ≤ (cap : ℝ) := by
      have ht : ((21/50 : ℚ) : ℝ) ≤ (cap : ℝ) := by exact_mod_cast hc.2
      norm_num at ht
      exact ht
    have hP : 0 ≤ c*P.2 := mul_nonneg (S.anchors.2.2.2.1.trans_le S.anchors.2.2.2.2.1).le
      (show 0 ≤ P.2 from (S.square 2).2.2.1)
    have hR : 0 ≤ h*R.1 := mul_nonneg (S.anchors.1.trans_le S.anchors.2.1).le
      (show 0 ≤ R.1 from (S.square 4).1)
    rcases hc.1 with rfl | rfl <;> cases sg
    all_goals norm_num [sgArea,Bracket.eval,physicalPoint,coordinates,sarea] <;>
      first | linarith only [h',hP,S.right_bounds.2.2] | linarith only [h',hR,S.left_bounds.2.2]

theorem Core.seed_sound (S : Core h c d f Y Z P Q R) {tb : List SFact} (ht : AllHold (SFact.Holds V) tb)
    {b : Seed} {r : ℚ} (hc : seedCheck b tb r = true) :
    (b.endpoint r).Holds (areaVars V) := by
  cases b with
  | cost t sg inside =>
    simp only [seedCheck,Seed.triangle,Bool.and_eq_true,decide_eq_true_eq] at hc
    simp only [Seed.endpoint,Seed.triangle,LowerCentralSidePair.Endpoint.Holds,ite_true]
    rw [areaVars_index t hc.1]
    have hh : (r : ℝ) ≤ (triangleCost inside.length : ℝ) := by exact_mod_cast hc.2.2
    have ht' := S.domain.triangle_checked ht hc.2.1
    have hs := Pentagon.hasSign_sound ht (show Pentagon.hasSign tb t sg = true from
      by simp only [areaTriangleOK,Bool.and_eq_true] at hc; exact hc.2.1.1.2)
    exact hh.trans (by simpa only [sgArea_eq_abs hs] using ht')
  | cap t sg src =>
    simp only [seedCheck,Seed.triangle,Bool.and_eq_true,beq_iff_eq] at hc
    simp only [Seed.endpoint,Seed.triangle,LowerCentralSidePair.Endpoint.Holds,Bool.false_eq_true,ite_false]
    rw [← signed_areaVars_index t sg ht hc.1 hc.2.1]
    exact S.area_cap hc.2.2
  | floor t sg =>
    simp only [seedCheck,Seed.triangle,Bool.and_eq_true,beq_iff_eq] at hc
    simp only [Seed.endpoint,Seed.triangle,LowerCentralSidePair.Endpoint.Holds,ite_true]
    have hh := signed_areaVars_index t sg ht hc.1 hc.2.1
    have h := S.corner_cap hc.2.2
    rw [← hh]
    cases sg <;> norm_num [sgArea,Rat.cast_neg] at h ⊢ <;> linarith only [h]

end

end Heilbronn.Ten.OneCorner.CentralPairThreeCaps
