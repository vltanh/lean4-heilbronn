module

public import Heilbronn.Ten.OneCorner.LowerCentralThreeCaps.InitialSigns
public import Heilbronn.Ten.OneCorner.LowerCentralSidePair.PositiveRelations

/-! Five-point endpoint bounds and the shared-central exclusion. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.OneCorner.LowerCentralThreeCaps

open Cover SignTrace Nine.TypeII
open TwoLowerSideTop (coordinates physicalPoint)
open Pentagon (atLabels labelsOK labelsOK_sound hasSign hasSign_sound triangleInside triangleInside_sound)
open SidePairOppositeCentral (virtual_right virtual_left)
open Nine.QuadrilateralHull (ConvexQuad InQuad)

def endpointFloor : ℚ := (1457/250)*(93/1000)

def endpoint5OK (tb : List SFact) (right : Bool) (u w : ℕ) : Bool :=
  if right then
    labelsOK [3,0,2,u,w] && hasSign tb (0,3,u) false && hasSign tb (0,3,w) false
  else
    labelsOK [0,4,1,u,w] && hasSign tb (0,4,u) true && hasSign tb (0,4,w) true

private theorem endpoint_numeric {a : ℝ} (hd : (93/2000 : ℝ) ≤ kEnd*(a/2)) :
    (endpointFloor : ℝ) ≤ a := by
  have hr := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)
  have he : (3+2*Real.sqrt 2)*kEnd = 1 := by
    unfold kEnd
    nlinarith only [hr]
  have hn : 0 ≤ 3+2*Real.sqrt 2 := by positivity
  have hh := mul_le_mul_of_nonneg_left hd hn
  rw [← mul_assoc,he,one_mul] at hh
  have hroot : (707/500 : ℝ) < Real.sqrt 2 := (Real.lt_sqrt (by norm_num)).2 (by norm_num)
  norm_num [endpointFloor]
  linarith only [hh,hroot]

section
variable {h c d f : ℝ} {Y Z P Q R : Point}
local notation "V" => physicalPoint (coordinates h c d f Y Z P Q R)
local notation "O" => ((0,0) : Point)
local notation "H" => ((0,h) : Point)
local notation "C" => ((c,0) : Point)
local notation "D" => ((1,d) : Point)
local notation "F" => ((f,1) : Point)

theorem Core.endpoint5 (S : Core h c d f Y Z P Q R) {tb : List SFact}
    (ht : AllHold (SFact.Holds V) tb) {right : Bool} {u w : ℕ}
    (hc : endpoint5OK tb right u w = true) : (endpointFloor : ℝ) ≤ if right then d else f := by
  cases right
  · simp only [endpoint5OK,Bool.false_eq_true,ite_false,Bool.and_eq_true] at hc ⊢
    obtain ⟨hl,hn⟩ := labelsOK_sound hc.1.1
    have hm := S.domain.selection [0,4,1,u,w] (by simp) hl hn
    have he : atLabels V [0,4,1,u,w] = ![O,F,H,V u,V w] := by
      funext i; fin_cases i <;> rfl
    rw [he] at hm
    have hh : 0 ≤ sarea O F H := by
      simp only [sarea]
      nlinarith only [mul_nonneg S.anchors.2.2.2.1.le (S.anchors.1.trans_le S.anchors.2.1).le]
    have sq (i : ℕ) (hi : i ∈ [0,4,1,u,w]) : V i ∈ unitSquare :=
      S.domain.square_physical ⟨i,hl i hi⟩
    have hU := virtual_left S.anchors.2.2.2.1 (sq 1 (by simp)) hh
    have hu : 0 < sarea O F (V u) := hasSign_sound ht hc.1.2
    have hw : 0 < sarea O F (V w) := hasSign_sound ht hc.2
    have hM := endpointTriangleTheorem O F (0,1) H (V u) (V w) hU
      (virtual_left S.anchors.2.2.2.1 (sq _ (by simp)) hu.le)
      (virtual_left S.anchors.2.2.2.1 (sq _ (by simp)) hw.le)
    have ha : triangleArea O F (0,1) = f/2 := by
      rw [triangleArea_eq]
      have e : sarea O F (0,1) = f := by simp [sarea]
      rw [e,abs_of_pos S.anchors.2.2.2.1]
    exact endpoint_numeric (ha ▸ hm.trans hM)
  · simp only [endpoint5OK,ite_true,Bool.and_eq_true] at hc ⊢
    obtain ⟨hl,hn⟩ := labelsOK_sound hc.1.1
    have hm := S.domain.selection [3,0,2,u,w] (by simp) hl hn
    have he : atLabels V [3,0,2,u,w] = ![D,O,C,V u,V w] := by
      funext i; fin_cases i <;> rfl
    rw [he] at hm
    have hh : sarea O D C ≤ 0 := by
      simp only [sarea]
      nlinarith only [mul_nonneg S.anchors.1.le (S.anchors.2.2.2.1.trans_le S.anchors.2.2.2.2.1).le]
    have sq (i : ℕ) (hi : i ∈ [3,0,2,u,w]) : V i ∈ unitSquare :=
      S.domain.square_physical ⟨i,hl i hi⟩
    have hC := virtual_right S.anchors.1 (sq 2 (by simp)) hh
    have hu : sarea O D (V u) < 0 := hasSign_sound ht hc.1.2
    have hw : sarea O D (V w) < 0 := hasSign_sound ht hc.2
    have hM := endpointTriangleTheorem D O (1,0) C (V u) (V w) hC
      (virtual_right S.anchors.1 (sq _ (by simp)) hu.le)
      (virtual_right S.anchors.1 (sq _ (by simp)) hw.le)
    have ha : triangleArea D O (1,0) = d/2 := by
      rw [triangleArea_eq]
      have e : sarea D O (1,0) = d := by simp [sarea]
      rw [e,abs_of_pos S.anchors.1]
    exact endpoint_numeric (ha ▸ hm.trans hM)

theorem Core.shared_central_false (S : Core h c d f Y Z P Q R) {tb : List SFact}
    (ht : AllHold (SFact.Holds V) tb)
    (hc : (LowerCentralSidePair.Relation.supportQuad (0,4,9,1) [5,6] true 2).premise tb = true) : False := by
  have hs := S.domain.quad_support ht hc
  change (LowerCentralSidePair.supportRate 2 : ℝ)*(93/1000)*
    (sarea O F H-sarea O R H) ≤ sarea O F R*sarea O F H at hs
  norm_num [LowerCentralSidePair.supportRate,sarea] at hs
  have h₀ := S.anchors.1.trans_le S.anchors.2.1
  have hf := S.anchors.2.2.2.1
  have hR : R ∈ unitSquare := S.square 4
  have hr : 0 < h*(f-R.1) := mul_pos h₀ (sub_pos.mpr S.side_coordinates.2.2.1)
  have he : f*R.2-R.1 ≤ f-R.1 := by
    nlinarith only [mul_le_mul_of_nonneg_left hR.2.2.2 hf.le]
  have hn : (897/1000 : ℝ)*(h*(f-R.1)) ≤ f*(h*(f-R.1)) := by
    nlinarith only [hs,mul_le_mul_of_nonneg_right he (mul_nonneg hf.le h₀.le)]
  have hb := le_of_mul_le_mul_right hn hr
  linarith only [hb,S.contacts.highf]

end

end Heilbronn.Ten.OneCorner.LowerCentralThreeCaps
