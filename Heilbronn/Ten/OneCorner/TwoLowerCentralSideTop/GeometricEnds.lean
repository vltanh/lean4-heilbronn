module

public import Heilbronn.Ten.OneCorner.TwoLowerCentralSideTop.Box
public import Heilbronn.Ten.OneCorner.LowerCentralSidePair.PositiveRelations
public import Heilbronn.Ten.OneCorner.TwoLowerCentralTwoTop.GeometricEnds

/-! Shared-central endpoint exclusions for either occupied side. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.OneCorner.TwoLowerCentralSideTop

open Cover SignTrace
open LowerCentralSidePair (Relation supportRate)
open TwoLowerSideTop (coordinates physicalPoint)
open Nine.SixBoundary (transpose)

abbrev pluckerConflict := TwoLowerCentralTwoTop.pluckerConflict

def centralEndpointOK (tb : List SFact) (right : Bool) (j : ℕ) (ps : List ℕ) : Bool :=
  if right then (Relation.supportQuad (0,3,j,2) ps false 2).premise tb
  else (Relation.supportQuad (0,4,j,1) ps true 2).premise tb

section
variable {h c d f : ℝ} {Y Z P Q R : Point} {m : Fin 6}
local notation "V" => physicalPoint (coordinates h c d f Y Z P Q R)

theorem Core.central_endpoint_false (S : Core h c d f Y Z P Q R m) {tb : List SFact}
    (ht : AllHold (SFact.Holds V) tb) {ps : List ℕ}
    (hc : centralEndpointOK tb (isRight m) (7+(sideIndex m).val) ps = true) : False := by
  let j := 7+(sideIndex m).val
  let T := (![P,Q,R] : Fin 3 → Point) (sideIndex m)
  have he : V j = T := by fin_cases m <;> rfl
  have h₀ := S.anchors.1.trans_le S.anchors.2.1
  have hc₀ := S.anchors.2.2.2.1.trans_le S.anchors.2.2.2.2.1
  cases hr : isRight m
  · have hSide := S.left_side hr
    have hread : (Relation.supportQuad (0,4,j,1) ps true 2).premise tb = true := by
      simpa [centralEndpointOK,hr,j] using hc
    have hb := S.domain.quad_support (a := 0) (b := 4) (c := j) (d := 1) (i := 2) ht hread
    change (supportRate 2 : ℝ)*(93/1000)*(sarea (0,0) (f,1) (0,h)-sarea (0,0) (V j) (0,h)) ≤
      sarea (0,0) (f,1) (V j)*sarea (0,0) (f,1) (0,h) at hb
    rw [he] at hb
    norm_num [supportRate,sarea] at hb
    have hbelow : T.1 < f := hSide.below
    have sq := S.upper_square (sideIndex m)
    have hor : f*T.2-T.1 ≤ f-T.1 := by
      nlinarith only [mul_nonneg S.anchors.2.2.2.1.le (sub_nonneg.mpr sq.2.2.2)]
    have hup := mul_le_mul_of_nonneg_right hor (mul_nonneg S.anchors.2.2.2.1.le h₀.le)
    have hpos := mul_pos h₀ (sub_pos.mpr hbelow)
    have hf : (897/1000 : ℝ) ≤ f := le_of_mul_le_mul_right (by nlinarith only [hb,hup]) hpos
    exact (not_le_of_gt S.contact_ceiling.2) hf
  · have hSide := S.right_side hr
    have hread : (Relation.supportQuad (0,3,j,2) ps false 2).premise tb = true := by
      simpa [centralEndpointOK,hr,j] using hc
    have hb := S.domain.quad_support (a := 0) (b := 3) (c := j) (d := 2) (i := 2) ht hread
    change (supportRate 2 : ℝ)*(93/1000)*(-sarea (0,0) (1,d) (c,0)-(-sarea (0,0) (V j) (c,0))) ≤
      (-sarea (0,0) (1,d) (V j))*(-sarea (0,0) (1,d) (c,0)) at hb
    rw [he] at hb
    norm_num [supportRate,sarea] at hb
    have hbelow : T.2 < d := hSide.below
    have sq := S.upper_square (sideIndex m)
    have hor : d*T.1-T.2 ≤ d-T.2 := by
      nlinarith only [mul_nonneg S.anchors.1.le (sub_nonneg.mpr sq.2.1)]
    have hup := mul_le_mul_of_nonneg_right hor (mul_nonneg S.anchors.1.le hc₀.le)
    have hpos := mul_pos hc₀ (sub_pos.mpr hbelow)
    have hd : (897/1000 : ℝ) ≤ d := le_of_mul_le_mul_right (by nlinarith only [hb,hup]) hpos
    exact (not_le_of_gt S.contact_ceiling.1) hd

end

end Heilbronn.Ten.OneCorner.TwoLowerCentralSideTop
