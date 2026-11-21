module

public import Heilbronn.Ten.OneCorner.LowerCentralThreeCaps.EndpointGeometry
public import Heilbronn.Ten.OneCorner.CentralPairThreeCaps.PhysicalTerminal

/-! Actual area costs and the two types of coordinate projections. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.OneCorner.LowerCentralThreeCaps

open Cover SignTrace
open TwoLowerSideTop (coordinates physicalPoint)
open Pentagon (triangleCost areaTriangleOK)

def legAxis (horizontal : Bool) : ℕ := if horizontal then 1 else 0

def legBracket (horizontal : Bool) (label : ℕ) : Bracket :=
  (0,if horizontal then 2 else 1,label)

def legInRange (horizontal : Bool) (label : ℕ) : Bool :=
  label == (if horizontal then 4 else 3) || decide (5 ≤ label ∧ label < 10)

def legIndex (horizontal : Bool) (label : ℕ) : ℕ :=
  4+2*(label-5)+(if horizontal then 1 else 0)

def legCoordinate (x : ℕ → ℝ) (horizontal : Bool) (label : ℕ) : ℝ :=
  if label < 5 then 1 else x (legIndex horizontal label)

def legOK (tb : List SFact) (horizontal : Bool) (label : ℕ) (ps : List ℕ) : Bool :=
  legInRange horizontal label && areaTriangleOK tb (legBracket horizontal label) horizontal ps

section
variable {h c d f : ℝ} {Y Z P Q R : Point}
local notation "x" => coordinates h c d f Y Z P Q R
local notation "V" => physicalPoint x
local notation "D" => ((1,d) : Point)
local notation "F" => ((f,1) : Point)

theorem coordinates_mem_of (ha : C1Anchors h c d f)
    (hs : ∀ i, (![Y,Z,P,Q,R] : Fin 5 → Point) i ∈ unitSquare) (i : ℕ) : x i ∈ Set.Icc (0:ℝ) 1 := by
  have hY : Y ∈ unitSquare := hs 0
  have hZ : Z ∈ unitSquare := hs 1
  have hP : P ∈ unitSquare := hs 2
  have hQ : Q ∈ unitSquare := hs 3
  have hR : R ∈ unitSquare := hs 4
  rcases i with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | i
  · exact ⟨(ha.1.trans_le ha.2.1).le,ha.2.2.1.le⟩
  · exact ⟨(ha.2.2.2.1.trans_le ha.2.2.2.2.1).le,ha.2.2.2.2.2.le⟩
  · exact ⟨ha.1.le,ha.2.1.trans ha.2.2.1.le⟩
  · exact ⟨ha.2.2.2.1.le,ha.2.2.2.2.1.trans ha.2.2.2.2.2.le⟩
  · exact ⟨hY.1,hY.2.1⟩
  · exact ⟨hY.2.2.1,hY.2.2.2⟩
  · exact ⟨hZ.1,hZ.2.1⟩
  · exact ⟨hZ.2.2.1,hZ.2.2.2⟩
  · exact ⟨hP.1,hP.2.1⟩
  · exact ⟨hP.2.2.1,hP.2.2.2⟩
  · exact ⟨hQ.1,hQ.2.1⟩
  · exact ⟨hQ.2.2.1,hQ.2.2.2⟩
  · exact ⟨hR.1,hR.2.1⟩
  · exact ⟨hR.2.2.1,hR.2.2.2⟩
  · norm_num [coordinates]

theorem Core.coordinates_mem (S : Core h c d f Y Z P Q R) (i : ℕ) : x i ∈ Set.Icc (0:ℝ) 1 :=
  coordinates_mem_of S.anchors S.square i

theorem leg_cost_of (dom : LowerCentralSidePair.Domain V) {tb : List SFact}
    (ht : AllHold (SFact.Holds V) tb) {horizontal : Bool} {label : ℕ} {ps : List ℕ}
    (hc : legOK tb horizontal label ps = true) :
    (triangleCost ps.length : ℝ) ≤ x (legAxis horizontal) * legCoordinate x horizontal label := by
  simp only [legOK,Bool.and_eq_true] at hc
  have hs := dom.triangle_checked ht hc.2
  have hl := hc.1
  simp only [legInRange,Bool.or_eq_true,beq_iff_eq,decide_eq_true_eq] at hl
  cases horizontal <;> simp only [Bool.false_eq_true,ite_false,ite_true] at hl
  all_goals
    rcases hl with rfl | ⟨hl₁,hl₂⟩
    · simpa [legAxis,legCoordinate,legIndex,legBracket,coordinates,physicalPoint,Bracket.eval,sgArea,sarea] using hs
    · interval_cases label <;>
        simpa [legAxis,legCoordinate,legIndex,legBracket,coordinates,physicalPoint,Bracket.eval,sgArea,sarea] using hs

theorem Core.leg_cost (S : Core h c d f Y Z P Q R) {tb : List SFact}
    (ht : AllHold (SFact.Holds V) tb) {horizontal : Bool} {label : ℕ} {ps : List ℕ}
    (hc : legOK tb horizontal label ps = true) :
    (triangleCost ps.length : ℝ) ≤ x (legAxis horizontal) * legCoordinate x horizontal label :=
  leg_cost_of S.domain ht hc

theorem Core.top_products (S : Core h c d f Y Z P Q R) {tb : List SFact}
    (ht : AllHold (SFact.Holds V) tb) {ps : List ℕ}
    (hc : areaTriangleOK tb (3,4,8) false ps = true) :
    (triangleCost ps.length : ℝ) ≤ (1-d)*(Q.1-f) ∧
      (triangleCost ps.length : ℝ) ≤ (1-f)*(Q.2-d) := by
  have hs := S.domain.triangle_checked ht hc
  change (triangleCost ps.length : ℝ) ≤ -sarea D F Q at hs
  have hw : Q ∈ unitSquare := S.square 3
  have hd := sub_nonneg.mpr (S.anchors.2.1.trans S.anchors.2.2.1.le)
  have hf := sub_nonneg.mpr (S.anchors.2.2.2.2.1.trans S.anchors.2.2.2.2.2.le)
  unfold sarea at hs
  exact ⟨by nlinarith only [hs,mul_nonneg hf (sub_nonneg.mpr hw.2.2.2)],
    by nlinarith only [hs,mul_nonneg hd (sub_nonneg.mpr hw.2.1)]⟩

theorem Core.cap_side_slacks (S : Core h c d f Y Z P Q R) :
    93/1000 ≤ P.1-c ∧ 93/1000 ≤ d-P.2 ∧
      93/1000 ≤ f-R.1 ∧ 93/1000 ≤ R.2-h := by
  obtain ⟨px,py,rx,ry⟩ := S.side_coordinates
  have hP : P ∈ unitSquare := S.square 2
  have hR : R ∈ unitSquare := S.square 4
  have hc' := right_point_signed S.clearance 2 S.rightP
  have hm : (93/2000 : ℝ) ≤ minTriangleArea (config c h f d (Nine.SixBoundary.transpose ∘ ![Y,Z,P,Q,R])) := by
    rw [minTriangleArea_transpose h c d f ![Y,Z,P,Q,R]]
    exact S.clearance
  have hr := right_point_signed hm 4 (inCell_transpose S.leftR)
  change 93/1000 ≤ sarea D (c,0) P at hc'
  change 93/1000 ≤ sarea (1,f) (h,0) (Nine.SixBoundary.transpose R) at hr
  simp only [sarea,Nine.SixBoundary.transpose] at hc' hr
  have hd₀ := S.anchors.1.le
  have hf₀ := S.anchors.2.2.2.1.le
  have hd₁ := S.anchors.2.1.trans S.anchors.2.2.1.le
  have hf₁ := S.anchors.2.2.2.2.1.trans S.anchors.2.2.2.2.2.le
  have hc₀ := (S.anchors.2.2.2.1.trans_le S.anchors.2.2.2.2.1).le
  have hh₀ := (S.anchors.1.trans_le S.anchors.2.1).le
  have hc₁ := S.anchors.2.2.2.2.2.le
  have hh₁ := S.anchors.2.2.1.le
  refine ⟨?_,?_,?_,?_⟩
  · nlinarith only [hc',mul_le_mul_of_nonneg_right hd₁ (sub_nonneg.mpr px.le),mul_nonneg (sub_nonneg.mpr hc₁) hP.2.2.1]
  · nlinarith only [hc',mul_nonneg hd₀ (sub_nonneg.mpr hP.2.1),mul_nonneg hc₀ (sub_nonneg.mpr py.le)]
  · nlinarith only [hr,mul_nonneg hf₀ (sub_nonneg.mpr hR.2.2.2),mul_nonneg hh₀ (sub_nonneg.mpr rx.le)]
  · nlinarith only [hr,mul_le_mul_of_nonneg_right hf₁ (sub_nonneg.mpr ry.le),mul_nonneg (sub_nonneg.mpr hh₁) hR.1]

end

end Heilbronn.Ten.OneCorner.LowerCentralThreeCaps
