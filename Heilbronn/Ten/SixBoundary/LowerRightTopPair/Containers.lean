module

public import Heilbronn.Ten.SixBoundary.LowerRightTopPair.Setting
public import Heilbronn.Nine.C1.OneLower.EightHull

/-! The two endpoint containers and the first BRTT split. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerRightTopPair

open Nine.QuadrilateralHull
open Nine.C1OneLowerEightHull (not_triangularHull_quad)
open LowerUpperPairSide (pointAt cloud rightContainer)
open OneCorner.Pentagon (atLabels)

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "B" => ((b,0) : Point)
local notation "C" => ((c,0) : Point)
local notation "E" => ((1,e) : Point)
local notation "F" => ((f,1) : Point)
local notation "P" => X 0
local notation "Q" => X 1
local notation "R" => X 2
local notation "T" => X 3
local notation "W" => pointAt a h b c e f X
local notation "s" => (93/1000 : ℝ)

theorem Setting.top_alternatives (S : Setting a h b c e f X) :
    (InTriangle T E R F ∧ 3*s ≤ (1-e)*(1-f)) ∨
      (ConvexQuad E R T F ∧ 4*s ≤ (1-e)*(1-f)) := by
  obtain ⟨_,_,hh,_,_,hc,_,heh,_,hfc⟩ := S.anchors
  have hE := sub_pos.mpr (heh.trans_lt hh)
  have hF := sub_pos.mpr (hfc.trans_lt hc)
  have hcontainer : (sarea E F (1,1)) = -((1-e)*(1-f)) := by unfold sarea; ring
  have harea : triangleArea E F (1,1) = (1-e)*(1-f)/2 := by
    rw [triangleArea_eq,hcontainer,abs_neg,abs_of_pos (mul_pos hE hF)]
  have hhR : R ∈ convexHull ℝ ({E,F,(1,1)} : Set Point) := by
    rw [Set.insert_comm E F]
    exact mem_convexHull_of_inTriangle S.topR
  have hhT : T ∈ convexHull ℝ ({E,F,(1,1)} : Set Point) := by
    rw [Set.insert_comm E F]
    exact mem_convexHull_of_inTriangle S.topS
  have hm := S.domain.selection [3,4,8,9] (by decide) (by decide) (by decide)
  have hv : atLabels W [3,4,8,9] = ![E,F,R,T] := by funext i; fin_cases i <;> rfl
  rw [hv] at hm
  have hcuts := Nine.TypeII.fourPointEndpointLemma E F (1,1) R T hhR hhT
  rw [harea] at hcuts
  have hp : 0 < sarea F E R := S.topR.1
  have hq : 0 < sarea F E T := S.topS.1
  have hn : sarea F R T ≠ 0 := S.domain.nonzero (a := 4) (b := 8) (c := 9)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  rcases hn.lt_or_gt with hn | hn
  · have hRT : 0 < sarea R F T := by rw [sarea_swap₁₂]; exact neg_pos.mpr hn
    exact Or.inl ⟨⟨S.top_order,hRT,hq⟩,by linarith only [hm,hcuts.1]⟩
  · have hRT : 0 < sarea R T F := by rwa [sarea_cycle]
    have hTFE : 0 < sarea T F E := by rwa [← sarea_cycle]
    have hr : sarea E F R < 0 := by rw [sarea_swap₁₂]; exact neg_lt_zero.mpr hp
    have ht : sarea E F T < 0 := by rw [sarea_swap₁₂]; exact neg_lt_zero.mpr hq
    have hbound := hcuts.2 (not_triangularHull_quad S.top_order hRT hr ht)
    exact Or.inr ⟨⟨S.top_order,hRT,hTFE,hp⟩,by linarith only [hm,hbound]⟩

theorem Setting.right_container (S : Setting a h b c e f X) :
    C ∈ convexHull ℝ (rightContainer b e) ∧ Q ∈ convexHull ℝ (rightContainer b e) := by
  obtain ⟨ha,_,_,hb,hbc,hc,hae,_,_,_⟩ := S.anchors
  have he := ha.trans_le hae
  have hd : 0 < sarea E B (1,0) := by
    unfold sarea
    nlinarith only [mul_pos he (sub_pos.mpr (hbc.trans hc))]
  have hC : C ∈ convexHull ℝ (rightContainer b e) := mem_convexHull_of_sarea hd
    (by simp [sarea])
    (by unfold sarea; nlinarith only [mul_nonneg he.le (sub_nonneg.mpr hc.le)])
    (by unfold sarea; nlinarith only [mul_nonneg he.le (sub_nonneg.mpr hbc.le)])
  refine ⟨hC,convexHull_min ?_ (convex_convexHull ℝ _) (mem_convexHull_of_inTriangle S.right)⟩
  intro Y hy
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hy
  rcases hy with rfl | rfl | rfl
  · exact subset_convexHull ℝ _ (by simp [rightContainer])
  · exact hC
  · exact subset_convexHull ℝ _ (by simp [rightContainer])

theorem Setting.right_cost (S : Setting a h b c e f X) : 4*s ≤ e*(1-b) := by
  obtain ⟨ha,_,_,hb,hbc,hc,hae,_,_,_⟩ := S.anchors
  obtain ⟨hC,hQ⟩ := S.right_container
  have he := ha.trans_le hae
  have hd : 0 < sarea E B (1,0) := by unfold sarea; nlinarith only [mul_pos he (sub_pos.mpr (hbc.trans hc))]
  have hEBQ : 0 < sarea E B Q := by
    have hn : sarea E B Q ≠ 0 := S.domain.nonzero (a := 3) (b := 1) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    apply EightBoundary.positive_of_hull hQ _ hn
    intro Y hy
    simp only [rightContainer,Set.mem_insert_iff,Set.mem_singleton_iff] at hy
    rcases hy with rfl | rfl | rfl
    · simp [sarea_self₁₃]
    · simp [sarea_self₂₃]
    · exact hd.le
  have hBCQ : 0 < sarea B C Q := by
    unfold sarea
    nlinarith only [mul_pos (sub_pos.mpr hbc) (S.free_open 1).2.2.1]
  have hCQE : 0 < sarea C Q E := by
    have he' : 0 < sarea E C Q := S.right.1
    rwa [sarea_cycle]
  have hBEC : sarea B E C < 0 := by
    unfold sarea
    nlinarith only [mul_pos (sub_pos.mpr hbc) he]
  have hBEQ : sarea B E Q < 0 := by rw [sarea_swap₁₂]; exact neg_lt_zero.mpr hEBQ
  have hm := S.domain.selection [1,3,2,7] (by decide) (by decide) (by decide)
  have hv : atLabels W [1,3,2,7] = ![B,E,C,Q] := by funext i; fin_cases i <;> rfl
  rw [hv] at hm
  have hC' : C ∈ convexHull ℝ ({B,E,(1,0)} : Set Point) := by rw [Set.insert_comm B E]; exact hC
  have hQ' : Q ∈ convexHull ℝ ({B,E,(1,0)} : Set Point) := by rw [Set.insert_comm B E]; exact hQ
  have hh := (Nine.TypeII.fourPointEndpointLemma B E (1,0) C Q hC' hQ').2
    (not_triangularHull_quad hBCQ hCQE hBEC hBEQ)
  rw [triangleArea_eq,sarea_swap₁₂,abs_neg,abs_of_pos hd] at hh
  unfold sarea at hh
  nlinarith only [hm,hh]

theorem Setting.occupied_right_cost (S : Setting a h b c e f X) (hP : sarea B E P < 0) :
    (1457/250)*s ≤ e*(1-b) := by
  obtain ⟨hC,hQ⟩ := S.right_container
  obtain ⟨ha,_,_,hb,hbc,hc,hae,_,_,_⟩ := S.anchors
  have he := ha.trans_le hae
  have hd : sarea E B (1,0) = e*(1-b) := by unfold sarea; ring
  have ht : 0 < sarea E B (1,0) := by
    rw [hd]
    exact mul_pos he (sub_pos.mpr (hbc.trans hc))
  have hPos : 0 ≤ sarea E B P := by rw [sarea_swap₁₂]; linarith only [hP]
  have hB : 0 ≤ sarea B (1,0) P := by
    unfold sarea
    nlinarith only [mul_nonneg (sub_nonneg.mpr (hbc.trans hc).le) (S.free_open 0).2.2.1.le]
  have hE : 0 ≤ sarea (1,0) E P := by
    unfold sarea
    nlinarith only [mul_nonneg he.le (sub_nonneg.mpr (S.free_open 0).2.1.le)]
  have hh := mem_convexHull_of_sarea ht hB hE hPos
  have hm := S.domain.selection [3,1,2,7,6] (by decide) (by decide) (by decide)
  have hv : atLabels W [3,1,2,7,6] = ![E,B,C,Q,P] := by funext i; fin_cases i <;> rfl
  rw [hv] at hm
  have hf := Nine.TypeII.endpointTriangleTheorem E B (1,0) C Q P hC hQ hh
  rw [triangleArea_eq,abs_of_pos ht,hd] at hf
  have hcost : s ≤ Nine.TypeII.kEnd*(e*(1-b)) := by nlinarith only [hm,hf]
  have hsq := Real.sq_sqrt (by norm_num : 0 ≤ (2:ℝ))
  have hinv : (3+2*Real.sqrt 2)*Nine.TypeII.kEnd = 1 := by
    unfold Nine.TypeII.kEnd
    nlinarith only [hsq]
  have hscale := mul_le_mul_of_nonneg_left hcost (by positivity : 0 ≤ 3+2*Real.sqrt 2)
  rw [← mul_assoc,hinv,one_mul] at hscale
  have hroot : (707/500 : ℝ) < Real.sqrt 2 := (Real.lt_sqrt (by norm_num)).2 (by norm_num)
  linarith only [hscale,hroot]

theorem Setting.top_alternatives_with_lower_side (S : Setting a h b c e f X) :
    (InTriangle T E R F ∧ 3*s ≤ (1-e)*(1-f)) ∨
      (ConvexQuad E R T F ∧ 4*s ≤ (1-e)*(1-f) ∧ 0 < sarea B E P) := by
  rcases S.top_alternatives with hr | ⟨hq,htop⟩
  · exact Or.inl hr
  refine Or.inr ⟨hq,htop,?_⟩
  have hn : sarea B E P ≠ 0 := S.domain.nonzero (a := 1) (b := 3) (c := 6)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  apply lt_of_le_of_ne _ hn.symm
  apply le_of_not_gt
  intro hneg
  have hright := S.occupied_right_cost hneg
  obtain ⟨ha,_,hh,_,_,_,hae,heh,hbf,_⟩ := S.anchors
  obtain ⟨_,hb₀⟩ := lower_contacts_gt S.anchors S.clearance
  have he := (ha.trans_le hae).le
  have he₁ := (heh.trans_lt hh).le
  have hbU := mul_le_mul_of_nonneg_left (sub_le_sub_left hb₀.le 1) he
  have hfU := mul_le_mul_of_nonneg_left (sub_le_sub_left (hb₀.le.trans hbf) 1) (sub_nonneg.mpr he₁)
  nlinarith only [htop,hright,hbU,hfU]

end Heilbronn.Ten.SixBoundary.LowerRightTopPair
