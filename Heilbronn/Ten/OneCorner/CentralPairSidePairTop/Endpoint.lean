module

public import Heilbronn.Ten.OneCorner.CentralPairSidePairTop.InitialSigns
public import Heilbronn.Nine.TypeII.TypeIICompletion.Capacity

/-! The six selected points below OD have four exposed hull vertices. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.OneCorner.CentralPairSidePairTop

open SidePairOppositeCentral (anchorSigns rightSigns virtual_right)
open TwoLowerSideTop (coordinates physicalPoint)
open Nine.CornerFamilies (nontriangularHullLemma_affine)
open Nine.TypeIICompletion (inClosed_of_mem_hull)

local notation "s" => (93/1000 : ℝ)

theorem pos_on_triangle_hull {A B C U W T : Point}
    (ht : T ∈ convexHull ℝ ({A,B,C} : Set Point))
    (a : 0 < sarea U W A) (b : 0 < sarea U W B) (c : 0 < sarea U W C) :
    0 < sarea U W T := by
  obtain ⟨u,v,w,hu,hv,hw,hsum,rfl⟩ := exists_bary_of_mem_convexHull ht
  have e : sarea U W (u*A.1+v*B.1+w*C.1,u*A.2+v*B.2+w*C.2) =
      u*sarea U W A+v*sarea U W B+w*sarea U W C := by
    unfold sarea
    linear_combination ((W.1-U.1)*U.2-(W.2-U.2)*U.1)*hsum
  rw [e]
  by_cases p : 0 < u
  · exact add_pos_of_pos_of_nonneg (add_pos_of_pos_of_nonneg (mul_pos p a) (mul_nonneg hv b.le))
      (mul_nonneg hw c.le)
  · by_cases q : 0 < v
    · exact add_pos_of_pos_of_nonneg (add_pos_of_nonneg_of_pos (mul_nonneg hu a.le) (mul_pos q b))
        (mul_nonneg hw c.le)
    · have r : 0 < w := by linarith only [hsum,le_of_not_gt p,le_of_not_gt q]
      exact add_pos_of_nonneg_of_pos (add_nonneg (mul_nonneg hu a.le) (mul_nonneg hv b.le)) (mul_pos r c)

section
variable {h c d f : ℝ} {Y Z P Q R : Point}
local notation "O" => ((0,0) : Point)
local notation "C" => ((c,0) : Point)
local notation "D" => ((1,d) : Point)
local notation "W" => (![O,D,C,P,Q,Y] : Fin 6 → Point)
local notation "V" => physicalPoint (coordinates h c d f Y Z P Q R)

theorem SideCore.endpoint_height (S : SideCore h c d f Y Z P Q R)
    (hCD : 0 < sarea C D Y) (hy : sarea O D Y < 0) :
    9*s < d := by
  have ⟨hd,hdh,hh,hf,hfc,hc⟩ := S.anchors
  have hc₀ := hf.trans_le hfc
  have hp : P ∈ unitSquare := S.square 2
  have hq : Q ∈ unitSquare := S.square 3
  have hyS : Y ∈ unitSquare := S.square 0
  have p := rightSigns S.anchors hp S.rightP
  have q := rightSigns S.anchors hq S.rightQ
  have hPy : P.2 < d := (right_point_coordinates S.anchors hp S.rightP).1
  have hQy : Q.2 < d := (right_point_coordinates S.anchors hq S.rightQ).1
  have hYy : Y.2 < d := by
    unfold sarea at hy
    linarith only [hy,mul_nonneg hd.le (sub_nonneg.mpr hyS.2.1)]
  have positive (T : Point) (hx : s ≤ h*T.1) (hy : s ≤ c*T.2) : 0 < T.1 ∧ 0 < T.2 :=
    ⟨pos_of_mul_pos_right (lt_of_lt_of_le (by norm_num) hx) (hd.trans_le hdh).le,
      pos_of_mul_pos_right (lt_of_lt_of_le (by norm_num) hy) hc₀.le⟩
  have p0 := positive P (S.legs 2).1 (S.legs 2).2
  have q0 := positive Q (S.legs 3).1 (S.legs 3).2
  have y0 := positive Y (S.legs 0).1 (S.legs 0).2
  have hY : InTriangle Y O C D := ⟨(S.leg_signs 0).2,hCD,by
    rw [sarea_swap₁₂]
    exact neg_pos.mpr hy⟩
  have hArea : 0 < sarea D C P := lt_of_lt_of_le (by norm_num) S.outerCost
  have cpo : 0 < sarea C P O := by
    rw [sarea_cycle O C P]
    exact (S.leg_signs 2).2
  have cpd : 0 < sarea C P D := by rwa [sarea_cycle D C P]
  have cpy : 0 ≤ sarea C P Y := by
    apply EightBoundary.sarea_nonneg_of_hull (mem_convexHull_of_inTriangle hY)
    intro U hu
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hu
    rcases hu with rfl | rfl | rfl
    · exact cpo.le
    · rw [sarea_self₁₃]
    · exact cpd.le
  have uq : sarea D C Q < sarea D C P := by
    have hsum := sarea_add_sarea_add_sarea D C P Q
    linarith only [hsum,S.innerC.2.1,S.innerC.2.2]
  have expos (i : Fin 6) (hi : i.val < 4) :
      ∃ U L : Point, sarea U L (W i) = 0 ∧ ∀ j : Fin 6, j ≠ i → 0 < sarea U L (W j) := by
    fin_cases i
    · refine ⟨(0,1),O,by simp [sarea],?_⟩
      intro j hj
      fin_cases j
      · exact (hj rfl).elim
      all_goals norm_num [sarea]
      all_goals first | exact hc₀ | exact p0.1 | exact q0.1 | exact y0.1
    · refine ⟨D,(0,d),by simp [sarea],?_⟩
      intro j hj
      fin_cases j
      · simpa [sarea] using hd
      · exact (hj rfl).elim
      · simpa [sarea] using hd
      · change 0 < sarea D (0,d) P
        unfold sarea
        linarith only [hPy]
      · change 0 < sarea D (0,d) Q
        unfold sarea
        linarith only [hQy]
      · change 0 < sarea D (0,d) Y
        unfold sarea
        linarith only [hYy]
    · let B : Point := (c-P.1,-P.2)
      have e (T : Point) : sarea B C T = sarea O C T+sarea C P T := by unfold B sarea; ring
      refine ⟨B,C,by change sarea B C C = 0; rw [sarea_self₂₃],?_⟩
      intro j hj
      fin_cases j
      · change 0 < sarea B C O
        rw [e,sarea_self₁₃,zero_add]
        exact cpo
      · change 0 < sarea B C D
        rw [e]
        exact add_pos (anchorSigns S.anchors).ocd cpd
      · exact (hj rfl).elim
      · change 0 < sarea B C P
        rw [e,sarea_self₂₃,add_zero]
        exact (S.leg_signs 2).2
      · change 0 < sarea B C Q
        rw [e]
        exact add_pos (S.leg_signs 3).2 S.innerC.2.1
      · change 0 < sarea B C Y
        rw [e]
        exact add_pos_of_pos_of_nonneg (S.leg_signs 0).2 cpy
    · let B : Point := (P.1-(1-c),P.2-d)
      have e (T : Point) : sarea B P T = sarea C D T-sarea C D P := by unfold B sarea; ring
      have negative : sarea C D P < 0 := S.rightP
      have oc : 0 < sarea C D O := by rw [sarea_cycle O C D]; exact (anchorSigns S.anchors).ocd
      refine ⟨B,P,by change sarea B P P = 0; rw [sarea_self₂₃],?_⟩
      intro j hj
      fin_cases j
      · change 0 < sarea B P O
        rw [e]
        linarith only [oc,negative]
      · change 0 < sarea B P D
        rw [e,sarea_self₂₃]
        exact sub_pos.mpr negative
      · change 0 < sarea B P C
        rw [e,sarea_self₁₃]
        exact sub_pos.mpr negative
      · exact (hj rfl).elim
      · change 0 < sarea B P Q
        rw [e,sarea_swap₁₂ D C Q,sarea_swap₁₂ D C P]
        linarith only [uq]
      · change 0 < sarea B P Y
        rw [e]
        linarith only [hCD,negative]
    · norm_num at hi
    · norm_num at hi
  have nontri (i j k : Fin 6) : convexHull ℝ (Set.range W) ≠
      convexHull ℝ ({W i,W j,W k} : Set Point) := by
    intro he
    have missing : ∀ i j k : Fin 6, ∃ t : Fin 6, t.val < 4 ∧ t ≠ i ∧ t ≠ j ∧ t ≠ k := by decide +kernel
    obtain ⟨t,ht,ni,nj,nk⟩ := missing i j k
    obtain ⟨U,L,zero,positives⟩ := expos t ht
    have g := subset_convexHull ℝ (Set.range W) (Set.mem_range_self t)
    rw [he] at g
    exact (pos_on_triangle_hull g (positives i ni.symm) (positives j nj.symm) (positives k nk.symm)).ne' zero
  have members (i : Fin 6) : W i ∈ convexHull ℝ ({D,O,(1,0)} : Set Point) := by
    fin_cases i
    · exact subset_convexHull ℝ _ (by simp)
    · exact subset_convexHull ℝ _ (by simp)
    · change C ∈ convexHull ℝ ({D,O,(1,0)} : Set Point)
      apply virtual_right hd (by exact ⟨hc₀.le,hc.le,le_rfl,zero_le_one⟩)
      unfold sarea
      linarith only [mul_nonneg hd.le hc₀.le]
    · exact virtual_right hd hp p.od.le
    · exact virtual_right hd hq q.od.le
    · exact virtual_right hd hyS hy.le
  have area : sarea D O (1,0) = d := by unfold sarea; ring
  have cost := nontriangularHullLemma_affine (n := 6) (by decide) W D O (1,0)
    (area.symm ▸ hd.ne') (fun i => inClosed_of_mem_hull (members i)) ⟨1,rfl⟩ ⟨0,rfl⟩ nontri
  have select := S.domain.selection [0,3,2,7,8,5] (by decide) (by decide) (by decide)
  have equal : Pentagon.atLabels V [0,3,2,7,8,5] = W := by funext i; fin_cases i <;> rfl
  rw [equal] at select
  rw [triangleArea_eq,area,abs_of_pos hd] at cost
  linarith only [cost,select]

theorem Core.endpoint_height (S : Core h c d f Y Z P Q R) (hy : sarea O D Y < 0) :
    9*s < d := S.toSideCore.endpoint_height S.centralY.2.1 hy

end

end Heilbronn.Ten.OneCorner.CentralPairSidePairTop
