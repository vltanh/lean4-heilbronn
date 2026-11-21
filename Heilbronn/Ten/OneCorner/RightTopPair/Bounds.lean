module

public import Heilbronn.Ten.OneCorner.RightTopPair.Geometry
public import Heilbronn.Ten.Hulls.MonotoneChainSix
public import Heilbronn.Ten.OneCorner.SidePairOppositeCentral.InitialGeometry

/-! The fixed coordinate bounds and occupied-turn bounds for the nested top pair. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.OneCorner.RightTopPair

open TwoLowerSideTop (coordinates physicalPoint)

variable {h c d f : ℝ} {Y Z P Q R : Point}
local notation "O" => ((0,0) : Point)
local notation "H" => ((0,h) : Point)
local notation "C" => ((c,0) : Point)
local notation "D" => ((1,d) : Point)
local notation "F" => ((f,1) : Point)
local notation "W" => (![Y,Z,P,Q,R] : Fin 5 → Point)
local notation "V" => physicalPoint (coordinates h c d f Y Z P Q R)
local notation "s" => (93/1000 : ℝ)
local notation "M" => (907/1000 : ℝ)
local notation "d₀" => (93/250 : ℝ)
local notation "d₁" => (628/907 : ℝ)
local notation "f₁" => (349/628 : ℝ)
local notation "c₁" => (17/20 : ℝ)
local notation "p₀" => (s+s/(1-d₀))
local notation "q₀" => (d₀+s/M)
local notation "L" => (31/154 : ℝ)

theorem Core.outer_top_floor (S : Core h c d f Y Z P Q R) : 3*s ≤ sarea D P F := by
  have hR := S.nested
  have h₁ := S.area_floor 3 7 9 (positive := hR.1)
  have h₂ := S.area_floor 7 4 9 (positive := hR.2.1)
  have h₃ := S.area_floor 4 3 9 (positive := hR.2.2)
  change s ≤ sarea D P R at h₁
  change s ≤ sarea P F R at h₂
  change s ≤ sarea F D R at h₃
  linarith only [h₁,h₂,h₃,sarea_add_sarea_add_sarea D P F R]

theorem Core.turn_caps (S : Core h c d f Y Z P Q R) :
    sarea D P F < 462/1000 ∧ sarea Q D P < 212/1000 ∧ sarea C Q D < 257/1000 ∧
      sarea O C Q < 205/1000 := by
  let U : Fin 6 → Point := ![O,C,Q,D,P,F]
  have hU (i : Fin 6) : U i ∈ unitSquare := by
    fin_cases i
    exacts [S.domain.square_physical 0,S.domain.square_physical 2,S.square 3,
      S.domain.square_physical 3,S.square 2,S.domain.square_physical 4]
  have hm : Monotone fun i => (U i).2 := by
    apply Fin.monotone_iff_le_succ.2
    intro i
    fin_cases i
    exacts [le_rfl,S.right_ordinate.1.le,S.right_ordinate.2.le,
      (TopPair.top_position S.anchors (S.square 2) S.topP).2.le,(S.square 2).2.2.2]
  have ht (i : Fin 4) : s ≤ sarea (U (MonotoneChain.sixTurnIndex i))
      (U (MonotoneChain.sixTurnIndex i+1)) (U (MonotoneChain.sixTurnIndex i+2)) := by
    have hcx := S.anchors.2.2.2.1.trans_le S.anchors.2.2.2.2.1
    have hO : 0 < sarea O C Q := by unfold sarea; nlinarith only [mul_pos hcx S.right_ordinate.1]
    fin_cases i
    · exact S.area_floor 0 2 8 (positive := hO)
    · exact S.area_floor 2 8 3 (positive := S.right_turn)
    · exact S.area_floor 8 3 7 (positive := S.cap_turn)
    · exact (by norm_num : s ≤ 3*s).trans S.outer_top_floor
  exact MonotoneChain.six_turn_bounds_end hU hm ht (by exact S.outer_top_floor)

theorem Core.right_reach (S : Core h c d f Y Z P Q R) : s ≤ d*c*(Q.1-c) := by
  obtain ⟨_,_,_,hf,hfc,hc⟩ := S.anchors
  have hc₀ := hf.trans_le hfc
  have h₁ := S.area_floor 2 8 3 (positive := S.right_turn)
  have h₂ : s ≤ c*Q.2 := (S.legs 3).2
  change s ≤ sarea C Q D at h₁
  have h₃ := mul_le_mul_of_nonneg_left h₁ hc₀.le
  have h₄ := mul_le_mul_of_nonneg_left h₂ (sub_pos.mpr hc).le
  unfold sarea at h₃
  linarith only [h₃,h₄]

theorem Core.right_support (S : Core h c d f Y Z P Q R) : s ≤ d*c*(1-c) := by
  obtain ⟨hd,_,_,hf,hfc,_⟩ := S.anchors
  exact S.right_reach.trans (mul_le_mul_of_nonneg_left (sub_le_sub_right (S.square 3).2.1 c)
    (mul_nonneg hd.le (hf.trans_le hfc).le))

theorem Core.d_lower (S : Core h c d f Y Z P Q R) : d₀ ≤ d := by
  have h := mul_nonneg S.anchors.1.le (sq_nonneg (c-1/2))
  nlinarith only [S.right_support,h]

theorem Core.top_capacity (S : Core h c d f Y Z P Q R) : 3*s ≤ (1-d)*(1-f) := by
  have h := S.outer_top_floor
  have hs := S.square 2
  obtain ⟨_,hdh,hh,_,hfc,hc⟩ := S.anchors
  unfold sarea at h
  nlinarith only [h,mul_nonneg (sub_pos.mpr (hdh.trans_lt hh)).le (sub_nonneg.mpr hs.2.1),
    mul_nonneg (sub_pos.mpr (hfc.trans_lt hc)).le (sub_nonneg.mpr hs.2.2.2)]

theorem Core.contact_bounds (S : Core h c d f Y Z P Q R) :
    d₀ ≤ d ∧ d ≤ d₁ ∧ s ≤ f ∧ f ≤ f₁ ∧ 1/10 ≤ c ∧ c ≤ c₁ := by
  obtain ⟨hd,hdh,hh,hf,hfc,hc⟩ := S.anchors
  obtain ⟨_,hf₀,_,_⟩ := exterior_anchor_bounds S.anchors S.clearance
  have hD : d ≤ d₁ := by
    nlinarith only [S.top_capacity,mul_le_mul_of_nonneg_left (sub_le_sub_left hf₀ 1)
      (sub_pos.mpr (hdh.trans_lt hh)).le]
  have hF : f ≤ f₁ := by
    nlinarith only [S.top_capacity,mul_le_mul_of_nonneg_right (sub_le_sub_left S.d_lower 1)
      (sub_pos.mpr (hfc.trans_lt hc)).le]
  have hc0 := (hf.trans_le hfc).le
  have hc1 := (sub_pos.mpr hc).le
  refine ⟨S.d_lower,hD,hf₀,hF,?_,?_⟩
  · by_contra! hn
    have hm := mul_le_mul_of_nonneg_right hD (mul_nonneg hc0 hc1)
    have hg := mul_nonneg (sub_nonneg.mpr hn.le) (show 0 ≤ 1-c-1/10 by linarith only [hn])
    nlinarith only [S.right_support,hm,hg]
  · by_contra! hn
    have hm := mul_le_mul_of_nonneg_right hD (mul_nonneg hc0 hc1)
    have hg := mul_nonneg (sub_nonneg.mpr hn.le) (show 0 ≤ c+c₁-1 by linarith only [hn])
    nlinarith only [S.right_support,hm,hg]

theorem Core.free_floors (S : Core h c d f Y Z P Q R) (i : Fin 5) :
    s ≤ (W i).1 ∧ s/c₁ ≤ (W i).2 := by
  have hw := S.square i
  obtain ⟨hx,hy⟩ := S.legs i
  refine ⟨?_,(div_le_iff₀ (by norm_num : (0:ℝ)<c₁)).2 ?_⟩
  · nlinarith only [hx,mul_le_mul_of_nonneg_right S.anchors.2.2.1.le hw.1]
  · nlinarith only [hy,mul_le_mul_of_nonneg_right S.contact_bounds.2.2.2.2.2 hw.2.2.1]

theorem Core.central_upper (S : Core h c d f Y Z P Q R) (i : Fin 5)
    (hi : i = 0 ∨ i = 1) (hT : InCell h c d f (W i) .central) : (W i).1 ≤ M ∧ (W i).2 ≤ M := by
  let j : ℕ := 5+i.val
  have hj : j < 10 := by dsimp [j]; omega
  have he : V j = W i := by rcases hi with rfl | rfl <;> rfl
  have ht : Nine.QuadrilateralHull.InQuad (V j) H C D F := he ▸ hT
  have h₁ := S.area_floor 2 3 j (hk := hj) (hjk := by dsimp [j]; omega)
    (hik := by dsimp [j]; omega) (positive := ht.2.1)
  have h₂ := S.area_floor 3 4 j (hk := hj) (hjk := by dsimp [j]; omega)
    (hik := by dsimp [j]; omega) (positive := ht.2.2.1)
  have h₃ := S.area_floor 4 1 j (hk := hj) (hjk := by dsimp [j]; omega)
    (hik := by dsimp [j]; omega) (positive := ht.2.2.2)
  rw [sarea_swap₁₂] at h₃
  simpa only [he] using SidePairOppositeCentral.central_caps S.anchors (S.domain.square_physical ⟨j,hj⟩) h₁ h₂ h₃

theorem Core.right_bounds (S : Core h c d f Y Z P Q R) {c₀ : ℝ}
    (hc₀ : c₀ ≤ c) (hc₀' : 0 < 1-c₀) : 7/10 ≤ Q.1 ∧ Q.2 ≤ d₁-s/(1-c₀) := by
  obtain ⟨hd,_,_,hf,hfc,hc⟩ := S.anchors
  have hD := S.contact_bounds.2.1
  have hQ : Q ∈ unitSquare := S.square 3
  have ht := S.area_floor 2 8 3 (positive := S.right_turn)
  change s ≤ sarea C Q D at ht
  constructor
  · by_contra! hn
    have h := mul_nonneg hd.le (sq_nonneg (c-Q.1/2))
    have hq := mul_nonneg (sub_nonneg.mpr hn.le) (show 0 ≤ 7/10+Q.1 by linarith only [hQ.1])
    have h' := mul_nonneg hd.le (show 0 ≤ (7/10)^2-Q.1^2 by nlinarith only [hq])
    linarith only [show s ≤ d*Q.1^2/4 by nlinarith only [S.right_reach,h],h',hD]
  · have hx := pos_of_mul_pos_right ((by norm_num : (0:ℝ) < s).trans_le S.right_reach)
      (mul_nonneg hd.le (hf.trans_le hfc).le)
    have hcap : s ≤ (1-c)*(d-Q.2) := by
      unfold sarea at ht
      nlinarith only [ht,mul_nonneg (sub_nonneg.mpr hQ.2.1) hd.le]
    have hb := mul_le_mul_of_nonneg_left (sub_le_sub_right hD Q.2) (sub_pos.mpr hc).le
    have he := mul_le_mul_of_nonneg_right (sub_le_sub_left hc₀ 1)
      (sub_nonneg.mpr (S.right_ordinate.2.le.trans hD))
    rw [le_sub_comm,div_le_iff₀ hc₀']
    linarith only [hcap,hb,he]

theorem Core.outer_top_bounds (S : Core h c d f Y Z P Q R) : p₀ ≤ P.1 ∧ q₀ ≤ P.2 := by
  have hP : P ∈ unitSquare := S.square 2
  obtain ⟨hp,hq⟩ := TopPair.top_position S.anchors hP S.topP
  obtain ⟨hd,hdh,hh,hf,hfc,hc⟩ := S.anchors
  obtain ⟨hD,_,hF,_,_,_⟩ := S.contact_bounds
  have h := (by norm_num : s ≤ 3*s).trans S.outer_top_floor
  have hx : s ≤ (1-d₀)*(P.1-f) := by
    unfold sarea at h
    nlinarith only [h,mul_nonneg (sub_pos.mpr (hfc.trans_lt hc)).le (sub_nonneg.mpr hP.2.2.2),
      mul_le_mul_of_nonneg_right (sub_le_sub_left hD 1) (sub_pos.mpr hp).le]
  have hy : s ≤ M*(P.2-d) := by
    unfold sarea at h
    nlinarith only [h,mul_nonneg (sub_pos.mpr (hdh.trans_lt hh)).le (sub_nonneg.mpr hP.2.1),
      mul_le_mul_of_nonneg_right (sub_le_sub_left hF 1) (sub_pos.mpr hq).le]
  constructor
  · norm_num at hx ⊢
    linarith only [hx,hF]
  · norm_num at hy ⊢
    linarith only [hy,hD]

theorem Core.lower_bounds (S : Core h c d f Y Z P Q R) (hY : InCell h c d f Y .lower) :
    3*s ≤ c ∧ Y.1 ≤ c₁-2*s ∧ Y.2 ≤ 1-2*(s/c₁) := by
  have h := S.area_floor 2 1 5 (positive := hY.2.1)
  change s ≤ sarea C H Y at h
  have hsum : s ≤ h*c-h*Y.1-c*Y.2 := by unfold sarea at h; linarith only [h]
  obtain ⟨_,_,hh,hf,hfc,_⟩ := S.anchors
  have hy : Y ∈ unitSquare := S.square 0
  obtain ⟨hx₁,hx₂⟩ := S.legs 0
  change s ≤ h*Y.1 at hx₁
  change s ≤ c*Y.2 at hx₂
  have hc := S.contact_bounds.2.2.2.2.2
  have hc₀ := hf.trans_le hfc
  have dx : 2*s ≤ h*(c-Y.1) := by linarith only [hsum,hx₂]
  have dy : 2*s ≤ c*(h-Y.2) := by linarith only [hsum,hx₁]
  have hx₀ := pos_of_mul_pos_right ((by norm_num : (0:ℝ) < 2*s).trans_le dx)
    (S.anchors.1.trans_le S.anchors.2.1).le
  have hy₀ := pos_of_mul_pos_right ((by norm_num : (0:ℝ) < 2*s).trans_le dy) hc₀.le
  exact ⟨by nlinarith only [hx₁,hx₂,hsum,mul_le_mul_of_nonneg_right hh.le hc₀.le],
    by nlinarith only [dx,hc,mul_le_mul_of_nonneg_right hh.le hx₀.le],
    by norm_num; nlinarith only [dy,hh,mul_le_mul_of_nonneg_right hc hy₀.le]⟩

theorem Core.fan_caps (S : Core h c d f Y Z P Q R) :
    sarea D P R < 276/1000 ∧ sarea P F R < 276/1000 ∧ sarea F D R < 276/1000 := by
  have hR := S.nested
  have h₁ : s ≤ sarea D P R := S.area_floor 3 7 9 (positive := hR.1)
  have h₂ : s ≤ sarea P F R := S.area_floor 7 4 9 (positive := hR.2.1)
  have h₃ : s ≤ sarea F D R := S.area_floor 4 3 9 (positive := hR.2.2)
  refine ⟨?_,?_,?_⟩ <;> linarith only [h₁,h₂,h₃,S.turn_caps.1,sarea_add_sarea_add_sarea D P F R]

theorem Core.inner_top_bounds (S : Core h c d f Y Z P Q R) :
    L*(1+p₀)+(1-2*L)*s ≤ R.1 ∧ R.1 ≤ 1-L+L*f₁ ∧
      L*(1+q₀)+(1-2*L)*d₀ ≤ R.2 ∧ R.2 ≤ 1-L+L*d₁ := by
  have hR := S.nested
  obtain ⟨x,y,z,hx,hy,hz,hs,he⟩ := exists_bary_of_mem_convexHull (mem_convexHull_of_inTriangle hR)
  have hline (A B : Point) : sarea A B R = x*sarea A B D+y*sarea A B P+z*sarea A B F := by
    rw [he]
    unfold sarea
    dsimp only
    linear_combination (A.2*B.1-A.1*B.2)*hs
  have h₁ : s ≤ sarea D P R := S.area_floor 3 7 9 (positive := hR.1)
  have h₂ : s ≤ sarea P F R := S.area_floor 7 4 9 (positive := hR.2.1)
  have h₃ : s ≤ sarea F D R := S.area_floor 4 3 9 (positive := hR.2.2)
  rw [hline D P] at h₁
  rw [hline P F] at h₂
  rw [hline F D] at h₃
  simp only [sarea_self₁₃,sarea_self₂₃,mul_zero,zero_add,add_zero] at h₁ h₂ h₃
  rw [← sarea_cycle D P F] at h₂
  rw [sarea_cycle D P F] at h₃
  have reserve {w : ℝ} (hw : 0 ≤ w) (harea : s ≤ w*sarea D P F) : L ≤ w := by
    linarith only [harea,mul_le_mul_of_nonneg_left S.turn_caps.1.le hw]
  have hx' := reserve hx h₂
  have hy' := reserve hy h₃
  have hz' := reserve hz h₁
  have hpx : P ∈ unitSquare := S.square 2
  obtain ⟨hP,hQ⟩ := S.outer_top_bounds
  obtain ⟨hD,hD',hF,hF',_,_⟩ := S.contact_bounds
  have ex := congrArg Prod.fst he
  have ey := congrArg Prod.snd he
  dsimp at ex ey
  refine ⟨?_,?_,?_,?_⟩
  · nlinarith only [ex,hs,mul_nonneg (sub_nonneg.mpr hx') (by norm_num : (0:ℝ)≤1-s),
      mul_nonneg (sub_nonneg.mpr hy') (show 0 ≤ P.1-s by linarith only [hP]),
      mul_nonneg hz (sub_nonneg.mpr hF),hP]
  · nlinarith only [ex,hs,mul_nonneg hy (sub_nonneg.mpr hpx.2.1),
      mul_nonneg hz (sub_nonneg.mpr hF'),mul_nonneg (sub_nonneg.mpr hz') (by norm_num : (0:ℝ)≤1-f₁)]
  · nlinarith only [ey,hs,mul_nonneg (sub_nonneg.mpr hz') (by norm_num : (0:ℝ)≤1-d₀),
      mul_nonneg (sub_nonneg.mpr hy') (show 0 ≤ P.2-d₀ by linarith only [hQ]),
      mul_nonneg hx (sub_nonneg.mpr hD),hQ]
  · nlinarith only [ey,hs,mul_nonneg hy (sub_nonneg.mpr hpx.2.2.2),
      mul_nonneg hx (sub_nonneg.mpr hD'),mul_nonneg (sub_nonneg.mpr hx') (by norm_num : (0:ℝ)≤1-d₁)]

end Heilbronn.Ten.OneCorner.RightTopPair
