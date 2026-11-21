module

public import Heilbronn.Ten.OneCorner.RightTopPair.Setting
public import Heilbronn.Ten.Hulls.MonotoneChain

/-! The nested top pair for an occupied right cap. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.OneCorner.RightTopPair

open TwoLowerSideTop (coordinates physicalPoint)

variable {h c d f : ℝ} {Y Z P Q R : Point}
local notation "O" => ((0,0) : Point)
local notation "C" => ((c,0) : Point)
local notation "D" => ((1,d) : Point)
local notation "F" => ((f,1) : Point)
local notation "V" => physicalPoint (coordinates h c d f Y Z P Q R)
local notation "s" => (93/1000 : ℝ)

theorem Core.right_ordinate (S : Core h c d f Y Z P Q R) : 0 < Q.2 ∧ Q.2 < d := by
  have hc := S.anchors.2.2.2.1.trans_le S.anchors.2.2.2.2.1
  exact ⟨pos_of_mul_pos_right ((by norm_num : (0:ℝ) < s).trans_le (S.legs 3).2) hc.le,
    (right_point_coordinates S.anchors (S.square 3) S.rightQ).1⟩

theorem Core.right_turn (S : Core h c d f Y Z P Q R) : 0 < sarea C Q D := by
  rw [sarea_swap₂₃]
  exact neg_pos.mpr S.rightQ

theorem Core.cap_turn (S : Core h c d f Y Z P Q R) : 0 < sarea Q D P := by
  have hq := S.right_ordinate.2
  have hp : d < P.2 := (TopPair.top_position S.anchors (S.square 2) S.topP).2
  have hp₀ : P ∈ unitSquare := S.square 2
  have hq₀ : Q ∈ unitSquare := S.square 3
  have hn : sarea Q D P ≠ 0 := S.domain.nonzero (a := 8) (b := 3) (c := 7)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  apply lt_of_le_of_ne _ hn.symm
  unfold sarea
  nlinarith only [mul_nonneg (sub_nonneg.mpr hq₀.2.1) (sub_nonneg.mpr hp.le),
    mul_nonneg (sub_nonneg.mpr hq.le) (sub_nonneg.mpr hp₀.2.1)]

theorem Core.nested (S : Core h c d f Y Z P Q R) : InTriangle R D P F := by
  have hn : sarea F P R ≠ 0 := S.domain.nonzero (a := 4) (b := 7) (c := 9)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have hFP : sarea F P R < 0 := by
    rcases hn.lt_or_gt with hn | hp
    · exact hn
    exfalso
    have hPy : d < P.2 := (TopPair.top_position S.anchors (S.square 2) S.topP).2
    have hP : P ∈ unitSquare := S.square 2
    have ident : (1-P.2)*sarea D P R+(P.2-d)*sarea F P R = (R.2-P.2)*(-sarea D F P) := by
      unfold sarea
      ring
    have hPR := pos_of_mul_pos_left (show 0 < (R.2-P.2)*(-sarea D F P) by
      linarith only [ident,mul_nonneg (sub_nonneg.mpr hP.2.2.2) S.top_order.le,
        mul_pos (sub_pos.mpr hPy) hp]) (neg_pos.mpr S.topP).le
    let W : Fin 7 → Point := ![O,C,Q,D,P,R,F]
    have hs (i : Fin 7) : W i ∈ unitSquare := by
      fin_cases i
      exacts [S.domain.square_physical 0,S.domain.square_physical 2,S.square 3,S.domain.square_physical 3,
        S.square 2,S.square 4,S.domain.square_physical 4]
    have hm : Monotone fun i => (W i).2 := by
      apply Fin.monotone_iff_le_succ.2
      intro i
      fin_cases i
      exacts [le_rfl,S.right_ordinate.1.le,S.right_ordinate.2.le,hPy.le,(sub_pos.mp hPR).le,(S.square 4).2.2.2]
    have ht (i : Fin 5) : s ≤ sarea (W (MonotoneChain.turnIndex i))
        (W (MonotoneChain.turnIndex i+1)) (W (MonotoneChain.turnIndex i+2)) := by
      have hO : 0 < sarea O C Q := by
        unfold sarea
        nlinarith only [mul_pos (S.anchors.2.2.2.1.trans_le S.anchors.2.2.2.2.1) S.right_ordinate.1]
      fin_cases i
      · exact S.area_floor 0 2 8 (positive := hO)
      · exact S.area_floor 2 8 3 (positive := S.right_turn)
      · exact S.area_floor 8 3 7 (positive := S.cap_turn)
      · exact S.area_floor 3 7 9 (positive := S.top_order)
      · have hp' : 0 < sarea P R F := by rwa [sarea_cycle F P R]
        exact S.area_floor 7 9 4 (positive := hp')
    exact (not_le_of_gt MonotoneChain.seven_turn_ceiling)
      (MonotoneChain.seven_turn_bound (by norm_num) hs hm ht)
  refine ⟨S.top_order,?_,?_⟩
  · rw [sarea_swap₁₂]
    exact neg_pos.mpr hFP
  · rw [sarea_swap₁₂]
    exact neg_pos.mpr S.topR

end Heilbronn.Ten.OneCorner.RightTopPair
