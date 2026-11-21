module

public import Heilbronn.Ten.OneCorner.TwoLowerBothSides.Occupancy
import Heilbronn.Ten.OneCorner.ThreeLowerSide.SideSigns

/-! Eight area caps read by the finite capacity deductions. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.OneCorner.TwoLowerBothSides

open TwoLowerSideTop (coordinates physicalPoint)
open SignTrace
open ThreeLowerSide (right_edges right_through_y)

local notation "B" => (22/25 : ℝ)
local notation "b₀" => (347/440 : ℝ)
local notation "a₀" => (93/880 : ℝ)
local notation "W₀" => (1471/2200 : ℝ)

def smallTri (m : Model) (t : Bracket) : Bool :=
  match m with
  | .URL => t == (0,2,8)
  | .RUL => t == (2,6,7) || t == (3,6,7) || t == (0,5,9) || t == (0,6,7)
  | .RLU => t == (0,1,8)

def mediumTri (m : Model) (t : Bracket) : Bool := m == .RUL && t == (0,2,8)

section
variable {h c d f : ℝ} {Y Z P Q R : Point} {m : Model}
local notation "V" => physicalPoint (coordinates h c d f Y Z P Q R)
local notation "O" => ((0,0) : Point)
local notation "H" => ((0,h) : Point)
local notation "C" => ((c,0) : Point)
local notation "D" => ((1,d) : Point)

private theorem Core.small_RUL (S : Core h c d f Y Z P Q R .RUL) :
    |sarea C Z P| < 694/1000 ∧ |sarea D Z P| < 694/1000 ∧
    |sarea O Y R| < 694/1000 ∧ |sarea O Z P| < 694/1000 := by
  have b := S.anchor_box
  have p : RightBox c d P := S.right_box
  have r := S.left_box
  have rx : a₀ ≤ R.1 := r.y_low
  have rx' : R.1 ≤ 11/25 := r.y_high
  have ry : b₀+a₀ ≤ R.2 := r.x_low
  have ry' : R.2 ≤ 1 := r.x_high
  have ⟨yx,yx',yy,yy',zx,zx',zy,zy'⟩ := S.lower_box
  have ⟨hz,hyt⟩ := S.wing_rays
  have hp : P ∈ unitSquare := S.square 2
  have hr : R ∈ unitSquare := S.square 4
  have negC : sarea C Z P ≤ 0 := by
    simp only [sarea]
    nlinarith only [mul_nonpos_of_nonpos_of_nonneg (show Z.1-c ≤ 0 by linarith only [zx',b.c_low]) hp.2.2.1,
      mul_nonneg (by linarith only [zy] : 0 ≤ Z.2) (by linarith only [p.x_gap] : 0 ≤ P.1-c)]
  have posD : 0 < sarea D Z P := (right_through_y S.anchors S.lowerZ hp (right_edges S.anchors hp S.rightCap)).2
  change sarea O Z P < 0 at hz
  change 0 < sarea O Y R at hyt
  rw [abs_of_nonpos negC,abs_of_pos posD,abs_of_pos hyt,abs_of_neg hz]
  refine ⟨?_,?_,?_,?_⟩
  · have aa := mul_le_mul_of_nonneg_left p.y_high (show 0 ≤ c-Z.1 by linarith only [zx',b.c_low])
    have bb := mul_le_mul zy' (show P.1-c ≤ 1-c by linarith only [p.x_high])
      (show 0 ≤ P.1-c by linarith only [p.x_gap]) (show 0 ≤ W₀ by norm_num)
    simp only [sarea]
    nlinarith only [aa,bb,zx,b.c_low]
  · have pp := mul_nonneg (show 0 ≤ P.1-Z.1 by linarith only [p.x_low,zx']) (sub_nonneg.mpr b.d_high.le)
    have qq := mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr p.x_high)
      (show Z.2-B ≤ 0 by linarith only [zy'])
    have xx := mul_le_mul (show 1-Z.1 ≤ 1-a₀ by linarith only [zx])
      (show B-P.2 ≤ B-a₀ by linarith only [p.y_low]) (show 0 ≤ B-P.2 by linarith only [p.y_high])
      (by norm_num : 0 ≤ 1-a₀)
    simp only [sarea]
    nlinarith only [pp,qq,xx]
  · have aa := mul_le_mul yx' ry' hr.2.2.1 (by norm_num : 0 ≤ W₀)
    have bb := mul_le_mul yy rx (by norm_num : 0 ≤ a₀) (by linarith only [yy] : 0 ≤ Y.2)
    simp only [sarea]
    nlinarith only [aa,bb]
  · have aa := mul_le_mul zy' p.x_high hp.1 (by norm_num : 0 ≤ W₀)
    have bb := mul_le_mul zx p.y_low (by norm_num : 0 ≤ a₀) (by linarith only [zx] : 0 ≤ Z.1)
    simp only [sarea]
    nlinarith only [aa,bb]

theorem Core.small_area (S : Core h c d f Y Z P Q R m) {t : Bracket}
    (ht : smallTri m t = true) : |t.eval V| < 694/1000 := by
  cases m
  case URL =>
    simp only [smallTri,beq_iff_eq] at ht
    subst t
    have h := S.right_box.y_high
    have hQ : Q ∈ unitSquare := S.square 3
    change Q.2 ≤ 11/25 at h
    change |sarea O C Q| < _
    simp only [sarea,sub_zero,zero_mul,sub_zero]
    rw [abs_of_nonneg (mul_nonneg (S.anchors.2.2.2.1.trans_le S.anchors.2.2.2.2.1).le hQ.2.2.1)]
    have he := mul_le_mul S.anchor_box.c_high.le h hQ.2.2.1 (by norm_num : 0 ≤ B)
    linarith only [he]
  case RUL =>
    simp only [smallTri,Bool.or_eq_true,beq_iff_eq] at ht
    have h := S.small_RUL
    rcases ht with ((rfl | rfl) | rfl) | rfl
    · exact h.1
    · exact h.2.1
    · exact h.2.2.1
    · exact h.2.2.2
  case RLU =>
    simp only [smallTri,beq_iff_eq] at ht
    subst t
    have bound := S.left_box.y_high
    have hQ : Q ∈ unitSquare := S.square 3
    change Q.1 ≤ 11/25 at bound
    have hq : sarea O H Q = -(h*Q.1) := by simp [sarea]
    change |sarea O H Q| < _
    rw [hq,abs_neg,abs_of_nonneg (mul_nonneg (S.anchors.1.trans_le S.anchors.2.1).le hQ.1)]
    have he := mul_le_mul S.anchor_box.h_high.le bound hQ.1 (by norm_num : 0 ≤ B)
    linarith only [he]

theorem Core.medium_area (S : Core h c d f Y Z P Q R m) {t : Bracket}
    (ht : mediumTri m t = true) : |t.eval V| < 823/1000 := by
  simp only [mediumTri,Bool.and_eq_true,beq_iff_eq] at ht
  obtain ⟨rfl,rfl⟩ := ht
  have h := S.central_box.y_high
  have hQ : Q ∈ unitSquare := S.square 3
  change Q.2 ≤ 1-(93/1000) at h
  change |sarea O C Q| < _
  simp only [sarea,sub_zero,zero_mul,sub_zero]
  rw [abs_of_nonneg (mul_nonneg (S.anchors.2.2.2.1.trans_le S.anchors.2.2.2.2.1).le hQ.2.2.1)]
  have he := mul_le_mul S.anchor_box.c_high.le h hQ.2.2.1 (by norm_num : 0 ≤ B)
  linarith only [he]

end

end Heilbronn.Ten.OneCorner.TwoLowerBothSides
