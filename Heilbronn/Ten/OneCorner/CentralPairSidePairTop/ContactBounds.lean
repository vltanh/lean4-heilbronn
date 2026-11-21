module

public import Heilbronn.Ten.OneCorner.CentralPairSidePairTop.Setting
public import Heilbronn.Ten.OneCorner.SidePairOppositeCentral.InitialGeometry

/-! Uniform contact and right-pair bounds in the presence of a top point. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.OneCorner.CentralPairSidePairTop

open TwoLowerSideTop (coordinates physicalPoint)
open SidePairOppositeCentral (anchorSigns)

local notation "s" => (93/1000 : ℝ)
local notation "a" => (897/1000 : ℝ)
local notation "b" => (157/250 : ℝ)
local notation "c₀" => (33/200 : ℝ)
local notation "p₀" => (851/1000 : ℝ)

section
variable {h c d f : ℝ} {Y Z P Q R : Point}
local notation "O" => ((0,0) : Point)
local notation "H" => ((0,h) : Point)
local notation "C" => ((c,0) : Point)
local notation "D" => ((1,d) : Point)
local notation "F" => ((f,1) : Point)
local notation "U" => sarea D C P

theorem SideCore.top_clearance (S : SideCore h c d f Y Z P Q R) :
    s ≤ sarea D R F := by
  apply S.area_floor 3 9 4
  change 0 < sarea D R F
  rw [sarea_swap₂₃]
  exact neg_pos.mpr S.topR

theorem SideCore.top_costs (S : SideCore h c d f Y Z P Q R) {m : ℝ}
    (hm : m ≤ sarea D R F) :
    m ≤ (1-d)*(R.1-f) ∧ m ≤ (1-f)*(R.2-d) ∧ m ≤ (1-d)*(1-f) := by
  have rs : R ∈ unitSquare := S.square 4
  have ⟨hd,hdh,hh,hf,hfc,hc⟩ := S.anchors
  have hd1 := hdh.trans_lt hh
  have hf1 := hfc.trans_lt hc
  have e : sarea D R F = (1-d)*(R.1-f)-(1-f)*(1-R.2) := by unfold sarea; ring
  have e' : sarea D R F = (1-f)*(R.2-d)-(1-d)*(1-R.1) := by unfold sarea; ring
  have wx := mul_nonneg (sub_nonneg.mpr hf1.le) (sub_nonneg.mpr rs.2.2.2)
  have wy := mul_nonneg (sub_nonneg.mpr hd1.le) (sub_nonneg.mpr rs.2.1)
  have q := mul_le_mul_of_nonneg_left (sub_le_sub_right rs.2.1 f) (sub_nonneg.mpr hd1.le)
  exact ⟨by linarith only [hm,e,wx], by linarith only [hm,e',wy], by linarith only [hm,e,wx,q]⟩

theorem SideCore.d_cap (S : SideCore h c d f Y Z P Q R) : d < a := by
  have h1 : s ≤ sarea O F H := by
    apply S.area_floor 0 4 1
    change 0 < sarea O F H
    rw [sarea_swap₂₃]
    exact neg_pos.mpr (anchorSigns S.anchors).ohf
  have h2 : s ≤ sarea H D F := S.area_floor 1 3 4 (positive := (anchorSigns S.anchors).hdf)
  have ht := (S.top_costs S.top_clearance).2.2
  obtain ⟨hd,hdh,hh,hf,hfc,hc⟩ := S.anchors
  have f1 := hfc.trans_lt hc
  have p := mul_le_mul_of_nonneg_left h2 hf.le
  have q := mul_le_mul_of_nonneg_left h1 (sub_nonneg.mpr f1.le)
  have key : s ≤ f-d*f^2 := by
    simp only [sarea] at p q
    linarith only [p,q]
  by_contra! hn
  have w := mul_le_mul_of_nonneg_right (sub_le_sub_left hn 1) (sub_nonneg.mpr f1.le)
  have fe : f ≤ 10/103 := by linarith only [ht,w]
  have monotone : f-a*f^2 ≤ 10/103-a*(10/103)^2 := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr fe)
      (show 0 ≤ 1-a*(10/103+f) by linarith only [fe])]
  have mul := mul_le_mul_of_nonneg_right hn (sq_nonneg f)
  linarith only [key,monotone,mul]

theorem SideCore.c_bounds (S : SideCore h c d f Y Z P Q R) : c₀ < c ∧ c < b := by
  have hc₀ := S.anchors.2.2.2.1.trans_le S.anchors.2.2.2.2.1
  have hc₁ := S.anchors.2.2.2.2.2
  have m := mul_le_mul_of_nonneg_right S.d_cap.le (mul_nonneg hc₀.le (sub_nonneg.mpr hc₁.le))
  have g : 0 ≤ a*c*(1-c)-s*(1+2*c) := by linarith only [S.pairSupport,m]
  constructor
  · by_contra! hn
    have p := mul_nonneg (sub_nonneg.mpr hn)
      (show 0 ≤ a*(1-c₀-c)-2*s by linarith only [hn])
    nlinarith only [p,g]
  · by_contra! hn
    have p := mul_nonneg (sub_nonneg.mpr hn)
      (show 0 ≤ a*(b+c-1)+2*s by linarith only [hn])
    nlinarith only [p,g]

theorem SideCore.outer_bounds (S : SideCore h c d f Y Z P Q R) :
    p₀ < P.1 ∧ s/b ≤ P.2 ∧ P.2 ≤ a-3*s/(1-c₀) ∧ U < (9/2)*s := by
  obtain ⟨hd,hdh,hh,hf,hfc,hc⟩ := S.anchors
  have hc0 := hf.trans_le hfc
  have hc1 := sub_pos.mpr hc
  have hcL := S.c_bounds.1
  have hcR := S.c_bounds.2
  have ps : P ∈ unitSquare := S.square 2
  have cq : s ≤ c*P.2 := (S.legs 2).2
  have Pqd : P.2 < d := (right_point_coordinates S.anchors ps S.rightP).1
  have eq : U = d*(P.1-c)-(1-c)*P.2 := by unfold sarea; ring
  have hx : c < P.1 := by
    have hh := mul_nonneg hc1.le ps.2.2.1
    have v : 0 < d*(P.1-c) := by linarith only [eq,S.outerCost,hh]
    exact sub_pos.mp (pos_of_mul_pos_right v hd.le)
  have ub : U ≤ (1-c)*(a-P.2) := by
    have p := mul_le_mul_of_nonneg_left (sub_le_sub_right ps.2.1 c) hd.le
    have q := mul_le_mul_of_nonneg_right S.d_cap.le hc1.le
    linarith only [eq,p,q]
  have aq : 0 ≤ a-P.2 := sub_nonneg.mpr (Pqd.trans S.d_cap).le
  refine ⟨?_,?_,?_,?_⟩
  · by_contra! h
    have m := mul_le_mul_of_nonneg_left S.outerCost hc0.le
    have n := mul_le_mul_of_nonneg_left cq hc1.le
    have L := mul_le_mul_of_nonneg_right S.d_cap.le (mul_nonneg hc0.le (sub_nonneg.mpr hx.le))
    have R := mul_le_mul_of_nonneg_left (sub_le_sub_right h c) (mul_nonneg (by norm_num : 0 ≤ a) hc0.le)
    have e := congrArg (fun t => c*t) eq
    nlinarith only [m,n,L,R,e,sq_nonneg (c-(a*p₀-2*s)/(2*a))]
  · rw [div_le_iff₀ (by norm_num : 0 < b)]
    exact cq.trans (by simpa only [mul_comm b P.2] using mul_le_mul_of_nonneg_right hcR.le ps.2.2.1)
  · have p := mul_le_mul_of_nonneg_right (sub_le_sub_left hcL.le 1) aq
    linarith only [p,ub,S.outerCost]
  · by_contra! h
    have p := mul_le_mul_of_nonneg_left h hc0.le
    have q := mul_le_mul_of_nonneg_left ub hc0.le
    have t := mul_le_mul_of_nonneg_left cq hc1.le
    nlinarith only [p,q,t,sq_nonneg (c-(a+s-(9/2)*s)/(2*a))]

structure PairAffine (c d : ℝ) (P Q : Point) : Prop where
  xLow : 5*c+2+2*P.1 ≤ 9*Q.1
  xHigh : 9*Q.1 ≤ 2*c+2*P.1+5
  yLow : 2*d+2*P.2 ≤ 9*Q.2
  yHigh : 9*Q.2 ≤ 5*d+2*P.2

theorem SideCore.pair_affine (S : SideCore h c d f Y Z P Q R) : PairAffine c d P Q := by
  let A := sarea C P Q
  let B := sarea P D Q
  let E := sarea D C Q
  have hA : s ≤ A := S.area_floor 2 7 8 (positive := S.innerC.2.1)
  have hB : s ≤ B := S.area_floor 7 3 8 (positive := S.innerC.2.2)
  have hE : s ≤ E := S.area_floor 3 2 8 (positive := S.innerC.1)
  have sum : A+B+E = U := by
    dsimp [A,B,E]
    linarith only [sarea_add_sarea_add_sarea D C P Q]
  have x : U*Q.1 = A+B*c+E*P.1 := by dsimp [A,B,E,sarea]; ring
  have y : U*Q.2 = A*d+E*P.2 := by dsimp [A,E,sarea]; ring
  have ub := S.outer_bounds.2.2.2
  have ws (W : ℝ) (hW : s ≤ W) : 0 ≤ 9*W-2*U := by linarith only [ub,hW]
  have ha := ws A hA
  have hb := ws B hB
  have he := ws E hE
  have U0 : 0 < U := by linarith only [S.outerCost]
  have ps : P ∈ unitSquare := S.square 2
  have py := (right_point_coordinates S.anchors ps S.rightP).1
  have px : c ≤ P.1 := by
    have Cq := mul_nonneg (sub_nonneg.mpr S.anchors.2.2.2.2.2.le) ps.2.2.1
    have e : U = d*(P.1-c)-(1-c)*P.2 := by unfold sarea; ring
    exact sub_nonneg.mp (nonneg_of_mul_nonneg_right
      (show 0 ≤ d*(P.1-c) by linarith only [e,S.outerCost,Cq]) S.anchors.1)
  have c1 := S.anchors.2.2.2.2.2
  constructor <;> apply le_of_mul_le_mul_left _ U0
  · nlinarith only [congrArg (fun t => c*t) sum,x,
      mul_nonneg ha (sub_nonneg.mpr c1.le),mul_nonneg he (sub_nonneg.mpr px)]
  · nlinarith only [sum,x,mul_nonneg hb (sub_nonneg.mpr c1.le),mul_nonneg he (sub_nonneg.mpr ps.2.1)]
  · nlinarith only [y,mul_nonneg ha S.anchors.1.le,mul_nonneg he ps.2.2.1]
  · nlinarith only [congrArg (fun t => d*t) sum,y,
      mul_nonneg hb S.anchors.1.le,mul_nonneg he (sub_nonneg.mpr py.le)]

theorem Core.top_clearance (S : Core h c d f Y Z P Q R) : s ≤ sarea D R F :=
    S.toSideCore.top_clearance

theorem Core.top_costs (S : Core h c d f Y Z P Q R) {m : ℝ}
    (hm : m ≤ sarea D R F) :
    m ≤ (1-d)*(R.1-f) ∧ m ≤ (1-f)*(R.2-d) ∧ m ≤ (1-d)*(1-f) :=
  S.toSideCore.top_costs hm

theorem Core.d_cap (S : Core h c d f Y Z P Q R) : d < a := S.toSideCore.d_cap

theorem Core.c_bounds (S : Core h c d f Y Z P Q R) : c₀ < c ∧ c < b := S.toSideCore.c_bounds

theorem Core.outer_bounds (S : Core h c d f Y Z P Q R) :
    p₀ < P.1 ∧ s/b ≤ P.2 ∧ P.2 ≤ a-3*s/(1-c₀) ∧ U < (9/2)*s :=
  S.toSideCore.outer_bounds

theorem Core.pair_affine (S : Core h c d f Y Z P Q R) : PairAffine c d P Q := S.toSideCore.pair_affine

end

end Heilbronn.Ten.OneCorner.CentralPairSidePairTop
