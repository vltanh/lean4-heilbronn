module

public import Heilbronn.Ten.OneCorner.TwoLowerThreeTop.Setting
public import Heilbronn.Ten.OneCorner.ThreeLowerTwoTop.Separation
public import Heilbronn.Nine.TypeII.TypeII.EndpointTriangle
public import Heilbronn.Ten.IntervalCertificate

/-! The initial rational box from the lower fan and the anchored five-point top cap. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.OneCorner.TwoLowerThreeTop

open IntervalCertificate
open TwoLowerSideTop (coordinates physicalPoint)
open Pentagon (atLabels)

local notation "s" => (93/1000 : ℝ)
local notation "ρ" => (347/500 : ℝ)
local notation "λ₃" => ((1457/250)*(93/1000) : ℝ)
local notation "d₁" => (91249/226750 : ℝ)
local notation "m₀" => (177351/907000 : ℝ)

def boundsList : Box :=
  [(347/500,1),(347/500,1),(93/1000,91249/226750),(93/1000,91249/226750),
   (279/1000,407/500),(93/1000,157/250),(93/1000,157/250),(93/1000,407/500),
   (177351/907000,1),(177351/907000,1),(177351/907000,1),(177351/907000,1),
   (177351/907000,1),(177351/907000,1)]

section
variable {h c d f : ℝ} {Y Z P Q R : Point}
local notation "x" => coordinates h c d f Y Z P Q R
local notation "V" => physicalPoint x
local notation "O" => ((0,0) : Point)
local notation "H" => ((0,h) : Point)
local notation "C" => ((c,0) : Point)
local notation "D" => ((1,d) : Point)
local notation "F" => ((f,1) : Point)
local notation "U" => (![P,Q,R] : Fin 3 → Point)

theorem Core.anchor_floor (S : Core h c d f Y Z P Q R) : s ≤ d ∧ s ≤ f := by
  have hd := S.domain.abs_clearance (a := 0) (b := 2) (c := 3) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)
  have hf := S.domain.abs_clearance (a := 0) (b := 4) (c := 1) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)
  change s ≤ |sarea O C D| at hd
  change s ≤ |sarea O F H| at hf
  have hc := S.anchors.2.2.2.1.trans_le S.anchors.2.2.2.2.1
  have hh := S.anchors.1.trans_le S.anchors.2.1
  simp only [sarea,sub_zero,zero_mul,one_mul] at hd hf
  rw [abs_of_nonneg (mul_nonneg hc.le S.anchors.1.le)] at hd
  rw [abs_of_nonneg (mul_nonneg S.anchors.2.2.2.1.le hh.le)] at hf
  exact ⟨by nlinarith only [hd,mul_le_mul_of_nonneg_right S.anchors.2.2.2.2.2.le S.anchors.1.le],
    by nlinarith only [hf,mul_le_mul_of_nonneg_left S.anchors.2.2.1.le S.anchors.2.2.2.1.le]⟩

theorem Core.top_selection (S : Core h c d f Y Z P Q R) :
    (93/2000 : ℝ) ≤ minTriangleArea ![D,F,P,Q,R] := by
  have h := S.domain.selection [3,4,7,8,9] (by decide) (by decide) (by decide)
  have he : atLabels V [3,4,7,8,9] = ![D,F,P,Q,R] := by funext i; fin_cases i <;> rfl
  rwa [he] at h

theorem Core.top_floor (S : Core h c d f Y Z P Q R) : λ₃ ≤ (1-d)*(1-f) := by
  have hA := Nine.TypeII.endpointTriangleTheorem D F (1,1) P Q R
    (top_cap_mem S.anchors (S.square 2) S.topP)
    (top_cap_mem S.anchors (S.square 3) S.topQ) (top_cap_mem S.anchors (S.square 4) S.topR)
  have hd := S.anchors.2.1.trans S.anchors.2.2.1.le
  have hf := S.anchors.2.2.2.2.1.trans S.anchors.2.2.2.2.2.le
  have ha : triangleArea D F (1,1) = (1-d)*(1-f)/2 := by
    rw [triangleArea_eq,show sarea D F (1,1) = -((1-d)*(1-f)) by unfold sarea; ring,abs_neg,
      abs_of_nonneg (mul_nonneg (sub_nonneg.mpr hd) (sub_nonneg.mpr hf))]
  rw [ha] at hA
  have hr := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)
  have he : (3+2*Real.sqrt 2)*Nine.TypeII.kEnd = 1 := by
    unfold Nine.TypeII.kEnd
    nlinarith only [hr]
  have hn : 0 ≤ 3+2*Real.sqrt 2 := by positivity
  have hm := mul_le_mul_of_nonneg_left (S.top_selection.trans hA) hn
  rw [← mul_assoc,he,one_mul] at hm
  have hroot : (707/500 : ℝ) < Real.sqrt 2 := (Real.lt_sqrt (by norm_num)).2 (by norm_num)
  linarith only [hm,hroot]

theorem Core.anchor_upper (S : Core h c d f Y Z P Q R) : d ≤ d₁ ∧ f ≤ d₁ := by
  have hD := sub_nonneg.mpr (S.anchors.2.1.trans S.anchors.2.2.1.le)
  have hF := sub_nonneg.mpr (S.anchors.2.2.2.2.1.trans S.anchors.2.2.2.2.2.le)
  have hd := mul_le_mul_of_nonneg_left (sub_le_sub_left S.anchor_floor.2 1) hD
  have hf := mul_le_mul_of_nonneg_right (sub_le_sub_left S.anchor_floor.1 1) hF
  exact ⟨by nlinarith only [S.top_floor,hd],by nlinarith only [S.top_floor,hf]⟩

theorem top_products {T : Point} (ha : C1Anchors h c d f) (hs : T ∈ unitSquare)
    {cost : ℝ} (hc : cost ≤ -sarea D F T) :
    cost ≤ (1-d)*(T.1-f) ∧ cost ≤ (1-f)*(T.2-d) ∧ cost ≤ (1-d)*(1-f) := by
  have hd := sub_nonneg.mpr (ha.2.1.trans ha.2.2.1.le)
  have hf := sub_nonneg.mpr (ha.2.2.2.2.1.trans ha.2.2.2.2.2.le)
  unfold sarea at hc
  have hx : cost ≤ (1-d)*(T.1-f) := by
    nlinarith only [hc,mul_nonneg hf (sub_nonneg.mpr hs.2.2.2)]
  exact ⟨hx,by nlinarith only [hc,mul_nonneg hd (sub_nonneg.mpr hs.2.1)],
    hx.trans (mul_le_mul_of_nonneg_left (sub_le_sub_right hs.2.1 f) hd)⟩

theorem Core.top_mem (S : Core h c d f Y Z P Q R) (i : Fin 3) : InCell h c d f (U i) .top := by
  fin_cases i
  exacts [S.topP,S.topQ,S.topR]

theorem Core.top_square (S : Core h c d f Y Z P Q R) (i : Fin 3) : U i ∈ unitSquare := by
  fin_cases i
  exacts [S.square 2,S.square 3,S.square 4]

theorem Core.top_lower (S : Core h c d f Y Z P Q R) (i : Fin 3) : m₀ ≤ (U i).1 ∧ m₀ ≤ (U i).2 := by
  let j : Fin 10 := ⟨7+i.val,by omega⟩
  have he : V j.val = U i := by fin_cases i <;> rfl
  have hi : sarea D F (U i) < 0 := S.top_mem i
  have hmin := S.domain.abs_clearance (a := 3) (b := 4) (c := j.val) (by decide) (by decide) j.isLt
    (by decide) (by dsimp [j]; omega) (by dsimp [j]; omega)
  change s ≤ |sarea D F (V j.val)| at hmin
  rw [he,abs_of_neg hi] at hmin
  have hs := S.top_square i
  obtain ⟨hx,hy,_⟩ := top_products S.anchors hs hmin
  obtain ⟨tx,ty⟩ := TopPair.top_position S.anchors hs (S.top_mem i)
  have ex := mul_le_mul_of_nonneg_right (sub_le_sub_left S.anchor_floor.1 1) (sub_nonneg.mpr tx.le)
  have ey := mul_le_mul_of_nonneg_right (sub_le_sub_left S.anchor_floor.2 1) (sub_nonneg.mpr ty.le)
  exact ⟨by nlinarith only [hx,ex,S.anchor_floor.2],by nlinarith only [hy,ey,S.anchor_floor.1]⟩

theorem Core.lower_box (S : Core h c d f Y Z P Q R) :
    3*s ≤ Y.1 ∧ Y.1 ≤ 1-2*s ∧ s ≤ Y.2 ∧ Y.2 ≤ 1-4*s ∧
    s ≤ Z.1 ∧ Z.1 ≤ 1-4*s ∧ s ≤ Z.2 ∧ Z.2 ≤ 1-2*s := by
  have hY : Y ∈ unitSquare := S.square 0
  have hZ : Z ∈ unitSquare := S.square 1
  have hh := S.anchors.2.2.1
  have hc := S.anchors.2.2.2.2.2
  have hp := S.anchors.1.trans_le S.anchors.2.1
  have hq := S.anchors.2.2.2.1.trans_le S.anchors.2.2.2.2.1
  have l := S.toLowerFrame.lower_slacks
  have drop {a b u k : ℝ} (ha : 0 < a) (ha₁ : a ≤ 1) (hb : b ≤ 1) (h₀ : 0 ≤ k)
      (hm : k ≤ a*(b-u)) : u ≤ 1-k := by
    have e := mul_le_mul_of_nonneg_right ha₁ (nonneg_of_mul_nonneg_right (h₀.trans hm) ha)
    linarith only [e,hm,hb]
  have room : 4*s ≤ h*(c-Z.1) := by linarith only [l.roomYx,l.ray_gap]
  exact ⟨by nlinarith only [l.fan,mul_le_mul_of_nonneg_right hh.le hY.1],
    drop hp hh.le hc.le (by norm_num) l.roomYx,
    by nlinarith only [l.Yy,mul_le_mul_of_nonneg_right hc.le hY.2.2.1],
    drop hq hc.le hh.le (by norm_num) l.roomYy,
    by nlinarith only [l.Zx,mul_le_mul_of_nonneg_right hh.le hZ.1],
    drop hp hh.le hc.le (by norm_num) room,
    by nlinarith only [l.Zy,mul_le_mul_of_nonneg_right hc.le hZ.2.2.1],
    drop hq hc.le hh.le (by norm_num) l.roomZy⟩

theorem Core.base_box (S : Core h c d f Y Z P Q R) : Box.Holds boundsList x := by
  have ha := S.anchors
  have hprod := S.toLowerFrame.lower_product
  have hLo : ρ ≤ h := by
    nlinarith only [hprod,mul_le_mul_of_nonneg_left ha.2.2.2.2.2.le (ha.1.trans_le ha.2.1).le]
  have cLo : ρ ≤ c := by
    nlinarith only [hprod,mul_le_mul_of_nonneg_right ha.2.2.1.le (ha.2.2.2.1.trans_le ha.2.2.2.2.1).le]
  obtain ⟨y₀,y₁,y₂,y₃,z₀,z₁,z₂,z₃⟩ := S.lower_box
  have hp := S.top_lower 0
  have hq := S.top_lower 1
  have hr := S.top_lower 2
  have hsP : P ∈ unitSquare := S.square 2
  have hsQ : Q ∈ unitSquare := S.square 3
  have hsR : R ∈ unitSquare := S.square 4
  intro i
  rcases i with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | i
  all_goals norm_num [Box.lower,Box.upper,boundsList,coordinates]
  · exact ⟨hLo,ha.2.2.1.le⟩
  · exact ⟨cLo,ha.2.2.2.2.2.le⟩
  · exact ⟨S.anchor_floor.1,S.anchor_upper.1⟩
  · exact ⟨S.anchor_floor.2,S.anchor_upper.2⟩
  · exact ⟨by linarith only [y₀],by linarith only [y₁]⟩
  · exact ⟨y₂,by linarith only [y₃]⟩
  · exact ⟨z₀,by linarith only [z₁]⟩
  · exact ⟨z₂,by linarith only [z₃]⟩
  · exact ⟨hp.1,hsP.2.1⟩
  · exact ⟨hp.2,hsP.2.2.2⟩
  · exact ⟨hq.1,hsQ.2.1⟩
  · exact ⟨hq.2,hsQ.2.2.2⟩
  · exact ⟨hr.1,hsR.2.1⟩
  · exact ⟨hr.2,hsR.2.2.2⟩

end

end Heilbronn.Ten.OneCorner.TwoLowerThreeTop
