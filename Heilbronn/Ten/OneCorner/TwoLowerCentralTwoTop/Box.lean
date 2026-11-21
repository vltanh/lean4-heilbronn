module

public import Heilbronn.Ten.OneCorner.TwoLowerCentralTwoTop.Setting
public import Heilbronn.Ten.OneCorner.ThreeLowerTwoTop.Separation
public import Heilbronn.Ten.OneCorner.TwoLowerThreeTop.Box
public import Heilbronn.Ten.IntervalCertificate

/-! The initial rational boxes for the three placements of the central point. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.OneCorner.TwoLowerCentralTwoTop

open IntervalCertificate
open TwoLowerSideTop (coordinates physicalPoint)
open Pentagon (atLabels)
open TwoLowerThreeTop (top_products)

local notation "s" => (93/1000 : ℝ)
local notation "ρ" => (347/500 : ℝ)
local notation "d₁" => (628/907 : ℝ)
local notation "m₀" => (177351/907000 : ℝ)

def upperBox (m i : Fin 3) : List (ℚ × ℚ) :=
  if i = m then [(93/1000,907/1000),(93/1000,907/1000)]
  else [(177351/907000,1),(177351/907000,1)]

def boundsList (m : Fin 3) : Box :=
  [(347/500,1),(347/500,1),(93/1000,628/907),(93/1000,628/907),
   (279/1000,407/500),(93/1000,157/250),(93/1000,157/250),(93/1000,407/500)] ++
     upperBox m 0 ++ upperBox m 1 ++ upperBox m 2

section
variable {h c d f : ℝ} {Y Z P Q R : Point} {m : Fin 3}
local notation "x" => coordinates h c d f Y Z P Q R
local notation "V" => physicalPoint x
local notation "O" => ((0,0) : Point)
local notation "H" => ((0,h) : Point)
local notation "C" => ((c,0) : Point)
local notation "D" => ((1,d) : Point)
local notation "F" => ((f,1) : Point)
local notation "U" => (![P,Q,R] : Fin 3 → Point)

theorem Core.anchor_floor (S : Core h c d f Y Z P Q R m) : s ≤ d ∧ s ≤ f := by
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

theorem Core.top_floor (S : Core h c d f Y Z P Q R m) : 3*s ≤ (1-d)*(1-f) := by
  let X : Fin 5 → Point := ![Y,Z,P,Q,R]
  fin_cases m
  · exact (TopPair.top_pair_bounds S.anchors S.square S.clearance (X := X)
      (i := 3) (j := 4) (by decide) (S.top_mem (i := 1) (by decide)) (S.top_mem (i := 2) (by decide))).1
  · exact (TopPair.top_pair_bounds S.anchors S.square S.clearance (X := X)
      (i := 2) (j := 4) (by decide) (S.top_mem (i := 0) (by decide)) (S.top_mem (i := 2) (by decide))).1
  · exact (TopPair.top_pair_bounds S.anchors S.square S.clearance (X := X)
      (i := 2) (j := 3) (by decide) (S.top_mem (i := 0) (by decide)) (S.top_mem (i := 1) (by decide))).1

theorem Core.anchor_upper (S : Core h c d f Y Z P Q R m) : d ≤ d₁ ∧ f ≤ d₁ := by
  have hD := sub_nonneg.mpr (S.anchors.2.1.trans S.anchors.2.2.1.le)
  have hF := sub_nonneg.mpr (S.anchors.2.2.2.2.1.trans S.anchors.2.2.2.2.2.le)
  have hd := mul_le_mul_of_nonneg_left (sub_le_sub_left S.anchor_floor.2 1) hD
  have hf := mul_le_mul_of_nonneg_right (sub_le_sub_left S.anchor_floor.1 1) hF
  exact ⟨by nlinarith only [S.top_floor,hd],by nlinarith only [S.top_floor,hf]⟩

theorem Core.top_lower (S : Core h c d f Y Z P Q R m) (i : Fin 3) (hiM : i ≠ m) : m₀ ≤ (U i).1 ∧ m₀ ≤ (U i).2 := by
  let j : Fin 10 := ⟨7+i.val,by omega⟩
  have he : V j.val = U i := by fin_cases i <;> rfl
  have hi : sarea D F (U i) < 0 := S.top_mem hiM
  have hmin := S.domain.abs_clearance (a := 3) (b := 4) (c := j.val) (by decide) (by decide) j.isLt
    (by decide) (by dsimp [j]; omega) (by dsimp [j]; omega)
  change s ≤ |sarea D F (V j.val)| at hmin
  rw [he,abs_of_neg hi] at hmin
  have hs := S.upper_square i
  obtain ⟨hx,hy,_⟩ := top_products S.anchors hs hmin
  obtain ⟨tx,ty⟩ := TopPair.top_position S.anchors hs (S.top_mem hiM)
  have ex := mul_le_mul_of_nonneg_right (sub_le_sub_left S.anchor_floor.1 1) (sub_nonneg.mpr tx.le)
  have ey := mul_le_mul_of_nonneg_right (sub_le_sub_left S.anchor_floor.2 1) (sub_nonneg.mpr ty.le)
  exact ⟨by nlinarith only [hx,ex,S.anchor_floor.2],by nlinarith only [hy,ey,S.anchor_floor.1]⟩

theorem Core.lower_box (S : Core h c d f Y Z P Q R m) :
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

theorem Core.central_box (S : Core h c d f Y Z P Q R m) :
    let T := U m
    (s ≤ T.1 ∧ T.1 ≤ 907/1000) ∧ (s ≤ T.2 ∧ T.2 ≤ 907/1000) := by
  let T := U m
  let j : Fin 10 := ⟨7+m.val,by omega⟩
  have eT : V j.val = T := by fin_cases m <;> rfl
  have ci := S.central_mem
  have ts := S.upper_square m
  have hxy : s ≤ h*T.1 ∧ s ≤ c*T.2 := by
    fin_cases m
    · exact coord_clearance S.anchors S.square S.clearance 2
    · exact coord_clearance S.anchors S.square S.clearance 3
    · exact coord_clearance S.anchors S.square S.clearance 4
  have floor {a b : ℕ} (ha : a < 7) (hb : b < 7) (hn : a ≠ b)
      (hp : 0 < sarea (V a) (V b) T) : s ≤ sarea (V a) (V b) T := by
    have h := S.domain.abs_clearance (a := a) (b := b) (c := j.val) (by omega) (by omega) j.isLt hn
      (by dsimp [j]; omega) (by dsimp [j]; omega)
    rwa [eT,abs_of_pos hp] at h
  have hCD : s ≤ sarea C D T := floor (a := 2) (b := 3) (by decide) (by decide) (by decide) ci.2.1
  have hDF : s ≤ sarea D F T := floor (a := 3) (b := 4) (by decide) (by decide) (by decide) ci.2.2.1
  have hFH : s ≤ sarea F H T := floor (a := 4) (b := 1) (by decide) (by decide) (by decide) ci.2.2.2
  obtain ⟨hd,hdh,hh,hf,hfc,hc⟩ := S.anchors
  have df := hdh.trans_lt hh
  have ff := hfc.trans_lt hc
  have ex : (1-f)*sarea C D T+(1-c)*sarea D F T = sarea C D F*(1-T.1) := by unfold sarea; ring
  have ey : (1-d)*sarea F H T+(1-h)*sarea D F T = sarea H D F*(1-T.2) := by unfold sarea; ring
  have bx : sarea C D F ≤ 1-f := by
    unfold sarea
    linarith only [mul_nonneg (sub_nonneg.mpr df.le) (sub_nonneg.mpr hfc)]
  have by' : sarea H D F ≤ 1-d := by
    unfold sarea
    linarith only [mul_nonneg (sub_nonneg.mpr ff.le) (sub_nonneg.mpr hdh)]
  have cap {α β u p q budget : ℝ} (ha : 0 < α) (hb : 0 ≤ β) (hu : u ≤ 1)
      (hp : s ≤ p) (hq : s ≤ q) (hr : budget ≤ α)
      (he : α*p+β*q = budget*(1-u)) : u ≤ 1-s := by
    have hle := mul_le_mul_of_nonneg_left hp ha.le
    have hneg := mul_nonneg hb ((by norm_num : 0 ≤ s).trans hq)
    have hbd := mul_le_mul_of_nonneg_right hr (sub_nonneg.mpr hu)
    have h' : α*u ≤ α*(1-s) := by linarith only [hle,hneg,hbd,he]
    exact le_of_mul_le_mul_left h' ha
  refine ⟨⟨hxy.1.trans ?_,by linarith only [cap (sub_pos.mpr ff) (sub_nonneg.mpr hc.le) ts.2.1 hCD hDF bx ex]⟩,
    ⟨hxy.2.trans ?_,by linarith only [cap (sub_pos.mpr df) (sub_nonneg.mpr hh.le) ts.2.2.2 hFH hDF by' ey]⟩⟩
  · simpa using mul_le_mul_of_nonneg_right hh.le ts.1
  · simpa using mul_le_mul_of_nonneg_right hc.le ts.2.2.1

theorem Core.base_box (S : Core h c d f Y Z P Q R m) : Box.Holds (boundsList m) x := by
  have ha := S.anchors
  have hprod := S.toLowerFrame.lower_product
  have hLo : ρ ≤ h := by
    nlinarith only [hprod,mul_le_mul_of_nonneg_left ha.2.2.2.2.2.le (ha.1.trans_le ha.2.1).le]
  have cLo : ρ ≤ c := by
    nlinarith only [hprod,mul_le_mul_of_nonneg_right ha.2.2.1.le (ha.2.2.2.1.trans_le ha.2.2.2.2.1).le]
  obtain ⟨y₀,y₁,y₂,y₃,z₀,z₁,z₂,z₃⟩ := S.lower_box
  have cB := S.central_box
  have up (i : Fin 3) (hi : i ≠ m) :
      (m₀ ≤ (U i).1 ∧ (U i).1 ≤ 1) ∧ (m₀ ≤ (U i).2 ∧ (U i).2 ≤ 1) :=
    ⟨And.intro (S.top_lower i hi).1 (S.upper_square i).2.1,
      And.intro (S.top_lower i hi).2 (S.upper_square i).2.2.2⟩
  intro i
  rcases i with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | i
  any_goals norm_num [Box.lower,Box.upper,boundsList,coordinates]
  · exact ⟨hLo,ha.2.2.1.le⟩
  · exact ⟨cLo,ha.2.2.2.2.2.le⟩
  · exact ⟨S.anchor_floor.1,S.anchor_upper.1⟩
  · exact ⟨S.anchor_floor.2,S.anchor_upper.2⟩
  · exact ⟨by linarith only [y₀],by linarith only [y₁]⟩
  · exact ⟨y₂,by linarith only [y₃]⟩
  · exact ⟨z₀,by linarith only [z₁]⟩
  · exact ⟨z₂,by linarith only [z₃]⟩
  all_goals
    fin_cases m <;> norm_num [Box.lower,Box.upper,boundsList,upperBox,coordinates,Fin.ext_iff] <;>
      first | exact cB.1 | exact cB.2
            | exact (up 0 (by decide)).1 | exact (up 0 (by decide)).2
            | exact (up 1 (by decide)).1 | exact (up 1 (by decide)).2
            | exact (up 2 (by decide)).1 | exact (up 2 (by decide)).2
            | exact ⟨le_rfl,zero_le_one⟩

end

end Heilbronn.Ten.OneCorner.TwoLowerCentralTwoTop
