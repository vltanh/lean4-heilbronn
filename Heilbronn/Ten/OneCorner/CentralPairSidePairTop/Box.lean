module

public import Heilbronn.Ten.OneCorner.CentralPairSidePairTop.ContactBounds
public import Heilbronn.Ten.OneCorner.CentralPairThreeCaps.PhysicalIntervals

/-! The complete initial rational box in the physical coordinate order. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.OneCorner.CentralPairSidePairTop

open TwoLowerSideTop (coordinates physicalPoint)
open Nine.QuadrilateralHull (InQuad quadArea)
open Cert IntervalCertificate

local notation "s" => (93/1000 : ℝ)
local notation "ρ" => (347/500 : ℝ)
local notation "b" => (157/250 : ℝ)
local notation "a" => (897/1000 : ℝ)

def baseBox : Box :=
  let sr : ℚ := 93/1000
  let rho : ℚ := 347/500
  let ar : ℚ := 897/1000
  let br : ℚ := 157/250
  let c₀ : ℚ := 33/200
  let p₀ : ℚ := 851/1000
  let q₀ := sr/br
  let q₁ := ar-3*sr/(1-c₀)
  [(rho,1),(c₀,br),(rho,ar),(sr,br),(sr,1-sr),(q₀,1-sr),(sr,1-sr),(q₀,1-sr),
   (p₀,1),(q₀,q₁),((5*c₀+2+2*p₀)/9,(2*br+7)/9),(2*(rho+q₀)/9,(5*ar+2*q₁)/9),
   (sr+sr/(1-rho),1),(rho+sr/(1-sr),1)]

section
variable {h c d f : ℝ} {Y Z P Q R : Point}
local notation "z" => coordinates h c d f Y Z P Q R
local notation "V" => physicalPoint z
local notation "O" => ((0,0) : Point)
local notation "H" => ((0,h) : Point)
local notation "C" => ((c,0) : Point)
local notation "D" => ((1,d) : Point)
local notation "F" => ((f,1) : Point)

def centralArea (h c d f : ℝ) : ℝ := 1-(h-d)*(c-f)

theorem Core.central_capacity (S : Core h c d f Y Z P Q R) : 8*s ≤ centralArea h c d f := by
  obtain ⟨cv,-⟩ := central_quad S.anchors
  have sel := S.domain.selection [1,2,3,4,5,6] (by decide) (by decide) (by decide)
  have e : Pentagon.atLabels V [1,2,3,4,5,6] = ![H,C,D,F,Y,Z] := by
    funext i
    fin_cases i <;> rfl
  rw [e] at sel
  have area := ThresholdCosts.quad_two cv S.centralY S.centralZ sel
  have e' : 2*quadArea H C D F = centralArea h c d f := by
    unfold centralArea quadArea sarea
    ring
  rwa [e'] at area

theorem Core.central_box (S : Core h c d f Y Z P Q R) (i : Fin 5)
    (hi : i = 0 ∨ i = 1) (ht : InCell h c d f (![Y,Z,P,Q,R] i) .central) :
    let T := ![Y,Z,P,Q,R] i
    s ≤ T.1 ∧ T.1 ≤ 1-s ∧ s/b ≤ T.2 ∧ T.2 ≤ 1-s := by
  let T := ![Y,Z,P,Q,R] i
  have ts : T ∈ unitSquare := S.square i
  have hx : s ≤ h*T.1 := (S.legs i).1
  have hy : s ≤ c*T.2 := (S.legs i).2
  have hCD : s ≤ sarea C D T := by
    rcases hi with rfl | rfl
    · exact S.area_floor 2 3 5 (positive := ht.2.1)
    · exact S.area_floor 2 3 6 (positive := ht.2.1)
  have hDF : s ≤ sarea D F T := by
    rcases hi with rfl | rfl
    · exact S.area_floor 3 4 5 (positive := ht.2.2.1)
    · exact S.area_floor 3 4 6 (positive := ht.2.2.1)
  have hFH : s ≤ sarea F H T := by
    rcases hi with rfl | rfl
    · exact S.area_floor 4 1 5 (positive := ht.2.2.2)
    · exact S.area_floor 4 1 6 (positive := ht.2.2.2)
  obtain ⟨hd,hdh,hh,hf,hfc,hc⟩ := S.anchors
  have df := hdh.trans_lt hh
  have ff := hfc.trans_lt hc
  have ex : (1-f)*sarea C D T+(1-c)*sarea D F T = sarea C D F*(1-T.1) := by
    unfold sarea
    ring
  have ey : (1-d)*sarea F H T+(1-h)*sarea D F T = sarea H D F*(1-T.2) := by
    unfold sarea
    ring
  have bx : sarea C D F ≤ 1-f := by
    unfold sarea
    linarith only [mul_nonneg (sub_nonneg.mpr df.le) (sub_nonneg.mpr hfc)]
  have by' : sarea H D F ≤ 1-d := by
    unfold sarea
    linarith only [mul_nonneg (sub_nonneg.mpr ff.le) (sub_nonneg.mpr hdh)]
  have cap (α β u : ℝ) (ha : 0 < α) (hb : 0 ≤ β) (hu : u ≤ 1)
      {p q budget : ℝ} (hp : s ≤ p) (hq : s ≤ q) (hr : budget ≤ α)
      (he : α*p+β*q = budget*(1-u)) :
      u ≤ 1-s := by
    apply le_of_mul_le_mul_left _ ha
    have hle := mul_le_mul_of_nonneg_left hp ha.le
    have hneg := mul_nonneg hb ((by norm_num : 0 ≤ s).trans hq)
    have hu' := mul_le_mul_of_nonneg_right hr (sub_nonneg.mpr hu)
    linarith only [hle,hneg,hu',he]
  change s ≤ T.1 ∧ T.1 ≤ 1-s ∧ s/b ≤ T.2 ∧ T.2 ≤ 1-s
  refine ⟨?_,cap (1-f) (1-c) T.1 (sub_pos.mpr ff) (sub_nonneg.mpr hc.le) ts.2.1 hCD hDF bx ex,?_,
    cap (1-d) (1-h) T.2 (sub_pos.mpr df) (sub_nonneg.mpr hh.le) ts.2.2.2 hFH hDF by' ey⟩
  · have p := mul_le_mul_of_nonneg_right hh.le ts.1
    linarith only [p,hx]
  · rw [div_le_iff₀ (by norm_num : 0 < b)]
    have p := mul_le_mul_of_nonneg_right S.c_bounds.2.le ts.2.2.1
    linarith only [p,hy]

theorem Core.base_box (S : Core h c d f Y Z P Q R) : baseBox.Holds z := by
  obtain ⟨hd,hdh,hh,hf,hfc,hc⟩ := S.anchors
  have hFl := (exterior_anchor_bounds S.anchors S.clearance).2.1
  have d₀ := S.dLarge.le
  have d₁ := S.d_cap.le
  obtain ⟨cl,ch⟩ := S.c_bounds
  obtain ⟨pu,pv,pv',_⟩ := S.outer_bounds
  obtain ⟨ql,qh,ml,mh⟩ := S.pair_affine
  obtain ⟨yl,yh,yl',yh'⟩ := S.central_box 0 (Or.inl rfl) S.centralY
  obtain ⟨zl,zh,zl',zh'⟩ := S.central_box 1 (Or.inr rfl) S.centralZ
  have rs : R ∈ unitSquare := S.square 4
  have ps : P ∈ unitSquare := S.square 2
  have rt := TopPair.top_position S.anchors rs S.topR
  have ⟨tx,ty,_⟩ := S.top_costs S.top_clearance
  have r₀ : s+s/(1-ρ) ≤ R.1 := by
    have p := mul_le_mul_of_nonneg_right (sub_le_sub_left d₀ 1) (sub_nonneg.mpr rt.1.le)
    linarith only [tx,p,hFl]
  have t₀ : ρ+s/(1-s) ≤ R.2 := by
    have p := mul_le_mul_of_nonneg_right (sub_le_sub_left hFl 1) (sub_nonneg.mpr rt.2.le)
    linarith only [ty,p,d₀]
  intro i
  rcases i with _|_|_|_|_|_|_|_|_|_|_|_|_|_|i
  all_goals norm_num [baseBox,Box.lower,Box.upper,coordinates] at *
  · exact ⟨d₀.trans hdh,hh.le⟩
  · exact ⟨cl.le,ch.le⟩
  · exact ⟨d₀,d₁⟩
  · exact ⟨hFl,hfc.trans ch.le⟩
  · exact ⟨yl,yh⟩
  · exact ⟨yl',yh'⟩
  · exact ⟨zl,zh⟩
  · exact ⟨zl',zh'⟩
  · exact ⟨pu.le,ps.2.1⟩
  · exact ⟨pv,pv'⟩
  · constructor <;> linarith only [cl,ch,pu,ps.2.1,ql,qh]
  · constructor <;> linarith only [d₀,d₁,pv,pv',ml,mh]
  · exact ⟨r₀,rs.2.1⟩
  · exact ⟨t₀,rs.2.2.2⟩

end

end Heilbronn.Ten.OneCorner.CentralPairSidePairTop
