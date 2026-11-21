module

public import Heilbronn.Ten.OneCorner.LowerCentralBothSides.Setting
public import Heilbronn.Ten.OneCorner.TwoLowerCentralSideTop.Factors
public import Heilbronn.Ten.OneCorner.SidePairOppositeCentral.InitialGeometry
public import Heilbronn.Ten.IntervalCertificate

/-! The initial rational box and small base areas at the occupied side caps. -/

@[expose] public section

noncomputable section

namespace Heilbronn.Ten.OneCorner.LowerCentralBothSides

open IntervalCertificate
open TopPair (SideWitness)
open TwoLowerSideTop (coordinates physicalPoint)
open Nine.SixBoundary (transpose)
open SidePairOppositeCentral (anchorSigns)
local notation "s" => (93/1000 : ℝ)
local notation "cap" => (897/1000 : ℝ)
local notation "ell" => (31/299 : ℝ)

def boundsList : Box :=
  [(93/250,897/1000),(93/250,897/1000),(93/250,897/1000),(93/250,897/1000),
   (31/299,907/1000),(31/299,907/1000),(31/299,907/1000),(31/299,907/1000),
   (31/299,907/1000),(31/299,907/1000),(93/250,1),(31/299,897/1000),
   (31/299,897/1000),(93/250,1)]

section
variable {h c d f : ℝ} {Y Z P Q R : Point}
local notation "z" => coordinates h c d f Y Z P Q R
local notation "V" => physicalPoint z
local notation "X" => (![Y,Z,P,Q,R] : Fin 5 → Point)
local notation "O" => ((0,0) : Point)
local notation "H" => ((0,h) : Point)
local notation "C" => ((c,0) : Point)
local notation "D" => ((1,d) : Point)
local notation "F" => ((f,1) : Point)

theorem Core.right_witness (S : Core h c d f Y Z P Q R) : SideWitness c d Q :=
  TopPair.right_witness S.anchors S.square S.clearance 3 S.rightQ

theorem Core.left_witness (S : Core h c d f Y Z P Q R) :
    SideWitness h f (transpose R) :=
  TopPair.left_witness S.anchors S.square S.clearance 4 S.leftR

theorem contact_ceiling {a b : ℝ} (ha : a ≤ 1) (hb : 0 ≤ b) (hb1 : b ≤ 1)
    (hw : s ≤ a*b*(1-b)) : b ≤ cap := by
  have h := mul_le_mul_of_nonneg_right ha (mul_nonneg hb (sub_nonneg.mpr hb1))
  by_contra! ho
  have ht := mul_nonneg (sub_nonneg.mpr ho.le) (show 0 ≤ b+cap-1 by linarith only [ho])
  nlinarith only [hw,h,ht]

theorem Core.anchor_box (S : Core h c d f Y Z P Q R) :
    (4*s ≤ h ∧ h ≤ cap) ∧ (4*s ≤ c ∧ c ≤ cap) ∧
      (4*s ≤ d ∧ d ≤ cap) ∧ (4*s ≤ f ∧ f ≤ cap) := by
  have ha := S.anchors
  have hD := S.right_witness.cost
  have hF := S.left_witness.cost
  have hh := contact_ceiling (ha.2.2.2.2.1.trans ha.2.2.2.2.2.le)
    (ha.1.trans_le ha.2.1).le ha.2.2.1.le S.left_witness.side
  have hc := contact_ceiling (ha.2.1.trans ha.2.2.1.le)
    (ha.2.2.2.1.trans_le ha.2.2.2.2.1).le ha.2.2.2.2.2.le S.right_witness.side
  exact ⟨⟨hD.trans ha.2.1,hh⟩,⟨hF.trans ha.2.2.2.2.1,hc⟩,⟨hD,ha.2.1.trans hh⟩,
    ⟨hF,ha.2.2.2.2.1.trans hc⟩⟩

theorem Core.coord_low (S : Core h c d f Y Z P Q R) (i : Fin 5) : ell ≤ (X i).1 ∧ ell ≤ (X i).2 := by
  have h := coord_clearance S.anchors S.square S.clearance i
  have xs := S.square i
  constructor
  · have hp := mul_le_mul_of_nonneg_right S.anchor_box.1.2 xs.1
    nlinarith only [h.1,hp]
  · have hp := mul_le_mul_of_nonneg_right S.anchor_box.2.1.2 xs.2.2.1
    nlinarith only [h.2,hp]

theorem Core.lower_slacks (S : Core h c d f Y Z P Q R) :
    s ≤ h*c-h*Y.1-c*Y.2 ∧ Y.1+Y.2 ≤ 907/1000 := by
  have hyp := signed_clearance S.clearance 1 4 5 (by decide) (by decide) (by decide) S.lower.2.1
  change s ≤ sarea C H Y at hyp
  unfold sarea at hyp
  have e : s ≤ h*c-h*Y.1-c*Y.2 := by linarith only [hyp]
  have ha := S.anchors
  have ypos : Y ∈ unitSquare := S.square 0
  have hh := ha.1.trans_le ha.2.1
  have hc := ha.2.2.2.1.trans_le ha.2.2.2.2.1
  have hp₁ : h*c ≤ 1 := by
    simpa using mul_le_mul ha.2.2.1.le ha.2.2.2.2.2.le hc.le (by norm_num : (0:ℝ) ≤ 1)
  have hg : s ≤ (h*c)*(1-Y.1-Y.2) := by
    nlinarith only [e,mul_nonneg (mul_nonneg hh.le ypos.1) (sub_nonneg.mpr ha.2.2.2.2.2.le),
      mul_nonneg (mul_nonneg hc.le ypos.2.2.1) (sub_nonneg.mpr ha.2.2.1.le)]
  have hgap : 0 ≤ 1-Y.1-Y.2 := nonneg_of_mul_nonneg_right ((by norm_num : 0 ≤ s).trans hg) (mul_pos hh hc)
  exact ⟨e,by nlinarith only [hg,mul_nonneg (sub_nonneg.mpr hp₁) hgap]⟩

theorem Core.central_high (S : Core h c d f Y Z P Q R) (i : Fin 5)
    (hi : i = 1 ∨ i = 2) (hc : InCell h c d f (X i) .central) :
    (X i).1 ≤ 907/1000 ∧ (X i).2 ≤ 907/1000 := by
  let T := X i
  have hCD : s ≤ sarea C D T := by
    rcases hi with rfl | rfl
    · exact signed_clearance S.clearance 1 2 6 (by decide) (by decide) (by decide) hc.2.1
    · exact signed_clearance S.clearance 1 2 7 (by decide) (by decide) (by decide) hc.2.1
  have hDF : s ≤ sarea D F T := by
    rcases hi with rfl | rfl
    · exact signed_clearance S.clearance 2 3 6 (by decide) (by decide) (by decide) hc.2.2.1
    · exact signed_clearance S.clearance 2 3 7 (by decide) (by decide) (by decide) hc.2.2.1
  have hFH : s ≤ sarea F H T := by
    rcases hi with rfl | rfl
    · exact signed_clearance S.clearance 3 4 6 (by decide) (by decide) (by decide) hc.2.2.2
    · exact signed_clearance S.clearance 3 4 7 (by decide) (by decide) (by decide) hc.2.2.2
  have ts := S.square i
  obtain ⟨hd,hdh,hh,hf,hfc,hc'⟩ := S.anchors
  have df := hdh.trans_lt hh
  have ff := hfc.trans_lt hc'
  have ex : (1-f)*sarea C D T+(1-c)*sarea D F T = sarea C D F*(1-T.1) := by unfold sarea; ring
  have ey : (1-d)*sarea F H T+(1-h)*sarea D F T = sarea H D F*(1-T.2) := by unfold sarea; ring
  have bx : sarea C D F ≤ 1-f := by
    unfold sarea
    linarith only [mul_nonneg (sub_nonneg.mpr df.le) (sub_nonneg.mpr hfc)]
  have by' : sarea H D F ≤ 1-d := by
    unfold sarea
    linarith only [mul_nonneg (sub_nonneg.mpr ff.le) (sub_nonneg.mpr hdh)]
  have ceil {α β u p q budget : ℝ} (ha : 0 < α) (hb : 0 ≤ β) (hu : u ≤ 1)
      (hp : s ≤ p) (hq : s ≤ q) (hr : budget ≤ α)
      (he : α*p+β*q = budget*(1-u)) : u ≤ 907/1000 := by
    have hle := mul_le_mul_of_nonneg_left hp ha.le
    have hneg := mul_nonneg hb ((by norm_num : 0 ≤ s).trans hq)
    have hbd := mul_le_mul_of_nonneg_right hr (sub_nonneg.mpr hu)
    have h' : α*u ≤ α*(907/1000) := by linarith only [hle,hneg,hbd,he]
    exact le_of_mul_le_mul_left h' ha
  exact ⟨ceil (sub_pos.mpr ff) (sub_nonneg.mpr hc'.le) ts.2.1 hCD hDF bx ex,
    ceil (sub_pos.mpr df) (sub_nonneg.mpr hh.le) ts.2.2.2 hFH hDF by' ey⟩

theorem Core.base_box (S : Core h c d f Y Z P Q R) : Box.Holds boundsList z := by
  have b := S.anchor_box
  have yl := S.coord_low 0
  have zl := S.coord_low 1
  have pl := S.coord_low 2
  have ql := S.coord_low 3
  have rl := S.coord_low 4
  have ysq : Y ∈ unitSquare := S.square 0
  have zhi : Z.1 ≤ 907/1000 ∧ Z.2 ≤ 907/1000 := S.central_high 1 (Or.inl rfl) S.centralZ
  have phi : P.1 ≤ 907/1000 ∧ P.2 ≤ 907/1000 := S.central_high 2 (Or.inr rfl) S.centralP
  have qp := TwoLowerCentralSideTop.side_projection S.anchors S.right_witness
  have rp := TwoLowerCentralSideTop.side_projection (anchors_transpose S.anchors) S.left_witness
  have qsq : Q ∈ unitSquare := S.square 3
  have rsq : R ∈ unitSquare := S.square 4
  intro i
  rcases i with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | i
  all_goals norm_num [Box.lower,Box.upper,boundsList,coordinates]
  · exact ⟨by linarith only [b.1.1],b.1.2⟩
  · exact ⟨by linarith only [b.2.1.1],b.2.1.2⟩
  · exact ⟨by linarith only [b.2.2.1.1],b.2.2.1.2⟩
  · exact ⟨by linarith only [b.2.2.2.1],b.2.2.2.2⟩
  · exact ⟨yl.1,by linarith only [S.lower_slacks.2,ysq.2.2.1]⟩
  · exact ⟨yl.2,by linarith only [S.lower_slacks.2,ysq.1]⟩
  · exact ⟨zl.1,zhi.1⟩
  · exact ⟨zl.2,zhi.2⟩
  · exact ⟨pl.1,phi.1⟩
  · exact ⟨pl.2,phi.2⟩
  · exact ⟨by linarith only [b.2.1.1,qp.1],qsq.2.1⟩
  · exact ⟨ql.2,S.right_witness.below.le.trans b.2.2.1.2⟩
  · exact ⟨rl.1,S.left_witness.below.le.trans b.2.2.2.2⟩
  · exact ⟨by linarith only [b.1.1,(show s ≤ R.2-h from rp.1)],rsq.2.2.2⟩

theorem side_base {c d : ℝ} {Q : Point} (hc : 0 < c) (hc₁ : c < 1) (hd : 0 < d)
    (hdU : d ≤ 1-s) (w : SideWitness c d Q) : c*Q.2 < 21/50 := by
  let q := s/(1-c)
  have hq₀ : 0 ≤ q := div_nonneg (by norm_num) (sub_pos.mpr hc₁).le
  have eq : (1-c)*q = s := by
    dsimp [q]
    exact mul_div_cancel₀ _ (sub_ne_zero.mpr hc₁.ne')
  have hi := mul_le_mul_of_nonneg_left (sub_le_sub_right w.square.2.1 c) hd.le
  have hx := mul_le_mul_of_nonneg_right hdU (sub_nonneg.mpr hc₁.le)
  have hy : Q.2 ≤ 1-s-q := by
    apply le_of_mul_le_mul_left _ (sub_pos.mpr hc₁)
    nlinarith only [hi,hx,w.area,eq]
  have hnorm := mul_le_mul_of_nonneg_left hy hc.le
  have hprod : ((1-s)*(1-c))*q = s*(1-s) := by linear_combination (1-s)*eq
  have ha : (29/50 : ℝ) < (1-s)*(1-c)+q := by
    by_contra! hh
    have hpow := pow_le_pow_left₀ (add_nonneg (mul_nonneg (by norm_num) (sub_nonneg.mpr hc₁.le)) hq₀) hh 2
    nlinarith only [hpow,hprod,sq_nonneg ((1-s)*(1-c)-q)]
  nlinarith only [hnorm,ha,eq]

theorem Core.right_base (S : Core h c d f Y Z P Q R) : c*Q.2 < 21/50 := by
  have ha := S.anchors
  exact side_base (ha.2.2.2.1.trans_le ha.2.2.2.2.1) ha.2.2.2.2.2 ha.1
    (exterior_anchor_bounds ha S.clearance).2.2.1 S.right_witness

theorem Core.left_base (S : Core h c d f Y Z P Q R) : h*R.1 < 21/50 := by
  have ha := S.anchors
  have ht : 93/2000 ≤ minTriangleArea (config c h f d (transpose ∘ X)) := by
    rw [minTriangleArea_transpose]
    exact S.clearance
  exact side_base (ha.1.trans_le ha.2.1) ha.2.2.1 ha.2.2.2.1
    (exterior_anchor_bounds (anchors_transpose ha) ht).2.2.1 S.left_witness

end
end Heilbronn.Ten.OneCorner.LowerCentralBothSides
