module

public import Heilbronn.Ten.OneCorner.ThreeLowerTwoTop.Scalar
public import Heilbronn.Ten.OneCorner.Counts
import Heilbronn.Ten.OneCorner.SidePairOppositeCentral.InitialGeometry

/-! The cap-pair line separates the two prescribed endpoints. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.OneCorner.ThreeLowerTwoTop

open SidePairOppositeCentral (anchorSigns)
open Nine.OppositeCorners (ge_of_abs_ge le_neg_of_abs_ge)

local notation "s" => (93/1000 : ℝ)

section
variable {h c d f : ℝ}
local notation "O" => ((0,0) : Point)
local notation "H" => ((0,h) : Point)
local notation "C" => ((c,0) : Point)
local notation "D" => ((1,d) : Point)
local notation "F" => ((f,1) : Point)

/-- Positions and anchor-line signs of a point in the closed top cap. -/
structure TopEdges (h c d f : ℝ) (T : Point) : Prop where
  above_d : d < T.2
  beyond_f : f < T.1
  hc : 0 < sarea (0,h) (c,0) T
  cd : 0 < sarea (c,0) (1,d) T
  df : sarea (1,d) (f,1) T < 0
  fh : 0 < sarea (f,1) (0,h) T
  od : 0 < sarea (0,0) (1,d) T
  of_line : sarea (0,0) (f,1) T < 0
  hd : 0 < sarea (0,h) (1,d) T
  cf : sarea (c,0) (f,1) T < 0

theorem top_edges {T : Point} (hA : C1Anchors h c d f) (hT : T ∈ unitSquare)
    (hI : InCell h c d f T .top) : TopEdges h c d f T := by
  have h := hA
  obtain ⟨hd,hdh,h₁,hf,hfc,c₁⟩ := h
  have hd₁ := hdh.trans_lt h₁
  have hf₁ := hfc.trans_lt c₁
  have hp : sarea D F T < 0 := hI
  have hp' := hp
  simp only [sarea] at hp'
  have hx : f < T.1 := by
    have hX : 0 < (1-d)*(T.1-f) := by
      nlinarith only [hp',mul_nonneg (sub_nonneg.mpr hf₁.le) (sub_nonneg.mpr hT.2.2.2)]
    exact sub_pos.mp (pos_of_mul_pos_right hX (sub_nonneg.mpr hd₁.le))
  have hy : d < T.2 := by
    have hY : 0 < (1-f)*(T.2-d) := by
      nlinarith only [hp',mul_nonneg (sub_nonneg.mpr hd₁.le) (sub_nonneg.mpr hT.2.1)]
    exact sub_pos.mp (pos_of_mul_pos_right hY (sub_nonneg.mpr hf₁.le))
  have ha := anchorSigns hA
  have eD : (1-f)*sarea H D T = -sarea D F T + (1-T.1)*sarea H D F := by
    simp only [sarea]
    ring
  have eF : (1-d)*sarea C F T = sarea D F T - (1-T.2)*sarea C D F := by
    simp only [sarea]
    ring
  have eHC : sarea H C T = c*sarea H D T + T.1*sarea H C D := by
    simp only [sarea]
    ring
  have hhD : 0 < sarea H D T := by
    apply pos_of_mul_pos_right _ (sub_nonneg.mpr hf₁.le)
    rw [eD]
    exact add_pos_of_pos_of_nonneg (neg_pos.mpr hp) (mul_nonneg (sub_nonneg.mpr hT.2.1) ha.hdf.le)
  refine ⟨hy,hx,?_,?_,hp,?_,?_,?_,hhD,?_⟩
  · rw [eHC]
    exact add_pos_of_pos_of_nonneg (mul_pos (hf.trans_le hfc) hhD) (mul_nonneg hT.1 ha.hcd.le)
  · simp only [sarea]
    nlinarith only [mul_pos (sub_pos.mpr c₁) (sub_pos.mpr hy),mul_nonneg hd.le (sub_nonneg.mpr hT.2.1)]
  · simp only [sarea]
    nlinarith only [mul_pos (sub_pos.mpr h₁) (sub_pos.mpr hx),mul_nonneg hf.le (sub_nonneg.mpr hT.2.2.2)]
  · simp only [sarea]
    nlinarith only [hy,mul_nonneg hd.le (sub_nonneg.mpr hT.2.1)]
  · simp only [sarea]
    nlinarith only [hx,mul_nonneg hf.le (sub_nonneg.mpr hT.2.2.2)]
  · apply neg_of_mul_neg_right _ (sub_nonneg.mpr hd₁.le)
    rw [eF]
    exact sub_neg_of_lt (hp.trans_le (mul_nonneg (sub_nonneg.mpr hT.2.2.2) ha.cdf.le))

/-- Three true area clearances in the auxiliary cap triangle. -/
structure CapClearance (h c d f : ℝ) (T : Point) : Prop where
  hf : 93/1000 ≤ -sarea (0,h) (f,1) T
  cd : 93/1000 ≤ sarea (c,0) (1,d) T
  df : 93/1000 ≤ -sarea (1,d) (f,1) T

private theorem discriminant_of_order {X Y : Point} (hA : AnchorBox h c d f)
    (ha : 0 < sideA c d f) (hu : 0 < sideU h d f)
    (hX : CapClearance h c d f X) (hY : CapClearance h c d f Y)
    (hYX : -sarea D F Y ≤ -sarea D F X)
    (hside : s ≤ -sarea D X Y ∨ s ≤ sarea F X Y) : False := by
  let A := sideA c d f
  let U := sideU h d f
  let Δ := delta h c d f
  let x := -sarea D F X
  let y := -sarea D F Y
  let p := sarea C D X
  let q := sarea C D Y
  let B := budget A U
  have hΔ : 0 < Δ := hA.delta_pos
  have hx : s ≤ x := hX.df
  have hy : s ≤ y := hY.df
  have hp : s ≤ p := hX.cd
  have hq : s ≤ q := hY.cd
  have hx₀ : 0 ≤ x := (by norm_num : 0 ≤ s).trans hx
  have hy₀ : 0 < y := (by norm_num : 0 < s).trans_le hy
  have hxy : y ≤ x := hYX
  have eh (T : Point) : A*(-sarea H F T)+U*sarea C D T+Δ*(-sarea D F T)=A*U := by
    dsimp [A,U,Δ,sideA,sideU,delta,sarea]
    ring
  have xp : U*p ≤ A*U-A*s-Δ*x := by
    nlinarith only [eh X,mul_nonneg ha.le (sub_nonneg.mpr hX.hf)]
  have yq : U*q ≤ A*U-A*s-Δ*y := by
    nlinarith only [eh Y,mul_nonneg ha.le (sub_nonneg.mpr hY.hf)]
  have eD : A*(-sarea D X Y) = p*y-q*x := by
    dsimp [A,sideA,p,q,x,y,sarea]
    ring
  have eF : A*(-sarea F X Y) = p*y-q*x+A*(x-y) := by
    dsimp [A,sideA,p,q,x,y,sarea]
    ring
  have hsub : s*A*U ≤ y*(B-Δ*y) := by
    dsimp [B,budget]
    rcases hside with hs | hs
    · have hb := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hs ha.le) hu.le
      rw [eD] at hb
      nlinarith only [hb,mul_le_mul_of_nonneg_right xp hy₀.le,
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hq hu.le) hx₀,
        mul_nonneg (sub_nonneg.mpr hxy) (by positivity : 0 ≤ U*s+Δ*y)]
    · have he : A*sarea F X Y = -(p*y-q*x+A*(x-y)) := by linarith only [eF]
      have hb := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hs ha.le) hu.le
      rw [he] at hb
      nlinarith only [hb,mul_le_mul_of_nonneg_right yq hx₀,
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hp hu.le) hy₀.le,
        mul_nonneg (sub_nonneg.mpr hxy) (by positivity : 0 ≤ A*s+Δ*y)]
  have bpos : 0 < B := by
    have hP : 0 < y*(B-Δ*y) := (by positivity : 0 < s*A*U).trans_le hsub
    have h' := pos_of_mul_pos_right hP hy₀.le
    linarith only [h',mul_pos hΔ hy₀]
  have hdisc : 4*s*A*U*Δ ≤ B^2 := by
    nlinarith only [mul_le_mul_of_nonneg_right hsub (show 0 ≤ 4*Δ by positivity),sq_nonneg (B-2*Δ*y)]
  exact discriminant_false hA bpos hdisc

/-- With three lower points, the cap pair is in the triangular hull case. -/
theorem cap_pair_separates {X Y : Point} (hA : AnchorBox h c d f)
    (ha : 0 < sideA c d f) (hu : 0 < sideU h d f)
    (hX : CapClearance h c d f X) (hY : CapClearance h c d f Y)
    (hD : s ≤ |sarea D X Y|) (hF : s ≤ |sarea F X Y|) :
    sarea D X Y * sarea F X Y < 0 := by
  have hD0 : sarea D X Y ≠ 0 := by rintro e; rw [e,abs_zero] at hD; norm_num at hD
  have hF0 : sarea F X Y ≠ 0 := by rintro e; rw [e,abs_zero] at hF; norm_num at hF
  have swapD : sarea D Y X = -sarea D X Y := sarea_swap₂₃ _ _ _
  have swapF : sarea F Y X = -sarea F X Y := sarea_swap₂₃ _ _ _
  rcases lt_or_gt_of_ne hD0 with hd | hd <;> rcases lt_or_gt_of_ne hF0 with hf | hf
  · exfalso
    rcases le_total (-sarea D F Y) (-sarea D F X) with ho | ho
    · have hneg := le_neg_of_abs_ge hD hd.le
      exact discriminant_of_order hA ha hu hX hY ho (Or.inl (by linarith only [hneg]))
    · have hneg := le_neg_of_abs_ge hF hf.le
      exact discriminant_of_order hA ha hu hY hX ho (Or.inr (by rw [swapF]; linarith only [hneg]))
  · exact mul_neg_of_neg_of_pos hd hf
  · exact mul_neg_of_pos_of_neg hd hf
  · exfalso
    rcases le_total (-sarea D F Y) (-sarea D F X) with ho | ho
    · exact discriminant_of_order hA ha hu hX hY ho (Or.inr (ge_of_abs_ge hF hf.le))
    · exact discriminant_of_order hA ha hu hY hX ho
        (Or.inl (by rw [swapD,neg_neg]; exact ge_of_abs_ge hD hd.le))

end

end Heilbronn.Ten.OneCorner.ThreeLowerTwoTop
